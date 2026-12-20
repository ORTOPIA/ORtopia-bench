"""Local HTTP wrapper for the same referee used by the CLI and replay."""

import argparse
import hmac
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
import logging
import os
import re
import secrets
import shutil

import judge
import resubmission


def token_key():
    configured = os.getenv("RCO_RETURN_TOKEN_KEY")
    if configured:
        if len(configured.encode("utf-8")) < 32:
            raise RuntimeError("RCO_RETURN_TOKEN_KEY must contain at least 32 bytes")
        return configured.encode("utf-8")
    return secrets.token_bytes(32)


RETURN_KEY = token_key()
ENVELOPE_LIMIT = 2 * resubmission.DOC_LIMIT + 4096


def return_token(pid, canonical_doc):
    message = b"formula-meaning-return-v1\x00" + pid.encode("ascii") + b"\x00" + canonical_doc
    return hmac.digest(RETURN_KEY, message, "sha256").hex()


def public_receipt(pid, raw, result):
    if result.get("stage") == "field-diagnosis":
        # Publish the field certificate and witness, keeping internal matching traces private.
        return {key: value for key, value in result.items() if key != "mapping"}
    if resubmission.needs_revision(result):
        # The internal mapping and proof reports contain gold identifiers and aliases.
        public_keys = ("problem", "stage", "submission_sha256", "strict_result", "whole",
                       "submission_feedback", "resubmission", "mode", "contract_url",
                       "criterion", "scope", "proof_timeout_seconds")
        result = {key: result[key] for key in public_keys if key in result}
        result["reason"] = result["submission_feedback"]["summary"]
        result["return_token"] = return_token(pid, resubmission.canonical(judge.unpack(raw)))
    return result


def handle_resubmit(pid, envelope_raw, lean):
    try:
        request = json.loads(envelope_raw.decode("utf-8-sig"), object_pairs_hook=judge.ast.unique_keys)
        if not isinstance(request, dict) or set(request) != {"original", "revised", "return_token"}:
            raise ValueError("复交须提交 original、revised 与退回回执中的 return_token。")
        if not isinstance(request["original"], dict) or not isinstance(request["revised"], dict):
            raise ValueError("original 与 revised 须为 JSON 对象。")
        original = resubmission.canonical(request["original"])
        revised = resubmission.canonical(request["revised"])
        if max(len(original), len(revised)) > resubmission.DOC_LIMIT:
            return resubmission.reject(pid, "submission-too-large", "每份提交限 128000 字节。")
        token = request["return_token"]
        if (not isinstance(token, str) or not re.fullmatch("[0-9a-f]{64}", token)
                or not hmac.compare_digest(token, return_token(pid, original))):
            return resubmission.reject(pid, "invalid-return-token", "退回凭据与本题的原稿不匹配。")
    except (ValueError, UnicodeError, RecursionError) as error:
        return resubmission.reject(pid, "invalid-envelope", str(error))
    result = resubmission.resubmit(pid, original, revised, lean, verified_return=True)
    return public_receipt(pid, revised, result)


class Handler(BaseHTTPRequestHandler):
    def reply(self, status, payload):
        data = (json.dumps(payload, ensure_ascii=False) + "\n").encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_POST(self):
        match = re.fullmatch(r"/v1/problems/(P[0-9]{4})/(evaluate|validate|resubmit)", self.path)
        if not match or match[1] not in judge.problem_folders():
            return self.reply(404, {"error": "unknown-route-or-problem"})
        lengths = self.headers.get_all("Content-Length") or []
        if (
            len(lengths) != 1
            or not re.fullmatch(r"[0-9]{1,10}", lengths[0])
            or self.headers.get("Transfer-Encoding")
        ):
            return self.reply(400, {"error": "expected-one-content-length"})
        limit = ENVELOPE_LIMIT if match[2] == "resubmit" else resubmission.DOC_LIMIT
        if int(lengths[0]) > limit:
            return self.reply(413, {"error": "submission-too-large"})
        if self.headers.get_content_type() != "application/json":
            return self.reply(415, {"error": "expected-application/json"})
        raw = self.rfile.read(int(lengths[0]))
        if len(raw) != int(lengths[0]):
            return self.reply(400, {"error": "incomplete-body"})
        try:
            if match[2] == "validate":
                result = public_receipt(match[1], raw, judge.validate_submission(match[1], raw))
            elif match[2] == "resubmit":
                result = handle_resubmit(match[1], raw, self.server.lean)
            else:
                result = public_receipt(match[1], raw, judge.evaluate(match[1], raw, self.server.lean))
        except judge.grade.MathlibUnavailable as error:
            return self.reply(503, {"error": "dependency-unavailable", "stage": "dependency-unavailable",
                                    "mode": "whole-only", "whole": "not-graded", "strict_result": "not-graded",
                                    "reason": str(error)})
        except Exception:
            logging.exception("Referee runtime failure")
            return self.reply(500, {"error": "evaluator-error", "mode": "whole-only", "whole": "not-graded"})
        if result.get("reason_code") == "submission-too-large":
            return self.reply(413, result)
        if result["stage"] in ("dependency-unavailable", "reference-unavailable", "referee-timeout", "referee-resource-limit", "certificate-replay-error", "certificate-audit-error"):
            return self.reply(503, result)
        self.reply(422 if result["stage"] in ("invalid-submission", "resubmission-rejected") else 200, result)

    def do_GET(self):
        folders = judge.problem_folders()
        try:
            if self.path == "/v1/problems":
                return self.reply(200, {"problems": [judge.problem_status(pid, f)
                                                      for pid, f in sorted(folders.items())]})
            match = re.fullmatch(r"/v1/problems/(P[0-9]{4})(/contract|/statement)?", self.path)
            if match and match[1] in folders:
                if match[2] == "/statement":
                    source = folders[match[1]] / "problem_description/without_symbols/problem_statement_plain_CN.md"
                    return self.reply(200, {"problem": match[1], "language": "zh-CN",
                                            "text": source.read_text(encoding="utf-8-sig")})
                if match[2] == "/contract":
                    return self.reply(200, judge.public_contract(match[1]))
                return self.reply(200, judge.problem_status(match[1], folders[match[1]]))
        except (OSError, ValueError):
            logging.exception("Invalid referee catalogue")
            return self.reply(500, {"error": "catalogue-error"})
        return self.reply(404, {"error": "unknown-route-or-problem"})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--lean", default=os.getenv("LEAN_BIN") or shutil.which("lean"))
    args = parser.parse_args()
    if not args.lean:
        parser.error("需要 Lean 4.8.0 可执行文件")
    with HTTPServer(("127.0.0.1", args.port), Handler) as server:
        server.lean = args.lean
        print(f"http://127.0.0.1:{server.server_port}", flush=True)
        server.serve_forever()
