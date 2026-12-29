"""Combine public checks, repair profiles and source transcripts without vote merging."""
import hashlib
import json
import subprocess
from collections import Counter
from . import restore5, partial51, sourcebook, finite5, strict51

STRICT = {"different", "equivalent"}


def enrich(pid, raw, lean, receipt):
    # Always retain the public outcome and any original rejection, including
    # the reason a supplemental contract was necessary.
    # Ignore a stale diagnostic if a caller is reusing a receipt object.
    receipt.pop('strict51_check', None)
    public = receipt['unified_check']
    scope = 'public-' + receipt['interface']
    graph = public['graph']
    route = 'public' if graph in STRICT else 'no-full-comparison'
    r = receipt
    if graph == 'not-graded' and receipt.get('manuscript_status') != 'source-audit-error':
        try:
            r = restore5.apply(pid, raw, lean, receipt)
        except (OSError, ValueError, RuntimeError, KeyError, TypeError, subprocess.SubprocessError) as exc:
            r = dict(receipt, restore_check=dict(stage="restore-failed", graph="unknown",
                     scoring=False, reason=str(exc)[:800]))
        extra = r.get('restore_check', {})
        if (extra.get('stage') == 'lean' and extra.get('graph') in STRICT
                and extra.get('strict_check',{}).get('audited')
                and extra.get('submission_sha256') == receipt.get('submission_sha256')):
            graph, scope, route = extra['graph'], extra['interface'], 'supplementary-contract'
        if route == 'no-full-comparison' and r.get('stage') in (
                'proof-unavailable','invalid-submission','mapping-unresolved'):
            source = r.get('source_audit',{}).get('source_sha256')
            if source is None or source == hashlib.sha256(raw).hexdigest():
                r = partial51.apply(pid, raw, lean, r)
                try:
                    kind = json.loads(raw).get('version')
                except (ValueError, RecursionError, AttributeError):
                    kind = None
                # Independent registries check their own pinned source. An
                # unavailable fragment must not suppress the source compiler.
                if kind and r.get('partial_check',{}).get('status') != 'not-applicable':
                    if kind == 'structured-math-1':
                        r = sourcebook.apply(pid,raw,lean,r)
                    elif kind == 'formula-meaning-1':
                        r = finite5.apply(pid,raw,lean,r)
    p = r.get('partial_check',{})
    model = r.get('source_model',r.get('finite_check',{}))
    mr = model.get('status','not-run')
    if mr == 'compiled':
        route = 'parametric-source' if 'source_model' in r else 'finite-source'
        scope = 'source-only'
    if mr == 'compiled':
        strict51.apply(pid, raw, lean, r)
    whole = r.get('strict51_check', {})
    interpreted = graph
    if (whole.get('status') == 'verified' and whole.get('audited')
            and whole.get('registry_sha256') == strict51.PIN
            and r.get('problem') == pid and whole.get('problem') == pid
            and whole.get('original_sha256') == hashlib.sha256(raw).hexdigest()
            and whole.get('submission_sha256') == receipt.get('submission_sha256')):
        if whole['assessment'] in ('scope', 'valid'):
            interpreted = whole['interpreted_graph']
            route, scope = 'mapped-manuscript', 'explicit-interpretation'
        if whole['assessment'] == 'valid' and whole['graph'] in STRICT:
            graph, scope = whole['graph'], 'reviewed-manuscript'
    public.update(review_route=route,review_scope=scope,
                  graph_under_interpretation=interpreted,
                  graph_with_contract=graph,source_compilation=mr,
                  fragment=p.get('kind') if p.get('status')=='proved' else None)
    return r


def has_extension_error(receipt):
    return (any(receipt.get(key,{}).get('status') in ('unverified','not-installed')
                for key in ('source_model','finite_check','partial_check'))
            or receipt.get('strict51_check',{}).get('status') == 'unverified'
            or (receipt.get('partial_check',{}).get('audited')
                and receipt.get('unified_check',{}).get('source_compilation') == 'compiled'
                and not receipt.get('strict51_check',{}).get('audited'))
            or receipt.get('restore_check',{}).get('graph') == 'unknown')


def summary(receipts):
    def dist(key):
        return dict(Counter(r.get('unified_check',{}).get(key,'not-run') for r in receipts))
    return {
        "scope_witness_counts": dict(Counter(
            r['strict51_check']['evidence']['scope_review']['kind']
            for r in receipts if r.get('strict51_check',{}).get('evidence',{}).get('scope_review',{}).get('status')=='verified')),
        "review_route_counts": dist("review_route"),
        "graph_by_applicable_contract": dist("graph_with_contract"),
        "graph_under_interpretation": dist("graph_under_interpretation"),
        "interpretation_review_counts": dict(Counter(
            r['strict51_check'].get('assessment','unverified') for r in receipts
            if 'strict51_check' in r)),
        "source_compilation_counts": dist("source_compilation"),
        "verified_partial_counts": dict(Counter(r['partial_check']['kind'] for r in receipts
                    if r.get('partial_check',{}).get('status')=='proved')),
        "extension_errors": [r['problem'] for r in receipts if has_extension_error(r)],
    }
