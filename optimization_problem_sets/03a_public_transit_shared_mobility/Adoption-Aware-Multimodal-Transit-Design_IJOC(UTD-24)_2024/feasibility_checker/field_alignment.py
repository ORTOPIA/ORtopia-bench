"""Deterministic, value-preserving alignment of submitted solution fields.

Only syntactic aliases uniquely identified by the rebuilt model are inferred.
No answer lookup, zero filling, index shifts, case folding, or fuzzy matching.
"""
import copy
import math
import re


class AlignmentError(ValueError):
    def __init__(self, message, **details):
        super().__init__(message)
        self.details = details


def validate_name_map(value):
    if not isinstance(value, dict) or set(value) - {'variables', 'fields', 'auxiliary'}:
        raise AlignmentError('Name map must contain only variables, fields and/or auxiliary.')
    auxiliary = value.get('auxiliary', [])
    if (not isinstance(auxiliary, list) or any(not isinstance(v, str) or not v for v in auxiliary)
            or len(set(auxiliary)) != len(auxiliary)):
        raise AlignmentError('Auxiliary names must be a list of distinct nonempty strings.')
    for kind in ('variables', 'fields'):
        rules = value.get(kind, {})
        if not isinstance(rules, dict) or any(not isinstance(k, str) or not k or not isinstance(v, str) or not v for k, v in rules.items()):
            raise AlignmentError(kind + ' mapping must contain nonempty source-name: target-name strings.')
        if len(set(rules.values())) != len(rules):
            raise AlignmentError('Multiple explicit sources map to the same target in ' + kind)
    return value


def _pointer(parts):
    return '/' + '/'.join(x.replace('~', '~0').replace('/', '~1') for x in parts)


def _tokens(pointer):
    if not pointer.startswith('/') or re.search(r'~(?![01])', pointer):
        raise AlignmentError('Field paths must be JSON pointers beginning with /; escape ~ as ~0 and / as ~1.', path=pointer)
    return tuple(x.replace('~1', '/').replace('~0', '~') for x in pointer[1:].split('/'))


def _parent(root, parts):
    item = root
    for key in parts[:-1]:
        if isinstance(item, list):
            if not re.fullmatch(r'0|[1-9][0-9]*', key) or int(key) >= len(item):
                raise AlignmentError('Invalid array index in field mapping.', path=_pointer(parts))
            item = item[int(key)]
        elif isinstance(item, dict) and key in item:
            item = item[key]
        else:
            raise AlignmentError('Field mapping parent does not exist.', path=_pointer(parts))
    if not isinstance(item, dict):
        raise AlignmentError('Field mapping must rename an object member, not move or reorder array elements.', path=_pointer(parts))
    return item


def apply_field_map(candidate, mapping, ctx):
    """Move explicitly named members simultaneously without changing values.

    Target parent objects must already exist. Nested/overlapping moves and
    replacement of any existing field are rejected, even if values agree.
    """
    rules = mapping.get('fields', {})
    if not rules:
        return candidate
    parsed = [(_tokens(s), _tokens(t)) for s, t in rules.items()]
    paths = [p for pair in parsed for p in pair]
    for i, a in enumerate(paths):
        for b in paths[i+1:]:
            if a == b or a[:len(b)] == b or b[:len(a)] == a:
                raise AlignmentError('Field mappings must not overlap, overwrite, or move a parent and its child together.')
    output = copy.deepcopy(candidate)
    operations = []
    for source, target in parsed:
        origin = _parent(output, source)
        dest = _parent(output, target)
        if source[-1] not in origin:
            raise AlignmentError('Explicit source field is missing.', source=_pointer(source))
        if target[-1] in dest:
            raise AlignmentError('Explicit target field already exists; refusing overwrite.', target=_pointer(target))
        operations.append((origin, source[-1], dest, target[-1]))
    for origin, key, dest, target in operations:
        dest[target] = origin.pop(key)
    ctx['field_mappings'] = [{'source': s, 'target': t, 'rule': 'explicit_json_pointer'} for s, t in list(rules.items())[:100]]
    ctx['field_mapping_count'] = len(rules)
    return output


def _structure(name):
    """Retain the explicit variable family and index tuple when bracketed."""
    name = name.strip()
    first = re.search(r'[\[({]', name)
    if first is None:
        return None
    base, rest = name[:first.start()].strip(), name[first.start():]
    if base.endswith('_'):
        base = base[:-1]
    if not base:
        return None
    indices = []
    while rest:
        rest = rest.strip()
        if not rest:
            break
        close = {'[': ']', '(': ')', '{': '}'}.get(rest[0])
        if close is None:
            return None
        end = rest.find(close)
        if end < 0:
            return None
        content = rest[1:end]
        if any(c in content for c in '[](){}'):
            return None
        tokens = [s.strip() for s in content.split(',')]
        if any(not s for s in tokens):
            return None
        indices.extend(tokens)
        rest = rest[end+1:]
    return base, tuple(indices)


def _signature(name):
    structure = _structure(name)
    return '_'.join([structure[0]] + list(structure[1])) if structure else re.sub(r'\s*_\s*', '_', name.strip())


def _compatible(left, right):
    a, b = _structure(left), _structure(right)
    # Never flatten two explicit tuples into an apparent match: North_Hub is
    # one index, not the pair North,Hub. Underscore-only names have no declared
    # dimension boundary and can use the unique format alias.
    return not (a and b) or a == b


def _leaves(values, path=()):
    if not isinstance(values, dict) or not values:
        raise AlignmentError('Variable values must be a nonempty object. Arrays require an explicit indexed object; indices are never guessed.', path=_pointer(path))
    for name, value in values.items():
        if not isinstance(name, str) or not name:
            raise AlignmentError('Variable names must be nonempty strings.')
        key = path + (name,)
        if isinstance(value, dict):
            yield from _leaves(value, key)
        elif type(value) not in (int, float) or not math.isfinite(value):
            raise AlignmentError('Every submitted variable must be a finite number (not a string, Boolean, null, or array).', path=_pointer(key))
        else:
            yield key, value


def alignment_options(candidate, name_map, strict_names):
    """Apply field moves only inside the submitted decision payload.

    Keep identity, score, and model selection separate from variable aliases.
    Dedicated verifiers must not switch branches because a map was supplied.
    """
    mapping = validate_name_map(name_map if name_map is not None else {})
    for src, dst in mapping.get('fields', {}).items():
        a, b = _tokens(src), _tokens(dst)
        roots = ('decisions', 'variables', 'decision_values', 'primal_values', 'all_variable_values')
        if min(len(a), len(b)) < 2 or a[0] != b[0] or a[0] not in roots:
            raise AlignmentError('Field names must stay inside the same decision payload.', source=src, target=dst)
        protected = {'schema_version', 'instance_sha256', 'instance_id', 'problem_id', 'template',
                     'objective', 'objective_value', 'status', 'objective_sense', 'representation'}
        if protected.intersection(a[1:] + b[1:]):
            raise AlignmentError('Cannot remap identity, status or objective fields.', source=src, target=dst)
    options = dict(strict_names=strict_names, variable_rules=mapping.get('variables', {}),
                   auxiliary_names=set(mapping.get('auxiliary', [])))
    return apply_field_map(candidate, mapping, options), options


def variable_rules(ctx):
    return ctx.get('variable_rules', ctx.get('name_map', {}).get('variables', {}))


def align_variable_values(ctx, expected_names, values, source='decision_values'):
    names = list(expected_names)
    expected = set(names)
    if len(expected) != len(names):
        raise AlignmentError('The rebuilt model has duplicate variable names; named submission is ambiguous.')
    rules = variable_rules(ctx)
    auxiliary = ctx.get('auxiliary_names', set())
    strict = ctx.get('strict_names', False)
    explicit_targets = set(rules.values()) if auxiliary else set()
    aliases = None

    def candidates(label):
        nonlocal aliases
        if aliases is None:
            # Exact submissions do not need a second index over the whole model.
            aliases = {}
            for name in names:
                sig = _signature(name)
                if sig not in aliases:
                    aliases[sig] = name
                elif isinstance(aliases[sig], str):
                    aliases[sig] = [aliases[sig], name]
                else:
                    aliases[sig].append(name)
        matches = aliases.get(_signature(label), ())
        if isinstance(matches, str):
            matches = (matches,)
        return (n for n in matches if _compatible(label, n))

    result, changes, problems = {}, [], []
    counts = {}
    seen_count = renamed = 0

    def issue(reason, **details):
        counts[reason] = counts.get(reason, 0) + 1
        if len(problems) < 30:
            problems.append(dict(reason=reason, **details))

    leaves = [] if values == {} and not names else _leaves(values)
    for path, value in leaves:
        seen_count += 1
        raw = path[-1]
        label = raw if len(path) == 1 else _pointer(path)
        explicit = [k for k in {label, raw} if k in rules] if rules else []
        if explicit:
            choices = {rules[k] for k in explicit}
            rule = 'explicit_variable_map'
            if not choices <= expected:
                raise AlignmentError('Explicit variable target does not exist in this model.', source=label, targets=sorted(choices))
            ctx.setdefault('used_variable_rules', set()).update(explicit)
        elif len(path) == 1 and raw in expected:
            choices, rule = {raw}, 'exact'
        else:
            choices = {raw} if raw in expected else set()
            rule = 'nested_or_format_alias' if len(path) > 1 else 'format_alias'
            if not strict:
                choices.update(candidates(raw))
                for i in range(len(path)-1):
                    suffix = path[i:]
                    # A JSON key is one index. Never split a comma inside it.
                    if any(re.search(r'[][(){},]', key) for key in suffix):
                        continue
                    assembled = suffix[0] + '[' + ','.join(suffix[1:]) + ']'
                    choices.update(candidates(assembled))
        if label in auxiliary:
            # A colliding source can be set aside only if another explicit
            # source supplies the exact same target. Completeness and unused
            # rules are still checked after processing the entire mapping.
            if explicit or (choices and not (choices == {label} and label in explicit_targets)) or (strict and not choices and any(candidates(raw))):
                raise AlignmentError('A decision cannot be omitted as auxiliary.', source=label)
            ctx.setdefault('used_auxiliary', set()).add(label)
            continue
        if len(choices) != 1:
            issue('ambiguous' if choices else 'unknown', source=label, targets=sorted(choices)[:20])
            continue
        target = next(iter(choices))
        if target in result:
            issue('duplicate_target', source=label, target=target)
            continue
        result[target] = value
        if label != target:
            renamed += 1
            if len(changes) < 100:
                changes.append(dict(source=label, target=target, rule=rule))
    missing = len(expected) - len(result)
    if problems or missing:
        from heapq import nsmallest
        sample = nsmallest(30, (n for n in names if n not in result))
        raise AlignmentError(
            f'Variable alignment incomplete: {len(result)}/{len(names)} matched, {missing} missing, '
            f'{counts.get("unknown", 0)} unknown, {counts.get("ambiguous", 0)} ambiguous, '
            f'{counts.get("duplicate_target", 0)} duplicate. Use --name-map for explicit names. '
            'Every decision value is required.',
            source=source, expected_count=len(names), submitted_count=seen_count, matched_count=len(result),
            auxiliary_count=len(ctx.get('used_auxiliary', ())), issue_counts=counts, issues=problems, issue_count=sum(counts.values()),
            issues_truncated=sum(counts.values()) > len(problems), missing_variables=sample,
            missing_count=missing, missing_truncated=missing > len(sample), strict_names=strict,
            renamed_count=renamed, mappings=changes[:30], values_changed=False)
    ctx.setdefault('alignment_events', []).append({'source': source, 'variable_count': len(names),
        'renamed_count': renamed, 'mappings': changes, 'mappings_truncated': renamed > len(changes)})
    return result


def alignment_report(ctx):
    auxiliary = ctx.get('auxiliary_names', set())
    unused_auxiliary = auxiliary - ctx.get('used_auxiliary', set())
    if unused_auxiliary:
        raise AlignmentError('Unrecognized auxiliary names.', unused_count=len(unused_auxiliary),
                             unused_auxiliary=sorted(unused_auxiliary)[:30])
    unused = set(variable_rules(ctx)) - ctx.get('used_variable_rules', set())
    if unused:
        raise AlignmentError('Explicit variable mappings were not used. Check source spelling or use fields JSON pointers for a dedicated policy/route schema.', unused_rules=sorted(unused)[:30], unused_count=len(unused))
    events = ctx.get('alignment_events', [])
    return {'mode': 'exact_names_and_explicit_mappings' if ctx.get('strict_names') else 'unique_syntactic_aliases_and_explicit_mappings',
            'fixed_proofs': ctx.get('fixed_proofs', []), 'auxiliary_count': len(auxiliary), 'auxiliary_names': sorted(auxiliary)[:30],
            'values_changed': False, 'index_offsets_applied': False, 'case_sensitive': True,
            'field_mapping_count': ctx.get('field_mapping_count', 0), 'field_mappings': ctx.get('field_mappings', []), 'variable_maps': events,
            'renamed_variable_count': sum(x['renamed_count'] for x in events),
            'automatic_variable_alignment_applicable': bool(events),
            'dedicated_schemas': 'Policy, route, and certificate structures retain their native schema; use explicit fields mapping for member names.'}
