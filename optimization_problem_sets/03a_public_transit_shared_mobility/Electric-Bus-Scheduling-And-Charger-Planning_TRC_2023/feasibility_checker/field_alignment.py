import copy
import math
import re
class AlignmentError(ValueError):

    def __init__(self, message, **details):
        super().__init__(message)
        self.details = details

def _pointer(parts):
    return '/' + '/'.join((x.replace('~', '~0').replace('/', '~1') for x in parts))

def _structure(name):
    """Retain the explicit variable family and index tuple when bracketed."""
    name = name.strip()
    first = re.search('[\\[({]', name)
    if first is None:
        return None
    base, rest = (name[:first.start()].strip(), name[first.start():])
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
        if any((c in content for c in '[](){}')):
            return None
        tokens = [s.strip() for s in content.split(',')]
        if any((not s for s in tokens)):
            return None
        indices.extend(tokens)
        rest = rest[end + 1:]
    return (base, tuple(indices))

def _signature(name):
    structure = _structure(name)
    return '_'.join([structure[0]] + list(structure[1])) if structure else re.sub('\\s*_\\s*', '_', name.strip())

def _compatible(left, right):
    a, b = (_structure(left), _structure(right))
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
            yield (key, value)

def align_variable_values(ctx, expected_names, values, source='decision_values'):
    names = list(expected_names)
    expected = set(names)
    if len(expected) != len(names):
        raise AlignmentError('The rebuilt model has duplicate variable names; named submission is ambiguous.')
    rules = ctx.get('name_map', {}).get('variables', {})
    strict = ctx.get('strict_names', False)
    aliases = {}
    for name in names:
        aliases.setdefault(_signature(name), set()).add(name)
    result, changes, problems = ({}, [], [])
    leaves = [] if values == {} and (not names) else _leaves(values)
    for path, value in leaves:
        raw = path[-1]
        label = raw if len(path) == 1 else _pointer(path)
        explicit = [k for k in {label, raw} if k in rules]
        if explicit:
            choices = {rules[k] for k in explicit}
            rule = 'explicit_variable_map'
            if not choices <= expected:
                raise AlignmentError('Explicit variable target does not exist in this model.', source=label, targets=sorted(choices))
            ctx.setdefault('used_variable_rules', set()).update(explicit)
        elif len(path) == 1 and raw in expected:
            choices, rule = ({raw}, 'exact')
        else:
            choices = {raw} if raw in expected else set()
            rule = 'nested_or_format_alias' if len(path) > 1 else 'format_alias'
            if not strict:
                choices.update((n for n in aliases.get(_signature(raw), set()) if _compatible(raw, n)))
                for i in range(len(path) - 1):
                    suffix = path[i:]
                    assembled = suffix[0] + '[' + ','.join(suffix[1:]) + ']'
                    choices.update((n for n in aliases.get(_signature(assembled), set()) if _compatible(assembled, n)))
        if len(choices) != 1:
            problems.append({'source': label, 'reason': 'ambiguous' if choices else 'unknown', 'targets': sorted(choices)[:20]})
            continue
        target = next(iter(choices))
        if target in result:
            problems.append({'source': label, 'reason': 'duplicate_target', 'target': target})
            continue
        result[target] = value
        if label != target:
            changes.append({'source': label, 'target': target, 'rule': rule})
    if problems or set(result) != expected:
        raise AlignmentError('Submitted variable fields cannot be uniquely and completely aligned; no feasibility conclusion. Use --name-map for explicit names, and supply every decision value.', source=source, issues=problems[:30], issue_count=len(problems), missing_variables=sorted(expected - set(result))[:30], missing_count=len(expected - set(result)))
    ctx.setdefault('alignment_events', []).append({'source': source, 'variable_count': len(names), 'renamed_count': len(changes), 'mappings': changes[:100], 'mappings_truncated': len(changes) > 100})
    return result

def alignment_report(ctx):
    unused = set(ctx.get('name_map', {}).get('variables', {})) - ctx.get('used_variable_rules', set())
    if unused:
        raise AlignmentError('Explicit variable mappings were not used. Check source spelling or use fields JSON pointers for a dedicated policy/route schema.', unused_rules=sorted(unused))
    events = ctx.get('alignment_events', [])
    return {'mode': 'exact_names_and_explicit_mappings' if ctx.get('strict_names') else 'unique_syntactic_aliases_and_explicit_mappings', 'values_changed': False, 'index_offsets_applied': False, 'case_sensitive': True, 'field_mappings': ctx.get('field_mappings', []), 'variable_maps': events, 'renamed_variable_count': sum((x['renamed_count'] for x in events)), 'automatic_variable_alignment_applicable': bool(events), 'dedicated_schemas': 'Policy, route, and certificate structures retain their native schema; use explicit fields mapping for member names.'}
