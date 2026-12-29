"""A complete single-bus dispatch submission on the public parameter axes."""
import json
from .submit_profiles import dispatch_profile


def sample():
    profile = dispatch_profile()
    symbols = []
    for key, (words, axes, kind, sort, _) in profile.symbols.items():
        label, _, target = sort.partition(':')
        item = dict(id=key, meaning=words[0], axes=axes, kind=kind, sort=label)
        if target:
            item['target_axis'] = target
        symbols.append(item)
    def at(k, *idx):
        return ['at', k, *idx]
    def cost(q, c, x):
        return ['add', ['mul', q, ['powNat', x, 2]], ['mul', c, x]]
    base = at('base', 'i')
    delta, loss = at('delta', 'j'), at('shortage', 'j')
    response = ['add', at('base', at('responder')), delta]
    terms = [
        ['and', ['all', 'i', 'G', ['le', 0, base]],
                ['all', 'i', 'G', ['le', base, at('upper','i')]]],
        ['eq', ['sum', 'i', 'G', base], at('c')],
        ['all', 'j', 'K', ['and', ['le', 0, response],
            ['le', response, at('upper', at('responder'))], ['le', 0, loss],
            ['eq', ['add', delta, loss], at('base', at('failed', 'j'))]]],
        ['add', ['sum', 'i', 'G', cost(at('q','i'), at('linear','i'), base)],
                ['div', ['sum','j','K',cost(at('Q'), at('B'), loss)], ['size','K']]]
    ]
    rows = [r for r in profile.rows.values() if r[0] != 'input']
    return dict(version='formula-meaning-1', sense='min',
                axes={k: v[0][0] for k,v in profile.axes.items()}, symbols=symbols,
                formulas=[dict(id=f'r{i}', kind=row[0], meaning=row[1][0], expr=term)
                          for i,(row,term) in enumerate(zip(rows,terms,strict=True))])


if __name__ == '__main__':
    print(json.dumps(sample(), ensure_ascii=False, indent=2))
