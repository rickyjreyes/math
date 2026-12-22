"""Check all declared roots and fail on any unresolved dependency."""
import pathlib, re, sys
src = pathlib.Path('MathProofs/WindingBarriers.lean').read_text()
assert not re.search(r'\b(sorry|admit|axiom|unsafe|opaque)\b', src)
roots = {'ReyesMath.WindingBarriers.' + n for n in re.findall(r'^(?:lemma|theorem) (\w+)', src, re.M)}
assert len(roots) >= 10
log = pathlib.Path(sys.argv[1]).read_text()
found = set()
for n, d in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.S):
    assert set(map(str.strip, d.split(','))) <= {'propext','Classical.choice','Quot.sound'}, (n, d)
    found.add(n)
found.update(re.findall(r"'([^']+)' does not depend on any axioms", log))
assert found == roots, (roots-found, found-roots)
print('Audited all', len(roots), 'declared theorems', sorted(found))
