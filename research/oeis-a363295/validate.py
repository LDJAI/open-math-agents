import csv
from pathlib import Path
lean=Path('Partial.lean').read_text()
for t in ['sorry','admit','native_decide','axiom ','unsafe ','#eval']:assert t not in lean,t
report=Path('axioms.txt').read_text().splitlines()
assert len(report)==14 and all(s.endswith('[propext, Classical.choice, Quot.sound]') for s in report)
def rows(p):
 return [list(map(int,r)) for r in list(csv.reader(open(p)))[1:]]
u=rows('ext.csv')
assert [r[0] for r in u]==list(range(9,13))
assert sum(r[2] for r in u)==10162143
assert not any(r[6] for r in u)
r=rows('audit.csv')
assert [x[0] for x in r]==list(range(2,9))
assert r[-1][1:7]==[121387,228522136,159230342,69291794,165010895,0]
assert not any(x[6] for x in r)
print('Consistent results and axiom reports')
