"""Compare with statements/oeis-a364197.lean at the pinned upstream revision."""
from pathlib import Path
from hashlib import sha256
import re, sys
src = Path(sys.argv[1]).read_bytes()
assert sha256(src).hexdigest() == "84156b00e8e1ec0a4a96f9d4c14d8679ecddd6194db19a8e84469cf839e1e286"
preamble, theorem = src.split(b'theorem main :\n    ')
interface = preamble.split(b'import Mathlib\n')[1]
claim = theorem.split(b' := by')[0]
file = Path('RecordCriteria.lean').read_bytes()
assert file.count(interface) == 1
for name in ['ratio','record_spacing','record_control']:
    assert file.split(('theorem target_iff_'+name+' :\n    (').encode())[1].startswith(claim+b')')
assert file.split(b'theorem target_of_bounded_record_jumps ')[1].split(b' :\n    ',1)[1].startswith(claim+b' := by')
assert not re.search(rb'\b(sorry|admit|native_decide|axiom|unsafe)\b', file)
print('Original namespace, recurrence definitions, and all four occurrences of the goal match.')
print('Imports are narrowed. No proof of main is claimed.')
