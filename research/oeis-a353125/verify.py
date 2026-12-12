"""Compare the proof interface byte for byte against pinned official source."""
from pathlib import Path
from hashlib import sha256
import sys
src = Path(sys.argv[1]).read_bytes()
assert sha256(src).hexdigest() == "5346dae2ddca5629ec70c605db73a9ad56b8e202b9ec3480f04fbbb12b05f9f4"
prefix, tail = src.split(b'theorem main : ')
decl = tail.split(b' := by')[0]
text = Path('Reduction.lean').read_bytes()
assert text.startswith(prefix)
assert text.split(b'def Claim : Prop :=\n  ')[1].startswith(decl + b'\n')
assert text.split(b'theorem target_iff_tail :\n    (')[1].startswith(decl+b')')
print("Pinned imports, namespace, definitions and target type match.")
