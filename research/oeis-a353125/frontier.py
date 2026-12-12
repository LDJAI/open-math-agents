"""Read the exact prefix summary from the C++ program on standard input."""
import sys
counts = {}
for line in sys.stdin:
    if line.startswith('summary '):
        _, index, first, second, total = line.split()
        counts[int(index)] = int(total)
# Power-of-two repeat parents are the only possible repeat inputs.
# At the sampled cutoff no power has an outstanding last exit.
novel = {}
forced = {}
for n in range(1, max(counts)+2):
    repeat = sum(total >= 2**(n-j) for j, total in counts.items() if j < n)
    novel[n] = counts.get(n, 0) - repeat - int(n == 1)
    assert novel[n] >= 0
    # Rebuild the visits in exponent order assuming no further novel
    # returns. Once a power is absent beyond the sampled support, every
    # still larger multiplier from a smaller exponent is also unavailable.
    forced[n] = int(n == 1) + novel[n] + sum(
        total >= 2**(n-j) for j, total in forced.items() if j < n)
    assert forced[n] == counts.get(n, 0)
    print(n, counts.get(n, 0), repeat, novel[n])
