"""Cross-check the stopping sieve against direct enumeration at small depth."""
import collections, pathlib, subprocess, tempfile
here = pathlib.Path(__file__).resolve().parent

def stop(x):
    for t in range(201):
        q,r = divmod(x,3)
        if r == 0:
            return t
        x = 5*q + (3 if r == 2 else 0)
    raise ValueError("unresolved")

def seed(n):
    return 2*n+1-(n+2)//3

with tempfile.TemporaryDirectory() as tmp:
    src = pathlib.Path(tmp)/"check.cpp"
    src.write_text((here/"search.cpp").read_text().replace("depth=30","depth=12"))
    subprocess.run(["g++","-O3","-std=c++17",str(src),"-o",tmp+"/check"],check=True)
    lines = subprocess.check_output([tmp+"/check"],text=True).splitlines()
    brute = collections.Counter(stop(n) for n in range(3**12))
    assert dict(brute) == {int(t):int(c) for t,c,_ in (p.split() for p in lines[:-1]) if int(c)}
    print("All counts agree at depth 12.")
lines = (here/"results.txt").read_text().splitlines()
_,total,_,maximum,_,witness = lines[-1].split()
N = 3**30
assert int(total) == N
assert int(witness) < N and stop(int(witness)) == int(maximum)
left = N
for t,line in enumerate(lines[:-1]):
    k,count,remaining = map(int,line.split())
    assert k == t
    if t < 30:
        assert count == left//3
    left -= count
    assert left == remaining
assert left == 0 and t == int(maximum)
limit = 3*N//5
while seed(limit)>=N: limit-=1
while seed(limit+1)<N: limit+=1
print("Last label covered by scalar cutoff",limit,seed(limit),seed(limit+1))
print("Longest reported witness replayed",witness,maximum)
