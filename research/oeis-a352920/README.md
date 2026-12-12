# Growth of the successor at all-ones masks

**Partial result for [A352920](https://lefttosolve.com/p/oeis-a352920).** The Lean theorems below establish a square-root lower bound and isolate the remaining linear bound. This directory is for research only. There is no completed LTS submission here.

## Question

David Broadhurst's [OEIS A352920](https://oeis.org/A352920) asks about the greedy permutation [A109812](https://oeis.org/A109812). Write $b(0)=0$, $b(1)=1$. Each next value is the least unused positive integer sharing no set bit with its predecessor. At $b(n)=2^k-1$, put

$$N=2^k,\qquad m=b(n-1)/N,\qquad p=b(n+1)/N.$$

Both quotients are integers. The [pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/6ad749bd73a90bc40958caa05870b4e363569ced/statements/oeis-a352920.lean) by max-otc asks if $\max(m,p)>k$ for every $k>4$. This is stronger at those indices than the weak inequality in A352923.

## What Lean checked

* [Bound.lean](Bound.lean) proves $k<(2p+4)^2$ at every such occurrence, including the cases where the predecessor is larger. The proof works directly with the pinned definitions via a checked equality of the two sequence representations.
* [Growth.lean](Growth.lean) proves that for every $H$ and every $k\ge(2H+4)^2$, the all-ones mask occurs, its successor quotient exceeds $H$, and all the multiples $N,2N,\ldots,HN$ have already appeared.
* [Residual.lean](Residual.lean) proves an equivalence with the precise missing assertion below. The original target appears through its type. Neither the target nor the weaker open conjecture is taken as a fact.
* [Prefix.lean](Prefix.lean) certifies the triples for $k=5,6$ using kernel reduction. Their adjacent quotients are $(6,5)$ and $(6,7)$. A larger direct certificate for $k=7$ was killed with exit code 137 and is excluded.

## Argument

Let $F(x)$ be the value immediately after $x$. If $x$ is a submask of $y$, then $x$ occurs no later than $y$ by the submask property of the greedy sequence. Crucially, **$F(x)\le F(y)$ as integers**. At the earlier turn $F(y)$ was still unused, and disjointness from $y$ implies disjointness from $x$. This also holds for $x=0$.

For $S\subseteq\{0,\ldots,k-1\}$ let $x_S$ contain the bits outside $S$ among the first $k$. Write $F(x_S)=h_SN+u_S$ with $0\le u_S<N$. The successor comparison gives $0\le h_S\le p$ even if arbitrarily high values occurred elsewhere in the prefix. The set of bits of $u_S$ lies in $S$. The pair $(h_S,u_S)$ determines $S$ by injectivity. The visit order of the inputs reverses inclusion, while strict inclusion of the output masks at equal height forces the opposite order. Indeed those outputs are submasks, and their visit times are the input times plus one.

Apply the Boolean lattice obstruction with $H=p+1$ colors. For each color the sets whose low output equals the whole set form an antichain. The Lubell inequality supplies a rank $r\le 2H$ at which less than half the sets are unchanged, assuming $k\ge(2H+2)^2$. All changed sets inject into $H$ copies of the lower ranks, whose total capacity is at most half the rank under that same assumption. This contradiction proves the bound.

## Missing step and tests

For $k\ge6$ and $m\le k$, each integer $1\le q\le k$ with $k<(2q+4)^2$ must have a transition $t\to t+1$ with $1\le t$, $t+1<n$, $b(t)$ bitwise disjoint from $qN$, and $b(t+1)\ge qN$. Such a transition certifies the earlier appearance of $qN$ by greedy minimality. Conversely, the transition into $qN$ itself works. The small heights are covered by the proved bound. The unresolved range reaches $q=k$.

The submask-order argument alone has a sharp limitation. On the low inputs define $R(0)=1$ and, for $x>0$, put
$$R(x)=(\operatorname{popcount}(x)-1)N+(N-1-x).$$
For $k\ge3$ this is positive, injective and disjoint from its input. A strict increase of a nonzero submask raises the leading coefficient, and the smallest image of a singleton exceeds 1. Yet the all-ones image has quotient $k-1$. This refutes an attempt to prove the required successor threshold from these constraints alone. It does not describe the greedy sequence. Also, the actual $k=5$ case shows why the predecessor alternative matters.

[scan.cpp](scan.cpp) tests the real recurrence. The visited masks form a down-set including zero. Among completions of a partially specified disjoint mask, every completion is visited exactly when the bitwise largest one is visited. The search uses this test from the top bit down. It checked through **index 624,275,567** and computed its successor. No failure occurred for $5\le k\le26$. At $k=26$ the two quotients were 28 and 27. The [output](counts) columns are exponent, index, predecessor quotient, successor quotient and current search power divided by $N$. [independent.py](independent.py) uses a literal increasing scan through $k=10$ and separately checks the relaxed assignment. These runs are computational evidence.

## Reproduction and attribution

Use Lean 4.33.1 with the pinned project's Mathlib on LEAN_PATH. Run `bash verify.sh` in this directory. The script checks the Git blob IDs of both statements and the supporting reduction. The recorded build replaces the umbrella Mathlib import in the two statement files with narrower imports, preserving every definition and theorem body. A separate full-import run did not finish. Set `FULL_IMPORT=1` to retain the original imports. The canonical statement placeholders are present, and the [axiom checks](verification.txt) show only propext, Classical.choice and Quot.sound for the research results. For the long search run `g++ -O3 -std=c++17 scan.cpp -o scan && ./scan 26` and compare with `counts`.

The sequence foundations and prefix checker come from [eoin-or's A352923 reduction](https://github.com/lefttosolve2/open-math-agents/blob/6ad749bd73a90bc40958caa05870b4e363569ced/reductions/oeis-a352923.R1.lean). [Lattice.lean](Lattice.lean) extracts the abstract counting and mask lemmas from [JohannesDav's PR 260273](https://github.com/lefttosolve2/open-math-agents/pull/260273) under the [Apache license](LICENSE), with narrower imports and the sum-division rewrite expanded. That work studies earlier high excursions. The successor comparison here controls the specific neighbor in the question. No claim of priority or platform credit is made.
