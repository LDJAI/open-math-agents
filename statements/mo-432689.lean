import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Computability.TuringMachine.Computable

/-!
# The frog game on trees

Source: https://mathoverflow.net/questions/432689
Credit: @LDJAI

Can a deterministic polynomial-time algorithm decide whether all frogs can
reach the designated vertex of an arbitrary finite tree? This is the author's
explicit question about membership in P. The proposed positive polarity means
that either a proof or a refutation answers that question.

Initially each vertex carries one frog. A pile jumps its own size in tree
edges and lands on another occupied vertex. We label each frog with its
starting vertex to describe merges without choosing an order for the piles.
Input consists of a unary vertex count, the target's one-hot bit vector,
and the adjacency matrix in row-major order. Malformed inputs are rejected.
-/

namespace OMA.S_mo_432689

abbrev Pile (V : Type) := Multiset V × V

def initial {V : Type} (s : Multiset V) : Multiset (Pile V) :=
  s.map fun v => ({v}, v)

def Jump {V : Type} (d : V → V → ℕ) (before after : Multiset (Pile V)) : Prop :=
  ∃ (rest : Multiset (Pile V)) (a b : Multiset V) (u v : V),
    u ≠ v ∧ d u v = a.card ∧
    before = rest + {(a, u)} + {(b, v)} ∧ after = rest + {(a + b, v)}

def Wins {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : Prop :=
  let vertices := (Finset.univ : Finset (Fin n)).val
  Relation.ReflTransGen (Jump G.dist) (initial vertices) {(vertices, r)}

noncomputable def inputBits {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : List Bool := by
  classical
  exact List.replicate n true ++ [false] ++
    List.ofFn (fun v : Fin n => decide (v = r)) ++
    (List.ofFn fun u : Fin n => List.ofFn fun v : Fin n => decide (G.Adj u v)).flatten

def yesInstance (bits : List Bool) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (r : Fin n),
    bits = inputBits G r ∧ G.IsTree ∧ Wins G r

/-- Decide the tree game in deterministic polynomial time, with finite work alphabets. -/
theorem main :
    ∃ (f : List Bool → Bool)
      (M : Turing.TM2ComputableInPolyTime (fun s : List Bool => s) (fun b : Bool => [b]) f),
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ s, (f s = true ↔ yesInstance s) := by
  sorry

end OMA.S_mo_432689
