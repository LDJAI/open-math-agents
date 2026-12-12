import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Christian Hirsch's random chords, MO 95052

The color calculation and finite-horizon change of measure conditional on the
uncolored cuts. These results require no independence between cells hit by a
common line. The geometry of actually obtaining regular configurations, and
the infinite-horizon survival event, are separate questions.
-/

namespace RandomChords
noncomputable section

/-- Color mismatches at the two chord endpoints. -/
def extra (x y c : Bool) : ℕ :=
  (if c = x then 0 else 1) + (if c = y then 0 else 1)

/-- The two arcs between chord endpoints have k and l old color changes.
The endpoint colors x and y agree exactly when each arc has even parity. -/
structure Cut where
  k : ℕ
  l : ℕ
  x : Bool
  y : Bool
  active : 4 ≤ k + l
  left_parity : k % 2 = if x = y then 0 else 1
  right_parity : l % 2 = if x = y then 0 else 1

def Cut.left (s : Cut) (c : Bool) : ℕ := s.k + extra s.x s.y c

def Cut.right (s : Cut) (c : Bool) : ℕ := s.l + extra s.x s.y c

def live (n : ℕ) : ℕ := if 4 ≤ n then 1 else 0

def Cut.count (s : Cut) (c : Bool) : ℕ := live (s.left c) + live (s.right c)

/-- Number of favorable (color, daughter) pairs. -/
def Cut.total (s : Cut) : ℕ := s.count false + s.count true

theorem Cut.switch_counts (s : Cut) (c : Bool) :
    s.left c + s.right c = s.k + s.l + 2 * extra s.x s.y c ∧
      s.left c % 2 = 0 ∧ s.right c % 2 = 0 := by
  rcases s with ⟨k,l,x,y,ha,hk,hl⟩
  cases x <;> cases y <;> cases c <;>
    simp [left, right, extra] <;> split_ifs at hk hl <;> first | contradiction | omega

/-- How many chord colors keep one daughter with n inherited switches. -/
def ways (n : ℕ) : ℕ := if n < 2 then 0 else if n = 2 then 1 else 2

theorem ways_exact (n : ℕ) (x y : Bool) (h : n % 2 = if x = y then 0 else 1) :
    live (n + extra x y false) + live (n + extra x y true) = ways n := by
  cases x <;> cases y <;> simp [extra, live, ways] at * <;>
    split_ifs <;> omega

theorem Cut.total_eq (s : Cut) : s.total = ways s.k + ways s.l := by
  unfold total count left right
  rw [add_add_add_comm, ways_exact _ _ _ s.left_parity, ways_exact _ _ _ s.right_parity]

theorem Cut.bounds (s : Cut) : 2 ≤ s.total ∧ s.total ≤ 4 ∧
    (3 ≤ s.total ↔ 2 ≤ s.k ∧ 2 ≤ s.l ∧ 6 ≤ s.k + s.l) := by
  have hp := s.left_parity.trans s.right_parity.symm
  have ha := s.active
  rw [total_eq]
  unfold ways
  split_ifs <;> omega

/-- Conditional expected number of survivors, with a fair chord color. -/
def Cut.multiplier (s : Cut) : ℝ := s.total / (2 : ℝ)

theorem Cut.multiplier_bounds (s : Cut) :
    1 ≤ s.multiplier ∧ s.multiplier ≤ 2 ∧
    (3 / 2 ≤ s.multiplier ↔ 2 ≤ s.k ∧ 2 ≤ s.l ∧ 6 ≤ s.k + s.l) := by
  rw [← s.bounds.2.2]
  unfold multiplier
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
    exact_mod_cast s.bounds.1
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    norm_num
    exact_mod_cast s.bounds.2.1
  · rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast Iff.rfl

/-- An infinite tape of colors. Only its first n entries matter at horizon n. -/
abbrev Tape := ℕ → Bool

def prepend (c : Bool) (t : Tape) : Tape
  | 0 => c
  | n + 1 => t n

def tail (t : Tape) : Tape := fun j => t (j + 1)

def mean : ℕ → (Tape → ℝ) → ℝ
  | 0, f => f (fun _ => false)
  | n+1, f => (mean n (fun t => f (prepend false t)) +
               mean n (fun t => f (prepend true t))) / 2

theorem mean_add (n : ℕ) (f g : Tape → ℝ) :
    mean n (fun t => f t + g t) = mean n f + mean n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [mean, ih]
    ring

theorem mean_mul (n : ℕ) (a : ℝ) (f : Tape → ℝ) :
    mean n (fun t => a * f t) = a * mean n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [mean, ih]
    ring

/-- A tree conditional on the geometric cuts. At a hit, children are indexed
by color, then side. Inactive subtrees are arbitrary since their coefficient
is zero. A miss consumes one shared color without changing the cell. -/
inductive Tree (α : Type*) : ℕ → Type _ where
  | leaf (a : α) : Tree α 0
  | miss {n} (next : Tree α n) : Tree α (n+1)
  | hit {n} (s : Cut) (next : Bool → Bool → Tree α n) : Tree α (n+1)

variable {α : Type*} {n : ℕ}

/-- Sum a test function over the children kept under color c. -/
def Cut.pair (s : Cut) (c : Bool) (f : Bool → ℝ) : ℝ :=
  (live (s.left c) : ℝ) * f false + (live (s.right c) : ℝ) * f true

/-- Sum of a terminal statistic over surviving leaves, with one common
color per level. The argument z records the product of local multipliers. -/
def leaves (f : α → ℝ → ℝ) : {n : ℕ} → Tree α n → Tape → ℝ → ℝ
  | _, .leaf a, _, z => f a z
  | _, .miss u, t, z => leaves f u (tail t) z
  | _, .hit s u, t, z =>
      s.pair (t 0) fun side => leaves f (u (t 0) side) (tail t) (z * s.multiplier)

/-- Expectation along a single lineage, selecting a uniformly random favorable
(color, daughter) pair at each hit. -/
def spine (f : α → ℝ → ℝ) : {n : ℕ} → Tree α n → ℝ → ℝ
  | _, .leaf a, z => f a z
  | _, .miss u, z => spine f u z
  | _, .hit s u, z =>
      (s.pair false (fun side => spine f (u false side) (z * s.multiplier)) +
       s.pair true (fun side => spine f (u true side) (z * s.multiplier))) / s.total

theorem spine_probability (u : Tree α n) (z : ℝ) :
    spine (fun _ _ => 1) u z = 1 := by
  induction u generalizing z with
  | leaf => rfl
  | miss _ ih => exact ih z
  | hit s _ ih =>
    have hn : (s.total : ℝ) ≠ 0 := by
      have h : 0 < s.total := by have := s.bounds; omega
      positivity
    simp only [spine, Cut.pair, ih, mul_one]
    convert div_self hn using 2
    simp [Cut.total, Cut.count]

theorem transfer (u : Tree α n) (f : α → ℝ → ℝ) (z : ℝ) :
    spine (fun a w => w * f a w) u z =
      z * mean n (fun t => leaves f u t z) := by
  induction u generalizing z with
  | leaf => rfl
  | miss v ih =>
    simp only [spine, mean, leaves, show ∀ c t, tail (prepend c t) = t from fun _ _ => rfl, ih]
    ring
  | hit s v ih =>
    have hn : (s.total : ℝ) ≠ 0 := by
      have h : 0 < s.total := by have := s.bounds; omega
      positivity
    simp only [spine, mean, leaves, show ∀ c t, tail (prepend c t) = t from fun _ _ => rfl,
      show ∀ c t, prepend c t 0 = c from fun _ _ => rfl, Cut.pair, mean_add, mean_mul, ih]
    unfold Cut.multiplier
    field_simp


/-- Expected count of good leaves under shared fair colors equals the
spine expectation of the product of local multipliers times the indicator. -/
theorem good_leaf_identity (u : Tree α n) (good : α → Prop) [DecidablePred good] :
    mean n (fun t => leaves (fun a _ => if good a then 1 else 0) u t 1) =
    spine (fun a z => z * (if good a then 1 else 0)) u 1 := by
  simpa using (transfer u (fun a _ => if good a then 1 else 0) 1).symm

#print axioms Cut.switch_counts
#print axioms Cut.total_eq
#print axioms Cut.bounds
#print axioms Cut.multiplier_bounds
#print axioms spine_probability
#print axioms transfer
#print axioms good_leaf_identity

end
end RandomChords
