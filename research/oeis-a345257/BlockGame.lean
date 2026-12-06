import Mathlib.Tactic

namespace HatBlocks

/-- The two bits at offset 2*y encode a rule's action upon seeing y.
Actions 0,1,2 select a position. Action 3 continues to a fresh triple. -/
def action (rule word : Nat) := (rule / 4 ^ word) % 4

def bit (word index : Nat) := (word / 2 ^ index) % 2

/-- One-block payoff, scaled by 20. The supplied continuation value is 7/20. -/
def cell (x y a b : Nat) : Nat :=
  if a = 3 then (if b = 3 then 7 else 10 * bit y b)
  else if b = 3 then 10 * bit x a else 20 * bit x a * bit y b

def sum8 (f : Nat → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

def row (a x b : Nat) := sum8 (fun y => cell x y (action a y) b)

def bestRow (a x : Nat) :=
  max (max (row a x 0) (row a x 1)) (max (row a x 2) (row a x 3))

def best (a : Nat) := sum8 (bestRow a)
def score (a b : Nat) := sum8 (fun x => row a x (action b x))

theorem sum8_mono {f g : Nat → Nat} (h : ∀ i, i < 8 → f i ≤ g i) :
    sum8 f ≤ sum8 g := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  unfold sum8
  omega

theorem score_le_best (a b : Nat) : score a b ≤ best a := by
  apply sum8_mono
  intro x _
  have h : action b x < 4 := Nat.mod_lt _ (by decide)
  generalize action b x = k at *
  interval_cases k <;> unfold bestRow <;> omega

end HatBlocks
