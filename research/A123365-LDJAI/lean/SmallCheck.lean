import Density

namespace CubicResidueProgress.SmallCheck
open CubicResidueProgress OMA.S_oeis_a123365 CubeCounts

def count (q a : ℕ) := (q^(a+2)+correction q a) / denominator q

theorem count_eq {q : ℕ} (hq : q.Prime) (hs : q%3=2) (a : ℕ) :
    count q a = cubes (q^a) := by
  unfold count
  rw [←prime_power_formula hq hs a,Nat.mul_div_cancel_left]
  dsimp [denominator]; positivity

def checkLast (A B q r : ℕ) : Bool :=
  if r≤q ∨ r%3≠2 then true else
  (List.range 13).all fun b => decide (b<2 ∨ A*count r b≠B*r^b+2)

def checkExponent (p q a : ℕ) : Bool :=
  let A := (p+2)*count q a
  let B := p*q^a
  if a<2 ∨ A≤B then true else
  let t := A/(A-B)
  checkLast A B q t && checkLast A B q (t-1)

def checkSplit (p q : ℕ) : Bool :=
  if p%3≠1 ∨ ¬p.Prime then true else (List.range 19).all (checkExponent p q)

def checkInert (q : ℕ) : Bool :=
  if q<5 ∨ q%3≠2 ∨ ¬q.Prime then true else (List.range (2*q)).all (fun p => checkSplit p q)

def checkBlock (k : ℕ) : Bool := (List.range 32).all fun i => checkInert (32*k+i)

end CubicResidueProgress.SmallCheck
