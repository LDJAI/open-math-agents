import Mathlib.Computability.TuringMachine.Computable
import PermutationPenalty

/-! The exact threshold-decision question of Hauke Reddmann (MO 419290),
as an unproved proposition in a finite-alphabet Turing machine model.
The adjacent-pair costs are imported directly from the checked reduction. -/

namespace PermutationPenalty.Original

abbrev Word := List Bool
abbrev Language := Word → Prop

/-- A machine with a polynomial clock, with a finite alphabet on every stack. -/
def polytime (f : Word → Word) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime (id : Word → Word) (id : Word → Word) f,
    ∀ k : machine.tm.K, Finite (machine.tm.Γ k)

/-- Self-delimiting pair of binary strings. -/
def pair (x witness : Word) := List.replicate x.length false ++ true :: (x ++ witness)

def inNP (L : Language) : Prop :=
  ∃ (verify : Word → Word) (d : Nat), polytime verify ∧
    ∀ x, L x ↔ ∃ w : Word, w.length ≤ (x.length + 2)^d ∧ verify (pair x w) = [true]

def manyOne (A B : Language) : Prop :=
  ∃ f : Word → Word, polytime f ∧ ∀ x, A x ↔ B (f x)

def complete (L : Language) := inNP L ∧ ∀ A, inNP A → manyOne A L

/-- A vector of natural numbers, each represented by its number of zero bits
before a one separator. Valid permutation indices are bounded by input length.
Cutoffs above twice that length have the same answer as the capped cutoff. -/
def encode (π : List Nat) (b : Nat) : Word :=
  (b :: π).flatMap fun k => List.replicate k false ++ [true]

def targetLanguage (x : Word) : Prop :=
  ∃ (π : List Nat) (b : Nat), x = encode π b ∧ π.Perm (List.range π.length) ∧ cheap π b

/-- Unproved original claim. A theorem of this type would finish the pursuit. -/
def OriginalClaim : Prop := complete targetLanguage

#check OriginalClaim
end PermutationPenalty.Original
