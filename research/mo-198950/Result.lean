import OrdinalPlan
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Data.Set.Finite.Basic

namespace Quasi
universe u v
noncomputable section
open Classical
def pick {A : Type v} (r : A → A → Prop) (wf : WellFounded r) : Selector A where
  first p := if h : (Set.ofPred p).Nonempty then some (wf.min _ h) else none
  mem := by
    intro p x e
    split at e
    · rename_i h
      have hh := wf.min_mem _ h
      exact (Option.some.inj e) ▸ hh
    · contradiction
  empty := by
    intro p e x hx
    split at e
    · contradiction
    · rename_i h
      exact h ⟨x,hx⟩

def makeFrame (I : Type v) [LinearOrder I] [WellFoundedLT I] : Frame I where
  lt := (· < ·)
  wf := wellFounded_lt
  cmp i j := (lt_trichotomy i j).elim (fun h => Or.inr (.inl h))
    (fun h => h.elim Or.inl (fun g => Or.inr (.inr g)))
  sel := pick WellOrderingRel (IsWellFounded.wf)
  selT := pick WellOrderingRel (IsWellFounded.wf)
  avoid := scheme
  escape := schemeSpec

theorem sixPoints {X : Type u} [Infinite X] (n : ℕ) : ∃ e : Fin n → X, Function.Injective e := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun {i} => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨x,hx⟩ := ((Set.finite_univ.image e) |> fun z => (show (Set.range e).Finite by simpa using z)).exists_notMem
    refine ⟨Fin.cons x e, ?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · intro h
      exact (hx ⟨_,h.symm⟩).elim
    · intro h
      exact (hx ⟨_,h⟩).elim
    · intro h
      exact congrArg Fin.succ (he h)

/-- The underlying set inequality in Lean's ambient logic.
See the paper argument for the choice-free realization of makeFrame. -/
theorem noPacking (X : Type u) [Infinite X] :
    ¬ ∃ f : Set X → Set X, Function.Injective f ∧
      ∀ a b, a ≠ b → (f a ∩ f b).Subsingleton := by
  obtain ⟨e,he⟩ := sixPoints (X := X) 6
  have bound : ¬ ∃ a : Ordinal.{u} → PredS X, ∀ i j, a i = a j → i = j := by
    rintro ⟨a,ha⟩
    exact not_injective_of_ordinal a (fun {i j} => ha i j)
  rintro ⟨f,hf,hs⟩
  apply impossible Classical.em (makeFrame Ordinal.{u}) bound ⟨e,fun _ _ z => he z⟩
    (fun _ _ h => funext fun x => propext (h x))
  exact ⟨f,fun _ _ z => hf z,fun a b h _ _ u v w z => hs a b h ⟨u,v⟩ ⟨w,z⟩⟩
end
end Quasi
#print axioms Quasi.noPacking
