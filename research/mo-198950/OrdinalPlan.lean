import Finish
import Mathlib.SetTheory.Ordinal.Family

namespace Quasi
open Cardinal Classical Ordinal
universe u v
noncomputable section
abbrev Pair (A : Type u) := Option A × Option A

/-- Only ordinal parameters. A finite table order or an infinite pairing.
In ZF the uniformly selected objects can be taken from L. -/
inductive Plan (A : Type u) : Type (u+1) where
  | table (lt : Set A → Set A → Prop) (wf : WellFounded lt) (fin : Finite A)
  | pair (enc : Pair A ↪ A)

def ordinalPlan (o : Ordinal.{u}) : Plan (Set.Iio o) := by
  classical
  let A := ↥(Set.Iio o)
  by_cases h : Finite A
  · exact .table WellOrderingRel IsWellFounded.wf h
  · letI : Infinite A := ⟨h⟩
    have le : #(Pair A) ≤ #A := by
      unfold Pair
      rw [mk_prod, Cardinal.lift_id, mk_option, add_one_eq (aleph0_le_mk A),
        mul_eq_self (aleph0_le_mk A)]
    exact .pair (Classical.choice le)

variable {A : Type u}
def diagonal (plan : Plan A) (rows : Pair A → Set A) : Set A :=
  match plan with
  | .table _ wf _ =>
    if h : ((Set.range rows)ᶜ).Nonempty then wf.min _ h else ∅
  | .pair enc => {a | ∃ p, enc p = a ∧ a ∉ rows p}

theorem avoids (plan : Plan A) (rows : Pair A → Set A) (e : Fin 6 ↪ A) (c : Pair A) :
    diagonal plan rows ≠ rows c := by
  cases plan with
  | table lt wf fin =>
    have non : ((Set.range rows)ᶜ).Nonempty := by
      by_contra hn
      have sur : Function.Surjective rows := by
        intro z
        by_contra hz
        exact hn ⟨z,hz⟩
      exact (strict A e).not_ge (mk_le_of_surjective sur)
    rw [diagonal, dif_pos non]
    exact fun he => (wf.min_mem _ non : _ ∉ Set.range rows) ⟨c,he.symm⟩
  | pair enc =>
    intro he
    have iff' : enc c ∈ diagonal (.pair enc) rows ↔ enc c ∉ rows c := by
      constructor
      · rintro ⟨p,h,d⟩
        exact enc.injective h ▸ d
      · exact fun d => ⟨c,rfl,d⟩
    rw [he] at iff'
    exact iff_not_self iff'

variable {I : Type v}

def moveCode {A : Type u} (T : PredS (Tags I)) (e : A ≃ Used T) (p : Pair A) : Code I :=
  forget T (p.1.map e, p.2.map e)

def liftDiag {A : Type u} (T : PredS (Tags I)) (e : A ≃ Used T) (plan : Plan A)
    (rows : Code I → PredS (Tags I)) : PredS (Tags I) :=
  fun t => ∃ a, (e a).val = t ∧ a ∈ diagonal plan (fun p b => rows (moveCode T e p) (e b).val)

theorem liftSpec {A : Type u} (T : PredS (Tags I)) (e : A ≃ Used T) (plan : Plan A)
    (rows : Code I → PredS (Tags I)) (rich : Rich T) (c : Code I) (hc : inside T c) :
    ¬ ∀ t, T t → (liftDiag T e plan rows t ↔ rows c t) := by
  obtain ⟨z,hz,hj⟩ := rich
  let seed : Fin 6 ↪ A := ⟨fun k => e.symm ⟨z k,hz k⟩,
    fun {i j} eq => hj i j (congrArg Subtype.val (e.symm.injective eq))⟩
  obtain ⟨⟨x,y⟩,rfl⟩ := forgetOnto T c hc
  let p : Pair A := (x.map e.symm,y.map e.symm)
  have hp : moveCode T e p = forget T (x,y) := by
    cases x <;> cases y <;> simp [moveCode,p]
  intro hx
  apply avoids plan (fun q b => rows (moveCode T e q) (e b).val) seed p
  apply Set.ext
  intro a
  change _ ↔ rows (moveCode T e p) (e a).val
  rw [hp, ← hx _ (e a).property]
  constructor
  · exact fun w => ⟨a,rfl,w⟩
  · rintro ⟨b,hb,w⟩
    exact e.injective (Subtype.ext hb) ▸ w

def coord (T : PredS (Tags I)) :
    ↥(Set.Iio (Ordinal.type (Subrel WellOrderingRel T))) ≃ Used T :=
  (Ordinal.enum (Subrel WellOrderingRel T)).toEquiv

def scheme (T : PredS (Tags I)) := liftDiag T (coord T) (ordinalPlan _)
theorem schemeSpec (T : PredS (Tags I)) (rows : Code I → PredS (Tags I)) (rich : Rich T) :
    ∀ c, inside T c → ¬ ∀ t, T t → (scheme T rows t ↔ rows c t) :=
  liftSpec T (coord T) (ordinalPlan _) rows rich
end
end Quasi
