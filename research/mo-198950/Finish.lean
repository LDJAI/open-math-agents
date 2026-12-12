import Gap
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Tactic.Linarith
namespace Quasi
open Cardinal
universe u v

theorem six (n : ℕ) (h : 6 ≤ n) : (n + 1) * (n + 1) < 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

theorem strict (A : Type u) (e : Fin 6 ↪ A) :
    #(Option A × Option A) < #(Set A) := by
  rw [mk_prod, lift_id, mk_option, mk_set]
  rcases finite_or_infinite A with h | h
  · let := Fintype.ofFinite A
    have g := Fintype.card_le_of_injective e e.injective
    rw [Fintype.card_fin] at g
    rw [mk_fintype, power_natCast]
    exact_mod_cast six _ g
  · rw [add_one_eq (aleph0_le_mk A), mul_eq_self (aleph0_le_mk A)]
    exact cantor _

variable {I : Type v}
abbrev Used (T : PredS (Tags I)) := {t // T t}

def forget (T : PredS (Tags I)) (p : Option (Used T) × Option (Used T)) : Code I :=
  (p.1.map Subtype.val, p.2.map Subtype.val)

theorem forgetOnto (T : PredS (Tags I)) (c : Code I) (hc : inside T c) :
    ∃ p, forget T p = c := by
  have aux : ∀ z : Option (Tags I), (∀ t, z = some t → T t) →
      ∃ u : Option (Used T), u.map Subtype.val = z := by
    rintro (_|t) h
    · exact ⟨none,rfl⟩
    · exact ⟨some ⟨t,h t rfl⟩,rfl⟩
  obtain ⟨a,ha⟩ := aux _ hc.1
  obtain ⟨b,hb⟩ := aux _ hc.2
  exact ⟨(a,b), Prod.ext ha hb⟩

abbrev Rich (T : PredS (Tags I)) := ∃ e : Fin 6 → Tags I,
  (∀ k, T (e k)) ∧ ∀ i j, e i = e j → i = j

theorem omission (T : PredS (Tags I)) (rows : Code I → PredS (Tags I)) :
    ∃ D : PredS (Tags I), Rich T → ∀ c, inside T c → ¬ ∀ t, T t → (D t ↔ rows c t) := by
  classical
  by_cases h : Rich T
  · obtain ⟨e,he,hj⟩ := h
    let f : Option (Used T) × Option (Used T) → Set (Used T) :=
      fun p t => rows (forget T p) t.val
    have ns : ¬ Function.Surjective f := fun hs =>
      (strict (Used T) ⟨fun k => ⟨e k,he k⟩,fun {i j} g => hj i j (congrArg Subtype.val g)⟩).not_ge
        (mk_le_of_surjective hs)
    unfold Function.Surjective at ns
    obtain ⟨S,hS⟩ := not_forall.mp ns
    refine ⟨fun t => ∃ ht : T t, (⟨t,ht⟩ : Used T) ∈ S, ?_⟩
    intro _ c hc eq
    obtain ⟨p,rfl⟩ := forgetOnto T c hc
    apply hS
    refine ⟨p, Set.ext fun t => ?_⟩
    exact (eq t.val t.property).symm.trans ⟨fun ⟨_,w⟩ => w,fun w => ⟨t.property,w⟩⟩
  · exact ⟨fun _ => False,fun x => (h x).elim⟩
end Quasi
