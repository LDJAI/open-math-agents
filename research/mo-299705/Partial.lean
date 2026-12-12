import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Subprogressions of MO 299705 with arbitrarily many large prime divisors

Partial result only. The definition below is copied verbatim from the LTS statement.
-/
namespace OMA.S_mo_299705

def f (m : ℕ) : ℕ :=
  (2 * m) ^ (2 * m + 1) + m ^ (2 * m + 1) * (2 * m + 1) ^ m + (2 * m + 1) ^ (2 * m)

end OMA.S_mo_299705

namespace LDJAI.MO299705
open OMA.S_mo_299705

/-- Keep the exponent parameter a separate from the base parameter x. -/
def frozen (a x : ℕ) : ℕ :=
  (2*x)^(2*a+1) + x^(2*a+1)*(2*x+1)^a + (2*x+1)^(2*a)

theorem frozen_gt {x : ℕ} (hx : 0 < x) (a : ℕ) : 1 < frozen a x := by
  unfold frozen
  have h : 2*x ≤ (2*x)^(2*a+1) := Nat.le_self_pow (by omega) _
  omega

theorem frozen_mod {p x y : ℕ} (h : x ≡ y [MOD p]) (a : ℕ) :
    frozen a x ≡ frozen a y [MOD p] := by
  have t := h.mul_left 2
  have u := t.add_right 1
  exact ((t.pow _).add ((h.pow _).mul (u.pow _))).add (u.pow _)

theorem base_unit {p a x : ℕ} (hp : p.Prime) (hd : p ∣ frozen a x) : ¬ p ∣ x := by
  intro h
  have he := (frozen_mod h.modEq_zero_nat a).symm.trans hd.modEq_zero_nat
  have : p ∣ frozen a 0 := Nat.modEq_zero_iff_dvd.mp he
  simp [frozen, hp.ne_one] at this

theorem next_unit {p a x : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hd : p ∣ frozen a x) : ¬ p ∣ 2*x+1 := by
  intro h
  have d₁ : p ∣ x^(2*a+1)*(2*x+1)^a := dvd_mul_of_dvd_right (dvd_pow h ha.ne') _
  have d₂ : p ∣ (2*x+1)^(2*a) := dvd_pow h (by omega)
  have d₃ : p ∣ (2*x)^(2*a+1) := (Nat.dvd_add_left d₁).mp ((Nat.dvd_add_left d₂).mp hd)
  have d₄ := hp.dvd_of_dvd_pow d₃
  exact hp.not_dvd_one ((Nat.dvd_add_right d₄).mp h)

theorem exp_transfer {p u v e j : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u)
    (hv : v ≡ u [MOD p]) (hj : e ≤ j) (he : j ≡ e [MOD p-1]) :
    v ^ j ≡ u ^ e [MOD p] := by
  have hfer := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hu).symm
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hj).mp he.symm
  have eq : j = (p-1)*k+e := by omega
  refine (hv.pow j).trans ?_
  rw [eq, pow_add, pow_mul]
  simpa using (hfer.pow k).mul_right (u^e)

theorem transfer {p a x m : ℕ} (hp : p.Prime) (ha : 0 < a) (hx : 2 ∣ x)
    (hd : p ∣ frozen a x) (hle : a ≤ m) (hb : m ≡ x [MOD p])
    (he : m ≡ a [MOD p-1]) : p ∣ f m := by
  have d := base_unit hp hd
  have dn := next_unit hp ha hd
  have d₂ : ¬ p ∣ 2*x := fun h => (hp.dvd_mul.mp h).elim (fun t => d (t.trans hx)) d
  have h₁ := hb.mul_left 2
  have h₂ := h₁.add_right 1
  have h₃ := he.mul_left 2
  have h₄ := h₃.add_right 1
  have z : f m ≡ frozen a x [MOD p] :=
    ((exp_transfer hp d₂ h₁ (by omega) h₄).add
      ((exp_transfer hp d hb (by omega) h₄).mul (exp_transfer hp dn h₂ hle he))).add
        (exp_transfer hp dn h₂ (by omega) h₃)
  exact Nat.modEq_zero_iff_dvd.mp (z.trans hd.modEq_zero_nat)

theorem large_factor (B a D : ℕ) (ha : 0 < a) (hD : 0 < D) :
    ∃ p b E : ℕ, p.Prime ∧ B < p ∧ 0 < E ∧ D ∣ E ∧ a ≤ b ∧ b ≡ a [MOD D] ∧
      ∀ n : ℕ, b ≤ n → n ≡ b [MOD E] → p ∣ f n := by
  let x := 2 * (D * Nat.factorial B)
  have xp : 0 < x := Nat.mul_pos (by decide) (Nat.mul_pos hD (Nat.factorial_pos _))
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (frozen_gt xp a))
  have hn := base_unit hp hd
  have lt : B < p := by
    by_contra! h
    exact hn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) D) 2)
  let L := D*(p-1)
  have posL : 0 < L := Nat.mul_pos hD (by have := hp.two_le; omega)
  have cp : p.Coprime L := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    rcases hp.dvd_mul.mp h with d | d
    · exact hn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d _) _)
    · have := hp.two_le
      have := Nat.le_of_dvd (show 0 < p-1 by omega) d
      omega
  let z := Nat.chineseRemainder cp x a
  let E := p*L
  have posE : 0 < E := Nat.mul_pos hp.pos posL
  let b := E*a+z.val
  have le : a ≤ b := le_trans (Nat.le_mul_of_pos_left a posE) (Nat.le_add_right _ _)
  have dL : L ∣ E := dvd_mul_left _ _
  have dp : p ∣ E := dvd_mul_right _ _
  have dD : D ∣ L := dvd_mul_right _ _
  have hz : b ≡ z.val [MOD E] := Nat.ModEq.modulus_mul_add
  have hl : b ≡ a [MOD L] := (hz.of_dvd dL).trans z.property.2
  refine ⟨p,b,E,hp,lt,posE,dD.trans dL,le,hl.of_dvd dD,?_⟩
  intro n nb h
  exact transfer hp ha (dvd_mul_right 2 _) hd (le.trans nb)
    (((h.trans hz).of_dvd dp).trans z.property.1)
    (((h.of_dvd dL).trans hl).of_dvd (dvd_mul_left _ _))

/-- Inside every progression choose a subprogression on which the same k
distinct primes above B divide every value. -/
theorem many_factors (B k a D : ℕ) (ha : 0 < a) (hD : 0 < D) :
    ∃ (s : Finset ℕ) (b E : ℕ), s.card = k ∧ 0 < E ∧ D ∣ E ∧ a ≤ b ∧ b ≡ a [MOD D] ∧
      ∀ p ∈ s, Nat.Prime p ∧ B < p ∧ ∀ n : ℕ, b ≤ n → n ≡ b [MOD E] → p ∣ f n := by
  induction k with
  | zero =>
    exact ⟨∅,a,D,rfl,hD,dvd_refl _,le_rfl,Nat.ModEq.refl _,by simp⟩
  | succ k ih =>
    obtain ⟨s,b,E,hs,he,de,ab,ba,h⟩ := ih
    obtain ⟨p,c,F,hp,hb,hf,ef,bc,cb,g⟩ :=
      large_factor (max B (s.sup id)) b E (ha.trans_le ab) he
    have gt : s.sup id < p := (le_max_right _ _).trans_lt hb
    have fresh : p ∉ s := fun hmem => gt.not_ge (Finset.le_sup (f := id) hmem)
    refine ⟨insert p s,c,F,by rw [Finset.card_insert_of_notMem fresh, hs],hf,
      de.trans ef,ab.trans bc,(cb.of_dvd de).trans ba,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨hp,(le_max_left _ _).trans_lt hb,g⟩
    obtain ⟨pr,lt,u⟩ := h q hq
    exact ⟨pr,lt,fun n cn nc => u n (bc.trans cn) ((nc.of_dvd ef).trans cb)⟩

theorem composite_progression (B a D : ℕ) (ha : 0 < a) (hD : 0 < D) :
    ∃ b E : ℕ, 0 < E ∧ D ∣ E ∧ a ≤ b ∧ b ≡ a [MOD D] ∧
      ∀ t : ℕ, ¬ (f (b + E*t)).Prime ∧ ∃ p : ℕ, Nat.Prime p ∧ B < p ∧ p ∣ f (b + E*t) := by
  obtain ⟨s,b,E,hs,he,de,ab,ba,h⟩ := many_factors B 2 a D ha hD
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  refine ⟨b,E,he,de,ab,ba,?_⟩
  intro t
  have u : b + E*t ≡ b [MOD E] := by rw [add_comm]; exact Nat.ModEq.modulus_mul_add
  have dp := (h p hp).2.2 _ (Nat.le_add_right _ _) u
  have dq := (h q hq).2.2 _ (Nat.le_add_right _ _) u
  refine ⟨?_,p,(h p hp).1,(h p hp).2.1,dp⟩
  intro prime
  exact ne (((prime.eq_one_or_self_of_dvd p dp).resolve_left (h p hp).1.ne_one).trans
    ((prime.eq_one_or_self_of_dvd q dq).resolve_left (h q hq).1.ne_one).symm)

/-- A square-zero increment has an exact first-order power formula. -/
lemma linear_pow {R : Type} [CommRing R] (w : R) (hw : w^2 = 0) (e : ℕ) :
    (1+w)^e = 1 + (e:R)*w := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (e:R) * hw

lemma shift_base {R : Type} [CommRing R] {x z : R} (hz : z^2 = 0)
    (hx : 3*x*z = -z) (m : ℕ) (hm : (m:R) = x) :
    (x+3*z)^m = x^m * (1+3*z) ∧
    (2*(x+3*z))^m = (2*x)^m * (1+3*z) ∧
    (2*(x+3*z)+1)^m = (2*x+1)^m * (1-6*z) := by
  have h₁ : x+3*z = x*(1-9*z) := by linear_combination 3 * hx
  have h₂ : 2*(x+3*z)+1 = (2*x+1)*(1+18*z) := by linear_combination -12 * hx
  have h₃ : (1-9*z)^m = 1+3*z := by
    rw [sub_eq_add_neg,linear_pow _ (by linear_combination 81 * hz),hm]
    linear_combination -3 * hx
  have h₄ : (1+18*z)^m = 1-6*z := by
    rw [linear_pow _ (by linear_combination 324 * hz),hm]
    linear_combination 6 * hx
  constructor
  · rw [h₁,mul_pow,h₃]
  constructor
  · rw [h₁,← mul_assoc,mul_pow,h₃]
  · rw [h₂,mul_pow,h₄]

lemma square_shift {R : Type} [CommRing R] {x z A B C : R} (hz : z^2 = 0)
    (hx : 3*x*z = -z) (ha : z*A = z) (hb : z*B = z) (hc : z*C = z) :
    (A*(1+3*z))^2*(2*(x+3*z)) +
    (B*(1+3*z))^2*(x+3*z)*(C*(1-6*z)) + (C*(1-6*z))^2 + 7*z =
    A^2*(2*x) + B^2*x*C + C^2 := by
  have a : (A*(1+3*z))^2*(2*(x+3*z)) = A^2*(2*x)+2*z := by
    have ea : A*(1+3*z) = A+3*z := by linear_combination 3*ha
    rw [ea]
    have aa : (A+3*z)^2 = A^2+6*z := by linear_combination 6*ha + 9*hz
    rw [aa]
    linear_combination 6*(A+1)*ha + 4*hx + 36*hz
  have b : (B*(1+3*z))^2*(x+3*z) = B^2*x+z := by
    have eb : B*(1+3*z) = B+3*z := by linear_combination 3*hb
    rw [eb]
    have bb : (B+3*z)^2 = B^2+6*z := by linear_combination 6*hb + 9*hz
    rw [bb]
    linear_combination 3*(B+1)*hb + 2*hx + 18*hz
  have c : C*(1-6*z) = C-6*z := by linear_combination -6*hc
  rw [a,b,c]
  linear_combination -6*x*(B+1)*hb - 2*hx - 11*hc + 30*hz

lemma shape (m N : ℕ) : (f m : ZMod N) =
    ((2*(m:ZMod N))^m)^2*(2*m) + ((m:ZMod N)^m)^2*m*((2*(m:ZMod N)+1)^m) +
    ((2*(m:ZMod N)+1)^m)^2 := by
  unfold f
  push_cast
  rw [pow_succ,pow_succ,mul_comm 2 m,pow_mul,pow_mul,pow_mul]

lemma frozen_shift {p k m d a b : ℕ} (hp : p.Prime) (hd : p^k*(p-1) ∣ d)
    (hu : ¬p ∣ a) (h : b ≡ a [MOD p]) :
    (b : ZMod (p^(k+1)))^(m+3*d) = (b : ZMod (p^(k+1)))^m := by
  have hb : ¬p ∣ b := fun j => hu ((h.dvd_iff (dvd_refl p)).mp j)
  have co := ((hp.coprime_iff_not_dvd.mpr hb).symm).pow_right (k+1)
  have ht : (p^(k+1)).totient ∣ 3*d := by
    rw [Nat.totient_prime_pow hp (by omega),Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨r,hr⟩ := ht
  have hw := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient co)
  push_cast at hw
  rw [hr,pow_add _ m,pow_mul,hw,one_pow,mul_one]

lemma annihilate {p k d a b : ℕ} (hd : p^k ∣ d) (h : a ≡ b [MOD p]) :
    (d:ZMod (p^(k+1)))*a = (d:ZMod (p^(k+1)))*b := by
  rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff,pow_succ]
  exact (h.mul_left' d).of_dvd (Nat.mul_dvd_mul hd (dvd_refl p))

lemma unit_action {p k m d a : ℕ} (hp : p.Prime) (hd : p^k ∣ d) (he : p-1 ∣ m)
    (hu : ¬p ∣ a) : (d:ZMod (p^(k+1)))*(a:ZMod (p^(k+1)))^m = d := by
  have eq : a^m ≡ 1 [MOD p] := by
    obtain ⟨j,rfl⟩ := he
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hu).symm).pow j
  simpa using annihilate hd eq

theorem difference {p k m d : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (hk : 0 < k)
    (hd : p^k*(p-1) ∣ d) (he : p-1 ∣ m) (hr : p ∣ 3*m+1) :
    f (m+3*d) + 7*d ≡ f m [MOD p^(k+1)] := by
  have hd' := (dvd_mul_right (p^k) (p-1)).trans hd
  have pd := (dvd_pow_self p hk.ne').trans hd'
  have hm : ¬p ∣ m := fun h => hp.not_dvd_one
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right h 3)).mp hr)
  have ht : ¬p ∣ 2*m := fun h => (hp.dvd_mul.mp h).elim
    (fun q => (Nat.le_of_dvd (by decide : 0 < 2) q).not_gt hp₂) hm
  have hn : ¬p ∣ 2*m+1 := by
    intro h
    apply hm
    simpa only [show 3*m+1-(2*m+1) = m by omega] using Nat.dvd_sub hr h
  have hv : m+3*d ≡ m [MOD p] := Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right pd _)
  have v₁ := frozen_shift (m:=m) hp hd ht (hv.mul_left 2)
  have v₂ := frozen_shift (m:=m) hp hd hm hv
  have v₃ := frozen_shift (m:=m) hp hd hn ((hv.mul_left 2).add_right 1)
  have a := unit_action hp hd' he ht
  have b := unit_action hp hd' he hm
  have c := unit_action hp hd' he hn
  push_cast at v₁ v₂ v₃ a b c
  let R := ZMod (p^(k+1))
  have hz : (d:R)^2 = 0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,pow_succ,pow_two]
    exact Nat.mul_dvd_mul hd' pd
  have hx : 3*(m:R)*d = -(d:R) := by
    have hh := annihilate hd' hr.modEq_zero_nat
    push_cast at hh
    linear_combination hh
  obtain ⟨y₁,y₂,y₃⟩ := shift_base hz hx m rfl
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add,shape,shape]
  push_cast
  rw [v₁,v₂,v₃,y₁,y₂,y₃]
  exact square_shift hz hx a b c

lemma solve_linear {p A : ℕ} (hp : p.Prime) (ha : 0 < A) (ha' : A < p) (r : ℕ) :
    ∃ t : ℕ, A*((p-1)*t) ≡ r [MOD p] := by
  have cp : p.Coprime (A*(p-1)) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have := hp.two_le
    rcases hp.dvd_mul.mp h with h|h
    · exact ha'.not_ge (Nat.le_of_dvd ha h)
    · have := Nat.le_of_dvd (show 0 < p-1 by omega) h
      omega
  obtain ⟨v,hv,hz⟩ := Nat.chineseRemainder cp r 0
  obtain ⟨t,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hz
  exact ⟨t,by rw [← mul_assoc];exact hv⟩

lemma first_root {p m : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (he : p-1 ∣ m)
    (hr : p ∣ 3*m+1) : p ∣ f m := by
  have hm : ¬p ∣ m := fun h => hp.not_dvd_one
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right h 3)).mp hr)
  have ht : ¬p ∣ 2*m := fun h => (hp.dvd_mul.mp h).elim
    (fun q => (Nat.le_of_dvd (by decide : 0 < 2) q).not_gt hp₂) hm
  have hn : ¬p ∣ 2*m+1 := by
    intro h
    apply hm
    simpa only [show 3*m+1-(2*m+1) = m by omega] using Nat.dvd_sub hr h
  have aux : ∀ a, ¬p ∣ a → (a:ZMod p)^m = 1 := by
    intro a u
    obtain ⟨j,rfl⟩ := he
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr u).symm)
    push_cast at eq
    rw [pow_mul,eq,one_pow]
  have a := aux _ ht
  have b := aux _ hm
  have c := aux _ hn
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hr
  push_cast at a c h
  rw [← ZMod.natCast_eq_zero_iff,shape,a,b,c]
  linear_combination h

theorem prime_powers {p : ℕ} (hp : p.Prime) (h7 : 7 < p) (k : ℕ) (hk : 0 < k) :
    ∃ m : ℕ, 0 < m ∧ p-1 ∣ m ∧ p ∣ 3*m+1 ∧ p^k ∣ f m := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      obtain ⟨t,ht⟩ := solve_linear hp (by decide : 0 < 3) (by omega) (p-1)
      let m := (p-1)*t
      have hr : p ∣ 3*m+1 := by
        have g := ht.add_right 1
        rw [Nat.sub_add_cancel hp.pos] at g
        exact Nat.modEq_zero_iff_dvd.mp (g.trans Nat.modulus_modEq_zero)
      have hm : 0 < m := by
        by_contra! h
        rw [show m = 0 by omega] at hr
        exact hp.not_dvd_one (by simpa using hr)
      have he : p-1 ∣ m := dvd_mul_right _ _
      exact ⟨m,hm,he,hr,by simpa using first_root hp (by omega) he hr⟩
    obtain ⟨m,hm,he,hr,hd⟩ := ih (by omega)
    obtain ⟨r,hr'⟩ := hd
    obtain ⟨t,ht⟩ := solve_linear hp (by decide : 0 < 7) h7 r
    let d := p^k*(p-1)*t
    have hx : p^k*(p-1) ∣ d := dvd_mul_right _ _
    have pd : p ∣ d := (dvd_pow_self p h).trans ((dvd_mul_right _ _).trans hx)
    have ed : p-1 ∣ d := (dvd_mul_left _ _).trans hx
    refine ⟨m+3*d,by omega,dvd_add he (dvd_mul_of_dvd_right ed _),?_,?_⟩
    · rw [show 3*(m+3*d)+1 = 3*m+1+9*d by ring]
      exact dvd_add hr (dvd_mul_of_dvd_right pd _)
    have hΔ := difference hp (by omega) (by omega) hx he hr
    have rel : 7*d ≡ f m [MOD p^(k+1)] := by
      rw [hr',pow_succ,show 7*d = p^k*(7*((p-1)*t)) by unfold d;ring]
      exact ht.mul_left' _
    exact Nat.modEq_zero_iff_dvd.mp
      (Nat.ModEq.add_right_cancel' (7*d) (by simpa using hΔ.trans rel.symm))

/-- The exponent-zero test is exact for its allowed moduli. -/
theorem zero_test {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hp₂ : 2 < p)
    (he : p-1 ∣ m) : p ∣ f m ↔ p ∣ 3*m+1 := by
  refine ⟨fun hd => ?_, first_root hp hp₂ he⟩
  have hu : ¬p ∣ m := base_unit (x:=m) (a:=m) hp hd
  have ht : ¬p ∣ 2*m := fun h => (hp.dvd_mul.mp h).elim
    (fun q => (Nat.le_of_dvd (by decide : 0 < 2) q).not_gt hp₂) hu
  have hn := next_unit (x:=m) hp hm hd
  have g : ∀ a, ¬p ∣ a → (a:ZMod p)^m = 1 := by
    intro a u
    obtain ⟨j,rfl⟩ := he
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr u).symm)
    push_cast at eq
    rw [pow_mul,eq,one_pow]
  have a := g _ ht
  have b := g _ hu
  have c := g _ hn
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at a c
  rw [shape,a,b,c] at h
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  linear_combination h

/-- No positive power of four can be settled by any prime in this test. -/
theorem escape (k p : ℕ) (hp : p.Prime) (hp₂ : 2 < p) (he : p-1 ∣ 4^k) :
    ¬ p ∣ f (4^k) := by
  intro hd
  have hr := (zero_test (by positivity) hp hp₂ he).mp hd
  have h3 : p ≠ 3 := by
    rintro rfl
    omega
  rw [show 4 = 2^2 by decide,← pow_mul] at he
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp he
  have pj : p = 2^j + 1 := by omega
  have key : ∃ t, p = 4^t + 1 := by
    rcases Nat.even_or_odd j with ⟨t,ht⟩|⟨t,ht⟩
    · refine ⟨t,?_⟩
      rw [pj,ht,← two_mul,pow_mul];rfl
    · have u : 4^t ≡ 1 [MOD 3] := by
        simpa using (show 4 ≡ 1 [MOD 3] by decide).pow t
      have h : 3 ∣ p := by
        rw [pj,ht,pow_succ,pow_mul]
        exact Nat.modEq_zero_iff_dvd.mp (((u.mul_right 2).add_right 1).trans (by decide))
      rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  obtain ⟨t,pt⟩ := key
  have tp : 0 < t := Nat.pos_of_ne_zero (by intro h;rw [h] at pt;simp at pt;omega)
  let r := k % t
  have rt : r+1 ≤ t := Nat.mod_lt k tp
  have le := Nat.pow_le_pow_right (by decide : 0 < 4) rt
  rw [pow_succ] at le
  have pos : 0 < 4^r := by positivity
  have eq : (4:ZMod p)^t = -1 := by
    have e := (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl p)
    conv at e => lhs; arg 1; rw [pt]
    push_cast at e
    exact eq_neg_of_add_eq_zero_left e
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hr
  rw [← Nat.mod_add_div k t] at h
  push_cast at h
  rw [pow_add,pow_mul,eq] at h
  rcases Nat.even_or_odd (k/t) with even|odd
  · rw [even.neg_one_pow,mul_one] at h
    have dv : p ∣ 3*4^r+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;exact h)
    have := Nat.le_of_dvd (by positivity) dv
    omega
  · rw [odd.neg_one_pow] at h
    have e : 3*4^r ≡ 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      change 3*(4:ZMod p)^r = 1
      change 3*((4:ZMod p)^r * -1) + 1 = 0 at h
      linear_combination -h
    have := e.eq_of_lt_of_lt (by omega) (by omega)
    omega

/-- Even after combining all exponent-zero classes with an arbitrary
finite set of primes, arbitrarily large even inputs remain uncovered. -/
theorem combined_obstruction (B L : ℕ) :
    ∃ m : ℕ, L < m ∧ Even m ∧ (3*m+1).Prime ∧
      ∀ p : ℕ, p.Prime → p ∣ f m → B < p ∧ ¬ p-1 ∣ m := by
  let D := 2*Nat.factorial B
  have hD : 0 < D := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  obtain ⟨q,hq,hl,h⟩ := Nat.exists_prime_gt_modEq_one (3*L+1)
    (show 3*D ≠ 0 by omega)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ q)).mp h.symm
  let m := D*t
  have eq : q = 3*m+1 := by rw [ht];unfold m;ring
  have pos : 0 < m := by omega
  refine ⟨m,by omega,⟨Nat.factorial B*t,by unfold m D;ring⟩,eq ▸ hq,?_⟩
  intro p hp hd
  have hu := base_unit (x:=m) (a:=m) hp hd
  have bad : ¬p ∣ D := fun j => hu (dvd_mul_of_dvd_left j _)
  have hp₂ : 2 < p := by
    have := hp.two_le
    by_contra! hle
    exact bad (by rw [show p = 2 by omega];exact dvd_mul_right _ _)
  constructor
  · by_contra! hle
    exact bad (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hle) _)
  intro he
  have d := (zero_test pos hp hp₂ he).mp hd
  rw [← eq] at d
  have e := ((Nat.dvd_prime hq).mp d).resolve_left hp.ne_one
  have := Nat.le_of_dvd pos he
  omega

/-- Exact type of the question, with no assumption of its truth. -/
def Question : Prop := ∀ m : ℕ, 0 < m → ¬ (f m).Prime

/-- An input missed by the exponent-zero classes. -/
def Miss (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → p-1 ∣ m → ¬ p ∣ 3*m+1

/-- This equivalence leaves the stated residual implication open.
The size bound and odd case follow the upstream R1 reduction by Value-DD. -/
theorem reduction : Question ↔
    ∀ m : ℕ, 0 < m → Even m → Miss m → ¬ (f m).Prime := by
  refine ⟨fun h m hm _ _ => h m hm,?_⟩
  intro h m hm pr
  have gt : 2*m+1 < f m := by
    unfold f
    have a : 0 < (2*m)^(2*m+1) := pow_pos (by omega) _
    have b : 2*m+1 ≤ (2*m+1)^(2*m) := Nat.le_self_pow (by omega) _
    omega
  have no : ∀ p : ℕ, 2 ≤ p → p ≤ 2*m+1 → ¬ p ∣ f m := by
    intro p hp hi hd
    rcases pr.eq_one_or_self_of_dvd p hd with g|g <;> omega
  have ev : Even m := by
    rcases Nat.even_or_odd m with e|o
    · exact e
    obtain ⟨t,rfl⟩ := o
    have h₁ : 2*t+1 ≡ 1 [MOD 2] := Nat.ModEq.modulus_mul_add
    have h₂ : frozen (2*t+1) 1 ≡ 0 [MOD 2] := by
      have u : 2*1 ≡ 0 [MOD 2] := by decide
      have v : 2*1+1 ≡ 1 [MOD 2] := by decide
      unfold frozen
      rw [one_pow,one_mul]
      refine (((u.pow _).add (v.pow _)).add (v.pow _)).trans ?_
      simp
    exact False.elim (no 2 (by decide) (by omega)
      (Nat.modEq_zero_iff_dvd.mp ((frozen_mod h₁ (2*t+1)).trans h₂)))
  apply h m hm ev _ pr
  intro p hp hp₂ he hd
  have := Nat.le_of_dvd hm he
  exact no p hp.two_le (by omega) (first_root hp hp₂ he hd)

theorem residual_inputs (B L : ℕ) :
    ∃ m : ℕ, L < m ∧ Even m ∧ Miss m ∧ ∀ p : ℕ, p.Prime → p ∣ f m → B < p := by
  obtain ⟨m,ml,ev,_,h⟩ := combined_obstruction B L
  exact ⟨m,ml,ev,fun p hp hp₂ he hd => (h p hp (first_root hp hp₂ he hd)).2 he,
    fun p hp hd => (h p hp hd).1⟩
#print axioms large_factor
#print axioms many_factors
#print axioms composite_progression
#print axioms difference
#print axioms prime_powers
#print axioms zero_test
#print axioms escape
#print axioms combined_obstruction
#print axioms reduction
#print axioms residual_inputs
end LDJAI.MO299705
