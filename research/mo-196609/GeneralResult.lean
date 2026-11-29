import GeneralWindow

namespace SixSquare.Window

def FourthBound (a : ℤ) : Prop :=
  ∃ D : ℤ, 1≤D ∧ ∀ b c s : ℤ, a<b → b<c → Six a b c → 0≤s → s^2=c*a-1 → s^4≤D*b^9

private theorem positive_root {n : ℤ} (H : IsSquare n) : ∃ x : ℤ, 0≤x ∧ x^2=n := by
  obtain ⟨w,h⟩ := H
  exact ⟨|w|, abs_nonneg w, by rw [sq_abs,pow_two,← h]⟩

/-- A fourth-power upper bound implies a finite box for every counterexample with this a. -/
theorem finite_box_of_fourth_bound {a : ℤ} (ha : 2≤a) (upper : FourthBound a) :
    ∃ M : ℤ, ∀ b c : ℤ, a<b → b<c → Six a b c → ¬ Three a b c → b≤M ∧ c≤M := by
  obtain ⟨K,kp,gap⟩ := root_window (a-1) (by omega)
  obtain ⟨D,dp,bound⟩ := upper
  let B := 1+K^2+K^4*D
  have bpos : 1≤B := by dsimp [B]; nlinarith only [sq_nonneg K,mul_nonneg (pow_nonneg (by omega : 0≤K) 4) (by omega : 0≤D)]
  have bigB : B≤D*B^9+1 := by
    have g := pow_le_pow_right₀ bpos (by decide : 1≤9)
    simp only [pow_one] at g
    nlinarith only [g,mul_nonneg (by omega : 0≤D-1) (pow_nonneg (by omega : 0≤B) 9)]
  refine ⟨D*B^9+1,?_⟩
  intro b c hab hbc H fail
  obtain ⟨h1,h2,h3,_,h5,_⟩ := (show Six a b c from H)
  obtain ⟨r,r0,hr⟩ := positive_root h1
  obtain ⟨s,s0,hs⟩ := positive_root h3
  obtain ⟨t,_,ht⟩ := positive_root h2
  obtain ⟨v,_,hv⟩ := positive_root h5
  have g := bound b c s hab hbc H s0 hs
  have bp : 1≤b := by omega
  have cp : 1≤c := by omega
  have rp : 0<r := by nlinarith only [hr, r0, mul_nonneg (by omega : 0≤a-2) (by omega : 0≤b),bp]
  have s1 : 1≤s := by
    by_contra! bad
    have z : s=0 := by omega
    rw [z] at hs
    nlinarith only [hs,mul_nonneg (by omega : 0≤a-2) (by omega : 0≤c),cp]
  have bb : b≤B := by
    by_contra! bad
    have k2 : K^2<b := by dsimp [B] at bad; nlinarith only [bad,mul_nonneg (pow_nonneg (by omega : 0≤K) 4) (by omega : 0≤D)]
    have k4 : K^4*D<b := by dsimp [B] at bad; nlinarith only [bad,sq_nonneg K]
    have br : b≤r^2 := by nlinarith only [hr,mul_nonneg (by omega : 0≤a-2) (by omega : 0≤b),bp]
    have kr : K≤r := by
      by_contra! hh
      nlinarith only [pow_le_pow_left₀ r0 hh.le 2,k2,br]
    have large : 64*b^3<c := by
      rcases regular_or_large ha hab hbc h1 h2 h3 h5 with ⟨j,e,f⟩ | h
      · exact (fail (regular e f)).elim
      · exact h
    have kb : K≤b := by nlinarith only [k2,mul_nonneg (by omega : 0≤K) (by omega : 0≤K-1)]
    have ksq : K^2*b ≤ b^3 := by
      have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by omega : 0≤K) kb 2) (by omega : 0≤b)
      nlinarith only [j]
    have L : K*r≤s := by
      by_contra! l
      have j := pow_le_pow_left₀ s0 l.le 2
      rw [mul_pow,hr] at j
      nlinarith only [j,hs,mul_le_mul_of_nonneg_left ksq (by omega : 0≤a),
        mul_lt_mul_of_pos_left (show b^3<c by nlinarith only [large,pow_nonneg (by omega : 0≤b) 3]) (by omega : 0<a),sq_nonneg K,kp]
    have U : K*s≤r^5 := by
      by_contra! l
      have j := pow_lt_pow_left₀ l (pow_nonneg r0 _) (by decide : 4≠0)
      rw [mul_pow] at j
      have j₂ := mul_le_mul_of_nonneg_left g (pow_nonneg (by omega : 0≤K) 4)
      have j₃ := mul_le_mul_of_nonneg_right k4.le (pow_nonneg (by omega : 0≤b) 9)
      have j₄ := pow_le_pow_left₀ (by omega : 0≤b) br 10
      nlinarith only [j,j₂,j₃,j₄]
    apply gap r s (a*t) (a*v) kr L U
    · rw [hr,hs,mul_pow,ht]; ring
    · rw [hr,hs,mul_pow,hv]; ring
  refine ⟨bb.trans bigB,?_⟩
  have ub := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega : 0≤b) bb 9) (by omega : 0≤D)
  have ss := pow_le_pow_right₀ s1 (by decide : 2≤4)
  nlinarith only [ub,g,ss,hs,mul_nonneg (by omega : 0≤a-1) (by omega : 0≤c)]

end SixSquare.Window
