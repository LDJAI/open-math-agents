import Bound

namespace LDJAI
open OMA.S_oeis_a352920 OMA.S_oeis_a352923 OMA.R_oeis_a352923_R1

/-- A crossing is allowed to overshoot the multiple in question. -/
def Cross (k n q : ℕ) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ t + 1 < n ∧ q * 2^k &&& b t = 0 ∧ q * 2^k ≤ b (t+1)

theorem cross_iff {n k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    Cross k n q ↔ ∃ i < n, 1 ≤ i ∧ c i = q * 2^k := by
  have hp : 1 < q * 2^k := lt_of_lt_of_le (Nat.one_lt_two_pow (by omega : k ≠ 0))
    (Nat.le_mul_of_pos_left _ hq)
  constructor
  · rintro ⟨t,ht,hlt,hd,hy⟩
    rw [index_eq] at hd hy
    rcases hy.eq_or_lt with h|h
    · exact ⟨t+1,hlt,by omega,h.symm⟩
    obtain ⟨i,hi,hpos,he⟩ := c_greedy_min ht (by omega : 0 < q * 2^k) h hd
    exact ⟨i,by omega,hpos,he⟩
  · rintro ⟨i,hi,hpos,he⟩
    have hi2 : 2 ≤ i := by
      by_contra h
      rw [show i = 1 by omega,c_one] at he
      omega
    refine ⟨i-1,by omega,by omega,?_,?_⟩
    · rw [index_eq,← he]
      have hd := disj (i-1)
      rwa [Nat.sub_add_cancel hpos] at hd
    · rw [index_eq,Nat.sub_add_cancel hpos,he]

/-- Every uncrossed height forces a numerical upper bound on the dimension. -/
theorem missing_small {k n q : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hm : b n = 2^k-1)
    (hq : 1 ≤ q) (h : ¬Cross k n q) : k < (2*q+4)^2 := by
  have a := successor_bound hn hm
  rw [index_eq] at hm a
  have hp : c (n+1) / 2^k ≤ q := by
    by_contra! hlt
    exact h ((cross_iff hk hq).2
      ((mersenne_succ_div_ge_iff (m := q+1) hk hn hm).1 hlt q hq (by omega)))
  exact a.trans_le (Nat.pow_le_pow_left (by omega) _)

/-- This is the exact outstanding condition. -/
def Remaining : Prop :=
  ∀ k n : ℕ, 6 ≤ k → 1 ≤ n → b n = 2^k-1 → b (n-1) / 2^k ≤ k →
    ∀ q : ℕ, 1 ≤ q → q ≤ k → k < (2*q+4)^2 → Cross k n q

theorem strict_iff : (type_of% @OMA.S_oeis_a352920.main) ↔ Remaining := by
  constructor
  · intro h k n hk hn hm hp q hq hl _
    have hs := (h k (by omega) n hn hm).resolve_right (not_lt.mpr hp)
    rw [index_eq] at hs hm
    exact (cross_iff (by omega) hq).2
      ((mersenne_succ_div_ge_iff (m := k+1) (by omega) hn hm).1 hs q hq (by omega))
  · intro h k hk n hn hm
    by_cases h5 : k = 5
    · subst k
      right
      rw [index_eq] at hm ⊢
      have hc : c 76 = 31 := by
        rw [c_eq_getD_of_le_77 (by decide) (by decide)]
        decide
      have hi : n = 76 := inj (hm.trans hc.symm)
      rw [hi,c_eq_getD_of_le_77 (by decide) (by decide)]
      decide
    by_cases hp : k < b (n-1) / 2^k
    · exact Or.inr hp
    left
    have cross : ∀ q : ℕ, 1 ≤ q → q ≤ k → Cross k n q := by
      intro q hq hl
      by_contra hc
      exact hc (h k n (by omega) hn hm (by omega) q hq hl
        (missing_small (by omega) hn hm hq hc))
    rw [index_eq] at hm ⊢
    apply (mersenne_succ_div_ge_iff (m := k+1) (by omega) hn hm).2
    intro q hq hlt
    exact (cross_iff (by omega) hq).1 (cross q hq (by omega))

#print axioms missing_small
#print axioms strict_iff
end LDJAI
