import Residual

namespace LDJAI
open OMA.S_oeis_a352920 OMA.S_oeis_a352923 OMA.R_oeis_a352923_R1

/-- The lower bound is not vacuous. Every sufficiently long all-ones
mask occurs, and the quotient of its successor exceeds the threshold. -/
theorem growth (H k : ℕ) (hk : (2*H+4)^2 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ b n = 2^k-1 ∧ H < b (n+1) / 2^k ∧
      ∀ q : ℕ, 1 ≤ q → q ≤ H → ∃ i < n, 1 ≤ i ∧ b i = q * 2^k := by
  have hp : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hM : 1 ≤ 2^k-1 := by
    have := Nat.one_lt_two_pow hp.ne'
    omega
  obtain ⟨n,hn,hm⟩ := bijOn_c_Ici_one.2.2 hM
  have hb : b n = 2^k-1 := (index_eq n).trans hm
  have bound := successor_bound hn hb
  have hs : H < b (n+1) / 2^k := by
    by_contra! h
    have hle : 2 * (b (n+1) / 2^k) + 4 ≤ 2 * H + 4 := by omega
    exact Nat.not_lt_of_le hk (bound.trans_le (Nat.pow_le_pow_left hle 2))
  refine ⟨n, hn, hb, hs, ?_⟩
  intro q hq hqH
  rw [index_eq] at hs
  obtain ⟨i, hi, hip, he⟩ :=
    (mersenne_succ_div_ge_iff (m := H+1) hp hn hm).1 hs q hq (by omega)
  exact ⟨i, hi, hip, (index_eq i).trans he⟩

#print axioms growth
end LDJAI
