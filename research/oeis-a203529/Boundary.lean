import OMAStatements.S_oeis_a203529

namespace LDJAI.NonprimeSums

open Finset OMA.S_oeis_a203529

private abbrev eligible (x : ℕ) : Prop := 0 < x ∧ ¬ x.Prime
private def idx (x : ℕ) : ℕ := Nat.count eligible x + 1

private theorem at_idx {x : ℕ} (hx : eligible x) : c (idx x) = x := by
  simpa [idx, c, eligible] using Nat.nth_count hx

private theorem idx_lt {x y : ℕ} (hx : eligible x) (hxy : x < y) : idx x < idx y := by
  unfold idx
  exact Nat.succ_lt_succ (Nat.count_strict_mono hx hxy)

private def a (q t : ℕ) := if q % 2 = 0 then 2*t+4 else 6*t+9
private def b (q t : ℕ) := q - a q t
private def lo (q t : ℕ) := min (a q t) (b q t)
private def hi (q t : ℕ) := max (a q t) (b q t)

private theorem pairFacts {q k t : ℕ} (h : 6*k+7 ≤ q) (ht : t < k) :
    eligible (lo q t) ∧ eligible (hi q t) ∧ lo q t < hi q t ∧
    hi q t < q ∧ lo q t + hi q t = q := by
  have ha : eligible (a q t) := by
    unfold a
    split
    · exact ⟨by omega, Nat.not_prime_of_dvd_of_ne (m := 2) (by omega) (by decide) (by omega)⟩
    · exact ⟨by omega, Nat.not_prime_of_dvd_of_ne (m := 3) (by omega) (by decide) (by omega)⟩
  have hb : eligible (b q t) := by
    unfold b a
    split <;> exact ⟨by omega, Nat.not_prime_of_dvd_of_ne (m := 2) (by omega) (by decide) (by omega)⟩
  have hne : a q t ≠ b q t := by unfold b a; split <;> omega
  have hsum : a q t + b q t = q := by unfold b a; split <;> omega
  unfold lo hi
  rcases lt_or_gt_of_ne hne with hab | hba
  · rw [min_eq_left hab.le, max_eq_right hab.le]
    exact ⟨ha,hb,hab,by have := ha.1; omega,hsum⟩
  · rw [min_eq_right hba.le, max_eq_left hba.le]
    exact ⟨hb,ha,hba,by have := hb.1; omega,by omega⟩

private theorem pairInjective {q k s t : ℕ} (h : 6*k+7 ≤ q) (hs : s < k) (ht : t < k)
    (_hl : lo q s = lo q t) (hh : hi q s = hi q t) : s = t := by
  simp only [lo, hi, b, a] at _hl hh
  by_cases he : q % 2 = 0
  · simp only [if_pos he] at _hl hh
    omega
  · simp only [if_neg he] at _hl hh
    omega

/-- If the prefix length is q+k and q ≥ 6k+7, its numerator contains at least
k distinct factors equal to q. This applies simultaneously to all integer moduli. -/
theorem boundary_dvd (q k : ℕ) (h : 6*k+7 ≤ q) : q^k ∣ v (q+k) := by
  classical
  let U := (Icc 1 (q+k)).sigma (fun j => Ico 1 j)
  let W (e : Σ _ : ℕ, ℕ) := c e.2 + c e.1
  let f (t : ℕ) : Σ _ : ℕ, ℕ := ⟨idx (hi q t), idx (lo q t)⟩
  have sub : (range k).image f ⊆ U := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    obtain ⟨hl,hh,hlt,hq,-⟩ := pairFacts h (mem_range.mp ht)
    have hidx := idx_lt hl hlt
    have hc : Nat.count eligible (hi q t) ≤ hi q t := Nat.count_le eligible
    change (⟨idx (hi q t), idx (lo q t)⟩ : Σ _ : ℕ, ℕ) ∈ (Icc 1 (q+k)).sigma (fun j => Ico 1 j)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨by simp [idx],by change Nat.count eligible (hi q t) + 1 ≤ q+k; omega⟩,
      mem_Ico.mpr ⟨by simp [idx],hidx⟩⟩
  have inj : Set.InjOn f (range k : Finset ℕ) := by
    intro s hs t ht eq
    obtain ⟨ls,hs',-, -, -⟩ := pairFacts h (mem_range.mp hs)
    obtain ⟨lt',ht',-, -, -⟩ := pairFacts h (mem_range.mp ht)
    apply pairInjective h (mem_range.mp hs) (mem_range.mp ht)
    · have e := congrArg (fun u : Σ _ : ℕ, ℕ => c u.2) eq
      change c (idx (lo q s)) = c (idx (lo q t)) at e
      simpa only [at_idx ls,at_idx lt'] using e
    · have e := congrArg (fun u : Σ _ : ℕ, ℕ => c u.1) eq
      change c (idx (hi q s)) = c (idx (hi q t)) at e
      simpa only [at_idx hs',at_idx ht'] using e
  have small : (∏ e ∈ (range k).image f, W e) = q^k := by
    rw [prod_image inj, prod_eq_pow_card, card_range]
    intro t ht
    obtain ⟨hl,hh,-,-,hsum⟩ := pairFacts h (mem_range.mp ht)
    change c (idx (lo q t)) + c (idx (hi q t)) = q
    simpa only [at_idx hl,at_idx hh] using hsum
  have big : (∏ e ∈ U, W e) = v (q+k) := by
    unfold U W v
    rw [prod_sigma]
  rw [← small, ← big]
  exact prod_dvd_prod_of_subset _ _ _ sub

private theorem factorial_at_large_prime (p j : ℕ) (hp : p.Prime) (hj : j < 2*p) :
    j.factorial.factorization p = j / p := by
  let hpFact : Fact p.Prime := ⟨hp⟩
  have hlog : Nat.log p j < 2 := by
    by_cases hz : j = 0
    · simp [hz]
    · apply (Nat.log_lt_iff_lt_pow hp.one_lt hz).mpr
      have hpp := Nat.mul_le_mul_right p hp.two_le
      simpa [pow_two] using hj.trans_le hpp
  rw [Nat.factorization_def _ hp, padicValNat_factorial hlog]
  simp

/-- The full contribution of a prime at the upper end of the prefix already
divides the numerator. The exponent here is the actual denominator valuation. -/
theorem large_prime_part_dvd (p k : ℕ) (hp : p.Prime) (h : 6*k+7 ≤ p) :
    p ^ ((sf (p+k-1)).factorization p) ∣ v (p+k) := by
  have hlen : p+k-1+1 = p+k := by omega
  have exponent : (sf (p+k-1)).factorization p = k := by
    rw [sf, hlen, Nat.factorization_prod (fun j _ => Nat.factorial_ne_zero j),
      Finsupp.finsetSum_apply]
    calc
      _ = ∑ j ∈ range (p+k), j / p := by
        apply sum_congr rfl
        intro j hj
        exact factorial_at_large_prime p j hp (by have := mem_range.mp hj; omega)
      _ = k := by
        rw [sum_range_add]
        have hz : (∑ j ∈ range p, j / p) = 0 :=
          sum_eq_zero fun j hj => Nat.div_eq_of_lt (mem_range.mp hj)
        rw [hz, zero_add]
        calc
          _ = ∑ _ ∈ range k, (1 : ℕ) := by
            apply sum_congr rfl
            intro j hj
            apply Nat.div_eq_of_lt_le <;> have := mem_range.mp hj <;> omega
          _ = k := by simp
  rw [exponent]
  exact boundary_dvd p k h

#print axioms boundary_dvd
#print axioms large_prime_part_dvd

end LDJAI.NonprimeSums
