module

public import RosenFoundation

/-! Finite Abel certificates for the Rosen sequence in Erdős 954. -/

public section

namespace LDJAI.Rosen
open Finset Erdos954 OMA.S954

/-- Prefix generating polynomial, including the constant term from zero. -/
@[expose] noncomputable def prefixMass (m : ℕ) (r : ℝ) : ℝ := ∑ i ∈ range (m+1), r^(rosen i)

private def pairs (m : ℕ) : Finset (ℕ × ℕ) :=
  ((range (m+1)) ×ˢ (range (m+1))).filter (fun p => p.1 ≤ p.2 ∧ 1 ≤ p.2)

private theorem count_as_sum (m t : ℕ) :
    (pairCount rosen m t : ℝ) =
      ∑ p ∈ pairs m, if rosen p.1 + rosen p.2 ≤ t then (1 : ℝ) else 0 := by
  classical
  rw [← Finset.sum_filter]
  simp [pairCount, pairs, Finset.filter_filter, and_assoc]

private theorem triangular (m : ℕ) (r : ℝ) :
    prefixMass m r ^ 2 + prefixMass m (r^2) =
      2 + 2 * ∑ p ∈ pairs m, r^(rosen p.1 + rosen p.2) := by
  classical
  let s := range (m+1)
  let w := fun i : ℕ => r^(rosen i)
  let f := fun i j : ℕ => if i ≤ j ∧ 1 ≤ j then w i*w j else 0
  have sw : (∑ i ∈ s, ∑ j ∈ s, f j i) = ∑ i ∈ s, ∑ j ∈ s, f i j := Finset.sum_comm
  have point (i j : ℕ) : f i j + f j i =
      w i*w j + (if j=i then w i^2 else 0) - (if i=0 ∧ j=0 then 2 else 0) := by
    by_cases h : i = j
    · subst j
      by_cases hi : i = 0
      · subst i
        norm_num [f,w,r0]
      · have hi' : 1 ≤ i := by omega
        simp [f, hi, hi', pow_two]
    · have h' : j ≠ i := Ne.symm h
      by_cases hij : i ≤ j
      · have hji : ¬ j ≤ i := by omega
        have hj : 1 ≤ j := by omega
        have hz : ¬ (i = 0 ∧ j = 0) := by omega
        simp [f,hij,hji,hj,h',hz]
      · have hji : j ≤ i := by omega
        have hi : 1 ≤ i := by omega
        have hz : ¬ (i = 0 ∧ j = 0) := by omega
        simp [f,hij,hji,hi,h',hz,mul_comm]
  have h := Finset.sum_congr (s₁ := s) rfl (fun i _ =>
    Finset.sum_congr (s₁ := s) rfl (fun j _ => point i j))
  simp only [sum_add_distrib, sum_sub_distrib] at h
  rw [sw] at h
  have hf : (∑ i ∈ s, ∑ j ∈ s, f i j) =
      ∑ p ∈ pairs m, r^(rosen p.1 + rosen p.2) := by
    simp [pairs, Finset.sum_filter, Finset.sum_product, s, f, w, pow_add]
  have hd : (∑ i ∈ s, ∑ j ∈ s, if j=i then w i^2 else 0) = prefixMass m (r^2) := by
    simp [s,w,prefixMass,← pow_mul,Nat.mul_comm]
    apply sum_congr rfl
    intro i hi
    rw [if_pos (by simpa using hi)]
  have hz : (∑ i ∈ s, ∑ j ∈ s, if i=0 ∧ j=0 then (2:ℝ) else 0) = 2 := by
    simp [s,ite_and]
  have hw : (∑ i ∈ s, ∑ j ∈ s, w i*w j) = (prefixMass m r)^2 := by
    simp [← Finset.mul_sum, ← Finset.sum_mul, prefixMass, s, w, pow_two]
  rw [hf,hd,hz,hw] at h
  linarith

private theorem kernel_sum (r : ℝ) (t L : ℕ) :
    (1-r) * (∑ x ∈ range L, if t ≤ x then r^x else 0) = r^t - r^(max L t) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, mul_add, ih]
    by_cases h : t ≤ L
    · rw [if_pos h,max_eq_left h,max_eq_left (by omega : t ≤ L+1),pow_succ]
      ring
    · simp [h,max_eq_right (by omega : L ≤ t),max_eq_right (by omega : L+1 ≤ t)]

private theorem tail_identity (m L : ℕ) (r : ℝ) :
    prefixMass m r ^ 2 + prefixMass m (r^2) =
      2 + 2 * (1-r) * (∑ x ∈ range L, (pairCount rosen m x : ℝ)*r^x) +
      2 * ∑ p ∈ pairs m, r^(max L (rosen p.1+rosen p.2)) := by
  have h : (1-r) * (∑ x ∈ range L, (pairCount rosen m x : ℝ)*r^x) =
      (∑ p ∈ pairs m, r^(rosen p.1+rosen p.2)) -
      ∑ p ∈ pairs m, r^(max L (rosen p.1+rosen p.2)) := by
    simp_rw [count_as_sum, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun p _ => kernel_sum r _ L)
  rw [triangular]
  linarith

/-- All omitted mass in the finite transform is between zero and a computable
geometric tail. The counts appearing here are the original LTS counts. -/
theorem finite_abel (L : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let err := prefixMass L r ^ 2 + prefixMass L (r^2) - 2 -
      2*(1-r)*(∑ x ∈ range L, (solutionCount x : ℝ)*r^x)
    0 ≤ err ∧ err ≤ 2*(L+1:ℝ)^2*r^L := by
  dsimp only
  have eq := tail_identity L L r
  have hcon : (∑ x ∈ range L, (pairCount rosen L x : ℝ)*r^x) =
      ∑ x ∈ range L, (solutionCount x : ℝ)*r^x := by
    apply sum_congr rfl
    intro x hx
    have hx' := mem_range.mp hx
    rw [trunc x L x (by have := idle (x+1); omega) (by omega)]
    rfl
  rw [hcon] at eq
  have hn : 0 ≤ ∑ p ∈ pairs L, r^(max L (rosen p.1+rosen p.2)) := by positivity
  have hu := Finset.sum_le_sum (s := pairs L) (fun (p : ℕ × ℕ) _ =>
    pow_le_pow_of_le_one hr hr' (le_max_left L (rosen p.1+rosen p.2)))
  have hc : ((pairs L).card : ℝ) ≤ (L+1:ℝ)^2 := by
    have h := Finset.card_filter_le ((range (L+1)) ×ˢ (range (L+1)))
      (fun (p : ℕ × ℕ) => p.1 ≤ p.2 ∧ 1 ≤ p.2)
    simp only [card_product,card_range] at h
    exact_mod_cast (show (pairs L).card ≤ (L+1)^2 by simpa [pairs,pow_two] using h)
  simp only [sum_const, nsmul_eq_mul] at hu
  have hh := mul_le_mul_of_nonneg_right hc (pow_nonneg hr L)
  constructor <;> linarith

#print axioms finite_abel
end LDJAI.Rosen
