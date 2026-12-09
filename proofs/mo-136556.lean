import OMAStatements.S_mo_136556

open OMA.S_mo_136556
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_136556.main := by
  let f : Seq := fun i => (0, (2 : ℝ) ^ i)
  let d : ℕ → Seq := fun n i =>
    if i < n then f i
    else if i = n then ((2 : ℝ) ^ n / 2, (2 : ℝ) ^ n / 2)
    else 0
  refine ⟨f, ?_, d, ?_, ?_⟩
  · have hgeom : Summable (fun i : ℕ => ((1 : ℝ) / 4) ^ i) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    apply hgeom.congr
    intro i
    simp [dualTerm, f, ← div_pow, pow_two, ← mul_pow]
    rw [← inv_pow]
    norm_num
  · intro n
    constructor
    · constructor
      · intro i hni
        simp [d, show ¬i < n by omega, Nat.ne_of_gt hni]
      · simp [d]
    · intro v hv
      unfold test
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hlt : i < n
      · simp [d, hlt, f]
      · have hieq : i = n := Nat.le_antisymm hin (Nat.le_of_not_gt hlt)
        subst i
        have hvn := hv.2
        simp [d, f]
        rw [hvn]
        ring
  · intro C
    obtain ⟨n, hn⟩ : ∃ n : ℕ, C < ((2 : ℝ) ^ n / 2) ^ 2 := by
      have hbase : Tendsto (fun n : ℕ => (4 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      have hdiv : Tendsto (fun n : ℕ => (4 : ℝ) ^ n / 4) atTop atTop :=
        (tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 4)).2 hbase
      have heq : (fun n : ℕ => ((2 : ℝ) ^ n / 2) ^ 2) =
          (fun n : ℕ => (4 : ℝ) ^ n / 4) := by
        funext n
        rw [pow_two, div_mul_div_comm]
        norm_num [← mul_pow]
      have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n / 2) ^ 2) atTop atTop :=
        heq.symm ▸ hdiv
      rcases (tendsto_atTop_atTop.1 ht (C + 1)) with ⟨n, hn⟩
      exact ⟨n, lt_of_lt_of_le (lt_add_one C) (hn n le_rfl)⟩
    refine ⟨n, lt_of_lt_of_le hn ?_⟩
    have hsum : Summable (dualTerm (d n)) := by
      apply summable_of_ne_finset_zero (s := Finset.range (n + 1))
      intro i hi
      have hni : n < i := Nat.le_of_not_gt (by simpa using hi)
      simp [dualTerm, d, show ¬i < n by omega, Nat.ne_of_gt hni]
    have hnonneg : ∀ i, 0 ≤ dualTerm (d n) i := by
      intro i
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    calc
      ((2 : ℝ) ^ n / 2) ^ 2 ≤ dualTerm (d n) n := by
        simp [dualTerm, d]
        positivity
      _ ≤ ∑' i, dualTerm (d n) i :=
        hsum.le_tsum n (fun j _ => hnonneg j)

#print axioms OMA.solution
