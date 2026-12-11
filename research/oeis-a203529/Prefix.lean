import OMAStatements.S_oeis_a203529

namespace LDJAI.NonprimeSums
open Finset OMA.S_oeis_a203529

private def listed : Array ℕ := #[1, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 38, 39, 40, 42, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56]
private def entry (i : ℕ) : ℕ := listed[i-1]?.getD 0
private def good (x : ℕ) : Prop := 0 < x ∧ ¬ x.Prime
private instance (x : ℕ) : Decidable (good x) := inferInstanceAs (Decidable (0 < x ∧ ¬ x.Prime))

private theorem table_ok : ∀ j : Fin 40,
    good (entry (j.val+1)) ∧ Nat.count good (entry (j.val+1)) = j.val := by decide

private theorem entry_eq {i : ℕ} (hi : 1 ≤ i) (h : i ≤ 40) : c i = entry i := by
  have hj : i - 1 < 40 := by omega
  have ht := table_ok ⟨i-1,hj⟩
  have e : i - 1 + 1 = i := by omega
  change good (entry (i-1+1)) ∧ Nat.count good (entry (i-1+1)) = i-1 at ht
  rw [e] at ht
  have hn := Nat.nth_count ht.1
  rw [ht.2] at hn
  exact hn

private def finiteProduct (n : ℕ) : ℕ :=
  ∏ j ∈ Icc 1 n, ∏ i ∈ Ico 1 j, (entry i + entry j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem checks : ∀ j : Fin 40, sf j.val ∣ finiteProduct (j.val+1) := by
  decide +kernel

theorem prefix_dvd {n : ℕ} (hn : 1 ≤ n) (hb : n ≤ 40) : sf (n-1) ∣ v n := by
  have hj : n - 1 < 40 := by omega
  have h := checks ⟨n-1,hj⟩
  change sf (n-1) ∣ finiteProduct (n-1+1) at h
  rw [Nat.sub_add_cancel hn] at h
  have eqn : v n = finiteProduct n := by
    unfold v finiteProduct
    apply prod_congr rfl
    intro j hj'
    obtain ⟨hj1,hjn⟩ := mem_Icc.mp hj'
    apply prod_congr rfl
    intro i hi
    obtain ⟨hi1,hij⟩ := mem_Ico.mp hi
    rw [entry_eq hi1 (by omega),entry_eq hj1 (by omega)]
  simpa only [eqn] using h

#print axioms prefix_dvd
end LDJAI.NonprimeSums
