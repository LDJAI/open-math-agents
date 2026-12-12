import OMAStatements.S_oeis_a352920
import Related
import Lattice

/-!
Broadhurst's A352920. A lower bound on the successor itself.
Uses eoin-or's reduction for A352923 and the Boolean-lattice lemmas
of JohannesDav (see Lattice.lean). No open conjectures are used.
-/
namespace LDJAI
open OMA.S_oeis_a352920 OMA.S_oeis_a352923 OMA.R_oeis_a352923_R1 GreedyBits

theorem prefix_eq (n : ℕ) : f n = build n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [f, build, ih]

theorem index_eq (n : ℕ) : b n = c n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    simp only [b, c, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, prefix_eq]
    change (build (n+1)).getD (n+1) 0 = (build (n+1)).getLastD 0
    rw [build, getLastD_concat, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [build_length]), build_length]
    simp

theorem inj : Function.Injective c := by
  intro i j h
  by_cases hi : 1 ≤ i
  · by_cases hj : 1 ≤ j
    · exact c_injOn hi hj h
    · have := c_pos hi
      rw [show j = 0 by omega, c_zero] at h
      omega
  · rw [show i = 0 by omega, c_zero] at h
    by_contra he
    have := c_pos (s := j) (by omega)
    omega

lemma mask_le {u v : ℕ} (sub : c u &&& c v = c u) : u ≤ v := by
  by_cases hu : 1 ≤ u
  · have hv : 1 ≤ v := by
      by_contra h
      rw [show v = 0 by omega, c_zero, Nat.and_zero] at sub
      have := c_pos hu
      omega
    exact submask_mono hu hv sub
  · omega

lemma disj (u : ℕ) : c (u+1) &&& c u = 0 := by
  rw [Nat.and_comm]
  cases u with
  | zero => rfl
  | succ u => exact c_disjoint_succ (by omega)

/-- Submask inclusion controls the numerical size of the next value,
not just the time of the current value. -/
theorem successor_mono {u v : ℕ} (sub : c u &&& c v = c u) :
    c (u+1) ≤ c (v+1) := by
  have huv := mask_le sub
  have hp := c_pos (s := v+1) (by omega)
  by_cases hu : u = 0
  · subst u
    exact hp
  by_contra! bad
  have hd : c (v+1) &&& c u = 0 := by
    calc
      _ = c (v+1) &&& (c v &&& c u) := by rw [Nat.and_comm (c v), sub]
      _ = 0 := by rw [← Nat.and_assoc, disj, Nat.zero_and]
  obtain ⟨i,hi,_,he⟩ := c_greedy_min (by omega : 1 ≤ u) hp bad hd
  have := inj he
  omega

def mask {k : ℕ} (s : Finset (Fin k)) := guarded s % 2^k

lemma mask_low {k : ℕ} (s : Finset (Fin k)) (i : Fin k) :
    (mask s).testBit i = true ↔ i ∉ s := by
  simp [mask, Nat.testBit_mod_two_pow, i.isLt, guarded_low]

lemma mask_inj {k : ℕ} : Function.Injective (@mask k) := by
  intro s t h
  ext i
  have eq := (mask_low s i).symm.trans (by rw [h, mask_low])
  exact not_iff_not.mp eq

lemma mask_rev {k : ℕ} {s t : Finset (Fin k)} (h : s ⊆ t) :
    mask t &&& mask s = mask t := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  by_cases hi : i < k
  · rw [Nat.testBit_and, Bool.and_eq_true, mask_low t ⟨i,hi⟩, mask_low s ⟨i,hi⟩]
    exact ⟨And.left, fun a => ⟨a, fun b => a (h b)⟩⟩
  · simp [mask, Nat.testBit_mod_two_pow, hi]

/-- At every visit to the all-ones mask the successor quotient p
satisfies k < (2p+4)^2. -/
theorem successor_bound {k n : ℕ} (hn : 1 ≤ n) (hm : b n = 2^k - 1) :
    k < (2 * (b (n+1) / 2^k) + 4)^2 := by
  classical
  rw [index_eq] at hm ⊢
  let H := c (n+1) / 2^k + 1
  by_contra! bad
  have hk : (2 * H + 2)^2 ≤ k := by
    rw [show 2 * H + 2 = 2 * (c (n+1) / 2^k) + 4 by dsimp [H]; omega]
    exact bad
  have visit (s : Finset (Fin k)) : ∃ u, c u = mask s := by
    by_cases hz : mask s = 0
    · exact ⟨0,hz.symm⟩
    obtain ⟨u,_,h⟩ := bijOn_c_Ici_one.2.2 (show mask s ∈ Set.Ici 1 from Nat.one_le_iff_ne_zero.mpr hz)
    exact ⟨u,h⟩
  choose j hj using visit
  let w (s : Finset (Fin k)) := c (j s + 1)
  have bd (s) : w s / 2^k < H := by
    apply Nat.lt_succ_of_le
    apply Nat.div_le_div_right
    apply successor_mono
    rw [hj,hm]
    exact and_mersenne_eq_self_of_lt (Nat.mod_lt _ (by positivity))
  let color (s : Finset (Fin k)) : Fin H := ⟨_,bd s⟩
  let low (s : Finset (Fin k)) := lowBits k (w s)
  apply boolean_obstruction hk color low j
  · intro s i hi
    by_contra h
    have d : w s &&& mask s = 0 := by rw [← hj]; exact disj _
    have hw : (w s).testBit i = true := (Finset.mem_filter.mp hi).2
    have he := congrArg (fun x : ℕ => x.testBit i) d
    simp [hw, (mask_low s i).2 h] at he
  · intro s t eq
    have he : w s = w t := by
      apply high_low_injective k
      apply Prod.ext
      · exact congrArg (fun p : Fin H × Finset (Fin k) => p.1.val) eq
      · exact congrArg (fun p : Fin H × Finset (Fin k) => p.2) eq
    have he' := Nat.succ.inj (inj he)
    apply mask_inj
    rw [← hj, ← hj, he']
  · intro s t h
    have a := Finset.ssubset_iff_subset_ne.mp h
    apply lt_of_le_of_ne
    · apply mask_le
      rw [hj,hj]
      exact mask_rev a.1
    · intro he
      apply a.2
      apply mask_inj
      rw [← hj, ← hj, he]
  · intro s t he h
    have a := Finset.ssubset_iff_subset_ne.mp h
    have hhigh : w s / 2^k = w t / 2^k := congrArg Fin.val he
    have ht : j s + 1 ≤ j t + 1 := mask_le (mask_of_high_low hhigh a.1)
    have ne : j s ≠ j t := by
      intro e
      apply a.2
      dsimp [low,w]
      rw [e]
    omega

#print axioms successor_bound
end LDJAI
