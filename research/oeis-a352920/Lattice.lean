import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Bitwise

-- Excerpt from JohannesDav, open-math-agents PR 260273, Apache-2.0.
-- Changed imports. Only the abstract lemmas and mask encoding are used here.


namespace GreedyBits

open Finset
open scoped BigOperators FinsetFamily

/-- The first ranks of a Boolean lattice cannot all be mostly covered by too few antichains. -/
theorem sparse_rank {k H : ℕ} (hk : 2 * H ≤ k)
    (F : Fin H → Finset (Finset (Fin k)))
    (hF : ∀ c, IsAntichain (· ⊆ ·) (F c : Set (Finset (Fin k)))) :
    ∃ r ∈ range (2 * H + 1),
      (∑ c, (((F c).slice r).card : ℚ) / k.choose r) < 1 / 2 := by
  classical
  by_contra! h
  have hcap (c : Fin H) :
      ∑ r ∈ range (2 * H + 1), (((F c).slice r).card : ℚ) / k.choose r ≤ 1 := by
    calc
      _ ≤ ∑ r ∈ range (k + 1), (((F c).slice r).card : ℚ) / k.choose r :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
      _ ≤ 1 := by
        simpa using (lubell_yamamoto_meshalkin_inequality_sum_card_div_choose
          (𝕜 := ℚ) (hF c))
  have lo := sum_le_sum (s := range (2 * H + 1)) h
  rw [sum_comm] at lo
  have hi := sum_le_sum (s := (univ : Finset (Fin H))) (fun c _ => hcap c)
  have both := lo.trans hi
  simp at both
  linarith


/-- At a fixed rank, every strict compression must use a distinct pair of a color
and a lower-rank set. -/
theorem bad_rank_bound {k H r : ℕ}
    (color : Finset (Fin k) → Fin H) (low : Finset (Fin k) → Finset (Fin k))
    (sub : ∀ s, low s ⊆ s) (inj : Function.Injective (fun s => (color s, low s))) :
    ((univ.powersetCard r).filter (fun s : Finset (Fin k) => low s ≠ s)).card ≤
      H * ((univ : Finset (Finset (Fin k))).filter (fun s => s.card < r)).card := by
  classical
  let B := (univ.powersetCard r).filter (fun s : Finset (Fin k) => low s ≠ s)
  let L := (univ : Finset (Finset (Fin k))).filter (fun s => s.card < r)
  have bd : B.card ≤ ((univ : Finset (Fin H)).product L).card := by
    apply card_le_card_of_injOn (fun s => (color s, low s))
    · intro s hs
      obtain ⟨hr, hn⟩ := mem_filter.mp hs
      have eqr := (mem_powersetCard.mp hr).2
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub s, hn⟩)
      simpa [L, eqr] using (show (low s).card < r by omega)
    · exact inj.injOn
  simpa [B, L] using bd


/-- Reversal of successor visit times makes each unchanged color class an antichain. -/
theorem good_antichain {k H : ℕ}
    (color : Finset (Fin k) → Fin H) (low : Finset (Fin k) → Finset (Fin k))
    (time : Finset (Fin k) → ℕ)
    (reverseTime : ∀ s t, s ⊂ t → time t < time s)
    (maskTime : ∀ s t, color s = color t → low s ⊂ low t → time s < time t)
    (c : Fin H) :
    IsAntichain (· ⊆ ·)
      ((univ.filter (fun s : Finset (Fin k) => color s = c ∧ low s = s) :
          Finset (Finset (Fin k))) : Set (Finset (Fin k))) := by
  intro s hs t ht hne hst
  obtain ⟨cs, bs⟩ := (mem_filter.mp hs).2
  obtain ⟨ct, bt⟩ := (mem_filter.mp ht).2
  have hproper := Finset.ssubset_iff_subset_ne.mpr ⟨hst, hne⟩
  have rev := reverseTime s t hproper
  have fwd := maskTime s t (cs.trans ct.symm) (by simpa only [bs, bt] using hproper)
  omega


private theorem lower_layers (k r : ℕ) :
    ((univ : Finset (Finset (Fin k))).filter (fun s => s.card < r)).card =
      ∑ j ∈ range r, k.choose j := by
  classical
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (Finset (Fin k)))
    (range r) Finset.card
  simp only [mem_range] at h
  rw [← h]
  apply sum_congr rfl
  intro j _
  have he : (univ.filter (fun s : Finset (Fin k) => s.card = j)) = univ.powersetCard j := by
    ext s
    simp
  simp [he, card_powersetCard]

private theorem lower_layers_small {k H r : ℕ} (hk : (2 * H + 2)^2 ≤ k) (hr : r ≤ 2*H) :
    2 * H * (∑ j ∈ range r, k.choose j) ≤ k.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have prev := ih (by omega)
    have scale : (2 * H + 1) * (r + 1) ≤ k - r := by
      have le := Nat.mul_le_mul_left (2 * H + 1) hr
      have rk : r ≤ k := by nlinarith
      have sub := Nat.sub_add_cancel rk
      nlinarith
    have ratio : (2 * H + 1) * k.choose r ≤ k.choose (r + 1) := by
      apply Nat.le_of_mul_le_mul_right (c := r + 1) _ (by omega)
      rw [Nat.choose_succ_right_eq]
      calc
        _ = k.choose r * ((2 * H + 1) * (r + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ scale
    rw [sum_range_succ, Nat.mul_add]
    rw [Nat.add_mul, one_mul] at ratio
    omega

/-- An injective encoding by a color and a subset cannot reverse strict inclusion
in visit order while preserving it within each color's low masks. -/
theorem boolean_obstruction {k H : ℕ} (hk : (2 * H + 2)^2 ≤ k)
    (color : Finset (Fin k) → Fin H) (low : Finset (Fin k) → Finset (Fin k))
    (time : Finset (Fin k) → ℕ) (sub : ∀ s, low s ⊆ s)
    (inj : Function.Injective (fun s => (color s, low s)))
    (rev : ∀ s t, s ⊂ t → time t < time s)
    (fwd : ∀ s t, color s = color t → low s ⊂ low t → time s < time t) : False := by
  classical
  let F (c : Fin H) := univ.filter (fun s : Finset (Fin k) => color s = c ∧ low s = s)
  obtain ⟨r, hr, sparse⟩ := sparse_rank (by nlinarith : 2 * H ≤ k) F
    (good_antichain color low time rev fwd)
  have hr' : r ≤ 2 * H := by simpa [Nat.lt_succ_iff] using hr
  let layer := (univ : Finset (Fin k)).powersetCard r
  let good := layer.filter (fun s => low s = s)
  have fibers (c : Fin H) : (F c).slice r = good.filter (fun s => color s = c) := by
    ext s
    simp [F, good, layer, slice, and_comm, and_assoc]
  have count : (∑ c, ((F c).slice r).card) = good.card := by
    simp_rw [fibers]
    simpa using sum_card_fiberwise_eq_card_filter good univ color
  have partition := card_filter_add_card_filter_not (s := layer) (fun s => low s = s)
  have allcard : layer.card = k.choose r := by simp [layer, card_powersetCard]
  change good.card + _ = _ at partition
  rw [allcard] at partition
  have bad := bad_rank_bound (r := r) color low sub inj
  rw [lower_layers] at bad
  have small := lower_layers_small hk hr'
  have twice : k.choose r ≤ 2 * good.card := by
    change (layer.filter _).card ≤ _ at bad
    have beq : layer.filter (fun s => ¬low s = s) = layer.filter (fun s => low s ≠ s) := by ext; simp
    rw [beq] at partition
    rw [mul_assoc] at small
    omega
  have denom : 0 < (k.choose r : ℚ) := by exact_mod_cast Nat.choose_pos (by nlinarith : r ≤ k)
  simp only [div_eq_mul_inv] at sparse
  rw [← Finset.sum_mul, ← div_eq_mul_inv, ← div_eq_mul_inv, ← Nat.cast_sum, count, div_lt_iff₀ denom] at sparse
  have twiceQ : (k.choose r : ℚ) ≤ 2 * good.card := by exact_mod_cast twice
  linarith


end GreedyBits


namespace GreedyBits

open Finset

def lowBits (k w : ℕ) : Finset (Fin k) := univ.filter (fun i => w.testBit i)

def guarded {k : ℕ} (s : Finset (Fin k)) : ℕ :=
  Finset.equivBitIndices.symm ((range (k+1)) \ s.image Fin.val)

private theorem guarded_bit {k : ℕ} (s : Finset (Fin k)) (i : ℕ) :
    (guarded s).testBit i = true ↔ i < k+1 ∧ i ∉ s.image Fin.val := by
  have eq := Finset.equivBitIndices.apply_symm_apply ((range (k+1)) \ s.image Fin.val)
  change (guarded s).bitIndices.toFinset = _ at eq
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, eq]
  simp

theorem guarded_low {k : ℕ} (s : Finset (Fin k)) (i : Fin k) :
    (guarded s).testBit i = true ↔ i ∉ s := by
  rw [guarded_bit]
  simp [Nat.lt_succ_of_lt i.isLt, Fin.val_inj]

theorem guarded_large {k : ℕ} (s : Finset (Fin k)) : 2^k ≤ guarded s := by
  apply Nat.two_pow_le_of_mem_bitIndices
  rw [Nat.mem_bitIndices, guarded_bit]
  simp only [Nat.lt_succ_self, true_and, mem_image, not_exists, not_and]
  intro i _ he
  exact i.isLt.ne he

theorem guarded_empty (k : ℕ) : guarded (∅ : Finset (Fin k)) = 2^(k+1)-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [guarded_bit]

theorem guarded_injective {k : ℕ} : Function.Injective (@guarded k) := by
  intro s t h
  ext i
  have := (guarded_low s i).symm.trans (h ▸ guarded_low t i)
  tauto

private theorem mask_of_bits {x y : ℕ}
    (h : ∀ i, x.testBit i = true → y.testBit i = true) : x &&& y = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases e : x.testBit i <;> simp [*, h i]

theorem guarded_reverse {k : ℕ} {s t : Finset (Fin k)} (h : s ⊆ t) :
    guarded t &&& guarded s = guarded t := by
  apply mask_of_bits
  intro i hi
  rw [guarded_bit] at hi ⊢
  exact ⟨hi.1, fun hm => hi.2 (image_subset_image h hm)⟩

theorem low_subset_of_disjoint {k w : ℕ} (s : Finset (Fin k)) (hd : w &&& guarded s = 0) :
    lowBits k w ⊆ s := by
  intro i hi
  by_contra hs
  have h := congrArg (fun x : ℕ => x.testBit i) hd
  have hw := (mem_filter.mp hi).2
  simp [hw, (guarded_low s i).2 hs] at h

theorem mask_of_high_low {k x y : ℕ} (high : x / 2^k = y / 2^k)
    (low : lowBits k x ⊆ lowBits k y) : x &&& y = x := by
  apply mask_of_bits
  intro i hi
  by_cases h : i < k
  · have hm : (⟨i,h⟩ : Fin k) ∈ lowBits k x := by simpa [lowBits] using hi
    exact (mem_filter.mp (low hm)).2
  · have he := congrArg (fun v : ℕ => v.testBit (i-k)) high
    simp only [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega : k ≤ i)] at he
    rwa [← he]

theorem high_low_injective (k : ℕ) :
    Function.Injective (fun x => (x / 2^k, lowBits k x)) := by
  intro x y he
  have hi := congrArg Prod.fst he
  have lo := congrArg Prod.snd he
  change lowBits k x = lowBits k y at lo
  have xy := mask_of_high_low hi lo.le
  have yx := mask_of_high_low hi.symm lo.ge
  rw [Nat.and_comm, yx] at xy
  exact xy.symm

end GreedyBits

