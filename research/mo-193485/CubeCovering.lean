import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CubeCovering

open scoped BigOperators
open Finset

abbrev Bit := ZMod 2
abbrev Word (ι : Type*) := ι → Bit

def bitReal (b : Bit) : ℝ := if b = 0 then 0 else 1

private theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  revert b
  decide

noncomputable def nearest (z : ℝ) : Bit := if 2*z ≤ 1 then 0 else 1

noncomputable def sqDistance {ι : Type*} [Fintype ι]
    (x : Word ι) (p : ι → ℝ) : ℝ :=
  ∑ i, (bitReal (x i) - p i)^2

noncomputable def ballVertices {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (R : ℝ) : Finset (Word ι) :=
  by
    classical
    exact univ.filter fun x => sqDistance x p ≤ R

private theorem nearest_dist_sq_le (z : ℝ) (b : Bit) :
    (bitReal (nearest z) - z)^2 ≤ (bitReal b - z)^2 := by
  rcases bit_cases b with rfl | rfl <;>
    by_cases h : 2*z ≤ 1 <;>
    simp [nearest, h, bitReal] <;> nlinarith

private theorem other_bit_dist_sq_ge
    {z η : ℝ} {b : Bit} (hne : b ≠ nearest z)
    (hnear : |bitReal (nearest z) - z| < η) :
    1 - 2 * η ≤ (bitReal b - z)^2 := by
  have hlo := (abs_lt.mp hnear).1
  have hhi := (abs_lt.mp hnear).2
  rcases bit_cases b with rfl | rfl <;> by_cases h : 2*z ≤ 1 <;>
    simp [nearest, h, bitReal] at hne hlo hhi ⊢ <;> nlinarith [sq_nonneg z]

private theorem const_sum_sq_le {ι : Type*} [Fintype ι]
    {p : ι → ℝ} {x : Word ι} {s : Finset ι} {t : ℝ}
    (h : ∀ i ∈ s, t ≤ (bitReal (x i) - p i)^2) :
    (s.card : ℝ) * t ≤ sqDistance x p := by
  calc
    (s.card : ℝ) * t = ∑ _i ∈ s, t := by simp
    _ ≤ ∑ i ∈ s, (bitReal (x i) - p i)^2 := sum_le_sum h
    _ ≤ sqDistance x p :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

private theorem smallSubsets_card_le (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (((range (k+1)).biUnion (fun j => (univ : Finset ι).powersetCard j))).card ≤
      (k+1) * (Fintype.card ι + 1)^k := by
  classical
  calc
    _ ≤ ∑ j ∈ range (k+1), ((univ : Finset ι).powersetCard j).card :=
      card_biUnion_le
    _ ≤ ∑ _j ∈ range (k+1), (Fintype.card ι + 1)^k := by
      apply sum_le_sum
      intro j hj
      rw [card_powersetCard, card_univ]
      calc
        (Fintype.card ι).choose j ≤ (Fintype.card ι)^j := Nat.choose_le_pow _ _
        _ ≤ (Fintype.card ι + 1)^j := Nat.pow_le_pow_left (by omega) _
        _ ≤ (Fintype.card ι + 1)^k :=
          Nat.pow_le_pow_right (by omega) (by simpa [mem_range, Nat.lt_succ_iff] using hj)
    _ = _ := by simp

/-- A ball of bounded squared radius can use only a bounded number of ambiguous coordinates. -/
theorem one_ball_bound (k : ℕ) (R : ℝ) (hR : 0 ≤ R) (hk : R < (k : ℝ) + 1) :
    ∃ B : ℕ, ∀ (ι : Type) [Fintype ι] (p : ι → ℝ),
      (ballVertices p R).card ≤ 2^B * ((k+1) * (Fintype.card ι + 1)^k) := by
  classical
  let η : ℝ := ((k : ℝ)+1-R) / (4*((k : ℝ)+1))
  have ht : 0 < (k : ℝ)+1 := by positivity
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  have hη₄ : 4 * ((k : ℝ) + 1) * η = (k : ℝ) + 1 - R := by
    dsimp [η]
    field_simp
  have hgap : R < ((k : ℝ)+1) * (1-2*η) := by nlinarith
  have hweight : 0 < 1-2*η := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos ht.le h
    linarith
  let B : ℕ := ⌈R / η^2⌉₊
  refine ⟨B, ?_⟩
  intro ι inst p
  let heavy : Finset ι := univ.filter fun i => η ≤ |bitReal (nearest (p i)) - p i|
  let diff (x : Word ι) : Finset ι := univ.filter fun i => x i ≠ nearest (p i)
  by_cases hnon : (ballVertices p R).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hnon
    have hx₀R : sqDistance x₀ p ≤ R := by simpa [ballVertices] using hx₀
    have hheavy_sq : (heavy.card : ℝ) * η^2 ≤ sqDistance x₀ p := by
      apply const_sum_sq_le
      intro i hi
      have hz : η ≤ |bitReal (nearest (p i)) - p i| := (mem_filter.mp hi).2
      have hs := pow_le_pow_left₀ hη.le hz 2
      rw [sq_abs] at hs
      exact hs.trans (nearest_dist_sq_le _ _)
    have hB : heavy.card ≤ B := by
      rw [← Nat.cast_le (α := ℝ)]
      exact (le_div_iff₀ (sq_pos_of_pos hη)).2 (hheavy_sq.trans hx₀R)
        |>.trans (Nat.le_ceil _)
    have hlight (x : Word ι) (hx : x ∈ ballVertices p R) :
        ((diff x) \ heavy).card ≤ k := by
      have hb : sqDistance x p ≤ R := by simpa [ballVertices] using hx
      have hs : ((((diff x) \ heavy).card : ℕ) : ℝ) * (1-2*η) ≤ sqDistance x p := by
        apply const_sum_sq_le
        intro i hi
        obtain ⟨hd, hh⟩ := mem_sdiff.mp hi
        exact other_bit_dist_sq_ge (mem_filter.mp hd).2
          (lt_of_not_ge (fun h => hh (mem_filter.mpr ⟨mem_univ _, h⟩)))
      by_contra! h
      have hck : (k : ℝ) + 1 ≤ ((((diff x) \ heavy).card : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt h)
      have := mul_le_mul_of_nonneg_right hck hweight.le
      linarith
    let small := (range (k+1)).biUnion (fun j => (univ : Finset ι).powersetCard j)
    calc
      (ballVertices p R).card ≤ (heavy.powerset ×ˢ small).card := by
        apply card_le_card_of_injOn
          (fun x : Word ι => (diff x ∩ heavy, diff x \ heavy))
        · intro x hx
          refine mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩
          exact mem_biUnion.mpr
            ⟨_, mem_range.mpr (Nat.lt_succ_of_le (hlight x hx)),
             mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
        · intro x _ y _ hxy
          have h1 : diff x ∩ heavy = diff y ∩ heavy := congrArg Prod.fst hxy
          have h2 : diff x \ heavy = diff y \ heavy := congrArg Prod.snd hxy
          have hdiff : diff x = diff y := by
            calc
              diff x = diff x \ heavy ∪ diff x ∩ heavy := (sdiff_union_inter _ _).symm
              _ = diff y \ heavy ∪ diff y ∩ heavy := by rw [h1, h2]
              _ = diff y := sdiff_union_inter _ _
          funext i
          have hi : (x i ≠ nearest (p i)) ↔ (y i ≠ nearest (p i)) := by
            have hm : i ∈ diff x ↔ i ∈ diff y := by rw [hdiff]
            simpa [diff] using hm
          rcases bit_cases (x i) with hxi | hxi <;> rcases bit_cases (y i) with hyi | hyi <;>
            rcases bit_cases (nearest (p i)) with hb | hb <;> simp_all
      _ = 2^heavy.card * small.card := by rw [card_product, card_powerset]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hB) (smallSubsets_card_le ι k)
  · have he : ballVertices p R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
    simp [he]

abbrev Syndrome (s : ℕ) := Fin s → Bit
abbrev NonzeroSyndrome (s : ℕ) := {v : Syndrome s // v ≠ 0}
abbrev Position (k s extra : ℕ) := (Fin k × NonzeroSyndrome s) ⊕ Fin extra

noncomputable def checks {k s extra : ℕ}
    (x : Word (Position k s extra)) : Fin k → Syndrome s :=
  fun b => ∑ v : NonzeroSyndrome s, x (Sum.inl (b,v)) • (v : Syndrome s)

noncomputable def correction {k s extra : ℕ}
    (z : Fin k → Syndrome s) : Word (Position k s extra) :=
  by
    classical
    exact fun i => match i with
      | Sum.inl (b,v) => if (v : Syndrome s) = z b then 1 else 0
      | Sum.inr _ => 0

private theorem checks_add {k s extra : ℕ} (x y : Word (Position k s extra)) :
    checks (x + y) = checks x + checks y := by
  ext b j
  simp [checks, add_smul, sum_add_distrib]

private theorem checks_sub {k s extra : ℕ} (x y : Word (Position k s extra)) :
    checks (x - y) = checks x - checks y := by
  ext b j
  simp [checks, sub_smul, sum_sub_distrib]

private theorem checks_correction {k s extra : ℕ} (z : Fin k → Syndrome s) :
    checks (@correction k s extra z) = z := by
  classical
  funext b
  by_cases hz : z b = 0
  · rw [checks, hz]
    apply sum_eq_zero
    intro v _
    simp [correction, hz, v.property]
  · let v₀ : NonzeroSyndrome s := ⟨z b,hz⟩
    change (∑ v : NonzeroSyndrome s, (if (v : Syndrome s) = z b then (1 : Bit) else 0) •
      (v : Syndrome s)) = z b
    rw [sum_eq_single v₀]
    · simp [v₀]
    · intro v _ hv
      have hne : (v : Syndrome s) ≠ z b := fun he => hv (Subtype.ext he)
      simp [hne]
    · simp

noncomputable def hamming {ι : Type*} [Fintype ι] (x y : Word ι) : ℕ :=
  by
    classical
    exact (univ.filter fun i => x i ≠ y i).card

private theorem correction_support {k s extra : ℕ} (z : Fin k → Syndrome s)
    (x : Word (Position k s extra)) :
    hamming x (x - correction z) ≤ k := by
  classical
  let groupOf : Position k s extra → Option (Fin k) := fun i => match i with
    | Sum.inl (b, _) => some b
    | Sum.inr _ => none
  have hcard : ((univ : Finset (Option (Fin k))).erase none).card = k := by
    rw [card_erase_of_mem (mem_univ _)]
    simp
  refine le_trans ?_ hcard.le
  apply card_le_card_of_injOn groupOf
  · intro i hi
    have hi' : correction z i ≠ 0 := by
      have hm := (mem_filter.mp hi).2
      intro hz
      apply hm
      simp [Pi.sub_apply, hz]
    cases i with
    | inr i => exact False.elim (hi' rfl)
    | inl i => simp [groupOf]
  · intro i hi j hj hij
    have support (i : Position k s extra) (hi : i ∈ univ.filter
        (fun j => x j ≠ x j - correction z j)) : correction z i ≠ 0 := by
      intro hz
      exact (mem_filter.mp hi).2 (by simp [hz])
    have hi' := support i hi
    have hj' := support j hj
    rcases i with ⟨b,u⟩ | i
    · rcases j with ⟨c,v⟩ | j
      · have hbc : b = c := by simpa [groupOf] using hij
        subst c
        have hu : (u : Syndrome s) = z b := by
          by_contra! hn
          exact hi' (by simp [correction, hn])
        have hv : (v : Syndrome s) = z b := by
          by_contra! hn
          exact hj' (by simp [correction, hn])
        have huv : u = v := Subtype.ext (hu.trans hv.symm)
        rw [huv]
      · exact False.elim (hj' rfl)
    · exact False.elim (hi' rfl)

noncomputable def zeroCode (k s extra : ℕ) : Finset (Word (Position k s extra)) :=
  by
    classical
    exact univ.filter fun x => checks x = 0

private theorem in_zeroCode {k s extra : ℕ} (x : Word (Position k s extra)) :
    x - correction (checks x) ∈ zeroCode k s extra := by
  classical
  have h : checks (x - correction (checks x)) = 0 := by
    rw [checks_sub, checks_correction, sub_self]
  simpa [zeroCode] using h

private noncomputable def syndromeEquiv (k s extra : ℕ) :
    Word (Position k s extra) ≃ (Fin k → Syndrome s) × {x // x ∈ zeroCode k s extra} where
  toFun x := ⟨checks x, ⟨x - correction (checks x), in_zeroCode x⟩⟩
  invFun v := v.2.val + correction v.1
  left_inv x := sub_add_cancel _ _
  right_inv := by
    rintro ⟨v, ⟨x,hx⟩⟩
    have hz : checks x = 0 := by simpa [zeroCode] using hx
    have he : checks (x + @correction k s extra v) = v := by
      rw [checks_add, checks_correction, hz, zero_add]
    apply Prod.ext
    · exact he
    · apply Subtype.ext
      change x + correction v - correction (checks (x + correction v)) = x
      rw [he, add_sub_cancel_right]

private theorem card_syndrome (s : ℕ) : Fintype.card (Syndrome s) = 2^s := by
  simp [Syndrome, Bit, ZMod.card]

private theorem card_position (k s extra : ℕ) :
    Fintype.card (Position k s extra) = k * (2^s-1) + extra := by
  classical
  have hz : Fintype.card (NonzeroSyndrome s) = 2^s-1 := by
    rw [Fintype.card_subtype_compl (fun v : Syndrome s => v = 0), card_syndrome]
    simp
  simp [Position, Fintype.card_sum, Fintype.card_prod, hz]

private theorem card_zeroCode (k s extra : ℕ) :
    (2^s)^k * (zeroCode k s extra).card = 2^(Fintype.card (Position k s extra)) := by
  classical
  have h := Fintype.card_congr (syndromeEquiv k s extra)
  simpa [Word, Fintype.card_prod, Fintype.card_fun, Bit, ZMod.card, card_syndrome] using h.symm

noncomputable def vertexCenter {ι : Type*} (x : Word ι) : ι → ℝ := fun i => bitReal (x i)

private theorem sqDistance_vertexCenter {ι : Type*} [Fintype ι] (x y : Word ι) :
    sqDistance x (vertexCenter y) = (hamming x y : ℝ) := by
  classical
  have hcard : (hamming x y : ℝ) = ∑ i ∈ (univ.filter fun i => x i ≠ y i), (1:ℝ) := by
    simp [hamming]
  rw [hcard, sum_filter]
  apply sum_congr rfl
  intro i _
  rcases bit_cases (x i) with hx | hx <;> rcases bit_cases (y i) with hy | hy <;>
    simp [vertexCenter, bitReal, hx, hy]

private theorem hamming_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (x y : Word κ) : hamming (x ∘ e) (y ∘ e) = hamming x y := by
  classical
  apply card_bij (fun i _ => e i)
  · simp
  · intro i _ j _ h
    exact e.injective h
  · intro j hj
    exact ⟨e.symm j, by simpa [Function.comp_def] using hj, e.apply_symm_apply j⟩

/-- For positive k, k blocks of a radius-one Hamming code give codes in every dimension. -/
theorem hamming_cover (d k : ℕ) (hk : 0 < k) :
    ∃ code : Finset (Word (Fin d)),
      (∀ x : Word (Fin d), ∃ y ∈ code, hamming x y ≤ k) ∧
      code.card * (d+1)^k ≤ (2*k)^k * 2^d := by
  classical
  let s := Nat.log 2 (d/k+1)
  let q := 2^s
  let extra := d-k*(q-1)
  have hq : q ≤ d/k+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero (d/k))
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hkd : k*(q-1) ≤ d := by
    have h := Nat.mul_le_mul_left k (show q-1 ≤ d/k by omega)
    exact h.trans (by simpa [mul_comm] using Nat.div_mul_le_self d k)
  have hsum : Fintype.card (Position k s extra) = d := by
    rw [card_position]
    change k*(q-1) + (d-k*(q-1)) = d
    omega
  let e : Fin d ≃ Position k s extra := (Fintype.equivFinOfCardEq hsum).symm
  let code := (zeroCode k s extra).image (fun y => y ∘ e)
  refine ⟨code, ?_, ?_⟩
  · intro x
    let X : Word (Position k s extra) := x ∘ e.symm
    let Y := X - correction (checks X)
    have hY : Y ∈ zeroCode k s extra := in_zeroCode X
    refine ⟨Y ∘ e, mem_image.mpr ⟨Y, hY, rfl⟩, ?_⟩
    have ex : X ∘ e = x := by funext i; simp [X, Function.comp_def]
    rw [← ex, hamming_reindex]
    exact correction_support (checks X) X
  · have hlo : d + 1 ≤ (2*k)*q := by
      have hs := Nat.lt_pow_succ_log_self (b := 2) (by decide) (d/k+1)
      have hu : d/k + 1 < 2*q := by simpa [s, q, pow_succ, mul_comm] using hs
      have hd : d + 1 ≤ k*(d/k + 1) := by
        have hmd := Nat.mod_lt d hk
        have he := Nat.div_add_mod d k
        rw [Nat.mul_add, mul_one]
        omega
      calc
        d + 1 ≤ k*(d/k+1) := hd
        _ ≤ k*(2*q) := Nat.mul_le_mul_left _ hu.le
        _ = (2*k)*q := by ring
    have hsz : (q^k) * (zeroCode k s extra).card = 2^d := by
      simpa [q, hsum] using card_zeroCode k s extra
    calc
      code.card * (d+1)^k ≤ (zeroCode k s extra).card * ((2*k)*q)^k :=
        Nat.mul_le_mul card_image_le (Nat.pow_le_pow_left hlo _)
      _ = (2*k)^k * (q^k * (zeroCode k s extra).card) := by rw [mul_pow]; ring
      _ = (2*k)^k * 2^d := by rw [hsz]

def ClosedCover (R : ℝ) {d : ℕ} (centers : Finset (Fin d → ℝ)) : Prop :=
  ∀ x : Word (Fin d), ∃ p ∈ centers, sqDistance x p ≤ R

def OpenCover (R : ℝ) {d : ℕ} (centers : Finset (Fin d → ℝ)) : Prop :=
  ∀ x : Word (Fin d), ∃ p ∈ centers, sqDistance x p < R

private theorem open_is_closed {R : ℝ} {d : ℕ} {C : Finset (Fin d → ℝ)}
    (h : OpenCover R C) : ClosedCover R C := by
  intro x
  obtain ⟨p,hp,h⟩ := h x
  exact ⟨p,hp,h.le⟩

private theorem card_word_finset (d : ℕ) :
    (univ : Finset (Word (Fin d))).card = 2^d := by
  simp [Word, Bit, ZMod.card]

private theorem lower_cover (k : ℕ) (R : ℝ) (hR : 0 ≤ R) (hk : R < (k : ℝ)+1) :
    ∃ A : ℕ, 0 < A ∧ ∀ (d : ℕ) (C : Finset (Fin d → ℝ)), ClosedCover R C →
      2^d ≤ A * (C.card * (d+1)^k) := by
  classical
  obtain ⟨B,hB⟩ := one_ball_bound k R hR hk
  refine ⟨2^B * (k+1), by positivity, ?_⟩
  intro d C hc
  have hs : (univ : Finset (Word (Fin d))) ⊆ C.biUnion (fun p => ballVertices p R) := by
    intro x _
    obtain ⟨p,hp,hd⟩ := hc x
    exact mem_biUnion.mpr ⟨p,hp,by simpa [ballVertices] using hd⟩
  calc
    2^d = (univ : Finset (Word (Fin d))).card := (card_word_finset d).symm
    _ ≤ (C.biUnion (fun p => ballVertices p R)).card := card_le_card hs
    _ ≤ ∑ p ∈ C, (ballVertices p R).card := card_biUnion_le
    _ ≤ ∑ _p ∈ C, 2^B * ((k+1) * (d+1)^k) := by
      apply sum_le_sum
      intro p _
      simpa only [Fintype.card_fin] using hB (Fin d) p
    _ = _ := by simp; ring

noncomputable def inwardCenter {d : ℕ} (x : Word (Fin d)) (δ : ℝ) : Fin d → ℝ :=
  fun i => if x i = 0 then δ else 1-δ

private theorem distance_inward {d : ℕ} (x y : Word (Fin d)) (δ : ℝ) :
    sqDistance x (inwardCenter y δ) =
      (d : ℝ) * δ^2 + (hamming x y : ℝ) * (1-2*δ) := by
  classical
  have hcard : (hamming x y : ℝ) = ∑ i ∈ (univ.filter fun i => x i ≠ y i), (1:ℝ) := by
    simp [hamming]
  calc
    sqDistance x (inwardCenter y δ) = ∑ i : Fin d,
        (δ^2 + (if x i ≠ y i then (1:ℝ) else 0) * (1-2*δ)) := by
      unfold sqDistance
      apply sum_congr rfl
      intro i _
      rcases bit_cases (x i) with hx | hx <;> rcases bit_cases (y i) with hy | hy <;>
        simp [bitReal, inwardCenter, hx, hy] <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_filter, ← hcard]
      simp [nsmul_eq_mul]

private theorem hamming_to_open {d k : ℕ} (hk : 0 < k) (x y : Word (Fin d))
    (hxy : hamming x y ≤ k) (R : ℝ) (hR : (k : ℝ) ≤ R) :
    sqDistance x (inwardCenter y (1 / (2*((d : ℝ)+1)))) < R := by
  let δ : ℝ := 1 / (2*((d : ℝ)+1))
  have hden : 0 < (2*((d : ℝ)+1)) := by positivity
  have hδ : 0 < δ := by positivity
  have hprod : 2*((d : ℝ)+1) * δ = 1 := by
    dsimp [δ]
    field_simp
  have hδd : 0 ≤ (d : ℝ) * δ := by positivity
  have ht : 0 ≤ 1-2*δ := by nlinarith
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hsmall : (d : ℝ)*δ < 2*(k : ℝ) := by nlinarith
  have hshrink := mul_lt_mul_of_pos_right hsmall hδ
  have hxyR : (hamming x y : ℝ) ≤ (k : ℝ) := by exact_mod_cast hxy
  change sqDistance x (inwardCenter y δ) < R
  rw [distance_inward]
  have hmul := mul_le_mul_of_nonneg_right hxyR ht
  nlinarith

private theorem upper_cover (k : ℕ) (R : ℝ) (hR : 0 < R) (hk : (k : ℝ) ≤ R) :
    ∃ B : ℕ, 0 < B ∧ ∀ d, ∃ C : Finset (Fin d → ℝ), OpenCover R C ∧
      C.card * (d+1)^k ≤ B * 2^d := by
  classical
  by_cases ht : k = 0
  · subst k
    refine ⟨1,by decide,fun d => ?_⟩
    refine ⟨univ.image (vertexCenter (ι := Fin d)), ?_, ?_⟩
    · intro x
      refine ⟨vertexCenter x,mem_image.mpr ⟨x,mem_univ x,rfl⟩,?_⟩
      simpa [sqDistance_vertexCenter, hamming] using hR
    · simpa [card_word_finset] using
        (card_image_le (f := vertexCenter (ι := Fin d)) (s := univ))
  · have hk' : 0 < k := Nat.pos_of_ne_zero ht
    refine ⟨(2*k)^k,by positivity,fun d => ?_⟩
    obtain ⟨code,hcode,hcard⟩ := hamming_cover d k hk'
    let δ : ℝ := 1 / (2*((d : ℝ)+1))
    refine ⟨code.image (fun y => inwardCenter y δ), ?_, ?_⟩
    · intro x
      obtain ⟨y,hy,hxy⟩ := hcode x
      exact ⟨inwardCenter y δ, mem_image.mpr ⟨y,hy,rfl⟩, hamming_to_open hk' x y hxy R hk⟩
    · exact (Nat.mul_le_mul_right _ card_image_le).trans hcard

/-- Fixed-radius covering of cube vertices, simultaneously for open and closed balls.
The free centers lie in Euclidean space, rather than being required to be cube vertices. -/
theorem covering_bounds (R : ℝ) (hR : 0 < R) :
    let k := ⌊R⌋₊
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧
      ∀ d,
        (∀ C : Finset (Fin d → ℝ), ClosedCover R C → 2^d ≤ A * (C.card * (d+1)^k)) ∧
        (∃ C : Finset (Fin d → ℝ), OpenCover R C ∧ C.card * (d+1)^k ≤ B * 2^d) := by
  dsimp
  obtain ⟨A,hA,hlo⟩ := lower_cover ⌊R⌋₊ R hR.le (Nat.lt_floor_add_one R)
  obtain ⟨B,hB,hhi⟩ := upper_cover ⌊R⌋₊ R hR (Nat.floor_le hR.le)
  exact ⟨A,B,hA,hB,fun d => ⟨hlo d,hhi d⟩⟩

theorem sqDistance_eq_euclidean {d : ℕ} (x : Word (Fin d)) (p : Fin d → ℝ) :
    sqDistance x p =
      dist (WithLp.toLp 2 (vertexCenter x) : EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 p) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem finite_cover_exists (d : ℕ) (R : ℝ) (hR : 0 < R) (strict : Bool) :
    ∃ n : ℕ, ∃ C : Finset (Fin d → ℝ), C.card = n ∧
      (if strict then OpenCover R C else ClosedCover R C) := by
  obtain ⟨_,_,_,_,h⟩ := covering_bounds R hR
  obtain ⟨C,hc,_⟩ := (h d).2
  refine ⟨C.card,C,rfl,?_⟩
  cases strict
  · exact open_is_closed hc
  · exact hc

/-- The minimum number of balls of squared radius R with arbitrary real centers. -/
noncomputable def coverNumber (d : ℕ) (R : ℝ) (hR : 0 < R) (strict : Bool) : ℕ :=
  by
    classical
    exact Nat.find (finite_cover_exists d R hR strict)

/-- The two inequalities express Theta of 2^d / (d+1)^floor(r^2) for each fixed positive r.
They hold in every dimension and with either convention for the ball boundary. -/
theorem minimum_covering_bounds (r : ℝ) (hr : 0 < r) :
    let k := ⌊r^2⌋₊
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ ∀ (d : ℕ) (strict : Bool),
      let n := coverNumber d (r^2) (sq_pos_of_pos hr) strict
      2^d ≤ A * (n * (d+1)^k) ∧ n * (d+1)^k ≤ B * 2^d := by
  classical
  let hR := sq_pos_of_pos hr
  obtain ⟨A,B,hA,hB,h⟩ := covering_bounds (r^2) hR
  refine ⟨A,B,hA,hB,?_⟩
  intro d strict
  obtain ⟨C,hC,hc⟩ := Nat.find_spec (finite_cover_exists d (r^2) hR strict)
  obtain ⟨D,hD,hcard⟩ := (h d).2
  have hclosed : ClosedCover (r^2) C := by
    cases strict
    · exact hc
    · exact open_is_closed hc
  have hmin : coverNumber d (r^2) hR strict ≤ D.card := by
    unfold coverNumber
    apply Nat.find_min'
    refine ⟨D,rfl,?_⟩
    cases strict
    · exact open_is_closed hD
    · exact hD
  have hC' : C.card = coverNumber d (r^2) hR strict := hC
  have hlow := (h d).1 C hclosed
  rw [hC'] at hlow
  exact ⟨hlow, (Nat.mul_le_mul_right _ hmin).trans hcard⟩

end CubeCovering
