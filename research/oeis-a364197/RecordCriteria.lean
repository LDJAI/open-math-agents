import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A364197: `a(n+1) = a(|n-a(n)^2|) + 1`, `a(0) = 0`

Source: https://oeis.org/A364197
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The sequence (offset 0) is defined by `a(0) = 0` and `a(n+1) = a(|n-a(n)^2|) + 1`. It starts
0, 1, 1, 2, 2, 1, 3, 3, 2, 3, 1, 4, 2, 3, 3, 2, 5, ...

Conjecture (formula section of the entry): `a(n) ~ (3n)^(1/3)`.

Formalization notes:
* The sequence is built as a list: `table k = [a(0), ..., a(k)]`, each step appending the next
  term. `Nat.dist n m` is `|n - m|`.
* In the first 200000 terms the index `|n - a(n)^2|` never exceeds `n`, so the back-reference
  always points to a term already computed.
-/

namespace OMA.S_oeis_a364197

/-- From `[a(0), ..., a(n)]` build `[a(0), ..., a(n+1)]`. -/
def extend (l : List ℕ) : List ℕ :=
  let n := l.length - 1
  let x := l.getD n 0
  l ++ [l.getD (Nat.dist n (x ^ 2)) 0 + 1]

/-- `table k = [a(0), ..., a(k)]`. -/
def table : ℕ → List ℕ
  | 0 => [0]
  | (k + 1) => extend (table k)

/-- A364197(n). -/
def a (n : ℕ) : ℕ :=
  (table n).getD n 0

/-- `a(n) ~ (3n)^(1/3)`. -/
@[simp] theorem len (n : ℕ) : (table n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, extend, ih]

theorem read_old {k n : ℕ} (h : k ≤ n) : (table n).getD k 0 = a k := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [table, extend, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
    simpa only [List.getD_eq_getElem?_getD] using ih

theorem next_lookup (n : ℕ) :
    a (n+1) = (table n).getD (Nat.dist n (a n ^ 2)) 0 + 1 := by
  unfold a
  rw [table, extend, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp only [len, Nat.add_sub_cancel, Nat.sub_self]
  rfl

theorem step (n : ℕ) (h : a n ^ 2 ≤ n) :
    a (n+1) = a (n - a n ^ 2) + 1 := by
  rw [next_lookup, Nat.dist_eq_sub_of_le_right h, read_old (Nat.sub_le _ _)]

theorem fallback (n : ℕ) (h : 2*n < a n ^ 2) : a (n+1) = 1 := by
  rw [next_lookup, Nat.dist_eq_sub_of_le (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by rw [len]; omega)]
  rfl

theorem pos (n : ℕ) : 0 < a (n+1) := by rw [next_lookup]; omega

theorem bound (n : ℕ) : a n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact Nat.le_refl 0
    | succ n =>
      by_cases h : 2*n < a n ^ 2
      · rw [fallback n h]; omega
      have hp : Nat.dist n (a n ^ 2) ≤ n := by unfold Nat.dist; omega
      rw [next_lookup, read_old hp]
      have := ih _ (Nat.lt_succ_of_le hp)
      omega
end OMA.S_oeis_a364197


namespace OMA.S_oeis_a364197

/-- All fixed finite relative precisions eventually hold for adjacent terms. -/
def Smooth : Prop := ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    m * a (n+1) ≤ m * a n + a n ∧ m * a n ≤ m * a (n+1) + a n

theorem escape (h : Smooth) (b : ℕ) : ∃ N, ∀ n ≥ N, b < a n := by
  obtain ⟨N, H⟩ := h (b+1)
  refine ⟨N, fun n hn => ?_⟩
  by_contra hb
  have hb := le_of_not_gt hb
  have flat (k : ℕ) (hk : n ≤ k) : a k = a n := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have ⟨h₁,h₂⟩ := H k (by omega)
      rw [ih] at h₁ h₂
      rcases lt_trichotomy (a (k+1)) (a n) with lt|eq|gt
      · have := Nat.mul_le_mul_left (b+1) lt
        change (b+1) * (a (k+1) + 1) ≤ _ at this
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      · exact eq
      · have := Nat.mul_le_mul_left (b+1) gt
        change (b+1) * (a n + 1) ≤ _ at this
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
  have e := step (n + a n ^ 2) (by rw [flat _ (by omega : n ≤ n + a n ^ 2)]; omega)
  rw [flat _ (by omega : n ≤ n + a n ^ 2 + 1), flat _ (by omega : n ≤ n + a n ^ 2),
    Nat.add_sub_cancel] at e
  omega

/-- Once 1 disappears, an increasing step cannot use a reflected address, apart
    from a finite initial segment. -/
theorem normal (N : ℕ) (h : ∀ n ≥ N, 1 < a n)
    (n : ℕ) (hn : N ≤ n) (hx : N ≤ a n) :
    ∃ p ≤ n, a (n+1) = a p + 1 ∧ n+1 ≤ p + (a n ^ 2 + 1) ∧
      (a n < a (n+1) → n+1 = p + (a n ^ 2 + 1)) := by
  have cap (k : ℕ) (hk : N ≤ k) : a k ^ 2 ≤ 2*k := by
    by_contra hf
    have hf := lt_of_not_ge hf
    have := h (k+1) (by omega)
    rw [fallback k hf] at this
    omega
  have h₀ := cap n hn
  by_cases he : a n ^ 2 ≤ n
  · exact ⟨_, Nat.sub_le n (a n ^ 2), step n he, by omega, by omega⟩
  let p := a n ^ 2 - n
  have hp : p ≤ n := by unfold p; omega
  have eq : a (n+1) = a p + 1 := by
    rw [next_lookup, Nat.dist_eq_sub_of_le (by omega), read_old hp]
  refine ⟨p,hp,eq,by omega,?_⟩
  intro hi
  have hl : a n ≤ a p := by omega
  have hpN : N ≤ p := le_trans hx (le_trans hl (bound p))
  have c := cap p hpN
  have d := cap (n+1) (by omega)
  have cc := Nat.pow_le_pow_left hl 2
  have dd := Nat.pow_le_pow_left (show a n + 1 ≤ a (n+1) from hi) 2
  have b : 0 < a n := by
    by_contra hz
    have hh : a n = 0 := by omega
    simp [hh] at he
  have z : a n ^ 2 + 3 ≤ (a n + 1)^2 := by simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  unfold p at cc c
  omega
end OMA.S_oeis_a364197

namespace OMA.S_oeis_a364197
open Asymptotics Filter Topology
noncomputable def x (n : ℕ) : ℝ := a n
theorem xpos {n : ℕ} (hn : 0 < n) : 0 < x n := by
  cases n with
  | zero => omega
  | succ k => unfold x; exact_mod_cast pos k

def Ratio := Tendsto (fun n : ℕ => x (n+1) / x n) atTop (𝓝 1)
theorem smooth_of_ratio (r : Ratio) : Smooth := by
  intro m
  have T : Tendsto (fun n : ℕ => (m : ℝ) * (x (n+1) / x n)) atTop (𝓝 (m : ℝ)) := by
    unfold Ratio at r; simpa using r.const_mul (m:ℝ)
  apply eventually_atTop.1
  filter_upwards [T.eventually (Ioi_mem_nhds (show (m:ℝ)-1 < m by linarith)),
    T.eventually (Iio_mem_nhds (show (m:ℝ) < m+1 by linarith)), eventually_gt_atTop 0] with n h₁ h₂ hn
  change (m:ℝ)-1 < _ at h₁
  change _ < (m:ℝ)+1 at h₂
  rw [← mul_div_assoc] at h₁ h₂
  have u := (div_lt_iff₀ (xpos hn)).mp h₂
  have v := (lt_div_iff₀ (xpos hn)).mp h₁
  have uu : (m:ℝ) * x (n+1) ≤ m * x n + x n := by linarith
  have vv : (m:ℝ) * x n ≤ m * x (n+1) + x n := by linarith
  unfold x at uu vv
  exact_mod_cast And.intro uu vv

theorem goes (h : Smooth) : Tendsto x atTop atTop := by
  unfold x; refine tendsto_natCast_atTop_atTop.comp (show Tendsto a atTop atTop from ?_)
  exact tendsto_atTop.2 fun b => eventually_atTop.2 (by
    obtain ⟨N,hN⟩ := escape h b
    exact ⟨N, fun n hn => (hN n hn).le⟩)

/-- Instantaneous cubic increment per ordinary backward step. -/
noncomputable def toll (n : ℕ) : ℝ :=
  (3 * x (n+1)^2 - 3 * x (n+1) + 1) / (x n ^ 2 + 1)

theorem toll_limit (r : Ratio) : Tendsto toll atTop (𝓝 3) := by
  have h : Tendsto (fun n => x (n+1) / x n) atTop (𝓝 1) := r
  have i : Tendsto (fun n => (x n)⁻¹) atTop (𝓝 0) := (goes (smooth_of_ratio r)).inv_tendsto_atTop
  have u := ((((h.pow 2).const_mul 3).sub ((h.mul i).const_mul 3)).add (i.pow 2)).div
    ((i.pow 2).const_add 1) (by norm_num)
  norm_num at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hx := (xpos hn).ne'
  unfold toll
  simp only [Pi.div_apply]
  field_simp

theorem envelope (r : Ratio) (ε : ℝ) (hp : 0 < ε) (hs : ε < 3) :
    ∃ C : ℝ, ∀ n : ℕ, (3-ε) * n - C ≤ x n ^ 3 ∧ x n ^ 3 ≤ (3+ε) * n + C := by
  have h := smooth_of_ratio r
  obtain ⟨N,H⟩ := escape h 1
  obtain ⟨K,HK⟩ := escape h N
  obtain ⟨L,HL⟩ := eventually_atTop.1 ((toll_limit r).eventually
    (Ioo_mem_nhds (show 3-ε < 3 by linarith) (show 3 < 3+ε by linarith)))
  let B := N+K+L+1
  let C := 3*(B:ℝ) + (B:ℝ)^3
  refine ⟨C,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hb : n ≤ B
    · have u : (n:ℝ) ≤ B := by exact_mod_cast hb
      have v : x n ^ 3 ≤ (B:ℝ)^3 := by
        unfold x
        exact_mod_cast Nat.pow_le_pow_left (le_trans (bound n) hb) 3
      have w : 0 ≤ x n ^ 3 := by unfold x; positivity
      unfold C
      constructor <;> nlinarith [show (0:ℝ) ≤ (B:ℝ)^3 by positivity]
    cases n with
    | zero => omega
    | succ n =>
      have nb : N+K+L+1 ≤ n := by unfold B at hb; omega
      obtain ⟨p,hp',e,le,eq⟩ := normal N H n (by omega) (HK n (by omega)).le
      have e' : x (n+1) = x p + 1 := by unfold x; exact_mod_cast e
      have le' : ((n+1:ℕ):ℝ) ≤ (p:ℝ) + (x n ^ 2 + 1) := by unfold x; exact_mod_cast le
      obtain ⟨lo,hi⟩ := ih p (by omega)
      have htl : 3-ε < toll n ∧ toll n < 3+ε := HL n (by omega)
      have den : 0 < x n ^ 2 + 1 := by positivity
      unfold toll at htl
      have t₁ := (lt_div_iff₀ den).mp htl.1
      have t₂ := (div_lt_iff₀ den).mp htl.2
      have alg : x (n+1)^3 = x p^3 + (3 * x (n+1)^2 - 3*x (n+1) + 1) := by rw [e']; ring
      constructor
      · linarith [mul_le_mul_of_nonneg_left le' (sub_nonneg.mpr hs.le)]
      · by_cases inc : a n < a (n+1)
        · have eq' : ((n+1:ℕ):ℝ) = (p:ℝ) + (x n ^ 2 + 1) := by
            unfold x; exact_mod_cast eq inc
          rw [eq']
          linarith
        · have dec : x (n+1)^3 ≤ x n^3 := by
            unfold x; exact_mod_cast Nat.pow_le_pow_left (le_of_not_gt inc) 3
          rw [Nat.cast_succ]
          linarith [(ih n (by omega)).2]
end OMA.S_oeis_a364197
namespace OMA.S_oeis_a364197
open Asymptotics Filter Topology
theorem cube_limit (r : Ratio) :
    Tendsto (fun n : ℕ => x n ^ 3 / (3*(n:ℝ))) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := min ε 1
  have hd : 0 < δ := lt_min he one_pos
  have hs : δ ≤ 1 := min_le_right _ _
  have hε : δ ≤ ε := min_le_left _ _
  obtain ⟨C,h⟩ := envelope r δ hd (by linarith)
  have tt : Tendsto (fun n : ℕ => δ * (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd
  filter_upwards [tt.eventually (eventually_gt_atTop C), eventually_gt_atTop 0] with n hn hp
  have nn : (0:ℝ) < n := by exact_mod_cast hp
  have den : 0 < 3 * (n:ℝ) := by positivity
  have t : C < δ * (n:ℝ) := hn
  obtain ⟨lo,hi⟩ := h n
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
      lt_div_iff₀ den, div_lt_iff₀ den]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hε nn.le]

noncomputable def scale (n : ℕ) := (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)

theorem suffices_ratio (r : Ratio) : x ~[atTop] scale := by
  have h := (cube_limit r).rpow_const (p := (1:ℝ)/3) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h
  apply isEquivalent_of_tendsto_one
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₀ := (xpos hn).le
  change (x n ^ 3 / (3*(n:ℝ))) ^ ((1:ℝ)/3) = x n / scale n
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul h₀]
  norm_num [scale]

theorem scale_ratio : Tendsto (fun n : ℕ => scale (n+1) / scale n) atTop (𝓝 1) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have h := (t.const_add 1).rpow_const (p := (1:ℝ)/3) (Or.inr (by norm_num))
  rw [add_zero, Real.one_rpow] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  unfold scale
  rw [← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  rw [Nat.cast_succ]
  field_simp

theorem necessary_ratio (t : x ~[atTop] scale) : Ratio := by
  have p {n : ℕ} (hn : 0 < n) : scale n ≠ 0 := by
    unfold scale
    positivity
  have h : Tendsto (fun n => x n / scale n) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one ((eventually_gt_atTop 0).mono fun _ hn => p hn)).mp t
  have r := ((h.comp (tendsto_add_atTop_nat 1)).mul scale_ratio).div h one_ne_zero
  rw [one_mul,div_one] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply, Function.comp_apply]
  have pn := p hn
  have pm : scale (n+1) ≠ 0 := p (Nat.succ_pos n)
  have q := (xpos hn).ne'
  field_simp

theorem target_iff_ratio :
    (Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (3 * (n : ℝ)) ^ ((1 : ℝ) / 3))) ↔
    Tendsto (fun n : ℕ => (a (n+1) : ℝ) / (a n : ℝ)) atTop (𝓝 1) :=
  ⟨necessary_ratio, suffices_ratio⟩
#print axioms target_iff_ratio
end OMA.S_oeis_a364197
namespace OMA.S_oeis_a364197

/-- The first invalid address would give an infinite arithmetic growth branch
    interleaved with 1's. This makes the finite counterexample search conclusive
    in the event of a hit. -/
theorem trap (n : ℕ) (h : 2*n < a n ^ 2) (j : ℕ) :
    2*(n+2*j) < a (n+2*j) ^ 2 ∧ a (n+2*j) = a n + j ∧ a (n+2*j+1) = 1 := by
  have hn : 2 ≤ a n := by
    by_contra! ht
    have u := Nat.pow_le_pow_left (show a n ≤ 1 by omega) 2
    have hu : a n ^ 2 ≤ 1 := le_trans u (by decide)
    have b := bound n
    have : n = 0 := by omega
    subst n
    have f : a 0 = 0 := rfl
    rw [f] at h
    norm_num at h
  induction j with
  | zero => simpa using And.intro h (fallback n h)
  | succ j ih =>
    obtain ⟨hs,he,ho⟩ := ih
    have e := step (n+2*j+1) (by rw [ho]; simp)
    rw [ho, one_pow, Nat.add_sub_cancel] at e
    rw [show n + 2 * (j+1) = n+2*j+1+1 by omega]
    have hh : 2*(n+2*j+1+1) < a (n+2*j+1+1)^2 := by
      rw [e]
      nlinarith
    exact ⟨hh,by omega,fallback _ hh⟩

/-- A bound on a finite prefix forces a cubic bound on its length. -/
theorem prefix_bound (b n : ℕ) (h : ∀ i ≤ n, a i ≤ b) :
    n ≤ (b^2 + 1)*a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hx := Nat.pow_le_pow_left (h n (by omega)) 2
      by_cases hs : a n ^ 2 ≤ n
      · have h' := ih (n-a n^2) (by omega) (fun i hi => h i (by omega))
        rw [step n hs, Nat.mul_add, Nat.mul_one]
        omega
      · have := Nat.mul_le_mul_left (b^2+1) (show 1 ≤ a (n+1) from pos n)
        rw [Nat.mul_one] at this
        omega

theorem large_in_prefix (b : ℕ) : ∃ i ≤ b^3+b+1, b < a i := by
  by_contra! h
  have u := prefix_bound b _ h
  have v := Nat.mul_le_mul_left (b^2+1) (h _ (le_refl _))
  nlinarith [le_trans u v]

theorem every_value (b : ℕ) : ∃ i ≤ b^3+b+1, a i = b := by
  obtain ⟨i,hi,ha⟩ := large_in_prefix b
  suffices ∀ n : ℕ, b ≤ a n → ∃ j ≤ n, a j = b by
    obtain ⟨j,hj,e⟩ := this i ha.le
    exact ⟨j,hj.trans hi,e⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he : b = a n
    · exact ⟨n, le_rfl, he.symm⟩
    by_cases hz : b = 0
    · exact ⟨0,Nat.zero_le _,hz.symm⟩
    cases n with
    | zero => have := bound 0; omega
    | succ n =>
      by_cases hs : 2*n < a n ^ 2
      · rw [fallback n hs] at hn he; omega
      have hp : Nat.dist n (a n ^ 2) ≤ n := by unfold Nat.dist; omega
      rw [next_lookup, read_old hp] at hn he
      obtain ⟨j,hj,e⟩ := ih _ (Nat.lt_succ_of_le hp) (by omega)
      exact ⟨j,by omega,e⟩
#print axioms every_value
#print axioms trap
end OMA.S_oeis_a364197
namespace OMA.S_oeis_a364197
open Asymptotics Filter Topology

theorem scale_nonneg (n : ℕ) : 0 ≤ scale n := by unfold scale; positivity
theorem scale_pos {n : ℕ} (h : 0 < n) : 0 < scale n := by unfold scale; positivity

theorem scale_cube (n : ℕ) : scale n ^ 3 = 3*(n:ℝ) := by
  unfold scale
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem scale_mono : Monotone scale := by
  intro i j h
  unfold scale
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  gcongr

theorem scale_goes : Tendsto scale atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have t : Tendsto (fun n : ℕ => 3*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [t.eventually (eventually_ge_atTop (b^3))] with n hn
  have h : b^3 ≤ scale n ^3 := by rw [scale_cube]; exact hn
  by_contra! hh
  have := pow_lt_pow_left₀ hh (scale_nonneg n) (by decide : 3 ≠ 0)
  exact (not_lt.mpr h) this

/-- Only an upper bound, with no assumption on the lower tail. -/
def Upper : Prop := ∀ t : ℝ, 1 < t → ∀ᶠ n in atTop, x n < t * scale n

theorem square_control (h : Upper) {s : ℝ} (hs : 1 < s) :
    ∀ᶠ n in atTop, x n ^ 2 + 1 ≤ s * scale (n+1)^2 := by
  let d := min ((s-1)/4) 1
  have dp : 0 < d := lt_min (by linarith) one_pos
  have ds : (1+d)^2 + d ≤ s := by
    have : d ≤ (s-1)/4 := min_le_left _ _
    have : d ≤ 1 := min_le_right _ _
    nlinarith
  filter_upwards [h (1+d) (by linarith), scale_goes.eventually (eventually_ge_atTop (1/d)),
    scale_goes.eventually (eventually_ge_atTop 1)] with n hn h₁ h₂
  have sn : scale n ≤ scale (n+1) := scale_mono (Nat.le_succ _)
  have ha := (div_le_iff₀ dp).mp (show 1/d ≤ scale n from h₁)
  have hb : 1 ≤ scale (n+1) := le_trans h₂ sn
  have hc : 1 ≤ d * scale (n+1)^2 := by
    have : scale n ≤ scale (n+1)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left this dp.le]
  have hq : x n ≤ (1+d)*scale (n+1) :=
    hn.le.trans (mul_le_mul_of_nonneg_left sn (by linarith))
  have hq' := pow_le_pow_left₀ (show 0 ≤ x n by unfold x; positivity) hq 2
  linarith [mul_le_mul_of_nonneg_right ds (sq_nonneg (scale (n+1)))]

theorem scale_step (h : Upper) {t : ℝ} (ht : 1 < t) :
    ∀ᶠ n in atTop, ∃ p ≤ n, x (n+1) = x p + 1 ∧ scale (n+1) ≤ scale p + t := by
  let s := (1+t)/2
  have hs : 1 < s := by unfold s; linarith
  have st : s < t := by unfold s; linarith
  have lim := scale_goes.comp (tendsto_add_atTop_nat 1)
  filter_upwards [square_control h hs, lim.eventually (eventually_ge_atTop (3*s)),
    lim.eventually (eventually_ge_atTop (t^2/(t-s)))] with n hsq hbig hlarge
  let z := scale (n+1)
  have hz : 3*s ≤ z := hbig
  have hc : z^3 = 3*((n:ℝ)+1) := by unfold z; rw [scale_cube, Nat.cast_succ]
  have hu : x n ^ 2 + 1 ≤ (n:ℝ)+1 := by
    change x n ^ 2 + 1 ≤ s * z ^ 2 at hsq
    linarith [mul_le_mul_of_nonneg_right hz (sq_nonneg z)]
  have ok : a n ^ 2 ≤ n := by
    have u : x n ^ 2 ≤ (n:ℝ) := by linarith
    unfold x at u
    exact_mod_cast u
  let p := n - a n ^ 2
  refine ⟨p,Nat.sub_le _ _,by unfold x; exact_mod_cast step n ok,?_⟩
  have rel : (p:ℝ) + x n ^ 2 = n := by
    unfold p x; exact_mod_cast Nat.sub_add_cancel ok
  have pc := scale_cube p
  have hL : t^2 ≤ z * (t-s) := (div_le_iff₀ (by linarith : 0 < t-s)).mp hlarge
  have hZ := mul_le_mul_of_nonneg_left hL (show 0 ≤ z by linarith)
  change x n ^ 2 + 1 ≤ s * z ^ 2 at hsq
  change z ≤ scale p + t
  by_contra! hh
  have hk := pow_lt_pow_left₀ (show scale p < z-t by linarith) (scale_nonneg p) (by decide : 3 ≠ 0)
  have tp : 0 < t := by linarith
  linarith [show 0 < t^3 by positivity]

theorem lower_envelope (h : Upper) {t : ℝ} (ht : 1 < t) :
    ∃ C : ℝ, ∀ n, scale n ≤ t*x n + C := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (scale_step h ht)
  refine ⟨scale N, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hb : n ≤ N
    · have : 0 < t := by linarith
      exact (scale_mono hb).trans (le_add_of_nonneg_left (by unfold x; positivity))
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨p,hp,eq,lo⟩ := hN n (by omega)
      rw [eq]
      linarith [ih p (Nat.lt_succ_of_le hp)]

theorem target_iff_upper : (x ~[atTop] scale) ↔ Upper := by
  have nz : ∀ᶠ n in (atTop : Filter ℕ), scale n ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ hn => (scale_pos hn).ne'
  rw [isEquivalent_iff_tendsto_one nz, tendsto_order]
  constructor
  · intro H b hb
    filter_upwards [H.2 b hb,eventually_gt_atTop 0] with n hn hp
    exact (div_lt_iff₀ (scale_pos hp)).mp hn
  intro U
  constructor
  · intro b hb
    let t := 2-b
    have ht : 1 < t := by unfold t; linarith
    have ha : 0 < 1 - t*b := by unfold t; nlinarith [sq_pos_of_pos (sub_pos.mpr hb)]
    obtain ⟨C,hC⟩ := lower_envelope U ht
    have L := scale_goes.const_mul_atTop ha
    filter_upwards [L.eventually (eventually_gt_atTop C),eventually_gt_atTop 0] with n hn hp
    apply (lt_div_iff₀ (scale_pos hp)).mpr
    have hh : C < (1-t*b)*scale n := hn
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ t by linarith)
    linarith [hC n]
  · intro b hb
    filter_upwards [U b hb,eventually_gt_atTop 0] with n hn hp
    exact (div_lt_iff₀ (scale_pos hp)).mpr hn
#print axioms target_iff_upper
end OMA.S_oeis_a364197
namespace OMA.S_oeis_a364197
open Asymptotics Filter Topology

def NewHigh (n : ℕ) : Prop := ∀ i ≤ n, a i < a (n+1)

/-- At a new high k there is an occurrence of k-1 at least k²/t places earlier.
    Equivalently the *first* occurrence of k-1 is at least that far back. -/
def Spacing : Prop := ∀ t : ℝ, 1 < t → ∀ᶠ n in atTop, NewHigh n →
    ∃ p ≤ n, a (n+1) = a p + 1 ∧ x (n+1)^2 ≤ t * ((n:ℝ) + 1 - p)

theorem spacing_of_ratio (h : Ratio) : Spacing := by
  intro t ht
  have S := smooth_of_ratio h
  obtain ⟨N,H⟩ := escape S 1
  obtain ⟨K,K'⟩ := escape S N
  unfold Ratio at h
  have hq := h.pow 2
  rw [one_pow] at hq
  filter_upwards [hq.eventually (Iio_mem_nhds ht),eventually_ge_atTop N,
    eventually_ge_atTop K, eventually_gt_atTop 0] with n hn nh nk hp
  intro recd
  obtain ⟨p,ple,e,_,lag⟩ := normal N H n nh (K' n nk).le
  refine ⟨p,ple,e,?_⟩
  have le : ((n:ℝ)+1) = (p:ℝ) + (x n ^ 2 + 1) := by
    unfold x
    exact_mod_cast lag (recd n le_rfl)
  have f : (x (n+1) / x n)^2 < t := hn
  rw [div_pow] at f
  have u := (div_lt_iff₀ (pow_pos (xpos hp) 2)).mp f
  rw [le]
  linarith

theorem records_bound (h : Spacing) {t : ℝ} (ht : 1 < t) :
    ∃ C : ℝ, ∀ n : ℕ, x n ^ 3 ≤ 3*t*n+C := by
  obtain ⟨N,H⟩ := eventually_atTop.1 (h t ht)
  have tp : 0 < t := by linarith
  refine ⟨(N:ℝ)^3,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hb : n ≤ N
    · have h' : x n ^3 ≤ (N:ℝ)^3 := by
        unfold x; exact_mod_cast Nat.pow_le_pow_left ((bound n).trans hb) 3
      exact h'.trans (le_add_of_nonneg_left (by positivity))
    cases n with
    | zero => omega
    | succ n =>
      by_cases hr : NewHigh n
      · obtain ⟨p,ple,e,lag⟩ := H n (by omega) hr
        have hx : x (n+1) = x p + 1 := by unfold x; exact_mod_cast e
        have inc : x (n+1)^3 ≤ x p^3 + 3*x (n+1)^2 := by
          rw [hx]
          linarith [show 0 ≤ x p by unfold x; positivity]
        rw [Nat.cast_succ]
        linarith [ih p (Nat.lt_succ_of_le ple)]
      · unfold NewHigh at hr
        push Not at hr
        obtain ⟨i,hi,e⟩ := hr
        have u : x (n+1)^3 ≤ x i^3 := by
          unfold x; exact_mod_cast Nat.pow_le_pow_left e 3
        have l : (i:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hi.trans (Nat.le_succ n)
        exact u.trans ((ih i (by omega)).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left l (by positivity)) _))

theorem upper_of_spacing (h : Spacing) : Upper := by
  intro t ht
  have tp : 0 < t := by linarith
  obtain ⟨C,H⟩ := records_bound h ht
  have hi : t < t^3 := by nlinarith [mul_pos tp (show 0 < t^2 - 1 by nlinarith)]
  have L : Tendsto (fun n : ℕ => (3*(t^3-t))*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
  filter_upwards [L.eventually (eventually_gt_atTop C)] with n hn
  have hh : C < 3*(t^3-t)*(n:ℝ) := hn
  by_contra! neg
  have u := pow_le_pow_left₀ (mul_nonneg tp.le (scale_nonneg n)) neg 3
  rw [mul_pow,scale_cube] at u
  linarith [H n]

theorem target_iff_record_spacing :
    (Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (3 * (n : ℝ)) ^ ((1 : ℝ) / 3))) ↔ Spacing :=
  ⟨fun h => spacing_of_ratio (necessary_ratio h),
   fun h => target_iff_upper.mpr (upper_of_spacing h)⟩
#print axioms target_iff_record_spacing
end OMA.S_oeis_a364197
namespace OMA.S_oeis_a364197
open Asymptotics Filter Topology

/-- There are eventually no undershoots of any fixed relative size. -/
def Lower : Prop := ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ n in atTop, r * scale n < x n

theorem lower_goes (h : Lower) : Tendsto x atTop atTop := by
  have u := scale_goes.const_mul_atTop (by norm_num : (0:ℝ) < 1/2)
  exact tendsto_atTop_mono' _ ((h (1/2) (by norm_num) (by norm_num)).mono
    fun _ hn => hn.le) u

theorem cap_square (n : ℕ) (hn : 6 ≤ scale (n+1)) :
    scale (n+1)^2 ≤ scale n^2 + 1 := by
  let z := scale (n+1)
  let y := scale n
  have hm : y ≤ z := scale_mono (Nat.le_succ _)
  have hc : z^3 - y^3 = 3 := by unfold z y; rw [scale_cube,scale_cube,Nat.cast_succ];ring
  have hy : 0 ≤ y := scale_nonneg _
  have hz : 6 ≤ z := hn
  have hl : 0 < z^2 + z*y + y^2 := by nlinarith
  apply le_of_mul_le_mul_left _ hl
  change _ * z^2 ≤ _ * (y^2 + 1)
  have ht := congrArg (fun u : ℝ => u * (z+y)) hc
  linarith [show 3*(z+y) ≤ z^2 + z*y + y^2 by nlinarith]

theorem high_cost (h : Lower) {r : ℝ} (rp : 0 < r) (ru : r < 1) :
    ∀ᶠ n in atTop, a n < a (n+1) →
      ∃ p ≤ n, x (n+1) = x p + 1 ∧ scale p + r^2 ≤ scale (n+1) := by
  have g := lower_goes h
  obtain ⟨N,H⟩ := eventually_atTop.1 (g.eventually (eventually_gt_atTop 1))
  have HN : ∀ n ≥ N, 1 < a n := by
    intro n hn
    have h' : 1 < x n := H n hn
    unfold x at h'; exact_mod_cast h'
  filter_upwards [eventually_ge_atTop N, g.eventually (eventually_ge_atTop (N:ℝ)),
    h r rp ru, (scale_goes.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop 6)]
    with n hn hN hr hs
  intro inc
  have ge : N ≤ a n := by
    have u : (N:ℝ) ≤ x n := hN
    unfold x at u; exact_mod_cast u
  obtain ⟨p,hp,e,_,eq⟩ := normal N HN n hn ge
  refine ⟨p,hp,by unfold x; exact_mod_cast e,?_⟩
  have eq' : (n:ℝ)+1 = p + (x n ^ 2 + 1) := by unfold x; exact_mod_cast eq inc
  let z := scale (n+1)
  let y := scale p
  have sz : 6 ≤ z := hs
  have cn : z^3 - y^3 = 3*(x n^2+1) := by
    unfold z y; rw [scale_cube,scale_cube,Nat.cast_succ];linarith
  have sm : r^2 * z^2 ≤ x n^2 + 1 := by
    have a₁ := mul_le_mul_of_nonneg_left (cap_square n sz) (sq_nonneg r)
    have a₂ := pow_le_pow_left₀ (mul_nonneg rp.le (scale_nonneg n)) hr.le 2
    unfold z
    linarith [show r^2 ≤ 1 by nlinarith]
  have ym : 0 ≤ y := scale_nonneg p
  have yz : y ≤ z := scale_mono (by omega : p ≤ n+1)
  have h₁ := mul_nonneg (sub_nonneg.mpr yz) (show 0 ≤ 2*z^2-z*y-y^2 by nlinarith)
  change y + r^2 ≤ z
  apply le_of_mul_le_mul_left _ (show 0 < z^2 by nlinarith)
  linarith

theorem from_lower (h : Lower) {r : ℝ} (rp : 0 < r) (ru : r < 1) :
    ∃ C : ℝ, ∀ n, r^2 * x n ≤ scale n + C := by
  obtain ⟨N,H⟩ := eventually_atTop.1 (high_cost h rp ru)
  refine ⟨r^2 * N,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hb : n ≤ N
    · have b : x n ≤ N := by unfold x; exact_mod_cast (bound n).trans hb
      exact (mul_le_mul_of_nonneg_left b (sq_nonneg r)).trans (le_add_of_nonneg_left (scale_nonneg n))
    cases n with
    | zero => omega
    | succ n =>
      by_cases inc : a n < a (n+1)
      · obtain ⟨p,hp,e,l⟩ := H n (by omega) inc
        rw [e]
        linarith [ih p (Nat.lt_succ_of_le hp)]
      · have d : x (n+1) ≤ x n := by unfold x; exact_mod_cast le_of_not_gt inc
        linarith [mul_le_mul_of_nonneg_left d (sq_nonneg r), ih n (Nat.lt_succ_self _),
          scale_mono (Nat.le_succ n)]

theorem target_iff_lower : (x ~[atTop] scale) ↔ Lower := by
  constructor
  · intro T r _ hr
    have nz : ∀ᶠ n in (atTop : Filter ℕ), scale n ≠ 0 :=
      (eventually_gt_atTop 0).mono fun _ hn => (scale_pos hn).ne'
    have L := (isEquivalent_iff_tendsto_one nz).mp T
    filter_upwards [L.eventually (Ioi_mem_nhds hr),eventually_gt_atTop 0] with n hn hp
    exact (lt_div_iff₀ (scale_pos hp)).mp hn
  intro h
  apply target_iff_upper.mpr
  intro t ht
  have tp : 0 < t := by linarith
  let r := (t+1)/(2*t)
  have rp : 0 < r := by unfold r; positivity
  have ru : r < 1 := by unfold r; rw [div_lt_iff₀ (by positivity)]; linarith
  have k : 0 < r^2*t-1 := by
    unfold r
    field_simp
    nlinarith [sq_pos_of_pos (sub_pos.mpr ht)]
  obtain ⟨C,H⟩ := from_lower h rp ru
  filter_upwards [(scale_goes.const_mul_atTop k).eventually (eventually_gt_atTop C)] with n hn
  have c : C < (r^2*t-1)*scale n := hn
  apply lt_of_mul_lt_mul_left _ (sq_nonneg r)
  linarith [H n]

theorem oscillation_if_false (hf : ¬ (x ~[atTop] scale)) :
    (∃ t : ℝ, 1 < t ∧ ∃ᶠ n in atTop, t * scale n ≤ x n) ∧
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ᶠ n in atTop, x n ≤ r * scale n) := by
  have u : ¬ Upper := mt target_iff_upper.mpr hf
  have l : ¬ Lower := mt target_iff_lower.mpr hf
  unfold Upper at u
  unfold Lower at l
  push Not at u l
  simpa only [not_lt] using And.intro u l
#print axioms oscillation_if_false
end OMA.S_oeis_a364197
namespace OMA.S_oeis_a364197
open Asymptotics Filter Topology
def BoundedRecordJumps (B : ℕ) : Prop := ∀ n, NewHigh n → a (n+1) ≤ a n + B

/-- Only the jumps from 1 need to be controlled to rule out invalid addresses. -/
theorem safe (B : ℕ) (h : ∀ᶠ m in atTop, NewHigh m → a m = 1 → a (m+1) ≤ B)
    (n : ℕ) : a n ^ 2 ≤ 2*n := by
  obtain ⟨N,H⟩ := eventually_atTop.1 h
  by_contra! hn
  let j := n+B+N+2
  have hit := trap n hn j
  have before := trap n hn (j+1)
  let k := n+2*j+1
  have hh : a (k+1) = a n + (j+1) := by
    rw [show k+1 = n+2*(j+1) by unfold k;omega]
    exact before.2.1
  have new : NewHigh k := by
    intro i hi
    rw [hh]
    unfold k at hi
    by_cases l : i < n
    · have := bound i
      unfold j; omega
    let s := (i-n)/2
    have u : s ≤ j := by unfold s;omega
    rcases (show i = n+2*s ∨ i = n+2*s+1 by unfold s;omega) with e|e
    · rw [e,(trap n hn s).2.1];omega
    · rw [e,(trap n hn s).2.2];unfold j;omega
  have hk := H k (by unfold k j; omega) new hit.2.2
  rw [hh] at hk
  unfold j at hk
  omega

theorem unreflected (capAll : ∀ k, a k ^ 2 ≤ 2*k) (n : ℕ) (inc : a n < a (n+1)) :
    a n ^ 2 ≤ n := by
  by_contra! hn
  have cap := capAll n
  let p := a n ^ 2 - n
  have hp : p ≤ n := by unfold p; omega
  have e : a (n+1) = a p + 1 := by
    rw [next_lookup, Nat.dist_eq_sub_of_le hn.le, read_old hp]
  have hh := (Nat.pow_le_pow_left (show a n ≤ a p by omega) 2).trans (capAll p)
  have hj := (Nat.pow_le_pow_left (show a n + 1 ≤ a (n+1) from inc) 2).trans (capAll (n+1))
  have b : 0 < a n := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hn
  have z : a n ^ 2 + 3 ≤ (a n + 1)^2 := by nlinarith
  unfold p at hh
  omega

theorem jump_barrier (B : ℕ) (h : BoundedRecordJumps B) (n : ℕ) :
    (a n - B)^3 ≤ 3*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [show a 0 = 0 by rfl]
    | succ n =>
      by_cases recd : NewHigh n
      · have ok := unreflected (safe (B+1) (Eventually.of_forall fun k hk he => by have := h k hk; omega)) n (recd n le_rfl)
        have bound' := h n recd
        let p := n - a n ^ 2
        have q := ih p (by unfold p;omega)
        have eq : a (n+1) = a p + 1 := step n ok
        by_cases small : a (n+1) ≤ B
        · simp [Nat.sub_eq_zero_of_le small]
        let d := a p - B
        have ed : a (n+1) - B = d + 1 := by unfold d; omega
        have v := Nat.pow_le_pow_left (show d+1 ≤ a n by omega) 2
        have w : p + a n ^ 2 = n := Nat.sub_add_cancel ok
        rw [ed]
        change d^3 ≤ 3*p at q
        nlinarith
      · unfold NewHigh at recd
        push Not at recd
        obtain ⟨i,hi,v⟩ := recd
        exact (Nat.pow_le_pow_left (Nat.sub_le_sub_right v B) 3).trans
          ((ih i (by omega)).trans (by omega))

theorem target_of_bounded_record_jumps (B : ℕ) (h : BoundedRecordJumps B) :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)) := by
  apply target_iff_upper.mpr
  intro t ht
  have g := scale_goes.const_mul_atTop (sub_pos.mpr ht)
  filter_upwards [g.eventually (eventually_gt_atTop (B:ℝ))] with n hn
  have hc : ((a n - B : ℕ):ℝ)^3 ≤ scale n ^ 3 := by
    rw [scale_cube];exact_mod_cast jump_barrier B h n
  have l : ((a n - B : ℕ):ℝ) ≤ scale n := by
    by_contra! hh
    exact (not_lt.mpr hc) (pow_lt_pow_left₀ hh (scale_nonneg n) (by decide : 3 ≠ 0))
  have u : x n ≤ ((a n - B : ℕ):ℝ) + B := by
    unfold x;exact_mod_cast (show a n ≤ a n - B + B by omega)
  have hh : (B:ℝ) < (t-1)*scale n := hn
  linarith
#print axioms target_of_bounded_record_jumps
end OMA.S_oeis_a364197
namespace OMA.S_oeis_a364197
open Asymptotics Filter Topology

/-- Relative jump size tends to zero along the strict record times. -/
def RecordControl : Prop := ∀ t : ℝ, 1 < t → ∀ᶠ n in atTop, NewHigh n →
    x (n+1) ≤ t * x n

theorem target_iff_record_control :
    (Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (3 * (n : ℝ)) ^ ((1 : ℝ) / 3))) ↔ RecordControl := by
  constructor
  · intro T t ht
    have r := necessary_ratio T
    unfold Ratio at r
    filter_upwards [r.eventually (Iio_mem_nhds ht),eventually_gt_atTop 0] with n hn hp
    exact fun _ => ((div_lt_iff₀ (xpos hp)).mp hn).le
  intro h
  apply target_iff_record_spacing.mpr
  intro t ht
  let d := min ((t-1)/3) 1
  have dp : 0 < d := lt_min (by linarith) one_pos
  have ds : (1+d)^2 ≤ t := by
    have : d ≤ (t-1)/3 := min_le_left _ _
    have : d ≤ 1 := min_le_right _ _
    nlinarith
  filter_upwards [h (1+d) (by linarith)] with n hn
  intro hi
  have cap : ∀ k, a k ^ 2 ≤ 2*k := by
    apply safe 2
    filter_upwards [h 2 (by norm_num)] with m hm
    intro hi hx
    have q : a (m+1) ≤ 2 * a m := by
      have l := hm hi
      unfold x at l; exact_mod_cast l
    omega
  have ok := unreflected cap n (hi n le_rfl)
  let p := n - a n^2
  refine ⟨p,Nat.sub_le _ _,step n ok,?_⟩
  have lag : (p:ℝ) + x n ^ 2 = (n:ℝ) := by
    unfold p x;exact_mod_cast Nat.sub_add_cancel ok
  have u := pow_le_pow_left₀ (show 0 ≤ x (n+1) by unfold x; positivity) (hn hi) 2
  have v : (n:ℝ) + 1 - p = x n ^ 2 + 1 := by linarith
  rw [v]; linarith [mul_le_mul_of_nonneg_right ds (sq_nonneg (x n))]

theorem arbitrarily_high (r : ℝ) (hr : r < 1) :
    ∃ᶠ n in atTop, r * scale n < x n := by
  by_contra hn
  have u : ∀ᶠ n in atTop, x n ≤ r * scale n := by
    simpa only [not_lt] using (not_frequently.mp hn)
  have U : Upper := by
    intro t ht
    filter_upwards [u,eventually_gt_atTop 0] with n h hp
    exact h.trans_lt (mul_lt_mul_of_pos_right (by linarith) (scale_pos hp))
  have T := target_iff_upper.mpr U
  have nz : ∀ᶠ n in (atTop : Filter ℕ), scale n ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ hn => (scale_pos hn).ne'
  obtain ⟨n,hn',p,l⟩ := (u.and ((eventually_gt_atTop 0).and
    (((isEquivalent_iff_tendsto_one nz).mp T).eventually (Ioi_mem_nhds hr)))).exists
  exact (not_lt.mpr hn') ((lt_div_iff₀ (scale_pos p)).mp l)

theorem arbitrarily_low (t : ℝ) (ht : 1 < t) :
    ∃ᶠ n in atTop, x n < t * scale n := by
  by_contra hn
  have u : ∀ᶠ n in atTop, t * scale n ≤ x n := by
    simpa only [not_lt] using (not_frequently.mp hn)
  have L : Lower := by
    intro r _ hr
    filter_upwards [u,eventually_gt_atTop 0] with n h hp
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (scale_pos hp)) h
  have U := target_iff_upper.mp (target_iff_lower.mpr L)
  obtain ⟨n,h,g⟩ := (u.and (U t ht)).exists
  exact (not_lt.mpr h) g

#print axioms target_iff_record_control
#print axioms arbitrarily_high
#print axioms arbitrarily_low
end OMA.S_oeis_a364197

#print axioms OMA.S_oeis_a364197.jump_barrier
#print axioms OMA.S_oeis_a364197.normal
#print axioms OMA.S_oeis_a364197.target_iff_lower
#print OMA.S_oeis_a364197.RecordControl
#check OMA.S_oeis_a364197.target_iff_record_control
