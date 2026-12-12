import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

/- LDJAI research on A363295. The two definitions below are from the
   official statement at 399367a70921e6fe29da1977f4b5a033a50376c0
   (credited to Sudharsan Rajendiran). No conjecture is assumed. -/
namespace OMA.S_oeis_a363295

/-- The unitary divisors of `n`: divisors `d` with `gcd(d, n/d) = 1`. -/
def unitaryDivisors (n : ℕ) : Finset ℕ := n.divisors.filter fun d => Nat.Coprime d (n / d)

/-- `n` is a unitary weird number (A064114): unitary abundant but not unitary pseudoperfect. -/
def IsUnitaryWeird (n : ℕ) : Prop :=
  2 * n < ∑ d ∈ unitaryDivisors n, d ∧
    ¬ ∃ s ⊆ (unitaryDivisors n).filter (· < n), ∑ d ∈ s, d = n

open Finset
namespace Block

def proper (m : ℕ) := (unitaryDivisors m).filter (· < m)

def HasSum (F : Finset ℕ) (x : ℕ) : Prop := ∃ A ⊆ F, ∑ a ∈ A, a = x

def Atomic (q : ℕ) : Prop :=
  ∀ a b : ℕ, Nat.Coprime a b → q ∣ a * b → q ∣ a ∨ q ∣ b

lemma atomic_pow {p : ℕ} (hp : Nat.Prime p) (k : ℕ) : Atomic (p^k) := by
  intro a b h e
  by_cases ha : p ∣ a
  · have hn : ¬ p ∣ b := fun hb => hp.ne_one (Nat.eq_one_of_dvd_coprimes h ha hb)
    exact .inl (((hp.coprime_iff_not_dvd.mpr hn).pow_left k).dvd_of_dvd_mul_right e)
  · exact .inr (((hp.coprime_iff_not_dvd.mpr ha).pow_left k).dvd_of_dvd_mul_left e)

variable {q m : ℕ}

lemma memU {d : ℕ} : d ∈ unitaryDivisors m ↔ d ∣ m ∧ m ≠ 0 ∧ d.Coprime (m/d) := by
  simp only [unitaryDivisors, mem_filter, Nat.mem_divisors, and_assoc]

lemma splitU (hm : 0 < m) (hq : 1 < q) (hc : q.Coprime m) (ha : Atomic q) :
    unitaryDivisors (q*m) =
      unitaryDivisors m ∪ (unitaryDivisors m).image (q * ·) := by
  have hq0 : 0 < q := by omega
  have hpos := Nat.mul_pos hq0 hm
  ext x
  rw [memU, mem_union, mem_image]
  constructor
  · rintro ⟨hd, _, h⟩
    have he := Nat.mul_div_cancel' hd
    rcases ha x _ h (he.symm ▸ dvd_mul_right q m : q ∣ x * (q*m/x)) with h1|h2
    · obtain ⟨y, rfl⟩ := h1
      rw [Nat.mul_div_mul_left _ _ hq0] at h
      exact .inr ⟨y, memU.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hq0 hd, hm.ne',
        h.coprime_mul_left⟩, rfl⟩
    · obtain ⟨y, hy⟩ := h2
      rw [hy, ← mul_assoc, mul_comm x q, mul_assoc] at he
      have hx := Nat.eq_of_mul_eq_mul_left hq0 he
      rw [hy] at h
      have hx0 := Nat.pos_of_dvd_of_pos hd hpos
      exact .inl (memU.mpr ⟨⟨y,hx.symm⟩, hm.ne', by
        rw [← Nat.eq_div_of_mul_eq_right hx0.ne' hx]
        exact (Nat.coprime_mul_iff_right.mp h).2⟩)
  · rintro (h|⟨y,hy,rfl⟩)
    · obtain ⟨hd, _, hd'⟩ := memU.mp h
      refine ⟨dvd_mul_of_dvd_right hd q, hpos.ne', ?_⟩
      rw [Nat.mul_div_assoc _ hd, Nat.coprime_mul_iff_right]
      exact ⟨hc.symm.of_dvd_left hd, hd'⟩
    · obtain ⟨hd, _, hd'⟩ := memU.mp hy
      refine ⟨Nat.mul_dvd_mul_left q hd, hpos.ne', ?_⟩
      rw [Nat.mul_div_mul_left _ _ hq0, Nat.coprime_mul_iff_left]
      exact ⟨hc.of_dvd_right (Nat.div_dvd_of_dvd hd),hd'⟩

lemma splitProper (hm : 0 < m) (hq : 1 < q) (hc : q.Coprime m) (ha : Atomic q) :
    proper (q*m) = unitaryDivisors m ∪ (proper m).image (q * ·) := by
  have hq0 : 0 < q := by omega
  have hlt : m < q*m := by nlinarith
  unfold proper
  rw [splitU hm hq hc ha]
  ext x
  simp only [mem_filter, mem_union, mem_image]
  constructor
  · rintro ⟨h|⟨y, hy, rfl⟩, lt⟩
    · exact .inl (h)
    · exact .inr ⟨y, ⟨hy, Nat.lt_of_mul_lt_mul_left lt⟩, rfl⟩
  · rintro (h|⟨y, ⟨hy, l⟩, rfl⟩)
    · exact ⟨.inl h, lt_of_le_of_lt (Nat.le_of_dvd hm (memU.mp h).1) hlt⟩
    · exact ⟨.inr ⟨y,hy,rfl⟩, Nat.mul_lt_mul_of_pos_left l hq0⟩

lemma separate (hq : 1 < q) (hc : q.Coprime m) {A : Finset ℕ}
    (hA : A ⊆ unitaryDivisors m) (B : Finset ℕ) :
    Disjoint A (B.image (q * ·)) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨y, _, rfl⟩ := mem_image.mp hy
  have hd := (memU.mp (hA hx)).1
  exact hq.ne' (hc.eq_one_of_dvd (dvd_trans (dvd_mul_right _ _) hd))

lemma weight (hq : 1 < q) (hc : q.Coprime m) {A : Finset ℕ}
    (hA : A ⊆ unitaryDivisors m) (B : Finset ℕ) :
    (∑ d ∈ A ∪ B.image (q * ·), d) = (∑ a ∈ A, a) + q * ∑ b ∈ B, b := by
  rw [sum_union (separate hq hc hA B), sum_image, mul_sum]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left (show 0 < q by omega) h

lemma convolution (hm : 0 < m) (hq : 1 < q) (hc : q.Coprime m) (ha : Atomic q)
    (t : ℕ) : HasSum (proper (q*m)) t ↔
      ∃ x y, HasSum (unitaryDivisors m) x ∧ HasSum (proper m) y ∧ x + q*y = t := by
  rw [splitProper hm hq hc ha]
  constructor
  · rintro ⟨s, hs, ht⟩
    let A := (unitaryDivisors m).filter (· ∈ s)
    let B := (proper m).filter (fun d => q*d ∈ s)
    have hA : A ⊆ unitaryDivisors m := filter_subset _ _
    have he : s = A ∪ B.image (q * ·) := by
      ext d
      constructor
      · intro hd
        rcases mem_union.mp (hs hd) with h|h
        · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,hd⟩))
        · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
          exact mem_union.mpr (.inr (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hd⟩,rfl⟩))
      · intro hd
        rcases mem_union.mp hd with h|h
        · exact (mem_filter.mp h).2
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
          exact (mem_filter.mp hy).2
    rw [he, weight hq hc hA] at ht
    exact ⟨_,_,⟨A,hA,rfl⟩,⟨B,filter_subset _ _,rfl⟩,ht⟩
  · rintro ⟨x,y,⟨A,hA,rfl⟩,⟨B,hB,rfl⟩,rfl⟩
    exact ⟨_,union_subset_union hA (image_mono _ hB),weight hq hc hA B⟩

def sigmaU (m : ℕ) := ∑ d ∈ unitaryDivisors m, d

lemma total (hm : 0 < m) : (∑ d ∈ proper m, d) + m = sigmaU m := by
  have he : proper m = (unitaryDivisors m).erase m := by
    ext d
    rw [proper, mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.2.ne, h.1⟩,fun h =>
      ⟨h.2, lt_of_le_of_ne (Nat.le_of_dvd hm (memU.mp h.2).1) h.1⟩⟩
  rw [he]
  apply sum_erase_add
  rw [memU, Nat.div_self hm]
  exact ⟨dvd_refl _, hm.ne', by simp⟩

lemma sigma_mul (hm : 0 < m) (hq : 1 < q) (hc : q.Coprime m) (ha : Atomic q) :
    sigmaU (q*m) = sigmaU m + q * sigmaU m := by
  unfold sigmaU
  rw [splitU hm hq hc ha, weight hq hc (Subset.refl _) _]

lemma complement {x : ℕ} (h : HasSum (proper m) x) :
    ∃ z, HasSum (proper m) z ∧ z + x = ∑ d ∈ proper m, d := by
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨_, ⟨proper m \ s, sdiff_subset, rfl⟩, sum_sdiff hs⟩

/-- Exact last-block test for a deficient prefix. -/
theorem weird_iff (hm : 0 < m) (hq : 1 < q) (hc : q.Coprime m) (ha : Atomic q)
    {D : ℕ} (hd : sigmaU m + D = 2*m) :
    IsUnitaryWeird (q*m) ↔ q*D < sigmaU m ∧
      ∀ z, HasSum (proper m) z → ¬ HasSum (unitaryDivisors m) (q*(D+z)) := by
  have ht := total hm
  have hbal := congrArg (q * ·) hd
  have hb : 2*(q*m) < sigmaU (q*m) ↔ q*D < sigmaU m := by
    rw [sigma_mul hm hq hc ha]
    constructor <;> intro h <;> nlinarith
  change 2*(q*m) < sigmaU (q*m) ∧ ¬ HasSum (proper (q*m)) (q*m) ↔ _
  rw [hb, convolution hm hq hc ha]
  apply and_congr_right
  intro _
  constructor
  · intro no z hz hx
    obtain ⟨y,hy,he⟩ := complement hz
    have hf : D+z+y=m := by omega
    exact no ⟨_,y,hx,hy,by rw [← mul_add, hf]⟩
  · rintro h ⟨x,y,hx,hy,he⟩
    obtain ⟨z,hz,hf⟩ := complement hy
    have hg : D+z+y=m := by omega
    have hxy : x=q*(D+z) := by
      apply Nat.add_right_cancel (m := q*y)
      rw [he, ← mul_add, hg]
    exact h z hz (hxy ▸ hx)

/-- A solid interval of subset sums and a bound on the gaps everywhere. -/
structure Coverage (m B C g : ℕ) : Prop where
  total_eq : B + m = sigmaU m
  core : ∀ x : ℕ, C ≤ x → x + C ≤ B → HasSum (proper m) x
  gaps : ∀ k : ℕ, k ≤ B → ∃ t, HasSum (proper m) t ∧ t ≤ k ∧ k < t + g
  nonempty : C+C ≤ B

lemma fromExcess (hm : 0 < m) (hq : 1 < q) (hc : q.Coprime m) (ha : Atomic q)
    {D E x t : ℕ} (hd : sigmaU m + D = 2*m) (he : q*D+E=sigmaU m)
    (hx : HasSum (unitaryDivisors m) x) (ht : HasSum (proper m) t)
    (hs : x+q*t=E) : ¬ IsUnitaryWeird (q*m) := by
  intro hw
  apply ((weird_iff hm hq hc ha hd).mp hw).2 t ht
  obtain ⟨s,hsub,rfl⟩ := hx
  refine ⟨unitaryDivisors m \ s, sdiff_subset, ?_⟩
  have h := sum_sdiff (f := fun a : ℕ => a) hsub
  change _ + _ = sigmaU m at h
  rw [mul_add]
  omega

/-- If every gap can be spanned after scaling, a weird extension has tiny excess. -/
theorem excess_lt (hm : 0 < m) (hq : 1 < q) (hc : q.Coprime m) (ha : Atomic q)
    {B C g D E : ℕ} (cov : Coverage m B C g)
    (hd : sigmaU m + D = 2*m) (he : q*D+E=sigmaU m)
    (width : q*g + 2*C ≤ B+1) (hw : IsUnitaryWeird (q*m)) : E < C := by
  by_contra! h
  have hb := cov.total_eq
  have hn := cov.nonempty
  have hq0 : 0 < q := by omega
  have hr : B+D=m := by omega
  have hlim : E ≤ q*B := by
    have h2 := congrArg (q * ·) hr
    rw [mul_add] at h2
    have hx := Nat.mul_le_mul_right m (show 2 ≤ q by omega)
    omega
  have hle : (E-C)/q ≤ B := by
    apply Nat.div_le_of_le_mul
    omega
  obtain ⟨t,ht,htk,hg⟩ := cov.gaps _ hle
  have htc : q*t+C ≤ E := by
    have hu : t ≤ (E-C)/q := htk
    have hv := (Nat.le_div_iff_mul_le hq0).mp hu
    rw [mul_comm] at hv
    omega
  have hmax : E+C ≤ q*t+B := by
    have hv := (Nat.div_lt_iff_lt_mul hq0).mp hg
    rw [add_mul,mul_comm t,mul_comm g] at hv
    omega
  have ha' := cov.core (E-q*t) (by omega) (by omega)
  obtain ⟨s,hsub,hs⟩ := ha'
  exact fromExcess hm hq hc ha hd he
    (x:=E-q*t) ⟨s,Subset.trans hsub (filter_subset _ _),hs⟩ ht (by omega) hw

/-- The second obstruction uses the unscaled interval when q is large. -/
lemma belowMiddle (hm : 0 < m) (hq : 1 < q) (hc : q.Coprime m) (ha : Atomic q)
    {B C g D E : ℕ} (cov : Coverage m B C g)
    (hd : sigmaU m + D = 2*m) (he : q*D+E=sigmaU m)
    (hw : IsUnitaryWeird (q*m)) (hec : C ≤ E) : q*D < m+C := by
  by_contra! h
  have hb := cov.total_eq
  obtain ⟨s,hs,heq⟩ := cov.core E hec (by omega)
  exact fromExcess hm hq hc ha hd he
    (x:=E) ⟨s,Subset.trans hs (filter_subset _ _),heq⟩
    (t:=0) ⟨∅,empty_subset _,by simp⟩ (by simp) hw

/-- Uniform exclusion of every coprime prime-power extension of a prefix,
using only information about that prefix. -/
theorem exclude (hm : 0 < m) (hq : 1 < q) (hc : q.Coprime m) (ha : Atomic q)
    {B C g D : ℕ} (cov : Coverage m B C g) (hd : sigmaU m + D = 2*m)
    (small : C ≤ Nat.gcd (sigmaU m) D)
    (span : (m+C)*g ≤ D*(B+1-2*C)) : ¬ IsUnitaryWeird (q*m) := by
  intro hw
  have hlt := ((weird_iff hm hq hc ha hd).mp hw).1
  let E := sigmaU m - q*D
  have he : q*D + E = sigmaU m := by unfold E; omega
  have hdv : Nat.gcd (sigmaU m) D ∣ E := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) q)).mpr
    rw [he]
    exact Nat.gcd_dvd_left _ _
  have hec : C ≤ E := small.trans (Nat.le_of_dvd (by omega) hdv)
  have hqm := belowMiddle hm hq hc ha cov hd he hw hec
  have hg : 0 < g := by
    obtain ⟨t,_,ht,ht'⟩ := cov.gaps 0 (Nat.zero_le _)
    omega
  have hwid : q*g + 2*C ≤ B+1 := by
    have hx : D*(q*g) < D*(B+1-2*C) := by
      rw [← mul_assoc,mul_comm D q]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hqm hg) span
    have := Nat.lt_of_mul_lt_mul_left hx
    omega
  exact (excess_lt hm hq hc ha cov hd he hwid hw).not_ge hec

/-- It suffices to consider deficient prefixes. -/
def Bridge : Prop :=
  ∀ m p k D : ℕ, 0 < m → p.Prime → 0 < k → p.Coprime m →
    (p^k*m)%20 ≠ 10 → 0 < D → sigmaU m + D = 2*m → p^k*D < sigmaU m →
    ∃ z, HasSum (proper m) z ∧ HasSum (unitaryDivisors m) (p^k*(D+z))

lemma residue (hc : q.Coprime m) (h : m%20=10) : q*m%20=10 := by
  have hd : 2 ∣ m := by omega
  have hn := (hc.symm.of_dvd_left hd).odd_of_left
  obtain ⟨a,ha⟩ := hn
  rw [Nat.mul_mod, h]
  omega

lemma descent (hm : 0 < m) (hq : 1 < q) (hc : q.Coprime m) (ha : Atomic q)
    (hw : IsUnitaryWeird (q*m)) (hnot : q*m%20 ≠ 10)
    (ih : IsUnitaryWeird m → m%20=10) : sigmaU m < 2*m := by
  have hn : ¬ HasSum (proper m) m := by
    intro h
    apply hw.2
    exact (convolution hm hq hc ha _).mpr
      ⟨0,m,⟨∅,empty_subset _,by simp⟩,h,by simp⟩
  rcases lt_trichotomy (sigmaU m) (2*m) with h|h|h
  · exact h
  · have ht := total hm
    exact False.elim (hn ⟨proper m,Subset.refl _,by omega⟩)
  · exact False.elim (hnot (residue hc (ih ⟨h,hn⟩)))

theorem target_iff :
    (∀ n : ℕ, IsUnitaryWeird n → n%20=10) ↔ Bridge := by
  constructor
  · intro h m p k D hm hp hk hcop bad _ hd hlt
    by_contra! hn
    have hq := Nat.one_lt_pow hk.ne' hp.one_lt
    exact bad (h _ ((weird_iff hm hq (hcop.pow_left k) (atomic_pow hp k) hd).mpr
      ⟨hlt, hn⟩))
  · intro h n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hw
      by_contra bad
      have hn : n ≠ 0 := by
        intro e
        have h0 := hw.1
        simp [e,unitaryDivisors] at h0
      have hn1 : n ≠ 1 := by
        intro e
        have h0 := hw.1
        rw [e] at h0
        exact (by decide : ¬ 2*1 < ∑ d ∈ unitaryDivisors 1, d) h0
      obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hn1
      let k := n.factorization p
      let m := n / p^k
      have eq : p^k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hc : p.Coprime m := Nat.coprime_ordCompl hp hn
      have hk : 0 < k := by
        by_contra! e
        have ek : k=0 := by omega
        rw [ek, pow_zero, one_mul] at eq
        exact hp.ne_one (hc.eq_one_of_dvd (eq.symm ▸ hpn))
      have hm : 0 < m := by
        by_contra! e
        have h0 : m=0 := Nat.eq_zero_of_le_zero e
        rw [h0,mul_zero] at eq
        exact hn eq.symm
      have hq := Nat.one_lt_pow hk.ne' hp.one_lt
      have hlt : m < n := eq ▸ (show m < p^k*m by nlinarith)
      have hh : IsUnitaryWeird (p^k*m) := eq.symm ▸ hw
      have hb : p^k*m%20 ≠ 10 := by rwa [eq]
      have ds := descent hm hq (hc.pow_left k) (atomic_pow hp k) hh hb (ih m hlt)
      let D := 2*m-sigmaU m
      have hd : sigmaU m + D = 2*m := by unfold D; omega
      obtain ⟨hlt',hno⟩ := (weird_iff hm hq (hc.pow_left k) (atomic_pow hp k) hd).mp hh
      obtain ⟨z,hz,hz'⟩ := h m p k D hm hp hk hc hb (by unfold D; omega) hd hlt'
      exact hno z hz hz'

/-- A single central interval cannot handle prefixes having 2 as an exact
prime-power block and at least two units of deficit. -/
lemma obstruction {u B C g : ℕ} (hu : 0 < u) (ho : Nat.Coprime 2 u)
    (hd : sigmaU (2*u) + 2 ≤ 2*(2*u)) : ¬ Coverage (2*u) B C g := by
  intro cov
  have hb := cov.total_eq
  have hne := cov.nonempty
  have hmem : u ∈ proper (2*u) := by
    rw [proper,mem_filter,memU,Nat.mul_div_cancel _ hu]
    exact ⟨⟨dvd_mul_left _ _,by omega,ho.symm⟩,by omega⟩
  obtain ⟨s,hs,hx⟩ := cov.core (B/2) (by omega) (by omega)
  by_cases h : u ∈ s
  · have hl := single_le_sum (s:=s) (f:=fun i : ℕ => i) (fun i _ => Nat.zero_le i) h
    omega
  · have hsub := insert_subset hmem hs
    have hh := sum_le_sum_of_subset (f:=fun i : ℕ => i) hsub
    rw [sum_insert h] at hh
    have ht := total (show 0 < 2*u by omega)
    omega

def Band (s : Finset ℕ) (l h : ℕ) : Prop :=
  ∀ x : ℕ, l ≤ x → x ≤ h → HasSum s x

lemma addBand {s : Finset ℕ} {l h v : ℕ} (b : Band s l h)
    (hv : v ∉ s) (step : v+l ≤ h+1) : Band (insert v s) l (h+v) := by
  intro x lo hi
  by_cases e : x ≤ h
  · obtain ⟨a,ha,he⟩ := b x lo e
    exact ⟨a,Subset.trans ha (subset_insert _ _),he⟩
  · obtain ⟨a,ha,he⟩ := b (x-v) (by omega) (by omega)
    refine ⟨insert v a,insert_subset_insert _ ha,?_⟩
    rw [sum_insert (fun h => hv (ha h))]
    omega

lemma seed : Band {1,3,5,7} 3 13 := by
  intro x l h
  have cases : x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨{3},by decide,by decide⟩
  · exact ⟨{1,3},by decide,by decide⟩
  · exact ⟨{5},by decide,by decide⟩
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{7},by decide,by decide⟩
  · exact ⟨{1,7},by decide,by decide⟩
  · exact ⟨{1,3,5},by decide,by decide⟩
  · exact ⟨{3,7},by decide,by decide⟩
  · exact ⟨{1,3,7},by decide,by decide⟩
  · exact ⟨{5,7},by decide,by decide⟩
  · exact ⟨{1,5,7},by decide,by decide⟩

lemma coprimePrime {p : ℕ} (hp : p.Prime) : Atomic p := by
  simpa using atomic_pow hp 1

lemma sum1155 : sigmaU 1155 = 2304 := by
  have a := sigma_mul (m:=1) (q:=3) (by decide) (by decide) (by decide)
    (coprimePrime (by decide))
  have b := sigma_mul (m:=3) (q:=5) (by decide) (by decide) (by decide)
    (coprimePrime (by decide))
  have c := sigma_mul (m:=15) (q:=7) (by decide) (by decide) (by decide)
    (coprimePrime (by decide))
  have d := sigma_mul (m:=105) (q:=11) (by decide) (by decide) (by decide)
    (coprimePrime (by decide))
  have e : sigmaU 1 = 1 := by unfold sigmaU; decide
  norm_num only [Nat.reduceMul] at a b c d
  omega

lemma cov1155 : Coverage 1155 1149 3 2 := by
  have b0 := seed
  have b1 := addBand (v:=11) b0 (by decide) (by decide)
  have b2 := addBand (v:=15) b1 (by decide) (by decide)
  have b3 := addBand (v:=21) b2 (by decide) (by decide)
  have b4 := addBand (v:=33) b3 (by decide) (by decide)
  have b5 := addBand (v:=35) b4 (by decide) (by decide)
  have b6 := addBand (v:=55) b5 (by decide) (by decide)
  have b7 := addBand (v:=77) b6 (by decide) (by decide)
  have b8 := addBand (v:=105) b7 (by decide) (by decide)
  have b9 := addBand (v:=165) b8 (by decide) (by decide)
  have b10 := addBand (v:=231) b9 (by decide) (by decide)
  have b11 := addBand (v:=385) b10 (by decide) (by decide)
  let s : Finset ℕ := {385,231,165,105,77,55,35,33,21,15,11,1,3,5,7}
  have b : Band s 3 1146 := b11
  have hs : s ⊆ proper 1155 := by
    intro d hd
    simp only [s,mem_insert,mem_singleton] at hd
    rw [proper,mem_filter,memU]
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hcore : ∀ x : ℕ, 3 ≤ x → x+3 ≤ 1149 → HasSum (proper 1155) x := by
    intro x lo hi
    obtain ⟨a,ha,he⟩ := b x lo (by omega)
    exact ⟨a,Subset.trans ha hs,he⟩
  refine ⟨by rw [sum1155],hcore,?_,by decide⟩
  intro k hk
  have h1 : HasSum (proper 1155) 1 := ⟨{1},Subset.trans (by decide : ({1}:Finset ℕ) ⊆ s) hs,by decide⟩
  have ht := total (m:=1155) (by decide)
  rw [sum1155] at ht
  by_cases l : k<3
  · by_cases z : k=0
    · exact ⟨0,⟨∅,empty_subset _,by simp⟩,by omega,by omega⟩
    · exact ⟨1,h1,by omega,by omega⟩
  by_cases h : k≤1146
  · exact ⟨k,hcore k (by omega) (by omega),le_rfl,by omega⟩
  by_cases u : k=1147
  · exact ⟨1146,hcore _ (by decide) (by decide),by omega,by omega⟩
  obtain ⟨t,ht',he⟩ := complement h1
  exact ⟨t,ht',by omega,by omega⟩

theorem no_1155_extension {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hc : p.Coprime 1155) : ¬ IsUnitaryWeird (p^k*1155) := by
  apply exclude (D:=6) (by decide) (Nat.one_lt_pow hk.ne' hp.one_lt)
    (hc.pow_left k) (atomic_pow hp k) cov1155
  · rw [sum1155]
  · rw [sum1155]; decide
  · decide

end Block
end OMA.S_oeis_a363295
#print axioms OMA.S_oeis_a363295.Block.atomic_pow
#print axioms OMA.S_oeis_a363295.Block.splitU
#print axioms OMA.S_oeis_a363295.Block.splitProper
#print axioms OMA.S_oeis_a363295.Block.convolution
#print axioms OMA.S_oeis_a363295.Block.sigma_mul
#print axioms OMA.S_oeis_a363295.Block.weird_iff
#print axioms OMA.S_oeis_a363295.Block.excess_lt
#print axioms OMA.S_oeis_a363295.Block.exclude
#print axioms OMA.S_oeis_a363295.Block.descent
#print axioms OMA.S_oeis_a363295.Block.target_iff
#print axioms OMA.S_oeis_a363295.Block.obstruction
#print axioms OMA.S_oeis_a363295.Block.addBand
#print axioms OMA.S_oeis_a363295.Block.cov1155
#print axioms OMA.S_oeis_a363295.Block.no_1155_extension
