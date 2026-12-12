import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
/- Partial result only. Based on the registered statement by Sudharsan Rajendiran and four lemmas by diptobiswas. See README.md. -/
/-!
# OEIS A220847: numerator of the fraction with Engel expansion the divisors of n

Source: https://oeis.org/A220847
Credit: Sudharsan Rajendiran

A220847(n) (offset 1) is the numerator of the fraction whose Engel expansion has the positive divisors
`d_1 < d_2 < ... < d_k` of `n` as its terms, i.e. of
`1/d_1 + 1/(d_1 d_2) + ... + 1/(d_1 d_2 ... d_k) = Sum_{d|n} 1 / Product_{d'|n, d' ≤ d} d'`.
The entry conjectures that the sequence is injective (all terms occur only once).

Conventions: the fraction is computed in `ℚ` and `a n` is its numerator `Rat.num` in lowest terms;
injectivity is stated for positive indices.
-/

namespace OMA.S_oeis_a220847

/-- The rational number with Engel expansion the divisors of `n`. -/
def engelValue (n : ℕ) : ℚ :=
  ∑ d ∈ Nat.divisors n, 1 / ∏ e ∈ (Nat.divisors n).filter (· ≤ d), (e : ℚ)

/-- A220847(n): the numerator of `engelValue n`. -/
def a (n : ℕ) : ℤ := (engelValue n).num

def Target : Prop := ∀ m n : ℕ, 0 < m → 0 < n → a m = a n → m = n
end OMA.S_oeis_a220847
namespace OMA.R_oeis_a220847_R1
open OMA.S_oeis_a220847


theorem append_max (s : Finset ℕ) (b : ℕ) (hb : ∀ x ∈ s, x<b) :
    ((∑ d ∈ insert b s, ∏ e ∈ Finset.filter (d < ·) (insert b s : Finset ℕ), e) : ℕ) = b * ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ) + 1 := by
  have bn : b ∉ s := fun h => (lt_irrefl b) (hb b h)
  have last : (insert b s).filter (b < ·) = ∅ := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.notMem_empty,iff_false,not_and]
    rintro (rfl|h) <;> first | omega | exact not_lt.mpr (hb _ h).le
  rw [Finset.sum_insert bn,last,Finset.prod_empty,add_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.filter_insert,if_pos (hb d hd),Finset.prod_insert]
  exact fun h => bn (Finset.mem_filter.mp h).1

theorem size_bounds (s : Finset ℕ) (hpos : ∀ d ∈ s, 0<d) :
    ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ) < 2*((∏ d ∈ (s : Finset ℕ), d) : ℕ) ∧ (1 ∈ s → ((∏ d ∈ (s : Finset ℕ), d) : ℕ) ≤ ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ)) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert b s hb ih =>
    have h := ih (fun d hd => hpos d (Finset.mem_insert_of_mem hd))
    have bp := hpos b (Finset.mem_insert_self b s)
    have bn : b ∉ s := fun h => (lt_irrefl b) (hb b h)
    rw [append_max s b hb,Finset.prod_insert bn]
    by_cases b1 : b=1
    · subst b
      have es : s=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        have := hpos d (Finset.mem_insert_of_mem hd)
        have := hb d hd
        omega
      simp [es]
    · constructor
      · have hle : ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ)+1 ≤ 2*((∏ d ∈ (s : Finset ℕ), d) : ℕ) := h.1
        have hmul := Nat.mul_le_mul_left b hle
        have hb2 : 2≤b := by omega
        nlinarith only [hmul,hb2]
      · intro ho
        have ho' : 1 ∈ s := (Finset.mem_insert.mp ho).resolve_left (Ne.symm b1)
        exact (Nat.mul_le_mul_left b (h.2 ho')).trans (by omega)

theorem num_formula {n : ℕ} (hn : 0<n) : a n = (((∑ d ∈ n.divisors, ∏ e ∈ Finset.filter (d < ·) (n.divisors : Finset ℕ), e) : ℕ) : ℤ) := by
  let s := n.divisors
  have pos (d) (hd : d ∈ s) := Nat.pos_of_mem_divisors hd
  have denom : 0 < ((∏ d ∈ (s : Finset ℕ), d) : ℕ) := Finset.prod_pos pos
  have formula : engelValue n = (((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ) : ℚ) / (((∏ d ∈ (s : Finset ℕ), d) : ℕ) : ℚ) := by
    apply (eq_div_iff (by exact_mod_cast denom.ne')).mpr
    unfold engelValue
    change (∑ d ∈ s, 1 / ∏ e ∈ s.filter (· ≤ d), (e : ℚ)) * (((∏ d ∈ (s : Finset ℕ), d) : ℕ) : ℚ) = _
    rw [Finset.sum_mul,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have split := Finset.prod_filter_mul_prod_filter_not s (· ≤ d) id
    simp only [id_eq,not_le] at split
    have prefixPos : 0 < ∏ e ∈ s.filter (· ≤ d), e :=
      Finset.prod_pos fun e he => pos e (Finset.mem_filter.mp he).1
    rw [← split,Nat.cast_mul,← Nat.cast_prod]
    field_simp
  have hnmem : n ∈ s := Nat.mem_divisors_self _ hn.ne'
  have hmax : ∀ x ∈ s.erase n, x<n := by
    intro x hx
    exact lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hx).2)) (Finset.mem_erase.mp hx).1
  have en : ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ) = n*((∑ d ∈ s.erase n, ∏ e ∈ Finset.filter (d < ·) (s.erase n : Finset ℕ), e) : ℕ)+1 := by
    simpa only [Finset.insert_erase hnmem] using append_max (s.erase n) n hmax
  have co : (((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ)).Coprime n := by simp [en,Nat.coprime_comm]
  have cop : (((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ)).Coprime ((∏ d ∈ (s : Finset ℕ), d) : ℕ) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro d hd
    exact co.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
  unfold a
  rw [formula]
  have eqn := Rat.num_div_eq_of_coprime (a := Int.ofNat ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ)) (b := Int.ofNat ((∏ d ∈ (s : Finset ℕ), d) : ℕ))
    (Int.natCast_pos.mpr denom) (show Nat.Coprime (Int.ofNat ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ)).natAbs (Int.ofNat ((∏ d ∈ (s : Finset ℕ), d) : ℕ)).natAbs from cop)
  simpa only [Int.ofNat_eq_natCast,Int.cast_natCast] using eqn


theorem denominator_square {n : ℕ} (_hn : 0<n) : ((∏ d ∈ (n.divisors : Finset ℕ), d) : ℕ)^2 = n ^ n.divisors.card := by
  calc
    _ = (∏ d ∈ n.divisors, d)*(∏ d ∈ n.divisors, n/d) := by
      have e := Nat.prod_div_divisors n id
      simp only [id_eq] at e
      rw [e,sq]
    _ = ∏ d ∈ n.divisors, n := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun d hd => Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    _ = _ := by simp


end OMA.R_oeis_a220847_R1

namespace Scale
open OMA.S_oeis_a220847 OMA.R_oeis_a220847_R1

/-- Keep the two largest divisor digits and leave the tail unspecified. -/
theorem peel {n : ℕ} (hn : 1 < n) :
    ∃ t : ℕ, a n = ((n * (n / n.minFac * t + 1) + 1 : ℕ) : ℤ) := by
  let h := n / n.minFac
  have pos : 0 < n := by omega
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have lh : h < n := Nat.div_lt_self pos hp.one_lt
  have hmem : h ∈ n.divisors := Nat.mem_divisors.mpr
    ⟨Nat.div_dvd_of_dvd (Nat.minFac_dvd n),pos.ne'⟩
  have mem := Finset.mem_erase.mpr (And.intro lh.ne hmem)
  have ht : ∀ x ∈ n.divisors.erase n, x < n := by
    intro x hx
    obtain ⟨ne,dx⟩ := Finset.mem_erase.mp hx
    exact lt_of_le_of_ne (Nat.le_of_dvd pos (Nat.dvd_of_mem_divisors dx)) ne
  have hs : ∀ x ∈ (n.divisors.erase n).erase h, x < h := by
    intro x hx
    obtain ⟨ne,dx⟩ := Finset.mem_erase.mp hx
    have small := ht x dx
    have dv := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp dx).2
    have xp := Nat.pos_of_mem_divisors (Finset.mem_erase.mp dx).2
    have xe := Nat.mul_div_cancel' dv
    have l : 2 ≤ n / x := by
      by_contra! bad
      have := Nat.mul_le_mul_left x (show n / x ≤ 1 by omega)
      omega
    have le := Nat.minFac_le_of_dvd l (Nat.div_dvd_of_dvd dv)
    exact lt_of_le_of_ne ((Nat.le_div_iff_mul_le hp.pos).mpr
      ((Nat.mul_le_mul_left x le).trans_eq xe)) ne
  have e := append_max (n.divisors.erase n) n ht
  have e' := append_max ((n.divisors.erase n).erase h) h hs
  rw [Finset.insert_erase (Nat.mem_divisors_self n pos.ne')] at e
  rw [Finset.insert_erase mem] at e'
  rw [num_formula pos, e, e']
  exact ⟨_,rfl⟩

/-- A single multiplier works for both scaled Horner expansions. -/
private theorem clearDen {g u v : ℕ} (hu : 1 < g*u) (_hv : 1 < g*v) :
    g ∣ max (g*u).minFac (g*v).minFac * (g*u / (g*u).minFac) := by
  have hp := Nat.minFac_prime (show g*u ≠ 1 by omega)
  rcases le_or_gt (g*v).minFac (g*u).minFac with le|lt
  · rw [max_eq_left le,Nat.mul_div_cancel' (Nat.minFac_dvd _)]
    exact dvd_mul_right _ _
  · have nd : ¬(g*u).minFac ∣ g := fun h =>
      lt.not_ge (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_of_dvd_left h v))
    have dv := (hp.dvd_mul.mp (Nat.minFac_dvd (g*u))).resolve_left nd
    rw [Nat.mul_div_assoc g dv]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem scale_dvd {g u v : ℕ} (hg : 0 < g) (hu : 1 < u) (hv : u < v)
    (eq : a (g*u) = a (g*v)) :
    g ∣ max (g*u).minFac (g*v).minFac * (v-u) := by
  have mu := hu.trans_le (Nat.le_mul_of_pos_left u hg)
  have mv := (hu.trans hv).trans_le (Nat.le_mul_of_pos_left v hg)
  obtain ⟨s,es⟩ := peel mu
  obtain ⟨t,et⟩ := peel mv
  rw [es,et] at eq
  have e := Nat.add_right_cancel (Nat.cast_injective (R := ℤ) eq)
  rw [mul_assoc g u, mul_assoc g v] at e
  have e' := Nat.eq_of_mul_eq_mul_left hg e
  let c := max (g*u).minFac (g*v).minFac
  have du := clearDen mu mv
  have dv := clearDen mv mu
  rw [max_comm] at dv
  obtain ⟨x,hx⟩ := du
  obtain ⟨y,hy⟩ := dv
  change c * _ = _ at hx hy
  have d : c*v + g*(v*t*y) = c*u + g*(u*s*x) := by
    calc
      _ = c*(v*(g*v / (g*v).minFac*t+1)) := by
        rw [show g*(v*t*y) = v*t*(g*y) by ring, ← hy]; ring
      _ = c*(u*(g*u / (g*u).minFac*s+1)) := by rw [e']
      _ = _ := by rw [show g*(u*s*x) = u*s*(g*x) by ring, ← hx]; ring
  change g ∣ c * (v-u)
  rw [Nat.mul_sub]
  have le := Nat.mul_le_mul_left c hv.le
  exact ⟨u*s*x - v*t*y,by rw [Nat.mul_sub]; omega⟩

theorem scale_bound {g u v : ℕ} (hg : 0 < g) (hu : 1 < u) (hv : u < v)
    (eq : a (g*u) = a (g*v)) : g ≤ v*(v-u) := by
  have mp := Nat.minFac_prime (show g*u ≠ 1 from
    (hu.trans_le (Nat.le_mul_of_pos_left u hg)).ne')
  have pos := mp.pos.trans_le (le_max_left (g*u).minFac (g*v).minFac)
  refine (Nat.le_of_dvd (Nat.mul_pos pos (Nat.sub_pos_of_lt hv))
      (scale_dvd hg hu hv eq)).trans ?_
  exact Nat.mul_le_mul_right _ (max_le
    ((Nat.minFac_le_of_dvd hu (dvd_mul_left u g)).trans hv.le)
    (Nat.minFac_le_of_dvd (hu.trans hv) (dvd_mul_left v g)))

/-- Only the smallest prime in the common scale can be lost. -/
theorem short_list {g u v : ℕ} (hg : 0 < g) (hu : 1 < u) (hv : u < v)
    (eq : a (g*u) = a (g*v)) :
    g ∣ v-u ∨ (g.minFac ≤ max u.minFac v.minFac ∧ g / g.minFac ∣ v-u) := by
  let c := max (g*u).minFac (g*v).minFac
  have mu := hu.trans_le (Nat.le_mul_of_pos_left u hg)
  have mv := (hu.trans hv).trans_le (Nat.le_mul_of_pos_left v hg)
  have pc : c.Prime := by
    unfold c
    rcases le_total (g*u).minFac (g*v).minFac with h|h
    · rw [max_eq_right h]; exact Nat.minFac_prime mv.ne'
    · rw [max_eq_left h]; exact Nat.minFac_prime mu.ne'
  have d : g ∣ c*(v-u) := scale_dvd hg hu hv eq
  by_cases cg : c ∣ g
  · by_cases e : g = 1
    · left; simp [e]
    have gp := Nat.minFac_prime e
    have eg : c = g.minFac := le_antisymm
      (max_le (Nat.minFac_le_of_dvd gp.two_le (dvd_mul_of_dvd_left (Nat.minFac_dvd g) u))
        (Nat.minFac_le_of_dvd gp.two_le (dvd_mul_of_dvd_left (Nat.minFac_dvd g) v)))
      (Nat.minFac_le_of_dvd pc.two_le cg)
    right
    rw [← eg]
    refine ⟨max_le_max
      (Nat.minFac_le_of_dvd (Nat.minFac_prime hu.ne').two_le
        (dvd_mul_of_dvd_right (Nat.minFac_dvd u) g))
      (Nat.minFac_le_of_dvd (Nat.minFac_prime (hu.trans hv).ne').two_le
        (dvd_mul_of_dvd_right (Nat.minFac_dvd v) g)), ?_⟩
    apply Nat.dvd_of_mul_dvd_mul_left pc.pos
    rwa [Nat.mul_div_cancel' cg]
  · exact Or.inl ((pc.coprime_iff_not_dvd.mpr cg).symm.dvd_of_dvd_mul_left d)

theorem chain {m n : ℕ} (hm : 0 < m) (lt : m < n) (dv : m ∣ n) : a m < a n := by
  have hn := hm.trans lt
  have sub : m.divisors ⊆ n.divisors.erase n := by
    intro x hx
    have xd := Nat.dvd_of_mem_divisors hx
    exact Finset.mem_erase.mpr ⟨((Nat.le_of_dvd hm xd).trans_lt lt).ne,
      Nat.mem_divisors.mpr ⟨xd.trans dv, hn.ne'⟩⟩
  have p : (∏ d ∈ m.divisors, d) ≤ ∏ d ∈ n.divisors.erase n, d :=
    Finset.prod_le_prod_of_subset_of_one_le sub (fun i _ => Nat.zero_le i)
      (fun _ h _ => Nat.pos_of_mem_divisors (Finset.mem_erase.mp h).2)
  have q := Nat.mul_le_mul (show 2 ≤ n by omega) p
  rw [Finset.mul_prod_erase _ (fun d : ℕ => d) (Nat.mem_divisors_self n hn.ne')] at q
  have bm := (size_bounds m.divisors fun _ h => Nat.pos_of_mem_divisors h).1
  have bn := (size_bounds n.divisors fun _ h => Nat.pos_of_mem_divisors h).2
    (Nat.one_mem_divisors.mpr hn.ne')
  rw [num_formula hm,num_formula hn]
  exact_mod_cast bm.trans_le (q.trans bn)

/-- The two outer variables remain unbounded. For each reduced ratio the
scale is restricted to an explicit finite set, computable before evaluating a. -/
def Residual : Prop :=
  ∀ u v : ℕ, 1 < u → u < v → u.Coprime v →
  ∀ g : ℕ, 0 < g → g ≤ v*(v-u) →
  (g ∣ v-u ∨ (g.minFac ≤ max u.minFac v.minFac ∧ g / g.minFac ∣ v-u)) →
  a (g*u) ≠ a (g*v)

theorem exact_reduction : Target ↔ Residual := by
  constructor
  · intro inj u v hu hv _ g hg _ _ eq
    exact hv.ne (Nat.eq_of_mul_eq_mul_left hg
      (inj _ _ (Nat.mul_pos hg (by omega)) (Nat.mul_pos hg (by omega)) eq))
  intro h
  suffices ordered : ∀ m n : ℕ, 0 < m → m < n → a m ≠ a n by
    intro m n hm hn e
    rcases lt_trichotomy m n with l|l|l
    · exact False.elim (ordered m n hm l e)
    · exact l
    · exact False.elim (ordered n m hn l e.symm)
  intro m n hm lt e
  let g := m.gcd n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have dm : g ∣ m := Nat.gcd_dvd_left _ _
  have dn : g ∣ n := Nat.gcd_dvd_right _ _
  have u : 1 < m / g := by
    have pos := Nat.div_pos (Nat.le_of_dvd hm dm) hg
    by_contra! bad
    have eg := Nat.mul_div_cancel' dm
    rw [show m / g = 1 by omega, mul_one] at eg
    exact (chain hm lt (eg ▸ dn : m ∣ n)).ne e
  have v := (Nat.div_lt_div_right hg.ne' dm dn).mpr lt
  have eq : a (g*(m/g)) = a (g*(n/g)) := by
    rwa [Nat.mul_div_cancel' dm,Nat.mul_div_cancel' dn]
  exact h _ _ u v (Nat.coprime_div_gcd_div_gcd hg) g hg
    (scale_bound hg u v eq) (short_list hg u v eq) eq

#print axioms scale_dvd
#print axioms scale_bound
#print axioms short_list
#print axioms exact_reduction
end Scale
namespace Lex
def P (s : Finset ℕ) : ℕ := ∏ d ∈ s, d
def F (s : Finset ℕ) : ℕ := ∑ d ∈ s, ∏ e ∈ s.filter (d < ·), e

theorem first {b : ℕ} {s : Finset ℕ} (l : ∀ x ∈ s, b < x) :
    P (insert b s) = b * P s ∧ F (insert b s) = P s + F s := by
  have bn : b ∉ s := fun h => (l b h).false
  have all : (insert b s).filter (b < ·) = s := by
    rw [Finset.filter_insert, if_neg (lt_irrefl _)]
    exact Finset.filter_true_of_mem l
  unfold P F
  rw [Finset.prod_insert bn, Finset.sum_insert bn, all]
  refine ⟨rfl,congrArg _ (Finset.sum_congr rfl ?_)⟩
  intro d hd
  rw [Finset.filter_insert,if_neg (not_lt_of_ge (l d hd).le)]

theorem tail (s : Finset ℕ) (k : ℕ) (h : ∀ x ∈ s, k < x) : k * F s < P s := by
  induction s using Finset.induction_on_min generalizing k with
  | empty => simp [P,F]
  | insert b s l ih =>
    have kb := h b (Finset.mem_insert_self _ _)
    obtain ⟨p,f⟩ := first l
    rw [p,f,mul_add]
    have r := (Nat.mul_le_mul_right (F s) kb.le).trans_lt (ih b l)
    exact (Nat.add_lt_add_left r _).trans_le (by
      simpa only [add_mul,one_mul] using Nat.mul_le_mul_right (P s) (show k+1 ≤ b from kb))

theorem lower (t : Finset ℕ) {k : ℕ} (hk : k ∈ t) : P t ≤ k * F t := by
  induction t using Finset.induction_on_min with
  | empty => simp at hk
  | insert b t l _ =>
    obtain ⟨p,f⟩ := first l
    rw [p,f]
    have le : b ≤ k := by
      rcases Finset.mem_insert.mp hk with h|h
      · exact h.ge
      · exact (l k h).le
    exact Nat.mul_le_mul le (Nat.le_add_right _ _)

/-- A first extra divisor on the right makes the normalized sum larger. -/
theorem compare (s t : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) (ht : ∀ x ∈ t, 0 < x)
    (k : ℕ) (kt : k ∈ t) (ks : k ∉ s) (sub : ∀ x ∈ s, x < k → x ∈ t) :
    F s * P t < F t * P s := by
  induction s using Finset.induction_on_min generalizing t with
  | empty =>
    have h : 0 < P t := Finset.prod_pos ht
    have h' := lower t kt
    have : 0 < F t := Nat.pos_of_mul_pos_left (h.trans_le h')
    simpa [F,P] using this
  | insert b s l ih =>
    have bp := hs b (Finset.mem_insert_self _ _)
    have bl : ∀ x ∈ insert b s, b ≤ x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with e|e
      · exact e.ge
      · exact (l x e).le
    by_cases ex : ∃ y ∈ t, y < b
    · obtain ⟨y,hy,lt⟩ := ex
      have pos : 0 < P t := Finset.prod_pos ht
      have l1 := tail (insert b s) y (fun x h => lt.trans_le (bl x h))
      have l2 := lower t hy
      have fp : 0 < F t := Nat.pos_of_mul_pos_left (pos.trans_le l2)
      exact (Nat.mul_le_mul_left _ l2).trans_lt (by
        simpa only [mul_comm,mul_assoc,mul_left_comm] using Nat.mul_lt_mul_of_pos_left l1 fp)
    have bk : b < k := by
      by_contra! h
      rcases h.eq_or_lt with eq|lt
      · exact ks (eq ▸ Finset.mem_insert_self _ _)
      · exact ex ⟨k,kt,lt⟩
    have bt := sub b (Finset.mem_insert_self _ _) bk
    have blt : ∀ x ∈ t.erase b, b < x := by
      intro x hx
      obtain ⟨n,h⟩ := Finset.mem_erase.mp hx
      exact lt_of_le_of_ne (not_lt.mp (fun lt => ex ⟨x,h,lt⟩)) n.symm
    have step := ih (t.erase b) (fun x h => hs x (Finset.mem_insert_of_mem h))
      (fun x h => ht x (Finset.mem_erase.mp h).2)
      (Finset.mem_erase.mpr ⟨bk.ne',kt⟩) (fun h => ks (Finset.mem_insert_of_mem h))
      (fun x h lt => Finset.mem_erase.mpr ⟨(l x h).ne',sub x (Finset.mem_insert_of_mem h) lt⟩)
    obtain ⟨p,f⟩ := first l
    obtain ⟨q,d⟩ := first blt
    rw [Finset.insert_erase bt] at q d
    rw [p,f,q,d]
    nlinarith only [Nat.mul_lt_mul_of_pos_left step bp]


open OMA.S_oeis_a220847 OMA.R_oeis_a220847_R1

theorem first_mismatch {m n : ℕ} (hm : 0 < m) (lt : m < n)
    (cards : m.divisors.card ≤ n.divisors.card) (eq : a m = a n)
    {k : ℕ} (kn : k ∣ n) (km : ¬k ∣ m) :
    ∃ x : ℕ, x ∣ m ∧ x < k ∧ ¬ x ∣ n := by
  have hn := hm.trans lt
  have psq : P m.divisors ^ 2 ≤ P n.divisors ^ 2 := by
    unfold P
    rw [denominator_square hm,denominator_square hn]
    exact (Nat.pow_le_pow_left lt.le _).trans (Nat.pow_le_pow_right hn cards)
  have ple : P m.divisors ≤ P n.divisors :=
    (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)).mp psq
  rw [num_formula hm,num_formula hn] at eq
  have f : F m.divisors = F n.divisors := Nat.cast_injective (R := ℤ) eq
  by_contra! bad
  have c := compare m.divisors n.divisors (fun _ h => Nat.pos_of_mem_divisors h)
    (fun _ h => Nat.pos_of_mem_divisors h) k (Nat.mem_divisors.mpr ⟨kn,hn.ne'⟩)
    (fun h => km (Nat.dvd_of_mem_divisors h))
    (fun x h l => Nat.mem_divisors.mpr ⟨bad x (Nat.dvd_of_mem_divisors h) l,hn.ne'⟩)
  rw [f] at c
  exact c.not_ge (Nat.mul_le_mul_left _ ple)

#print axioms first_mismatch
end Lex
