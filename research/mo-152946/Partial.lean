import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Associated

/-!
# Partial results on MathOverflow 152946

This file does not prove or disprove the source question.
Source https://mathoverflow.net/questions/152946
Frozen upstream revision fee31636dd704738e2f7482dc746a2982ecc85e6
The map and Question are from statements/mo-152946.lean by jarrettbranch.
The prerequisite section is adapted from reductions/mo-152946.R1.lean
by jh005479-sudo (PR 163496), under Apache-2.0. It uses narrower imports,
an independent namespace, public definitions and a subset of the lemmas.
See also Kovács and Soltész, A multiplicative variant arithmetic derivation.
The new portion is by LDJAI, 2026-12-12.
-/
namespace OMA.S_mo_152946

/-- The map `f`. -/
def f (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, n.factorization p * p ^ (n.factorization p - 1)

end OMA.S_mo_152946
namespace LDJAI.Transfer
open OMA.S_mo_152946

def a (n t : ℕ) := f^[t] n
def val (n t p : ℕ) := (a n t).factorization p

theorem term_next (n t : ℕ) : a n (t+1) = f (a n t) := Function.iterate_succ_apply' _ _ _

theorem factor_pos {x q : ℕ} (h : q∈x.primeFactors) :
    0 < x.factorization q * q^(x.factorization q-1) := by
  have pp := Nat.prime_of_mem_primeFactors h
  exact Nat.mul_pos (pp.factorization_pos_of_dvd ((Nat.mem_primeFactors.mp h).2.2)
    (Nat.dvd_of_mem_primeFactors h)) (pow_pos pp.pos _)

theorem map_pos (x : ℕ) : 0 < f x := Finset.prod_pos (fun _ h => factor_pos h)

theorem valuation_formula (x p : ℕ) :
    (f x).factorization p = x.factorization p-1 +
      ∑ q ∈ x.primeFactors, (x.factorization q).factorization p := by
  classical
  unfold f
  rw [Nat.factorization_prod (fun q h => (factor_pos h).ne'),Finset.sum_apply']
  have term (q : ℕ) (h : q∈x.primeFactors) :
      (x.factorization q * q^(x.factorization q-1)).factorization p =
      (if q=p then x.factorization q-1 else 0) + (x.factorization q).factorization p := by
    have pp := Nat.prime_of_mem_primeFactors h
    have exp := pp.factorization_pos_of_dvd ((Nat.mem_primeFactors.mp h).2.2) (Nat.dvd_of_mem_primeFactors h)
    rw [Nat.factorization_mul exp.ne' (pow_ne_zero _ pp.ne_zero),Finsupp.add_apply,pp.factorization_pow]
    by_cases eq : q=p <;> simp [eq,Nat.add_comm]
  rw [Finset.sum_congr rfl term,Finset.sum_add_distrib]
  congr 1
  by_cases h : p∈x.primeFactors
  · simp [h]
  · have z : x.factorization p=0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [h,z]

theorem decreases_at_most_one (n t p : ℕ) : val n t p ≤ val n (t+1) p+1 := by
  unfold val
  rw [term_next,valuation_formula]
  omega

theorem self_contribution {x p : ℕ} (hp : p.Prime) (pos : 0 < x.factorization p) (div : p∣x.factorization p) :
    x.factorization p ≤ (f x).factorization p := by
  have member : p ∈ x.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]
  have one := hp.factorization_pos_of_dvd pos.ne' div
  have low := Finset.single_le_sum (f := fun q => (x.factorization q).factorization p)
    (fun _ _ => Nat.zero_le _) member
  rw [valuation_formula]
  omega

theorem permanent_multiple {n t p k : ℕ} (hp : p.Prime) (start : k*p ≤ val n t p) :
    ∀ j ≥ t, k*p ≤ val n j p := by
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact start
  | succ j late ih =>
    rcases ih.lt_or_eq with above|hit
    · have := decreases_at_most_one n j p
      omega
    · rcases Nat.eq_zero_or_pos k with rfl|kp
      · simp
      · have vp : 0 < val n j p := hit ▸ Nat.mul_pos kp hp.pos
        have d : p ∣ val n j p := hit ▸ dvd_mul_left p k
        have h := self_contribution (x := a n j) hp vp d
        rw [hit]
        simpa only [val,term_next] using h

end LDJAI.Transfer

namespace LDJAI.Transfer

def bounded (n p : ℕ) := ∃ B, ∀ t, val n t p ≤ B

def foreign (x p : ℕ) := ∑ q ∈ x.primeFactors.erase p, (x.factorization q).factorization p

theorem recurrent_strip {n p : ℕ} (hp : p.Prime) (h : bounded n p) :
    ∃ k T, ∀ t ≥ T, k*p ≤ val n t p ∧ val n t p < k*p+p := by
  obtain ⟨B,hB⟩ := h
  let P (j : ℕ) := ∃ t, j*p ≤ val n t p
  classical
  let k := Nat.findGreatest P B
  have start : P k := Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le B) ⟨0,by simp⟩
  obtain ⟨T,hT⟩ := start
  refine ⟨k,T,fun t ht => ⟨permanent_multiple hp hT _ ht,?_⟩⟩
  by_contra! ge
  have next : P (k+1) := ⟨t,by rwa [Nat.add_mul,Nat.one_mul]⟩
  have low : k+1 ≤ (k+1)*p := Nat.le_mul_of_pos_right _ hp.pos
  obtain ⟨u,hu⟩ := next
  exact (Nat.lt_succ_self k).not_ge (Nat.le_findGreatest (low.trans (hu.trans (hB u))) ⟨u,hu⟩)

theorem unbounded_exponent_tends {n p : ℕ} (hp : p.Prime) (h : ¬bounded n p) :
    Filter.Tendsto (fun t => val n t p) Filter.atTop Filter.atTop := by
  unfold bounded at h
  push Not at h
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨T,high⟩ := h (M*p)
  exact Filter.eventually_atTop.2 ⟨T,fun j hj => (Nat.le_mul_of_pos_right M hp.pos).trans
    (permanent_multiple hp high.le j hj)⟩

theorem flux_formula (x p : ℕ) :
    (factors : ℕ) → factors = x.factorization p →
    (OMA.S_mo_152946.f x).factorization p = factors-1 + factors.factorization p + foreign x p := by
  rintro _ rfl
  rw [valuation_formula, Nat.add_assoc]
  congr 1
  by_cases mem : p ∈ x.primeFactors
  · exact (Finset.add_sum_erase _ _ mem).symm
  · have z : x.factorization p=0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [foreign,mem,z]

theorem one_step_flux (n t p : ℕ) :
    val n (t+1) p = val n t p - 1 + (val n t p).factorization p + foreign (a n t) p := by
  unfold val
  rw [term_next]
  exact flux_formula _ _ _ rfl

/-- Away from finitely many early steps, a bounded prime exponent allows fewer than p
incoming factors p from all other prime exponents combined. -/
theorem foreign_bound {n p : ℕ} (hp : p.Prime) (h : bounded n p) :
    ∃ T, ∀ t ≥ T, foreign (a n t) p < p := by
  obtain ⟨k,T,strip⟩ := recurrent_strip hp h
  refine ⟨T,?_⟩
  intro t ht
  have lo := (strip t ht).1
  have hi := (strip (t+1) (by omega)).2
  have step := one_step_flux n t p
  rcases lo.lt_or_eq with lt|eq
  · omega
  · rcases Nat.eq_zero_or_pos k with rfl|pos
    · simp only [Nat.zero_mul,Nat.zero_add] at eq hi
      omega
    · have epos : 0 < val n t p := eq ▸ Nat.mul_pos pos hp.pos
      have dv : p∣val n t p := eq ▸ dvd_mul_left _ _
      have adds := hp.factorization_pos_of_dvd epos.ne' dv
      omega

theorem foreign_single {x p q : ℕ} (hq : q ∈ x.primeFactors) (ne : q≠p) :
    (x.factorization q).factorization p ≤ foreign x p :=
  Finset.single_le_sum (f := fun v => (x.factorization v).factorization p) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨ne,hq⟩)

theorem foreign_pair {x p q r : ℕ} (hq : q ∈ x.primeFactors) (hr : r ∈ x.primeFactors)
    (qn : q≠p) (rn : r≠p) (qr : q≠r) :
    (x.factorization q).factorization p + (x.factorization r).factorization p ≤ foreign x p := by
  classical
  let S := x.primeFactors.erase p
  have qs : q∈S := Finset.mem_erase.mpr ⟨qn,hq⟩
  have rs : r∈S.erase q := Finset.mem_erase.mpr ⟨qr.symm,Finset.mem_erase.mpr ⟨rn,hr⟩⟩
  have a := Finset.single_le_sum (f := fun v => (x.factorization v).factorization p) (fun _ _ => Nat.zero_le _) rs
  have b := Finset.add_sum_erase S (fun v => (x.factorization v).factorization p) qs
  change _ ≤ ∑ v ∈ S, (x.factorization v).factorization p
  omega

theorem foreign_power_excluded {n p : ℕ} (hp : p.Prime) (h : bounded n p) :
    ∃ T, ∀ t ≥ T, ∀ q ∈ (a n t).primeFactors, q≠p → ¬p^p ∣ val n t q := by
  obtain ⟨T,ht⟩ := foreign_bound hp h
  refine ⟨T,?_⟩
  intro t late q hq ne dv
  have pos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
    (Nat.mem_primeFactors.mp hq).2.2 (Nat.dvd_of_mem_primeFactors hq)
  have low := (hp.pow_dvd_iff_le_factorization pos.ne').1 dv
  exact (ht t late).not_ge (low.trans (foreign_single hq ne))

end LDJAI.Transfer

namespace LDJAI.Transfer
open OMA.S_mo_152946

def rises (n : ℕ) := ∃ p, p.Prime ∧ ¬ bounded n p
def permanentPrimes (n : ℕ) := ∀ K, ∃ p > K, p.Prime ∧ ∃ t, p ≤ val n t p

theorem bounded_on_initial {n : ℕ} (h : ¬ rises n) (K : ℕ) :
    ∃ B, ∀ p ≤ K, p.Prime → ∀ t, val n t p ≤ B := by
  have hb (p : ℕ) (hp : p.Prime) : bounded n p := by
    by_contra bad
    exact h ⟨p,hp,bad⟩
  induction K with
  | zero =>
    exact ⟨0,fun p le pp => False.elim (by have := pp.two_le; omega)⟩
  | succ K ih =>
    obtain ⟨B,b⟩ := ih
    by_cases pr : (K+1).Prime
    · obtain ⟨C,c⟩ := hb _ pr
      refine ⟨max B C,?_⟩
      intro p le pp t
      rcases le.lt_or_eq with lt|rfl
      · exact (b _ (by omega) pp t).trans (le_max_left ..)
      · exact (c t).trans (le_max_right ..)
    · exact ⟨B,fun p le pp => b p (by by_contra! hi; exact pr ((show p=K+1 by omega) ▸ pp)) pp⟩

theorem old_or_exponent {x p : ℕ} (hit : p ∈ (f x).primeFactors) :
    p ∈ x.primeFactors ∨ ∃ q ∈ x.primeFactors, p ∣ x.factorization q := by
  have pp := Nat.prime_of_mem_primeFactors hit
  have dv := Nat.dvd_of_mem_primeFactors hit
  unfold f at dv
  obtain ⟨q,hq,qd⟩ := (pp.prime.dvd_finsetProd_iff _).1 dv
  rcases pp.dvd_mul.mp qd with d|d
  · exact Or.inr ⟨q,hq,d⟩
  · have e := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_of_mem_primeFactors hq)).1 (pp.dvd_of_dvd_pow d)
    exact Or.inl (e ▸ hq)

theorem bounded_support {n : ℕ} (fixed : ¬ rises n) (few : ¬ permanentPrimes n) :
    ∃ L, ∀ t, ∀ p ∈ (a n t).primeFactors, p ≤ L := by
  unfold permanentPrimes at few
  push Not at few
  obtain ⟨K,small⟩ := few
  obtain ⟨B,b⟩ := bounded_on_initial fixed K
  let L := max n (max K B)
  refine ⟨L,?_⟩
  intro t
  induction t with
  | zero =>
    intro p hp
    change p∈n.primeFactors at hp
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
      (Nat.dvd_of_mem_primeFactors hp)).trans (le_max_left ..)
  | succ t ih =>
    intro p hp
    rw [term_next] at hp
    rcases old_or_exponent hp with old|⟨q,hq,dv⟩
    · exact ih _ old
    · have primeq := Nat.prime_of_mem_primeFactors hq
      have qp := primeq.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hq).2.2 (Nat.dvd_of_mem_primeFactors hq)
      have pl : p ≤ val n t q := Nat.le_of_dvd qp dv
      rcases le_or_gt q K with low|high
      · exact pl.trans ((b q low primeq t).trans ((le_max_right K B).trans (le_max_right ..)))
      · exact pl.trans ((small q high primeq t).le.trans (ih _ hq))

theorem bounded_terms {n : ℕ} (fixed : ¬rises n) (few : ¬permanentPrimes n) :
    ∃ C, ∀ t, a n t ≤ C := by
  obtain ⟨L,hL⟩ := bounded_support fixed few
  obtain ⟨B,hB⟩ := bounded_on_initial fixed L
  refine ⟨((L+1)^B)^(L+1),?_⟩
  intro t
  rcases Nat.eq_zero_or_pos (a n t) with z|pos
  · simp [z]
  let S := (a n t).primeFactors
  have card : S.card ≤ L+1 := by
    have sub : S ⊆ Finset.range (L+1) := fun p hp => Finset.mem_range.mpr (by have := hL t p hp; omega)
    simpa using Finset.card_le_card sub
  calc
    a n t = ∏ p ∈ S, p^((a n t).factorization p) := Nat.prod_primeFactors_pow_factorization pos.ne'
    _ ≤ ∏ _p ∈ S, (L+1)^B := by
      apply Finset.prod_le_prod'
      intro p hp
      exact (Nat.pow_le_pow_left (by have := hL t p hp; omega) _).trans
        (Nat.pow_le_pow_right (by omega) (hB p (hL t p hp) (Nat.prime_of_mem_primeFactors hp) t))
    _ = ((L+1)^B)^S.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) card

theorem eventual_growth_of_rises {n : ℕ} (h : rises n) :
    Filter.Tendsto (a n) Filter.atTop Filter.atTop := by
  obtain ⟨p,hp,un⟩ := h
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨T,ht⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 (unbounded_exponent_tends hp un) M)
  apply Filter.eventually_atTop.2
  refine ⟨T+1,?_⟩
  intro t late
  have pos : 0 < a n t := by
    obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    rw [eq,term_next]
    exact map_pos _
  have d := (hp.pow_dvd_iff_le_factorization pos.ne').2 (ht t (by omega))
  exact (Nat.le_of_lt ((Nat.lt_pow_self hp.one_lt) : M < p^M)).trans (Nat.le_of_dvd pos d)

theorem eventual_growth_of_permanent {n : ℕ} (h : permanentPrimes n) :
    Filter.Tendsto (a n) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  obtain ⟨p,large,pp,t,hit⟩ := h M
  apply Filter.eventually_atTop.2
  refine ⟨t+1,?_⟩
  intro j hj
  have v := permanent_multiple (k := 1) pp (by simpa using hit) j (show t≤j by omega)
  have hp : 0 < val n j p := by simpa using lt_of_lt_of_le pp.pos (show p ≤ val n j p by simpa using v)
  have mem : p∈(a n j).primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    exact hp.ne'
  exact large.le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp mem).2.2) (Nat.dvd_of_mem_primeFactors mem))

theorem escape_iff (n : ℕ) : Filter.Tendsto (a n) Filter.atTop Filter.atTop ↔ rises n ∨ permanentPrimes n := by
  constructor
  · intro esc
    by_contra! no
    obtain ⟨C,hC⟩ := bounded_terms no.1 no.2
    obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 esc (C+1))
    have := hT T le_rfl
    have := hC T
    omega
  · rintro (one|many)
    · exact eventual_growth_of_rises one
    · exact eventual_growth_of_permanent many

end LDJAI.Transfer

namespace LDJAI.Transfer

/-- If the p-coordinate is bounded, every sufficiently large exponent everywhere
in the entire orbit avoids divisibility by p^p, including at the early times. -/
theorem excluded_divisor {n p : ℕ} (hp : p.Prime) (h : bounded n p) :
    ∃ B, ∀ t q, B < val n t q → ¬ p^p ∣ val n t q := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨T,late⟩ := foreign_power_excluded hp ⟨C,hC⟩
  let X := (Finset.range T).sum (a n)
  refine ⟨max C X,?_⟩
  intro t q large
  have pos : 0 < val n t q := by omega
  have mem : q ∈ (a n t).primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    exact pos.ne'
  have ne : q≠p := by rintro rfl; have := hC t; omega
  by_cases ht : T ≤ t
  · exact late t ht q mem ne
  · have under : a n t ≤ X := Finset.single_le_sum (f := a n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : t<T))
    have tiny : val n t q < a n t := Nat.factorization_lt _ (Nat.mem_primeFactors.mp mem).2.2
    omega

/-- Any specified k distinct bounded prime coordinates exclude whole intervals
of k consecutive exponent values. Such intervals start arbitrarily high. -/
theorem forbidden_blocks {n k : ℕ} (ps : Fin k → ℕ) (distinct : Function.Injective ps)
    (prime : ∀ i, (ps i).Prime) (bound : ∀ i, bounded n (ps i)) (H : ℕ) :
    ∃ A > H, ∀ t q j, j < k → val n t q ≠ A+j := by
  classical
  choose B good using fun i => excluded_divisor (prime i) (bound i)
  let moduli := fun i : Fin k => ps i ^ ps i
  have mp (i : Fin k) : 0 < moduli i := pow_pos (prime i).pos _
  let remn := fun i : Fin k => (i.val+1)*moduli i-i.val
  have pairwise : Set.Pairwise (↑(Finset.univ : Finset (Fin k))) (fun i j => (moduli i).Coprime (moduli j)) := by
    intro i _ j _ ne
    exact (((Nat.coprime_primes (prime i) (prime j)).2 (fun eq => ne (distinct eq))).pow_left _).pow_right _
  let crt := Nat.chineseRemainderOfFinset remn moduli Finset.univ (fun i _ => (mp i).ne') pairwise
  let D := Finset.univ.prod moduli
  have dp : 0 < D := Finset.prod_pos (fun i _ => mp i)
  let C := H+(Finset.univ.sum B)+1
  let A := crt.val+C*D
  have huge : C ≤ A := le_trans (Nat.le_mul_of_pos_right _ dp) (Nat.le_add_left ..)
  refine ⟨A,by dsimp [C] at huge; omega,?_⟩
  intro t q j hj eq
  let i : Fin k := ⟨j,hj⟩
  have bsmall : B i ≤ Finset.univ.sum B := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have large : B i < val n t q := by dsimp [C] at huge; omega
  apply good i t q large
  rw [eq]
  have dvi : moduli i ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have extra : moduli i ∣ C*D := dvi.trans (dvd_mul_left _ _)
  have he : A ≡ crt.val [MOD moduli i] := by
    change (crt.val+C*D) % moduli i = crt.val % moduli i
    simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd extra]
  have sum := ((he.trans (crt.property i (Finset.mem_univ i))).add_right j)
  have jle : j ≤ (j+1)*moduli i := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (mp i))
  have add : remn i+j=(j+1)*moduli i := Nat.sub_add_cancel jle
  rw [add] at sum
  exact (sum.dvd_iff dvd_rfl).2 (dvd_mul_left _ _)

end LDJAI.Transfer

namespace LDJAI.Transfer

theorem eventual_parity {n : ℕ} (b : bounded n 2) : ∃ T, ∀ t ≥ T,
    (∀ q ∈ (a n t).primeFactors, q≠2 → ¬ 4 ∣ val n t q) ∧
    (∀ q ∈ (a n t).primeFactors, ∀ r ∈ (a n t).primeFactors,
      q≠2 → r≠2 → 2∣val n t q → 2∣val n t r → q=r) := by
  obtain ⟨T,h⟩ := foreign_bound Nat.prime_two b
  obtain ⟨U,u⟩ := foreign_power_excluded Nat.prime_two b
  refine ⟨max T U,fun t ht => ⟨fun q hq ne => u t ((le_max_right T U).trans ht) q hq ne,?_⟩⟩
  intro q hq r hr qn rn qeven reven
  by_contra ne
  have pos (i : ℕ) (hi : i ∈ (a n t).primeFactors) : 0 < val n t i :=
    (Nat.prime_of_mem_primeFactors hi).factorization_pos_of_dvd (Nat.mem_primeFactors.mp hi).2.2
      (Nat.dvd_of_mem_primeFactors hi)
  have l := Nat.prime_two.factorization_pos_of_dvd (pos q hq).ne' qeven
  have r' := Nat.prime_two.factorization_pos_of_dvd (pos r hr).ne' reven
  have pair := foreign_pair hq hr qn rn ne
  have bound := h t ((le_max_left T U).trans ht)
  change (val n t q).factorization 2 + (val n t r).factorization 2 ≤ _ at pair
  omega

/-- Each positive forbidden multiple of four gives a permanent lower barrier for
every odd prime's exponent. -/
theorem common_barriers {n : ℕ} (b : bounded n 2) : ∃ T, ∀ t ≥ T, ∀ q ≠ 2, ∀ k > 0,
    4*k < val n t q → ∀ j ≥ t, 4*k < val n j q := by
  obtain ⟨T,hT⟩ := eventual_parity b
  refine ⟨T,?_⟩
  intro t late q ne k pos above j le
  induction j,le using Nat.le_induction with
  | base => exact above
  | succ j hj ih =>
    have step := decreases_at_most_one n j q
    by_contra! low
    have e : val n (j+1) q=4*k := by omega
    have vp : 0 < val n (j+1) q := by omega
    have mem : q ∈ (a n (j+1)).primeFactors := by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff]
      exact vp.ne'
    apply (hT (j+1) (by omega)).1 q mem ne
    rw [e]
    exact dvd_mul_right _ _

end LDJAI.Transfer

namespace LDJAI.Transfer
open OMA.S_mo_152946

def donors (x p : ℕ) := x.primeFactors.filter (fun q => 0 < (x.factorization q).factorization p)

end LDJAI.Transfer


namespace LDJAI.Transfer
open OMA.S_mo_152946
/- End of adapted prerequisite lemmas. New proofs begin here. -/

/-- A strict record for the whole history, at the indicated transition. -/
def Record (n t p : ℕ) : Prop :=
  ∀ s ≤ t, ∀ q, val n s q < val n (t+1) p

/-- Under the negation of the proposed answer, jumps across new global
records are unbounded even if we discard any finite time and prime prefix. -/
theorem large_records {n : ℕ} (esc : Filter.Tendsto (a n) Filter.atTop Filter.atTop)
    (fixed : ¬ rises n) (K L T : ℕ) :
    ∃ t ≥ T, ∃ p > L, p.Prime ∧ Record n t p ∧
      ∀ s ≤ t, ∀ q, val n s q + K < val n (t+1) p := by
  classical
  let ps (i : Fin K) := Nat.nth Nat.Prime i.val
  have inj : Function.Injective ps := by
    intro i j e
    apply Fin.ext
    have z := congrArg Nat.primeCounting' e
    simpa [ps,Nat.primeCounting'_nth_eq] using z
  have pr (i : Fin K) : (ps i).Prime := Nat.prime_nth_prime i.val
  have bd (i : Fin K) : bounded n (ps i) := by
    by_contra bad
    exact fixed ⟨ps i, pr i, bad⟩
  obtain ⟨B,hB⟩ := bounded_on_initial fixed L
  let E := (Finset.range (T+1)).sum (a n)
  obtain ⟨A,big,gap⟩ := forbidden_blocks ps inj pr bd (B+E)
  have perm : permanentPrimes n := ((escape_iff n).mp esc).resolve_left fixed
  let P := fun u => ∃ p : ℕ, A ≤ val n u p
  have existsP : ∃ u, P u := by
    obtain ⟨p,hp,_,u,z⟩ := perm A
    exact ⟨u,p,hp.le.trans z⟩
  obtain ⟨p,high⟩ := Nat.find_spec existsP
  have pos : 0 < val n (Nat.find existsP) p := by omega
  have mem : p ∈ (a n (Nat.find existsP)).primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    exact pos.ne'
  have prime := Nat.prime_of_mem_primeFactors mem
  have late : T < Nat.find existsP := by
    by_contra! early
    have ub : a n (Nat.find existsP) ≤ E :=
      Finset.single_le_sum (f := a n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have z : val n (Nat.find existsP) p < a n (Nat.find existsP) :=
      Nat.factorization_lt _ (Nat.mem_primeFactors.mp mem).2.2
    omega
  have large : L < p := by
    by_contra! sm
    have h := hB p sm prime (Nat.find existsP)
    omega
  let t := Nat.find existsP - 1
  have et : t+1 = Nat.find existsP := by dsimp [t]; omega
  have beyond : A + K ≤ val n (t+1) p := by
    rw [et]
    by_contra! small
    exact gap (Nat.find existsP) p (val n (Nat.find existsP) p - A) (by omega) (by omega)
  have prev (s) (hs : s ≤ t) (q : ℕ) : val n s q < A :=
    lt_of_not_ge fun h => Nat.find_min existsP (show s < Nat.find existsP by omega) ⟨q,h⟩
  refine ⟨t,by omega,p,large,prime,?_,?_⟩
  · intro s hs q
    have := prev s hs q
    omega
  · intro s hs q
    have := prev s hs q
    omega

def incoming (n t p q : ℕ) := (val n t q).factorization p

/-- A donor is counted here only if it later loses at least one copy of p.
This includes a donor whose exponent eventually vanishes. -/
noncomputable def transient (n t p : ℕ) : Finset ℕ := by
  classical
  exact (donors (a n t) p).filter fun q => ∃ u ≥ t, incoming n u p q < incoming n t p q

/-- At most one unit of current supply can persist. -/
theorem persistent_limit {n p t : ℕ} (b : bounded n p)
    (S : Finset ℕ) (sub : S ⊆ donors (a n t) p)
    (stays : ∀ q ∈ S, ∀ u ≥ t, incoming n t p q ≤ incoming n u p q) :
    ∑ q ∈ S, incoming n t p q ≤ 1 := by
  by_contra! high
  have grow (u : ℕ) (hu : t ≤ u) : val n u p + 1 ≤ val n (u+1) p := by
    have sub' : S ⊆ (a n u).primeFactors := by
      intro q hq
      have e : 0 < incoming n t p q := (Finset.mem_filter.mp (sub hq)).2
      have g := e.trans_le (stays q hq u hu)
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      intro hz
      simp [incoming,val,hz] at g
    have big : 1 < ∑ q ∈ (a n u).primeFactors, incoming n u p q :=
      high.trans_le ((Finset.sum_le_sum (fun q hq => stays q hq u hu)).trans
        (Finset.sum_le_sum_of_subset sub'))
    change 1 < ∑ q ∈ (a n u).primeFactors, ((a n u).factorization q).factorization p at big
    unfold val
    rw [term_next, valuation_formula]
    omega
  have bound (k : ℕ) : k ≤ val n (t+k) p := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact (Nat.succ_le_succ ih).trans (grow _ (by omega))
  obtain ⟨B,cap⟩ := b
  exact (Nat.lt_succ_self B).not_ge ((bound (B+1)).trans (cap _))

theorem record_bound {n t p k : ℕ} (b : bounded n p) (rec : Record n t p)
    (poly : val n (t+1) p ≤ p^k) :
    val n (t+1) p ≤ val n t p + (transient n t p).card*k + 1 := by
  classical
  let D := donors (a n t) p
  let lose := fun q => ∃ u ≥ t, incoming n u p q < incoming n t p q
  let S := D.filter (fun q => ¬lose q)
  have small : ∑ q ∈ S, incoming n t p q ≤ 1 := by
    apply persistent_limit b _ (Finset.filter_subset _ _)
    intro q hq u hu
    exact le_of_not_gt (fun h => (Finset.mem_filter.mp hq).2 ⟨u,hu,h⟩)
  have less (q : ℕ) : incoming n t p q ≤ k :=
    Nat.factorization_le_of_le_pow ((rec t le_rfl q).le.trans poly)
  have total : ∑ q ∈ transient n t p, incoming n t p q ≤ (transient n t p).card*k := by
    simpa using Finset.sum_le_card_nsmul (transient n t p) (incoming n t p) k
      (fun q _ => less q)
  have split : ∑ q ∈ transient n t p, incoming n t p q + ∑ q ∈ S, incoming n t p q =
      ∑ q ∈ D, incoming n t p q := Finset.sum_filter_add_sum_filter_not D lose _
  have eq : ∑ q ∈ D, incoming n t p q = ∑ q ∈ (a n t).primeFactors, incoming n t p q := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq no
    exact Nat.eq_zero_of_not_pos (fun h => no (Finset.mem_filter.mpr ⟨hq,h⟩))
  have formula : val n (t+1) p = val n t p - 1 +
      ∑ q ∈ (a n t).primeFactors, incoming n t p q := by
    unfold val incoming
    rw [term_next,valuation_formula]
    rfl
  omega

/-- Any counterexample must repeatedly set records by one of two mechanisms.
The estimates here refer only to the winning coordinate at a strict global record. -/
theorem record_obstruction {n : ℕ} (esc : Filter.Tendsto (a n) Filter.atTop Filter.atTop)
    (fixed : ¬ rises n) (D k L T : ℕ) :
    ∃ t ≥ T, ∃ p > L, p.Prime ∧ Record n t p ∧
      (∀ s ≤ t, ∀ q, val n s q + (D*k+1) < val n (t+1) p) ∧
      (D < (transient n t p).card ∨ p^k < val n (t+1) p) := by
  obtain ⟨t,ht,p,hp,pr,r,jump⟩ := large_records esc fixed (D*k+1) L T
  refine ⟨t,ht,p,hp,pr,r,jump,?_⟩
  by_contra! bad
  have b : bounded n p := by
    by_contra c
    exact fixed ⟨p,pr,c⟩
  have low := record_bound b r bad.2
  have := Nat.mul_le_mul_right k bad.1
  have := jump t le_rfl p
  omega

def RecordControl (n : ℕ) : Prop :=
  ∃ D k L T, ∀ t ≥ T, ∀ p > L, p.Prime → Record n t p →
    (transient n t p).card ≤ D ∧ val n (t+1) p ≤ p^k

theorem controlled_answer {n : ℕ} (esc : Filter.Tendsto (fun k => f^[k] n)
    Filter.atTop Filter.atTop) (control : RecordControl n) :
    ∃ p, p.Prime ∧ ∀ M : ℕ, ∃ k, M < (f^[k] n).factorization p := by
  obtain ⟨D,k,L,T,h⟩ := control
  have rise : rises n := by
    by_contra fixed
    obtain ⟨t,ht,p,hp,pr,r,_,bad⟩ := record_obstruction esc fixed D k L T
    obtain ⟨one,two⟩ := h t ht p hp pr r
    omega
  obtain ⟨p,pr,b⟩ := rise
  unfold bounded at b
  push Not at b
  exact ⟨p,pr,b⟩

#print axioms record_obstruction
#print axioms controlled_answer

/-- After a single cutoff independent of the odd coordinate, an exponent
can lose at most two units, unless it started below four. -/
theorem two_loss {n : ℕ} (b : bounded n 2) :
    ∃ T, ∀ t ≥ T, ∀ p ≠ 2, ∀ u ≥ t, val n t p ≤ max 3 (val n u p + 2) := by
  obtain ⟨A,aa⟩ := common_barriers b
  obtain ⟨B,bb⟩ := eventual_parity b
  refine ⟨max A B, ?_⟩
  intro t ht p ne u hu
  by_cases low : val n t p ≤ 3
  · omega
  let k := val n t p / 4
  have large : 4*k < val n t p := by
    have mem : p ∈ (a n t).primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      change val n t p ≠ 0
      omega
    have nod := (bb t (by omega)).1 p mem ne
    dsimp [k]
    omega
  have h := aa t (by omega) p ne k (by dsimp [k]; omega) large u hu
  dsimp [k] at *
  omega

def supply (n t p : ℕ) := ∑ q ∈ (a n t).primeFactors, incoming n t p q

theorem supply_step (n t p : ℕ) :
    val n (t+1) p = val n t p - 1 + supply n t p := by
  unfold supply incoming val
  rw [term_next,valuation_formula]

/-- The cutoff may depend on p. The numerical bound does not. -/
theorem tail_strip {n p : ℕ} (b : bounded n 2) (hp : p.Prime) (bp : bounded n p) :
    ∃ T, ∀ t ≥ T, ∀ u ≥ t, val n u p ≤ max 3 (val n t p + 2) := by
  by_cases eq : p = 2
  · obtain ⟨k,T,z⟩ := recurrent_strip hp bp
    refine ⟨T,?_⟩
    intro t ht u hu
    have := (z t ht).1
    have := (z u (by omega)).2
    subst p
    omega
  obtain ⟨S,z⟩ := two_loss b
  obtain ⟨M,hm⟩ := bp
  let P : ℕ → Prop := fun k => ∃ t ≥ S, val n t p = k
  classical
  let k := Nat.findGreatest P M
  have yes : P k := Nat.findGreatest_spec (P := P) (hm S) ⟨S,le_rfl,rfl⟩
  obtain ⟨T,hT,hit⟩ := yes
  refine ⟨T,?_⟩
  intro t ht u hu
  have top : val n u p ≤ k := Nat.le_findGreatest (P := P) (hm u) ⟨u,by omega,rfl⟩
  have low := z T hT p eq t ht
  omega

/-- A fixed prime can eventually receive at most two more copies in
a whole time interval than the length of that interval. -/
theorem interval_supply {n p : ℕ} (b : bounded n 2) (hp : p.Prime) (bp : bounded n p) :
    ∃ T, ∀ t ≥ T, ∀ h, (∑ j ∈ Finset.range h, supply n (t+j) p) ≤ h+2 := by
  obtain ⟨T,strip⟩ := tail_strip b hp bp
  refine ⟨T,?_⟩
  intro t ht h
  have telesc (k : ℕ) :
      (∑ j ∈ Finset.range (k+1), supply n (t+j) p) + (val n t p - 1)
        ≤ val n (t+(k+1)) p + k := by
    induction k with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.add_zero]
      rw [supply_step]
      omega
    | succ k ih =>
      rw [Finset.sum_range_succ,← Nat.add_assoc t (k+1) 1,supply_step n (t+(k+1))]
      omega
  cases h with
  | zero => simp
  | succ h =>
    have := telesc h
    have := strip t ht (t+(h+1)) (by omega)
    omega

theorem three_supply {n p : ℕ} (b : bounded n 2) (hp : p.Prime) (bp : bounded n p) :
    ∃ T, ∀ t ≥ T, supply n t p ≤ 3 := by
  obtain ⟨T,h⟩ := interval_supply b hp bp
  exact ⟨T,fun t ht => by simpa using h t ht 1⟩

#print axioms interval_supply
#print axioms three_supply
def x₀ := (2:ℕ) * 3^9 * 5^6
def x₁ := (2:ℕ) * 3^11 * 5^5
def x₂ := (3:ℕ)^10 * 5^5 * 11
private theorem triple {p q r a b c : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ne₁ : p ≠ q) (ne₂ : p ≠ r) (ne₃ : q ≠ r)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    f (p^a*q^b*r^c) = a*p^(a-1) * (b*q^(b-1)) * (c*r^(c-1)) ∧
      (p^a*q^b*r^c).factorization q = b := by
  have ap := pow_ne_zero a pp.ne_zero
  have aq := pow_ne_zero b pq.ne_zero
  have ar := pow_ne_zero c pr.ne_zero
  have fac := Nat.factorization_mul (mul_ne_zero ap aq) ar
  rw [Nat.factorization_mul ap aq, pp.factorization_pow, pq.factorization_pow,
      pr.factorization_pow] at fac
  have su : (p^a*q^b*r^c).primeFactors = {p,q,r} := by
    rw [Nat.primeFactors_mul (mul_ne_zero ap aq) ar, Nat.primeFactors_mul ap aq,
        Nat.primeFactors_prime_pow ha pp, Nat.primeFactors_prime_pow hb pq,
        Nat.primeFactors_prime_pow hc pr]
    ext x
    simp
  simp [f, su, fac, Finsupp.single_apply, ne₁, ne₂, ne₃, ne₁.symm, ne₂.symm, ne₃.symm]
  simp only [Nat.mul_assoc]
theorem cycle : f x₀ = x₁ ∧ f x₁ = x₂ ∧ f x₂ = x₀ ∧
    x₀.factorization 3 = 9 ∧ x₁.factorization 3 = 11 := by
  have u := triple (p:=2) (q:=3) (r:=5) (a:=1) (b:=9) (c:=6)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have v := triple (p:=2) (q:=3) (r:=5) (a:=1) (b:=11) (c:=5)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have w := triple (p:=3) (q:=5) (r:=11) (a:=10) (b:=5) (c:=1)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  norm_num [x₀,x₁,x₂] at u v w ⊢
  exact ⟨u.1,v.1,w.1,u.2,v.2⟩

theorem sharp (j : ℕ) : a x₀ (3*j) = x₀ ∧ supply x₀ (3*j) 3 = 3 := by
  have e : a x₀ (3*j) = x₀ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ,show 3*j+3=3*j+1+1+1 by omega,term_next,term_next,term_next,
          ih,cycle.1,cycle.2.1,cycle.2.2.1]
  refine ⟨e,?_⟩
  have h := supply_step x₀ (3*j) 3
  unfold val at h
  rw [term_next,e,cycle.1,cycle.2.2.2.1,cycle.2.2.2.2] at h
  omega
#print axioms sharp

/-- This is the original proposition, with no auxiliary hypothesis. -/
def Question : Prop :=
  ∀ n : ℕ, Filter.Tendsto (fun k => f^[k] n) Filter.atTop Filter.atTop →
    ∃ p, p.Prime ∧ ∀ M : ℕ, ∃ k, M < (f^[k] n).factorization p

theorem local_supply (n : ℕ) (fixed : ¬ rises n) :
    ∀ p, p.Prime → ∃ T, ∀ t ≥ T, supply n t p ≤ 3 := by
  have b (p : ℕ) (hp : p.Prime) : bounded n p := by
    by_contra bad
    exact fixed ⟨p,hp,bad⟩
  exact fun p hp => three_supply (b 2 Nat.prime_two) hp (b p hp)

theorem no_escape_bounded {n : ℕ} (fixed : ¬ rises n)
    (no : ¬ Filter.Tendsto (a n) Filter.atTop Filter.atTop) :
    ∃ C, ∀ t, a n t ≤ C := by
  exact bounded_terms fixed (fun perm => no (eventual_growth_of_permanent perm))

theorem records_stop {n : ℕ} (b : ∃ C, ∀ t, a n t ≤ C) :
    ∃ T, ∀ t ≥ T, ∀ p, ¬ Record n t p := by
  classical
  obtain ⟨C,h⟩ := b
  let P := fun k => ∃ t p, val n t p = k
  have small (t p) : val n t p ≤ C := by
    unfold val
    rcases Nat.eq_zero_or_pos (a n t) with z|pos
    · simp [z]
    · exact (Nat.factorization_lt _ pos.ne').le.trans (h t)
  let M := Nat.findGreatest P C
  have hit : P M := Nat.findGreatest_spec (P := P) (small 0 2) ⟨0,2,rfl⟩
  obtain ⟨T,q,hq⟩ := hit
  refine ⟨T,?_⟩
  intro t ht p rec
  have largest : val n (t+1) p ≤ M :=
    Nat.le_findGreatest (P := P) (small (t+1) p) ⟨t+1,p,rfl⟩
  have := rec T ht q
  omega

theorem stops_of_answer (yes : Question) (n : ℕ) (fixed : ¬rises n) :
    ∃ T, ∀ t ≥ T, ∀ p, ¬ Record n t p := by
  apply records_stop
  apply no_escape_bounded fixed
  intro esc
  obtain ⟨p,hp,h⟩ := yes n esc
  apply fixed
  refine ⟨p,hp,?_⟩
  rintro ⟨B,cap⟩
  obtain ⟨t,large⟩ := h B
  exact large.not_ge (cap t)

/-- The missing uniformity is needed only on record transitions. -/
theorem uniformity_iff : Question ↔
    ∀ n, ¬ rises n → ∃ T, ∀ t ≥ T, ∀ p, p.Prime → Record n t p → supply n t p ≤ 3 := by
  constructor
  · intro yes n fixed
    obtain ⟨T,z⟩ := stops_of_answer yes n fixed
    exact ⟨T,fun t ht p _ r => False.elim (z t ht p r)⟩
  · intro uniform n esc
    have rise : rises n := by
      by_contra fixed
      obtain ⟨T,z⟩ := uniform n fixed
      obtain ⟨t,ht,p,_,hp,r,big⟩ := large_records esc fixed 3 0 T
      have := z t ht p hp r
      have := big t le_rfl p
      have := supply_step n t p
      omega
    obtain ⟨p,hp,b⟩ := rise
    unfold bounded at b
    push Not at b
    exact ⟨p,hp,b⟩

theorem control_iff : Question ↔ ∀ n, ¬ rises n → RecordControl n := by
  constructor
  · intro yes n fixed
    obtain ⟨T,z⟩ := stops_of_answer yes n fixed
    exact ⟨0,0,0,T,fun t ht p _ _ r => False.elim (z t ht p r)⟩
  · intro ctrl n esc
    by_cases fixed : ¬ rises n
    · exact controlled_answer esc (ctrl n fixed)
    push Not at fixed
    obtain ⟨p,hp,b⟩ := fixed
    unfold bounded at b
    push Not at b
    exact ⟨p,hp,b⟩

#print axioms local_supply
#print axioms uniformity_iff
#print axioms control_iff
/-- All exponents simultaneously avoid the fourth power of any given prime
after a cutoff depending on that prime. This also holds for the product. -/
theorem fourth_power_product (n : ℕ) (fixed : ¬ rises n) (p : ℕ) (hp : p.Prime) :
    ∃ T, ∀ t ≥ T, ¬ p^4 ∣ ∏ q ∈ (a n t).primeFactors, val n t q := by
  obtain ⟨T,h⟩ := local_supply n fixed p hp
  refine ⟨T,?_⟩
  intro t ht dvd
  have pos (q) (hq : q ∈ (a n t).primeFactors) : val n t q ≠ 0 := by
    rw [←Nat.support_factorization, Finsupp.mem_support_iff] at hq
    exact hq
  have nz := Finset.prod_ne_zero_iff.mpr pos
  have le := (hp.pow_dvd_iff_le_factorization nz).mp dvd
  rw [Nat.factorization_prod pos, Finset.sum_apply'] at le
  exact (show ¬(4:ℕ) ≤ 3 by decide) (le.trans (h t ht))

/-- On an interval the stronger time-aggregated statement uses h+3
rather than 4h as the forbidden exponent. -/
theorem interval_product (n : ℕ) (fixed : ¬ rises n) (p : ℕ) (hp : p.Prime) :
    ∃ T, ∀ t ≥ T, ∀ h : ℕ, ¬ p^(h+3) ∣
      ∏ j ∈ Finset.range h, ∏ q ∈ (a n (t+j)).primeFactors, val n (t+j) q := by
  have b (r : ℕ) (hr : r.Prime) : bounded n r := by
    by_contra bad
    exact fixed ⟨r,hr,bad⟩
  obtain ⟨T,z⟩ := interval_supply (b _ Nat.prime_two) hp (b _ hp)
  refine ⟨T,?_⟩
  intro t ht h dvd
  let E := fun j => ∏ q ∈ (a n (t+j)).primeFactors, val n (t+j) q
  have pos (j q) (hq : q ∈ (a n (t+j)).primeFactors) : val n (t+j) q ≠ 0 := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff] at hq
    exact hq
  have nz (j) (_ : j ∈ Finset.range h) : E j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (pos j)
  have le := (hp.pow_dvd_iff_le_factorization (Finset.prod_ne_zero_iff.mpr nz)).mp dvd
  rw [Nat.factorization_prod nz, Finset.sum_apply'] at le
  have eq (j) : (E j).factorization p = supply n (t+j) p := by
    unfold E
    rw [Nat.factorization_prod (pos j), Finset.sum_apply']
    rfl
  simp only [eq] at le
  exact (show ¬ h+3 ≤ h+2 by omega) (le.trans (z t ht h))
#print axioms interval_product
#print axioms fourth_power_product
end LDJAI.Transfer

#print axioms LDJAI.Transfer.large_records
#print axioms LDJAI.Transfer.persistent_limit
#print axioms LDJAI.Transfer.record_bound
#print axioms LDJAI.Transfer.two_loss
#print axioms LDJAI.Transfer.tail_strip
#print axioms LDJAI.Transfer.cycle
