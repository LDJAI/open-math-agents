import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Associated

/- Partial result only. IsBetrothed copied from FormalConjectures/Wikipedia/BetrothedNumbers.lean
   (The Formal Conjectures Authors, 2026, Apache-2.0; revision in README). -/
namespace BetrothedNumbers
open scoped ArithmeticFunction.sigma
open ArithmeticFunction Nat
structure IsBetrothed (m n : ℕ) : Prop where
  left : σ 1 m = m + n + 1
  right : σ 1 n = m + n + 1

theorem oddSigmaShape (n : ℕ) (h : Odd (σ 1 n)) :
    ∃ a u : ℕ, Odd u ∧ n = 2^a * u^2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp at h
  | prime_pow p e hp =>
    by_cases ht : p = 2
    · subst p
      exact ⟨e, 1, by decide, by simp⟩
    have ho := hp.odd_of_ne_two ht
    have aux (k : ℕ) : (∑ j ∈ Finset.range k, p^j) % 2 = k % 2 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (ho.pow (n := k))]
        omega
    rw [sigma_one_apply_prime_pow hp, Nat.odd_iff, aux] at h
    have he : Even e := Nat.even_iff.mpr (by omega)
    obtain ⟨k, rfl⟩ := he
    exact ⟨0, p^k, ho.pow, by rw [pow_add]; simp [sq]⟩
  | coprime a b _ _ hab ha hb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at h
    obtain ⟨i, x, hx, rfl⟩ := ha h.1
    obtain ⟨j, y, hy, rfl⟩ := hb h.2
    exact ⟨i+j, x*y, hx.mul hy, by rw [pow_add]; ring⟩

theorem pairShape {m n : ℕ} (h : IsBetrothed m n) (he : Even m ↔ Even n) :
    (∃ a u : ℕ, Odd u ∧ m = 2^a * u^2) ∧ (∃ b v : ℕ, Odd v ∧ n = 2^b * v^2) := by
  have ho : Odd (m+n+1) := by
    simp only [Nat.even_iff] at he
    rw [Nat.odd_iff]; omega
  exact ⟨oddSigmaShape _ (h.left.symm ▸ ho), oddSigmaShape _ (h.right.symm ▸ ho)⟩

theorem sigTwo (b : ℕ) : σ 1 (2^b) + 1 = 2 * 2^b := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction b with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sigSplit {v : ℕ} (b : ℕ) (hv : Odd v) :
    σ 1 (2^b * v^2) + σ 1 (v^2) = 2 * 2^b * σ 1 (v^2) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_two_left.mpr hv).pow_left b).pow_right 2)]
  rw [← sigTwo b, add_mul, one_mul]

theorem largeOddFactor {m b v p : ℕ} (h : IsBetrothed m (2^b * v^2))
    (hlt : m + 1 < 2^b * v^2) (hv : Odd v) (hp : 1 < p) (hd : p ∣ v) :
    2 * 2^b < p := by
  have hv0 : 0 < v := by have := Nat.odd_iff.mp hv; omega
  have hv2 : 0 < v^2 := Nat.pow_pos hv0
  obtain ⟨w, hw⟩ := dvd_pow hd (by decide : 2 ≠ 0)
  have hw0 : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ hv2 : 0 < p*w)
  have hwlt : w < v^2 := by rw [hw]; nlinarith
  have lower : w + v^2 ≤ σ 1 (v^2) := by
    have sub : ({w,v^2} : Finset ℕ) ⊆ (v^2).divisors := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨⟨p, by rw [mul_comm, hw]⟩, hv2.ne'⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hv2.ne'⟩
    rw [sigma_one_apply]
    simpa [hwlt.ne] using (Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) sub)
  have hsig := h.right
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_two_left.mpr hv).pow_left b).pow_right 2)] at hsig
  have hk : σ 1 (2^b) * w < v^2 := by
    have aux := Nat.mul_le_mul_left (σ 1 (2^b)) lower
    rw [hsig, mul_add] at aux
    nlinarith only [aux, hlt, congrArg (fun z => z * v^2) (sigTwo b)]
  rw [hw] at hk
  have hx := Nat.lt_of_mul_lt_mul_right hk
  have hodd : Odd p := (Nat.odd_mul.mp (show Odd (p*w) from hw ▸ hv.pow)).1
  have ht := sigTwo b
  rw [Nat.odd_iff] at hodd
  omega

theorem squareModThree (v : ℕ) : v^2 % 3 = 0 ∨ v^2 % 3 = 1 := by
  rw [sq, Nat.mul_mod]
  have h := Nat.mod_lt v (show 0 < 3 by decide)
  generalize v % 3 = t at *
  interval_cases t <;> decide

theorem twoEvenModThree (k : ℕ) : 2^(k+k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k.succ+k.succ = k+k+2 by omega, pow_add, Nat.mul_mod, ih]
    decide

theorem twoOddModThree {b : ℕ} (hb : Odd b) : 2^b % 3 = 2 := by
  obtain ⟨k, rfl⟩ := hb
  rw [show 2*k+1 = k+k+1 by omega, pow_succ, Nat.mul_mod, twoEvenModThree]

theorem modThreeObstruction {m n a u b v : ℕ} (h : IsBetrothed m n)
    (hu : Odd u) (hv : Odd v) (hm : m = 2^a*u^2) (hn : n = 2^b*v^2)
    (hlt : m+1 < n) (hb0 : 0 < b) (ho : Odd a ∨ Odd b) : Odd b ∧ 3 ∣ u := by
  have sig3 (k x : ℕ) (hk : Odd k) (hx : Odd x) : 3 ∣ σ 1 (2^k*x^2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime
      (((Nat.coprime_two_left.mpr hx).pow_left k).pow_right 2)]
    have hk' := twoOddModThree hk
    have e := sigTwo k
    exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (by omega)) _
  have hD : 3 ∣ m+n+1 := by
    rcases ho with ha | hb
    · rw [← h.left, hm]; exact sig3 _ _ ha hu
    · rw [← h.right, hn]; exact sig3 _ _ hb hv
  have v3 : v^2 % 3 = 1 := by
    refine (squareModThree v).resolve_left ?_
    intro hz
    have hd := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hz)
    rw [hn] at h hlt
    have := largeOddFactor h hlt hv (by decide : 1 < 3) hd
    have : 2 ≤ 2^b := Nat.le_self_pow hb0.ne' 2
    omega
  rw [hm, hn, Nat.dvd_iff_mod_eq_zero] at hD
  have hn3 : (2^b*v^2)%3 = 2^b%3 := by
    rw [Nat.mul_mod, v3, mul_one, Nat.mod_mod]
  have nb : Odd b := by
    by_contra hbe
    have ha := ho.resolve_right hbe
    obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.mp hbe
    have hm3 : (2^a*u^2)%3 = 0 ∨ (2^a*u^2)%3 = 2 := by
      rw [Nat.mul_mod, twoOddModThree ha]
      rcases squareModThree u with h0|h0 <;> rw [h0] <;> decide
    rw [twoEvenModThree] at hn3
    omega
  refine ⟨nb, ?_⟩
  rw [twoOddModThree nb] at hn3
  have hd : 3 ∣ 2^a * u^2 := Nat.dvd_of_mod_eq_zero (by omega)
  exact Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp hd).resolve_left
    (fun hx => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hx)))

theorem sigma_ratio {x d : ℕ} (hx : 0 < x) (hd : d ∣ x) :
    σ 1 d * (x / d) ≤ σ 1 x := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hx
  have hk : 0 < x/d := Nat.div_pos (Nat.le_of_dvd hx hd) hd0
  rw [sigma_one_apply, sigma_one_apply, Finset.sum_mul]
  let f : ℕ ↪ ℕ := ⟨fun t => t * (x/d), fun _ _ he => Nat.eq_of_mul_eq_mul_right hk he⟩
  have sub : d.divisors.map f ⊆ x.divisors := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hz
    refine Nat.mem_divisors.mpr ⟨?_, hx.ne'⟩
    have hh := mul_dvd_mul_right (Nat.mem_divisors.mp ht).1 (x/d)
    rwa [Nat.mul_div_cancel' hd] at hh
  have hle :=  (Finset.sum_le_sum_of_subset (f := fun t : ℕ => t) sub)
  rw [Finset.sum_map] at hle
  exact hle

theorem incompatibleDivisors {m n : ℕ} (h : IsBetrothed m n)
    (hm : 18 ∣ m) (hn : 8 ∣ n) : False := by
  have hm0 : 0 < m := sigma_pos_iff.mp (by rw [h.left]; omega : 0 < σ 1 m)
  have hn0 : 0 < n := sigma_pos_iff.mp (by rw [h.right]; omega : 0 < σ 1 n)
  have l := sigma_ratio hm0 hm
  have r := sigma_ratio hn0 hn
  rw [h.left, show σ 1 18 = 39 by decide] at l
  rw [h.right, show σ 1 8 = 15 by decide] at r
  obtain ⟨k, rfl⟩ := hm
  have hk : k ≤ 5 := by omega
  have e := h.left
  interval_cases k <;> norm_num [show σ 1 0 = 0 by decide, show σ 1 18 = 39 by decide,
    show σ 1 36 = 91 by decide, show σ 1 54 = 120 by decide,
    show σ 1 72 = 195 by decide, show σ 1 90 = 234 by decide] at e <;> omega

theorem orderedDichotomy {m n : ℕ} (h : IsBetrothed m n) (he : Even m ↔ Even n)
    (hlt : m < n) :
    (∃ x y : ℕ, m = x^2 ∧ n = y^2) ∨
    (18 ∣ m ∧ ∃ v : ℕ, Odd v ∧ n = 2*v^2 ∧ ¬3 ∣ v) := by
  have gap : m+1 < n := by simp only [Nat.even_iff] at he; omega
  obtain ⟨⟨a,u,hu,hm⟩,⟨b,v,hv,hn⟩⟩ := pairShape h he
  by_cases ho : Odd a ∨ Odd b
  · right
    have hb0 : 0 < b := by
      by_contra! hb
      have hz : b = 0 := by omega
      have ha := ho.resolve_right (by rw [hz]; decide)
      have ha0 : a ≠ 0 := by intro hz'; rw [hz'] at ha; contradiction
      have em : Even m := by
        rw [hm]; exact (even_two.pow_of_ne_zero ha0).mul_right _
      have en := he.mp em
      rw [hn, hz, pow_zero, one_mul] at en
      exact (Nat.not_even_iff_odd.mpr hv.pow) en
    obtain ⟨hb, hu3⟩ := modThreeObstruction h hu hv hm hn gap hb0 ho
    have em : Even m := he.mpr (by
      rw [hn]; exact (even_two.pow_of_ne_zero hb0.ne').mul_right _)
    have hm9 : 9 ∣ m := by
      rw [hm]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu3 2) _
    have hm18 : 18 ∣ m := by rw [Nat.even_iff] at em; omega
    have hb1 : b = 1 := by
      by_contra hne
      rw [Nat.odd_iff] at hb
      have hn8 : 8 ∣ n := by
        rw [hn]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 3 ≤ b by omega)) _
      exact incompatibleDivisors h hm18 hn8
    refine ⟨hm18,v,hv,by rw [hn,hb1,pow_one],?_⟩
    intro hd
    rw [hn] at h gap
    have hx := largeOddFactor h gap hv (by decide : 1 < 3) hd
    rw [hb1] at hx
    omega
  · left
    push Not at ho
    obtain ⟨i,rfl⟩ := Nat.not_odd_iff_even.mp ho.1
    obtain ⟨j,rfl⟩ := Nat.not_odd_iff_even.mp ho.2
    exact ⟨2^i*u,2^j*v,by rw [hm,pow_add]; ring,by rw [hn,pow_add]; ring⟩

theorem squareAvoidsThree {m n x y : ℕ} (h : IsBetrothed m n)
    (hm : m = x^2) (hn : n = y^2) (he : Even m ↔ Even n)
    (em : Even m) : ¬ 3 ∣ m := by
  intro hd
  have four (c t : ℕ) (e : Even c) (s : c = t^2) : 4 ∣ c := by
    rw [s] at e ⊢
    have ht : 2 ∣ t := Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp e)
    exact pow_dvd_pow_of_dvd ht 2
  have nine : 9 ∣ m := by
    rw [hm] at hd ⊢
    exact pow_dvd_pow_of_dvd (Nat.prime_three.dvd_of_dvd_pow hd) 2
  have fm := four _ _ em hm
  have sm : 36 ∣ m := by omega
  have fnn := four _ _ (he.mp em) hn
  have hm0 : 0 < m := sigma_pos_iff.mp (by rw [h.left]; omega : 0 < σ 1 m)
  have hn0 : 0 < n := sigma_pos_iff.mp (by rw [h.right]; omega : 0 < σ 1 n)
  have l := sigma_ratio hm0 sm
  have r := sigma_ratio hn0 fnn
  rw [h.left, show σ 1 36 = 91 by decide] at l
  rw [h.right, show σ 1 4 = 7 by decide] at r
  omega

theorem flip {m n : ℕ} (h : IsBetrothed m n) : IsBetrothed n m := by
  exact ⟨by rw [h.right, add_comm m], by rw [h.left, add_comm m]⟩

theorem sigSucc {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p^(k+1)) = p * σ 1 (p^k) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
      Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

theorem noPrimePower {p n : ℕ} (hp : p.Prime) (e : ℕ)
    (h : IsBetrothed n (p^e)) (he : Even n ↔ Even (p^e)) : False := by
  have h0 : 0 < n := sigma_pos_iff.mp (by rw [h.left]; omega : 0 < σ 1 n)
  have hh := h.right
  match e with
  | 0 => simp at hh
  | 1 => rw [sigma_one_apply_prime_pow hp] at hh; simp [Finset.sum_range_succ] at hh; omega
  | k+2 =>
    rw [sigSucc hp, sigSucc hp, pow_succ, pow_succ] at hh
    have eq : p * (p * σ 1 (p^k)) + p = n + p^2 * p^k := by nlinarith
    have hd : p ∣ n := by
      apply (Nat.dvd_add_iff_left (show p ∣ p^2*p^k from
        dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)).mpr
      rw [←eq]
      exact dvd_add (dvd_mul_right _ _) (dvd_refl _)
    have hs : p^2 ∣ n := by
      by_cases h2 : p = 2
      · subst p
        have lt : n < 2^(k+2) := by
          have ht := sigTwo (k+2)
          rw [h.right] at ht
          omega
        rcases orderedDichotomy h he lt with ⟨x,y,hx,_⟩ | ⟨_,v,hv,hv2,_⟩
        · rw [hx] at hd ⊢
          exact pow_dvd_pow_of_dvd (Nat.prime_two.dvd_of_dvd_pow hd) 2
        · have h4 : 4 ∣ 2^(k+2) := pow_dvd_pow 2 (by omega : 2 ≤ k+2)
          rw [hv2] at h4
          have := Nat.odd_iff.mp (hv.pow (n:=2))
          omega
      · obtain ⟨a,u,_,hu⟩ := (pairShape h he).1
        rw [hu] at hd ⊢
        have hu' : p ∣ u := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left
          (fun z => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow z))))
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu' 2) _
    have hp2 : p^2 ∣ p := by
      apply (Nat.dvd_add_iff_right (show p^2 ∣ p*(p*σ 1 (p^k)) by
        rw [←mul_assoc, ←sq]; exact dvd_mul_right _ _)).mpr
      rw [eq]
      exact dvd_add hs (dvd_mul_right _ _)
    have := Nat.le_of_dvd hp.pos hp2
    nlinarith [hp.two_le]

def CompositeSupport (m : ℕ) : Prop :=
  ∀ p e : ℕ, p.Prime → m ≠ p^e

def SquareBranch : Prop :=
  ∃ x y : ℕ, x^2 < y^2 ∧ IsBetrothed (x^2) (y^2) ∧
    (Even (x^2) ↔ Even (y^2)) ∧
    (Even (x^2) → (¬3 ∣ x^2) ∧ (¬3 ∣ y^2)) ∧
    CompositeSupport (x^2) ∧ CompositeSupport (y^2)

def ExceptionalBranch : Prop :=
  ∃ m v : ℕ, 18 ∣ m ∧ Odd v ∧ (¬3 ∣ v) ∧
    m < 2*v^2 ∧ IsBetrothed m (2*v^2) ∧
    CompositeSupport m ∧ CompositeSupport (2*v^2)

theorem orderedBranches {m n : ℕ} (h : IsBetrothed m n) (he : Even m ↔ Even n)
    (hlt : m < n) : SquareBranch ∨ ExceptionalBranch := by
  have sn : CompositeSupport n := by
    intro p e hp eq
    subst n
    exact noPrimePower hp e h he
  have sm : CompositeSupport m := by
    intro p e hp eq
    subst m
    exact noPrimePower hp e (flip h) he.symm
  rcases orderedDichotomy h he hlt with ⟨x,y,rfl,rfl⟩ | ⟨hd,v,hv,rfl,h3⟩
  · exact Or.inl ⟨x,y,hlt,h,he,fun ex =>
      ⟨squareAvoidsThree h rfl rfl he ex,
       squareAvoidsThree (flip h) rfl rfl he.symm (he.mp ex)⟩, sm,sn⟩
  · exact Or.inr ⟨m,v,hd,hv,h3,hlt,h,sm,sn⟩

theorem exactReduction :
    (∃ m n : ℕ, m ≠ n ∧ IsBetrothed m n ∧ (Even m ↔ Even n)) ↔
    SquareBranch ∨ ExceptionalBranch := by
  constructor
  · rintro ⟨m,n,hne,h,he⟩
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact orderedBranches h he hl
    · exact orderedBranches (flip h) he.symm hl
  · rintro (⟨x,y,hl,h,he,_⟩ | ⟨m,v,hd,_,_,hl,h,_⟩)
    · exact ⟨_,_,hl.ne,h,he⟩
    · exact ⟨_,_,hl.ne,h,by simp only [Nat.even_iff]; omega⟩


/-- Prime powers with base 1 modulo k have divisor sum equal to the
number of divisors modulo k. -/
theorem localSum {p k : ℕ} (hp : p.Prime) (hc : p ≡ 1 [MOD k]) (e : ℕ) :
    σ 1 (p^e) ≡ e+1 [MOD k] := by
  induction e with
  | zero => simp; exact Nat.ModEq.refl _
  | succ e ih =>
    rw [sigSucc hp]
    simpa only [one_mul] using (hc.mul ih).add (Nat.ModEq.refl 1)

theorem localProduct {p r k : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hc : p ≡ 1 [MOD k]) (hd : r ≡ 1 [MOD k]) :
    p^2*r^(2*k) ≡ 1 [MOD k] ∧ σ 1 (p^2*r^(2*k)) ≡ 3 [MOD k] := by
  constructor
  · simpa using (hc.pow 2).mul (hd.pow (2*k))
  · rw [isMultiplicative_sigma.map_mul_of_coprime
      ((((Nat.coprime_primes hp hr).mpr hne).pow_left 2).pow_right (2*k))]
    have hz : 2*k ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    have ho := (localSum hr hd (2*k)).trans (hz.add (Nat.ModEq.refl 1))
    simpa using (localSum hp hc 2).mul ho

theorem twoFactors {p r k : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hk : k ≠ 0) : CompositeSupport (p^2 * r^(2*k)) := by
  intro q e hq he
  have dp : p ∣ q^e := he ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _
  have dr : r ∣ q^e := he ▸ dvd_mul_of_dvd_right (dvd_pow_self r (by omega : 2*k ≠ 0)) _
  exact hne (((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow dp)).trans
    ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow dr)).symm)

/-- Any fixed modulus admits arbitrarily large spurious solutions,
even with odd squares having at least two distinct prime factors. -/
theorem localFalsePositives (k bound : ℕ) (hk : k ≠ 0) :
    ∃ m n : ℕ, bound < m ∧ m < n ∧ Odd m ∧ Odd n ∧
      (∃ x y : ℕ, m=x^2 ∧ n=y^2) ∧ CompositeSupport m ∧ CompositeSupport n ∧
      σ 1 m ≡ m+n+1 [MOD k] ∧ σ 1 n ≡ m+n+1 [MOD k] ∧ ¬IsBetrothed m n := by
  obtain ⟨r,hr,br,cr⟩ := Nat.exists_prime_gt_modEq_one (bound+2) hk
  obtain ⟨p,hp,rp,cp⟩ := Nat.exists_prime_gt_modEq_one r hk
  obtain ⟨q,hq,pq,cq⟩ := Nat.exists_prime_gt_modEq_one p hk
  have qr : q ≠ r := by omega
  have hpr := (Nat.coprime_primes hp hr).mpr rp.ne'
  have hqr := (Nat.coprime_primes hq hr).mpr qr
  have fr := hr.odd_of_ne_two (by omega)
  have fp := hp.odd_of_ne_two (by omega)
  have fq := hq.odd_of_ne_two (by omega)
  have pos : 0 < r^(2*k) := Nat.pow_pos hr.pos
  have lower := Nat.le_self_pow (by decide : 2 ≠ 0) p
  have lm : bound < p^2*r^(2*k) := by nlinarith
  have lsq : p^2 < q^2 := by nlinarith
  have lt := Nat.mul_lt_mul_of_pos_right lsq pos
  obtain ⟨fm,sm⟩ := localProduct hp hr rp.ne' cp cr
  obtain ⟨fnn,sn⟩ := localProduct hq hr qr cq cr
  have hs := (fm.add fnn).add (Nat.ModEq.refl 1)
  refine ⟨_,_,lm,lt,fp.pow.mul fr.pow,fq.pow.mul fr.pow,
    ⟨p*r^k,q*r^k,?_,?_⟩, twoFactors hp hr rp.ne' hk,twoFactors hq hr qr hk,
    sm.trans hs.symm,sn.trans hs.symm,?_⟩
  · rw [mul_comm 2 k, pow_mul, mul_pow]
  · rw [mul_comm 2 k, pow_mul, mul_pow]
  intro h
  have e := h.left.trans h.right.symm
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hpr.pow_left 2).pow_right (2*k)),
      isMultiplicative_sigma.map_mul_of_coprime ((hqr.pow_left 2).pow_right (2*k))] at e
  have eq := Nat.eq_of_mul_eq_mul_right (sigma_pos_iff.mpr pos) e
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq] at eq
  simp [Finset.sum_range_succ] at eq
  nlinarith

#print axioms localFalsePositives
#print axioms pairShape
#print axioms largeOddFactor
#print axioms orderedDichotomy
#print axioms noPrimePower
#print axioms exactReduction
end BetrothedNumbers
