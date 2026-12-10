import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A353794: a(n) = A353791(sigma(A003961(n))), where A353791(n) = A003958(n) * A064989(n)

Source: https://oeis.org/A353794
Credit: @grokbotmath

Conjecture (comment in A353794): "It is conjectured that a(n) is not a multiple of A353793(n) on
any other n except on n=1."

Definitions, as given in the OEIS entries (offset 1):
* `A003961(n)`: fully multiplicative, every prime `p` replaced by the next prime
  (`p^e ↦ q^e`, `q` the least prime larger than `p`).
* `A003958(n)`: multiplicative with `a(p^e) = (p-1)^e`.
* `A064989(n)`: multiplicative with `a(2^e) = 1` and `a(p^e) = q^e` for odd primes `p`, where
  `q` is the largest prime less than `p`.
* `A353791(n) = A003958(n) * A064989(n)`.
* `A353794(n) = A353791(sigma(A003961(n)))`, `sigma` the sum of divisors.
* `A353793(n)`: multiplicative with `a(p^e) = ((q-1)*p)^e`, `q` the least prime larger than `p`.

A multiplicative function given on prime powers is written as the product over the prime factors
`p` of `n` of its value at `p ^ (p-adic valuation of n)`.
-/

namespace OMA.S_oeis_a353794

/-- The least prime larger than `p` (A151800). -/
def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

/-- The largest prime less than `p` (used for odd primes `p`, where it exists). -/
def prevPrime (p : ℕ) : ℕ := Nat.findGreatest Nat.Prime (p - 1)

/-- A003961: replace every prime `p` in the factorization of `n` by the next prime. -/
def A003961 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, nextPrime p ^ padicValNat p n

/-- A003958: multiplicative with `a(p^e) = (p-1)^e`. -/
def A003958 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p - 1) ^ padicValNat p n

/-- A064989: multiplicative with `a(2^e) = 1` and `a(p^e) = prevprime(p)^e` for odd primes `p`. -/
def A064989 (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (if p = 2 then 1 else prevPrime p) ^ padicValNat p n

/-- A353791(n) = A003958(n) * A064989(n). -/
def A353791 (n : ℕ) : ℕ := A003958 n * A064989 n

/-- A353794(n) = A353791(sigma(A003961(n))). -/
def A353794 (n : ℕ) : ℕ := A353791 (∑ d ∈ (A003961 n).divisors, d)

/-- A353793: multiplicative with `a(p^e) = ((q-1)*p)^e`, `q` the least prime larger than `p`. -/
def A353793 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, ((nextPrime p - 1) * p) ^ padicValNat p n

open Finset
private def liftP (f : ℕ → ℕ) (n : ℕ) : ℕ := n.factorization.prod fun p e => f p ^ e

private theorem lift_eq (f : ℕ → ℕ) (n : ℕ) :
    liftP f n = ∏ p ∈ n.primeFactors, f p ^ padicValNat p n := by
  rw [liftP, Nat.prod_factorization_eq_prod_primeFactors]
  exact Finset.prod_congr rfl fun p hp => by rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]

private theorem lift_mul (f : ℕ → ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    liftP f (a*b) = liftP f a * liftP f b := by
  unfold liftP
  rw [Nat.factorization_mul ha hb]
  apply Finsupp.prod_add_index' <;> simp [pow_add]

private theorem lift_prime (f : ℕ → ℕ) {p : ℕ} (hp : p.Prime) :
    liftP f p = f p := by simp [liftP, hp.factorization]

private def g (p : ℕ) := (p-1) * (if p = 2 then 1 else prevPrime p)
private theorem A_eq (n : ℕ) : A353791 n = liftP g n := by
  simp only [A353791,A003958,A064989,lift_eq,g,mul_pow,Finset.prod_mul_distrib]

private theorem g_le (p : ℕ) : g p ≤ p^2 := by
  have h : prevPrime p ≤ p-1 := Nat.findGreatest_le _
  unfold g
  by_cases h2 : p = 2
  · simp [h2]
  · simp only [if_neg h2]; exact (Nat.mul_le_mul (Nat.sub_le p 1) (h.trans (Nat.sub_le p 1))).trans_eq (sq p).symm

private theorem A_le_sq {n : ℕ} (hn : n ≠ 0) : A353791 n ≤ n^2 := by
  rw [A_eq,lift_eq]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (p^2)^padicValNat p n := by
      exact Finset.prod_le_prod' fun p _ => Nat.pow_le_pow_left (g_le p) _
    _ = (∏ p ∈ n.primeFactors, p^padicValNat p n)^2 := by
      rw [← Finset.prod_pow]; apply Finset.prod_congr rfl; intro p _; rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ = n^2 := by
      rw [← lift_eq]
      exact congrArg (· ^ 2) (Nat.prod_factorization_pow_eq_self hn)

private theorem A_double {n : ℕ} (hn : n ≠ 0) : A353791 (2*n) = A353791 n := by
  rw [A_eq,A_eq,lift_mul _ (by decide) hn,lift_prime _ Nat.prime_two]
  simp [g]

private theorem next_prime_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p+1))

private theorem next_le {p : ℕ} (hp : p.Prime) : nextPrime p ≤ 2*p := by
  obtain ⟨q,hprime,hpq,hq⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  exact (Nat.find_min' _ (show p+1 ≤ q ∧ q.Prime from ⟨hpq,hprime⟩)).trans hq

theorem prime_strict {p : ℕ} (hp : p.Prime) : A353794 p < A353793 p := by
  have hq := next_prime_spec p
  have hn := next_le hp
  have ho := hq.2.odd_of_ne_two (by have := hp.two_le; omega)
  obtain ⟨k,hk⟩ := ho
  have hkp : k+1 ≤ p := by omega
  have hpq : p ≤ nextPrime p-1 := by omega
  have hs : 1+nextPrime p = 2*(k+1) := by omega
  have hnext : A003961 p = nextPrime p := (lift_eq _ _).symm.trans (lift_prime _ hp)
  have hden : A353793 p = (nextPrime p - 1)*p :=
    (lift_eq _ _).symm.trans (lift_prime _ hp)
  rw [hden,A353794,hnext,hq.2.divisors]
  rw [Finset.sum_pair hq.2.ne_one.symm]
  rw [hs,A_double (by omega)]
  have hb := A_le_sq (n:=k+1) (by omega)
  by_cases h : p = 2
  · subst p
    have : nextPrime 2 = 3 := by omega
    have hk1 : k=1 := by omega
    subst k
    rw [this]
    norm_num [A_eq,lift_prime _ Nat.prime_two,g]
  · have hpodd := hp.odd_of_ne_two h
    obtain ⟨j,hj⟩ := hpodd
    have hpq' : p < nextPrime p-1 := by omega
    nlinarith [Nat.mul_le_mul hkp hkp, Nat.mul_lt_mul_of_pos_right hpq' hp.pos]
private theorem shift_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A003961 (a*b) = A003961 a * A003961 b := by
  simpa [lift_eq, A003961] using lift_mul nextPrime ha hb

private theorem shift_prime {p : ℕ} (hp : p.Prime) : A003961 p = nextPrime p :=
  (lift_eq _ _).symm.trans (lift_prime _ hp)

private theorem prev_next {p : ℕ} (hp : p.Prime) : prevPrime (nextPrime p) = p := by
  have h := next_prime_spec p
  have hl : p ≤ prevPrime (nextPrime p) := Nat.le_findGreatest (by omega) hp
  have hb : prevPrime (nextPrime p) ≤ nextPrime p-1 := Nat.findGreatest_le _
  have hpr : (prevPrime (nextPrime p)).Prime := Nat.findGreatest_spec (by omega : p ≤ nextPrime p-1) hp
  by_contra! hh
  have hh' : p+1 ≤ prevPrime (nextPrime p) := by omega
  have h' : nextPrime p ≤ prevPrime (nextPrime p) := Nat.find_min' _ ⟨hh',hpr⟩
  omega

private theorem next_prev {p : ℕ} (hp : p.Prime) (hgt : 2 < p) : nextPrime (prevPrime p) = p := by
  have hb : prevPrime p ≤ p-1 := Nat.findGreatest_le _
  have hl : nextPrime (prevPrime p) ≤ p := Nat.find_min' _ ⟨by omega,hp⟩
  have hs := next_prime_spec (prevPrime p)
  by_contra! hne
  exact Nat.findGreatest_is_greatest hs.1 (by omega : nextPrime (prevPrime p) ≤ p-1) hs.2

private theorem shift_pos (n : ℕ) : 0 < A003961 n := by
  exact Finset.prod_pos fun p _ => pow_pos (by have := (next_prime_spec p).1; omega) _

theorem shifted_equality (n : ℕ) : A353791 (A003961 n) = A353793 n := by
  induction n using induction_on_primes with
  | zero => simp [A003961, A353791, A003958, A064989, A353793]
  | one => simp [A003961, A353791, A003958, A064989, A353793]
  | prime_mul p n hp ih =>
    by_cases hn : n = 0
    · simp [hn, A003961, A353791, A003958, A064989, A353793]
    have hq := next_prime_spec p
    have hgt : nextPrime p ≠ 2 := by have := hp.two_le; omega
    have hL : A353791 (A003961 p) = (nextPrime p-1)*p := by
      rw [shift_prime hp,A_eq,lift_prime _ hq.2]; simp [g,hgt,prev_next hp]
    rw [shift_mul hp.ne_zero hn,A_eq,lift_mul _ (shift_pos _).ne' (shift_pos _).ne',← A_eq,← A_eq,hL,ih]
    unfold A353793
    simp only [← lift_eq]
    rw [lift_mul _ hp.ne_zero hn,lift_prime _ hp]

theorem odd_shift_preimage (m : ℕ) (hm : Odd m) : ∃ n, 0 < n ∧ A003961 n = m := by
  induction m using induction_on_primes with
  | zero => simp at hm
  | one => exact ⟨1,by decide,by simp [A003961]⟩
  | prime_mul p m hp ih =>
    obtain ⟨hpo,hmo⟩ := Nat.odd_mul.mp hm
    have hgt : 2 < p := by
      obtain ⟨j,hj⟩ := hpo
      have := hp.two_le; omega
    have hprev : (prevPrime p).Prime := Nat.findGreatest_spec (by omega : 2 ≤ p-1) Nat.prime_two
    obtain ⟨v,hv,he⟩ := ih hmo
    refine ⟨prevPrime p*v,Nat.mul_pos hprev.pos hv,?_⟩
    rw [shift_mul hprev.ne_zero hv.ne',shift_prime hprev,next_prev hp hgt,he]

/-- An odd perfect number would refute the original divisibility conjecture. -/
theorem odd_perfect_counterexample {m : ℕ} (hodd : Odd m) (hperfect : Nat.Perfect m) :
    ∃ n : ℕ, 1 < n ∧ A353793 n = A353794 n := by
  have hm : 0 < m := hperfect.2
  obtain ⟨n,hn,hshift⟩ := odd_shift_preimage m hodd
  have hsum := (Nat.perfect_iff_sum_divisors_eq_two_mul hm).mp hperfect
  have hne : n ≠ 1 := by
    rintro rfl
    have : m=1 := by simpa [A003961] using hshift.symm
    rw [this] at hperfect
    norm_num [Nat.Perfect] at hperfect
  refine ⟨n,by omega,?_⟩
  rw [← shifted_equality,A353794,hshift,hsum,A_double hm.ne']

private theorem sum_shift_prod (s : Finset ℕ) (pr : ∀ p ∈ s, Nat.Prime p) :
    ∑ d ∈ (∏ p ∈ s, nextPrime p).divisors, d = ∏ p ∈ s, (1+nextPrime p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := pr p (by simp)
    have hs : ∀ r ∈ s, Nat.Prime r := fun r hr => pr r (Finset.mem_insert_of_mem hr)
    have hc : Nat.Coprime (nextPrime p) (∏ r ∈ s,nextPrime r) := by
      apply Nat.Coprime.prod_right
      intro r hr
      apply (Nat.coprime_primes (next_prime_spec p).2 (next_prime_spec r).2).mpr
      intro he
      have he' := congrArg prevPrime he
      rw [prev_next hp,prev_next (hs r hr)] at he'
      exact hps (he' ▸ hr)
    rw [Finset.prod_insert hps,Finset.prod_insert hps,hc.sum_divisors_mul,ih hs,
      (next_prime_spec p).2.divisors,Finset.sum_pair (next_prime_spec p).2.ne_one.symm]

private theorem map_positive_product {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ p ∈ s, 0 < f p) :
    A353791 (∏ p ∈ s,f p) = ∏ p ∈ s,A353791 (f p) := by
  induction s using Finset.induction_on with
  | empty => simp [A353791,A003958,A064989]
  | @insert p s hps ih =>
    have hs : ∀ r ∈ s, 0 < f r := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hps,Finset.prod_insert hps,A_eq,lift_mul _ (hf p (by simp)).ne'
      (Finset.prod_pos hs).ne',← A_eq,← A_eq,ih hs]

private theorem val_one {n p : ℕ} (hs : Squarefree n) (hp : p ∈ n.primeFactors) :
    padicValNat p n = 1 := by
  rw [← Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]
  exact Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)

private theorem A_positive (n : ℕ) : 0 < A353791 n := by
  rw [A_eq,lift_eq]
  apply Finset.prod_pos; intro p hp
  have h := (Nat.prime_of_mem_primeFactors hp).two_le
  have hgp : 0 < g p := by
    unfold g; apply Nat.mul_pos (by omega)
    split
    · decide
    · have : 2 ≤ prevPrime p := Nat.le_findGreatest (by omega) Nat.prime_two
      omega
  exact pow_pos hgp _

/-- Strict size separation, valid simultaneously for all squarefree inputs greater than one. -/
theorem squarefree_strict {n : ℕ} (hs : Squarefree n) (hn : 1 < n) :
    A353794 n < A353793 n := by
  have canon (f : ℕ → ℕ) :
      (∏ p ∈ n.primeFactors, f p ^ padicValNat p n) = ∏ p ∈ n.primeFactors, f p :=
    Finset.prod_congr rfl fun p hp => by rw [val_one hs hp,pow_one]
  unfold A353794 A003961 A353793
  rw [canon,canon,sum_shift_prod _ (fun _ hp => Nat.prime_of_mem_primeFactors hp),
    map_positive_product (fun _ _ => by omega)]
  apply Finset.prod_lt_prod_of_nonempty
  · exact fun _ _ => A_positive _
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hx := prime_strict hpr
    rw [A353794,shift_prime hpr,(next_prime_spec p).2.divisors,
      Finset.sum_pair (next_prime_spec p).2.ne_one.symm] at hx
    have he : padicValNat p p = 1 := (Nat.factorization_def p hpr).symm.trans hpr.factorization_self
    simpa [A353793,hpr.primeFactors,he] using hx
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩

theorem squarefree_not_dvd {n : ℕ} (hs : Squarefree n) (hn : 1 < n) :
    ¬ A353793 n ∣ A353794 n := fun hd =>
  (squarefree_strict hs hn).not_ge (Nat.le_of_dvd (A_positive _) hd)

theorem conjecture_excludes_odd_perfect
    (hc : ∀ n : ℕ, 1 ≤ n → A353793 n ∣ A353794 n → n = 1) :
    ¬ ∃ m : ℕ, Odd m ∧ Nat.Perfect m := by
  rintro ⟨m,ho,hp⟩
  obtain ⟨n,hn,he⟩ := odd_perfect_counterexample ho hp
  have : n = 1 := hc n (by omega) (he ▸ dvd_refl _)
  omega

#print axioms squarefree_not_dvd
#print axioms odd_perfect_counterexample
#print axioms conjecture_excludes_odd_perfect
private theorem lift_prime_pow (f : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    liftP f (p^e) = f p ^ e := by
  induction e with
  | zero => simp [liftP]
  | succ e ih => rw [pow_succ,lift_mul _ (pow_ne_zero _ hp.ne_zero) hp.ne_zero,ih,lift_prime _ hp,pow_succ]

private theorem A003958_bounds {n : ℕ} (hn : n ≠ 0) : 0 < A003958 n ∧ A003958 n ≤ n := by
  constructor
  · apply Finset.prod_pos; intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    exact pow_pos (by omega) _
  · calc
      A003958 n ≤ ∏ p ∈ n.primeFactors, p ^ padicValNat p n :=
        Finset.prod_le_prod' fun p _ => Nat.pow_le_pow_left (Nat.sub_le p 1) _
      _ = n := (lift_eq _ _).symm.trans (Nat.prod_factorization_pow_eq_self hn)

private theorem prevfactor_odd {n : ℕ} (hn : ¬ 3 ∣ n) : Odd (A064989 n) := by
  apply Nat.coprime_two_left.mp
  apply Nat.Coprime.prod_right
  intro p hp
  apply Nat.Coprime.pow_right
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hgt := hpr.two_le
  have h3 : p ≠ 3 := fun he => hn (he ▸ Nat.dvd_of_mem_primeFactors hp)
  split
  · simp
  · have hle : 3 ≤ p-1 := by omega
    have hprev : (prevPrime p).Prime := Nat.findGreatest_spec hle Nat.prime_three
    have hbig : 3 ≤ prevPrime p := Nat.le_findGreatest hle Nat.prime_three
    exact Nat.coprime_two_left.mpr (hprev.odd_of_ne_two (by omega))

private def geom3 (e : ℕ) := ∑ i ∈ Finset.range (e+1), 3^i
private theorem geom3_step (e : ℕ) : geom3 (e+1) = 1+3*geom3 e := by
  unfold geom3
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp [pow_succ',Nat.add_comm]

private theorem geom3_lt_four (k : ℕ) : geom3 (k+2) < 4^(k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change geom3 ((k+2)+1) < 4^((k+2)+1)
    rw [geom3_step,pow_succ]; omega

/-- A separate valuation argument handles all positive powers of two. -/
theorem two_power_not_dvd {e : ℕ} (he : 0 < e) : ¬ A353793 (2^e) ∣ A353794 (2^e) := by
  have ht : nextPrime 2 = 3 := by
    have hlo := next_prime_spec 2
    have hle : nextPrime 2 ≤ 3 := Nat.find_min' _ (show 2+1 ≤ 3 ∧ Nat.Prime 3 from ⟨by decide,Nat.prime_three⟩)
    omega
  have hshift : A003961 (2^e) = 3^e := by
    rw [A003961,← lift_eq,lift_prime_pow _ Nat.prime_two,ht]
  have hden : A353793 (2^e) = 4^e := by
    rw [A353793,← lift_eq,lift_prime_pow _ Nat.prime_two,ht]
  have hsum : ∑ d ∈ (3^e : ℕ).divisors, d = geom3 e := by
    simpa [geom3] using (Nat.sum_divisors_prime_pow (f:=id) (k:=e) Nat.prime_three)
  rcases e with _ | _ | k
  · omega
  · simpa using squarefree_not_dvd Nat.prime_two.squarefree (by decide : 1 < 2)
  intro hd
  rw [hden,A353794,hshift,hsum,A353791] at hd
  have hgeo := geom3_step (k+1)
  have h3 : ¬ 3 ∣ geom3 (k+2) := by
    rw [show geom3 (k+2) = 1+3*geom3 (k+1) from hgeo]
    omega
  have hcop : Nat.Coprime (4^(k+2)) (A064989 (geom3 (k+2))) := by
    have h := (prevfactor_odd h3).coprime_two_left
    exact (show Nat.Coprime (2^2) _ from h.pow_left 2).pow_left _
  have hlow := Nat.le_of_dvd (A003958_bounds (by omega : geom3 (k+2) ≠ 0)).1 (hcop.dvd_of_dvd_mul_right hd)
  have hu := (A003958_bounds (by omega : geom3 (k+2) ≠ 0)).2
  have ht' := geom3_lt_four k
  omega

#print axioms two_power_not_dvd

private theorem gm_prime_mul {r a : ℕ} (hr : r.Prime) (ha : a ≠ 0) :
    A003958 (r*a) = (r-1)*A003958 a := by
  simp only [A003958,← lift_eq,lift_mul _ hr.ne_zero ha,lift_prime _ hr]

private theorem large_prime_factor {t r : ℕ} (ht : Odd t) (ht1 : 1 < t)
    (hr : r.Prime) (hd : t ∣ r-1) : 2*t < r := by
  have h2 : r ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (by decide : 0 < 2-1) hd
    omega
  obtain ⟨j,hj⟩ := hr.odd_of_ne_two h2
  have h2d : 2 ∣ r-1 := ⟨j,by omega⟩
  have hboth := ht.coprime_two_left.mul_dvd_of_dvd_of_dvd h2d hd
  have := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r-1) hboth
  omega

private theorem gm_factor {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : 0 < a) (hd : p ∣ A003958 a) :
    ∃ r, r.Prime ∧ r ∣ a ∧ p ∣ r-1 := by
  induction a using induction_on_primes with
  | zero => omega
  | one => simp [A003958,hp.not_dvd_one] at hd
  | prime_mul r a hr ih =>
    have hapos : 0 < a := Nat.pos_of_mul_pos_left ha
    rw [gm_prime_mul hr hapos.ne'] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨r,hr,dvd_mul_right _ _,h⟩
    · obtain ⟨z,hz,hza,hdiv⟩ := ih hapos h
      exact ⟨z,hz,hza.trans (dvd_mul_left _ _),hdiv⟩

private theorem gm_square_factor {p : ℕ} (hp : p.Prime) (hodd : Odd p) (a : ℕ) (ha : 0 < a)
    (hsize : a < (2*p+1)^2) (hd : p^2 ∣ A003958 a) :
    ∃ r, r.Prime ∧ r ∣ a ∧ p^2 ∣ r-1 := by
  induction a using induction_on_primes with
  | zero => omega
  | one =>
    have h := dvd_trans (show p ∣ p^2 by simp [pow_two]) hd
    simp [A003958,hp.not_dvd_one] at h
  | prime_mul r a hr ih =>
    have hapos : 0 < a := Nat.pos_of_mul_pos_left ha
    rw [gm_prime_mul hr hapos.ne'] at hd
    by_cases h : p ∣ r-1
    · by_cases h' : p ∣ A003958 a
      · obtain ⟨z,hz,hza,hz'⟩ := gm_factor hp a hapos h'
        have hrb := large_prime_factor hodd hp.one_lt hr h
        have hzb := large_prime_factor hodd hp.one_lt hz hz'
        have hab := Nat.le_of_dvd hapos hza
        have hb := Nat.mul_le_mul (show 2*p+1 ≤ r by omega) (show 2*p+1 ≤ a by omega)
        nlinarith
      · exact ⟨r,hr,dvd_mul_right _ _,((hp.coprime_iff_not_dvd.mpr h').pow_left 2).dvd_of_dvd_mul_right hd⟩
    · have hsmall : a < (2*p+1)^2 :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hr.pos) hsize
      obtain ⟨z,hz,hza,hz'⟩ := ih hapos hsmall
        (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left hd)
      exact ⟨z,hz,hza.trans (dvd_mul_left _ _),hz'⟩

private theorem coprime_backward_part {p s : ℕ} (hp : p.Prime) (hs : ¬ nextPrime p ∣ s) :
    p.Coprime (A064989 s) := by
  apply Nat.Coprime.prod_right; intro r hr
  apply Nat.Coprime.pow_right
  have hpr := Nat.prime_of_mem_primeFactors hr
  split
  · simp
  next h2 =>
    have hgt : 2 < r := by have := hpr.two_le; omega
    have hprev : (prevPrime r).Prime := Nat.findGreatest_spec (by omega : 2 ≤ r-1) Nat.prime_two
    apply (Nat.coprime_primes hp hprev).mpr
    intro he
    apply hs
    rw [he,next_prev hpr hgt]
    exact Nat.dvd_of_mem_primeFactors hr

/-- No square of a prime is a counterexample, including squares with output above the denominator. -/
theorem prime_square_not_dvd {p : ℕ} (hp : p.Prime) : ¬ A353793 (p^2) ∣ A353794 (p^2) := by
  by_cases h2 : p=2
  · subst p; exact two_power_not_dvd (by decide)
  let q := nextPrime p
  have hq : q.Prime := (next_prime_spec p).2
  have hqp : p < q := (next_prime_spec p).1
  have hpodd := hp.odd_of_ne_two h2
  have hqodd := hq.odd_of_ne_two (by have := hp.two_le; omega)
  have hqle : q < 2*p := by
    obtain ⟨v,hv⟩ := hqodd
    have hb : q ≤ 2*p := next_le hp
    omega
  let s := 1+q+q^2
  have hpos : 0<s := by dsimp [s]; omega
  have hsmall : s < (2*p+1)^2 := by
    have h := Nat.mul_le_mul (Nat.le_of_lt hqle) (Nat.le_of_lt hqle)
    dsimp [s]; nlinarith
  have hsum : ∑ d ∈ (q^2).divisors, d = s := by
    simpa [s,Finset.sum_range_succ] using (Nat.sum_divisors_prime_pow (f:=id) (k:=2) hq)
  have hshift : A003961 (p^2) = q^2 := by rw [A003961,← lift_eq,lift_prime_pow _ hp]
  have hden : A353793 (p^2) = ((q-1)*p)^2 := by rw [A353793,← lift_eq,lift_prime_pow _ hp]
  have hnot : ¬ q ∣ s := by
    have hx : s = 1+q*(1+q) := by dsimp [s]; ring
    rw [hx,Nat.dvd_add_left (dvd_mul_right _ _)]
    exact hq.not_dvd_one
  intro hd
  rw [hden,A353794,hshift,hsum,A353791] at hd
  have hd' := dvd_trans (show p^2 ∣ ((q-1)*p)^2 from pow_dvd_pow_of_dvd (dvd_mul_left _ _) _) hd
  have hgm := ((coprime_backward_part hp hnot).pow_left 2).dvd_of_dvd_mul_right hd'
  obtain ⟨r,hr,hrs,hp2⟩ := gm_square_factor hp hpodd s hpos hsmall hgm
  have hrl := large_prime_factor (hpodd.pow : Odd (p^2)) (by nlinarith [hp.two_le]) hr hp2
  have hso : Odd s := (odd_one.add_odd hqodd).add_odd (hqodd.pow : Odd (q^2))
  obtain ⟨v,hv⟩ := hrs
  have hvo : Odd v := (Nat.odd_mul.mp (hv ▸ hso)).2
  have hv1 : v=1 := by
    obtain ⟨j,hj⟩ := hvo
    by_contra h
    have hv3 : 3 ≤ v := by omega
    have hs3 := Nat.mul_le_mul (show 2*p^2+1 ≤ r by omega) hv3
    have hqq := Nat.mul_le_mul (Nat.le_of_lt hqle) (Nat.le_of_lt hqle)
    dsimp [s] at hv; nlinarith [hp.two_le]
  have hrs' : r=s := by simpa [hv1] using hv.symm
  have hsub : s-1=q*(q+1) := by dsimp [s]; rw [show 1+q+q^2=1+q*(q+1) by ring]; omega
  rw [hrs',hsub] at hp2
  have hc := ((Nat.coprime_primes hp hq).mpr (by omega)).pow_left 2
  have hq1 := Nat.le_of_dvd (by omega : 0<q+1) (hc.dvd_of_dvd_mul_left hp2)
  nlinarith [hp.two_le, show 3≤p by have := hp.two_le; omega]

#print axioms prime_square_not_dvd

private theorem odd_shift (n : ℕ) : Odd (A003961 n) := by
  apply Nat.coprime_two_left.mp
  apply Nat.Coprime.prod_right
  intro p hp
  apply Nat.Coprime.pow_right
  apply Nat.coprime_two_left.mpr
  have hx := (Nat.prime_of_mem_primeFactors hp).two_le
  have hy := next_prime_spec p
  exact hy.2.odd_of_ne_two (by omega)

private theorem shift_gt_one {n : ℕ} (hn : 1<n) : 1 < A003961 n := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  obtain ⟨v,hv⟩ := hd
  have hvp : 0 < v := by
    by_contra! h
    have hz : v=0 := by omega
    rw [hz,Nat.mul_zero] at hv
    omega
  rw [hv,shift_mul hp.ne_zero hvp.ne',shift_prime hp]
  have hq := (next_prime_spec p).1
  have h := Nat.le_mul_of_pos_right (nextPrime p) (shift_pos v)
  have := hp.two_le
  omega

/-- An equivalent unshifted question on all odd integers. -/
theorem odd_reformulation :
    (∀ n : ℕ, 1 ≤ n → A353793 n ∣ A353794 n → n = 1) ↔
    (∀ m : ℕ, Odd m → 1 < m → ¬ A353791 m ∣ A353791 (∑ d ∈ m.divisors,d)) := by
  constructor
  · intro H m hm hgt hd
    obtain ⟨n,hn,he⟩ := odd_shift_preimage m hm
    have hdin : A353793 n ∣ A353794 n := by rw [← shifted_equality,A353794,he]; exact hd
    have e := H n (by omega) hdin
    subst n
    simp [A003961] at he
    omega
  · intro H n hn hd
    by_contra! h
    have hgt : 1<n := by omega
    apply H _ (odd_shift n) (shift_gt_one hgt)
    simpa only [shifted_equality,A353794] using hd

/-- A realized abundancy ratio a/b can be tested after cancelling a common factor k. -/
theorem ratio_test {m k a b : ℕ} (hk : 0<k) (ha : 0<a) (hb : 0<b)
    (hm : m=b*k) (hs : (∑ d ∈ m.divisors,d)=a*k) :
    (A353791 m ∣ A353791 (∑ d ∈ m.divisors,d)) ↔ A353791 b ∣ A353791 a := by
  rw [hs,hm,A_eq (b*k),A_eq (a*k),lift_mul _ hb.ne' hk.ne',lift_mul _ ha.ne' hk.ne',
    ← A_eq,← A_eq,← A_eq]
  exact Nat.mul_dvd_mul_iff_right (A_positive k)

#print axioms odd_reformulation
#print axioms ratio_test
end OMA.S_oeis_a353794
