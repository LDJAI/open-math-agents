module

public import FormalConjectures.ErdosProblems.«389»
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Finite prime tests for the consecutive block products of Erdős and Straus. -/

public section

namespace LDJAI.Erdos389

/-- At a prime endpoint the second block misses the next multiple of the prime. -/
theorem prime_endpoint {n k p : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (h : n+k = p+1) (hp : p.Prime) :
    ¬ (∏ i ∈ Finset.range k, (n+i)) ∣ ∏ i ∈ Finset.range k, (n+k+i) := by
  intro hab
  have hx := Finset.dvd_prod_of_mem (fun i => n+i)
    (Finset.mem_range.mpr (show k-1 < k by omega))
  have hlast : n+(k-1) = p := by omega
  rw [hlast] at hx
  obtain ⟨i, hi, hi'⟩ := (hp.prime.dvd_finsetProd_iff _).mp (hx.trans hab)
  have hil := Finset.mem_range.mp hi
  obtain ⟨t,ht⟩ := hi'
  have h1 : 1 < t := by
    by_contra! hh
    have := Nat.mul_le_mul_left p hh
    omega
  have := Nat.mul_le_mul_left p (show 2 ≤ t by omega)
  omega

private theorem descending_mod {p : ℕ} {L : ℤ} (hp : (p : ℤ) ≡ -1 [ZMOD L])
    (m : ℕ) (hm : m ≤ p) :
    (p.descFactorial m : ℤ) ≡ (-1 : ℤ)^m * m.factorial [ZMOD L] := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := (hp.sub (Int.ModEq.refl (m : ℤ))).mul (ih (by omega))
    rw [Nat.descFactorial_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega : m ≤ p), pow_succ, Nat.cast_mul, Nat.cast_succ]
    convert h using 1
    ring

private theorem choose_unit {p m M : ℕ} (hm : m ≤ p)
    (h : (p : ℤ) ≡ -1 [ZMOD (↑(m.factorial * M) : ℤ)]) :
    (p.choose m).Coprime M := by
  have c := descending_mod h m hm
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul,
    mul_comm ((-1 : ℤ)^m)] at c
  have hmod := Int.ModEq.mul_left_cancel' (by positivity : (m.factorial : ℤ) ≠ 0) c
  have heq := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
  apply (ZMod.isUnit_iff_coprime _ _).mp
  have hu : IsUnit (((p.choose m : ℕ) : ℤ) : ZMod M) := by
    rw [heq]
    simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using
      (isUnit_neg_one.pow m : IsUnit ((-1 : ZMod M)^m))
  simpa using hu

/-- The binomial coefficient obtained by removing k! from the second block
is a multiple of M whenever n*M divides the boundary between the blocks. -/
theorem right_binomial_multiple {n k M : ℕ} (hn : 0 < n)
    (h : n*M ∣ n+k) : M ∣ (n+k+k-1).choose k := by
  let N := n+k+k-1
  let c := N.choose k
  have he : N+1-k = n+k := by dsimp [N]; omega
  have hrow := Nat.choose_mul_succ_eq N k
  rw [he] at hrow
  have hfirst : n+k ∣ c*(N+1) := ⟨(N+1).choose k, by simpa [c,mul_comm] using hrow⟩
  have hsum : n+k ∣ c*(N+1) + c*n := by
    rw [← Nat.mul_add]
    have e : N+1+n = (n+k)*2 := by dsimp [N]; omega
    rw [e]
    exact ⟨c*2, by ring⟩
  have hsecond : n+k ∣ c*n := (Nat.dvd_add_iff_right hfirst).mpr hsum
  apply Nat.dvd_of_mul_dvd_mul_left hn
  simpa [c,N,mul_comm] using h.trans hsecond

/-- An entire arithmetic progression of widths has arbitrary prescribed
local divisibility surplus, witnessed by the normalized first block. -/
theorem surplus_on_progression {n k M : ℕ} (hn : 0 < n)
    (hdiv : (n-1).factorial*(n*M) ∣ n+k) :
    ∃ d : ℕ, d.Coprime M ∧ M * (∏ i ∈ Finset.range k, (n+i)) ∣
      d * ∏ i ∈ Finset.range k, (n+k+i) := by
  let m := n-1
  let p := n+k-1
  have hnk : n+k = p+1 := by dsimp [p]; omega
  have hm : m ≤ p := by dsimp [m,p]; omega
  have h0 : ((n+k : ℕ) : ℤ) ≡ 0 [ZMOD (↑(m.factorial*(n*M)) : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hdiv)
  have he : (p : ℤ) ≡ -1 [ZMOD (↑(m.factorial*(n*M)) : ℤ)] := by
    rw [hnk] at h0
    simpa using h0.sub (Int.ModEq.refl (1 : ℤ))
  have hu := choose_unit hm he
  obtain ⟨b,hb⟩ := right_binomial_multiple hn ((dvd_mul_left (n*M) m.factorial).trans hdiv)
  refine ⟨p.choose m,hu.of_dvd_right (dvd_mul_left M n),b,?_⟩
  rw [← Nat.ascFactorial_eq_prod_range, ← Nat.ascFactorial_eq_prod_range,
    Nat.ascFactorial_eq_factorial_mul_choose', Nat.ascFactorial_eq_factorial_mul_choose',
    show n+k-1 = p from rfl, Nat.choose_symm_of_eq_add (show p = k + m by dsimp [p,m]; omega), hb]
  ring

/-- For every finite prime test, even demanding extra copies of all its
primes in the second block fails to certify true divisibility. -/
theorem arbitrarily_large_local_surplus {n : ℕ} (hn : 2 ≤ n) (T M : ℕ) (hM : 0 < M) :
    ∃ k > T, (¬ (∏ i ∈ Finset.range k, (n+i)) ∣ ∏ i ∈ Finset.range k, (n+k+i)) ∧
      ∃ d : ℕ, d.Coprime M ∧ M * (∏ i ∈ Finset.range k, (n+i)) ∣
        d * ∏ i ∈ Finset.range k, (n+k+i) := by
  let m := n-1
  have hn' : n = m+1 := by dsimp [m]; omega
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq (T+n)
    (q := m.factorial*(n*M)) (a := -1) (by positivity) ⟨-1, 0, by ring⟩
  let k := p-m
  have hk : k > T := by dsimp [k]; omega
  have hnk : n+k = p+1 := by dsimp [k]; omega
  have hmod : ((p+1 : ℕ) : ℤ) ≡ 0 [ZMOD (↑(m.factorial*(n*M)) : ℤ)] := by
    simpa using he.add (Int.ModEq.refl (1 : ℤ))
  have hdiv : m.factorial*(n*M) ∣ p+1 := by exact_mod_cast (Int.modEq_zero_iff_dvd.mp hmod)
  exact ⟨k,hk,prime_endpoint hn (by omega) hnk hpr,
    surplus_on_progression (by omega : 0 < n) (hnk ▸ hdiv)⟩

#print axioms surplus_on_progression
#print axioms right_binomial_multiple
#print axioms arbitrarily_large_local_surplus

#print axioms prime_endpoint
end LDJAI.Erdos389
