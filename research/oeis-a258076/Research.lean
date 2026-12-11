import OMAReductions.R_oeis_a258076_R1

/-! Results on A258076. We use the upstream reduction's proved lemmas only. -/
namespace LDJAI.A258076
open OMA.S_oeis_a258076 OMA.R_oeis_a258076_R1

variable {a : ℕ → ℕ} {p i j n : ℕ}

/-- An output above an unused prime must be a sharing step. -/
theorem high_share (h : IsA258076 a) (hp : p.Prime) (big : 2 < p)
    (miss : ∀ k ≤ i + 1, a k ≠ p) (high : p ≤ a (i+1)) :
    thueMorse i = thueMorse (i+1) := by
  have hi : 1 ≤ i := by
    by_contra! hh
    have : i = 0 := by omega
    rw [this, zero_add, h.2.1] at high
    omega
  by_contra ch
  have step := h.2.2 (i+1) (by omega)
  simp only [Nat.add_sub_cancel] at step
  have co : p.Coprime (a i) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    obtain ⟨k, hk, he⟩ := first_multiple h hp i d
    exact miss k (by omega) he
  have le := step.2 (show p ∈ _ from
    ⟨hp.pos, fun k hk => miss k (by omega), fun e => (ch e).elim, fun _ => co⟩)
  exact miss (i+1) le_rfl (le_antisymm le high)

/-- Two large outputs cannot be consecutive. -/
theorem small_predecessor (h : IsA258076 a) (hp : p.Prime) (big : 2 < p)
    (miss : ∀ k ≤ i + 1, a k ≠ p) (high : p ≤ a (i+1)) : a i < p := by
  cases i with
  | zero => rw [h.1]; omega
  | succ i =>
    by_contra! hi
    exact isolated_repeat i (high_share h hp big (fun k hk => miss k (by omega)) hi)
      (high_share h hp big miss high)

/-- Every later value smaller than a sharing output is coprime to its predecessor. -/
theorem exhausted (h : IsA258076 a) (pos : 1 ≤ i)
    (share : thueMorse i = thueMorse (i+1)) (later : i < j)
    (lt : a j < a (i+1)) : Nat.Coprime (a j) (a i) := by
  by_contra nc
  have step := h.2.2 (i+1) (by omega)
  simp only [Nat.add_sub_cancel] at step
  exact (not_le.mpr lt) (step.2 (show a j ∈ _ from
    ⟨positive_terms h j, fun k hk => earlier_ne h (by omega : k < j),
      fun _ => nc, fun e => (e share).elim⟩))

/-- Before p appears there are at most π(<p) large outputs, by charging each
to the least prime factor of the preceding value. -/
theorem large_count (h : IsA258076 a) (hp : p.Prime) (big : 2 < p)
    (miss : ∀ k ≤ n, a k ≠ p) :
    ((Finset.range n).filter (fun i => p ≤ a (i+1))).card ≤ p.primesBelow.card := by
  let S := (Finset.range n).filter (fun i => p ≤ a (i+1))
  have data {i : ℕ} (hi : i ∈ S) :
      1 ≤ i ∧ (a i).minFac.Prime ∧ a i < p ∧ thueMorse i = thueMorse (i+1) ∧ p ≤ a (i+1) := by
    obtain ⟨hin, high⟩ := Finset.mem_filter.mp hi
    have hin' := Finset.mem_range.mp hin
    have rest : ∀ k ≤ i+1, a k ≠ p := fun k hk => miss k (by omega)
    have pos : 1 ≤ i := by
      by_contra! hh
      have : i = 0 := by omega
      rw [this, zero_add, h.2.1] at high
      omega
    refine ⟨pos, Nat.minFac_prime ?_, small_predecessor h hp big rest high,
      high_share h hp big rest high, high⟩
    exact fun eq => earlier_ne h (by omega : 0 < i) (h.1.trans eq.symm)
  have apart {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (lt : i < j) :
      (a i).minFac ≠ (a j).minFac := by
    obtain ⟨pos, prime, _, share, high⟩ := data hi
    have co := exhausted h pos share lt (lt_of_lt_of_le (data hj).2.2.1 high)
    intro eq
    apply prime.coprime_iff_not_dvd.mp (co.symm.coprime_dvd_left (Nat.minFac_dvd _))
    rw [eq]
    exact Nat.minFac_dvd _
  apply Finset.card_le_card_of_injOn (fun i => (a i).minFac)
  · intro i hi
    exact Nat.mem_primesBelow.mpr ⟨lt_of_le_of_lt
      (Nat.le_of_dvd (positive_terms h i) (Nat.minFac_dvd _)) (data hi).2.2.1, (data hi).2.1⟩
  · intro i hi j hj eq
    exact le_antisymm (le_of_not_gt (fun lt => apart hj hi lt eq.symm))
      (le_of_not_gt (fun lt => apart hi hj lt eq))

/-- The index of any odd prime is bounded by the prime plus the number of
strictly smaller primes minus one. -/
theorem prime_deadline (h : IsA258076 a) (hp : p.Prime) (big : 2 < p)
    (eq : a j = p) : j + 1 ≤ p + p.primesBelow.card := by
  cases j with
  | zero => omega
  | succ n =>
    have miss : ∀ k ≤ n, a k ≠ p := fun k hk => by
      rw [← eq]
      exact earlier_ne h (by omega : k < n + 1)
    have hi := large_count h hp big miss
    have lo : ((Finset.range n).filter (fun i => ¬ p ≤ a (i+1))).card ≤
        (Finset.Ico 2 p).card := by
      apply Finset.card_le_card_of_injOn (fun i => a (i+1))
      · intro i hi'
        have low := (Finset.mem_filter.mp hi').2
        have ne := earlier_ne h (by omega : 0 < i+1)
        rw [h.1] at ne
        have := positive_terms h (i+1)
        change a (i+1) ∈ Finset.Ico 2 p
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i _ j _ he
        exact Nat.add_right_cancel (injective_terms h he)
    rw [Nat.card_Ico] at lo
    have tot := Finset.card_filter_add_card_filter_not (s := Finset.range n)
      (fun i => p ≤ a (i+1))
    rw [Finset.card_range] at tot
    omega

/-- A sufficient condition involving only prime positions. -/
def lateChangePrimes (a : ℕ → ℕ) : Prop :=
  ∀ B : ℕ, ∃ i ≥ B, (a i).Prime ∧ thueMorse i ≠ thueMorse (i+1)

theorem of_lateChangePrimes (hyp : ∀ a, IsA258076 a → lateChangePrimes a) :
    type_of% @OMA.S_oeis_a258076.main := by
  intro a h
  refine ⟨⟨injective_terms h, ?_⟩, fun _ _ ij pi pj => primes_in_order h ij pi pj⟩
  intro m hm
  by_contra! miss
  obtain ⟨N, rule⟩ := missing_switch h hm miss
  obtain ⟨K, bound⟩ := Filter.tendsto_atTop_atTop.mp (injective_terms h).nat_tendsto_atTop (m+1)
  obtain ⟨i, hi, prime, ch⟩ := hyp a h (max N K)
  apply ch
  apply (rule i (by omega)).mp
  apply Nat.Coprime.symm
  apply prime.coprime_iff_not_dvd.mpr
  intro hd
  have := Nat.le_of_dvd hm hd
  have := bound i (by omega)
  omega

#print axioms prime_deadline
#print axioms of_lateChangePrimes

/-- Scale a small positive integer into the interval [p,2p). -/
lemma dyadic {d : ℕ} (hd : 0 < d) (lt : d < p) :
    ∃ e : ℕ, p ≤ d * 2^e ∧ d * 2^e < 2*p := by
  have exists_e : ∃ e : ℕ, p ≤ d * 2^e := by
    refine ⟨p, le_trans (Nat.lt_two_pow_self (n := p)).le ?_⟩
    simpa using (Nat.mul_le_mul_right (2^p) hd)
  have min := Nat.find_spec exists_e
  refine ⟨Nat.find exists_e, min, ?_⟩
  cases ee : Nat.find exists_e with
  | zero => simp; omega
  | succ e =>
    have small := Nat.find_min exists_e (by omega : e < Nat.find exists_e)
    rw [pow_succ, ← mul_assoc]
    omega

theorem high_coprime (h : IsA258076 a) (hp : p.Prime) (big : 2 < p)
    (miss : ∀ k ≤ n, a k ≠ p) (lt : i < j) (hj : j < n)
    (hi₁ : p ≤ a (i+1)) (hj₁ : p ≤ a (j+1)) : Nat.Coprime (a j) (a i) := by
  have pos : 1 ≤ i := by
    by_contra! hh
    have : i = 0 := by omega
    rw [this, zero_add, h.2.1] at hi₁
    omega
  exact exhausted h pos (high_share h hp big (fun k hk => miss k (by omega)) hi₁)
    lt (lt_of_lt_of_le (small_predecessor h hp big (fun k hk => miss k (by omega)) hj₁) hi₁)

/-- If the next output were at least 2p, each nontrivial divisor of the
predecessor would give an earlier high output with an even predecessor. -/
lemma earlier_even (h : IsA258076 a) (hp : p.Prime) (big : 2 < p)
    (miss : ∀ k ≤ i + 1, a k ≠ p) (high : 2*p ≤ a (i+1))
    {d : ℕ} (hd : 1 < d) (dvd : d ∣ a i) :
    ∃ j < i, p ≤ a (j+1) ∧ 2 ∣ a j ∧ ∃ e : ℕ, a (j+1) = d * 2^e := by
  have hi : p ≤ a (i+1) := by omega
  have pos : 1 ≤ i := by
    by_contra! hh
    have : i = 0 := by omega
    rw [this, zero_add, h.2.1] at hi
    omega
  have lt := small_predecessor h hp big miss hi
  have dl := Nat.le_of_dvd (positive_terms h i) dvd
  obtain ⟨e, low, up⟩ := dyadic (by omega : 0 < d) (by omega : d < p)
  have share := high_share h hp big miss hi
  have step := h.2.2 (i+1) (by omega)
  simp only [Nat.add_sub_cancel] at step
  have used : ∃ k < i+1, a k = d * 2^e := by
    by_contra! fresh
    have nc : ¬ Nat.Coprime (d * 2^e) (a i) := by
      intro co
      have dd := Nat.dvd_gcd (dvd_mul_right d (2^e)) dvd
      have : d ∣ 1 := co ▸ dd
      have := Nat.le_of_dvd Nat.one_pos this
      omega
    have := step.2 (show d * 2^e ∈ _ from ⟨by omega, fresh, fun _ => nc,
      fun ee => (ee share).elim⟩)
    omega
  obtain ⟨k, kl, eq⟩ := used
  cases k with
  | zero => rw [h.1] at eq; omega
  | succ j =>
    have jpos : 1 ≤ j := by
      by_contra! hh
      have : j = 0 := by omega
      rw [this, h.2.1] at eq
      omega
    have hj : p ≤ a (j+1) := by omega
    have co := high_coprime h hp big miss (by omega : j < i) (by omega) hj hi
    have sh := high_share h hp big (fun k hk => miss k (by omega)) hj
    have st := h.2.2 (j+1) (by omega)
    simp only [Nat.add_sub_cancel] at st
    have nc := st.1.2.2.1 sh
    rw [eq] at nc
    refine ⟨j, by omega, hj, ?_, e, eq⟩
    by_contra odd
    exact nc ((co.coprime_dvd_left dvd).mul_left
      ((Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left e))

/-- A factor-two envelope relative to *any* still absent odd prime. -/
theorem below_twice (h : IsA258076 a) (hp : p.Prime) (big : 2 < p)
    (miss : ∀ k ≤ i + 1, a k ≠ p) : a (i+1) < 2*p := by
  by_contra! high
  have hi : p ≤ a (i+1) := by omega
  have pos : 1 ≤ i := by
    by_contra! hh
    have : i = 0 := by omega
    rw [this, zero_add, h.2.1] at hi
    omega
  have one := earlier_ne h (by omega : 0 < i)
  rw [h.1] at one
  have ai := positive_terms h i
  obtain ⟨j, jl, hj, evenj, e, je⟩ :=
    earlier_even h hp big miss high (by omega : 1 < a i) dvd_rfl
  have co := high_coprime h hp big miss jl (by omega) hj hi
  have odd : (a i).Coprime 2 := co.coprime_dvd_right evenj
  have prime : (a i).Prime := by
    obtain ⟨q, qp, qd⟩ := Nat.exists_prime_and_dvd (Ne.symm one)
    obtain ⟨k, kl, hk, evenk, f, ke⟩ :=
      earlier_even h hp big miss high qp.one_lt qd
    have nc : ¬ Nat.Coprime (a j) (a k) := by
      intro c
      exact Nat.prime_two.not_dvd_one (c ▸ Nat.dvd_gcd evenj evenk)
    have jk : j = k := by
      rcases lt_trichotomy j k with lt | eq | gt
      · exact (nc (high_coprime h hp big miss lt (by omega) hj hk).symm).elim
      · exact eq
      · exact (nc (high_coprime h hp big miss gt (by omega) hk hj)).elim
    subst k
    have d : a i ∣ q * 2^f := by rw [← ke, je]; exact dvd_mul_right _ _
    have eq := Nat.dvd_antisymm ((odd.pow_right f).dvd_of_dvd_mul_right d) qd
    exact eq.symm ▸ qp
  have fresh : ∀ k < i+1, a k ≠ 2 * a i := by
    intro k kl eq
    have d : a i ∣ a k := by rw [eq]; exact dvd_mul_left _ _
    obtain ⟨l, ll, el⟩ := first_multiple h prime k d
    have := injective_terms h el
    have : k = i := by omega
    subst k
    omega
  have nc : ¬ Nat.Coprime (2 * a i) (a i) := by
    rw [Nat.coprime_comm, prime.coprime_iff_not_dvd, not_not]
    exact dvd_mul_left _ _
  have share := high_share h hp big miss hi
  have st := h.2.2 (i+1) (by omega)
  simp only [Nat.add_sub_cancel] at st
  have := st.2 (show 2 * a i ∈ _ from ⟨by omega, fresh, fun _ => nc,
    fun ee => (ee share).elim⟩)
  have := small_predecessor h hp big miss hi
  omega

#print axioms below_twice

/-- The pair by itself certifies coverage of a full initial interval. -/
theorem prime_pair (h : IsA258076 a) (pr : (a i).Prime)
    (ch : thueMorse i ≠ thueMorse (i+1))
    {m : ℕ} (hm : 0 < m) (small : m < min (a i) (a (i+1))) :
    ∃ j ≤ i, a j = m := by
  have pos : 1 ≤ i := by
    by_contra! hn
    have iz : i = 0 := by omega
    rw [iz, h.1] at pr
    exact Nat.not_prime_one pr
  have co : m.Coprime (a i) := by
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    exact fun hd => (not_le.mpr (lt_min_iff.mp small).1) (Nat.le_of_dvd hm hd)
  by_contra! miss
  have st := h.2.2 (i+1) (by omega)
  simp only [Nat.add_sub_cancel] at st
  have le := st.2 (show m ∈ _ from ⟨hm, fun j hj => miss j (by omega),
    fun e => (ch e).elim, fun _ => co⟩)
  exact (not_le.mpr (lt_min_iff.mp small).2) le

/-- A possible obstruction expressed without quantifying over missing values. -/
def tracks (a : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ N, ∀ i ≥ N, Nat.Coprime m (a i) ↔ thueMorse i = thueMorse (i+1)

/-- A tail obeying the predicted switch rule for m cannot contain any
positive power of m, including powers much larger than the start of the tail. -/
theorem excludes_powers (h : IsA258076 a) {m N : ℕ}
    (rule : ∀ i ≥ N, Nat.Coprime m (a i) ↔ thueMorse i = thueMorse (i+1))
    (late : N + 2 ≤ j) {e : ℕ} (ep : 0 < e) : a j ≠ m^e := by
  intro eq
  have step := h.2.2 j (by omega)
  have key := rule (j-1) (by omega)
  rw [show j-1+1=j by omega] at key
  by_cases sh : thueMorse (j-1) = thueMorse j
  · have nc := step.1.2.2.1 sh
    rw [eq] at nc
    exact nc ((key.mpr sh).pow_left e)
  · have co := step.1.2.2.2 sh
    rw [eq] at co
    apply sh
    exact key.mp (co.coprime_dvd_left (dvd_pow_self m (by omega : e ≠ 0)))

/-- A necessary AND sufficient obstruction criterion for the original theorem.
It suffices to rule out eventual tracking separately for each fixed m. -/
theorem exact_criterion :
    (type_of% @OMA.S_oeis_a258076.main) ↔
      ∀ a, IsA258076 a → ∀ m : ℕ, 1 < m → ¬ tracks a m := by
  constructor
  · intro solved a h m hm obs
    obtain ⟨N, rule⟩ := obs
    let B := (Finset.range (N+2)).sup a
    have large : B < m^(B+1) :=
      lt_of_le_of_lt (by omega : B ≤ B+1)
        (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hm _))
    obtain ⟨j, eq⟩ := (solved a h).1.2 (m^(B+1)) (by omega)
    have late : N + 2 ≤ j := by
      by_contra! early
      have le : a j ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr early)
      omega
    exact excludes_powers h rule late (by omega : 0 < B+1) eq
  · intro no a h
    refine ⟨⟨injective_terms h, ?_⟩, fun _ _ ij pi pj => primes_in_order h ij pi pj⟩
    intro m hm
    by_contra! miss
    have mn := miss 0
    rw [h.1] at mn
    exact no a h m (by omega) (missing_switch h hm miss)

#print axioms prime_pair
#print axioms excludes_powers
#print axioms exact_criterion
#print axioms OMA.R_oeis_a258076_R1.main
#check @exact_criterion
#check @of_lateChangePrimes

/-- An alternative, local obstruction. It needs no primes at change positions. -/
def splitWitnesses (a : ℕ → ℕ) : Prop :=
  ∀ B : ℕ, ∃ i ≥ B, ∃ j ≥ B, ∃ k ≥ B,
    thueMorse i ≠ thueMorse (i+1) ∧
    thueMorse j = thueMorse (j+1) ∧ thueMorse k = thueMorse (k+1) ∧
    a i ∣ a j * a k

theorem of_splitWitnesses (w : ∀ a, IsA258076 a → splitWitnesses a) :
    type_of% @OMA.S_oeis_a258076.main := by
  apply exact_criterion.mpr
  intro a h m _ obs
  obtain ⟨N, rule⟩ := obs
  obtain ⟨i, hi, j, hj, k, hk, ch, rj, rk, dvd⟩ := w a h N
  have cj := (rule j hj).mpr rj
  have ck := (rule k hk).mpr rk
  exact ch ((rule i hi).mp ((cj.mul_right ck).coprime_dvd_right dvd))

#print axioms of_splitWitnesses
#check @of_splitWitnesses
end LDJAI.A258076
