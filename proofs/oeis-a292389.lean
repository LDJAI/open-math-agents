import OMAStatements.S_oeis_a292389

-- Problem: A292389, infinitely many visits to 2 in the greedy prime XOR walk
-- Credit: @LDJAI
-- The greedy existence construction below is adapted from @romechenko,
-- proofs/oeis-a292389.R1.H1.lean, upstream aed6d05bc9a371117f7e354194ef9cb0a144dc64.
-- We prove the full recurrence by counting launches and returns within dyadic
-- intervals, and separating the resulting exceptional sets by prime density.

namespace LDJAI292389

open OMA.S_oeis_a292389


private def stepChoices (a : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ (∀ i < n, a i ≠ m) ∧ (Nat.xor (partialXor a n) m).Prime}

private theorem partialXor_congr {a b : ℕ → ℕ} (n : ℕ) (h : ∀ i < n, a i = b i) :
    partialXor a n = partialXor b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialXor, partialXor, h n (Nat.lt_succ_self n),
      ih (fun i hi => h i (hi.trans (Nat.lt_succ_self n)))]

private theorem stepChoices_congr {a b : ℕ → ℕ} (n : ℕ) (h : ∀ i < n, a i = b i) :
    stepChoices a n = stepChoices b n := by
  ext m
  change (0 < m ∧ (∀ i < n, a i ≠ m) ∧ (Nat.xor (partialXor a n) m).Prime) ↔
    (0 < m ∧ (∀ i < n, b i ≠ m) ∧ (Nat.xor (partialXor b n) m).Prime)
  rw [partialXor_congr n h]
  constructor
  · rintro ⟨hm, hf, hp⟩
    exact ⟨hm, fun i hi he => hf i hi ((h i hi).trans he), hp⟩
  · rintro ⟨hm, hf, hp⟩
    exact ⟨hm, fun i hi he => hf i hi ((h i hi).symm.trans he), hp⟩

private theorem choices_nonempty (a : ℕ → ℕ) (n : ℕ) : (stepChoices a n).Nonempty := by
  let p := partialXor a n
  let total := (Finset.range n).sum (fun i => Nat.xor p (a i))
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (p + total + 1)
  have hne : p ≠ q := by omega
  refine ⟨Nat.xor p q, Nat.pos_of_ne_zero (Nat.xor_ne_zero_iff.mpr hne), ?_, ?_⟩
  · intro i hi he
    have hs : Nat.xor p (a i) ≤ total := by
      unfold total
      exact Finset.single_le_sum (f := fun j => Nat.xor p (a j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    have hqeq : Nat.xor p (a i) = q := by
      rw [he]
      exact xor_cancel_left p q
    omega
  · change (p ^^^ (p ^^^ q)).Prime
    rw [xor_cancel_left]
    exact hprime

private noncomputable def leastStep (a : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact if h : (stepChoices a n).Nonempty then Nat.find h else 0

private theorem leastStep_spec (a : ℕ → ℕ) (n : ℕ) :
    IsLeast (stepChoices a n) (leastStep a n) := by
  classical
  unfold leastStep
  rw [dif_pos (choices_nonempty a n)]
  exact ⟨Nat.find_spec _, fun _ hm => Nat.find_min' _ hm⟩

private theorem leastStep_congr {a b : ℕ → ℕ} (n : ℕ) (h : ∀ i < n, a i = b i) :
    leastStep a n = leastStep b n := by
  classical
  unfold leastStep
  rw [stepChoices_congr n h]

private noncomputable def walk (n : ℕ) : ℕ :=
  leastStep (fun i => if _hi : i < n then walk i else 0) n
termination_by n

private theorem walk_rule : FollowsRule walk := by
  intro n
  change IsLeast (stepChoices walk n) (walk n)
  have hw : walk n = leastStep walk n := by
    rw [walk]
    exact leastStep_congr n (fun i hi => dif_pos hi)
  rw [hw]
  exact leastStep_spec walk n

section
open OMA.S_oeis_a292389

namespace Count

def sector (H : ℕ) : Finset ℕ := (Finset.Ico H (2 * H)).filter Nat.Prime

def launch (a : ℕ → ℕ) (H N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun n => partialXor a n < H ∧ H ≤ partialXor a (n+1)

def returning (a : ℕ → ℕ) (H N : ℕ) (E : Finset ℕ) : Finset ℕ :=
  (Finset.range N).filter fun n => H ≤ partialXor a n ∧ partialXor a (n+1) ∈ E

theorem edge (a : ℕ → ℕ) (n : ℕ) :
    a n = partialXor a n ^^^ partialXor a (n+1) := by
  exact (Nat.xor_xor_cancel_left (partialXor a n) (a n)).symm

theorem labels_injective {a : ℕ → ℕ} (h : FollowsRule a) : Function.Injective a := by
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((h j).1.2.1 i hij he).elim
  · exact hij
  · exact ((h i).1.2.1 j hij he.symm).elim

theorem spent {a : ℕ → ℕ} (h : FollowsRule a) {n p : ℕ}
    (hp : p.Prime) (hne : partialXor a n ≠ p)
    (hlt : partialXor a n ^^^ p < a n) :
    ∃ i < n, a i = partialXor a n ^^^ p := by
  by_contra! Hall
  apply (not_le_of_gt hlt)
  apply (h n).2
  refine ⟨Nat.pos_of_ne_zero (Nat.xor_ne_zero_iff.mpr hne), Hall, ?_⟩
  change (partialXor a n ^^^ (partialXor a n ^^^ p)).Prime
  rwa [Nat.xor_xor_cancel_left]

lemma edge_level {a : ℕ → ℕ} {H n : ℕ} (hH : ∃ k : ℕ, H = 2 ^ k)
    (hx : partialXor a n < 2 * H) (hy : partialXor a (n+1) < 2 * H) :
    H ≤ a n ↔ (partialXor a n < H ∧ H ≤ partialXor a (n+1)) ∨
      (H ≤ partialXor a n ∧ partialXor a (n+1) < H) := by
  obtain ⟨k,rfl⟩ := hH
  rw [← pow_succ'] at hx hy
  rw [edge a n]
  have bit (x : ℕ) (lt : x < 2 ^ (k + 1)) : x.testBit k = decide (2^k ≤ x) := by
    by_cases h : 2^k ≤ x
    · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h lt, decide_eq_true h]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_not_le h), decide_eq_false h]
  rw [← decide_eq_true_iff (p := 2^k ≤ partialXor a n ^^^ partialXor a (n+1)), ← bit _ (Nat.xor_lt_two_pow hx hy), Nat.testBit_xor, bit _ hx, bit _ hy]
  by_cases u : 2 ^ k ≤ partialXor a n <;> by_cases v : 2 ^ k ≤ partialXor a (n+1) <;>
    simp only [u,v,decide_true,decide_false,Bool.true_xor,Bool.false_xor] <;> simp_all

theorem crossing_count (a : ℕ → ℕ) {H N : ℕ} (hH : ∃ k : ℕ, H = 2 ^ k)
    (hfirst : ∀ n ≤ N, partialXor a n < 2 * H) :
    ((Finset.range N).filter (fun n => H ≤ a n)).card +
      (if H ≤ partialXor a N then 1 else 0) = 2 * (launch a H N).card := by
  induction N with
  | zero =>
    have h0 : 0 < H := by obtain ⟨k,rfl⟩ := hH; exact Nat.two_pow_pos _
    rw [if_neg (show ¬ H ≤ partialXor a 0 from h0.not_ge)]
    unfold launch
    rw [Finset.range_zero, Finset.filter_empty, Finset.filter_empty]
    simp
  | succ N ih =>
    specialize ih (fun i hi => hfirst i (by omega))
    have hlevel := edge_level hH (hfirst N (by omega)) (hfirst (N+1) le_rfl)
    unfold launch at *
    simp only [Finset.range_add_one, Finset.filter_insert]
    have hne (P : ℕ → Prop) [DecidablePred P] : N ∉ (Finset.range N).filter P := by simp
    split_ifs at ih ⊢ <;> (try simp only [Finset.card_insert_of_notMem (hne _)]) <;> omega

theorem launch_product {a : ℕ → ℕ} (h : FollowsRule a) {H N : ℕ} {E : Finset ℕ}
    (hsrc : ∀ n ≤ N, partialXor a n < H → H ≤ partialXor a (n+1) → partialXor a n ∈ E)
    (hfirst : ∀ n ≤ N, partialXor a n < 2 * H) :
    (launch a H N).card ≤ E.card * (sector H).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun n => (partialXor a n, partialXor a (n+1)))
  · intro n hn
    obtain ⟨hn,hx,hy⟩ := Finset.mem_filter.mp hn
    have hn' := Finset.mem_range.mp hn
    exact Finset.mem_product.mpr ⟨hsrc n hn'.le hx hy, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hy,hfirst _ hn'⟩,(h n).1.2.2⟩⟩
  · intro i _ j _ he
    simp only [Prod.mk.injEq] at he
    exact labels_injective h (by rw [edge a i, edge a j, he.1, he.2])

/-- The source of a launch cannot later be reached by a step staying below H. -/
lemma incoming_large {a : ℕ → ℕ} (h : FollowsRule a) {H N i j : ℕ}
    (hH : ∃ k : ℕ, H = 2 ^ k) (hi : i ∈ launch a H N)
    (hij : i < j) (he : partialXor a i = partialXor a j) :
    H ≤ partialXor a (j - 1) := by
  obtain ⟨k,rfl⟩ := hH
  obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp hi
  have hai : 2 ^ k ≤ a i := by
    by_contra! hh
    exact (not_lt.mpr hy) (Nat.xor_lt_two_pow hx hh)
  have hnon : 0 < j - 1 := by
    by_contra! hh
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    rw [hi0] at hy
    rw [he, hj1] at hx
    exact Nat.not_lt_of_ge hy hx
  have hjp : (partialXor a (j - 1)).Prime := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hnon.ne'
    rw [hn]
    exact (h n).1.2.2
  by_contra! hprev
  have he' : partialXor a i ^^^ partialXor a (j - 1) = a (j - 1) := by
    rw [edge a (j - 1), Nat.sub_add_cancel (by omega : 1 ≤ j), he, Nat.xor_comm]
  have hne : partialXor a i ≠ partialXor a (j - 1) := by
    apply Nat.xor_ne_zero_iff.mp
    rw [he']
    exact (h _).1.1.ne'
  obtain ⟨s,hs,hs'⟩ := spent h hjp hne ((Nat.xor_lt_two_pow hx hprev).trans_le hai)
  have := labels_injective h (hs'.trans he')
  omega

lemma launch_return {a : ℕ → ℕ} (h : FollowsRule a) {H N : ℕ} {E : Finset ℕ}
    (hH : ∃ k : ℕ, H = 2 ^ k)
    (hsrc : ∀ n ≤ N, partialXor a n < H → H ≤ partialXor a (n+1) → partialXor a n ∈ E) :
    (launch a H N).card ≤ (returning a H N E).card + E.card := by
  have hpos : 0 < H := by obtain ⟨k,rfl⟩ := hH; exact Nat.two_pow_pos _
  let P := fun n => H ≤ partialXor a (n - 1)
  have hmem {n} (hn : n ∈ launch a H N) : partialXor a n ∈ E := by
    obtain ⟨hj,hx,hy⟩ := Finset.mem_filter.mp hn
    exact hsrc n (Finset.mem_range.mp hj).le hx hy
  have hP {n} (hn : P n) : 0 < n := by
    by_contra! hh
    have hn0 : n = 0 := by omega
    rw [hn0] at hn
    exact (not_le_of_gt hpos) hn
  rw [← Finset.card_filter_add_card_filter_not P]
  apply Nat.add_le_add
  · apply Finset.card_le_card_of_injOn (fun n => n - 1)
    · intro n hn
      obtain ⟨hj,hx⟩ := Finset.mem_filter.mp hn
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show n - 1 < N by omega),hx,
        by rw [Nat.sub_add_cancel (hP hx)]; exact hmem hj⟩
    · intro i hi j hj he
      have hi' := hP (Finset.mem_filter.mp hi).2
      have hj' := hP (Finset.mem_filter.mp hj).2
      dsimp at he
      omega
  · apply Finset.card_le_card_of_injOn (partialXor a)
    · intro n hn
      exact hmem (Finset.mem_filter.mp hn).1
    · intro i hi j hj he
      obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (hj' (incoming_large h hH hi hij he)).elim
      · exact hij
      · exact (hi' (incoming_large h hH hj hij he.symm)).elim

theorem bounds {a : ℕ → ℕ} (h : FollowsRule a) {H N : ℕ} {E : Finset ℕ}
    (hH : ∃ k : ℕ, H = 2^k)
    (_hE : ∀ r ∈ E, r < H)
    (hsrc : ∀ n ≤ N, partialXor a n < H → H ≤ partialXor a (n+1) → partialXor a n ∈ E)
    (hp : partialXor a N < H)
    (hfirst : ∀ n ≤ N, partialXor a n < 2 * H)
    (hbig : 2*H ≤ partialXor a (N+1)) :
    (sector H).card ≤ 2 * ((returning a H N E).card + E.card) ∧
      ((Finset.range N).filter (fun n => H ≤ a n)).card ≤ 2 * (E.card * (sector H).card) := by
  have hcount := crossing_count a hH hfirst
  rw [if_neg hp.not_ge,Nat.add_zero] at hcount
  refine ⟨?_,hcount.trans_le (Nat.mul_le_mul_left 2 (launch_product h hsrc hfirst))⟩
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (launch_return h hH hsrc))
  rw [← hcount]
  apply Finset.card_le_card_of_surjOn (fun i => partialXor a N ^^^ a i)
  intro q hq
  obtain ⟨hq,hprime⟩ := Finset.mem_filter.mp hq
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hq
  obtain ⟨k,rfl⟩ := hH
  have hlt : partialXor a N ^^^ q < a N := by
    rw [← pow_succ'] at hhi hbig
    have hpt : partialXor a N < 2^(k+1) := by rw [pow_succ']; omega
    have hge : 2^(k+1) ≤ a N := by
      by_contra! hbad
      exact hbig.not_gt (Nat.xor_lt_two_pow hpt hbad)
    exact (Nat.xor_lt_two_pow hpt hhi).trans_le hge
  obtain ⟨i,hi,he⟩ := spent h hprime (by omega) hlt
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,?_⟩, ?_⟩
  · by_contra! hsmall
    have hq' := Nat.xor_lt_two_pow hp hsmall
    rw [he, Nat.xor_xor_cancel_left] at hq'
    omega
  · change partialXor a N ^^^ a i = q
    rw [he,Nat.xor_xor_cancel_left]

end Count
end

section
open OMA.S_oeis_a292389

namespace Launch

/-- If returns end, only finitely many odd labels are ever used. Every
upcrossing from an odd state requires that state's return label to be spent. -/
private theorem sources {a : ℕ → ℕ} (h : FollowsRule a)
    (hfin : ¬ Set.Infinite {n : ℕ | partialXor a (n+1) = 2}) :
    ∃ B : ℕ, 3 ≤ B ∧ ∀ k : ℕ, B ≤ 2^k → ∀ n : ℕ,
      partialXor a n < 2^k → 2^k ≤ partialXor a (n+1) → partialXor a n < B := by
  obtain ⟨M, hM⟩ := (Set.not_infinite.mp hfin).bddAbove
  have odd (i : ℕ) (hi : M < i) : partialXor a (i+1) % 2 = 1 := by
    have hp : (partialXor a (i+1)).Prime := (h i).1.2.2
    exact hp.eq_two_or_odd.resolve_left (fun he => hi.not_ge (hM he))
  let f := fun i => a i ^^^ 2
  let B := (Finset.range (M+2)).sup f + 3
  have hB : 3 ≤ B := by unfold B; omega
  refine ⟨B, hB, ?_⟩
  intro k hk n hn hn'
  cases n with
  | zero => rw [partialXor]; omega
  | succ n =>
    by_cases ht : partialXor a (n+1) = 2
    · omega
    have ho : partialXor a (n+1) % 2 = 1 :=
      (show (partialXor a (n+1)).Prime from (h n).1.2.2).eq_two_or_odd.resolve_left ht
    have ha : 2^k ≤ a (n+1) := by
      by_contra! hlt
      exact hn'.not_gt (Nat.xor_lt_two_pow hn hlt)
    obtain ⟨i, _, hi⟩ := Count.spent h Nat.prime_two ht
      ((Nat.xor_lt_two_pow hn (show 2 < 2^k by omega)).trans_le ha)
    have hsmall : i < M+2 := by
      by_contra! hbig
      have hu := odd (i-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hu
      have hv := odd i (by omega)
      change (partialXor a i ^^^ a i) % 2 = 1 at hv
      rw [Nat.xor_mod_two_eq, Nat.add_mod, hu] at hv
      have heven : a i % 2 = 0 := by omega
      rw [hi, Nat.xor_mod_two_eq, Nat.add_mod, ho] at heven
      omega
    have hb := Finset.le_sup (f := f) (Finset.mem_range.mpr hsmall)
    have he : f i = partialXor a (n+1) := by
      unfold f
      rw [hi, xor_cancel_right]
    rw [he] at hb
    unfold B
    omega

/-- Distinct labels force the walk to leave every initial dyadic interval. -/
private theorem crosses {a : ℕ → ℕ} (h : FollowsRule a) (k : ℕ) :
    ∃ n : ℕ, 2^k ≤ partialXor a (n+1) := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (Set.infinite_range_of_injective (Count.labels_injective h)).exists_gt (2^k)
  by_contra! hf
  have prev : partialXor a n < 2^k := by
    cases n with
    | zero => rw [partialXor]; exact Nat.two_pow_pos _
    | succ j => exact hf j
  rw [Count.edge a n] at hn
  exact hn.not_ge (Nat.xor_lt_two_pow prev (hf n)).le

/-- At the first exit above twice the threshold, the previous state must
lie in the fixed bounded set of launch states, hence below the threshold. -/
theorem bounded {a : ℕ → ℕ} (h : FollowsRule a)
    (hfin : ¬ Set.Infinite {n : ℕ | partialXor a (n+1) = 2}) :
    ∃ B : ℕ, 3 ≤ B ∧ ∀ k : ℕ, B ≤ 2^k → ∃ N : ℕ,
      (∀ n ≤ N, partialXor a n < 2^k → 2^k ≤ partialXor a (n+1) → partialXor a n < B) ∧
      partialXor a N < 2^k ∧ (∀ n ≤ N, partialXor a n < 2*2^k) ∧
      2*2^k ≤ partialXor a (N+1) := by
  obtain ⟨B,hB,hs⟩ := sources h hfin
  refine ⟨B,hB,?_⟩
  intro k hk
  have he := crosses h (k+1)
  let N := Nat.find he
  have htop : 2^(k+1) ≤ partialXor a (N+1) := Nat.find_spec he
  have below (n : ℕ) (hn : n ≤ N) : partialXor a n < 2^(k+1) := by
    cases n with
    | zero => rw [partialXor]; exact Nat.two_pow_pos _
    | succ i => exact Nat.lt_of_not_ge (Nat.find_min he (show i < N by omega))
  have hlow := hs (k+1) (by rw [pow_succ']; omega) N (below N le_rfl) htop
  rw [← pow_succ']
  exact ⟨N,fun n _ => hs k hk n,hlow.trans_le hk,below,htop⟩

end Launch
end

section
/-!
# Finite banks of cheaper competitors

The binomial coefficient estimate below adapts the product splitting from
Mathlib.NumberTheory.Bertrand (Patrick Stevens, Bolton Bailey, Apache 2.0).
We retain the contribution of *all* the primes in the top interval.
-/

namespace Bits

open Nat Finset

private def bank (n : ℕ) : Finset ℕ :=
  (Finset.range (2*n)).filter (fun t => n ≤ t ∧ Nat.Prime t)

private theorem binom_upper (n : ℕ) (hn : 2 < n) :
    centralBinom n ≤ (2*n)^sqrt (2*n) * 4^(2*n/3) * (2*n)^(bank n).card := by
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  let small := {p ∈ Finset.range (2*n/3+1) | Nat.Prime p}
  let allp := Finset.range (2*n+1)
  let low := allp.filter (· ≤ n)
  let high := allp.filter (fun p => ¬ p ≤ n)
  have hp : 0 < n := by omega
  have h2p : 1 ≤ 2*n := by omega
  have hsmall : ∏ p ∈ small, f p = ∏ p ∈ low, f p := by
    apply Finset.prod_subset
    · intro p h
      simp only [small, low, allp, mem_filter, mem_range] at h ⊢
      omega
    intro p h hh
    simp only [small, low, allp, mem_filter, mem_range] at h hh
    by_cases hpr : p.Prime
    · have hbig : ¬ p < 2*n/3 + 1 := fun h0 => hh ⟨h0,hpr⟩
      have : 2*n < 3*p := by omega
      dsimp only [f]
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn h.2 this, Nat.pow_zero]
    · dsimp only [f]
      rw [factorization_eq_zero_of_not_prime _ hpr, Nat.pow_zero]
  have hhigh : ∏ p ∈ high, f p ≤ (2*n)^(bank n).card := by
    rw [← Finset.prod_filter_of_ne (s := high) (p := Nat.Prime) (f := f) (by
      intro p _ h
      contrapose h
      dsimp only [f]
      rw [factorization_eq_zero_of_not_prime _ h, Nat.pow_zero])]
    refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos hp)
    rw [Finset.prod_const]
    refine pow_right_mono₀ h2p (Finset.card_le_card ?_)
    intro p h
    simp only [bank, high, allp, mem_filter, mem_range] at h ⊢
    have hne : p ≠ 2*n := by
      intro eq
      have : p = 2 := h.2.even_iff.mp (by rw [eq]; exact even_two_mul _)
      omega
    exact ⟨by omega, by omega, h.2⟩
  have split : centralBinom n = (∏ p ∈ low, f p) * ∏ p ∈ high, f p :=
    n.prod_pow_factorization_centralBinom.symm.trans
      (Finset.prod_filter_mul_prod_filter_not allp (· ≤ n) f).symm
  rw [split, ← hsmall, ← Finset.prod_filter_mul_prod_filter_not small (· ≤ sqrt (2*n))]
  refine Nat.mul_le_mul ?_ hhigh
  apply Nat.mul_le_mul
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos hp)
    have hc : (Finset.Icc 1 (sqrt (2*n))).card = sqrt (2*n) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ h2p ((Finset.card_le_card fun p h => ?_).trans hc.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    refine (Finset.prod_le_prod' fun p h => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
    exact fun p h _ => (Finset.mem_filter.1 h).2.one_lt.le

private theorem quad (j : ℕ) (hj : 16 ≤ j) : 64 * (j+1)^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j h ih =>
    rw [pow_succ 2 j]
    nlinarith [Nat.mul_le_mul_left j h]

private theorem sqrt_term (j : ℕ) (hj : 16 ≤ j) :
    4 * (j+1) * (sqrt (2*2^j)+1) ≤ 2^j := by
  have q := quad j hj
  let n := 2^j
  let s := sqrt (2*n)
  have hn : 8 ≤ n := by
    have : 2^3 ≤ n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)
    exact this
  have hs : s^2 ≤ 2*n := Nat.sqrt_le' _
  have h2 : 2*s ≤ n := by
    by_contra! h
    nlinarith
  have h3 : (s+1)^2 ≤ 4*n := by nlinarith
  have h4 := Nat.mul_le_mul q h3
  change 4 * (j+1) * (s+1) ≤ n
  by_contra! h
  have h5 : n * n < (4 * (j+1) * (s+1)) * (4 * (j+1) * (s+1)) := Nat.mul_lt_mul_of_lt_of_le h h.le (by omega)
  change 64 * (j+1)^2 * (s+1)^2 ≤ n * (4*n) at h4
  nlinarith only [h4, h5]

private theorem bank_eq (n : ℕ) :
    bank n = (Finset.Ico n (2*n)).filter Nat.Prime := by
  ext p
  simp only [bank, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  tauto

theorem quantitative (j : ℕ) (hj : 16 ≤ j) :
    2^j ≤ 3*((j+1)*((Finset.Ico (2^j) (2*2^j)).filter Nat.Prime).card) := by
  rw [← bank_eq]
  have hj' : 2 < 2^j := by
    have : 2^2 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let n := 2^j
  let c := (bank n).card
  have hu : 4^n < n * ((2*n)^sqrt (2*n) * 4^(2*n/3) * (2*n)^c) :=
    (Nat.four_pow_lt_mul_centralBinom n (show 2^2 ≤ (2:ℕ)^j from Nat.pow_le_pow_right (by decide) (by omega))).trans_le
      (Nat.mul_le_mul_left n (binom_upper n hj'))
  have he : 2*n = 2^(j+1) := by rw [pow_succ']
  have h4 : (4:ℕ) = 2^2 := rfl
  have hh : (2:ℕ)^(2*n) < (2:ℕ)^(j+((j+1)*sqrt (2*n)+2*(2*n/3)+(j+1)*c)) := by
    rw [pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_mul]
    simpa only [← he, ← h4] using hu
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hh
  have hsmall := sqrt_term j hj
  rw [Nat.mul_add (4*(j+1)), Nat.mul_one, mul_assoc 4] at hsmall
  change 4 * ((j+1) * sqrt (2*n)) + 4 * (j+1) ≤ n at hsmall
  change n ≤ 3 * ((j+1)*c)
  omega

theorem large (K : ℕ) :
    ∀ᶠ j : ℕ in Filter.atTop, K ≤ ((Finset.Ico (2^j) (2*2^j)).filter Nat.Prime).card := by
  refine Filter.eventually_atTop.2 ⟨max 16 K, fun j hj => ?_⟩
  have h := quantitative j (by omega)
  have q := quad j (by omega)
  by_contra! he
  have hx := Nat.mul_le_mul_left (j+1) (show ((Finset.Ico (2^j) (2*2^j)).filter Nat.Prime).card ≤ j from by omega)
  nlinarith only [q, h, hx]

theorem cheaper {q t r j : ℕ} (hq : q.testBit j = true)
    (ht : 2^j ≤ t) (ht' : t < 2*2^j) (hr : r < 2^j) :
    q ^^^ t < q ^^^ r := by
  have hbit : t.testBit j = true := by
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ht (by rwa [pow_succ'])
  refine Nat.lt_of_testBit j ?_ ?_ ?_
  · rw [Nat.testBit_xor, hq, hbit]; rfl
  · rw [Nat.testBit_xor, hq, Nat.testBit_eq_false_of_lt hr]; rfl
  · intro i hi
    have hpow : 2 * 2^j ≤ 2^i := by
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hi
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_eq_false_of_lt (ht'.trans_le hpow),
      Nat.testBit_eq_false_of_lt (hr.trans_le (by omega : 2^j ≤ 2^i))]

theorem many (B K : ℕ) : ∃ J : ℕ, ∀ (U q r : ℕ), r < B →
    (∃ j, J ≤ j ∧ j < U ∧ q.testBit j = true) →
      K ≤ ((Finset.range (2^U)).filter (fun t => Nat.Prime t ∧ q ^^^ t < q ^^^ r)).card := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (large K)
  refine ⟨max N B, ?_⟩
  rintro U q r hr ⟨j,hj,hU,hq⟩
  refine (hN j (by omega)).trans (Finset.card_le_card ?_)
  intro t ht
  obtain ⟨h, hpr⟩ := Finset.mem_filter.mp ht
  obtain ⟨hl,hb⟩ := Finset.mem_Ico.mp h
  have hr' : r < 2^j := (show r < j by omega).trans Nat.lt_two_pow_self
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hb.trans_le ?_), hpr, cheaper hq hl hb hr'⟩
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) hU

end Bits
end

section
open OMA.S_oeis_a292389
open scoped Classical

namespace Combine

/-- Either the low bits are small or the aligned short interval contains another prime. -/
def Bad (J U q : ℕ) : Prop :=
  q % 2^U < 2^J ∨ ∃ p : ℕ, p.Prime ∧ p ≠ q ∧ p / 2^U = q / 2^U

private theorem highBit {J U q : ℕ} (good : ¬ Bad J U q) :
    ∃ j, J ≤ j ∧ j < U ∧ q.testBit j = true := by
  have lo : 2^J ≤ q % 2^U := Nat.le_of_not_lt (fun h => good (.inl h))
  have hn : q % 2^U ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) lo)
  have hu : (q % 2^U).log2 < U :=
    (Nat.log2_lt hn).2 (Nat.mod_lt _ (by positivity))
  refine ⟨_, (Nat.le_log2 hn).2 lo, hu, ?_⟩
  have hb := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
    (Nat.log2_self_le hn) Nat.lt_log2_self
  simpa [Nat.testBit_mod_two_pow, hu] using hb

/-- During a return from `q`, every cheaper prime target below `2^U` costs
a different, already spent label. The quotient of each label by `2^U` is
the quotient of `q`, since XOR changes only its low bits. -/
private theorem labels {a : ℕ → ℕ} (h : FollowsRule a)
    {U k n N K : ℕ} (hu : U ≤ k) (hn : n < N)
    (hq : 2^k ≤ partialXor a n)
    (hm : K ≤ ((Finset.range (2^U)).filter (fun t => Nat.Prime t ∧
      partialXor a n ^^^ t < partialXor a n ^^^ partialXor a (n+1))).card) :
    K ≤ (((Finset.range N).filter (fun i => 2^k ≤ a i)).filter
        (fun i => a i / 2^U = partialXor a n / 2^U)).card := by
  let S := ((Finset.range N).filter (fun i => 2^k ≤ a i)).filter
        (fun i => a i / 2^U = partialXor a n / 2^U)
  refine hm.trans (le_trans ?_ (Finset.card_image_le (s := S) (f := a)))
  apply Finset.card_le_card_of_injOn (fun t => partialXor a n ^^^ t)
  · intro t ht
    obtain ⟨htr, htp, htlt⟩ := Finset.mem_filter.mp ht
    have htU := Finset.mem_range.mp htr
    have htk : t < 2^k := htU.trans_le (Nat.pow_le_pow_right (by decide) hu)
    rw [← Count.edge] at htlt
    obtain ⟨i, hi, hai⟩ := Count.spent h htp (ne_of_gt (htk.trans_le hq)) htlt
    have hge : 2^k ≤ a i := by
      by_contra! hai'
      have hh := Nat.xor_lt_two_pow hai' htk
      rw [hai, xor_cancel_right] at hh
      exact (not_lt.mpr hq) hh
    refine Finset.mem_image.mpr ⟨i, ?_, hai⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hi.trans hn), hge⟩, by
          rw [hai, Nat.xor_div_two_pow, Nat.div_eq_of_lt htU, Nat.xor_zero]⟩
  · intro i _ j _ he
    simpa only [xor_cancel_left] using congrArg (fun m => partialXor a n ^^^ m) he

/-- Split the return sources into good and exceptional primes. Distinct good
sources spend disjoint blocks of labels. A given source has at most `B`
returns since source and destination determine the label. -/
private theorem estimate {a : ℕ → ℕ} (h : FollowsRule a)
    {J U k B K N : ℕ} (hu : U ≤ k)
    (many : ∀ q r : ℕ, r < B → (∃ j, J ≤ j ∧ j < U ∧ q.testBit j = true) →
      K ≤ ((Finset.range (2^U)).filter (fun t => Nat.Prime t ∧ q ^^^ t < q ^^^ r)).card)
    (hfirst : ∀ n ≤ N, partialXor a n < 2 * 2^k) :
    ∃ g : ℕ,
      g * K ≤ ((Finset.range N).filter (fun i => 2^k ≤ a i)).card ∧
      (Count.returning a (2^k) N (Finset.range B)).card ≤
        (g + ((Finset.Ico (2^k) (2*2^k)).filter
          (fun q => Nat.Prime q ∧ Bad J U q)).card) * B := by
  let R := Count.returning a (2^k) N (Finset.range B)
  let D := (Finset.Ico (2^k) (2*2^k)).filter (fun q => Nat.Prime q ∧ Bad J U q)
  let G := (R.image (partialXor a)).filter (fun q => ¬ Bad J U q)
  let L := (Finset.range N).filter (fun i => 2^k ≤ a i)
  let F (q : ℕ) := L.filter (fun i => a i / 2^U = q / 2^U)
  have prime (n : ℕ) (hn : n ∈ R) : (partialXor a n).Prime := by
    cases n with
    | zero =>
      have hge := (Finset.mem_filter.mp hn).2.1
      simp [partialXor] at hge
    | succ i => exact (h i).1.2.2
  have pair : Set.PairwiseDisjoint (↑G : Set ℕ) F := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨hp', hpGood⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq', hqGood⟩ := Finset.mem_filter.mp hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq'
    exact hpGood (.inr ⟨_, prime n hn, hpq.symm,
      (Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hi).2⟩)
  have lots (q : ℕ) (hq : q ∈ G) : K ≤ (F q).card := by
    obtain ⟨hq', hqGood⟩ := Finset.mem_filter.mp hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨hnN,hnk,hnB⟩ := Finset.mem_filter.mp hn
    exact labels h hu (Finset.mem_range.mp hnN) hnk
      (many _ _ (Finset.mem_range.mp hnB) (highBit hqGood))
  refine ⟨G.card, ?_, ?_⟩
  · calc
      G.card * K = ∑ _q ∈ G, K := by simp
      _ ≤ ∑ q ∈ G, (F q).card := Finset.sum_le_sum lots
      _ = (G.biUnion F).card := (Finset.card_biUnion pair).symm
      _ ≤ L.card := Finset.card_le_card (by
        intro i hi
        obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hi
        exact (Finset.mem_filter.mp hq).1)
  · have hcard : R.card ≤ ((G ∪ D) ×ˢ Finset.range B).card := by
      apply Finset.card_le_card_of_injOn (fun n => (partialXor a n, partialXor a (n+1)))
      · intro n hn
        obtain ⟨hnN, hnk, hnB⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_product.mpr ⟨Finset.mem_union.mpr ?_, hnB⟩
        by_cases hb : Bad J U (partialXor a n)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
            ⟨hnk, hfirst _ (Finset.mem_range.mp hnN).le⟩, prime n hn, hb⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨n, hn, rfl⟩, hb⟩)
      · intro i _ j _ he
        simp only [Prod.mk.injEq] at he
        exact Count.labels_injective h (by
          rw [Count.edge a i, Count.edge a j, he.1, he.2])
    rw [Finset.card_product, Finset.card_range] at hcard
    exact hcard.trans (Nat.mul_le_mul_right B (Finset.card_union_le G D))

/-- A first exit above the sector forces a positive fraction of its primes
to be exceptional, up to the cost of the bounded set of launch states. -/
theorem bound {a : ℕ → ℕ} (h : FollowsRule a) {B : ℕ} (hB : 3 ≤ B) :
    ∃ J : ℕ, ∀ U k N : ℕ, U ≤ k → B ≤ 2^k →
      (∀ n ≤ N, partialXor a n < 2^k → 2^k ≤ partialXor a (n+1) → partialXor a n < B) →
      partialXor a N < 2^k → (∀ n ≤ N, partialXor a n < 2 * 2^k) →
      2*2^k ≤ partialXor a (N+1) →
      (Count.sector (2^k)).card ≤ 4*B*(((Finset.Ico (2^k) (2*2^k)).filter
        (fun q => Nat.Prime q ∧ Bad J U q)).card + 1) := by
  obtain ⟨J, hm⟩ := Bits.many B (16 * B^2)
  refine ⟨J, ?_⟩
  intro U k N hu hb src hp hf hx
  obtain ⟨hs, hl⟩ := Count.bounds h (H := 2^k) (E := Finset.range B) ⟨k, rfl⟩
    (fun _ hr => (Finset.mem_range.mp hr).trans_le hb)
    (fun i hi hi' hi'' => Finset.mem_range.mpr (src i hi hi' hi'')) hp hf hx
  rw [Finset.card_range] at hs hl
  obtain ⟨g, hg, hr⟩ := estimate h hu (hm U) hf
  -- The choice K = 16 B² leaves room to absorb all good returns.
  have small : 8 * B * g ≤ (Count.sector (2^k)).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * B by omega)
    calc
      _ = g * (16 * B^2) := by ring
      _ ≤ _ := hg
      _ ≤ _ := hl
      _ = _ := by ring
  nlinarith only [hs, hr, small, Nat.zero_le (B * g)]

/-- Arbitrarily large sectors contain enough primes that the fixed error
from the initial launch sources can be absorbed in a constant factor. -/
theorem eventual {a : ℕ → ℕ} (h : FollowsRule a)
    (hfin : ¬ Set.Infinite {n : ℕ | partialXor a (n+1) = 2}) :
    ∃ C J : ℕ, 0 < C ∧ ∀ U : ℕ, ∀ᶠ k : ℕ in Filter.atTop,
      ((Finset.Ico (2^k) (2*2^k)).filter Nat.Prime).card ≤
        C * ((Finset.Ico (2^k) (2*2^k)).filter
          (fun q => Nat.Prime q ∧ Bad J U q)).card := by
  obtain ⟨B, hB, launches⟩ := Launch.bounded h hfin
  obtain ⟨J, hb⟩ := bound h hB
  refine ⟨8 * B, J, by omega, ?_⟩
  intro U
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (Bits.large (8*B))
  refine Filter.eventually_atTop.mpr ⟨max k₀ (max U B), ?_⟩
  intro k hk
  have hbig : B ≤ 2^k := (show B ≤ k by omega).trans (Nat.lt_two_pow_self.le)
  obtain ⟨N, src, hp, hf, hx⟩ := launches k hbig
  have hsector := hb U k N (by omega) hbig src hp hf hx
  unfold Count.sector at hsector
  have hlarge := hk₀ k (by omega)
  nlinarith only [hsector, hlarge]

end Combine
end

section
/-!
# Logarithmically weighted Dirichlet distribution

We use the continuous pole subtraction for von Mangoldt series from mathlib,
and remove the contribution of proper prime powers by a summable majorant.
-/

noncomputable section
open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
namespace AP

def wt (x : ℝ) (n : ℕ) := (x - 1) * (Real.log n / (n : ℝ) ^ x)

private theorem summable_res {m : ℕ} (a : ZMod m) {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => residueClass a n / (n : ℝ) ^ x) :=
  LSeries.summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hx

theorem summ {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => if n.Prime then wt x n else 0) := by
  refine (((summable_res (0 : ZMod 1) hx).mul_left (x - 1)).indicator
    {n : ℕ | n.Prime}).congr fun n => ?_
  by_cases hp : n.Prime
  · have hn : (n : ZMod 1) = 0 := Subsingleton.elim _ _
    simp [Set.indicator, hp, residueClass, hn, vonMangoldt_apply_prime hp, wt]
  · simp [Set.indicator, hp]

-- This equality follows the pole subtraction in mathlib's
-- ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound.
open Complex LSeries in
private theorem pole {m : ℕ} [NeZero m] {a : ZMod m} (ha : IsUnit a)
    {x : ℝ} (hx : 1 < x) :
    ∑' n, residueClass a n / (n : ℝ) ^ x =
      (LFunctionResidueClassAux a x).re + (m.totient : ℝ)⁻¹ / (x - 1) := by
  refine ofReal_injective ?_
  simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
    ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
  simp_rw [← LFunctionResidueClassAux_real ha hx,
    eqOn_LFunctionResidueClassAux ha <| Set.mem_ofPred.mpr (ofReal_re x ▸ hx),
    sub_add_cancel, LSeries, term]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · simp only [hn, residueClass_apply_zero, ofReal_zero, zero_div]
  · rfl

private theorem residue_limit {m : ℕ} [NeZero m] {a : ZMod m} (ha : IsUnit a) :
    Tendsto (fun x : ℝ => (x - 1) * ∑' n, residueClass a n / (n : ℝ) ^ x)
      (𝓝[>] 1) (𝓝 ((m.totient : ℝ)⁻¹)) := by
  have hc : ContinuousOn (fun x : ℝ => (LFunctionResidueClassAux a x).re) (Set.Ici 1) :=
    Complex.continuous_re.continuousOn.comp (t := Set.univ)
      (continuousOn_LFunctionResidueClassAux a) (fun ⦃x⦄ _ => trivial)
        |>.comp Complex.continuous_ofReal.continuousOn fun x hx => by
          exact (show 1 ≤ x from hx)
  have haux := ((hc 1 (show (1 : ℝ) ≤ 1 from le_rfl)).mono Set.Ioi_subset_Ici_self).tendsto
  have ht : Tendsto (fun x : ℝ => x - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (1 : ℝ))
      ((show Continuous (fun x : ℝ => x - 1) by fun_prop).tendsto 1))
  have hh := (ht.mul haux).add (tendsto_const_nhds (x := (m.totient : ℝ)⁻¹))
  simp only [zero_mul, zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 1 < x at hx
  rw [pole ha hx, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hx.ne')]


private def err {m : ℕ} (a : ZMod m) (x : ℝ) (n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ x

private theorem err_nonneg {m : ℕ} (a : ZMod m) (x : ℝ) (n : ℕ) : 0 ≤ err a x n := by
  unfold err
  positivity [residueClass_nonneg a n]

private theorem err_le {m : ℕ} (a : ZMod m) {x : ℝ} (hx : 1 < x) (n : ℕ) :
    err a x n ≤ (if n.Prime then 0 else residueClass a n) / n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [err]
  · refine div_le_div_of_nonneg_left (by positivity [residueClass_nonneg a n])
      (by exact_mod_cast hn) ?_
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.le

private theorem err_summ {m : ℕ} (a : ZMod m) {x : ℝ} (hx : 1 < x) :
    Summable (err a x) :=
  (summable_residueClass_non_primes_div a).of_nonneg_of_le (err_nonneg a x) (err_le a hx)

private theorem err_limit {m : ℕ} (a : ZMod m) :
    Tendsto (fun x : ℝ => (x - 1) * ∑' n, err a x n) (𝓝[>] 1) (𝓝 0) := by
  let c := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / n
  have h : Tendsto (fun x : ℝ => (x - 1) * c) (𝓝[>] 1) (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => x - 1) (𝓝[>] 1) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (1 : ℝ))
        ((show Continuous (fun x : ℝ => x - 1) by fun_prop).tendsto 1))
    simpa using ht.mul (tendsto_const_nhds (x := c))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_nonneg (sub_nonneg.mpr (le_of_lt (show 1 < x from hx)))
      (tsum_nonneg (err_nonneg a x))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change 1 < x at hx
    exact mul_le_mul_of_nonneg_left
      ((err_summ a hx).tsum_le_tsum (err_le a hx) (summable_residueClass_non_primes_div a))
      (sub_nonneg.mpr hx.le)

theorem equi {m : ℕ} [NeZero m] (a : ZMod m) (ha : IsUnit a) :
    Tendsto (fun x : ℝ => ∑' n : ℕ, if n.Prime ∧ (n : ZMod m) = a then wt x n else 0)
       (𝓝[>] 1) (𝓝 ((Nat.totient m : ℝ)⁻¹)) := by
  have h := (residue_limit ha).sub (err_limit a)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 1 < x at hx
  rw [← mul_sub, ← (summable_res a hx).tsum_sub (err_summ a hx), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases hp : n.Prime
  · by_cases he : (n : ZMod m) = a <;>
      simp [err, wt, residueClass, Set.indicator, hp, he, vonMangoldt_apply_prime hp]
  · simp [err, hp]

end AP
end
end

section
/-!
For any fixed nonzero integer shift, simultaneous invertibility of a residue
and its translate can be made arbitrarily sparse among invertible residues.
The proof uses finite CRT and divergence of the reciprocal-prime sum.
-/
namespace Sieve
open Finset
open scoped Classical

private noncomputable def pairs (d : ℤ) (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  univ.filter (fun a : ZMod m => IsUnit a ∧ IsUnit (a + (d : ZMod m)))

private lemma crt_count (d : ℤ) (m n : ℕ) [NeZero m] [NeZero n]
    (h : Nat.Coprime m n) :
    (pairs d (m*n)).card ≤ (pairs d m).card * (pairs d n).card := by
  let e := ZMod.chineseRemainder h
  rw [← card_product]
  apply Finset.card_le_card_of_injOn e _ e.injective.injOn
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := (mem_filter.mp hx).2
  have proj {k : ℕ} [NeZero k] (f : ZMod (m*n) →+* ZMod k) :
      f x ∈ pairs d k := by
    exact mem_filter.mpr ⟨mem_univ _, hx₁.map f, by simpa using hx₂.map f⟩
  exact mem_product.mpr
    ⟨proj ((RingHom.fst _ _).comp e.toRingHom), proj ((RingHom.snd _ _).comp e.toRingHom)⟩

private lemma prime_count (d : ℤ) (hd : d ≠ 0) (p : ℕ) [NeZero p]
    (hp : p.Prime) (hlarge : d.natAbs < p) :
    ((pairs d p).card : ℝ) ≤ (p : ℝ) - 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    exact fun h => hlarge.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) h)
  have hsub : pairs d p ⊆ ((univ : Finset (ZMod p)).erase 0).erase (-d) := by
    intro x hx
    obtain ⟨a,b⟩ := (mem_filter.mp hx).2
    have hxn : x ≠ -(d : ZMod p) := by
      intro he
      exact b.ne_zero (by rw [he, neg_add_cancel])
    exact mem_erase.mpr ⟨hxn, mem_erase.mpr ⟨a.ne_zero,mem_univ _⟩⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.mpr ⟨neg_ne_zero.mpr hne,mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at hcard
  have h2 := hp.two_le
  have hn : (pairs d p).card + 2 ≤ p := by omega
  have hr : ((pairs d p).card : ℝ) + 2 ≤ p := by exact_mod_cast hn
  linarith

private lemma prime_bound (d : ℤ) (hd : d ≠ 0) (p : ℕ) [NeZero p]
    (hp : p.Prime) (hlarge : d.natAbs < p) :
    ((pairs d p).card : ℝ) ≤
      Real.exp (-(1 / (p : ℝ))) * (p.totient : ℝ) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : 0 < (p : ℝ) := by linarith
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  apply (prime_count d hd p hp hlarge).trans
  calc (p : ℝ) - 2
    _ ≤ (-(1 / (p : ℝ)) + 1) * ((p : ℝ) - 1) := by field_simp; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith)

private lemma prod_bound (d : ℤ) (hd : d ≠ 0) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ d.natAbs < p) :
    ∃ (m : ℕ) (_ : NeZero m), m = ∏ p ∈ s, p ∧
      ((pairs d m).card : ℝ) ≤ Real.exp (-(∑ p ∈ s, 1 / (p : ℝ))) * (m.totient : ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, inferInstance, by simp, ?_⟩
    have hcard := Finset.card_le_univ (pairs d 1)
    rw [ZMod.card] at hcard
    simpa using (show ((pairs d 1).card : ℝ) ≤ 1 by exact_mod_cast hcard)
  | @insert p s hnot ih =>
    obtain ⟨hp, hlarge⟩ := hs p (mem_insert_self p s)
    have hrest (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    obtain ⟨m, hm, hmprod, hb⟩ := ih hrest
    let : NeZero p := ⟨hp.ne_zero⟩
    have hc : p.Coprime m := by
      rw [hmprod]
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp (hrest q hq).1).mpr (fun h => hnot (h ▸ hq))
    refine ⟨p*m, inferInstance, by rw [prod_insert hnot, hmprod], ?_⟩
    rw [sum_insert hnot, neg_add, Real.exp_add, Nat.totient_mul hc, Nat.cast_mul,
      mul_mul_mul_comm]
    have hc' : ((pairs d (p*m)).card : ℝ) ≤
        ((pairs d p).card : ℝ) * ((pairs d m).card : ℝ) := by
      exact_mod_cast crt_count d p m hc
    exact hc'.trans (mul_le_mul (prime_bound d hd p hp hlarge) hb (by positivity) (by positivity))

private lemma large_sum (k : ℕ) (b : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ k < p) ∧ b < ∑ p ∈ s, 1 / (p : ℝ) := by
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := b + ∑ p ∈ range (k+1), 1 / (p : ℝ)) ?_ ?_
  · intro n
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  intro s
  simp only [Set.indicator, Set.mem_ofPred_eq, ← sum_filter]
  let t := s.filter Nat.Prime
  change ∑ p ∈ t, 1 / (p : ℝ) ≤ _
  rw [← sum_filter_add_sum_filter_not t (fun p => k < p)]
  refine add_le_add (h _ ?_) (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity))
  · intro p hp
    obtain ⟨ht,hk⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp ht).2, hk⟩
  · intro p hp
    have hk := (mem_filter.mp hp).2
    exact mem_range.mpr (by omega)

/-- Finite local sieving for a nonzero shift. -/
theorem sparse (d : ℤ) (hd : d ≠ 0) (ε : ℝ) (he : 0 < ε) :
    ∃ (m : ℕ) (_ : NeZero m),
      (((Finset.univ : Finset (ZMod m)).filter (fun a : ZMod m => IsUnit a ∧ IsUnit (a + (d : ZMod m)))).card : ℝ)
        < ε * (Nat.totient m : ℝ) := by
  obtain ⟨s, hs, hsum⟩ := large_sum d.natAbs (-Real.log ε)
  obtain ⟨m, hm, _, h⟩ := prod_bound d hd s hs
  refine ⟨m, hm, h.trans_lt (mul_lt_mul_of_pos_right ?_ ?_)⟩
  · nth_rw 1 [← Real.exp_log he]
    exact Real.exp_lt_exp.mpr (by linarith)
  · exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)

end Sieve
end

section
open Filter Topology
open scoped Classical
noncomputable section
namespace Mass

def F (P : ℕ → Prop) (x : ℝ) (n : ℕ) : ℝ :=
  if n.Prime ∧ P n then AP.wt x n else 0

def mass (P : ℕ → Prop) (x : ℝ) := ∑' n, F P x n

def Cap (P : ℕ → Prop) (b : ℝ) : Prop :=
  ∀ c > b, ∀ᶠ x : ℝ in 𝓝[>] 1, mass P x < c

lemma wt_nn {x : ℝ} (hx : 1 < x) {n : ℕ} (hp : n.Prime) : 0 ≤ AP.wt x n := by
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast hp.one_le
  exact mul_nonneg (by linarith : 0 ≤ x - 1)
    (div_nonneg (Real.log_nonneg h) (by positivity))

lemma nn (P : ℕ → Prop) {x : ℝ} (hx : 1 < x) (n : ℕ) : 0 ≤ F P x n := by
  unfold F
  split
  · exact wt_nn hx (by tauto)
  · exact le_rfl

lemma sm (P : ℕ → Prop) {x : ℝ} (hx : 1 < x) : Summable (F P x) := by
  apply Summable.of_nonneg_of_le (nn P hx) _ (AP.summ hx)
  intro n
  by_cases h : n.Prime
  · simp only [F, h, true_and, ↓reduceIte]
    split
    · exact le_rfl
    · exact wt_nn hx h
  · simp [F,h]

lemma mono {P Q : ℕ → Prop} {b : ℝ} (hb : Cap Q b)
    (h : ∀ n : ℕ, n.Prime → P n → Q n) : Cap P b := by
  intro c hc
  filter_upwards [hb c hc, self_mem_nhdsWithin] with x hx hx'
  change 1 < x at hx'
  refine lt_of_le_of_lt ((sm P hx').tsum_le_tsum ?_ (sm Q hx')) hx
  intro n
  by_cases hp : n.Prime ∧ P n
  · simp [F, hp, h n hp.1 hp.2]
  · simpa only [F, if_neg hp] using nn Q hx' n

lemma union {P Q : ℕ → Prop} {b d : ℝ} (hb : Cap P b) (hd : Cap Q d) :
    Cap (fun n => P n ∨ Q n) (b + d) := by
  intro c hc
  let e := (c - b - d)/2
  have he : 0 < e := by dsimp [e]; linarith
  filter_upwards [hb (b+e) (by linarith), hd (d+e) (by linarith), self_mem_nhdsWithin]
    with x h₁ h₂ hx
  change 1 < x at hx
  have u : mass (fun n => P n ∨ Q n) x ≤ mass P x + mass Q x := by
    unfold mass
    rw [← (sm P hx).tsum_add (sm Q hx)]
    apply (sm _ hx).tsum_le_tsum _ ((sm P hx).add (sm Q hx))
    intro n
    by_cases hn : n.Prime
    · have hnn := wt_nn hx hn
      by_cases a : P n <;> by_cases b : Q n <;> simp [F,hn,a,b,hnn]
    · simp [F,hn]
  dsimp [e] at h₁ h₂
  linarith

lemma zero_union {P Q : ℕ → Prop} (h : Cap P 0) (g : Cap Q 0) :
    Cap (fun n => P n ∨ Q n) 0 := by simpa using union h g

lemma finite_union {ι : Type} (s : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ s, Cap (P i) 0) : Cap (fun n => ∃ i ∈ s, P i n) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro c hc
    exact Eventually.of_forall (fun x => by simpa [mass,F] using hc)
  | @insert i s hi ih =>
    have g := zero_union (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))
    simpa only [Finset.exists_mem_insert] using g

lemma finite (k : ℕ) : Cap (fun n => n ≤ k) 0 := by
  have step (n : ℕ) :
      Tendsto (fun x => F (fun m => m ≤ k) x n) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    by_cases hn : n.Prime ∧ n ≤ k
    · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn.1.pos
      have hpow : Tendsto (fun x : ℝ => (n : ℝ) ^ x) (𝓝[>] 1) (𝓝 ((n : ℝ) ^ (1 : ℝ))) :=
        (continuousAt_const.rpow continuousAt_id (Or.inl hn'.ne')).continuousWithinAt
      have ht := ((tendsto_nhdsWithin_of_tendsto_nhds (a := (1 : ℝ)) (s := Set.Ioi 1)
        tendsto_id).sub (tendsto_const_nhds (x := (1 : ℝ)))).mul
        ((tendsto_const_nhds (x := Real.log n)).div hpow (by positivity))
      simpa [F,hn,AP.wt,Function.id_def] using ht
    · simp [F, hn]
  have ht := tendsto_finsetSum (f := fun n x => F (fun m => m ≤ k) x n)
    (a := fun _ => (0 : ℝ)) (Finset.range (k+1)) (fun n _ => step n)
  simp only [Finset.sum_const_zero] at ht
  intro c hc
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with x hx
  unfold mass
  rw [tsum_eq_sum (s := Finset.range (k+1))]
  · exact hx
  · intro n hn
    have h : ¬ n ≤ k := by simp only [Finset.mem_range] at hn; omega
    simp [F,h]

lemma classes {m : ℕ} [NeZero m] (s : Finset (ZMod m)) (hu : ∀ a ∈ s, IsUnit a) :
    Cap (fun n => (n : ZMod m) ∈ s) (s.card / (Nat.totient m : ℝ)) := by
  let f (a : ZMod m) (x : ℝ) (n : ℕ) := F (fun i => (i : ZMod m) = a) x n
  have ht := tendsto_finsetSum (f := fun a x => ∑' n, f a x n)
    (a := fun _ => (Nat.totient m : ℝ)⁻¹) s (x := 𝓝[>] (1 : ℝ))
    (fun a ha => by
      apply (AP.equi a (hu a ha)).congr'
      filter_upwards with x
      apply tsum_congr
      intro n
      by_cases h : n.Prime ∧ (n : ZMod m) = a <;> simp only [f,F,h,if_false])
  simp only [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at ht
  intro c hc
  filter_upwards [ht.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with x hx hx'
  change 1 < x at hx'
  have hsum : ∀ a ∈ s, Summable (f a x) :=
    fun a _ => sm _ hx'
  change (∑ a ∈ s, ∑' n, f a x n) < c at hx
  rw [← Summable.tsum_finsetSum hsum] at hx
  refine lt_of_le_of_lt ((sm _ hx').tsum_le_tsum ?_ (summable_sum hsum)) hx
  intro n
  by_cases hn : n.Prime ∧ (n : ZMod m) ∈ s
  · have hh : F (fun j => (j : ZMod m) ∈ s) x n = f (n : ZMod m) x n := by
      simp [F, f, hn.1, hn.2]
    rw [hh]
    exact Finset.single_le_sum (f := fun a => f a x n) (fun _ _ => nn _ hx' _) hn.2
  · rw [F, if_neg hn]
    exact Finset.sum_nonneg (fun _ _ => nn _ hx' _)

lemma large_unit {m n : ℕ} [NeZero m] (h : m < n) (p : n.Prime) : IsUnit (n : ZMod m) := by
  rw [ZMod.isUnit_iff_coprime, p.coprime_iff_not_dvd]
  exact fun h' => h.not_ge (Nat.le_of_dvd (NeZero.pos m) h')

lemma pair_zero (d : ℤ) (hd : d ≠ 0) :
    Cap (fun n => ∃ p : ℕ, p.Prime ∧ (p : ℤ) = n + d) 0 := by
  intro ε he
  obtain ⟨m, hm, hs⟩ := Sieve.sparse d hd ε he
  let s := (Finset.univ : Finset (ZMod m)).filter
    (fun a : ZMod m => IsUnit a ∧ IsUnit (a + (d : ZMod m)))
  have hu : ∀ a ∈ s, IsUnit a := fun _ ha => (Finset.mem_filter.mp ha).2.1
  have hbound : Cap (fun n => ∃ p : ℕ, p.Prime ∧ (p : ℤ) = n + d)
      (0 + s.card / (Nat.totient m : ℝ)) := by
    apply mono (union (finite (m+d.natAbs)) (classes s hu))
    rintro n pn ⟨p, hp, heq⟩
    refine or_iff_not_imp_left.mpr fun h => ?_
    have hn : m < n := by omega
    have hmp : m < p := by omega
    have e : (p : ZMod m) = (n : ZMod m) + (d : ZMod m) := by
      have hh := congrArg (fun i : ℤ => (i : ZMod m)) heq
      simpa using hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, large_unit hn pn,
      e ▸ large_unit hmp hp⟩
  apply hbound
  rw [zero_add, gt_iff_lt, div_lt_iff₀ (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m) : (0 : ℝ) < m.totient)]
  exact hs

lemma close_zero (M : ℕ) (hM : M ≠ 0) :
    Cap (fun n => ∃ p : ℕ, p.Prime ∧ p ≠ n ∧ p / M = n / M) 0 := by
  let s := (Finset.Icc (-(M : ℤ)) M).erase 0
  have h := finite_union s (fun d n => ∃ p : ℕ, p.Prime ∧ (p : ℤ) = n + d)
    (fun d hd => pair_zero d (Finset.mem_erase.mp hd).1)
  apply mono h
  rintro n _ ⟨p, hp, hne, hq⟩
  refine ⟨(p : ℤ) - n, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ?_⟩, p, hp, by omega⟩
  have h₁ := Nat.mod_lt n (Nat.pos_of_ne_zero hM)
  have h₂ := Nat.mod_lt p (Nat.pos_of_ne_zero hM)
  have h₃ := Nat.mod_add_div p M
  rw [hq] at h₃
  have h₄ := Nat.mod_add_div n M
  omega

lemma residue_cap (J U : ℕ) :
    Cap (fun n => n % 2^U < 2^J) (((2 : ℝ)^J) / (Nat.totient (2^U) : ℝ)) := by
  let m := 2^U
  have hm : 0 < m := by unfold m; positivity
  let : NeZero m := ⟨hm.ne'⟩
  let s := (Finset.univ : Finset (ZMod m)).filter (fun a => IsUnit a ∧ a.val < 2^J)
  have hcard : s.card ≤ 2^J := by
    rw [← Finset.card_range (2^J)]
    apply Finset.card_le_card_of_injOn (fun a : ZMod m => a.val)
    · intro a ha
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2.2
    · intro a _ b _ hab
      simpa using congrArg (fun n : ℕ => (n : ZMod m)) hab
  have h : Cap (fun n => n % 2^U < 2^J) (0 + s.card / (Nat.totient m : ℝ)) := by
    apply mono (union (finite m) (classes s (fun _ ha => (Finset.mem_filter.mp ha).2.1)))
    intro n hp hn
    refine or_iff_not_imp_left.mpr fun h => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, large_unit (by omega) hp, ?_⟩
    rw [ZMod.val_natCast]
    exact hn
  intro c hc
  apply h c
  rw [zero_add]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)) hc

theorem thin (J : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ U : ℕ, ∀ᶠ x : ℝ in 𝓝[>] 1,
      mass (fun n => n % 2^U < 2^J ∨
        ∃ p : ℕ, p.Prime ∧ p ≠ n ∧ p / 2^U = n / 2^U) x < ε := by
  obtain ⟨u, hu⟩ := exists_pow_lt_of_lt_one (div_pos he (by positivity : (0 : ℝ) < 2^J))
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨u+1, union (residue_cap J (u+1)) (close_zero (2^(u+1)) (by positivity)) ε ?_⟩
  rw [add_zero, Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp only [Nat.add_sub_cancel, Nat.reduceSub, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [inv_pow, lt_div_iff₀ (by positivity)] at hu
  rw [div_eq_mul_inv, mul_comm]
  exact hu
end Mass
end
end

section
/-!
# From dyadic block counts to logarithmic prime density

The weights on one block differ by a factor of at most eight for 1 < x ≤ 2.
Only an initial finite segment is lost, and its contribution tends to zero.
-/

open Filter Topology
namespace Dyadic

private theorem block_weight {n H : ℕ} (hH : 2 ≤ H) (hn : n ∈ Finset.Ico H (2*H))
    {x : ℝ} (hx : 1 < x) (hx' : x ≤ 2) :
    let L := (x-1) * (Real.log H / (4 * (H : ℝ)^x))
    L ≤ AP.wt x n ∧ AP.wt x n ≤ 8 * L := by
  obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
  have h₂ : (2:ℝ) ≤ H := by exact_mod_cast hH
  have hp : (0:ℝ) < H := by linarith
  have h₁ : (H:ℝ) ≤ n := by exact_mod_cast hn₁
  have hn' : (0:ℝ) < n := hp.trans_le h₁
  have h₃ : (n:ℝ) ≤ 2 * H := by exact_mod_cast hn₂.le
  have hlo : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  have hlog : Real.log n ≤ 2 * Real.log H := by
    calc
      _ ≤ Real.log (2 * (H:ℝ)) := Real.log_le_log hn' h₃
      _ = Real.log 2 + Real.log H := Real.log_mul (by norm_num) hp.ne'
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) h₂]
  have hpow : (n:ℝ)^x ≤ 4 * (H:ℝ)^x := by
    calc
      _ ≤ (2 * (H:ℝ))^x := Real.rpow_le_rpow hn'.le h₃ (by linarith)
      _ = (2:ℝ)^x * (H:ℝ)^x := Real.mul_rpow (by norm_num) hp.le
      _ ≤ _ := by
        gcongr
        calc
          (2:ℝ)^x ≤ (2:ℝ)^(2:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hx'
          _ = 4 := by rw [Real.rpow_two]; norm_num
  have hx0 : 0 ≤ x-1 := by linarith
  dsimp only [AP.wt]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hx0
    exact div_le_div₀ (hlo.trans (Real.log_le_log hp h₁)) (Real.log_le_log hp h₁) (by positivity) hpow
  · calc
      _ ≤ (x-1) * (2 * Real.log H / (H:ℝ)^x) := by
        apply mul_le_mul_of_nonneg_left _ hx0
        exact div_le_div₀ (by positivity) hlog (by positivity) (Real.rpow_le_rpow hp.le h₁ (by linarith))
      _ = _ := by ring

private theorem block_bound (bad : ℕ → Prop) [DecidablePred bad] {C H : ℕ}
    (hH : 2 ≤ H)
    (hc : ((Finset.Ico H (2*H)).filter Nat.Prime).card ≤
      C * ((Finset.Ico H (2*H)).filter (fun q => Nat.Prime q ∧ bad q)).card)
    {x : ℝ} (hx : 1 < x) (hx' : x ≤ 2) :
    (∑ n ∈ Finset.Ico H (2*H), if n.Prime then AP.wt x n else 0) ≤
    8 * (C:ℝ) * ∑ n ∈ Finset.Ico H (2*H), if n.Prime ∧ bad n then AP.wt x n else 0 := by
  let L := (x-1) * (Real.log H / (4 * (H:ℝ)^x))
  let S := (Finset.Ico H (2*H)).filter Nat.Prime
  let T := (Finset.Ico H (2*H)).filter (fun q => Nat.Prime q ∧ bad q)
  have h₀ : 0 ≤ L := by
    have : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH.trans' (by decide : 1 ≤ 2))
    unfold L
    have : 0 < x - 1 := sub_pos.mpr hx
    positivity
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  calc
    ∑ n ∈ S, AP.wt x n ≤ ∑ _n ∈ S, 8 * L := by
      exact Finset.sum_le_sum fun _ hn => (block_weight hH (Finset.mem_filter.mp hn).1 hx hx').2
    _ = (S.card : ℝ) * (8 * L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((C * T.card : ℕ):ℝ) * (8 * L) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = 8 * (C:ℝ) * ∑ _n ∈ T, L := by
      rw [Nat.cast_mul, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ 8 * (C:ℝ) * ∑ n ∈ T, AP.wt x n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun _ hn => (block_weight hH (Finset.mem_filter.mp hn).1 hx hx').1

private theorem wt_nonneg {x : ℝ} (hx : 1 < x) {p : ℕ} (hp : p.Prime) :
    0 ≤ AP.wt x p := by
  have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have : 0 < x - 1 := sub_pos.mpr hx
  unfold AP.wt
  positivity

private theorem range_bound (bad : ℕ → Prop) [DecidablePred bad] (C : ℕ)
    {K : ℕ} (hK : 1 ≤ K)
    (hc : ∀ k : ℕ, K ≤ k → ((Finset.Ico (2^k) (2*2^k)).filter Nat.Prime).card ≤
      C * ((Finset.Ico (2^k) (2*2^k)).filter (fun q => Nat.Prime q ∧ bad q)).card)
    {x : ℝ} (hx : 1 < x) (hx' : x ≤ 2) (k : ℕ) (hk : K ≤ k) :
    (∑ n ∈ Finset.range (2^k), if n.Prime then AP.wt x n else 0) ≤
    (x-1) * (∑ n ∈ Finset.range (2^K), Real.log n) +
    8 * (C:ℝ) * ∑ n ∈ Finset.range (2^k), if n.Prime ∧ bad n then AP.wt x n else 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    apply le_add_of_le_of_nonneg
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have hlog : 0 ≤ Real.log n := by
        by_cases hn : n = 0
        · simp [hn]
        exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      split_ifs with hp
      · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx.le)
        apply div_le_self hlog
        exact Real.one_le_rpow (by exact_mod_cast hp.one_le) (by linarith)
      · exact mul_nonneg (sub_nonneg.mpr hx.le) hlog
    · apply mul_nonneg (by positivity)
      refine Finset.sum_nonneg fun n _ => ?_
      split_ifs with hn
      · exact wt_nonneg hx hn.1
      · exact le_rfl
  | succ k hk ih =>
    have hlo : 2 ≤ (2:ℕ)^k := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (hK.trans hk))
    have hhi : 2^k ≤ (2:ℕ) * 2^k := by omega
    rw [pow_succ', ← Finset.sum_range_add_sum_Ico _ hhi, ← Finset.sum_range_add_sum_Ico _ hhi]
    rw [_root_.mul_add, ← _root_.add_assoc]
    exact add_le_add ih (block_bound bad hlo (hc k hk) hx hx')

private theorem total : Tendsto
    (fun x : ℝ => ∑' n : ℕ, if n.Prime then AP.wt x n else 0) (𝓝[>] 1) (𝓝 (1 : ℝ)) := by
  have hz (n : ℕ) : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  simpa only [hz, and_true, Nat.totient_one, Nat.cast_one, inv_one] using
    (AP.equi (1 : ZMod 1) isUnit_one)

theorem transfer (bad : ℕ → Prop) [DecidablePred bad] (C : ℕ)
    (h : ∀ᶠ k : ℕ in atTop, ((Finset.Ico (2^k) (2*2^k)).filter Nat.Prime).card ≤
      C * ((Finset.Ico (2^k) (2*2^k)).filter (fun q => Nat.Prime q ∧ bad q)).card) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, 1/2 ≤
      (8 * (C : ℝ)) * ∑' q : ℕ, if q.Prime ∧ bad q then AP.wt x q else 0 := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 1))
  let A := ∑ n ∈ Finset.range (2^K), Real.log n
  have hsmall : Tendsto (fun x : ℝ => (x-1)*A) (𝓝[>] 1) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [sub_self, zero_mul] using (hi.sub_const 1).mul_const A
  have hmain := (total.sub hsmall).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1-0 by norm_num))
  have hupp : ∀ᶠ x : ℝ in 𝓝[>] 1, x ≤ 2 :=
    ((gt_mem_nhds (show (1 : ℝ) < 2 by norm_num) : ∀ᶠ x : ℝ in 𝓝 1, x < 2).filter_mono
      nhdsWithin_le_nhds).mono fun _ hx => hx.le
  filter_upwards [self_mem_nhdsWithin, hupp, hmain] with x hx hx' hmain'
  change 1 < x at hx
  let f (n : ℕ) := if n.Prime then AP.wt x n else 0
  let g (n : ℕ) := if n.Prime ∧ bad n then AP.wt x n else 0
  change 1/2 < (∑' n, f n) - (x-1)*A at hmain'
  have hg (n : ℕ) : 0 ≤ g n := by
    unfold g
    split_ifs with hp
    · exact wt_nonneg hx hp.1
    · exact le_rfl
  have sg : Summable g := by
    apply Summable.of_nonneg_of_le hg _ (AP.summ hx)
    intro n
    unfold g
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact False.elim (h₂ h₁.1)
    · exact wt_nonneg hx h₂
    · exact le_rfl
  have hlim : Tendsto (fun k : ℕ => ∑ n ∈ Finset.range (2^k), f n)
      atTop (𝓝 (∑' n, f n)) :=
    (AP.summ hx).hasSum.tendsto_sum_nat.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  have bound : (∑' n, f n) ≤ (x-1)*A + 8 * (C:ℝ) * ∑' n, g n := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop K] with k hk
    exact le_trans (range_bound bad C (hK K le_rfl).2 (fun i hi => (hK i hi).1) hx hx' k hk)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sg.sum_le_tsum (Finset.range (2^k)) fun n _ => hg n) (by positivity)))
  change 1/2 ≤ 8 * (C : ℝ) * ∑' n, g n
  linarith only [hmain', bound]

end Dyadic
end

section
open Filter Topology
open scoped Classical

/-- Positive proportions on all large dyadic blocks preclude arbitrarily
small weighted densities. -/
theorem Dyadic.impossible (B : ℕ → ℕ → Prop) (C : ℕ) (hc : 0 < C)
    (h : ∀ U : ℕ, ∀ᶠ k : ℕ in atTop,
      ((Finset.Ico (2^k) (2*2^k)).filter Nat.Prime).card ≤
        C * ((Finset.Ico (2^k) (2*2^k)).filter (fun q => Nat.Prime q ∧ B U q)).card)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ U : ℕ, ∀ᶠ x : ℝ in 𝓝[>] 1,
      (∑' q : ℕ, if q.Prime ∧ B U q then AP.wt x q else 0) < ε) : False := by
  have hp : 0 < 8 * (C:ℝ) := by positivity
  obtain ⟨U, hh⟩ := hu ((1/2)/(8 * C)) (by positivity)
  obtain ⟨x, hx, hx'⟩ := ((Dyadic.transfer (B U) C (h U)).and hh).exists
  exact (not_lt_of_ge hx) ((lt_div_iff₀' hp).mp hx')
end

theorem recurrent {a : ℕ → ℕ} (h : FollowsRule a) :
    Set.Infinite {n : ℕ | partialXor a (n+1) = 2} := by
  by_contra hfin
  obtain ⟨C, J, hc, he⟩ := Combine.eventual h hfin
  exact Dyadic.impossible (Combine.Bad J) C hc he (Mass.thin J)

theorem result : type_of% @OMA.S_oeis_a292389.main :=
  ⟨walk, walk_rule, recurrent walk_rule⟩

end LDJAI292389

theorem OMA.solution : type_of% @OMA.S_oeis_a292389.main := LDJAI292389.result
