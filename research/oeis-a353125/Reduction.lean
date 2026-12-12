import Mathlib

/-!
# OEIS A353125: conjecture on multiplicities versus prime partitions

Source: https://oeis.org/A353125

Credit: @max-otc

Sequence: a(1)=2. If a(n) is novel (not among a(1..n-1)), a(n+1)=sopfr(a(n)) (sum of prime factors with multiplicity); otherwise a(n+1)=k*a(n), where k is the number of j in 1..n with a(j)=a(n).
Claim: let M(m) be the number of indices n ≥ 1 with a(n)=m, and let A000607(m) be the number of partitions of m into prime parts. For composite m in {6,9,15,25,35,49,77,121,143,169}, M(m) = A000607(m); for every other composite m, M(m) > A000607(m).
Conventions: offset 1; M is the Set.encard of the index set, in ℕ∞; composite means 1 < m and m not prime.
-/

namespace OMA.S_oeis_a353125

/-- One step on the reversed history list (head is the latest term). -/
def step (l : List ℕ) : List ℕ :=
  match l with
  | [] => [2]
  | x :: t => (if x ∈ t then l.count x * x else x.primeFactorsList.sum) :: l

/-- Reversed list of the first n+1 terms. -/
def terms (n : ℕ) : List ℕ := Nat.rec [2] (fun _ l => step l) n

/-- The sequence a(n), n ≥ 1. -/
def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- A000607: number of partitions of n into prime parts. -/
def A000607 (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ i ∈ p.parts, i.Prime)).card

/-- Multiplicity of m in the sequence. -/
noncomputable def M (m : ℕ) : ℕ∞ := {n : ℕ | 1 ≤ n ∧ a n = m}.encard

end OMA.S_oeis_a353125

namespace OMA.S_oeis_a353125
open Set
noncomputable section

def v (n : ℕ) := a (n+1)
def prev : ℕ → List ℕ
 | 0 => []
 | n+1 => terms n

theorem unwind (n : ℕ) : terms n = v n :: prev n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : terms (n+1) = step (terms n) := rfl
    change terms (n+1) = (terms (n+1)).headD 0 :: terms n
    rw [h, ih]
    rfl

theorem next_v (n : ℕ) : v (n+1) =
    if v n ∈ prev n then ((prev n).count (v n) + 1) * v n
    else (v n).primeFactorsList.sum := by
  change (step (terms n)).headD 0 = _
  rw [unwind]
  simp [step]

theorem earlier (n x : ℕ) : x ∈ prev n ↔ ∃ j < n, v j = x := by
  induction n with
  | zero => simp [prev]
  | succ n ih =>
    rw [prev, unwind, List.mem_cons, ih]
    constructor
    · rintro (e|⟨j,hj,e⟩)
      · exact ⟨n, Nat.lt_succ_self _, e.symm⟩
      · exact ⟨j, by omega, e⟩
    · rintro ⟨j,hj,e⟩
      by_cases h : j = n
      · subst j; exact Or.inl e.symm
      · exact Or.inr ⟨j,by omega,e⟩

def pp (m : ℕ) : Finset (Nat.Partition m) :=
  Finset.univ.filter fun p => ∀ i ∈ p.parts, i.Prime
def hit (m : ℕ) : Set (Nat.Partition m) :=
  {p | p ∈ pp m ∧ ∃ n, v n = p.parts.prod}
def reps (m : ℕ) : Set ℕ :=
  {i | v i ∈ prev i ∧ v (i+1) = m}
def news (m : ℕ) : Set ℕ :=
  {i | v i ∉ prev i ∧ v (i+1) = m}

theorem pp_spec {m : ℕ} {p : Nat.Partition m} (hp : p ∈ pp m) :
    (↑(p.parts.prod).primeFactorsList : Multiset ℕ) = p.parts := by
  have h : ∀ i ∈ p.parts, i.Prime := (Finset.mem_filter.mp hp).2
  have he : p.parts.toList.prod = p.parts.prod := by simp
  have hh := Nat.primeFactorsList_unique he (by simpa using h)
  exact (Multiset.coe_eq_coe.mpr hh.symm).trans (Multiset.coe_toList _)

theorem pos_v (n : ℕ) : 1 < v n := by
  induction n with
  | zero => exact Nat.lt_succ_self 1
  | succ n ih =>
    rw [next_v]
    split
    · exact lt_of_lt_of_le ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ((Nat.primeFactorsList_ne_nil _).mpr ih)
      exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactorsList hx).one_lt
        (List.single_le_sum (fun _ _ => Nat.zero_le _) x hx)

theorem novel_card (m : ℕ) : (news m).encard = (hit m).encard := by
  let f : Nat.Partition m → ℕ := fun p => p.parts.prod
  have fi : InjOn f (hit m) := by
    intro p hp q hq he
    apply Nat.Partition.ext
    rw [← pp_spec hp.1, ← pp_spec hq.1]
    change f p = f q at he
    exact congrArg (fun k : ℕ => (↑k.primeFactorsList : Multiset ℕ)) he
  have vi : InjOn v (news m) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hj.1 ((earlier _ _).mpr ⟨i,h,e⟩))
    · exact h
    · exact False.elim (hi.1 ((earlier _ _).mpr ⟨j,h,e.symm⟩))
  have same : v '' news m = f '' hit m := by
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      have h := hi.2
      rw [next_v, if_neg hi.1] at h
      let p : Nat.Partition m := ⟨↑(v i).primeFactorsList, fun {_} hx =>
        (Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp hx)).pos, by simpa using h⟩
      have he : f p = v i := by
        change (↑(v i).primeFactorsList : Multiset ℕ).prod = _
        simpa using Nat.prod_primeFactorsList (show v i ≠ 0 by have := pos_v i; omega)
      refine ⟨p, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ⟨i, he.symm⟩⟩, he⟩
      intro k hk
      exact Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp hk)
    · rintro ⟨p,⟨hp,hex⟩,rfl⟩
      let i := Nat.find hex
      have he : v i = p.parts.prod := Nat.find_spec hex
      have hn : v i ∉ prev i := by
        intro h
        obtain ⟨j,hj,ej⟩ := (earlier _ _).mp h
        exact Nat.find_min hex hj (ej.trans he)
      refine ⟨i,⟨hn,?_⟩,he⟩
      rw [next_v, if_neg hn, he]
      have hs := congrArg Multiset.sum (pp_spec hp)
      simpa [p.parts_sum] using hs
  rw [← vi.encard_image, ← fi.encard_image, same]

/-- Exact balance at every vertex other than the initial seed. -/
theorem balance {m : ℕ} (hm : m ≠ 2) :
    M m = (hit m).encard + (reps m).encard := by
  let f : ℕ → ℕ := fun i => i+2
  have hf : InjOn f (news m ∪ reps m) := by
    intro i hi j hj h
    exact Nat.add_right_cancel h
  have dis : Disjoint (news m) (reps m) :=
    Set.disjoint_left.mpr fun _ ha hb => ha.1 hb.1
  have eq : {n : ℕ | 1 ≤ n ∧ a n = m} = f '' (news m ∪ reps m) := by
    ext n
    constructor
    · rintro ⟨hn,ha⟩
      match n with
      | 0 => omega
      | 1 => exact False.elim (hm ha.symm)
      | i+2 =>
        refine ⟨i,?_,rfl⟩
        by_cases h : v i ∈ prev i
        · exact Or.inr ⟨h,ha⟩
        · exact Or.inl ⟨h,ha⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨by show 1 ≤ i+2; omega,hi.elim (fun h => h.2) (fun h => h.2)⟩
  unfold M
  rw [eq,hf.encard_image,Set.encard_union_eq dis,novel_card]

end
end OMA.S_oeis_a353125

namespace OMA.S_oeis_a353125
open Set
noncomputable section

theorem pp_bound (m : ℕ) : (hit m).encard ≤ (A000607 m : ℕ∞) := by
  have h : hit m ⊆ (pp m : Set (Nat.Partition m)) := fun _ hx => hx.1
  exact (Set.encard_le_encard h).trans_eq (Set.encard_coe_eq_coe_finsetCard _)

theorem count_mono (x : ℕ) : Monotone (fun n => (prev n).count x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [prev,unwind]
  exact List.count_le_count_cons

theorem rep_eq {m i : ℕ} (h : i ∈ reps m) :
    ((prev i).count (v i) + 1) * v i = m := by
  have e := h.2
  rwa [next_v,if_pos h.1] at e

theorem rep_lt {m i : ℕ} (h : i ∈ reps m) : v i < m := by
  have hp := pos_v i
  have hc := List.count_pos_iff.mpr h.1
  rw [← rep_eq h, Nat.succ_mul]
  exact Nat.lt_add_of_pos_left (Nat.mul_pos hc (by omega))

theorem count_strict {i j : ℕ} (h : i < j) :
    (prev i).count (v i) < (prev j).count (v i) := by
  have hs : (prev (i+1)).count (v i) ≤ (prev j).count (v i) := count_mono _ h
  rw [prev, unwind, List.count_cons_self] at hs
  exact hs

theorem reps_inj (m : ℕ) : InjOn v (reps m) := by
  intro i hi j hj e
  have hh := (rep_eq hi).trans (rep_eq hj).symm
  rw [← e] at hh
  have he := Nat.eq_of_mul_eq_mul_right (show 0 < v i by have := pos_v i; omega) hh
  rcases lt_trichotomy i j with h|h|h
  · have := count_strict h
    omega
  · exact h
  · have hh' := count_strict h
    rw [e] at he
    omega

theorem finite_bound {m : ℕ} (hm : m ≠ 2) :
    M m ≤ (A000607 m : ℕ∞) + m := by
  rw [balance hm]
  refine add_le_add (pp_bound _) ?_
  have sub : MapsTo v (reps m) (Finset.range m : Set ℕ) :=
    fun _ h => Finset.mem_range.mpr (rep_lt h)
  simpa only [Set.encard_coe_eq_coe_finsetCard, Finset.card_range] using Set.encard_le_encard_of_injOn sub (reps_inj m)

theorem prime_bound {p : ℕ} (h : p.Prime) (hp : p ≠ 2) :
    M p ≤ (A000607 p : ℕ∞) := by
  have he : reps p = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    have d : v i ∣ p := ⟨_, (rep_eq hi).symm.trans (Nat.mul_comm _ _)⟩
    rcases (Nat.dvd_prime h).mp d with e|e
    · exact (pos_v i).ne e.symm
    · exact (rep_lt hi).ne e
  rw [balance hp, he, Set.encard_empty, add_zero]
  exact pp_bound _

def Covered (m : ℕ) := ∀ p ∈ pp m, ∃ i, v i = (p : Nat.Partition m).parts.prod

theorem exact_if_covered {m : ℕ} (hm : m ≠ 2) (hc : Covered m) :
    M m = (A000607 m : ℕ∞) + (reps m).encard := by
  have eq : hit m = ↑(pp m) :=
    Set.Subset.antisymm (fun _ h => h.1) (fun p h => ⟨h,hc p h⟩)
  rw [balance hm, eq, Set.encard_coe_eq_coe_finsetCard]
  rfl

theorem excess_iff {m : ℕ} (hm : m ≠ 2) (hc : Covered m) :
    M m > (A000607 m : ℕ∞) ↔ (reps m).Nonempty := by
  rw [exact_if_covered hm hc, gt_iff_lt, ← Set.encard_pos]
  simpa using (ENat.add_lt_add_iff_left (m := (reps m).encard) (n := 0)
    (ENat.natCast_lt_top (A000607 m)).ne)

theorem count_prefix_eq (x k : ℕ) : (↑((prev k).count x) : ℕ∞) =
    {i : ℕ | 1 ≤ i ∧ i ≤ k ∧ a i = x}.encard := by
  let S (n : ℕ) := {i : ℕ | 1 ≤ i ∧ i ≤ n ∧ a i = x}
  have he (n : ℕ) : (↑((prev n).count x) : ℕ∞) = (S n).encard := by
    induction n with
    | zero =>
      have h : S 0 = ∅ := by ext i; simp [S]; omega
      simp [h,prev]
    | succ n ih =>
      rw [prev, unwind]
      by_cases hv : v n = x
      · have eq : S (n+1) = insert (n+1) (S n) := by
          ext i
          change (1 ≤ i ∧ i ≤ n+1 ∧ a i = x) ↔ i = n+1 ∨ (1 ≤ i ∧ i ≤ n ∧ a i = x)
          change a (n+1) = x at hv
          by_cases h : i = n+1
          · simp [h,hv]
          · omega
        have hm : n+1 ∉ S n := fun h => (Nat.not_succ_le_self _) h.2.1
        rw [eq, Set.encard_insert_of_notMem hm, hv, List.count_cons_self, Nat.cast_add, ih, Nat.cast_one]
      · have eq : S (n+1) = S n := by
          ext i
          change (1 ≤ i ∧ i ≤ n+1 ∧ a i = x) ↔ (1 ≤ i ∧ i ≤ n ∧ a i = x)
          change a (n+1) ≠ x at hv
          by_cases h : i = n+1
          · simp [h,hv]
          · omega
        rw [eq, List.count_cons_of_ne hv, ih]
  exact he k

theorem prefix_bound (x k : ℕ) : (↑((prev k).count x) : ℕ∞) ≤ M x := by
  have he := count_prefix_eq x k
  rw [he]
  exact Set.encard_le_encard fun _ h => ⟨h.1,h.2.2⟩

theorem visits_le (i : ℕ) : (↑((prev i).count (v i) + 1) : ℕ∞) ≤ M (v i) := by
  have h := prefix_bound (v i) (i+1)
  rwa [prev,unwind,List.count_cons_self] at h

theorem seed_bound : M 2 ≤ (A000607 2 : ℕ∞) + 1 := by
  have hs : {n : ℕ | 1 ≤ n ∧ a n = 2} ⊆ ((fun i => i+2) '' news 2) ∪ {1} := by
    rintro (_|_|i) ⟨hn,hv⟩
    · omega
    · exact Or.inr rfl
    · refine Or.inl ⟨i,⟨?_,hv⟩,rfl⟩
      intro h
      have := rep_lt (m:=2) (i:=i) ⟨h,hv⟩
      have := pos_v i
      omega
  refine (Set.encard_le_encard hs).trans ((Set.encard_union_le _ _).trans (add_le_add ?_ ?_))
  · exact (Set.encard_image_le _ _).trans ((novel_card 2).le.trans (pp_bound 2))
  · exact (Set.encard_singleton _).le

theorem exact_without_repeats {m : ℕ} (hm : m ≠ 2) (hr : reps m = ∅) :
    M m = (A000607 m : ℕ∞) ↔ Covered m := by
  constructor
  · intro h
    rw [balance hm,hr,Set.encard_empty,add_zero] at h
    have sub : hit m ⊆ (pp m : Set (Nat.Partition m)) := fun _ hx => hx.1
    have eq := ((pp m).finite_toSet.subset sub).eq_of_subset_of_encard_le sub
      ((Set.encard_coe_eq_coe_finsetCard _).le.trans h.ge)
    intro p hp
    exact (show p ∈ hit m from eq.symm ▸ (show p ∈ (pp m : Set _) from hp)).2
  · intro h
    rw [exact_if_covered hm h,hr,Set.encard_empty,add_zero]
end
end OMA.S_oeis_a353125

namespace OMA.S_oeis_a353125

/-- Enumerate nondecreasing prime partitions, stopping once fuel runs out. -/
def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, m => if m = 0 then [[]] else []
  | b+1, lo, m =>
    if m = 0 then [[]] else
    (List.range (m+1)).flatMap fun x =>
      if lo ≤ x ∧ x.Prime then (parts b x (m-x)).map (x :: ·) else []

theorem enum_complete (l : List ℕ) (b lo m : ℕ)
    (hs : l.Pairwise (· ≤ ·)) (hp : ∀ x ∈ l, lo ≤ x ∧ x.Prime)
    (he : l.sum = m) (hb : m ≤ b) : l ∈ parts b lo m := by
  induction b generalizing l lo m with
  | zero =>
    have hz : m = 0 := by omega
    rw [hz] at he ⊢
    cases l with
    | nil => simp [parts]
    | cons x xs =>
      have := (hp x (by simp)).2.one_lt
      rw [List.sum_cons] at he
      omega
  | succ b ih =>
    cases l with
    | nil => simp at he; subst m; simp [parts]
    | cons x xs =>
      rw [List.sum_cons] at he
      have h := hp x (by simp)
      have := h.2.one_lt
      rw [parts, if_neg (show m ≠ 0 by omega), List.mem_flatMap]
      refine ⟨x,List.mem_range.mpr (by omega),?_⟩
      rw [if_pos h, List.mem_map]
      refine ⟨xs,ih xs x _ (List.pairwise_cons.mp hs).2 ?_ (by omega) (by omega),rfl⟩
      intro y hy
      exact ⟨(List.pairwise_cons.mp hs).1 _ hy,(hp y (by simp [hy])).2⟩

theorem enum_cap (m : ℕ) : A000607 m ≤ (parts m 2 m).length := by
  let f : Nat.Partition m → List ℕ := fun p => p.parts.sort (· ≤ ·)
  have h : Set.MapsTo f (pp m : Set (Nat.Partition m)) ((parts m 2 m).toFinset : Set _) := by
    intro p hp
    apply List.mem_toFinset.mpr
    apply enum_complete _ _ _ _ (Multiset.pairwise_sort _ _)
    · intro x hx
      have hh := (Finset.mem_filter.mp (show p ∈ pp m from hp)).2 x
        ((Multiset.mem_sort _).mp hx)
      exact ⟨hh.two_le,hh⟩
    · have e := congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≤ ·))
      simpa only [Multiset.sum_coe, Nat.Partition.parts_sum] using e
    · exact le_rfl
  have hi : Set.InjOn f (pp m : Set _) := by
    intro p hp q hq he
    apply Nat.Partition.ext
    simpa only [f, Multiset.sort_eq] using congrArg (fun l : List ℕ => (↑l : Multiset ℕ)) he
  exact (Finset.card_le_card_of_injOn f h hi).trans (List.toFinset_card_le _)

set_option maxHeartbeats 8000000

def cap (n : ℕ) := (parts n 2 n).length + if n = 2 then 1 else 0

theorem pcap {n : ℕ} (h : n.Prime) : M n ≤ (cap n : ℕ∞) := by
  have e : (A000607 n : ℕ∞) ≤ ((parts n 2 n).length : ℕ∞) := Nat.cast_le.mpr (enum_cap n)
  unfold cap
  rw [Nat.cast_add]
  by_cases he : n = 2
  · subst n
    simpa using seed_bound.trans (add_le_add_left e 1)
  · simpa [he] using (prime_bound h he).trans e

theorem no_return {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (a : cap p < q) (b : cap q < p) : reps (p*q) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro i hi
  have h := rep_eq hi
  have hd : v i ∣ p*q := ⟨_,h.symm.trans (Nat.mul_comm _ _)⟩
  obtain ⟨x,y,hx,hy,e⟩ := Nat.dvd_mul.mp hd
  have alt : v i = p ∨ v i = q := by
    rcases (Nat.dvd_prime hp).mp hx with rfl|rfl <;>
      rcases (Nat.dvd_prime hq).mp hy with rfl|rfl
    · exact False.elim ((pos_v i).ne e)
    · exact Or.inr (by simpa using e.symm)
    · exact Or.inl (by simpa using e.symm)
    · exact False.elim ((rep_lt hi).ne e.symm)
  have le := visits_le i
  rcases alt with ha|ha
  · rw [ha] at le h
    rw [Nat.mul_comm p q] at h
    have he := Nat.mul_right_cancel hp.pos h
    rw [he] at le
    exact (not_le.mpr a) (Nat.cast_le.mp (le.trans (pcap hp)))
  · rw [ha] at le h
    have he := Nat.mul_right_cancel hq.pos h
    rw [he] at le
    exact (not_le.mpr b) (Nat.cast_le.mp (le.trans (pcap hq)))

def exceptions : Finset ℕ := {6,9,15,25,35,49,77,121,143,169}

theorem no_exception_repeats {m : ℕ} (h : m ∈ exceptions) : reps m = ∅ := by
  simp only [exceptions,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no_return (p:=2) (q:=3) (by decide) (by decide) (by decide) (by decide)
  · exact no_return (p:=3) (q:=3) (by decide) (by decide) (by decide) (by decide)
  · exact no_return (p:=3) (q:=5) (by decide) (by decide) (by decide) (by decide)
  · exact no_return (p:=5) (q:=5) (by decide) (by decide) (by decide) (by decide)
  · exact no_return (p:=5) (q:=7) (by decide) (by decide) (by decide) (by decide)
  · exact no_return (p:=7) (q:=7) (by decide) (by decide) (by decide) (by decide)
  · exact no_return (p:=7) (q:=11) (by decide) (by decide) (by decide) (by decide)
  · exact no_return (p:=11) (q:=11) (by decide) (by decide) (by decide) (by decide)
  · exact no_return (p:=11) (q:=13) (by decide) (by decide) (by decide) (by decide)
  · exact no_return (p:=13) (q:=13) (by decide) (by decide) (by decide) (by decide)

theorem exceptional {m : ℕ} (h : m ∈ exceptions) :
    M m ≤ (A000607 m : ℕ∞) ∧ (M m = (A000607 m : ℕ∞) ↔ Covered m) := by
  have hn : m ≠ 2 := by rintro rfl; revert h; decide
  have e := no_exception_repeats h
  refine ⟨?_,exact_without_repeats hn e⟩
  rw [balance hn, e,Set.encard_empty,add_zero]
  exact pp_bound m

#print axioms exceptional
end OMA.S_oeis_a353125

namespace OMA.S_oeis_a353125

theorem cert (m : ℕ) (l : List (List ℕ)) (hn : l.Nodup)
    (hl : ∀ x ∈ l, x.sum = m ∧ x.Pairwise (· ≤ ·) ∧ ∀ t ∈ x, Nat.Prime t) :
    l.length ≤ A000607 m := by
  let f : Nat.Partition m → List ℕ := fun p => p.parts.sort (· ≤ ·)
  rw [← List.toFinset_card_of_nodup hn]
  apply Finset.card_le_card_of_surjOn (s:=pp m) f
  intro x hx
  obtain ⟨hs,ho,hp⟩ := hl x (List.mem_toFinset.mp hx)
  let p : Nat.Partition m := ⟨↑x,fun {_} ht => (hp _ (Multiset.mem_coe.mp ht)).pos,by simpa using hs⟩
  refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ ht => hp _ (Multiset.mem_coe.mp ht)⟩,?_⟩
  exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort p.parts _) ho
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq p.parts _))

def floorP (n : ℕ) := [0,0,0,0,0,2,2,3,3,4,5,6,7,9,10,12,14,17,18].getD n 0

set_option maxHeartbeats 10000000 in
theorem base_cert {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 18) : floorP n ≤ A000607 n := by
  have all : ∀ m ∈ List.range 19,
      floorP m ≤ (parts m 2 m).length ∧ (parts m 2 m).Nodup ∧
        ∀ x ∈ parts m 2 m, x.sum = m ∧ x.Pairwise (· ≤ ·) ∧ ∀ t ∈ x, Nat.Prime t := by
    decide
  obtain ⟨h,hn,hl⟩ := all n (List.mem_range.mpr (by omega))
  exact h.trans (cert n _ hn hl)

theorem oddParts (m : ℕ) (hm : 8 ≤ m) :
    ∃ s : Multiset ℕ, s.sum = m ∧ ∀ x ∈ s, x = 3 ∨ x = 5 := by
  induction m using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n < 11
    · have : n = 8 ∨ n = 9 ∨ n = 10 := by omega
      rcases this with rfl|rfl|rfl
      · exact ⟨{3,5},by decide,by decide⟩
      · exact ⟨{3,3,3},by decide,by decide⟩
      · exact ⟨{5,5},by decide,by decide⟩
    obtain ⟨s,hs,hp⟩ := ih (n-3) (by omega) (by omega)
    refine ⟨3 ::ₘ s,by rw [Multiset.sum_cons,hs];omega,?_⟩
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl|h
    · exact Or.inl rfl
    · exact hp _ h

theorem grow {m : ℕ} (hm : 17 ≤ m) : A000607 m + 2 ≤ A000607 (m+2) := by
  obtain ⟨s,hs,hp⟩ := oddParts (m-8) (by omega)
  have pos (x : ℕ) (h : x ∈ s) : x.Prime := by
    rcases hp x h with rfl|rfl <;> decide
  let f : Nat.Partition m → Nat.Partition (m+2) := fun p =>
    ⟨2 ::ₘ p.parts,by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl|h
      · decide
      · exact p.parts_pos h,by rw [Multiset.sum_cons,p.parts_sum,Nat.add_comm]⟩
  have inj : Function.Injective f := by
    intro x y h
    exact Nat.Partition.ext ((Multiset.cons_inj_right 2).mp (congrArg Nat.Partition.parts h))
  have ha : ∀ x ∈ 3 ::ₘ 7 ::ₘ s, Nat.Prime x := by
    intro x h
    simp only [Multiset.mem_cons] at h
    rcases h with rfl|rfl|h
    · decide
    · decide
    · exact pos _ h
  have hb : ∀ x ∈ 5 ::ₘ 5 ::ₘ s, Nat.Prime x := by
    intro x h
    simp only [Multiset.mem_cons] at h
    rcases h with rfl|rfl|h
    · decide
    · decide
    · exact pos _ h
  let a : Nat.Partition (m+2) := ⟨3 ::ₘ 7 ::ₘ s,fun {_} h => (ha _ h).pos,by simp only [Multiset.sum_cons];omega⟩
  let b : Nat.Partition (m+2) := ⟨5 ::ₘ 5 ::ₘ s,fun {_} h => (hb _ h).pos,by simp only [Multiset.sum_cons];omega⟩
  have h2 : 2 ∉ s := by intro h;have := hp 2 h;omega
  have h7 : 7 ∉ s := by intro h;have := hp 7 h;omega
  have ab : a ≠ b := by
    intro h
    have e : 7 ∈ a.parts := by simp [a]
    rw [h] at e
    simp [b,h7] at e
  let t := (pp m).image f
  have no (p : Nat.Partition (m+2)) (h : 2 ∉ p.parts) : p ∉ t := by
    intro he
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    exact h (by simp [f])
  have na : a ∉ insert b t := by simp [ab,no a (by simp [a,h2])]
  have nb : b ∉ t := no b (by simp [b,h2])
  have sub : insert a (insert b t) ⊆ pp (m+2) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl|rfl|h
    · exact ha
    · exact hb
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp h
    intro y hy
    rcases Multiset.mem_cons.mp hy with rfl|h
    · decide
    · exact (Finset.mem_filter.mp hp').2 y h
  have h := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem na,Finset.card_insert_of_notMem nb,
    show t.card = (pp m).card from Finset.card_image_of_injective _ inj] at h
  exact h

theorem many {n : ℕ} (hn : 17 ≤ n) : n ≤ A000607 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 18
    · refine le_trans ?_ (base_cert (by omega) h)
      have : n = 17 ∨ n = 18 := by omega
      rcases this with rfl|rfl <;> decide
    have e := grow (m:=n-2) (by omega)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at e
    have := ih (n-2) (by omega) (by omega)
    omega
end OMA.S_oeis_a353125

namespace OMA.S_oeis_a353125
open Set

def Reach : Prop := ∀ n : ℕ, 4 ≤ n → ∃ i, v i = n

theorem covers (h : Reach) {n : ℕ} (hn : 4 ≤ n) : Covered n := by
  intro p hp
  apply h
  have he : p.parts.prod.primeFactorsList.sum = n := by
    simpa only [Multiset.sum_coe, Nat.Partition.parts_sum] using congrArg Multiset.sum (pp_spec hp)
  by_contra! hh
  have bound : ∀ k ∈ List.range 4, (Nat.primeFactorsList k).sum < 4 := by decide +kernel
  have := bound _ (List.mem_range.mpr hh)
  omega

theorem lower (h : Reach) {n : ℕ} (hn : 4 ≤ n) : (A000607 n : ℕ∞) ≤ M n := by
  rw [exact_if_covered (by omega) (covers h hn)]
  exact le_self_add

theorem kth (d k : ℕ) (hk : 2 ≤ k) (h : (k : ℕ∞) ≤ M d) : (reps (k*d)).Nonempty := by
  let S := {i : ℕ | 1 ≤ i ∧ a i = d}
  have hS : S.Finite := by
    by_cases e : d = 2
    · subst d
      apply Set.finite_of_encard_le_coe (k:=A000607 2+1)
      simpa [S,M] using seed_bound
    · apply Set.finite_of_encard_le_coe (k:=A000607 d+d)
      simpa [S,M] using finite_bound e
  obtain ⟨N,hN⟩ := hS.bddAbove
  have he (t : ℕ) : (↑((prev t).count d) : ℕ∞) =
      {j : ℕ | 1 ≤ j ∧ j ≤ t ∧ a j = d}.encard := by
    exact count_prefix_eq d t
  have hN' : k ≤ (prev N).count d := by
    apply (Nat.cast_le (α:=ℕ∞)).mp
    rw [he]
    exact h.trans (Set.encard_le_encard fun j hj => ⟨hj.1,hN hj,hj.2⟩)
  have hx : ∃ n, k ≤ (prev n).count d := ⟨N,hN'⟩
  obtain ⟨i,hi,hm⟩ : ∃ i, k ≤ (prev (i+1)).count d ∧ (prev i).count d < k := by
    have hs := Nat.find_spec hx
    cases e : Nat.find hx with
    | zero => rw [e] at hs; simp [prev] at hs; omega
    | succ i =>
      refine ⟨i,e ▸ hs,?_⟩
      exact lt_of_not_ge (Nat.find_min hx (show i < Nat.find hx by omega))
  rw [prev,unwind,List.count_cons] at hi
  by_cases eq : v i = d
  · simp only [eq,beq_self_eq_true,if_true] at hi
    have ec : (prev i).count d + 1 = k := by omega
    have mem : v i ∈ prev i := eq.symm ▸ (List.count_pos_iff.mp (show 0 < (prev i).count d by omega))
    refine ⟨i,mem,?_⟩
    rw [next_v,if_pos mem,eq,ec]
  · simp [eq] at hi
    omega

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 2048
theorem small_cert : ∀ d ∈ List.range 17, ∀ p ∈ List.range 17,
    2 ≤ p → p ≤ d → (p*d).minFac = p → p*d ∉ exceptions →
      (d = 2 ∨ d = 4) ∧ p = 2 ∨ 5 ≤ d ∧ p ≤ floorP d := by decide +kernel

theorem enough (h : Reach) {m : ℕ} (hm : 1 < m) (np : ¬ m.Prime) (ne : m ∉ exceptions) :
    (reps m).Nonempty := by
  let p := m.minFac
  let d := m/p
  have he : p*d = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hp : 2 ≤ p := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
  have hd : p ≤ d := Nat.minFac_le_div (by omega) np
  rw [← he]
  apply kth _ _ hp
  by_cases hb : 17 ≤ d
  · exact (Nat.cast_le.mpr (hd.trans (many hb))).trans (lower h (by omega))
  have z := small_cert d (List.mem_range.mpr (by omega)) p (List.mem_range.mpr (by omega))
    hp hd (by rw [he]) (by rwa [he])
  rcases z with ⟨e,ep⟩|⟨e,ep⟩
  · rw [ep]
    rcases e with e|e
    · rw [e]
      exact (show (2 : ℕ∞) ≤ ↑((prev 2).count 2) by
        exact Nat.cast_le.mpr (by decide +kernel : 2 ≤ (prev 2).count 2)).trans (prefix_bound 2 2)
    · rw [e]
      exact (show (2 : ℕ∞) ≤ ↑((prev 4).count 4) by
        exact Nat.cast_le.mpr (by decide +kernel : 2 ≤ (prev 4).count 4)).trans (prefix_bound 4 4)
  · exact (Nat.cast_le.mpr (ep.trans (base_cert e (by omega)))).trans (lower h (by omega))

theorem preimage {m : ℕ} (hm : 4 ≤ m) :
    ∃ x : ℕ, 4 ≤ x ∧ ¬ x.Prime ∧ x.primeFactorsList.sum = m := by
  induction m using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 6
    · have : n = 4 ∨ n = 5 := by omega
      rcases this with rfl|rfl
      · exact ⟨4,by decide,by decide,by decide +kernel⟩
      · exact ⟨6,by decide,by decide,by decide +kernel⟩
    obtain ⟨x,hx,_,he⟩ := ih (n-2) (by omega) (by omega)
    refine ⟨2*x,by omega,?_,?_⟩
    · intro hp
      have e := (Nat.dvd_prime hp).mp (dvd_mul_right 2 x)
      omega
    · have e := (Nat.perm_primeFactorsList_mul (a:=2) (b:=x) (by omega) (by omega)).sum_eq
      rw [e,List.sum_append, Nat.primeFactorsList_two,he]
      simp
      omega

theorem positiveP {m : ℕ} (hm : 4 ≤ m) : 0 < A000607 m := by
  obtain ⟨x,_,_,he⟩ := preimage hm
  let p : Nat.Partition m := ⟨↑x.primeFactorsList,fun {_} hi =>
    (Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp hi)).pos,by simpa using he⟩
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h =>
    Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp h)⟩⟩

def AllComposite : Prop := ∀ n : ℕ, 4 ≤ n → ¬ n.Prime → ∃ i, v i = n

theorem reach_of_composite (h : AllComposite) : Reach := by
  intro m hm
  obtain ⟨x,hx,hc,hs⟩ := preimage hm
  have he := h x hx hc
  let i := Nat.find he
  have ei : v i = x := Nat.find_spec he
  have hn : v i ∉ prev i := by
    intro hp
    obtain ⟨j,hj,ej⟩ := (earlier i _).mp hp
    exact Nat.find_min he hj (ej.trans ei)
  refine ⟨i+1,?_⟩
  rw [next_v,if_neg hn,ei,hs]

def Claim : Prop :=
  ∀ m : ℕ, 1 < m → ¬ m.Prime →
    (m ∈ ({6, 9, 15, 25, 35, 49, 77, 121, 143, 169} : Finset ℕ) → M m = (A000607 m : ℕ∞)) ∧
    (m ∉ ({6, 9, 15, 25, 35, 49, 77, 121, 143, 169} : Finset ℕ) → M m > (A000607 m : ℕ∞))

theorem claim_iff : Claim ↔ Reach := by
  constructor
  · intro h
    apply reach_of_composite
    intro m hm hnp
    have e := h m (by omega) hnp
    have pos : 0 < M m := by
      have hp : (0 : ℕ∞) < A000607 m := by exact_mod_cast positiveP hm
      by_cases he : m ∈ exceptions
      · exact hp.trans_eq (e.1 he).symm
      · exact hp.trans (e.2 he)
    obtain ⟨i,hi,eq⟩ := Set.encard_pos.mp pos
    refine ⟨i-1,?_⟩
    unfold v
    rwa [Nat.sub_add_cancel hi]
  · intro h m hm np
    have h4 : 4 ≤ m := by
      by_contra! e
      have : m = 2 ∨ m = 3 := by omega
      rcases this with rfl|rfl
      · exact np Nat.prime_two
      · exact np Nat.prime_three
    exact ⟨fun he => (exceptional he).2.mpr (covers h h4),
      fun he => (excess_iff (by omega) (covers h h4)).mpr (enough h hm np he)⟩

theorem iff_composite : Claim ↔ AllComposite :=
  claim_iff.trans ⟨fun h n hn _ => h n hn,reach_of_composite⟩

#print axioms claim_iff
#print axioms iff_composite
end OMA.S_oeis_a353125

namespace OMA.S_oeis_a353125
open Set

theorem push {x : ℕ} (h : ∃ i, v i = x) : ∃ j, v j = x.primeFactorsList.sum := by
  let i := Nat.find h
  have eq : v i = x := Nat.find_spec h
  have e : v i ∉ prev i := by
    intro h'
    obtain ⟨j,hj,ej⟩ := (earlier i _).mp h'
    exact Nat.find_min h hj (ej.trans eq)
  exact ⟨i+1,by rw [next_v,if_neg e,eq]⟩

theorem scale2 {x : ℕ} (hx : 0 < x) (k : ℕ) :
    (2^k*x).primeFactorsList.sum = 2*k + x.primeFactorsList.sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc]
    have eq := (Nat.perm_primeFactorsList_mul (a:=2) (b:=2^k*x) (by decide)
      (Nat.mul_ne_zero (by simp) (by omega))).sum_eq
    rw [eq,List.sum_append, Nat.primeFactorsList_two,ih]
    simp
    omega

def Powers : Prop := ∀ k : ℕ, 2 ≤ k → ∃ i, v i = 2^k

theorem powers_iff : Claim ↔ Powers := by
  rw [claim_iff]
  constructor
  · intro h k hk
    exact h _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  · intro h
    have ev (m : ℕ) (h4 : 4 ≤ m) (h2 : 2 ∣ m) : ∃ i, v i = m := by
      obtain ⟨k,rfl⟩ := h2
      have e := scale2 (x:=1) (by decide) k
      simp at e
      exact e ▸ push (h k (by omega))
    intro m hm
    by_cases he : 2 ∣ m
    · exact ev m hm he
    let k := (m-3)/2
    have hk : 1 ≤ k := by unfold k;omega
    have hb : 2 ≤ 2^k := Nat.le_self_pow (by omega) 2
    have hx := ev (2^k*3) (by omega) (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) 3)
    have a := push hx
    rw [scale2 (by decide : 0 < 3),Nat.primeFactorsList_prime Nat.prime_three] at a
    have eq : 2*k + [3].sum = m := by
      simp
      unfold k
      omega
    rwa [eq] at a

#print axioms powers_iff
end OMA.S_oeis_a353125

namespace OMA.S_oeis_a353125

def Tail : Prop := ∃ b : ℕ, ∀ k ≥ b, ∃ i, v i = 2^k

theorem double_push {k : ℕ} (h : ∃ i, v i = 2^k) : ∃ i, v i = 2*k := by
  have e := scale2 (x:=1) (by decide) k
  simp at e
  exact e ▸ push h

theorem exp_bound {n : ℕ} (hn : 3 ≤ n) : n + 1 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem tail_iff : Claim ↔ Tail := by
  rw [powers_iff]
  constructor
  · exact fun h => ⟨2,h⟩
  · rintro ⟨b,hb⟩
    have drop (n : ℕ) (h : ∀ k ≥ n+1, ∃ i, v i = 2^k) (hn : 4 ≤ n) :
        ∃ i, v i = 2^n := by
      have e := exp_bound (n:=n-1) (by omega)
      have hh := double_push (h (2^(n-1)) (by omega))
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
      exact hh
    have tail4 (n : ℕ) (hn : 4 ≤ n) : ∃ i, v i = 2^n := by
      by_cases e : b ≤ n
      · exact hb _ e
      suffices aux : ∀ d : ℕ, ∀ k ≥ 4, b ≤ k+d → ∃ i, v i = 2^k from
        aux b n hn (by omega)
      intro d
      induction d with
      | zero => exact fun k _ h => hb k (by omega)
      | succ d ih =>
        intro k h4 h
        exact drop k (fun j hj => ih j (by omega) (by omega)) h4
    intro k hk
    by_cases e : 4 ≤ k
    · exact tail4 k e
    have : k = 2 ∨ k = 3 := by omega
    rcases this with rfl|rfl
    · exact ⟨2,by decide +kernel⟩
    · exact ⟨4,by decide +kernel⟩

/-- A single missing power would force missing powers at unbounded exponents. -/
theorem gap_propagates {k : ℕ} (hk : 2 ≤ k) (h : ¬∃ i, v i = 2^k) :
    ∀ b : ℕ, ∃ n ≥ b, ¬∃ i, v i = 2^n := by
  by_contra! hp
  obtain ⟨b,hb⟩ := hp
  exact h (powers_iff.mp (tail_iff.mpr ⟨b,hb⟩) _ hk)

#print axioms tail_iff
#print axioms gap_propagates
end OMA.S_oeis_a353125

namespace OMA.S_oeis_a353125
/-- The left side is the unmodified type of the registered problem. -/
theorem target_iff_tail :
    (∀ m : ℕ, 1 < m → ¬ m.Prime →
    (m ∈ ({6, 9, 15, 25, 35, 49, 77, 121, 143, 169} : Finset ℕ) → M m = (A000607 m : ℕ∞)) ∧
    (m ∉ ({6, 9, 15, 25, 35, 49, 77, 121, 143, 169} : Finset ℕ) → M m > (A000607 m : ℕ∞))) ↔
    (∃ b : ℕ, ∀ k ≥ b, ∃ n : ℕ, 1 ≤ n ∧ a n = 2^k) := by
  change Claim ↔ _
  rw [tail_iff]
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,fun k hk => ?_⟩
    obtain ⟨i,hi⟩ := h k hk
    exact ⟨i+1, Nat.succ_pos _,hi⟩
  · rintro ⟨b,h⟩
    refine ⟨b,fun k hk => ?_⟩
    obtain ⟨i,hi,he⟩ := h k hk
    refine ⟨i-1,?_⟩
    unfold v
    rwa [Nat.sub_add_cancel hi]
#print axioms target_iff_tail
end OMA.S_oeis_a353125
