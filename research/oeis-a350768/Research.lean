import OMAStatements.S_oeis_a350768

/-! Partial results on OEIS A350768. We use the original definitions throughout.
No dependency on the placeholder theorem in the statement file. -/
namespace LDJAI.A350768
open OMA.S_oeis_a350768

def bucket (L : List ℕ) (j : ℕ) : Finset ℕ :=
  L.toFinset.filter (fun x => L.count x = j)

def Q (j n : ℕ) := (bucket (terms n) j).card

theorem mem_bucket {L : List ℕ} {x j : ℕ} (hj : 0 < j) :
    x ∈ bucket L j ↔ L.count x = j := by
  simp only [bucket, Finset.mem_filter, List.mem_toFinset]
  exact ⟨And.right, fun e => ⟨List.count_pos_iff.mp (e.symm ▸ hj), e⟩⟩

private theorem filter_sum (p : ℕ → Bool) (s : Finset ℕ) (L : List ℕ)
    (h : ∀ x ∈ L, x ∈ s) :
    (L.filter p).length = ∑ x ∈ s, if p x then L.count x else 0 := by
  induction L with
  | nil => simp
  | cons y l ih =>
    have hy := h y (by simp)
    have he := ih (fun x hx => h x (by simp [hx]))
    have add : ∀ x : ℕ, (if p x then (y::l).count x else 0) =
        (if p x then l.count x else 0) + (if x = y then (if p y then 1 else 0) else 0) := by
      intro x
      by_cases e : x = y
      · subst x
        cases hp : p y <;> simp
      · simp [e, List.count_cons_of_ne (Ne.symm e)]
    simp_rw [add]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hy, ← he]
    cases hp : p y <;> simp [hp]

theorem emit (x : ℕ) (l : List ℕ) :
    OMA.S_oeis_a350768.next (x::l) =
      (l.count x + 1) * (bucket (x::l) (l.count x + 1)).card := by
  let L := x :: l
  let k := l.count x + 1
  change (L.filter fun y => decide (L.count y = L.count x)).length = _
  have e : L.count x = k := List.count_cons_self
  rw [e, filter_sum _ L.toFinset L (by simp)]
  simp only [decide_eq_true_eq]
  rw [← Finset.sum_filter]
  change (∑ y ∈ bucket L k, L.count y) = k * (bucket L k).card
  calc
    _ = ∑ _y ∈ bucket L k, k := Finset.sum_congr rfl fun y hy =>
      (Finset.mem_filter.mp hy).2
    _ = _ := by simp [mul_comm]

theorem bucket_change (x j : ℕ) (l : List ℕ) (hj : 0 < j) :
    if l.count x + 1 = j then (bucket (x::l) j).card = (bucket l j).card + 1
    else (bucket (x::l) j).card ≤ (bucket l j).card := by
  split
  next e =>
    have eq : bucket (x::l) j = insert x (bucket l j) := by
      ext y
      rw [mem_bucket hj, Finset.mem_insert, mem_bucket hj]
      by_cases h : x = y
      · subst y
        simp [e]
      · simp [List.count_cons_of_ne h, Ne.symm h]
    rw [eq, Finset.card_insert_of_notMem]
    rw [mem_bucket hj]
    omega
  next e =>
    apply Finset.card_le_card
    intro y hy
    rw [mem_bucket hj] at hy ⊢
    by_cases h : x = y
    · subst y
      exact (e (by simpa using hy)).elim
    · rwa [List.count_cons_of_ne h] at hy

theorem len (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

theorem align (n : ℕ) : a (n+2) = OMA.S_oeis_a350768.next (terms n) := by
  unfold a
  rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, len]; omega),
    List.getElem_reverse]
  have he : (terms (n+2)).length - 1 - (n+2-1) = 1 := by rw [len]; omega
  simp only [he]
  rfl

def rise (j r n : ℕ) := Q j n < r ∧ r ≤ Q j (n+1)
def freq (n : ℕ) := (terms n).count (OMA.S_oeis_a350768.next (terms n)) + 1

theorem step (j n : ℕ) (hj : 0 < j) :
    if freq n = j then Q j (n+1) = Q j n + 1 else Q j (n+1) ≤ Q j n := by
  exact bucket_change _ _ _ hj

theorem output (n : ℕ) : a (n+3) = freq n * Q (freq n) (n+1) := by
  rw [align (n+1)]
  exact emit _ _

theorem crossing (j r n : ℕ) (hj : 0 < j) (h : rise j r n) :
    a (n+3) = j*r := by
  have st := step j n hj
  unfold rise at h
  split at st
  next he =>
    rw [output, he, show Q j (n+1) = r by omega]
  next => omega

def Often (P : ℕ → Prop) := ∀ N : ℕ, ∃ n ≥ N, P n
def Returns (v : ℕ) := Often fun n => a n = v
def Swing (j r : ℕ) :=
  Often (fun n => Q j n < r) ∧ Often (fun n => r ≤ Q j n)

theorem finite_iff (v : ℕ) :
    Set.Finite {n : ℕ | 1 ≤ n ∧ a n = v} ↔ ¬ Returns v := by
  constructor
  · intro h hret
    obtain ⟨b,hb⟩ := h.bddAbove
    obtain ⟨n,hn,he⟩ := hret (b+1)
    have := hb (show n ∈ {m : ℕ | 1 ≤ m ∧ a m = v} from ⟨by omega,he⟩)
    omega
  · intro h
    unfold Returns Often at h
    push Not at h
    obtain ⟨N,h⟩ := h
    apply (Set.finite_Iio N).subset
    intro n hn
    exact lt_of_not_ge fun he => h n he hn.2

theorem between {j r u v : ℕ} (lo : Q j u < r) (huv : u ≤ v)
    (hi : r ≤ Q j v) : ∃ t ≥ u, rise j r t := by
  induction v, huv using Nat.le_induction with
  | base => omega
  | succ t ht ih =>
    by_cases e : r ≤ Q j t
    · exact ih e
    · exact ⟨t,ht,by unfold rise; omega⟩

theorem from_swing {j r : ℕ} (hj : 0 < j) (h : Swing j r) : Returns (j*r) := by
  intro N
  obtain ⟨u,hu,lu⟩ := h.1 N
  obtain ⟨v,hv,lv⟩ := h.2 u
  obtain ⟨t,ht,e⟩ := between lu hv lv
  exact ⟨t+3,by omega,crossing j r t hj e⟩

private theorem pigeon (P : ℕ → ℕ → Prop) (v : ℕ)
    (h : Often fun n => ∃ j ≤ v, P j n) : ∃ j ≤ v, Often (P j) := by
  induction v with
  | zero =>
    refine ⟨0,le_rfl,fun N => ?_⟩
    obtain ⟨n,hn,j,hj,hp⟩ := h N
    exact ⟨n,hn,by simpa [show j = 0 by omega] using hp⟩
  | succ v ih =>
    by_cases e : Often (P (v+1))
    · exact ⟨_,le_rfl,e⟩
    unfold Often at e
    push Not at e
    obtain ⟨M,hM⟩ := e
    have small : Often fun n => ∃ j ≤ v, P j n := by
      intro N
      obtain ⟨n,hn,j,hj,hp⟩ := h (max N M)
      have ne : j ≠ v + 1 := by
        rintro rfl
        exact hM n (by omega) hp
      exact ⟨n,by omega,j,by omega,hp⟩
    obtain ⟨j,hj,hp⟩ := ih small
    exact ⟨j,by omega,hp⟩

theorem returns_iff {v : ℕ} (hv : 0 < v) :
    Returns v ↔ ∃ j r : ℕ, 0 < j ∧ 0 < r ∧ v = j*r ∧ Swing j r := by
  constructor
  · intro h
    let P := fun j n => 0 < j ∧ v = j * Q j (n+1) ∧ rise j (Q j (n+1)) n
    have hp : Often fun n => ∃ j ≤ v, P j n := by
      intro N
      obtain ⟨n,hn,e⟩ := h (N+3)
      let t := n-3
      have he : v = freq t * Q (freq t) (t+1) := by
        rw [← output, show t + 3 = n by unfold t; omega, e]
      have pos : 0 < freq t := Nat.succ_pos _
      have hs := step (freq t) t pos
      rw [if_pos rfl] at hs
      have hle : freq t ≤ v := by
        rw [he, hs, Nat.mul_succ]
        omega
      exact ⟨t,by unfold t; omega,freq t,hle,pos,he,by unfold rise; omega⟩
    obtain ⟨j,_,hj⟩ := pigeon P v hp
    obtain ⟨t,_,pj,eqt,rt⟩ := hj 0
    refine ⟨j,Q j (t+1),pj,by unfold rise at rt; omega,eqt,?_⟩
    have aux : Often (rise j (Q j (t+1))) := by
      intro N
      obtain ⟨n,hn,_,en,rn⟩ := hj N
      have e := Nat.eq_of_mul_eq_mul_left pj (eqt.symm.trans en)
      exact ⟨n,hn,e.symm ▸ rn⟩
    constructor
    · intro N
      obtain ⟨n,hn,rn⟩ := aux N
      exact ⟨n,hn,rn.1⟩
    · intro N
      obtain ⟨n,hn,rn⟩ := aux N
      exact ⟨n+1,by omega,rn.2⟩
  · rintro ⟨j,r,hj,_,rfl,h⟩
    exact from_swing hj h

/-- A failure of the original conjecture forces either a whole tail of a
multiplication table to recur or one bounded, nonconverging column.
In both cases its bottom threshold is pinned by the LEAST recurrent value. -/
theorem obstruction
    (bad : ¬ (∀ v : ℕ, 0 < v → Set.Finite {n : ℕ | 1 ≤ n ∧ a n = v})) :
    ∃ j r : ℕ, 0 < j ∧ 0 < r ∧ Returns (j*r) ∧
      (∀ v, 0 < v → v < j*r → ¬ Returns v) ∧
      (∃ N, ∀ n ≥ N, r-1 ≤ Q j n) ∧
      Often (fun n => Q j n = r-1) ∧ Often (fun n => Q j n = r) ∧
      ((∀ m ≥ r, Returns (j*m)) ∨ ∃ B, ∀ n, Q j n ≤ B) := by
  classical
  push Not at bad
  have ex : ∃ v, 0 < v ∧ Returns v := by
    obtain ⟨v,hv,h⟩ := bad
    exact ⟨v,hv,by by_contra hn; exact h ((finite_iff v).mpr hn)⟩
  obtain ⟨hv,hr⟩ := Nat.find_spec ex
  obtain ⟨j,r,hj,rp,e,s⟩ := (returns_iff hv).mp hr
  have least : ∀ v, 0 < v → v < j*r → ¬ Returns v := by
    intro v hp hl h
    rw [← e] at hl
    exact Nat.find_min ex hl ⟨hp,h⟩
  refine ⟨j,r,hj,rp,from_swing hj s,least,?_,?_,?_,?_⟩
  · by_contra! h
    have pr : 0 < r-1 := by
      obtain ⟨n,_,hn⟩ := h 0
      omega
    apply least (j*(r-1)) (Nat.mul_pos hj pr) (Nat.mul_lt_mul_of_pos_left (by omega) hj)
    apply from_swing hj
    refine ⟨h,fun N => ?_⟩
    obtain ⟨n,hn,hh⟩ := s.2 N
    exact ⟨n,hn,by omega⟩
  · intro N
    obtain ⟨u,hu,lu⟩ := s.1 N
    obtain ⟨v,hv',vv⟩ := s.2 u
    obtain ⟨t,ht,et⟩ := between lu hv' vv
    have st := step j t hj
    unfold rise at et
    exact ⟨t,by omega,by split at st <;> omega⟩
  · intro N
    obtain ⟨u,hu,lu⟩ := s.1 N
    obtain ⟨v,hv',vv⟩ := s.2 u
    obtain ⟨t,ht,et⟩ := between lu hv' vv
    have st := step j t hj
    unfold rise at et
    exact ⟨t+1,by omega,by split at st <;> omega⟩
  · by_cases b : ∃ B, ∀ n, Q j n ≤ B
    · exact Or.inr b
    push Not at b
    left
    intro m hm
    apply from_swing hj
    constructor
    · intro N
      obtain ⟨u,hu,lu⟩ := s.1 N
      exact ⟨u,hu,by omega⟩
    · intro N
      obtain ⟨t,ht⟩ := b (max m (N+1))
      have hle : Q j t ≤ t+1 := by
        unfold Q bucket
        exact le_trans (Finset.card_filter_le _ _) (by rw [← len t]; exact List.toFinset_card_le _)
      exact ⟨t,by omega,by omega⟩


/- Different approach: pack transition indices in an integer rectangle. -/
theorem count_mono (x : ℕ) : Monotone fun n => (terms n).count x := by
  apply monotone_nat_of_le_succ
  intro n
  rw [terms]
  by_cases e : OMA.S_oeis_a350768.next (terms n) = x
  · rw [e,List.count_cons_self]; omega
  · rw [List.count_cons_of_ne e]

theorem strictly_later {n m : ℕ} (h : n < m) (he : a (n+3) = a (m+3)) :
    freq (n+1) < freq (m+1) := by
  rw [align (n+1), align (m+1)] at he
  let x := OMA.S_oeis_a350768.next (terms (n+1))
  have hc : (terms (n+2)).count x ≤ (terms (m+1)).count x :=
    count_mono x (show n+2 ≤ m+1 by omega)
  rw [terms, show OMA.S_oeis_a350768.next (terms (n+1)) = x from rfl,
      List.count_cons_self] at hc
  unfold freq
  rw [← he]
  change (terms (n+1)).count x + 1 < (terms (m+1)).count x + 1
  omega

theorem packing {j B K : ℕ} (hj : 0 < j) (S : Finset ℕ)
    (h : ∀ n ∈ S, freq n = j ∧ Q j (n+1) ≤ B ∧ freq (n+1) ≤ K) :
    S.card ≤ B*K := by
  let f := fun n => (Q j (n+1),freq (n+1))
  have le : S.card ≤ (Finset.Icc 1 B ×ˢ Finset.Icc 1 K).card := by
    apply Finset.card_le_card_of_injOn f
    · intro n hn
      obtain ⟨e,eb,ek⟩ := h n hn
      have st := step j n hj
      rw [if_pos e] at st
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨show 1 ≤ Q j (n+1) by omega,eb⟩,
        Finset.mem_Icc.mpr ⟨Nat.succ_pos _,ek⟩⟩
    · intro n hn m hm eq
      have ep := Prod.mk.inj (show (Q j (n+1),freq (n+1)) = (Q j (m+1),freq (m+1)) from eq)
      have ea : a (n+3) = a (m+3) := by
        rw [output, output, (h n hn).1, (h m hm).1, ep.1]
      rcases lt_trichotomy n m with lt|eq'|gt
      · exact ((strictly_later lt ea).ne ep.2).elim
      · exact eq'
      · exact ((strictly_later gt ea.symm).ne ep.2.symm).elim
  simpa [Finset.card_product, Nat.card_Icc] using le

def Sparse := ∀ N : ℕ, ∃ m ≥ N, ¬ Returns m.factorial
def NoTrap := ∀ j : ℕ, 0 < j → Often (fun n => freq n = j) →
    ∀ B : ℕ, ∃ n : ℕ, B < Q j n

/-- It is enough to test a sparse set of factorials, provided no column
receiving infinitely many arrivals remains bounded. Both are necessary. -/
theorem exact_reduction :
    (∀ v : ℕ, 0 < v → Set.Finite {n : ℕ | 1 ≤ n ∧ a n = v}) ↔ Sparse ∧ NoTrap := by
  constructor
  · intro h
    refine ⟨fun N => ⟨N,le_rfl,(finite_iff _).mp (h _ (Nat.factorial_pos N))⟩,?_⟩
    intro j hj often B
    by_contra! cap
    have hp : Often (fun n => ∃ b ≤ B, freq n = j ∧ Q j (n+1) = b) := by
      intro N
      obtain ⟨n,hn,e⟩ := often N
      exact ⟨n,hn,_,cap (n+1),e,rfl⟩
    obtain ⟨b,_,hb⟩ := pigeon (fun b n => freq n = j ∧ Q j (n+1) = b) B hp
    obtain ⟨n,_,e,he⟩ := hb 0
    have st := step j n hj
    rw [if_pos e] at st
    apply (finite_iff _).mp (h (j*b) (Nat.mul_pos hj (by omega)))
    intro N
    obtain ⟨t,ht,et,het⟩ := hb N
    exact ⟨t+3,by omega,by change a (t+3) = j*b; rw [output,et,het]⟩
  · rintro ⟨sparse,escape⟩
    by_contra bad
    obtain ⟨j,r,hj,hr,_,_,_,lo,hi,h⟩ := obstruction bad
    rcases h with tail|⟨B,hB⟩
    · obtain ⟨m,hm,hn⟩ := sparse (j*r)
      obtain ⟨s,hs⟩ := Nat.dvd_factorial (Nat.mul_pos hj hr) hm
      apply hn
      rw [hs, Nat.mul_assoc]
      apply tail
      have ep : 0 < s := Nat.pos_of_mul_pos_left (hs ▸ Nat.factorial_pos m : 0 < j*r*s)
      simpa using (Nat.mul_le_mul_left r (show 1 ≤ s from ep))
    · have often : Often (fun n => freq n = j) := by
        intro N
        obtain ⟨u,hu,eu⟩ := lo N
        obtain ⟨v,hv,ev⟩ := hi u
        obtain ⟨t,ht,et⟩ := between (show Q j u < r by omega) hv ev.ge
        have st := step j t hj
        unfold rise at et
        refine ⟨t,by omega,?_⟩
        split at st
        · assumption
        · omega
      obtain ⟨n,hn⟩ := escape j hj often B
      exact hn.not_ge (hB n)

/-- All sufficiently large factorials returning infinitely often is one
possible obstruction. The other is a global linear cap on transitions.
The exceptional factorial indices in the hypothesis may be arbitrarily sparse. -/
theorem sufficient
    (sparse : ∀ N : ℕ, ∃ m ≥ N, ¬ Returns m.factorial)
    (wide : ∀ j : ℕ, 0 < j → ∀ B : ℕ, ∃ K : ℕ, ∃ S : Finset ℕ,
      B*K < S.card ∧ ∀ n ∈ S, freq n = j ∧ freq (n+1) ≤ K) :
    ∀ v : ℕ, 0 < v → Set.Finite {n : ℕ | 1 ≤ n ∧ a n = v} := by
  refine exact_reduction.mpr ⟨sparse,?_⟩
  intro j hj _ B
  by_contra! hB
  obtain ⟨K,S,hS,hh⟩ := wide j hj B
  exact hS.not_ge (packing hj S (fun n hn => ⟨(hh n hn).1,hB _,(hh n hn).2⟩))

end LDJAI.A350768
#print axioms LDJAI.A350768.returns_iff
#print axioms LDJAI.A350768.obstruction
#print axioms LDJAI.A350768.packing
#print axioms LDJAI.A350768.sufficient
#print axioms LDJAI.A350768.exact_reduction

/-- Check the left side against the platform declaration's type. -/
theorem LDJAI.A350768.canonical_iff :
    (type_of% @OMA.S_oeis_a350768.main) ↔
      LDJAI.A350768.Sparse ∧ LDJAI.A350768.NoTrap :=
  LDJAI.A350768.exact_reduction
#print axioms LDJAI.A350768.canonical_iff
