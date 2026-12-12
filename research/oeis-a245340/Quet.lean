import OMAStatements.S_oeis_a245340
open OMA.S_oeis_a245340
noncomputable section
namespace Quet

/- One step looks in the column r + (n+1) k of the unused numbers.
   r is the incoming residue, q is the first unused level. -/
def r (n : ℕ) := A125717 n % (n+1)
def q (n : ℕ) := A125717 (n+1) / (n+1)

theorem next_eq (n : ℕ) :
    A125717 (n+1) = sInf {v : ℕ | v ∉ pre n ∧ v ≡ A125717 n [MOD n+1]} := by
  have hh (l : List ℕ) (a : ℕ) : (l ++ [a]).getLastD 0 = a := by
    cases l <;> simp [List.getLastD]
  unfold A125717
  rw [pre, hh]

theorem pre_step (n : ℕ) : pre (n+1) = pre n ++ [A125717 (n+1)] := by
  rw [next_eq,pre]
  rfl

theorem appeared (n v : ℕ) : v ∈ pre n ↔ ∃ j ≤ n, A125717 j = v := by
  induction n with
  | zero => simp [pre,A125717,eq_comm]
  | succ n ih =>
    rw [pre_step,List.mem_append,ih,List.mem_singleton]
    constructor
    · rintro (⟨j,hj,rfl⟩|rfl)
      · exact ⟨j,by omega,rfl⟩
      · exact ⟨_,le_rfl,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases hj.eq_or_lt with rfl | hj
      · exact .inr rfl
      · exact .inl ⟨j,by omega,rfl⟩

theorem r_le (n : ℕ) : r n ≤ n := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))

theorem column (n k : ℕ) : r n + (n+1)*k ≡ A125717 n [MOD n+1] := by
  unfold Nat.ModEq r
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem next_spec (n : ℕ) :
    A125717 (n+1) ∉ pre n ∧ A125717 (n+1) ≡ A125717 n [MOD n+1] := by
  rw [next_eq]
  apply Nat.sInf_mem (s := {v : ℕ | v ∉ pre n ∧ v ≡ A125717 n [MOD n+1]})
  refine ⟨_, ?_, column n ((pre n).sum+1)⟩
  intro h
  have := List.single_le_sum (fun (x : ℕ) _ => Nat.zero_le x) _ h
  have hh := Nat.le_mul_of_pos_left ((pre n).sum+1) (by omega : 0 < n+1)
  omega

theorem injective : Function.Injective A125717 := by
  have h {u v : ℕ} (h : u < v) : A125717 u ≠ A125717 v := by
    cases v with
    | zero => omega
    | succ v => exact fun e => (next_spec v).1 ((appeared _ _).mpr ⟨u,by omega,e⟩)
  intro u v he
  rcases lt_trichotomy u v with h'|h'|h'
  · exact False.elim (h h' he)
  · exact h'
  · exact False.elim (h h' he.symm)

theorem decompose (n : ℕ) : A125717 (n+1) = r n + (n+1)*q n := by
  have h : A125717 (n+1) % (n+1) = r n := (next_spec n).2
  rw [← h,q,Nat.mod_add_div]

theorem blocked {n k : ℕ} (h : k < q n) :
    ∃ j ≤ n, A125717 j = r n + (n+1)*k := by
  apply (appeared _ _).mp
  by_contra hc
  have hm : A125717 (n+1) ≤ r n + (n+1)*k := by
    rw [next_eq]
    exact Nat.sInf_le (s := {v : ℕ | v ∉ pre n ∧ v ≡ A125717 n [MOD n+1]}) ⟨hc,column n k⟩
  rw [decompose] at hm
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos n))) (Nat.le_of_add_le_add_left hm)

/-- The greedy choice never exceeds the previous running maximum plus n+1. -/
theorem triangular (n : ℕ) : 2*A125717 n ≤ n*(n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [A125717,pre]
    | succ n =>
      by_cases h : q n = 0
      · rw [decompose,h,mul_zero,add_zero]
        nlinarith [r_le n]
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
      obtain ⟨j,hj,e⟩ := blocked (n:=n) (k:=k) (by omega)
      have hi := ih j (by omega)
      have ht := Nat.mul_le_mul hj (Nat.succ_le_succ hj)
      rw [e] at hi
      rw [decompose,hk]
      nlinarith

theorem level_bound (n : ℕ) : 2*q n ≤ n+2 := by
  have h := triangular (n+1)
  rw [decompose] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  nlinarith [Nat.zero_le (r n)]

/-- Two consecutive empty bottom slots are impossible. -/
theorem adjacent (n : ℕ) : 1 ≤ q n + q (n+1) := by
  by_contra! h
  have h₁ : A125717 (n+1) = r n := by rw [decompose,show q n = 0 by omega]; simp
  have h₂ : r (n+1) = r n := by
    unfold r at *
    rw [h₁,Nat.mod_eq_of_lt (by have := r_le n; unfold r at this; omega)]
  have he : A125717 (n+2) = A125717 (n+1) := by
    rw [decompose (n+1),h₂,h₁,show q (n+1) = 0 by omega]; simp
  exact (show n+2 ≠ n+1 by omega) (injective he)

/-- A non-wrapping step subtracts the level exactly. -/
theorem down {n : ℕ} (h : q n ≤ r n) : r (n+1) + q n = r n := by
  have he : A125717 (n+1) = r n - q n + (n+2)*q n := by
    rw [decompose,show (n+2)*q n = (n+1)*q n + q n by ring]; omega
  have hl : r n - q n < n+2 := by have := r_le n; omega
  change A125717 (n+1) % (n+2) + q n = r n
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]; omega

/-- A wrap returns to at least half the new modulus. -/
theorem up {n : ℕ} (h : r n < q n) :
    r (n+1) + q n = n+2 + r n ∧ n+2 ≤ 2*r (n+1) := by
  have hb := level_bound n
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q n ≠ 0)
  have he : A125717 (n+1) = n+2+r n-q n + (n+2)*k := by
    rw [decompose,hk,Nat.mul_succ]
    have ht : (n+2)*k = (n+1)*k+k := Nat.succ_mul _ _
    omega
  have hl : n+2+r n-q n < n+2 := by omega
  change A125717 (n+1) % (n+2) + q n = n+2+r n ∧
    n+2 ≤ 2*(A125717 (n+1) % (n+2))
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]; omega

def crosses (m n : ℕ) : Prop := m ≤ r n ∧ r n < m + q n

theorem find_cross {m N : ℕ} (h : m ≤ r N) :
    ∃ n, N ≤ n ∧ n ≤ N+2*(r N-m)+1 ∧ crosses m n := by
  suffices aux : ∀ j i, m ≤ r i → r i ≤ m+j →
      ∃ n, i ≤ n ∧ n ≤ i+2*j+1 ∧ crosses m n by
    exact aux (r N-m) N h (by omega)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro i hi hi'
    by_cases h₁ : r i < m + q i
    · exact ⟨i,le_rfl,by omega,hi,h₁⟩
    have hf := down (n := i) (by omega)
    by_cases h₂ : r (i+1) < m + q (i+1)
    · exact ⟨i+1,by omega,by omega,by omega,h₂⟩
    have hg := down (n := i+1) (by omega)
    have ht := adjacent i
    obtain ⟨n,hn,hk,he⟩ := ih (j-1) (by omega) (i+1+1) (by omega) (by omega)
    exact ⟨n,by omega,by omega,he⟩

theorem regular_cross (m N : ℕ) (hN : 2*m ≤ N) :
    ∃ n, N ≤ n ∧ n ≤ 9*N+7 ∧ crosses m n := by
  obtain ⟨i,hi,hj,_,hk⟩ := find_cross (N := N) (Nat.zero_le (r N))
  have hu := (up (n:=i) (by omega)).2
  obtain ⟨n,hn,hl,hc⟩ := find_cross (N := i+1) (m := m) (by omega)
  have := r_le N
  have := r_le (i+1)
  exact ⟨n, by omega, by omega,hc⟩

/-- Every crossing is completely accounted for by the prefix.  If the
target has not appeared, the full column through level k is already
occupied, including the top value m + (n+2) k. -/
theorem column_cross {m n : ℕ} (h : crosses m n) :
    ∃ k, r n = m+k ∧ k < q n ∧
      (∀ j ≤ k, ∃ i ≤ n, A125717 i = m+k+(n+1)*j) ∧
      (∃ i ≤ n, A125717 i = m+(n+2)*k) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h.1
  have ht : k < q n := by have := h.2; omega
  refine ⟨k,hk,ht,?_,?_⟩
  · intro j hj
    rw [← hk]; exact blocked (hj.trans_lt ht)
  · rw [show m+(n+2)*k = r n+(n+1)*k by rw [hk];ring]
    exact blocked ht

def Obstruction (m n : ℕ) : Prop :=
  ∃ k, 0 < k ∧ r n = m+k ∧ k < q n ∧
    ∀ j ≤ k, ∃ i ≤ n, A125717 i = m+k+(n+1)*j

theorem skipped {m : ℕ} (h : ¬ ∃ i, A125717 i = m) (N : ℕ) (hN : 2*m ≤ N) :
    ∃ n, N ≤ n ∧ n ≤ 9*N+7 ∧ Obstruction m n := by
  obtain ⟨n,hn,hb,hc⟩ := regular_cross m N hN
  obtain ⟨k,hr,hk,ha,i,_,he⟩ := column_cross hc
  have hp : 0 < k := by
    by_contra! hz
    exact h ⟨i,by simpa [show k = 0 by omega] using he⟩
  exact ⟨n,hn,hb,k,hp,hr,hk,ha⟩

/-- A first record level must be preceded by exactly the preceding level.
The last occupied slot in the record column is the previous term. -/
theorem first_record {n K : ℕ} (he : q (n+1) = K+1)
    (hp : ∀ i ≤ n, q i ≤ K) :
    q n = K ∧ r (n+1)+K = r n ∧ A125717 (n+1) = r (n+1)+(n+2)*K := by
  let F : ℕ → ℕ := fun i => r i + (i+1)*K
  have mono (i : ℕ) (hi : i ≤ n) : F i ≤ F (i+1) := by
    have h := hp i hi
    unfold F
    rw [Nat.succ_mul (i+1)]
    rcases le_or_gt (q i) (r i) with h'|h'
    · have := down h'; omega
    · have := (up h').1; omega
  have bound (j : ℕ) (hj : j ≤ n+1) : A125717 j ≤ F n := by
    cases j with
    | zero => simp [A125717,pre]
    | succ j =>
      have h : j ≤ n := by omega
      have hmono : ∀ k ≤ n, j ≤ k → F j ≤ F k := by
        intro k
        induction k with
        | zero => intro _ hj; obtain rfl := Nat.eq_zero_of_le_zero hj; exact le_rfl
        | succ k ih =>
          intro hk h'
          rcases h'.eq_or_lt with rfl|h'
          · exact le_rfl
          exact (ih (by omega) (by omega)).trans (mono k (by omega))
      rw [decompose]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hp j h)) _).trans
        (hmono n le_rfl h)
  obtain ⟨j,hj,hv⟩ := blocked (n:=n+1) (k:=K) (by omega)
  have h := bound j hj
  rw [hv] at h
  have eq : F n = F (n+1) := le_antisymm (mono n le_rfl) h
  unfold F at eq
  rw [Nat.succ_mul (n+1)] at eq
  have hk := hp n le_rfl
  rcases le_or_gt (q n) (r n) with h'|h'
  · have hh := down h'
    have he' : q n = K := by omega
    refine ⟨he',by omega,?_⟩
    rw [decompose n,he',Nat.succ_mul (n+1)]
    omega
  · have hh := (up h').1; omega

/-- Visiting the target residue suffices, including when it has been used. -/
theorem hit {n m : ℕ} (h : r n = m) : ∃ i ≤ n+1, A125717 i = m := by
  by_cases he : q n = 0
  · exact ⟨n+1,le_rfl,by rw [decompose,h,he]; simp⟩
  obtain ⟨i,hi,hv⟩ := blocked (n:=n) (k:=0) (by omega)
  exact ⟨i,by omega,by simpa [h] using hv⟩

theorem inverse_iff (m : ℕ) : a m ≠ -1 ↔ ∃ i, A125717 i = m := by
  unfold a
  split
  · next h => exact ⟨fun _ => h,fun _ => by omega⟩
  · next h => simp [h]

/-- An exact equivalent, separating targets seen by time m from those
that still require a bottom-level hit after time m. -/
theorem exact_criterion :
    (type_of% @OMA.S_oeis_a245340.main) ↔
      ∀ m, m ∉ pre m → ∃ n ≥ m, r n = m := by
  change (∀ m, a m ≠ -1) ↔ _
  constructor
  · intro h m hm
    obtain ⟨i,hi⟩ := (inverse_iff m).mp (h m)
    have hlt : m < i := lt_of_not_ge (fun he => hm ((appeared m _).mpr ⟨i,he,hi⟩))
    cases i with
    | zero => omega
    | succ i =>
      have eq : A125717 (i+1) % (i+1) = r i := (next_spec i).2
      rw [hi,Nat.mod_eq_of_lt hlt] at eq
      exact ⟨i,by omega,eq.symm⟩
  · intro h m
    apply (inverse_iff m).mpr
    by_cases hm : m ∈ pre m
    · obtain ⟨i,_,hi⟩ := (appeared _ _).mp hm
      exact ⟨i,hi⟩
    obtain ⟨n,_,hn⟩ := h m hm
    obtain ⟨i,_,hi⟩ := hit hn
    exact ⟨i,hi⟩

#print axioms injective
#print axioms level_bound
#print axioms regular_cross
#print axioms skipped
#print axioms first_record
#print axioms exact_criterion
end Quet

end


/-! # Counting a square array with at most one overlap per pair of rows -/
namespace Quet
open Finset

theorem rows_card {s : ℕ} (f : ℕ → ℕ → ℕ)
    (hinj : ∀ i < s, ∀ j < s, ∀ k < s, f i j = f i k → j = k)
    (hpair : ∀ i < s, ∀ i' < s, i ≠ i' → ∀ j < s, ∀ j' < s,
      ∀ k < s, ∀ k' < s, f i j = f i' j' → f i k = f i' k' → j = k) :
    s*s ≤ 2*((range s).biUnion (fun i => (range s).image (f i))).card := by
  let A := fun i => (range s).image (f i)
  have hA (i) (hi : i < s) : (A i).card = s := by
    exact (card_image_of_injOn fun j hj k hk => hinj i hi j (mem_range.mp hj) k
      (mem_range.mp hk)).trans (card_range _)
  have hp (i) (hi : i < s) (j) (hj : j ∈ range i) : (A i ∩ A j).card ≤ 1 := by
    have hji := mem_range.mp hj
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_inter.mp hy).1
    obtain ⟨c,hc,hac⟩ := mem_image.mp (mem_inter.mp hx).2
    obtain ⟨d,hd,hbd⟩ := mem_image.mp (mem_inter.mp hy).2
    exact congrArg (f i) (hpair i hi j (hji.trans hi) hji.ne' a (mem_range.mp ha) c
      (mem_range.mp hc) b (mem_range.mp hb) d (mem_range.mp hd) hac.symm hbd.symm)
  have hu (i) (hi : i ≤ s) : 2*i*s+i ≤ 2*((range i).biUnion A).card+i*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hv := card_biUnion_le_card_mul (range i) (fun j => A i ∩ A j) 1 (hp i hi)
      rw [card_range,mul_one] at hv
      have he : A i ∩ (range i).biUnion A ⊆ (range i).biUnion (fun j => A i ∩ A j) := by
        intro u h
        obtain ⟨j,hj,hju⟩ := mem_biUnion.mp (mem_inter.mp h).2
        exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨(mem_inter.mp h).1,hju⟩⟩
      have hh := card_union_add_card_inter (A i) ((range i).biUnion A)
      rw [range_add_one,biUnion_insert]
      linarith only [ih (Nat.le_of_succ_le hi), (card_le_card he).trans hv,hh,hA i hi]
  change s*s ≤ 2*((range s).biUnion A).card
  linarith only [hu s le_rfl, Nat.zero_le s]

end Quet


open OMA.S_oeis_a245340
noncomputable section
namespace Quet

/-!
# A sublinear bound for the record levels

At a first record of height K at step N, use the s occupied slots
immediately below its top. Each arose at an earlier time t just below
N, and itself certifies occupancy of a second row of s slots. For
s² ≤ K, two such rows have at most one slot in common. All those
distinct slots must have been created in a short suffix of the past.
-/

private def priorTime (N i : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, A125717 t = A125717 N - (i+1)*N then Nat.find h else 0

private theorem priorTime_spec {N i : ℕ} (hp : 0 < N) (hi : (i+1)*N ≤ A125717 N) :
    priorTime N i < N ∧ A125717 (priorTime N i) + (i+1)*N = A125717 N := by
  classical
  obtain _|n := N
  · omega
  have hq : i < q n := by
    by_contra! hn
    have h := Nat.mul_le_mul_left (n+1) hn
    rw [decompose] at hi
    nlinarith [r_le n]
  obtain ⟨t,ht,he⟩ := blocked (n := n) (k := q n - (i+1)) (by omega)
  have hv : A125717 t + (i+1)*(n+1) = A125717 (n+1) := by
    rw [he,decompose n,mul_comm (i+1),add_assoc,← Nat.mul_add,Nat.sub_add_cancel hq]
  have h : ∃ t, A125717 t = A125717 (n+1) - (i+1)*(n+1) := ⟨t,by omega⟩
  have hh : priorTime (n+1) i = t := by
    unfold priorTime
    rw [dif_pos h]
    apply injective
    rw [Nat.find_spec h]
    omega
  rw [hh]
  exact ⟨by omega,hv⟩

private theorem early_bound {K n : ℕ} (hp : ∀ i < n, q i < K)
    {t : ℕ} (ht : t < n+1) : A125717 t ≤ K*t ∧ (0 < t → A125717 t < K*t) := by
  cases t with
  | zero => simp [A125717,pre]
  | succ t =>
    have hq := Nat.mul_le_mul_left (t+1) (show q t+1 ≤ K from hp t (by omega))
    rw [decompose]
    have hh : r t + (t+1)*q t < K*(t+1) := by nlinarith [r_le t]
    exact ⟨hh.le,fun _ => hh⟩


private theorem aligned {a b e f N : ℕ} (he : e < N) (hf : f < N)
    (h : a*N+f=b*N+e) : a=b ∧ e=f := by
  have hab : a = b := by
    rcases lt_trichotomy a b with h'|h'|h'
    · have hp := Nat.mul_le_mul_right N (show a+1 ≤ b from h')
      rw [Nat.succ_mul] at hp
      omega
    · exact h'
    · have hp := Nat.mul_le_mul_right N (show b+1 ≤ a from h')
      rw [Nat.succ_mul] at hp
      omega
  subst b
  omega

private theorem pair_only {i i' j j' k k' u v : ℕ} (hne : u ≠ v)
    (h : i+j+2=i'+j'+2 ∧ (j+1)*u=(j'+1)*v)
    (h' : i+k+2=i'+k'+2 ∧ (k+1)*u=(k'+1)*v) : j = k := by
  have aux (a b c d : ℕ) (h₁ : (a+1)*u=(b+1)*v) (h₂ : (c+1)*u=(d+1)*v)
      (h₃ : a+d=c+b) (hlt : a < c) : False := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hlt.le
    have he : d = b+m := by omega
    rw [hm,he] at h₂
    have hc : m*u=m*v := by nlinarith only [h₁,h₂]
    exact hne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hc)
  rcases lt_trichotomy j k with hl|hl|hl
  · exact False.elim (aux j j' k k' h.2 h'.2 (by omega) hl)
  · exact hl
  · exact False.elim (aux k k' j j' h'.2 h.2 (by omega) hl)

private theorem overlap {s N : ℕ} {t : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (hT : ∀ i < s, t i < N ∧ A125717 (t i)+(i+1)*N = A125717 N)
    (hE : ∀ i < s, s*(N-t i) < N)
    (hF : ∀ i < s, ∀ j < s, A125717 (f i j)+(j+1)*t i=A125717 (t i)) :
    ∀ i < s, ∀ i' < s, i ≠ i' →
      ∀ j < s, ∀ j' < s, ∀ k < s, ∀ k' < s,
        f i j = f i' j' → f i k = f i' k' → j = k := by
  intro i hi i' hi' hne
  have aux (a b : ℕ) (ha : a < s) (hb : b < s) :
      A125717 (f a b)+(a+b+2)*N = A125717 N+(b+1)*(N-t a) := by
    have hh := Nat.sub_add_cancel (hT a ha).1.le
    nlinarith only [(hT a ha).2, hF a ha b hb,congrArg ((b+1)*·) hh]
  have he (a b : ℕ) (ha : a < s) (hb : b < s) : (b+1)*(N-t a) < N :=
    (Nat.mul_le_mul_right _ (show b+1 ≤ s from hb)).trans_lt (hE a ha)
  have hs (b b' : ℕ) (hb : b < s) (hb' : b' < s) (heq : f i b = f i' b') :
      i+b+2=i'+b'+2 ∧ (b+1)*(N-t i)=(b'+1)*(N-t i') := by
    have h := aux i b hi hb
    rw [heq] at h
    exact aligned (he i b hi hb) (he i' b' hi' hb') (by have := aux i' b' hi' hb'; omega)
  have hu : N-t i ≠ N-t i' := by
    intro h
    obtain ⟨hta,hva⟩ := hT i hi
    obtain ⟨htb,hvb⟩ := hT i' hi'
    rw [show t i = t i' by omega] at hva
    have hh : (i+1)*N=(i'+1)*N := by omega
    have hh' := Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) hh
    omega
  exact fun j hj j' hj' k hk k' hk' he he' =>
    pair_only hu (hs j j' hj hj' he) (hs k k' hk hk' he')

private theorem suffix_count {s K N : ℕ} {f : ℕ → ℕ → ℕ}
    (hs : 0 < s) (hK : 0 < K)
    (hl : s*s ≤ 2*((Finset.range s).biUnion
      (fun i => (Finset.range s).image (f i))).card)
    (hu : ∀ i < s, ∀ j < s, f i j < N ∧ K*N ≤ K*(f i j)+2*s*N) :
    K*s ≤ 4*N := by
  let d := 2*s*N/K
  have hsub : (Finset.range s).biUnion (fun i => (Finset.range s).image (f i)) ⊆
      Finset.Ico (N-d) N := by
    intro v hv
    obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨h₁,h₂⟩ := hu i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    have hd : N - f i j ≤ d := by
      apply (Nat.le_div_iff_mul_le hK).mpr
      rw [mul_comm,Nat.mul_sub]
      omega
    exact Finset.mem_Ico.mpr ⟨by omega,h₁⟩
  have hh := hl.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
  rw [Nat.card_Ico] at hh
  have hle : s*s ≤ 2*d := by omega
  have hdk : d*K ≤ 2*s*N := Nat.div_mul_le_self _ _
  apply Nat.le_of_mul_le_mul_right _ hs
  nlinarith only [Nat.mul_le_mul_right K hle,hdk]

theorem record_bound {n K s : ℕ} (he : q n = K) (hp : ∀ i < n, q i < K)
    (hs : 2*s < K) (hsq : s*s ≤ K) : K*s ≤ 4*(n+1) := by
  by_cases hs' : s = 0
  · simp [hs']
  have hsp : 0 < s := by omega
  have hk : 0 < K := by omega
  let N := n+1
  have hn : 0 < N := Nat.succ_pos _
  let t := priorTime N
  let f := fun i => priorTime (t i)
  have hmax : K*N ≤ A125717 N := by
    unfold N
    rw [decompose,he,mul_comm K]
    omega
  have hT (i : ℕ) (hi : i < s) :
      t i < N ∧ A125717 (t i)+(i+1)*N=A125717 N :=
    priorTime_spec hn ((Nat.mul_le_mul_right N (by omega : i+1 ≤ K)).trans hmax)
  have hmid (i : ℕ) (hi : i < s) : s*N < A125717 (t i) := by
    have hlo := Nat.mul_lt_mul_of_pos_right (by omega : s+(i+1)<K) hn
    rw [Nat.add_mul] at hlo
    have := (hT i hi).2
    omega
  have hpos (i : ℕ) (hi : i < s) : 0 < t i := by
    have h := (early_bound hp (hT i hi).1).1
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',mul_zero] at h
    have := hmid i hi
    rw [Nat.eq_zero_of_le_zero h'] at this
    omega
  have hE (i : ℕ) (hi : i < s) : s*(N-t i) < N := by
    have hh := (early_bound hp (hT i hi).1).2 (hpos i hi)
    have hv := (hT i hi).2
    have hu : K * (N-t i) < s*N := by
      rw [Nat.mul_sub]
      have := Nat.mul_le_mul_right N (show i+1 ≤ s from hi)
      have hprod := Nat.mul_pos hsp hn
      omega
    apply Nat.lt_of_mul_lt_mul_left (a := K)
    rw [mul_left_comm]
    exact (Nat.mul_lt_mul_of_pos_left hu hsp).trans_le (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hsq)
  have hF (i : ℕ) (hi : i < s) (j : ℕ) (hj : j < s) :
      f i j < t i ∧ A125717 (f i j)+(j+1)*t i=A125717 (t i) :=
    priorTime_spec (hpos i hi) ((Nat.mul_le_mul (show j+1 ≤ s from hj)
      (hT i hi).1.le).trans (hmid i hi).le)
  have hinj : ∀ i < s, ∀ j < s, ∀ k < s, f i j = f i k → j = k := by
    intro i hi j hj k hh hf
    have h := (hF i hi j hj).2
    rw [hf] at h
    have heq : (j+1)*t i = (k+1)*t i := by
      have := (hF i hi k hh).2
      omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (hpos i hi) heq)
  have hrow := rows_card f hinj (overlap hT hE (fun i hi j hj => (hF i hi j hj).2))
  apply suffix_count hsp hk hrow
  intro i hi j hj
  obtain ⟨ht,hv⟩ := hT i hi
  obtain ⟨hf,hw⟩ := hF i hi j hj
  have hu := (early_bound hp (hf.trans ht)).1
  refine ⟨hf.trans ht,?_⟩
  have h₁ := Nat.mul_le_mul_right N (show i+1 ≤ s from hi)
  have h₂ := Nat.mul_le_mul (show j+1 ≤ s from hj) ht.le
  change K*N ≤ K*f i j + 2*s*N
  nlinarith only [hmax,hu,h₁,h₂,hv,hw]

#print axioms record_bound
end Quet

end

open OMA.S_oeis_a245340
namespace Quet
theorem cube_of_records
    (records : ∀ {n K s : ℕ}, q n = K → (∀ i < n, q i < K) →
      2*s < K → s*s ≤ K → K*s ≤ 4*(n+1)) (n : ℕ) :
    (q n)^3 ≤ 64*(n+1)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : ∀ i < n, q i < q n
    · let K := q n
      by_cases hs : K ≤ 4
      · have h := Nat.pow_le_pow_left hs 3
        exact h.trans (by change 64 ≤ 64*(n+1)^2; exact Nat.le_mul_of_pos_right _ (by positivity))
      let t := Nat.sqrt K
      have ht : t*t ≤ K := Nat.sqrt_le _
      have lt : K < (t+1)*(t+1) := Nat.lt_succ_sqrt _
      have hpos : 1 ≤ t := by nlinarith
      have ha : 2*t < K := by
        by_contra! h
        have he := Nat.mul_le_mul h h
        nlinarith [show (K-4)*K > 0 by exact Nat.mul_pos (by omega) (by omega),
          Nat.sub_add_cancel (by omega : 4 ≤ K)]
      have hb : K ≤ 4*(t*t) := by nlinarith
      have h := records (n:=n) (K:=K) rfl hp ha ht
      calc
        _ = K^2 * K := by change K^3 = _; ring
        _ ≤ K^2 * (4*(t*t)) := Nat.mul_le_mul_left _ hb
        _ = 4*(K*t)^2 := by ring
        _ ≤ 4*(4*(n+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
        _ = _ := by ring
    push Not at hp
    obtain ⟨j,hj,he⟩ := hp
    exact (Nat.pow_le_pow_left he 3).trans ((ih j hj).trans
      (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.succ_le_succ hj.le) _)))
#print axioms cube_of_records
end Quet


open OMA.S_oeis_a245340
namespace Quet

/-- If the current residue is below m, the next wrap occurs within
2m−1 steps. After it, the residue is large enough to cross m. -/
theorem prompt_cross (m N : ℕ) (hN : 2*m ≤ N+1) :
    ∃ n, N ≤ n ∧ n ≤ 3*N+4*m+1 ∧ crosses m n := by
  by_cases hr : m ≤ r N
  · obtain ⟨i,hi,hj,hc⟩ := find_cross hr
    have := r_le N
    exact ⟨i,hi,by omega,hc⟩
  obtain ⟨i,hi,hj,_,hk⟩ := find_cross (N := N) (Nat.zero_le (r N))
  have hu := (up (n := i) (by omega)).2
  obtain ⟨n,hn,hl,hc⟩ := find_cross (N := i+1) (m := m) (by omega)
  have := r_le (i+1)
  exact ⟨n,by omega,by omega,hc⟩

private theorem residue_seen (n : ℕ) : ∃ i ≤ n+1, A125717 i = r n := by
  by_cases h : q n = 0
  · exact ⟨n+1,le_rfl,by rw [decompose,h,mul_zero,add_zero]⟩
  obtain ⟨i,hi,he⟩ := blocked (n := n) (k := 0) (by omega)
  exact ⟨i,by omega,by simpa using he⟩

/-- The first 10m+1 terms bracket m by values at distance at most
the cube root of 6400m². At a wrap, zero serves as the lower endpoint. -/
theorem bracket (m : ℕ) :
    ∃ i ≤ 10*m, ∃ j ≤ 10*m, A125717 j ≤ m ∧ m ≤ A125717 i ∧
      (A125717 i - A125717 j)^3 ≤ 64*(10*m)^2 := by
  by_cases hm : m = 0
  · subst m
    exact ⟨0,by simp,0,by simp,by simp [A125717,pre]⟩
  obtain ⟨n,_,hb,hlo,hhi⟩ := prompt_cross m (2*m-1) (by omega)
  have hi : n+2 ≤ 10*m := by omega
  obtain ⟨i,ht,he⟩ := residue_seen n
  have hl : ∃ j ≤ n+2, A125717 j ≤ m ∧ r n ≤ A125717 j + q n := by
    rcases le_or_gt (q n) (r n) with h|h
    · obtain ⟨j,hj,he'⟩ := residue_seen (n+1)
      have := down h
      exact ⟨j,hj,by omega,by omega⟩
    · exact ⟨0,Nat.zero_le _,by simp [A125717,pre],by omega⟩
  obtain ⟨j,hj,hjm,hl⟩ := hl
  refine ⟨i,by omega,j,hj.trans hi,hjm,by omega,?_⟩
  exact (Nat.pow_le_pow_left (show A125717 i - A125717 j ≤ q n by omega) 3).trans
    ((cube_of_records (@record_bound) n).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

theorem small_holes (m : ℕ) :
    ∃ i ≤ 10*m, m ≤ A125717 i ∧ (A125717 i - m)^3 ≤ 64*(10*m)^2 := by
  obtain ⟨i,hi,j,_,hl,hu,hb⟩ := bracket m
  exact ⟨i,hi,hu,(Nat.pow_le_pow_left (Nat.sub_le_sub_left hl _) 3).trans hb⟩

#print axioms prompt_cross
#print axioms bracket
#print axioms small_holes
end Quet

open OMA.S_oeis_a245340
namespace Quet

/-- k+1 consecutive (1,3) pairs, starting at b + 1 + 4k.
The last 3-step starts at b. -/
def run13 (b k : ℕ) : Prop :=
  ∃ n, r n = b+1+4*k ∧ ∀ j ≤ k, q (n+2*j) = 1 ∧ q (n+2*j+1) = 3

theorem pairs_cover {b k : ℕ} (h : run13 b k) :
    ∀ j ≤ k, (∃ i, A125717 i = b+4*j) ∧ (∃ i, A125717 i = b+4*j+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨n,hr,hq⟩ := h
    have h0 : q n = 1 ∧ q (n+1) = 3 := by simpa using hq 0 (by omega)
    have hd := down (n:=n) (by omega)
    intro j hj
    by_cases he : j = k
    · obtain ⟨i,_,hi⟩ := blocked (n:=n+1) (k:=0) (by omega)
      obtain ⟨t,_,ht⟩ := blocked (n:=n) (k:=0) (by omega)
      simp only [Nat.mul_zero, Nat.add_zero] at hi ht
      exact ⟨⟨i,by omega⟩,⟨t,by omega⟩⟩
    have h1 := down (n:=n+1) (by omega)
    apply ih (k-1) (by omega) _ j (by omega)
    refine ⟨n+1+1,by omega,?_⟩
    intro t ht
    rw [show n+1+1+2*t = n+2*(t+1) by omega]
    exact hq (t+1) (by omega)

/-- Opposite phases of unbounded length suffice. The two runs need
not occur consecutively or have the same length. -/
theorem surjective_of_phases
    (hp : ∀ j, ∃ k ≥ j, run13 1 k) (hp' : ∀ j, ∃ k ≥ j, run13 3 k) :
    type_of% @OMA.S_oeis_a245340.main := by
  change ∀ m : ℕ, a m ≠ -1
  intro m
  apply (inverse_iff m).mpr
  by_cases hm : m = 0
  · exact ⟨0,by simp [hm,A125717,pre]⟩
  let j := (m-1)/4
  obtain ⟨k,hk,hr⟩ := hp j
  obtain ⟨k',hk',hr'⟩ := hp' j
  obtain ⟨⟨i,hi⟩,⟨t,ht⟩⟩ := pairs_cover hr j hk
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := pairs_cover hr' j hk'
  have : m = 1+4*j ∨ m = 2+4*j ∨ m = 3+4*j ∨ m = 4+4*j := by unfold j; omega
  rcases this with h|h|h|h
  · exact ⟨i,by omega⟩
  · exact ⟨t,by omega⟩
  · exact ⟨u,by omega⟩
  · exact ⟨v,by omega⟩
#print axioms pairs_cover
#print axioms surjective_of_phases
end Quet

namespace Quet
theorem level_cube (n : ℕ) : (q n)^3 ≤ 64*(n+1)^2 := by
  apply cube_of_records
  exact @record_bound
#print axioms level_cube
end Quet
