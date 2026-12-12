import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Interval
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.Hall.Finite

/- Partial research only. A365739, LDJAI.
   The canonical longest definition is due to the statement author @jarrettbranch.
   Upstream a273caaac220385467a7578b33ec2839cbc4ce1e. -/
namespace OMA.S_oeis_a365739

/-- The length of the longest subsequence of `{m ∈ [1, N] : P m}` on which `phi` is
nondecreasing. -/
noncomputable def longest (P : ℕ → Prop) (N : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset ℕ, S.card = k ∧ (∀ m ∈ S, 1 ≤ m ∧ m ≤ N ∧ P m) ∧
    ∀ x ∈ S, ∀ y ∈ S, x < y → Nat.totient x ≤ Nat.totient y}

open Finset
open scoped Classical
noncomputable section

abbrev AllScore := longest (fun _ => True)
abbrev NonScore := longest (fun m => ¬ m.Prime)

def Chain (P : ℕ → Prop) (N : ℕ) (S : Finset ℕ) : Prop :=
  (∀ m ∈ S, 1 ≤ m ∧ m ≤ N ∧ P m) ∧
  ∀ x ∈ S, ∀ y ∈ S, x < y → Nat.totient x ≤ Nat.totient y

abbrev NC := Chain (fun m => ¬ m.Prime)
variable {N : ℕ} {P : ℕ → Prop} {S W : Finset ℕ}

lemma score_bounded (P : ℕ → Prop) (N : ℕ) :
    BddAbove {k | ∃ S : Finset ℕ, S.card = k ∧ Chain P N S} := by
  refine ⟨N, ?_⟩
  rintro k ⟨S,rfl,h⟩
  have hsub : S ⊆ Icc 1 N := fun x hx =>
    mem_Icc.mpr ⟨(h.1 x hx).1,(h.1 x hx).2.1⟩
  simpa using card_le_card hsub

lemma attain (P : ℕ → Prop) (N : ℕ) :
    ∃ S : Finset ℕ, S.card = longest P N ∧ Chain P N S := by
  apply Nat.sSup_mem _ (score_bounded P N)
  exact ⟨0, ∅, rfl, by simp [Chain]⟩

lemma chain_bound (h : Chain P N S) : S.card ≤ longest P N :=
  le_csSup (score_bounded P N) ⟨S, rfl, h⟩

def Primes (N : ℕ) : Finset ℕ := (Icc 4 N).filter Nat.Prime

def blockers (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  S.filter fun m => p < m ∧ m.totient < p - 1

lemma small_bound {m : ℕ} (hm : 2 < m) : 2 ≤ m.totient := by
  have h := Nat.totient_pos.mpr (show 0 < m by omega)
  by_contra! hn
  have := Nat.totient_eq_one_iff.mp (show m.totient = 1 by omega)
  omega

lemma exchange (hN : 3 ≤ N) (hs : NC N S) (hw : W ⊆ Primes N) :
    S.card + W.card + 2 ≤ AllScore N + (W.biUnion (blockers S)).card := by
  let D := W.biUnion (blockers S)
  let T := S \ D
  let R := insert 2 (insert 3 W)
  have hD : D ⊆ S := by
    intro m hm
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hm
    exact (mem_filter.mp hp).1
  have hW : ∀ p ∈ W, (4 ≤ p ∧ p ≤ N) ∧ p.Prime :=
    fun p hp => ⟨mem_Icc.mp (mem_filter.mp (hw hp)).1, (mem_filter.mp (hw hp)).2⟩
  have hR : ∀ p ∈ R, 1 ≤ p ∧ p ≤ N ∧ p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨by decide, by omega, Nat.prime_two⟩
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨by decide, hN, Nat.prime_three⟩
    exact ⟨le_trans (by decide : 1 ≤ 4) (hW p hp).1.1,(hW p hp).1.2,(hW p hp).2⟩
  have hT : T ⊆ S := sdiff_subset
  have dis : Disjoint T R := disjoint_left.mpr fun m hm hr =>
    (hs.1 m (hT hm)).2.2 (hR m hr).2.2
  have hC : Chain (fun _ => True) N (T ∪ R) := by
    constructor
    · intro m hm
      rcases mem_union.mp hm with h|h
      · exact ⟨(hs.1 m (hT h)).1,(hs.1 m (hT h)).2.1,trivial⟩
      · exact ⟨(hR m h).1,(hR m h).2.1,trivial⟩
    intro x hx y hy hxy
    rcases mem_union.mp hy with hy|hy
    · rcases mem_union.mp hx with hx|hx
      · exact hs.2 x (hT hx) y (hT hy) hxy
      rw [Nat.totient_prime (hR x hx).2.2]
      rcases mem_insert.mp hx with rfl|hx
      · have := small_bound hxy
        omega
      rcases mem_insert.mp hx with rfl|hx
      · exact small_bound (by omega)
      by_contra! hv
      exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr
        ⟨x,hx,mem_filter.mpr ⟨hT hy,hxy,hv⟩⟩)
    · rw [Nat.totient_prime (hR y hy).2.2]
      have := Nat.totient_le x
      omega
  have cr : R.card = W.card + 2 := by
    have n3 : 3 ∉ W := fun h => by have := (hW 3 h).1.1; omega
    have n2 : 2 ∉ W := fun h => by have := (hW 2 h).1.1; omega
    simp [R,n2,n3]
  have h := chain_bound hC
  rw [card_union_of_disjoint dis,cr] at h
  have e : T.card + D.card = S.card := card_sdiff_add_card_eq_card hD
  change S.card + W.card + 2 ≤ longest (fun _ => True) N + D.card
  omega

/-- Splitting a maximum chain at its prime entries provides the reverse bound. -/
lemma split_optimum (N : ℕ) :
    ∃ S W : Finset ℕ, NC N S ∧ W ⊆ Primes N ∧
      W.biUnion (blockers S) = ∅ ∧ AllScore N ≤ S.card + W.card + 2 := by
    obtain ⟨C,hc,hC⟩ := attain (fun _ => True) N
    let S := C.filter (fun m => ¬ m.Prime)
    let W := C.filter (fun p => 4 ≤ p ∧ p.Prime)
    have hs : S ⊆ C := filter_subset _ _
    have hw : W ⊆ C := filter_subset _ _
    have hS : NC N S := by
      refine ⟨fun m hm => ⟨(hC.1 m (hs hm)).1,(hC.1 m (hs hm)).2.1,
        (mem_filter.mp hm).2⟩, ?_⟩
      exact fun x hx y hy => hC.2 x (hs hx) y (hs hy)
    have hW : W ⊆ Primes N := by
      intro p hp
      obtain ⟨hpc,h4,pr⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h4,(hC.1 p hpc).2.1⟩,pr⟩
    have he : W.biUnion (blockers S) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨p,hp,hmp⟩ := mem_biUnion.mp hm
      obtain ⟨hms,hpm,hlt⟩ := mem_filter.mp hmp
      have he' := hC.2 p (hw hp) m (hs hms) hpm
      rw [Nat.totient_prime (mem_filter.mp (hW hp)).2] at he'
      exact hlt.not_ge he'
    have sub : C ⊆ insert 2 (insert 3 (S ∪ W)) := by
      intro x hx
      by_cases pr : x.Prime
      · have := pr.two_le
        by_cases h4 : 4 ≤ x
        · exact mem_insert_of_mem (mem_insert_of_mem
            (mem_union_right S (mem_filter.mpr ⟨hx,h4,pr⟩)))
        have : x = 2 ∨ x = 3 := by omega
        simp only [mem_insert]
        tauto
      · exact mem_insert_of_mem (mem_insert_of_mem
          (mem_union_left W (mem_filter.mpr ⟨hx,pr⟩)))
    refine ⟨S,W,hS,hW,he,?_⟩
    have b := card_le_card sub
    have e := card_insert_le 2 (insert 3 (S ∪ W))
    have f := card_insert_le 3 (S ∪ W)
    have g := card_union_le S W
    change C.card = AllScore N at hc
    omega

/-- A gain is possible precisely when the primes offered exceed the number
of blockers plus the initial deficit of the chosen nonprime chain. -/
theorem gap_iff_exchange (hN : 3 ≤ N) :
    NonScore N + 2 < AllScore N ↔
      ∃ S W : Finset ℕ, NC N S ∧ W ⊆ Primes N ∧
        NonScore N + (W.biUnion (blockers S)).card < S.card + W.card := by
  constructor
  · intro h
    obtain ⟨S,W,hS,hW,he,b⟩ := split_optimum N
    refine ⟨S,W,hS,hW,?_⟩
    rw [he,card_empty]
    omega
  · rintro ⟨S,W,hs,hw,h⟩
    have := exchange hN hs hw
    omega

/-- Failure forces a simultaneous system of distinct blockers in every optimum. -/
theorem failure_matching (hN : 3 ≤ N) (h : AllScore N ≤ NonScore N + 2)
    (hs : NC N S) (opt : S.card = NonScore N) :
    ∃ f : ↥(Primes N) → ℕ, Function.Injective f ∧
      ∀ p, f p ∈ S ∧ p.val < f p ∧ (f p).totient < p.val - 1 := by
  have hall : ∀ W : Finset ↥(Primes N),
      W.card ≤ (W.biUnion fun p => blockers S p.val).card := by
    intro W
    let U := W.image Subtype.val
    have hu : U ⊆ Primes N := by
      intro p hp
      obtain ⟨q,_,rfl⟩ := mem_image.mp hp
      exact q.property
    have hc : U.card = W.card := card_image_of_injective W Subtype.val_injective
    have he : U.biUnion (blockers S) = W.biUnion (fun p => blockers S p.val) := by
      ext m
      simp [U]
    have b := exchange hN hs hu
    rw [hc,he,opt] at b
    omega
  obtain ⟨f,hf,hb⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun p : ↥(Primes N) => blockers S p.val)).mp hall
  exact ⟨f,hf,fun p => mem_filter.mp (hb p)⟩

/-- Each prime above three must either use a different conflicting member
of S or spend one of r distinct exceptions. -/
def Matched (N : ℕ) (S : Finset ℕ) (r : ℕ) : Prop :=
  ∃ f : ↥(Primes N) → ℕ ⊕ ℕ, Function.Injective f ∧
    ∀ p, f p ∈ (blockers S p.val).disjSum (range r)

lemma matched_iff (r : ℕ) :
    Matched N S r ↔ ∀ W ⊆ Primes N, W.card ≤ (W.biUnion (blockers S)).card + r := by
  unfold Matched
  rw [← all_card_le_biUnion_card_iff_existsInjective'
    (fun p : ↥(Primes N) => (blockers S p.val).disjSum (range r))]
  constructor
  · intro h W hw
    let U : Finset ↥(Primes N) := W.subtype (· ∈ Primes N)
    have hc : U.card = W.card := by
      rw [show U = _ from rfl, card_subtype,filter_eq_self.mpr hw]
    have sub : (U.biUnion fun p => (blockers S p.val).disjSum (range r)) ⊆
        (W.biUnion (blockers S)).disjSum (range r) := by
      intro x hx
      obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
      cases x with
      | inl m => exact inl_mem_disjSum.mpr (mem_biUnion.mpr
          ⟨p.val,mem_subtype.mp hp,inl_mem_disjSum.mp hx⟩)
      | inr m => exact inr_mem_disjSum.mpr (inr_mem_disjSum.mp hx)
    have b := (h U).trans (card_le_card sub)
    rw [hc,card_disjSum,card_range] at b
    exact b
  · intro h U
    by_cases empty : U = ∅
    · simp [empty]
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr empty
    let W := U.image Subtype.val
    have hc : W.card = U.card := card_image_of_injective U Subtype.val_injective
    have hw : W ⊆ Primes N := by
      intro q hq
      obtain ⟨q,_,rfl⟩ := mem_image.mp hq
      exact q.property
    have sub : (W.biUnion (blockers S)).disjSum (range r) ⊆
        (U.biUnion fun a => (blockers S a.val).disjSum (range r)) := by
      intro x hx
      cases x with
      | inl m =>
        obtain ⟨q,hq,hm⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hx)
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
        exact mem_biUnion.mpr ⟨a,ha,inl_mem_disjSum.mpr hm⟩
      | inr m => exact mem_biUnion.mpr ⟨p,hp,inr_mem_disjSum.mpr (inr_mem_disjSum.mp hx)⟩
    apply le_trans _ (card_le_card sub)
    rw [card_disjSum,card_range,← hc]
    exact h W hw

/-- A sharp upper bound on the extra gain is equivalent to a family of
padded matching problems involving only nonprime chains. -/
theorem score_duality (hN : 3 ≤ N) (k : ℕ) :
    AllScore N ≤ NonScore N + 2 + k ↔
    ∀ S, NC N S → Matched N S (NonScore N + k - S.card) := by
  constructor
  · intro h S hs
    rw [matched_iff]
    intro W hw
    have := exchange hN hs hw
    omega
  · intro h
    obtain ⟨S,W,hS,hW,he,b⟩ := split_optimum N
    have z := (matched_iff _).mp (h S hS) W hW
    rw [he,card_empty] at z
    have lb : S.card ≤ NonScore N := chain_bound hS
    omega


/-- The best nonprime continuation after p. -/
def tailScore (p N : ℕ) :=
  longest (fun m => ¬ m.Prime ∧ p < m ∧ p - 1 ≤ m.totient) N

theorem join_at_prime {p : ℕ} (hp : p.Prime) (hn : p ≤ N) :
    AllScore (p - 1) + 1 + tailScore p N ≤ AllScore N := by
  obtain ⟨L,hl,hL⟩ := attain (fun _ => True) (p-1)
  obtain ⟨R,hr,hR⟩ := attain (fun m => ¬ m.Prime ∧ p < m ∧ p - 1 ≤ m.totient) N
  have hpos := hp.two_le
  have left : ∀ m ∈ L, m < p := by
    intro m hm
    have := (hL.1 m hm).2.1
    omega
  have right : ∀ m ∈ R, p < m := fun m hm => (hR.1 m hm).2.2.2.1
  have extL : ∀ m ∈ insert p L, m ≤ p ∧ m.totient ≤ p - 1 := by
    intro m hm
    rcases mem_insert.mp hm with rfl|hm
    · exact ⟨le_rfl,le_of_eq (Nat.totient_prime hp)⟩
    have := left m hm
    have := Nat.totient_le m
    omega
  have dis : Disjoint (insert p L) R := disjoint_left.mpr
    fun m hm hmr => (right m hmr).not_ge (extL m hm).1
  have hc : Chain (fun _ => True) N (insert p L ∪ R) := by
    constructor
    · intro m hm
      rcases mem_union.mp hm with hm|hm
      · refine ⟨?_,le_trans (extL m hm).1 hn,trivial⟩
        rcases mem_insert.mp hm with rfl|hm
        · omega
        · exact (hL.1 m hm).1
      exact ⟨(hR.1 m hm).1,(hR.1 m hm).2.1,trivial⟩
    intro x hx y hy hxy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · rcases mem_insert.mp hy with rfl|hyl
      · rw [Nat.totient_prime hp]
        exact (extL x hx).2
      rcases mem_insert.mp hx with rfl|hx
      · exact False.elim ((left y hyl).not_ge hxy.le)
      exact hL.2 x hx y hyl hxy
    · exact (extL x hx).2.trans (hR.1 y hy).2.2.2.2
    · exact False.elim ((right x hx).not_ge (hxy.le.trans (extL y hy).1))
    · exact hR.2 x hx y hy hxy
  have b := chain_bound hc
  rw [card_union_of_disjoint dis, card_insert_of_notMem
    (show p ∉ L from fun hm => (left p hm).false), hl, hr] at b
  exact b

/-- The gap question reduces exactly to a single cut at a prime. -/
theorem gap_iff_last_prime :
    NonScore N + 2 < AllScore N ↔
    ∃ p ∈ Primes N, NonScore N + 2 < AllScore (p-1) + 1 + tailScore p N := by
  constructor
  · intro h
    obtain ⟨C,hc,hC⟩ := attain (fun _ => True) N
    change C.card = AllScore N at hc
    let Q := C.filter Nat.Prime
    have many : 2 < Q.card := by
      have hb : NC N (C.filter fun m => ¬ m.Prime) := by
        refine ⟨fun m hm => ⟨(hC.1 m (mem_filter.mp hm).1).1,
          (hC.1 m (mem_filter.mp hm).1).2.1,(mem_filter.mp hm).2⟩,?_⟩
        exact fun x hx y hy => hC.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      have b : (C.filter fun m => ¬ m.Prime).card ≤ NonScore N := chain_bound hb
      have t := card_filter_add_card_filter_not (s := C) Nat.Prime
      unfold Q
      omega
    have ne : Q.Nonempty := card_pos.mp (by omega)
    let p := Q.max' ne
    have pq : p ∈ Q := max'_mem Q ne
    obtain ⟨pc,pr⟩ := mem_filter.mp pq
    have high : 4 ≤ p := by
      by_contra! lt
      have sub : Q ⊆ Icc 2 3 := by
        intro x hx
        have b : x ≤ p := le_max' Q x hx
        exact mem_Icc.mpr ⟨(mem_filter.mp hx).2.two_le, by omega⟩
      have := card_le_card sub
      rw [Nat.card_Icc] at this
      omega
    refine ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨high,(hC.1 p pc).2.1⟩,pr⟩,?_⟩
    let L := C.filter (· < p)
    let R := C.filter (p < ·)
    have hL : Chain (fun _ => True) (p-1) L := by
      constructor
      · intro m hm
        obtain ⟨mc,ml⟩ := mem_filter.mp hm
        exact ⟨(hC.1 m mc).1,by omega,trivial⟩
      exact fun x hx y hy => hC.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    have hR : Chain (fun m => ¬ m.Prime ∧ p < m ∧ p - 1 ≤ m.totient) N R := by
      constructor
      · intro m hm
        obtain ⟨mc,ml⟩ := mem_filter.mp hm
        refine ⟨(hC.1 m mc).1,(hC.1 m mc).2.1,fun mp =>
          ml.not_ge (le_max' Q m (mem_filter.mpr ⟨mc,mp⟩)),ml,?_⟩
        rw [← Nat.totient_prime pr]
        exact hC.2 p pc m mc ml
      exact fun x hx y hy => hC.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    have sub : C ⊆ insert p (L ∪ R) := by
      intro m hm
      simp only [mem_insert,mem_union,L,R,mem_filter,hm,true_and]
      omega
    have a := card_le_card sub
    have b := card_insert_le p (L ∪ R)
    have c := card_union_le L R
    have d : L.card ≤ AllScore (p-1) := chain_bound hL
    have e : R.card ≤ tailScore p N := chain_bound hR
    omega
  · rintro ⟨p,hp,h⟩
    obtain ⟨hm,pr⟩ := mem_filter.mp hp
    exact h.trans_le (join_at_prime pr (mem_Icc.mp hm).2)


/-- A failed cutoff propagates pressure from every smaller prime cut.
Each optimum must supply enough blockers even for just that one prime. -/
theorem failure_pressure {p : ℕ} (hp : p.Prime) (hn : p ≤ N)
    (h : AllScore N ≤ NonScore N + 2) (hs : NC N S) (opt : S.card = NonScore N) :
    AllScore (p-1) ≤ NonScore (p-1) + (blockers S p).card + 1 := by
  let L := S.filter (· < p)
  let R := S.filter (fun m => p < m ∧ p-1 ≤ m.totient)
  have l : NC (p-1) L := by
    constructor
    · intro m hm
      obtain ⟨hx,hp'⟩ := mem_filter.mp hm
      exact ⟨(hs.1 m hx).1,by omega,(hs.1 m hx).2.2⟩
    exact fun x hx y hy => hs.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  have r : Chain (fun m => ¬ m.Prime ∧ p < m ∧ p-1 ≤ m.totient) N R := by
    constructor
    · intro m hm
      obtain ⟨hx,hm'⟩ := mem_filter.mp hm
      exact ⟨(hs.1 m hx).1,(hs.1 m hx).2.1,(hs.1 m hx).2.2,hm'⟩
    exact fun x hx y hy => hs.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  have sub : S ⊆ L ∪ blockers S p ∪ R := by
    intro m hm
    have ne : m ≠ p := fun e => (hs.1 m hm).2.2 (e.symm ▸ hp)
    simp only [mem_union,L,R,blockers,mem_filter,hm,true_and]
    omega
  have a := card_le_card sub
  have b := card_union_le (L ∪ blockers S p) R
  have c := card_union_le L (blockers S p)
  have d : L.card ≤ NonScore (p-1) := chain_bound l
  have e : R.card ≤ tailScore p N := chain_bound r
  have := join_at_prime hp hn
  omega

/-- Exact reduction of the original universal proposition. The right hand
side contains only nonprime chain data and prime versus composite comparisons. -/
theorem original_iff_unmatched :
    (∀ n : ℕ, 4 < n →
      longest (fun m => ¬ m.Prime) (10 ^ n) + 2 < longest (fun _ => True) (10 ^ n)) ↔
    ∀ n : ℕ, 4 < n → ∃ S, NC (10 ^ n) S ∧
      ¬ Matched (10 ^ n) S (NonScore (10 ^ n) - S.card) := by
  have one (n : ℕ) (hn : 4 < n) : 3 ≤ 10 ^ n :=
    le_trans (show 3 ≤ 10 ^ 5 by decide)
      (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hn)
  have point (n : ℕ) (hn : 4 < n) :
      NonScore (10 ^ n) + 2 < AllScore (10 ^ n) ↔
      ∃ S, NC (10 ^ n) S ∧ ¬ Matched (10 ^ n) S (NonScore (10 ^ n) - S.card) := by
    have e := score_duality (one n hn) 0
    simp only [Nat.add_zero] at e
    rw [← not_le,e]
    push Not
    rfl
  exact ⟨fun h n hn => (point n hn).mp (h n hn),fun h n hn => (point n hn).mpr (h n hn)⟩

end
end OMA.S_oeis_a365739
#print axioms OMA.S_oeis_a365739.gap_iff_exchange
#print axioms OMA.S_oeis_a365739.failure_matching
#print axioms OMA.S_oeis_a365739.score_duality
#print axioms OMA.S_oeis_a365739.original_iff_unmatched
#print axioms OMA.S_oeis_a365739.gap_iff_last_prime
#print axioms OMA.S_oeis_a365739.failure_pressure
