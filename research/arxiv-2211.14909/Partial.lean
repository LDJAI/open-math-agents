import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Partial results on log-convexity of fixed polyomino counts

Source: arXiv:2211.14909
Upstream statement credit: @jarrettbranch
Partial research: LDJAI. The conjecture is open. No solution declaration is provided.

Let `P(n)` be the number of polyominoes with `n` cells and `λ` Klarner's constant. The paper proves
`P(n) ≥ A n^{-T log n} λ^n`, and notes that *if we assume another popular conjecture that
P(n)/P(n-1) is increasing*, the `log n` can be removed. The upstream `main` states that popular conjecture.

Conventions:
* Polyominoes are fixed polyominoes (Klarner's constant is defined from them): finite sets of
  cells of `ℤ × ℤ`, connected through edge-adjacent cells, counted up to translation. Each class
  is counted once through its representative whose least cell, in the order comparing second
  coordinates first and then first coordinates, is `(0, 0)`.
* "`P(n)/P(n-1)` is increasing" is stated for `n ≥ 2` as `P(n)/P(n-1) ≤ P(n+1)/P(n)`, i.e.
  `P(n)^2 ≤ P(n-1) P(n+1)` (all values are positive).
-/

namespace OMA.S_arxiv_2211_14909

/-- The grid graph on `ℤ × ℤ`. -/
def grid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun a b => (a.1 = b.1 ∧ (a.2 - b.2 = 1)) ∨ (a.2 = b.2 ∧ (a.1 - b.1 = 1))

/-- `S` is a normalized fixed polyomino. -/
def IsPoly (S : Finset (ℤ × ℤ)) : Prop :=
  (0, 0) ∈ S ∧ (∀ c ∈ S, 0 < c.2 ∨ (c.2 = 0 ∧ 0 ≤ c.1)) ∧
    (grid.induce (S : Set (ℤ × ℤ))).Connected

/-- `P(n)`: the number of fixed polyominoes with `n` cells. -/
noncomputable def P (n : ℕ) : ℕ := Nat.card {S : Finset (ℤ × ℤ) // S.card = n ∧ IsPoly S}

theorem P_one : P 1 = 1 := by
  unfold P
  apply Nat.card_eq_one_iff_unique.mpr
  have he : ∀ S : Finset (ℤ × ℤ), S.card = 1 → IsPoly S → S = {(0,0)} := by
    intro S h g
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h
    rw [← show (0,0) = x from Finset.mem_singleton.mp g.1]
  constructor
  · constructor
    intro x y
    exact Subtype.ext ((he _ x.2.1 x.2.2).trans (he _ y.2.1 y.2.2).symm)
  · refine ⟨⟨{(0,0)}, by simp, by simp, ?_, ?_⟩⟩
    · simp
    · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      refine ⟨⟨(0,0), by simp⟩, ?_⟩
      intro w
      have hw : w = ⟨(0,0), by simp⟩ := Subtype.ext (Finset.mem_singleton.mp w.2)
      rw [hw]

open Finset
noncomputable def A (n : ℕ) : ℤ := P (n + 1)
noncomputable def C (n : ℕ) : ℤ :=
  A (n + 1) - ∑ i ∈ (range n).attach, C i.val * A (n - i.val)
termination_by n
decreasing_by exact mem_range.mp i.property

theorem renewal (n : ℕ) : A (n+1) = ∑ i ∈ range (n+1), C i * A (n-i) := by
  have h : A 0 = 1 := by simp [A, P_one]
  rw [sum_range_succ, Nat.sub_self,h,mul_one,C.eq_1 n,Finset.sum_attach _ (fun i => C i * A (n-i))]
  ring
theorem A_zero : A 0 = 1 := by simp [A, P_one]

theorem C_eq (n : ℕ) : C n = A (n+1) - ∑ i ∈ range n, C i * A (n-i) := by
  rw [C.eq_1 n, Finset.sum_attach _ (fun i => C i * A (n-i))]

theorem C_zero : C 0 = A 1 := by rw [C_eq]; simp

theorem tail_eq (n : ℕ) :
    ∑ i ∈ range n, C (i+1) * A (n-1-i) = A (n+1) - C 0 * A n := by
  rw [renewal n, sum_range_succ', Nat.sub_zero, add_sub_cancel_right]
  apply sum_congr rfl
  intro i _
  rw [show n-1-i = n-(i+1) by omega]

noncomputable def W (n i : ℕ) : ℤ := A (n+2) * A (n-i) - A (n+1) * A (n+1-i)
noncomputable def gap (n : ℕ) : ℤ := A n * A (n+2) - A (n+1)^2

theorem mass (n : ℕ) :
    ∑ i ∈ range (n+1), C i * W n i = A (n+1) * C (n+1) := by
  have eq : ∀ i, C i * W n i =
      A (n+2) * (C i * A (n-i)) - A (n+1) * (C i * A (n+1-i)) := by
    intro i; unfold W; ring
  simp_rw [eq]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← renewal n, C_eq (n+1)]
  ring

theorem residual (n : ℕ) :
    gap (n+1) = A (n+1) * C (n+2) - ∑ i ∈ range (n+1), C (i+1) * W n i := by
  have eq : ∀ i, C (i+1) * W n i =
      A (n+2) * (C (i+1) * A (n-i)) - A (n+1) * (C (i+1) * A (n+1-i)) := by
    intro i; unfold W; ring
  simp_rw [eq]
  have h := tail_eq (n+1)
  have h' := tail_eq (n+2)
  rw [sum_range_succ, show n+2-1 = n+1 by omega, Nat.sub_self, A_zero, mul_one] at h'
  rw [Nat.add_sub_cancel] at h
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h, eq_sub_of_add_eq h']
  unfold gap
  ring

theorem transport (n : ℕ) :
    C (n+1) * gap (n+1) = ∑ i ∈ range (n+1),
      (C (n+2) * C i - C (n+1) * C (i+1)) * W n i := by
  rw [residual]
  simp_rw [sub_mul, mul_assoc]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, mass]
  ring

private theorem box_walk {S : Finset (ℤ × ℤ)} {u v : (S : Set (ℤ × ℤ))}
    (p : (grid.induce (S : Set (ℤ × ℤ))).Walk u v) :
    -(p.length : ℤ) ≤ v.val.1 - u.val.1 ∧ v.val.1 - u.val.1 ≤ (p.length : ℤ) ∧
    -(p.length : ℤ) ≤ v.val.2 - u.val.2 ∧ v.val.2 - u.val.2 ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    rw [SimpleGraph.induce_adj, grid, SimpleGraph.fromRel_adj] at h
    omega

private def box (n : ℕ) : Finset (ℤ × ℤ) :=
  ((range (2*n+1)) ×ˢ (range (2*n+1))).image fun q => ((q.1 : ℤ)-n, (q.2 : ℤ)-n)

theorem in_box (n : ℕ) (S : Finset (ℤ × ℤ)) (hs : S.card = n) (h : IsPoly S) :
    S ⊆ box n := by
  intro c hc
  obtain ⟨p,hp⟩ := h.2.2.exists_isPath ⟨(0,0),h.1⟩ ⟨c,hc⟩
  have len := hp.length_lt
  change p.length < Fintype.card ↥S at len
  rw [Fintype.card_coe,hs] at len
  have b := box_walk p
  simp only [sub_zero] at b
  apply mem_image.mpr
  refine ⟨((c.1+n).toNat, (c.2+n).toNat), ?_, ?_⟩
  · rw [mem_product, mem_range, mem_range]
    dsimp
    omega
  · apply Prod.ext <;> dsimp <;> omega

theorem shapes_finite (n : ℕ) :
    Finite {S : Finset (ℤ × ℤ) // S.card = n ∧ IsPoly S} := by
  let f : {S : Finset (ℤ × ℤ) // S.card = n ∧ IsPoly S} → ↥(box n).powerset :=
    fun s => ⟨s.val, mem_powerset.mpr (in_box n s.val s.2.1 s.2.2)⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg (fun s : ↥(box n).powerset => s.val) h))

private def bar (n : ℕ) := (range (n+1)).image (fun i : ℕ => ((i : ℤ),(0 : ℤ)))

private theorem bar_mem {n i : ℕ} (hi : i ≤ n) : ((i : ℤ), (0 : ℤ)) ∈ bar n :=
  mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩

theorem bar_poly (n : ℕ) : IsPoly (bar n) := by
  have ho : ((0 : ℤ), (0 : ℤ)) ∈ bar n := by simpa using bar_mem (Nat.zero_le n)
  refine ⟨ho, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    simp
  · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨⟨(0,0),ho⟩, ?_⟩
    rintro ⟨c,hc⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    have aux (j : ℕ) (hj : j ≤ n) :
        (grid.induce (bar n : Set (ℤ × ℤ))).Reachable ⟨(0,0),ho⟩
          ⟨((j : ℤ),0), bar_mem hj⟩ := by
      induction j with
      | zero => exact SimpleGraph.Reachable.rfl
      | succ j ih =>
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        rw [SimpleGraph.induce_adj, grid, SimpleGraph.fromRel_adj]
        simp
    exact aux i (Nat.le_of_lt_succ (mem_range.mp hi))

theorem A_pos (n : ℕ) : 0 < A n := by
  unfold A P
  norm_cast
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨⟨bar n, ?_, bar_poly n⟩⟩, shapes_finite _⟩
  unfold bar
  rw [card_image_of_injective, card_range]
  intro i j h
  simpa using congrArg Prod.fst h

private theorem chain (a : ℕ → ℤ) (pos : ∀ i, 0 < a i)
    {j : ℕ} (h : ∀ i < j, a (i+1)^2 ≤ a i * a (i+2)) :
    ∀ i ≤ j, a (i+1) * a j ≤ a i * a (j+1) := by
  induction j with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact le_of_eq (mul_comm _ _)
  | succ j ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact le_of_eq (mul_comm _ _)
    have e := ih (fun k hk => h k (by omega)) i (by omega)
    have e₁ := mul_le_mul_of_nonneg_right e (pos (j+1)).le
    have e₂ := mul_le_mul_of_nonneg_left (h j (by omega)) (pos i).le
    apply (mul_le_mul_iff_right₀ (pos j)).mp
    nlinarith only [e₁,e₂]

theorem W_nonneg (n : ℕ) (h : ∀ j ≤ n, 0 ≤ gap j) (i : ℕ) (hi : i < n+1) :
    0 ≤ W n i := by
  have hh : ∀ k < n+1, A (k+1)^2 ≤ A k * A (k+2) :=
    fun k hk => sub_nonneg.mp (h k (by omega))
  have e := chain A A_pos hh (n-i) (by omega)
  rw [show n-i+1 = n+1-i by omega] at e
  unfold W
  exact sub_nonneg.mpr (by simpa only [mul_comm] using e)

theorem gap_zero : gap 0 = C 1 := by
  rw [gap, A_zero, C_eq 1, sum_range_succ, C_zero]
  simp [pow_two]

theorem original_iff :
    (∀ n : ℕ, 2 ≤ n → P n ^ 2 ≤ P (n-1) * P (n+1)) ↔ ∀ k, 0 ≤ gap k := by
  constructor
  · intro h k
    have e := h (k+2) (by omega)
    rw [show k+2-1 = k+1 by omega] at e
    unfold gap A
    apply sub_nonneg.mpr
    exact_mod_cast e
  · intro h n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 2 k, show k+2-1 = k+1 by omega]
    have e := sub_nonneg.mp (h k)
    unfold A at e
    exact_mod_cast e

theorem necessary (h : ∀ n : ℕ, 2 ≤ n → P n ^ 2 ≤ P (n-1) * P (n+1)) :
    ∀ j, 0 ≤ C j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rw [C_zero]; exact (A_pos 1).le
    | succ n =>
      have e := mass n
      have hm : 0 ≤ A (n+1) * C (n+1) := by
        rw [← e]
        exact sum_nonneg fun i hi => mul_nonneg (ih i (mem_range.mp hi))
          (W_nonneg n (fun k _ => original_iff.mp h k) i (mem_range.mp hi))
      exact nonneg_of_mul_nonneg_right hm (A_pos _)

theorem sufficient (pos : ∀ n, 0 < C n)
    (incr : ∀ n, C (n+1)^2 ≤ C n * C (n+2)) :
    ∀ n : ℕ, 2 ≤ n → P n ^ 2 ≤ P (n-1) * P (n+1) := by
  apply original_iff.mpr
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rw [gap_zero]; exact (pos _).le
    | succ n =>
      apply nonneg_of_mul_nonneg_right _ (pos (n+1))
      rw [transport]
      apply sum_nonneg
      intro i hi
      apply mul_nonneg _ (W_nonneg n (fun k hk => ih k (by omega)) i (mem_range.mp hi))
      have e := chain C pos (j := n+1) (fun k _ => incr k) i (mem_range.mp hi).le
      apply sub_nonneg.mpr
      simpa only [mul_comm] using e

theorem sharp_criterion :
    (∀ n : ℕ, 2 ≤ n → P n ^ 2 ≤ P (n-1) * P (n+1)) ↔
    0 ≤ C 1 ∧ ∀ n, (∑ i ∈ range (n+1), C (i+1) * W n i) ≤ A (n+1) * C (n+2) := by
  rw [original_iff, ← gap_zero]
  constructor
  · intro h
    refine ⟨h 0, fun n => ?_⟩
    have e := h (n+1)
    rw [residual] at e
    exact sub_nonneg.mp e
  · rintro ⟨h,k⟩ (_|n)
    · exact h
    · rw [residual]
      exact sub_nonneg.mpr (k n)

abbrev Cell := ℤ × ℤ
abbrev Shape (n : ℕ) := {S : Finset Cell // S.card = n+1 ∧ IsPoly S}

private def key (c : Cell) := toLex (c.2, c.1)

private theorem key_inj : Function.Injective key := by
  intro a b h
  have hh := congrArg ofLex h
  exact Prod.ext (congrArg Prod.snd hh) (congrArg Prod.fst hh)

variable {m n : ℕ}

private noncomputable def tip (s : Shape m) : Cell :=
  (exists_max_image s.val key ⟨(0,0),s.2.2.1⟩).choose

private theorem tip_mem (s : Shape m) : tip s ∈ s.val :=
  (exists_max_image s.val key ⟨(0,0),s.2.2.1⟩).choose_spec.1

private theorem below (s : Shape m) {x : Cell} (h : x ∈ s.val) : key x ≤ key (tip s) :=
  (exists_max_image s.val key ⟨(0,0),s.2.2.1⟩).choose_spec.2 x h

private theorem above (t : Shape n) (c : Cell) {x : Cell}
    (h : x ∈ t.val.image (c + ·)) : key c ≤ key x := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  have k := t.2.2.2.1 u hu
  unfold key
  rw [Prod.Lex.toLex_le_toLex]
  simp only [Prod.snd_add,Prod.fst_add]
  omega

private noncomputable def joined (s : Shape m) (t : Shape n) :=
  s.val ∪ t.val.image (tip s + ·)

private theorem origin_image (t : Shape n) (c : Cell) : c ∈ t.val.image (c + ·) :=
  mem_image.mpr ⟨(0,0),t.2.2.1,add_zero c⟩

private theorem join_size (s : Shape m) (t : Shape n) : (joined s t).card = m+n+1 := by
  have eq : s.val ∩ t.val.image (tip s + ·) = {tip s} := by
    ext x
    rw [mem_inter,mem_singleton]
    constructor
    · exact fun h => key_inj (le_antisymm (below s h.1) (above t _ h.2))
    · rintro rfl
      exact ⟨tip_mem s,origin_image t _⟩
  have h := card_union_add_card_inter s.val (t.val.image (tip s + ·))
  rw [eq, card_singleton, card_image_of_injective _ (add_right_injective _), s.2.1,t.2.1] at h
  unfold joined
  omega

private theorem join_poly (s : Shape m) (t : Shape n) : IsPoly (joined s t) := by
  have hs : s.val ⊆ joined s t := subset_union_left
  have ht : t.val.image (tip s + ·) ⊆ joined s t := subset_union_right
  refine ⟨hs s.2.2.1, ?_, ?_⟩
  · intro c hc
    rcases mem_union.mp hc with h | h
    · exact s.2.2.2.1 c h
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      have e := s.2.2.2.1 _ (tip_mem s)
      have f := t.2.2.2.1 _ hu
      simp only [Prod.snd_add,Prod.fst_add]
      omega
  · let f : grid.induce (s.val : Set Cell) →g grid.induce (joined s t : Set Cell) :=
      { toFun := fun x => ⟨x.val,hs x.2⟩
        map_rel' := fun {_ _} h => SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mp h) }
    let g : grid.induce (t.val : Set Cell) →g grid.induce (joined s t : Set Cell) :=
      { toFun := fun x => ⟨tip s + x.val,ht (mem_image.mpr ⟨x.val,x.2,rfl⟩)⟩
        map_rel' := by
          intro x y h
          rw [SimpleGraph.induce_adj,grid,SimpleGraph.fromRel_adj] at h ⊢
          simp only [Prod.snd_add,Prod.fst_add,add_right_inj,add_sub_add_left_eq_sub]
          exact ⟨fun he => h.1 (add_left_cancel he), h.2⟩ }
    let v : (s.val : Set Cell) := ⟨tip s,tip_mem s⟩
    let o : (t.val : Set Cell) := ⟨(0,0),t.2.2.1⟩
    have go : g o = f v := Subtype.ext (add_zero (tip s))
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨f v, ?_⟩
    rintro ⟨x,hx⟩
    rcases mem_union.mp hx with h | h
    · exact (s.2.2.2.2.preconnected v ⟨x,h⟩).map f
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      rw [← go]
      exact (t.2.2.2.2.preconnected o ⟨y,hy⟩).map g

private noncomputable def glue (x : Shape m × Shape n) : Shape (m+n) :=
  ⟨joined x.1 x.2, join_size _ _,join_poly _ _⟩

private theorem recover {s u : Shape m} {t v : Shape n}
    (h : joined s t = joined u v) (k : key (tip s) ≤ key (tip u)) : s = u := by
  apply Subtype.ext
  apply eq_of_subset_of_card_le _ (by rw [s.2.1,u.2.1])
  intro c hc
  have hc' : c ∈ joined u v := h ▸ (show c ∈ joined s t from mem_union_left _ hc)
  rcases mem_union.mp hc' with hu|hv
  · exact hu
  · have eq := key_inj (le_antisymm ((below s hc).trans k) (above v _ hv))
    rw [eq]
    exact tip_mem u

private theorem glue_inj : Function.Injective (glue (m:=m) (n:=n)) := by
  rintro ⟨s,t⟩ ⟨u,v⟩ h
  have e : joined s t = joined u v := congrArg Subtype.val h
  have hsu : s = u := by
    rcases le_total (key (tip s)) (key (tip u)) with k|k
    · exact recover e k
    · exact (recover e.symm k).symm
  subst u
  suffices t = v by rw [this]
  apply Subtype.ext
  apply eq_of_subset_of_card_le _ (by rw [t.2.1,v.2.1])
  intro c hc
  have ht : tip s + c ∈ t.val.image (tip s + ·) := mem_image.mpr ⟨c,hc,rfl⟩
  have hv : tip s + c ∈ joined s v := by rw [← e]; exact mem_union_right _ ht
  rcases mem_union.mp hv with hs|hv
  · have eq := key_inj (le_antisymm (below s hs) (above t _ ht))
    have z : c = 0 := add_left_cancel (eq.trans (add_zero _).symm)
    rw [z]
    exact v.2.2.1
  · obtain ⟨d,hd,e'⟩ := mem_image.mp hv
    rwa [← add_left_cancel e']

theorem shared_cell (m n : ℕ) : P (m+1) * P (n+1) ≤ P (m+n+1) := by
  have : Finite (Shape (m+n)) := shapes_finite _
  have h := Nat.card_le_card_of_injective _ (glue_inj (m:=m) (n:=n))
  rw [Nat.card_prod] at h
  exact h

theorem base_case : P 2 ^ 2 ≤ P (2-1) * P (2+1) := by
  change P 2 ^ 2 ≤ P 1 * P 3
  rw [P_one, one_mul,pow_two]
  exact shared_cell 1 1

theorem first_coefficient : 0 ≤ C 1 := by
  rw [← gap_zero,gap,A_zero,one_mul]
  apply sub_nonneg.mpr
  unfold A
  rw [pow_two]
  exact_mod_cast shared_cell 1 1

theorem exact_reduction :
    (∀ n : ℕ, 2 ≤ n → P n ^ 2 ≤ P (n-1) * P (n+1)) ↔
    ∀ n, (∑ i ∈ range (n+1), C (i+1) * W n i) ≤ A (n+1) * C (n+2) := by
  rw [sharp_criterion]
  exact ⟨And.right,fun h => ⟨first_coefficient,h⟩⟩

/-- Shapes obtained from two ordered blocks with one cell in common. -/
noncomputable def splits (m n : ℕ) : Finset (Finset Cell) := by
  have : Finite (Shape m) := shapes_finite _
  have : Finite (Shape n) := shapes_finite _
  letI := Fintype.ofFinite (Shape m × Shape n)
  exact univ.image (Subtype.val ∘ (glue (m:=m) (n:=n)))

theorem splits_card (m n : ℕ) :
    (splits m n).card = P (m+1) * P (n+1) := by
  have : Finite (Shape m) := shapes_finite _
  have : Finite (Shape n) := shapes_finite _
  let _ := Fintype.ofFinite (Shape m × Shape n)
  unfold splits
  rw [card_image_of_injective _ (Subtype.val_injective.comp glue_inj), card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_prod]
  rfl

theorem splits_valid {S : Finset Cell} (h : S ∈ splits m n) :
    S.card = m+n+1 ∧ IsPoly S := by
  unfold splits at h
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact (glue x).property

theorem geometric_criterion :
    (∀ n : ℕ, 2 ≤ n → P n ^ 2 ≤ P (n-1) * P (n+1)) ↔
    ∀ k, (splits (k+1) (k+1) \ splits k (k+2)).card ≤
      (splits k (k+2) \ splits (k+1) (k+1)).card := by
  have e (k : ℕ) :
      P (k+2) ^ 2 ≤ P (k+1) * P (k+3) ↔
      (splits (k+1) (k+1) \ splits k (k+2)).card ≤
      (splits k (k+2) \ splits (k+1) (k+1)).card := by
    have h := card_sdiff_add_card_inter (splits (k+1) (k+1)) (splits k (k+2))
    have g := card_sdiff_add_card_inter (splits k (k+2)) (splits (k+1) (k+1))
    rw [inter_comm] at g
    rw [splits_card, show k+1+1=k+2 by rfl] at h
    rw [splits_card, show k+2+1=k+3 by rfl] at g
    rw [pow_two]
    omega
  constructor
  · intro h k
    apply (e k).mp
    simpa only [show k+2-1 = k+1 by omega] using h (k+2) (by omega)
  · intro h n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 2 k,show k+2-1=k+1 by omega]
    exact (e k).mpr (h k)

private def hook (m n : ℕ) := bar m ∪ (bar n).image Prod.swap

private theorem bar_size (n : ℕ) : (bar n).card = n+1 := by
  unfold bar
  rw [card_image_of_injective, card_range]
  intro i j h
  simpa using congrArg Prod.fst h

private theorem hook_size (m n : ℕ) : (hook m n).card = m+n+1 := by
  have e : bar m ∩ (bar n).image Prod.swap = {(0,0)} := by
    ext ⟨x,y⟩
    simp [bar,Prod.swap]
    constructor
    · rintro ⟨⟨_,_,_,hy⟩,⟨_,_,hx,_⟩⟩
      exact ⟨hx.symm,hy.symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨0,Nat.zero_le _,rfl,rfl⟩,⟨0,Nat.zero_le _,rfl,rfl⟩⟩
  have h := card_union_add_card_inter (bar m) ((bar n).image Prod.swap)
  rw [e, card_singleton, card_image_of_injective _ Prod.swap_injective, bar_size, bar_size] at h
  unfold hook
  omega

private theorem hook_poly (m n : ℕ) : IsPoly (hook m n) := by
  have hs : bar m ⊆ hook m n := subset_union_left
  have ht : (bar n).image Prod.swap ⊆ hook m n := subset_union_right
  refine ⟨hs (bar_poly m).1, ?_, ?_⟩
  · intro c hc
    rcases mem_union.mp hc with h | h
    · exact (bar_poly m).2.1 c h
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      simp
      omega
  · let f : grid.induce (bar m : Set Cell) →g grid.induce (hook m n : Set Cell) :=
      { toFun := fun x => ⟨x.val,hs x.2⟩
        map_rel' := fun {_ _} h => SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mp h) }
    let g : grid.induce (bar n : Set Cell) →g grid.induce (hook m n : Set Cell) :=
      { toFun := fun x => ⟨x.val.swap,ht (mem_image.mpr ⟨x.val,x.2,rfl⟩)⟩
        map_rel' := by
          intro x y h
          rw [SimpleGraph.induce_adj,grid,SimpleGraph.fromRel_adj] at h ⊢
          refine ⟨fun he => h.1 (Prod.swap_injective he), ?_⟩
          simp only [Prod.fst_swap,Prod.snd_swap]
          exact h.2.imp Or.symm Or.symm }
    let v : (bar m : Set Cell) := ⟨(0,0),(bar_poly m).1⟩
    let o : (bar n : Set Cell) := ⟨(0,0),(bar_poly n).1⟩
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨f v, ?_⟩
    rintro ⟨x,hx⟩
    rcases mem_union.mp hx with h | h
    · exact ((bar_poly m).2.2.preconnected v ⟨x,h⟩).map f
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact ((bar_poly n).2.2.preconnected o ⟨y,hy⟩).map g

private theorem missing (hm : 0 < m) (hn : 0 < n) (s : Shape m) (t : Shape n)
    (e : joined s t = hook m n) : False := by
  have sub : bar m ⊆ s.val := by
    intro x hx
    have h : x ∈ joined s t := by rw [e]; exact mem_union_left _ hx
    rcases mem_union.mp h with h|h
    · exact h
    · have lo := above t _ h
      have all : s.val ⊆ bar m := by
        intro c hc
        have k : c ∈ hook m n := by rw [← e]; exact mem_union_left _ hc
        rcases mem_union.mp k with k|k
        · exact k
        · obtain ⟨y,hy,rfl⟩ := mem_image.mp k
          obtain ⟨i,_,rfl⟩ := mem_image.mp hy
          have b := (below s hc).trans lo
          obtain ⟨j,_,rfl⟩ := mem_image.mp hx
          simp [key,Prod.Lex.toLex_le_toLex] at b
          have : i = 0 := by omega
          subst i
          exact (bar_poly m).1
      rw [eq_of_subset_of_card_le all (by rw [bar_size,s.2.1])]
      exact hx
  have se := eq_of_subset_of_card_le sub (by rw [bar_size,s.2.1])
  have p : tip s = ((m:ℤ),0) := by
    have h := tip_mem s
    rw [← se] at h
    obtain ⟨i,hi,k⟩ := mem_image.mp h
    have b := below s (show ((m:ℤ),0) ∈ s.val by rw [← se];exact bar_mem le_rfl)
    rw [← k] at b ⊢
    simp [key,Prod.Lex.toLex_le_toLex] at b
    rw [mem_range] at hi
    rw [show i=m by omega]
  have : Nontrivial (t.val : Set Cell) := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    change 1 < Fintype.card ↥t.val
    rw [Fintype.card_coe,t.2.1];omega
  obtain ⟨v,hv⟩ := t.2.2.2.2.preconnected.exists_adj_of_nontrivial ⟨(0,0),t.2.2.1⟩
  have h : tip s + v.val ∈ hook m n := by
    rw [← e]
    exact mem_union_right _ (mem_image.mpr ⟨v.val,v.2,rfl⟩)
  rw [SimpleGraph.induce_adj] at hv
  simp only [grid,SimpleGraph.fromRel_adj] at hv
  have norm := t.2.2.2.1 _ v.2
  rw [p] at h
  rcases mem_union.mp h with h|h
  · obtain ⟨i,hi,k⟩ := mem_image.mp h
    simp [Prod.ext_iff] at k hv
    rw [mem_range] at hi
    omega
  · obtain ⟨y,hy,k⟩ := mem_image.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    simp [Prod.ext_iff] at k hv
    omega

theorem shared_cell_strict (hm : 0 < m) (hn : 0 < n) :
    P (m+1) * P (n+1) < P (m+n+1) := by
  have : Finite (Shape m) := shapes_finite _
  have : Finite (Shape n) := shapes_finite _
  have : Finite (Shape (m+n)) := shapes_finite _
  let _ := Fintype.ofFinite (Shape m × Shape n)
  let _ := Fintype.ofFinite (Shape (m+n))
  let b : Shape (m+n) := ⟨hook m n,hook_size m n,hook_poly m n⟩
  have out : b ∉ Set.range (glue (m:=m) (n:=n)) := by
    rintro ⟨⟨s,t⟩,h⟩
    exact missing hm hn s t (congrArg Subtype.val h)
  have h := Fintype.card_lt_of_injective_of_notMem _ glue_inj out
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_prod] at h
  exact h

/-- The excess beyond the image of attachment of one domino at the end. -/
noncomputable def excess (j : ℕ) := A (j+1) - A 1 * A j

theorem excess_pos (j : ℕ) (hj : 0 < j) : 0 < excess j := by
  apply sub_pos.mpr
  rw [mul_comm]
  unfold A
  exact_mod_cast shared_cell_strict hj (show 0 < 1 by decide)

theorem excess_step (j : ℕ) :
    excess j * gap (j+1) =
      A (j+1) * (excess j * excess (j+2) - excess (j+1)^2) +
      A 1 * excess (j+1) * gap j := by
  unfold excess gap
  ring

theorem by_excess (start : P 3 ^ 2 ≤ P 2 * P 4)
    (h : ∀ j, 0 < j → excess (j+1)^2 ≤ excess j * excess (j+2)) :
    ∀ n : ℕ, 2 ≤ n → P n ^ 2 ≤ P (n-1) * P (n+1) := by
  apply original_iff.mpr
  intro k
  induction k with
  | zero => rw [gap_zero];exact first_coefficient
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      apply sub_nonneg.mpr
      unfold A
      exact_mod_cast start
    · have hp : 0 < j := by omega
      apply nonneg_of_mul_nonneg_right _ (excess_pos j hp)
      rw [excess_step]
      exact add_nonneg (mul_nonneg (A_pos _).le (sub_nonneg.mpr (h j hp)))
        (mul_nonneg (mul_nonneg (A_pos _).le (excess_pos _ (by omega)).le) ih)

private theorem add_cell {s : Finset Cell} (h : IsPoly s) (c v : Cell)
    (hc : 0 < c.2 ∨ (c.2 = 0 ∧ 0 ≤ c.1)) (hv : v ∈ s) (edge : grid.Adj v c) :
    IsPoly (insert c s) := by
  have hs : s ⊆ insert c s := subset_insert _ _
  refine ⟨hs h.1, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | k
    · exact hc
    · exact h.2.1 x k
  · let f : grid.induce (s : Set Cell) →g grid.induce (↑(insert c s) : Set Cell) :=
      { toFun := fun x => ⟨x.val,hs x.2⟩
        map_rel' := fun {_ _} h => SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mp h) }
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨f ⟨v,hv⟩, ?_⟩
    rintro ⟨x,hx⟩
    rcases mem_insert.mp hx with rfl | k
    · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr edge)
    · exact (h.2.2.preconnected ⟨v,hv⟩ ⟨x,k⟩).map f

private theorem seed : IsPoly {(0,0)} := by
  simpa [bar] using bar_poly 0

private theorem family_lower (n : ℕ) (s : Finset (Finset Cell))
    (h : ∀ a ∈ s, a.card = n ∧ IsPoly a) : s.card ≤ P n := by
  have : Finite {S : Finset Cell // S.card = n ∧ IsPoly S} := shapes_finite _
  let f : ↥s → {S : Finset Cell // S.card = n ∧ IsPoly S} := fun a => ⟨a.val,h _ a.2⟩
  have e := Nat.card_le_card_of_injective f (by
    intro a b e
    exact Subtype.ext (congrArg (fun x : {S : Finset Cell // S.card = n ∧ IsPoly S} => x.val) e))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at e
  exact e
private def set2 : Finset (Finset Cell) := {{(0,1),(0,0)},
  {(1,0),(0,0)}}
theorem lower2 : 2 ≤ P 2 := by
  rw [show 2 = set2.card by decide]
  apply family_lower
  intro a ha
  simp only [set2, mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl <;> refine ⟨by decide, ?_⟩
  · exact add_cell (seed) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (seed) (1,0) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
private def tri : Finset (Finset Cell) := {{(0,0),(-1,1),(0,1)},
  {(0,0),(0,1),(0,2)},
  {(0,0),(0,1),(1,1)},
  {(0,0),(1,0),(0,1)},
  {(0,0),(1,0),(1,1)},
  {(0,0),(1,0),(2,0)}}
set_option maxHeartbeats 1500000 in
private theorem tri_mem (x y : Cell) (k : key x < key y) (nz : x ≠ (0,0))
    (hx : 0 < x.2 ∨ (x.2 = 0 ∧ 0 ≤ x.1)) (hy : 0 < y.2 ∨ (y.2 = 0 ∧ 0 ≤ y.1))
    (a : grid.Adj (0,0) x ∨ grid.Adj (0,0) y)
    (b : grid.Adj x (0,0) ∨ grid.Adj x y) (c : grid.Adj y (0,0) ∨ grid.Adj y x) :
    ({(0,0),x,y} : Finset Cell) ∈ tri := by
  have cases : (x = (-1,1) ∧ y = (0,1)) ∨
      (x = (0,1) ∧ y = (0,2)) ∨
      (x = (0,1) ∧ y = (1,1)) ∨
      (x = (1,0) ∧ y = (0,1)) ∨
      (x = (1,0) ∧ y = (1,1)) ∨
      (x = (1,0) ∧ y = (2,0)) := by
    simp only [key,Prod.Lex.toLex_lt_toLex] at k
    simp only [grid,SimpleGraph.fromRel_adj,Ne,Prod.ext_iff] at a b c nz
    simp only [Prod.ext_iff]
    rcases a with a | a
    · clear b
      have h : (x.1 = 1 ∧ x.2 = 0) ∨ (x.1 = 0 ∧ x.2 = 1) := by omega
      clear a
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
        norm_num [h₁,h₂] at c k hx hy nz ⊢ <;> omega
    · clear c
      have h : (y.1 = 1 ∧ y.2 = 0) ∨ (y.1 = 0 ∧ y.2 = 1) := by omega
      clear a
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
        norm_num [h₁,h₂] at b k hx hy nz ⊢ <;> omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
private def set4 : Finset (Finset Cell) := {{(-2,1),(-1,1),(0,1),(0,0)},
  {(-1,2),(-1,1),(0,1),(0,0)},
  {(0,2),(-1,1),(0,1),(0,0)},
  {(1,1),(-1,1),(0,1),(0,0)},
  {(-1,2),(0,2),(0,1),(0,0)},
  {(0,3),(0,2),(0,1),(0,0)},
  {(1,2),(0,2),(0,1),(0,0)},
  {(0,2),(1,1),(0,1),(0,0)},
  {(1,2),(1,1),(0,1),(0,0)},
  {(2,1),(1,1),(0,1),(0,0)},
  {(-1,1),(0,1),(1,0),(0,0)},
  {(0,2),(0,1),(1,0),(0,0)},
  {(1,1),(0,1),(1,0),(0,0)},
  {(1,2),(1,1),(1,0),(0,0)},
  {(2,1),(1,1),(1,0),(0,0)},
  {(0,1),(2,0),(1,0),(0,0)},
  {(1,1),(2,0),(1,0),(0,0)},
  {(2,1),(2,0),(1,0),(0,0)},
  {(3,0),(2,0),(1,0),(0,0)}}
theorem lower4 : 19 ≤ P 4 := by
  rw [show 19 = set4.card by decide]
  apply family_lower
  intro a ha
  simp only [set4, mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by decide, ?_⟩
  · exact add_cell (add_cell (add_cell (seed) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (-1,1) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (-2,1) (-1,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (-1,1) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (-1,2) (-1,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (-1,1) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (0,2) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (-1,1) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (1,1) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (0,2) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (-1,2) (0,2) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (0,2) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (0,3) (0,2) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (0,2) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (1,2) (0,2) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (1,1) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (0,2) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (1,1) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (1,2) (1,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (1,1) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (2,1) (1,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (1,0) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (-1,1) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (1,0) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (0,2) (0,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (1,0) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (1,1) (1,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (1,0) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (1,1) (1,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (1,2) (1,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (1,0) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (1,1) (1,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (2,1) (1,1) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (1,0) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (2,0) (1,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (0,1) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (1,0) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (2,0) (1,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (1,1) (1,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (1,0) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (2,0) (1,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (2,1) (2,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
  · exact add_cell (add_cell (add_cell (seed) (1,0) (0,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (2,0) (1,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)) (3,0) (2,0) (by decide) (by decide)
      (by rw [grid,SimpleGraph.fromRel_adj]; decide)
private theorem tri_all (S : Finset Cell) (h : S.card = 3) (g : IsPoly S) : S ∈ tri := by
  have hs : (S.erase (0,0)).card = 2 := by rw [card_erase_of_mem g.1,h]
  obtain ⟨u,v,huv,eq⟩ := card_eq_two.mp hs
  obtain ⟨x,y,k,e⟩ : ∃ x y, key x < key y ∧ S.erase (0,0) = {x,y} := by
    rcases lt_or_gt_of_ne (show key u ≠ key v from fun h => huv (key_inj h)) with h|h
    · exact ⟨u,v,h,eq⟩
    · exact ⟨v,u,h,eq.trans (pair_comm _ _)⟩
  have nz : x ≠ (0,0) := (mem_erase.mp (show x ∈ S.erase (0,0) by rw [e];simp)).1
  have all : S = {(0,0),x,y} := by rw [← e,insert_erase g.1]
  have : Nontrivial (S : Set Cell) := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    change 1 < Fintype.card ↥S
    rw [Fintype.card_coe,h];omega
  have aux (w : Cell) (hw : w ∈ S) : grid.Adj w (0,0) ∨ grid.Adj w x ∨ grid.Adj w y := by
    obtain ⟨z,hz⟩ := g.2.2.preconnected.exists_adj_of_nontrivial ⟨w,hw⟩
    have hz' : grid.Adj w z.val := SimpleGraph.induce_adj.mp hz
    have hm : z.val ∈ ({(0,0),x,y} : Finset Cell) := (Finset.ext_iff.mp all z.val).mp z.2
    rw [mem_insert,mem_insert,mem_singleton] at hm
    rcases hm with i|i|i
    · exact Or.inl (i ▸ hz')
    · exact Or.inr (Or.inl (i ▸ hz'))
    · exact Or.inr (Or.inr (i ▸ hz'))
  have hx : x ∈ S := by rw [all];simp
  have hy : y ∈ S := by rw [all];simp
  rw [all]
  apply tri_mem x y k nz (g.2.1 _ hx) (g.2.1 _ hy)
  · simpa using aux _ g.1
  · simpa using aux _ hx
  · simpa using aux _ hy

theorem upper3 : P 3 ≤ 6 := by
  let f : {s : Finset Cell // s.card = 3 ∧ IsPoly s} → ↥tri :=
    fun x => ⟨x.val,tri_all _ x.2.1 x.2.2⟩
  have h := Nat.card_le_card_of_injective f (by
    intro a b e
    exact Subtype.ext (congrArg (fun s : ↥tri => s.val) e))
  rw [Nat.card_eq_fintype_card (α := ↥tri),Fintype.card_coe,show tri.card = 6 by decide] at h
  exact h

theorem second_case : P 3 ^ 2 < P 2 * P 4 :=
  calc
    _ ≤ 6 ^ 2 := Nat.pow_le_pow_left upper3 2
    _ < 2 * 19 := by decide
    _ ≤ _ := Nat.mul_le_mul lower2 lower4

theorem via_excess (h : ∀ j, 0 < j → excess (j+1)^2 ≤ excess j * excess (j+2)) :
    ∀ n : ℕ, 2 ≤ n → P n ^ 2 ≤ P (n-1) * P (n+1) :=
  by_excess second_case.le h

theorem P_two : P 2 = 2 := by
  have b : P 2 * P 2 < P 3 := shared_cell_strict (m:=1) (n:=1) (by decide) (by decide)
  have u : P 2 < 3 := by
    by_contra! h
    have l : 3*3 ≤ P 2 * P 2 := Nat.mul_le_mul h h
    have r := upper3
    omega
  have l := lower2
  omega

theorem first_strict : P 2 ^ 2 < P (2-1) * P (2+1) := by
  change P 2 ^ 2 < P 1 * P 3
  rw [P_one, one_mul,pow_two]
  exact shared_cell_strict (m:=1) (n:=1) (by decide) (by decide)

theorem excess_formula (j : ℕ) : excess j = (P (j+2) : ℤ) - 2 * P (j+1) := by
  unfold excess A
  simp [P_two]

noncomputable def shapes (j : ℕ) : Finset (Finset Cell) := by
  have : Finite (Shape j) := shapes_finite _
  letI := Fintype.ofFinite (Shape j)
  exact univ.image (Subtype.val : Shape j → Finset Cell)

theorem shapes_card (j : ℕ) : (shapes j).card = P (j+1) := by
  have : Finite (Shape j) := shapes_finite _
  let _ := Fintype.ofFinite (Shape j)
  unfold shapes
  rw [card_image_of_injective _ Subtype.val_injective,card_univ,← Nat.card_eq_fintype_card]
  rfl

theorem excess_counts (j : ℕ) :
    excess j = ((shapes (j+1) \ splits j 1).card : ℤ) := by
  have sub : splits j 1 ⊆ shapes (j+1) := by
    have : Finite (Shape (j+1)) := shapes_finite _
    let _ := Fintype.ofFinite (Shape (j+1))
    intro s hs
    unfold shapes
    exact mem_image.mpr ⟨(⟨s,splits_valid hs⟩ : Shape (j+1)),mem_univ _,rfl⟩
  have e := card_sdiff_add_card_eq_card sub
  rw [shapes_card,splits_card] at e
  unfold excess A
  rw [mul_comm, sub_eq_iff_eq_add]
  exact_mod_cast e.symm

theorem via_remaining_shapes
    (h : ∀ j, 0 < j →
      (shapes (j+2) \ splits (j+1) 1).card ^ 2 ≤
        (shapes (j+1) \ splits j 1).card * (shapes (j+3) \ splits (j+2) 1).card) :
    ∀ n : ℕ, 2 ≤ n → P n ^ 2 ≤ P (n-1) * P (n+1) := by
  apply via_excess
  intro j hj
  rw [excess_counts,excess_counts,excess_counts]
  exact_mod_cast h j hj
#print axioms shapes_finite
#print axioms A_pos
#print axioms transport
#print axioms necessary
#print axioms sufficient
#print axioms exact_reduction
#print axioms shared_cell
#print axioms shared_cell_strict
#print axioms geometric_criterion
#print axioms base_case
#print axioms excess_pos
#print axioms excess_step
#print axioms second_case
#print axioms via_excess
#print axioms P_two
#print axioms first_strict
#print axioms excess_formula
#print axioms excess_counts
#print axioms via_remaining_shapes
end OMA.S_arxiv_2211_14909
