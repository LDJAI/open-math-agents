import OMAStatements.S_mo_330734

/-!
# Paired paths and directed cuts for MathOverflow 330734

Partial progress. We color graphs partitioned into two-edge paths, with a bound
in terms of the number of distinct terminal vertices. The centers can repeat.
The proof does not assume that the paths belong to a single Euler trail.
-/
open Finset OMA.S_mo_330734
namespace PairedPaths

variable {I V : Type} [DecidableEq V] [DecidableEq I]

def crosses (p : I → Bool → V) (f : I → Bool) (S : Finset V) (c : Bool) (i : I) : Prop :=
  p i (f i ^^ c) ∈ S ∧ p i (!(f i ^^ c)) ∉ S

instance (p : I → Bool → V) (f : I → Bool) (S : Finset V) (c : Bool) :
    DecidablePred (crosses p f S c) := fun i => by unfold crosses; infer_instance

/-- Orient a loopless multigraph so that every directed cut has size
at most (2 * number of arcs + number of vertices) / 4. -/
theorem cut_bound (p : I → Bool → V) (T : Finset V) (A : Finset I)
    (hp : ∀ i ∈ A, ∀ b, p i b ∈ T) (hd : ∀ i ∈ A, Function.Injective (p i)) :
    ∃ f : I → Bool, ∀ (S : Finset V) (c : Bool),
      4 * (A.filter (crosses p f S c)).card ≤ 2 * A.card + T.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ ∃ a b, p i a = p j b
    · obtain ⟨i, hi, j, hj, hij, a, b, he⟩ := h
      let R := (A.erase i).erase j
      have hr : R ⊂ A := (erase_subset _ _).trans_ssubset (erase_ssubset hi)
      obtain ⟨g, hg⟩ := ih R hr (fun k hk => hp k (hr.1 hk)) (fun k hk => hd k (hr.1 hk))
      let f : I → Bool := fun k => if k = i then a else if k = j then !b else g k
      refine ⟨f, fun S c => ?_⟩
      have hi' : f i = a := by simp [f]
      have hj' : f j = !b := by simp [f, Ne.symm hij]
      have hn : ¬ (crosses p f S c i ∧ crosses p f S c j) := by
        cases c <;> simp [crosses, hi', hj', he] <;> tauto
      have sub : A.filter (crosses p f S c) ⊆
          insert (if crosses p f S c i then i else j) (R.filter (crosses p g S c)) := by
        intro k hk
        obtain ⟨hka, hkf⟩ := mem_filter.mp hk
        by_cases e : k = i
        · subst k; simp [hkf]
        by_cases d : k = j
        · subst k
          have ni : ¬ crosses p f S c i := fun hci => hn ⟨hci, hkf⟩
          simp [ni]
        apply mem_insert_of_mem
        exact mem_filter.mpr ⟨by simp [R, d, e, hka], by simpa [crosses, f, e, d] using hkf⟩
      have hsize := (card_le_card sub).trans (card_insert_le _ _)
      have hcard : R.card + 2 = A.card := by
        have hj' : j ∈ A.erase i := mem_erase.mpr ⟨Ne.symm hij, hj⟩
        have h₁ := card_erase_add_one hj'
        have h₂ := card_erase_add_one hi
        unfold R
        omega
      have := hg S c
      omega
    · have ht : (A ×ˢ (univ : Finset Bool)).card ≤ T.card := by
        apply card_le_card_of_injOn (fun z : I × Bool => p z.1 z.2)
        · intro x hx
          exact hp x.1 (mem_product.mp hx).1 _
        · rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
          have hi' := (mem_product.mp hi).1
          have hj' := (mem_product.mp hj).1
          have hij : i = j := by
            by_contra ne
            exact h ⟨i,hi',j,hj',ne,a,b,he⟩
          subst j
          exact Prod.ext rfl (hd i hi' he)
      simp only [card_product, card_univ, Fintype.card_bool] at ht
      refine ⟨fun _ => false, fun S c => ?_⟩
      have := card_filter_le A (crosses p (fun _ => false) S c)
      omega

omit [DecidableEq I] in
private theorem color_exists (A : Finset I) (v : I → V) (p : I → Bool → V)
    (hf : ∀ i ∈ A, ∀ j ∈ A, ∀ a b, s(v i,p i a) = s(v j,p j b) → i = j ∧ a = b)
    (f : I → Bool) :
    ∃ color : Sym2 V → Bool, ∀ i ∈ A, ∀ a : Bool, color s(v i,p i a) = (f i ^^ a) := by
  classical
  let H (e : Sym2 V) := ∃ i ∈ A, ∃ b : Bool, s(v i,p i b) = e ∧ (f i ^^ b) = true
  refine ⟨fun e => decide (H e), fun i hi a => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,b,he,hb⟩
    obtain ⟨rfl, rfl⟩ := hf j hj i hi b a he
    exact hb
  · exact fun h => ⟨i,hi,a,rfl,h⟩

variable [Fintype V]

/-- For each two-edge path, the terminal set of a monochromatic induced subgraph
can meet the path in an edge only if its arc crosses the cut in the specified direction. -/
theorem path_coloring (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset I) (v : I → V) (p : I → Bool → V) (T : Finset V)
    (hp : ∀ i ∈ A, ∀ b, p i b ∈ T)
    (ha : ∀ i ∈ A, ∀ b, s(v i,p i b) ∈ G.edgeFinset)
    (hf : ∀ i ∈ A, ∀ j ∈ A, ∀ a b, s(v i,p i a) = s(v j,p j b) → i = j ∧ a = b)
    (hc : ∀ e ∈ G.edgeFinset, ∃ i ∈ A, ∃ a, e = s(v i,p i a)) :
    ∃ color : Sym2 V → Bool, ∀ (S : Finset V) (c : Bool),
      (∀ e ∈ inducedEdges G S, color e = c) →
      4 * (inducedEdges G S).card ≤ 2 * A.card + T.card := by
  have hd : ∀ i ∈ A, Function.Injective (p i) := by
    intro i hi a b h
    exact (hf i hi i hi a b (by rw [h])).2
  obtain ⟨f,hf'⟩ := cut_bound p T A hp hd
  obtain ⟨color,hcol⟩ := color_exists A v p hf f
  refine ⟨color, fun S c hmono => ?_⟩
  let E (i : I) := s(v i,p i (f i ^^ c))
  have hs : inducedEdges G S ⊆ (A.filter (crosses p f S c)).image E := by
    intro e he
    obtain ⟨hed,heS⟩ := mem_filter.mp he
    obtain ⟨i,hi,a,rfl⟩ := hc e hed
    have hc' := (hcol i hi a).symm.trans (hmono _ he)
    have ea : (f i ^^ c) = a := by
      rw [← hc']; cases f i <;> cases a <;> rfl
    refine mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, ?_⟩, by simp only [E, ea]⟩
    unfold crosses
    rw [ea]
    refine ⟨heS _ (Sym2.mem_mk_right _ _), fun hn => ?_⟩
    have hv := heS _ (Sym2.mem_mk_left _ _)
    have ho : s(v i,p i (!a)) ∈ inducedEdges G S := by
      apply mem_filter.mpr
      refine ⟨ha i hi _, fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl|rfl
      · exact hv
      · exact hn
    have hh := ((hcol i hi (!a)).symm.trans (hmono _ ho)).trans hc'.symm
    cases ha' : f i <;> cases a <;> simp [ha'] at hh
  have hcard := (card_le_card hs).trans card_image_le
  exact (Nat.mul_le_mul_left 4 hcard).trans (hf' S c)

/-- The original induced-edge conclusion under the displayed path-decomposition
and size assumptions. No connectivity or bounded-degree hypothesis is needed. -/
theorem paired_paths_case (m : ℕ) (hm : 1 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset I) (v : I → V) (p : I → Bool → V) (T : Finset V)
    (hp : ∀ i ∈ A, ∀ b, p i b ∈ T)
    (ha : ∀ i ∈ A, ∀ b, s(v i,p i b) ∈ G.edgeFinset)
    (hf : ∀ i ∈ A, ∀ j ∈ A, ∀ a b, s(v i,p i a) = s(v j,p j b) → i = j ∧ a = b)
    (hc : ∀ e ∈ G.edgeFinset, ∃ i ∈ A, ∃ a, e = s(v i,p i a))
    (hsize : 2 * A.card + T.card < 4 * m) :
    ∃ color : Sym2 V → Bool, ∀ S : Finset V, m ≤ (inducedEdges G S).card →
      ∃ e ∈ inducedEdges G S, ∃ d ∈ inducedEdges G S, color e ≠ color d := by
  obtain ⟨c,h⟩ := path_coloring G A v p T hp ha hf hc
  refine ⟨c, fun S hs => ?_⟩
  obtain ⟨d,hd⟩ := card_pos.mp (lt_of_lt_of_le hm hs)
  by_contra hn
  have hb := h S (c d) (fun e he => by
    by_contra ne
    exact hn ⟨e,he,d,hd,ne⟩)
  omega


/-- Every one-subdivision of a loopless multigraph satisfies the requested
coloring property. The distinguished side consists of the subdivision vertices.
The two sides may have arbitrary sizes summing to 2m−1. -/
theorem subdivision_case (m : ℕ) (hm : 1 ≤ m)
    (G : SimpleGraph (Fin (2 * m - 1))) [DecidableRel G.Adj]
    (A : Finset (Fin (2 * m - 1)))
    (cross : ∀ i j, G.Adj i j → (i ∈ A ↔ j ∉ A))
    (deg : ∀ i ∈ A, G.degree i = 2) :
    ∃ color : Sym2 (Fin (2 * m - 1)) → Bool, ∀ S : Finset (Fin (2 * m - 1)),
      m ≤ (inducedEdges G S).card →
      ∃ e ∈ inducedEdges G S, ∃ d ∈ inducedEdges G S, color e ≠ color d := by
  have pairs : ∀ i : Fin (2*m-1), ∃ x y, i ∈ A →
      x ≠ y ∧ G.neighborFinset i = {x,y} := by
    intro i
    by_cases h : i ∈ A
    · obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp ((G.card_neighborFinset_eq_degree i).trans (deg i h))
      exact ⟨x,y,fun _ => ⟨hxy,he⟩⟩
    · exact ⟨i,i,fun h' => (h h').elim⟩
  choose x y hxy using pairs
  let p (i : Fin (2*m-1)) (b : Bool) := if b then y i else x i
  have hn : ∀ i ∈ A, ∀ b, G.Adj i (p i b) := by
    intro i hi b
    rw [← G.mem_neighborFinset, (hxy i hi).2]
    cases b <;> simp [p]
  have hd : ∀ i ∈ A, ∀ b, p i b ∉ A :=
    fun i hi b => (cross _ _ (hn i hi b)).mp hi
  have exists_end : ∀ i ∈ A, ∀ j, G.Adj i j → ∃ a, j = p i a := by
    intro i hi j h
    rw [← G.mem_neighborFinset, (hxy i hi).2, mem_insert, mem_singleton] at h
    rcases h with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  apply paired_paths_case m hm G A id p Aᶜ
  · exact fun i hi b => mem_compl.mpr (hd i hi b)
  · exact fun i hi b => SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (hn i hi b))
  · intro i hi j hj a b he
    rcases Sym2.eq_iff.mp he with ⟨e,h⟩ | ⟨e,_⟩
    · change i = j at e
      subst j
      refine ⟨rfl,?_⟩
      have d := (hxy i hi).1
      cases a <;> cases b <;> simp [p, d, Ne.symm d] at h ⊢
    · change i = p j b at e
      exact (hd j hj b (e ▸ hi)).elim
  · intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro he
      have ha := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)
      by_cases hi : i ∈ A
      · obtain ⟨a,rfl⟩ := exists_end i hi j ha
        exact ⟨i,hi,a,rfl⟩
      · have hj := (cross j i ha.symm).mpr hi
        obtain ⟨a,rfl⟩ := exists_end j hj i ha.symm
        exact ⟨j,hj,a,Sym2.eq_swap⟩
  · have h := card_add_card_compl A
    rw [Fintype.card_fin] at h
    omega

end PairedPaths

#print axioms PairedPaths.cut_bound
#print axioms PairedPaths.path_coloring
#print axioms PairedPaths.paired_paths_case
#print axioms PairedPaths.subdivision_case
