import OMAStatements.S_mo_330734

/-!
# A second sufficient condition for MathOverflow 330734

The hypothesis only concerns the number of small dense vertex sets. If
every h-set spans at least m edges, larger sets need no separate test.
-/
open Finset OMA.S_mo_330734
namespace SmallWitness
variable {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

private theorem forbidden_count (D : Finset E) (b : Bool) :
    (univ.filter (fun f : E → Bool => ∀ e ∈ D, f e = b)).card ≤
      2 ^ (Fintype.card E - D.card) := by
  let rest := fun f : E → Bool => fun e : ↥(Dᶜ : Finset E) => f e.val
  have he : (univ : Finset (↥(Dᶜ : Finset E) → Bool)).card = 2 ^ (Fintype.card E - D.card) := by simp
  rw [← he]
  apply card_le_card_of_injOn rest
  · intro f _; exact mem_univ _
  · intro f hf g hg hfg
    funext e
    by_cases he : e ∈ D
    · exact ((mem_filter.mp hf).2 e he).trans ((mem_filter.mp hg).2 e he).symm
    · exact congrFun hfg ⟨e,mem_compl.mpr he⟩

theorem avoid (m : ℕ) (F : Finset (Finset E))
    (hl : ∀ D ∈ F, m ≤ D.card) (hs : F.card * 2 < 2 ^ m) :
    ∃ f : E → Bool, ∀ D ∈ F, ∀ b, ¬ ∀ e ∈ D, f e = b := by
  classical
  by_cases hn : F.Nonempty
  · obtain ⟨D,hD⟩ := hn
    have hm := (hl D hD).trans (card_le_univ _)
    let B := F ×ˢ (univ : Finset Bool)
    let bad := fun db : Finset E × Bool =>
      univ.filter (fun f : E → Bool => ∀ e ∈ db.1, f e = db.2)
    let N := 2 ^ (Fintype.card E - m)
    have bound : (B.biUnion bad).card < (univ : Finset (E → Bool)).card := by
      calc
        _ ≤ ∑ d ∈ B, (bad d).card := card_biUnion_le
        _ ≤ ∑ _d ∈ B, N := by
          apply sum_le_sum
          intro d hd
          exact (forbidden_count d.1 d.2).trans
            (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hl _ (mem_product.mp hd).1) _))
        _ = B.card * N := sum_const_nat fun _ _ => rfl
        _ < 2 ^ m * N := by
          apply Nat.mul_lt_mul_of_pos_right
          · simpa [B] using hs
          · exact Nat.pow_pos (by decide)
        _ = _ := by
          rw [card_univ, Fintype.card_fun, Fintype.card_bool, Nat.mul_comm]
          exact Nat.pow_sub_mul_pow 2 hm
    obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card bound
    exact ⟨f, fun d hd b hb => hf (mem_biUnion.mpr
      ⟨(d,b),mem_product.mpr ⟨hd,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,hb⟩⟩)⟩
  · have h := not_nonempty_iff_eq_empty.mp hn
    subst F
    exact ⟨fun _ => false,by simp⟩

/-- It suffices to count vertex sets of size at most h, provided h vertices
always induce at least m edges. -/
theorem dense_case (G : SimpleGraph V) [DecidableRel G.Adj] (m h : ℕ)
    (hm : 1 ≤ m)
    (hh : ∀ S : Finset V, S.card = h → m ≤ (inducedEdges G S).card)
    (small : (univ.filter fun S : Finset V => S.card ≤ h ∧ m ≤ (inducedEdges G S).card).card
      * 2 < 2 ^ m) :
    ∃ color : Sym2 V → Bool, ∀ S : Finset V, m ≤ (inducedEdges G S).card →
      ∃ e ∈ inducedEdges G S, ∃ d ∈ inducedEdges G S, color e ≠ color d := by
  let A := univ.filter fun S : Finset V => S.card ≤ h ∧ m ≤ (inducedEdges G S).card
  let F := A.image (inducedEdges G)
  have hl : ∀ D ∈ F, m ≤ D.card := by
    intro D hD
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hD
    exact (mem_filter.mp hS).2.2
  obtain ⟨c,hc⟩ := avoid m F hl (lt_of_le_of_lt (Nat.mul_le_mul_right 2 card_image_le) small)
  refine ⟨c,fun S hS => ?_⟩
  have ht : ∃ T ∈ A, T ⊆ S := by
    by_cases e : S.card ≤ h
    · exact ⟨S,mem_filter.mpr ⟨mem_univ _,e,hS⟩,Subset.rfl⟩
    · obtain ⟨T,ht,he⟩ := exists_subset_card_eq (s := S) (Nat.le_of_not_le e)
      exact ⟨T,mem_filter.mpr ⟨mem_univ _,le_of_eq he,hh T he⟩,ht⟩
  obtain ⟨T,hT,hsub⟩ := ht
  have inc : inducedEdges G T ⊆ inducedEdges G S := by
    intro d hd
    obtain ⟨ed,hd⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨ed, fun i hi => hsub (hd i hi)⟩
  obtain ⟨d,hd⟩ := card_pos.mp (lt_of_lt_of_le hm hS)
  by_contra hn
  apply hc _ (mem_image_of_mem _ hT) (c d)
  intro e he
  by_contra ne
  exact hn ⟨e,inc he,d,hd,ne⟩
end SmallWitness
#print axioms SmallWitness.avoid
#print axioms SmallWitness.dense_case
