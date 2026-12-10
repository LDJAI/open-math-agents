import Rope
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Combination
open OMA.S_mo_364543 Set Metric
namespace RopeResearch
noncomputable section

private theorem approximate_independent {I : Type*} [Fintype I] (hcard : Fintype.card I ≤ 4)
    (x : I → E) (r : ℝ) (hr : 0 < r) :
    ∃ z : I → E, AffineIndependent ℝ z ∧ ∀ i, dist (z i) (x i) < r := by
  classical
  obtain ⟨b⟩ : Nonempty (AffineBasis (Fin 4) ℝ E) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp [finrank_euclideanSpace])
  obtain ⟨f⟩ : Nonempty (I ↪ Fin 4) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  have step (s : Finset I) : ∃ z : I → E, AffineIndependent ℝ z ∧ ∀ i ∈ s, dist (z i) (x i) < r := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,b.ind.comp_embedding f,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨z,hz,close⟩ := ih
      let A := affineSpan ℝ (z '' {j | j ≠ i})
      have heq : (Set.univ \ {i} : Set I) = {j | j ≠ i} := by ext j; simp
      have hnot : z i ∉ A := by simpa only [heq,A] using hz.notMem_affineSpan_sdiff i Set.univ
      obtain ⟨v,hv,hout⟩ : ∃ v ∈ ball (x i) r, v ∉ A := by
        by_contra! h
        have ha : affineSpan ℝ (ball (x i) r) ≤ A := affineSpan_le.mpr h
        rw [isOpen_ball.affineSpan_eq_top ⟨x i,mem_ball_self hr⟩] at ha
        exact hnot (ha (AffineSubspace.mem_top ℝ E (z i)))
      refine ⟨_,hz.affineIndependent_update_of_notMem_affineSpan hout,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa using hv
      · have hj' : j ≠ i := fun h => hi (h ▸ hj)
        simpa [Function.update_of_ne hj'] using close j hj
  simpa using step Finset.univ

def shortIndependent {n : ℕ} (s : Finset (Fin n)) : Set (Fin n → E) :=
  {x | AffineIndependent ℝ (fun i : s => x i.val)}

theorem open_short {n : ℕ} (s : Finset (Fin n)) : IsOpen (shortIndependent s) :=
  (isOpen_setOfPred_affineIndependent (𝕜 := ℝ) (E := E)).preimage
    (show Continuous (fun (x : Fin n → E) (i : s) => x i.val) by fun_prop)

theorem dense_short {n : ℕ} (s : Finset (Fin n)) (hs : s.card ≤ 4) : Dense (shortIndependent s) := by
  classical
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨z,hz,hc⟩ := approximate_independent (I := s) (by simpa using hs) (fun i => x i.val) r hr
  let y (i : Fin n) := if h : i ∈ s then z ⟨i,h⟩ else x i
  refine ⟨y,(dist_pi_lt_iff hr).mpr (fun i => ?_),?_⟩
  · by_cases h : i ∈ s
    · simpa [y,h] using hc ⟨i,h⟩
    · simpa [y,h] using hr
  · simpa [shortIndependent,y] using hz

def regularSet (n : ℕ) : Set (Fin n → E) := ⋂ s : {s : Finset (Fin n) // s.card ≤ 4}, shortIndependent s.val

theorem regular_open (n : ℕ) : IsOpen (regularSet n) := isOpen_iInter_of_finite (fun s => open_short s.val)
theorem regular_dense (n : ℕ) : Dense (regularSet n) := dense_iInter_of_isOpen (fun s => open_short s.val) (fun s => dense_short s.val s.property)

#print axioms regular_dense
end
end RopeResearch
