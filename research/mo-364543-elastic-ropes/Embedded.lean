import GeneralPosition
open OMA.S_mo_364543 Set
namespace RopeResearch
noncomputable section

theorem regular_injective {n : ℕ} {x : Fin n → E} (hx : x ∈ regularSet n) : Function.Injective x := by
  classical
  intro i j h
  let s : Finset (Fin n) := {i,j}
  have hc : s.card ≤ 4 := by
    have := Finset.card_insert_le i {j}; simp [s] at *; omega
  have H := mem_iInter.mp hx ⟨s,hc⟩
  have hi : i ∈ s := by simp [s]
  have hj : j ∈ s := by simp [s]
  exact congrArg Subtype.val ((show AffineIndependent ℝ (fun q : s => x q.val) from H).injective
    (show (fun q : s => x q.val) ⟨i,hi⟩ = (fun q : s => x q.val) ⟨j,hj⟩ from h))

private theorem pair_inter {n : ℕ} {x : Fin n → E} (hx : x ∈ regularSet n) (a b c d : Fin n) :
    segment ℝ (x a) (x b) ∩ segment ℝ (x c) (x d) =
      convexHull ℝ (x '' (({a,b} : Set (Fin n)) ∩ {c,d})) := by
  classical
  let A : Finset (Fin n) := {a,b}
  let B : Finset (Fin n) := {c,d}
  let s := A ∪ B
  have cardPair (i j : Fin n) : ({i,j} : Finset (Fin n)).card ≤ 2 := by
    simpa using Finset.card_insert_le i {j}
  have hc : s.card ≤ 4 := (Finset.card_union_le A B).trans (Nat.add_le_add (cardPair a b) (cardPair c d))
  have H : AffineIndependent ℝ (fun q : s => x q.val) := mem_iInter.mp hx ⟨s,hc⟩
  have ran : Set.range (fun q : s => x q.val) = (s.image x : Set E) := by
    ext p
    simp only [Set.mem_range,Finset.mem_coe,Finset.mem_image,Subtype.exists,exists_prop]
  have H' : AffineIndependent ℝ ((↑) : ↥(s.image x) → E) := by
    have := H.range
    rw [ran] at this
    exact this
  have K := H'.convexHull_inter (Finset.image_subset_image (show A ⊆ s from Finset.subset_union_left))
    (Finset.image_subset_image (show B ⊆ s from Finset.subset_union_right))
  have hset : x '' ((A : Set (Fin n)) ∩ B) = (A.image x : Set E) ∩ (B.image x : Set E) := by
    rw [Set.image_inter (regular_injective hx)]; simp
  rw [← convexHull_pair,← convexHull_pair]
  simpa [A,B] using (K.symm.trans (congrArg (convexHull ℝ) hset.symm))

theorem regular_isRope {n : ℕ} {x : Fin n → E} (hx : x ∈ regularSet n) : IsRope (List.ofFn x) := by
  intro i h
  have hj : i+1 < n := by simpa using h
  intro he
  have he' : x ⟨i,by omega⟩ = x ⟨i+1,hj⟩ := by simpa using he
  have hh := congrArg Fin.val (regular_injective hx he')
  change i = i+1 at hh
  omega

theorem regular_simple {n : ℕ} {x : Fin n → E} (hx : x ∈ regularSet n) : NoSelfIntersection (List.ofFn x) := by
  classical
  constructor
  · intro i hi
    have hn : i+2<n := by simpa using hi
    let a : Fin n := ⟨i,by omega⟩
    let b : Fin n := ⟨i+1,by omega⟩
    let c : Fin n := ⟨i+2,hn⟩
    have hac : a ≠ c := by simp [a,c,Fin.ext_iff]
    have sets : ({a,b} : Set (Fin n)) ∩ {b,c} = {b} := by
      ext j; simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff]; grind
    simp only [List.getElem_ofFn]
    change segment ℝ (x a) (x b) ∩ segment ℝ (x b) (x c) = {x b}
    rw [pair_inter hx,sets]; simp
  · intro i j hi hj hij
    have hi' : i+1<n := by simpa using hi
    have hj' : j+1<n := by simpa using hj
    let a : Fin n := ⟨i,by omega⟩
    let b : Fin n := ⟨i+1,hi'⟩
    let c : Fin n := ⟨j,by omega⟩
    let d : Fin n := ⟨j+1,hj'⟩
    have sets : ({a,b} : Set (Fin n)) ∩ {c,d} = ∅ := by
      ext k
      simp only [Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
      rintro ⟨h|h,g|g⟩ <;> have H := congrArg Fin.val (h.symm.trans g) <;> dsimp [a,b,c,d] at H <;> omega
    simp only [List.getElem_ofFn]
    change Disjoint (segment ℝ (x a) (x b)) (segment ℝ (x c) (x d))
    rw [Set.disjoint_iff_inter_eq_empty,pair_inter hx,sets]; simp

#print axioms regular_simple
end
end RopeResearch
