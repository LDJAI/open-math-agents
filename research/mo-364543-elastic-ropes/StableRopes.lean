import Envelopes
import Forces
open OMA.S_mo_364543 Set Filter Topology
namespace RopeResearch
noncomputable section

def edges {α : Type*} (l : List α) := l.zip l.tail

private theorem edge_mem {l : List E} {p : E × E} (h : p ∈ edges l) :
    p.1 ∈ l ∧ p.2 ∈ l := by
  obtain ⟨h₁,h₂⟩ := List.of_mem_zip h
  exact ⟨h₁,List.mem_of_mem_tail h₂⟩

theorem placed_length_map (l : List E) (f : E → E) :
    ropeLength (l.map f) = placedLength (edges l) f := by
  simp [ropeLength,placedLength,edges,← List.map_tail, List.zip_map,List.map_map,Function.comp_def]

def polygonLength {n : ℕ} (x : Fin n → E) := ropeLength (List.ofFn x)

theorem polygonLength_continuous (n : ℕ) : Continuous (polygonLength (n := n)) := by
  let l := edges (List.finRange n)
  have h (k : List (Fin n × Fin n)) : Continuous (fun x : Fin n → E =>
      (k.map (fun p => ‖x p.2-x p.1‖)).sum) := by
    induction k with
    | nil => exact continuous_const
    | cons a k ih => exact ((continuous_apply a.2).sub (continuous_apply a.1)).norm.add ih
  convert h l using 1
  funext x
  have e : List.ofFn x = (List.finRange n).map x := by simp [List.finRange, List.map_ofFn, Function.comp_def]
  rw [polygonLength, ropeLength, e]
  simp [l,edges,← List.map_tail,List.zip_map,List.map_map,Function.comp_def]

private def baseFree (η : List E) (j : Fin (η.length+1)) : E := η[j.val]?.getD 0

private def encode {n : ℕ} (x : Fin n → E) (η : List E) (p : E) : Fin n ⊕ Fin (η.length+1) :=
  open Classical in
  if h : ∃ i, x i = p then .inl h.choose
  else if h : ∃ j : Fin η.length, η[j.val] = p then .inr h.choose.castSucc else .inr (Fin.last _)

private theorem encode_mark {n : ℕ} (x : Fin n → E) (η : List E) (i : Fin n) :
    ∀ y, Sum.elim x y (encode x η (x i)) = x i := by
  intro y
  have h : ∃ j, x j = x i := ⟨i,rfl⟩
  simp only [encode,dif_pos h,Sum.elim_inl]
  exact h.choose_spec

private theorem decode {n : ℕ} (x : Fin n → E) (η : List E) {p : E} (hp : p ∈ η) :
    Sum.elim x (baseFree η) (encode x η p) = p := by
  classical
  unfold encode
  split
  · rename_i h
    exact h.choose_spec
  · obtain ⟨j,hj,hp'⟩ := List.getElem_of_mem hp
    have h : ∃ j : Fin η.length, η[j.val] = p := ⟨⟨j,hj⟩,hp'⟩
    simp only [dif_pos h,Sum.elim_inr,baseFree,Fin.val_castSucc,List.getElem?_eq_getElem h.choose.isLt,Option.getD_some]
    exact h.choose_spec

private def pattern {n : ℕ} (x : Fin n → E) (η : List E) : Pattern n :=
  ⟨η.length+1, (edges η).map (Prod.map (encode x η) (encode x η))⟩

private theorem pattern_energy {n : ℕ} (x q : Fin n → E) (η : List E) (y : Fin (η.length+1) → E) :
    total (pattern x η) q y = placedLength (edges η) (Sum.elim q y ∘ encode x η) := by
  simp [total,pattern,edgeLength,placedLength,List.map_map,Function.comp_def,dist_eq_norm, norm_sub_rev]

private theorem test_energy {n : ℕ} (x : Fin n → E) (η : List E) (f : E → E) :
    total (pattern x η) (f ∘ x) (f ∘ baseFree η) = placedLength (edges η) f := by
  refine (pattern_energy x (f ∘ x) η (f ∘ baseFree η)).trans ?_
  unfold placedLength
  congr 1
  apply List.map_congr_left
  intro e he
  have h (p : E) (hp : p ∈ η) :
      Sum.elim (f ∘ x) (f ∘ baseFree η) (encode x η p) = f p := by
    have hd := decode x η hp
    cases hslot : encode x η p with
    | inl i => simpa [hslot,Function.comp_def] using congrArg f hd
    | inr j => simpa [hslot,Function.comp_def] using congrArg f hd
  simp only [Function.comp_apply,h _ (edge_mem he).1,h _ (edge_mem he).2]

/-- The equalizers of all finite elastic-network envelopes that contain this placement
also contain a neighborhood of it. This definition only uses lengths and incidence lists. -/
def stablePlacements (n : ℕ) : Set (Fin n → E) :=
  {x | ∀ P : Pattern n, polygonLength x = envelope P x →
    ∀ᶠ y in 𝓝 x, polygonLength y = envelope P y}

theorem stablePlacements_dense (n : ℕ) : Dense (stablePlacements n) :=
  stable_anchors n polygonLength (polygonLength_continuous n)

/-- A dense set of original placements has the following property. A force-equivalent
competitor dominates the original length under every repositioning of joints that moves
the original marks sufficiently little. The neighborhood may depend on the competitor. -/
theorem stable_domination (n : ℕ) :
    stablePlacements n ⊆ {x : Fin n → E | ∀ η : List E, force (List.ofFn x) = force η →
      ∃ U ∈ 𝓝 x, ∀ f : E → E, f ∘ x ∈ U →
        ropeLength ((List.ofFn x).map f) ≤ ropeLength (η.map f)} := by
  intro x hx η he
  let P := pattern x η
  have eq₀ : polygonLength x = envelope P x := by
    apply le_antisymm
    · apply le_ciInf
      intro y
      rw [show total P x y = _ from pattern_energy x x η y]
      apply competitor_minimizes he
      intro z hz
      have hz' : z ∈ List.ofFn x := by
        simp only [endpoints,List.mem_toFinset,List.mem_append,List.mem_map] at hz
        rcases hz with ⟨p,h,rfl⟩ | ⟨p,h,rfl⟩
        · exact (edge_mem h).1
        · exact (edge_mem h).2
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz'
      exact encode_mark x η i _
    · have hb := envelope_le P x (baseFree η)
      have ht := test_energy x η id
      have hh := length_eq_of_force_eq he
      change envelope P x ≤ ropeLength (List.ofFn x)
      rw [hh]
      simpa [P,ropeLength,placedLength,edges] using hb.trans_eq ht
  have h := hx P eq₀
  refine ⟨{q | polygonLength q = envelope P q},h,?_⟩
  intro f hf
  change polygonLength (f ∘ x) = envelope P (f ∘ x) at hf
  rw [List.map_ofFn, ← polygonLength, hf,placed_length_map]
  exact (envelope_le P _ _).trans_eq (test_energy x η f)

theorem dense_local_domination (n : ℕ) :
    Dense {x : Fin n → E | ∀ η : List E, force (List.ofFn x) = force η →
      ∃ U ∈ 𝓝 x, ∀ f : E → E, f ∘ x ∈ U →
        ropeLength ((List.ofFn x).map f) ≤ ropeLength (η.map f)} :=
  (stablePlacements_dense n).mono (stable_domination n)

#print axioms dense_local_domination
end
end RopeResearch
