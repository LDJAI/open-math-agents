import Germs
open OMA.S_mo_364543 Set
namespace RopeResearch
noncomputable section

private theorem degree_list (l : List E) (p : E) :
    degreeAt l p = ((edges l).map (fun e => edgeDegree e p)).sum := by
  rw [degreeAt,← Fin.sum_ofFn]
  rw [show (List.ofFn fun i : EdgeIndex l => edgeDegree (edgeAt l i) p) =
    (edges l).map (fun e => edgeDegree e p) from List.ofFn_getElem_eq_map (edges l) (fun e => edgeDegree e p)]

@[simp] theorem degree_nil (p : E) : degreeAt [] p = 0 := by simp [degree_list,edges]
@[simp] theorem degree_single (a p : E) : degreeAt [a] p = 0 := by simp [degree_list,edges]
theorem degree_cons (a b : E) (l : List E) (p : E) :
    degreeAt (a::b::l) p = edgeDegree (a,b) p + degreeAt (b::l) p := by
  simp [degree_list,edges]

private theorem edge_nonneg (e : E × E) (p : E) : 0 ≤ edgeDegree e p := by
  classical
  unfold edgeDegree; split_ifs <;> decide
private theorem edge_pos {a b p : E} (hn : a ≠ b) (hp : p ∈ segment ℝ a b) :
    0 < edgeDegree (a,b) p := by
  classical
  simp only [edgeDegree,hp,if_true]; split_ifs <;> simp_all
private theorem edge_inner {a b p : E} (ha : p ≠ a) (hb : p ≠ b) (hp : p ∈ segment ℝ a b) :
    edgeDegree (a,b) p = 2 := by simp [edgeDegree,ha,hb,hp]
private theorem edge_at_start {a b : E} (h : a ≠ b) : edgeDegree (a,b) a = 1 := by
  simp [edgeDegree,h,left_mem_segment]
private theorem edge_at_end {a b : E} (h : a ≠ b) : edgeDegree (a,b) b = 1 := by
  simp [edgeDegree,h.symm,right_mem_segment]

theorem degree_nonneg (l : List E) (p : E) : 0 ≤ degreeAt l p := Finset.sum_nonneg (fun _ _ => edge_nonneg _ _)
private theorem rope_tail {a : E} {l : List E} (h : IsRope (a::l)) : IsRope l :=
  fun i hi => h (i+1) (by simpa using hi)
private theorem rope_cons_ne {a b : E} {l : List E} (h : IsRope (a::b::l)) : a ≠ b := h 0 (by simp)

def occupied (l : List E) (p : E) : Prop := ∃ e ∈ edges l, p ∈ segment ℝ e.1 e.2

theorem degree_positive_iff {l : List E} (h : IsRope l) (p : E) :
    0 < degreeAt l p ↔ occupied l p := by
  classical
  rw [degreeAt,Finset.sum_pos_iff_of_nonneg (fun _ _ => edge_nonneg _ _)]
  constructor
  · rintro ⟨i,_,hi⟩
    refine ⟨edgeAt l i,List.get_mem _ _,?_⟩
    by_contra hh
    simp [edgeDegree,hh] at hi
  · rintro ⟨e,he,hp⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
    refine ⟨i,Finset.mem_univ _,?_⟩
    change 0 < edgeDegree ((edges l).get i) p
    rw [hi]; exact edge_pos (nonzero_of_isRope h e he).symm hp

private def δ (a p : E) : ℤ := open Classical in if p=a then 1 else 0

private theorem edge_parity {a b : E} (hne : a ≠ b) (p : E) :
    ∃ k : ℤ, edgeDegree (a,b) p = δ a p + δ b p + 2*k := by
  classical
  by_cases ha : p = a
  · subst p; exact ⟨0,by simp [edge_at_start hne,δ,hne]⟩
  by_cases hb : p = b
  · subst p; exact ⟨0,by simp [edge_at_end hne,δ,hne.symm]⟩
  by_cases hp : p ∈ segment ℝ a b
  · exact ⟨1,by simp [edgeDegree,hp,ha,hb,δ]⟩
  · exact ⟨0,by simp [edgeDegree,hp,ha,hb,δ]⟩

private theorem path_parity (l : List E) (a : E) (h : IsRope (a::l)) (p : E) :
    ∃ k : ℤ, degreeAt (a::l) p = δ a p + δ ((a::l).getLast (by simp)) p + 2*k := by
  induction l generalizing a with
  | nil => exact ⟨-δ a p,by simp; ring⟩
  | cons b l ih =>
    obtain ⟨j,hj⟩ := ih b (rope_tail h)
    obtain ⟨k,hk⟩ := edge_parity (rope_cons_ne h) p
    exact ⟨k+j+δ b p,by rw [degree_cons,hk,hj]; simp; ring⟩

private theorem odd_distinct {a : E} {l : List E} (h : IsRope (a::l))
    (ho : ∃ p, degreeAt (a::l) p = 1) : a ≠ (a::l).getLast (by simp) := by
  intro he
  obtain ⟨p,hp⟩ := ho
  obtain ⟨k,hk⟩ := path_parity l a h p
  rw [← he,hp] at hk
  omega

private theorem inner_visit {a : E} {l : List E} (h : IsRope (a::l)) {p : E}
    (ha : p ≠ a) (hb : p ≠ (a::l).getLast (by simp)) (hp : occupied (a::l) p) :
    2 ≤ degreeAt (a::l) p := by
  obtain ⟨k,hk⟩ := path_parity l a h p
  simp [δ,ha,hb] at hk
  have := (degree_positive_iff h p).mpr hp
  omega

private theorem occ_index (l : List E) (i : ℕ) (h : i+1 < l.length) {p : E}
    (hp : p ∈ segment ℝ l[i] l[i+1]) : occupied l p := by
  have hi : i < (edges l).length := by simp [edges]; omega
  refine ⟨(edges l)[i],List.getElem_mem _,?_⟩
  simpa [edges,List.getElem_zip,List.getElem_tail] using hp

theorem simple_of_degrees {l : List E} (hg : IsRope l) (bound : ∀ p, degreeAt l p ≤ 2)
    (odd : ∃ p, degreeAt l p = 1) : NoSelfIntersection l := by
  induction l with
  | nil => simp [NoSelfIntersection]
  | cons a l ih =>
    cases l with
    | nil => simp [NoSelfIntersection]
    | cons b l =>
      have hr := rope_tail hg
      have hab := rope_cons_ne hg
      have hen := odd_distinct hg odd
      have tailBound (p : E) : degreeAt (b::l) p ≤ 2 := by
        have h := bound p; rw [degree_cons] at h; have := edge_nonneg (a,b) p; omega
      have auxiliary (p : E) (ha : p ∈ segment ℝ a b) (ht : occupied (b::l) p) : p = b := by
        by_contra hpb
        have h := bound p
        rw [degree_cons] at h
        by_cases hpa : p = a
        · subst p
          have htail := inner_visit hr hab (by simpa using hen) ht
          rw [edge_at_start hab] at h; omega
        · have htail := (degree_positive_iff hr p).mpr ht
          rw [edge_inner hpa hpb ha] at h; omega
      cases l with
      | nil => simp [NoSelfIntersection]; omega
      | cons c l =>
        have hbc := rope_cons_ne hr
        have degB : degreeAt (b::c::l) b = 1 := by
          have h := bound b
          rw [degree_cons,edge_at_end hab] at h
          have hlo : 1 ≤ degreeAt (b::c::l) b := by
            rw [degree_cons,edge_at_start hbc]; have := degree_nonneg (c::l) b; omega
          omega
        obtain ⟨adj,nonadj⟩ := ih hr tailBound ⟨b,degB⟩
        have notLater (j : ℕ) (hj : j+1 < (b::c::l).length) (hj0 : 1 ≤ j) :
            b ∉ segment ℝ (b::c::l)[j] (b::c::l)[j+1] := by
          obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          intro hb
          have ho := occ_index (c::l) k (by simpa using hj) (p := b) (by simpa using hb)
          have hp := (degree_positive_iff (rope_tail hr) b).mpr ho
          rw [degree_cons,edge_at_start hbc] at degB
          omega
        constructor
        · intro i hi
          cases i with
          | zero =>
            apply Set.Subset.antisymm
            · intro p hp
              exact auxiliary p hp.1 (occ_index (b::c::l) 0 (by simp) hp.2)
            · simp [right_mem_segment,left_mem_segment]
          | succ i => exact adj i (by simpa using hi)
        · intro i j hi hj hij
          cases i with
          | zero =>
            obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
            rw [Set.disjoint_left]
            intro p ha ht
            have hlen : k+1 < (b::c::l).length := by simpa using hj
            have he := auxiliary p ha (occ_index (b::c::l) k hlen ht)
            exact notLater k hlen (by omega) (he ▸ ht)
          | succ i =>
            obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
            exact nonadj i k (by simpa using hi) (by simpa using hj) (by omega)

#print axioms simple_of_degrees
end
end RopeResearch
