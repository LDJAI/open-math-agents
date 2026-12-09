import OMAStatements.S_mo_109537

open OMA.S_mo_109537

namespace OMA.Mo109537Partial

/-- Reflection in the horizontal midline of the finite rectangle. -/
def reflectY {w h : ℕ} (u : Vertex w h) : Vertex w h :=
  (u.1, ⟨h - u.2.val, by omega⟩)

@[simp] lemma reflectY_fst {w h : ℕ} (u : Vertex w h) :
    (reflectY u).1 = u.1 := rfl

@[simp] lemma reflectY_snd_val {w h : ℕ} (u : Vertex w h) :
    (reflectY u).2.val = h - u.2.val := rfl

@[simp] lemma reflectY_involutive {w h : ℕ} (u : Vertex w h) :
    reflectY (reflectY u) = u := by
  ext
  · rfl
  · simp only [reflectY_snd_val]
    have hu : u.2.val ≤ h := by omega
    omega

lemma reflectY_injective {w h : ℕ} : Function.Injective (@reflectY w h) := by
  intro u v huv
  simpa only [reflectY_involutive] using congrArg reflectY huv

private lemma natDist_reflect {h a b : ℕ} (ha : a ≤ h) (hb : b ≤ h) :
    Nat.dist (h - a) (h - b) = Nat.dist a b := by
  wlog hab : a ≤ b generalizing a b with H
  · rw [Nat.dist_comm (h - a), Nat.dist_comm a]
    exact H hb ha (Nat.le_of_not_ge hab)
  · rw [Nat.dist_eq_sub_of_le_right (by omega), Nat.dist_eq_sub_of_le hab]
    omega

/-- Horizontal reflection is an automorphism of the finite grid graph. -/
lemma grid_adj_reflectY_iff {w h : ℕ} (u v : Vertex w h) :
    (grid w h).Adj (reflectY u) (reflectY v) ↔ (grid w h).Adj u v := by
  have hu : u.2.val ≤ h := by omega
  have hv : v.2.val ≤ h := by omega
  change Nat.dist u.1.val v.1.val + Nat.dist (h - u.2.val) (h - v.2.val) = 1 ↔
    Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1
  rw [natDist_reflect hu hv]

/-- For two vertically aligned distinct vertices, horizontal reflection reverses
the comparison used to sign a pivotal edge. -/
lemma squaredRadius_reflectY_flip {w h : ℕ} {u v : Vertex w h}
    (hx : u.1.val = v.1.val) :
    squaredRadius u < squaredRadius v ↔
      squaredRadius (reflectY v) < squaredRadius (reflectY u) := by
  have hu : u.2.val ≤ h := by omega
  have hv : v.2.val ≤ h := by omega
  simp only [squaredRadius, reflectY_fst, reflectY_snd_val, hx]
  constructor
  · intro huv
    have hy : u.2.val < v.2.val := by nlinarith
    have hsub : h - v.2.val < h - u.2.val := by omega
    nlinarith
  · intro huv
    have hsub : h - v.2.val < h - u.2.val := by nlinarith
    have hy : u.2.val < v.2.val := by omega
    nlinarith

/-- The `±1` contribution of an oriented edge to `signedCount`. -/
def edgeSign {w h : ℕ} (u v : Vertex w h) : ℤ :=
  if squaredRadius u < squaredRadius v then 1 else -1

lemma edgeSign_reflectY_of_vertical {w h : ℕ} {u v : Vertex w h}
    (hx : u.1.val = v.1.val) (hne : u ≠ v) :
    edgeSign (reflectY u) (reflectY v) = -edgeSign u v := by
  have hu : u.2.val ≤ h := by omega
  have hv : v.2.val ≤ h := by omega
  have hyne : u.2.val ≠ v.2.val := by
    intro hy
    apply hne
    ext <;> assumption
  by_cases huv : squaredRadius u < squaredRadius v
  · have hrev := (squaredRadius_reflectY_flip hx).mp huv
    have hn : ¬ squaredRadius (reflectY u) < squaredRadius (reflectY v) :=
      Nat.not_lt_of_ge hrev.le
    simp [edgeSign, huv, hn]
  · have hvu : squaredRadius v < squaredRadius u := by
      simp only [squaredRadius, hx]
      have : v.2.val < u.2.val := by
        rcases lt_or_gt_of_ne hyne with h | h
        · exfalso
          apply huv
          simp only [squaredRadius, hx]
          nlinarith
        · exact h
      nlinarith
    have href := (squaredRadius_reflectY_flip (u := v) (v := u) hx.symm).mp hvu
    simp [edgeSign, huv, href]

#print axioms edgeSign_reflectY_of_vertical

end OMA.Mo109537Partial
