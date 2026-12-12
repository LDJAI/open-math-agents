import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Two local geometric estimates for convex polygons

A plane is a closed half-plane with a unit outer normal. Points, coefficients,
slacks, determinants and intersections use the same conventions as in Model.
We use the Euclidean sum of squares explicitly, avoiding the maximum metric
that Lean assigns to a product of real lines by default.
-/

noncomputable section
namespace RandomChords.Geometry

abbrev Point := ℝ × ℝ
abbrev Plane := ℝ × ℝ × ℝ

def slack (l : Plane) (p : Point) : ℝ := l.2.2 - (l.1 * p.1 + l.2.1 * p.2)
def det (l r : Plane) : ℝ := l.1 * r.2.1 - l.2.1 * r.1
def cross (l r : Plane) : Point :=
  ((l.2.2 * r.2.1 - l.2.1 * r.2.2) / det l r,
   (l.1 * r.2.2 - l.2.2 * r.1) / det l r)
def unitNormal (p : Plane) : Prop := p.1 ^ 2 + p.2.1 ^ 2 = 1
def cosine (p q : Plane) : ℝ := p.1 * q.1 + p.2.1 * q.2.1
def sqDist (x z : Point) : ℝ := (x.1 - z.1) ^ 2 + (x.2 - z.2) ^ 2

variable {p q : Plane} {x z : Point} {r : ℝ}

theorem cross_on_both (hd : det p q ≠ 0) :
    slack p (cross p q) = 0 ∧ slack q (cross p q) = 0 := by
  unfold slack cross
  dsimp only
  constructor <;> field_simp <;> unfold det <;> ring

theorem cosine_det (hp : unitNormal p) (hq : unitNormal q) :
    cosine p q ^ 2 + det p q ^ 2 = 1 := by
  calc
    _ = (p.1 ^ 2 + p.2.1 ^ 2) * (q.1 ^ 2 + q.2.1 ^ 2) := by unfold cosine det; ring
    _ = 1 := by rw [show _ = _ from hp, show _ = _ from hq, one_mul]

/-- A displacement in the plane can be measured using its two signed
projections. Here x lies on both supporting lines and z is arbitrary. -/
theorem projection_identity (hp : unitNormal p) (hq : unitNormal q)
    (hx : slack p x = 0) (hy : slack q x = 0) (z : Point) :
    sqDist x z * det p q ^ 2 =
      slack p z * (slack p z - cosine p q * slack q z) +
      slack q z * (slack q z - cosine p q * slack p z) := by
  let a := slack p z
  let b := slack q z
  have h₁ : (x.1 - z.1) * det p q = a * q.2.1 - b * p.2.1 := by
    unfold a b det slack
    unfold slack at hx hy
    linear_combination -q.2.1 * hx + p.2.1 * hy
  have h₂ : (x.2 - z.2) * det p q = b * p.1 - a * q.1 := by
    unfold a b det slack
    unfold slack at hx hy
    linear_combination q.1 * hx - p.1 * hy
  change sqDist x z * det p q ^ 2 =
    a * (a - cosine p q * b) + b * (b - cosine p q * a)
  unfold sqDist
  rw [add_mul, ← mul_pow, ← mul_pow, h₁, h₂]
  unfold cosine
  unfold unitNormal at hp hq
  linear_combination b ^ 2 * hp + a ^ 2 * hq

/-- When the two supports are within r of z, the intersection is at most
twice r divided by the absolute sine of their angle away from z. -/
theorem inverse_angle (hp : unitNormal p) (hq : unitNormal q) (hd : det p q ≠ 0)
    (ha : |slack p z| ≤ r) (hb : |slack q z| ≤ r) :
    Real.sqrt (sqDist (cross p q) z) ≤ 2 * r / |det p q| := by
  have hr := (abs_nonneg _).trans ha
  have hc : |cosine p q| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    nlinarith only [cosine_det hp hq, sq_nonneg (det p q)]
  have ha' := (sq_le_sq₀ (abs_nonneg _) hr).mpr ha
  have hb' := (sq_le_sq₀ (abs_nonneg _) hr).mpr hb
  rw [sq_abs] at ha' hb'
  have hab : -(r * r) ≤ cosine p q * slack p z * slack q z := by
    apply (abs_le.mp _).1
    rw [abs_mul, abs_mul]
    exact mul_le_mul ((mul_le_mul hc ha (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)) hb (abs_nonneg _) hr
  obtain ⟨h₁,h₂⟩ := cross_on_both hd
  apply (le_div_iff₀ (abs_pos.mpr hd)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by unfold sqDist; positivity), sq_abs,
    projection_identity hp hq h₁ h₂]
  nlinarith only [ha', hb', hab]

/-- When each perpendicular foot satisfies the other supporting inequality
and the angle is at most 120 degrees, no inverse-angle loss is necessary. -/
theorem local_intersection (hp : unitNormal p) (hq : unitNormal q)
    (hr : 0 ≤ r) (hc : -(1/2) ≤ cosine p q) (hc' : cosine p q < 1)
    (ha : slack p z ≤ r) (hb : slack q z ≤ r)
    (hfa : cosine p q * slack q z ≤ slack p z)
    (hfb : cosine p q * slack p z ≤ slack q z) :
    det p q ≠ 0 ∧ sqDist (cross p q) z ≤ (2 * r) ^ 2 := by
  have hfactor : det p q ^ 2 = (1 - cosine p q) * (1 + cosine p q) := by
    nlinarith only [cosine_det hp hq]
  have h₁ : 0 < 1 - cosine p q := sub_pos.mpr hc'
  have h₂ : 0 < 1 + cosine p q := by linarith
  have hd : 0 < det p q ^ 2 := hfactor.symm ▸ mul_pos h₁ h₂
  have hd' : det p q ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
  refine ⟨hd', (mul_le_mul_iff_left₀ hd).mp ?_⟩
  obtain ⟨hx,hy⟩ := cross_on_both hd'
  calc
    _ = _ := projection_identity hp hq hx hy z
    _ ≤ r * (slack p z - cosine p q * slack q z) +
        r * (slack q z - cosine p q * slack p z) :=
      add_le_add (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hfa))
        (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hfb))
    _ = r * (slack p z + slack q z) * (1 - cosine p q) := by ring
    _ ≤ r * (r + r) * (1 - cosine p q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add ha hb) hr) h₁.le
    _ ≤ (2 * r) ^ 2 * det p q ^ 2 := by
      rw [hfactor, mul_comm (1 - _), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ h₁.le
      nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg r)]

#print axioms projection_identity
#print axioms inverse_angle
#print axioms local_intersection

def feasible (H : Finset Plane) (x : Point) : Prop := ∀ p ∈ H, 0 ≤ slack p x

/-- A support meeting the closed disk centered at z. The meeting point
must be in the polygon, not just on the infinite supporting line. -/
def touches (H : Finset Plane) (z : Point) (r : ℝ) (p : Plane) : Prop :=
  p ∈ H ∧ ∃ x, feasible H x ∧ slack p x = 0 ∧ sqDist x z ≤ r ^ 2

/-- At a vertex two distinct supporting inequalities are tight. For a polygon
with nonempty interior and unit outer normals such lines are transverse. -/
def vertexFree (H : Finset Plane) (z : Point) (R : ℝ) : Prop :=
  ∀ x, feasible H x → sqDist x z < R ^ 2 →
    ∀ p ∈ H, ∀ q ∈ H, slack p x = 0 → slack q x = 0 → p = q

private def mix (x y : Point) (t : ℝ) : Point :=
  ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2)

private theorem mix_slack (x y : Point) (t : ℝ) (p : Plane) :
    slack p (mix x y t) = (1 - t) * slack p x + t * slack p y := by
  unfold slack mix
  dsimp
  ring

private theorem mix_inside {x y z : Point} {R t : ℝ} (hx : sqDist x z < R ^ 2)
    (hy : sqDist y z < R ^ 2) (ht : 0 ≤ t) (ht' : t < 1) :
    sqDist (mix x y t) z < R ^ 2 := by
  have hd : 0 ≤ sqDist x y := by unfold sqDist; positivity
  calc
    _ = (1 - t) * sqDist x z + t * sqDist y z - t * (1 - t) * sqDist x y := by
      unfold sqDist mix
      dsimp
      ring
    _ ≤ (1 - t) * sqDist x z + t * sqDist y z :=
      sub_le_self _ (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'.le)) hd)
    _ < (1 - t) * R ^ 2 + t * R ^ 2 :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx (sub_pos.mpr ht'))
        (mul_le_mul_of_nonneg_left hy.le ht)
    _ = R ^ 2 := by ring

variable {H : Finset Plane} {R : ℝ}

/-- The chord of the larger open disk on an active support lies inside
the polygon. Otherwise the first constraint to fail, along a segment from
the active point, gives a vertex before the segment ends. -/
theorem full_chord (hv : vertexFree H z R) (hpr : r ^ 2 < R ^ 2)
    (hp : touches H z r p) {y : Point} (hy : slack p y = 0)
    (hy' : sqDist y z < R ^ 2) : feasible H y := by
  obtain ⟨hp,x,hx,hpx,hxz⟩ := hp
  intro q hq
  by_contra! hfail
  let A := H.filter (fun a => slack a y < 0)
  let T := fun a => slack a x / (slack a x - slack a y)
  have hA : A.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq,hfail⟩⟩
  obtain ⟨a,ha,haMin⟩ := Finset.exists_min_image A T hA
  obtain ⟨haH,hay⟩ := Finset.mem_filter.mp ha
  have hax := hx a haH
  have hden : 0 < slack a x - slack a y := by linarith
  have ht : 0 ≤ T a := div_nonneg hax hden.le
  have ht' : T a < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  have hxy : feasible H (mix x y (T a)) := by
    intro b hb
    rw [mix_slack]
    by_cases hby : slack b y < 0
    · have hbT := haMin b (Finset.mem_filter.mpr ⟨hb,hby⟩)
      have hbden := sub_pos.mpr (hby.trans_le (hx b hb))
      have hin := (le_div_iff₀ hbden).mp hbT
      nlinarith only [hin]
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) (hx b hb))
        (mul_nonneg ht (not_lt.mp hby))
  have hxy' := mix_inside (hxz.trans_lt hpr) hy' ht ht'
  have hpa : p = a := by
    apply hv _ hxy hxy' p hp a haH
    · rw [mix_slack, hpx, hy]; ring
    · rw [mix_slack]
      have he : T a * (slack a x - slack a y) = slack a x :=
        div_mul_cancel₀ _ hden.ne'
      nlinarith only [he]
  exact hay.ne (hpa ▸ hy)

/-- Signed distance from a center to a supporting line is bounded by
the distance of any point of the line to that center. -/
theorem support_distance (hp : unitNormal p) (hx : slack p x = 0) (z : Point) :
    slack p z ^ 2 ≤ sqDist x z := by
  let u := x.1 - z.1
  let v := x.2 - z.2
  have he : slack p z = p.1 * u + p.2.1 * v := by
    unfold u v slack
    unfold slack at hx
    linear_combination hx
  rw [he]
  calc
    _ ≤ (p.1 * u + p.2.1 * v) ^ 2 + (p.2.1 * u - p.1 * v) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = (p.1 ^ 2 + p.2.1 ^ 2) * sqDist x z := by
      change _ = _ * (u ^ 2 + v ^ 2)
      ring
    _ = _ := by rw [show _ = _ from hp, one_mul]

private def foot (p : Plane) (z : Point) : Point :=
  (z.1 + slack p z * p.1, z.2 + slack p z * p.2.1)

private theorem foot_slack (p q : Plane) (z : Point) :
    slack q (foot p z) = slack q z - cosine q p * slack p z := by
  unfold slack foot cosine
  dsimp
  unfold slack
  ring

private theorem active_foot (hv : vertexFree H z R) (hpr : r ^ 2 < R ^ 2)
    (hp : unitNormal p) (ht : touches H z r p) :
    slack p z ^ 2 ≤ r ^ 2 ∧ feasible H (foot p z) := by
  obtain ⟨x,_,hpx,hxz⟩ := ht.2
  have hd := (support_distance hp hpx z).trans hxz
  refine ⟨hd, full_chord hv hpr ht ?_ ?_⟩
  · have he : cosine p p = 1 := by simpa [unitNormal, cosine, pow_two] using hp
    rw [foot_slack, he, one_mul, sub_self]
  · calc
      _ = slack p z ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) := by
        unfold sqDist foot
        dsimp
        ring
      _ = slack p z ^ 2 := by rw [show _ = _ from hp, mul_one]
      _ < _ := hd.trans_lt hpr

/-- If the larger disk is vertex-free, any pair of distinct active
supports in the smaller disk must make an angle exceeding 120 degrees. -/
theorem separated_normals (hv : vertexFree H z R) (hr : 0 ≤ r)
    (hpr : (2 * r) ^ 2 < R ^ 2) (hp : unitNormal p) (hq : unitNormal q)
    (ht : touches H z r p) (hu : touches H z r q) (hne : p ≠ q) :
    cosine p q < -(1/2) := by
  have hr' : r ^ 2 < R ^ 2 := by nlinarith
  obtain ⟨ha,hf⟩ := active_foot hv hr' hp ht
  obtain ⟨hb,hg⟩ := active_foot hv hr' hq hu
  have hfa := hg p ht.1
  have hfb := hf q hu.1
  have hc : cosine q p = cosine p q := by unfold cosine; ring
  rw [foot_slack] at hfa
  rw [foot_slack, hc] at hfb
  have hc' : cosine p q < 1 := by
    by_contra! hge
    have he : cosine p q = 1 := by
      nlinarith only [hge, cosine_det hp hq, sq_nonneg (det p q)]
    rw [he, one_mul] at hfa hfb
    have heq : slack p z = slack q z := by linarith
    have hdist : (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 = 0 := by
      unfold unitNormal at hp hq
      unfold cosine at he
      linear_combination hp + hq - 2 * he
    have he₁ : p.1 = q.1 := by nlinarith
    have he₂ : p.2.1 = q.2.1 := by nlinarith
    unfold slack at heq
    rw [he₁, he₂] at heq
    exact hne (Prod.ext he₁ (Prod.ext he₂ (by linarith)))
  by_contra! hge
  obtain ⟨hd,hnear⟩ := local_intersection hp hq hr hge hc'
    (le_of_sq_le_sq ha hr) (le_of_sq_le_sq hb hr) (sub_nonneg.mp hfa) (sub_nonneg.mp hfb)
  obtain ⟨hx,hy⟩ := cross_on_both hd
  have hin := hnear.trans_lt hpr
  have hfeas := full_chord hv hr' ht hx hin
  exact hne (hv _ hfeas hin p ht.1 q hu.1 hx hy)

open scoped Classical in
/-- In a vertex-free open disk at most two sides of a normalized convex
polygon can meet the concentric closed disk of one tenth the radius. -/
theorem local_geometry (hn : ∀ p ∈ H, unitNormal p) (hR : 0 < R)
    (hv : vertexFree H z R) :
    (H.filter (touches H z (R / 10))).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp h
  obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
  obtain ⟨hc,hc'⟩ := Finset.mem_filter.mp hc
  have hu := hn a ha
  have hv' := hn b hb
  have hw := hn c hc
  have hr : 0 ≤ R / 10 := by positivity
  have hpr : (2 * (R / 10)) ^ 2 < R ^ 2 := by nlinarith
  have h₁ := separated_normals hv hr hpr hu hv' ha' hb' hab
  have h₂ := separated_normals hv hr hpr hu hw ha' hc' hac
  have h₃ := separated_normals hv hr hpr hv' hw hb' hc' hbc
  unfold unitNormal at hu hv' hw
  unfold cosine at h₁ h₂ h₃
  nlinarith only [hu,hv',hw,h₁,h₂,h₃,
    sq_nonneg (a.1 + b.1 + c.1),sq_nonneg (a.2.1 + b.2.1 + c.2.1)]

#print axioms full_chord
#print axioms support_distance
#print axioms separated_normals
#print axioms local_geometry
end RandomChords.Geometry
