import OMAStatements.S_mo_304096
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Coordinate proof of the spatial Pascal theorem posed by Đào Thanh Oai.
Credit: LDJAI. The linear pencil identity is valid for both elliptic and
hyperbolic sections, and the projective parameter includes infinity. -/

namespace OMA.S_mo_304096

private theorem four_ext {p q : Four} (hx : p.x = q.x) (hy : p.y = q.y)
    (hu : p.u = q.u) (hv : p.v = q.v) : p = q := by
  cases p; cases q; simp_all
/-- Real projective line, including its point at infinity. -/
abbrev Dir := Option ℝ
def X : Dir → ℝ | none => 0 | some _ => 1
def Y : Dir → ℝ | none => 1 | some t => t
def bracket (r t : Dir) := Y r * X t - X r * Y t
private theorem bracket_zero {r t : Dir} : bracket r t = 0 ↔ r = t := by
  cases r <;> cases t <;> simp [bracket, X, Y, sub_eq_zero]
private theorem direction_nonzero (r : Dir) : X r ≠ 0 ∨ Y r ≠ 0 := by
  cases r <;> simp [X,Y]

def quad (a b c t : ℝ) := a + b*t + c*t^2

def ptA (a b c : ℝ) (t : Dir) : Four :=
  ⟨X t*Y t, (Y t)^2, -binary a b c (X t) (Y t), 0⟩
def ptB (a b c h : ℝ) (t : Dir) : Four :=
  ⟨X t*(Y t-h*X t), Y t*(Y t-h*X t), 0, -binary a b c (X t) (Y t)⟩

private def edgePlane (a b c h : ℝ) (s t : Dir) : Four :=
  ⟨a*Y s*X t+a*X s*Y t+b*Y s*Y t, -a*X s*X t+c*Y s*Y t,
    Y s*Y t, Y s*(Y t-h*X t)⟩
private def residual (a b c h : ℝ) (s z : Dir) :=
  (a*h*X s+(a+b*h)*Y s)*X z+(-a*X s+c*h*Y s)*Y z

private theorem edge_A (a b c h : ℝ) (s t : Dir) :
    onPlane (edgePlane a b c h s t) (ptA a b c s) ∧
    onPlane (edgePlane a b c h s t) (ptA a b c t) := by
  constructor <;> unfold onPlane val edgePlane ptA binary <;> dsimp <;> ring

private theorem edge_B (a b c h : ℝ) (s t z : Dir) :
    val (edgePlane a b c h s t) (ptB a b c h z) =
      bracket z t * residual a b c h s z := by
  unfold val edgePlane ptB binary residual bracket
  dsimp
  ring

private theorem proper_edge (a b c h : ℝ) (s t : Dir) (ha : a ≠ 0) :
    proper (edgePlane a b c h s t) := by
  by_cases e : Y s * Y t = 0
  · rcases mul_eq_zero.mp e with es | et
    · have xs : X s ≠ 0 := (direction_nonzero s).resolve_right (not_not.mpr es)
      rcases direction_nonzero t with xt | yt
      · exact ⟨⟨0,1,0,0⟩, by simpa [val,edgePlane,es] using mul_ne_zero (mul_ne_zero ha xs) xt⟩
      · exact ⟨⟨1,0,0,0⟩, by simpa [val,edgePlane,es] using mul_ne_zero (mul_ne_zero ha xs) yt⟩
    · have xt : X t ≠ 0 := (direction_nonzero t).resolve_right (not_not.mpr et)
      rcases direction_nonzero s with xs | ys
      · exact ⟨⟨0,1,0,0⟩, by simpa [val,edgePlane,et] using mul_ne_zero (mul_ne_zero ha xs) xt⟩
      · exact ⟨⟨1,0,0,0⟩, by simpa [val,edgePlane,et] using mul_ne_zero (mul_ne_zero ha ys) xt⟩
  · exact ⟨⟨0,0,1,0⟩, by simpa [val,edgePlane] using e⟩

private theorem unique_residual {a b c h : ℝ} {s z w : Dir} (ha : a ≠ 0)
    (hq : quad a b c h ≠ 0)
    (hz : residual a b c h s z = 0) (hw : residual a b c h s w = 0) : z = w := by
  by_contra ne
  have det : bracket z w ≠ 0 := fun e => ne (bracket_zero.mp e)
  unfold residual at hz hw
  have eq₀ : (a*h*X s+(a+b*h)*Y s)*bracket z w = 0 := by
    unfold bracket; linear_combination (Y z)*hw - (Y w)*hz
  have eq₁ : (-a*X s+c*h*Y s)*bracket z w = 0 := by
    unfold bracket; linear_combination (X w)*hz - (X z)*hw
  have h₀ := (mul_eq_zero.mp eq₀).resolve_right det
  have h₁ := (mul_eq_zero.mp eq₁).resolve_right det
  have nx : a*quad a b c h*X s = 0 := by
    unfold quad; linear_combination (c*h)*h₀ - (a+b*h)*h₁
  have ny : a*quad a b c h*Y s = 0 := by
    unfold quad; linear_combination a*h₀ + (a*h)*h₁
  rcases direction_nonzero s with hs | hs
  · exact (mul_ne_zero (mul_ne_zero ha hq) hs) nx
  · exact (mul_ne_zero (mul_ne_zero ha hq) hs) ny

private theorem forward {a b c h : ℝ} {s t r z : Dir} {P : Four}
    (ha : a ≠ 0) (hq : quad a b c h ≠ 0) (hne : r ≠ z)
    (hr : residual a b c h s r = 0)
    (e : step P (ptA a b c s) (ptA a b c t) (ptB a b c h r) (ptB a b c h z)) :
    z = t ∧ samePlane P (edgePlane a b c h s t) := by
  obtain ⟨_,_,_,ez,_,j⟩ := e
  obtain ⟨hs,ht⟩ := edge_A a b c h s t
  have eq := j _ (proper_edge _ _ _ _ _ _ ha) hs ht (by
    unfold onPlane
    rw [edge_B, hr, mul_zero])
  have hz := (eq _).mp ez
  unfold onPlane at hz
  rw [edge_B] at hz
  exact ⟨bracket_zero.mp ((mul_eq_zero.mp hz).resolve_right
    (fun bad => hne (unique_residual ha hq hr bad))), eq⟩

private theorem backward {a b c h : ℝ} {s t z : Dir} {P : Four}
    (ha : a ≠ 0) (hne : t ≠ z)
    (e : step P (ptA a b c t) (ptA a b c s) (ptB a b c h t) (ptB a b c h z)) :
    residual a b c h s z = 0 ∧ samePlane P (edgePlane a b c h s t) := by
  obtain ⟨_,_,_,ez,_,j⟩ := e
  obtain ⟨hs,ht⟩ := edge_A a b c h s t
  have eq := j _ (proper_edge _ _ _ _ _ _ ha) ht hs (by
    unfold onPlane
    rw [edge_B, bracket_zero.mpr (rfl : t = t), zero_mul])
  have hz := (eq _).mp ez
  unfold onPlane at hz
  rw [edge_B] at hz
  exact ⟨(mul_eq_zero.mp hz).resolve_left (fun k => hne (bracket_zero.mp k).symm), eq⟩

private def mix (k l : ℝ) (p q : Four) : Four :=
  ⟨k*p.x+l*q.x, k*p.y+l*q.y, k*p.u+l*q.u, k*p.v+l*q.v⟩

private theorem val_mix (k l : ℝ) (p q X : Four) :
    val (mix k l p q) X = k*val p X + l*val q X := by
  unfold val mix
  dsimp
  ring

/-- Six genuinely constructed steps on smooth plane sections of a common
quadric in adapted homogeneous coordinates. The moving second intersection
point and every construction plane are arbitrary input data. -/
theorem pascal (a b c h : ℝ) (x y z v w r₂ r₃ r₄ r₅ r₆ r₇ : Dir)
    (P₁ P₂ P₃ P₄ P₅ P₆ : Four)
    (ha : a ≠ 0) (hq : quad a b c h ≠ 0) (hv : v ≠ some 0) (hxz : x ≠ z)
    (different : some h ≠ r₂ ∧ r₂ ≠ r₃ ∧ r₃ ≠ r₄ ∧ r₄ ≠ r₅ ∧ r₅ ≠ r₆ ∧ r₆ ≠ r₇)
    (distinctPlanes : ∃ X, onPlane P₁ X ∧ ¬ onPlane P₄ X)
    (e₁ : step P₁ (ptA a b c (some 0)) (ptA a b c x) (ptB a b c h (some h)) (ptB a b c h r₂))
    (e₂ : step P₂ (ptA a b c x) (ptA a b c v) (ptB a b c h r₂) (ptB a b c h r₃))
    (e₃ : step P₃ (ptA a b c v) (ptA a b c y) (ptB a b c h r₃) (ptB a b c h r₄))
    (e₄ : step P₄ (ptA a b c y) (ptA a b c w) (ptB a b c h r₄) (ptB a b c h r₅))
    (e₅ : step P₅ (ptA a b c w) (ptA a b c z) (ptB a b c h r₅) (ptB a b c h r₆))
    (e₆ : step P₆ (ptA a b c z) (ptA a b c (some 0)) (ptB a b c h r₆) (ptB a b c h r₇)) :
    r₇ = some h ∧ ∃ H, proper H ∧ oppositeLines H P₁ P₂ P₃ P₄ P₅ P₆ := by
  obtain ⟨n₁,n₂,n₃,n₄,n₅,n₆⟩ := different
  have start : residual a b c h (some 0) (some h) = 0 := by dsimp [residual,X,Y]; ring
  obtain ⟨j₁,f₁⟩ := forward ha hq n₁ start e₁
  subst r₂
  obtain ⟨g₃,f₂⟩ := backward ha n₂ e₂
  obtain ⟨j₃,f₃⟩ := forward ha hq n₃ g₃ e₃
  subst r₄
  obtain ⟨g₅,f₄⟩ := backward ha n₄ e₄
  obtain ⟨j₅,f₅⟩ := forward ha hq n₅ g₅ e₅
  subst r₆
  obtain ⟨g₇,f₆⟩ := backward ha n₆ e₆
  refine ⟨unique_residual ha hq g₇ start, ?_⟩
  let p := edgePlane a b c h
  let H := mix (-bracket v w*bracket y z) (Y v*bracket x z) (p (some 0) x) (p w y)
  have second (X : Four) : val H X =
      Y w*bracket y z*val (p v x) X + Y v*bracket x y*val (p w z) X := by
    dsimp [H,p,mix,edgePlane,val,bracket,OMA.S_mo_304096.X,Y]; ring
  have third (X : Four) : val H X =
      Y w*bracket x z*val (p v y) X + bracket v w*bracket x y*val (p (some 0) z) X := by
    dsimp [H,p,mix,edgePlane,val,bracket,OMA.S_mo_304096.X,Y]; ring
  refine ⟨H, ?_, ?_⟩
  · obtain ⟨X,h₁,h₄⟩ := distinctPlanes
    refine ⟨X, ?_⟩
    have k₁ := (f₁ X).mp h₁
    change val (p (some 0) x) X = 0 at k₁
    have k : val (p w y) X ≠ 0 := fun hk => h₄ ((f₄ X).mpr hk)
    change val (mix _ _ _ _) X ≠ 0
    rw [val_mix,k₁,mul_zero,zero_add]
    have hy : Y v ≠ 0 := by
      intro hzero
      exact hv (bracket_zero.mp (by simpa [bracket, OMA.S_mo_304096.X,Y] using hzero))
    exact mul_ne_zero (mul_ne_zero hy (fun eq => hxz (bracket_zero.mp eq))) k
  · intro X cases
    rcases cases with ⟨s₁,s₄⟩ | ⟨s₂,s₅⟩ | ⟨s₃,s₆⟩
    · change val (mix _ _ _ _) X = 0
      rw [val_mix, show val (p (some 0) x) X = 0 from (f₁ X).mp s₁,
        show val (p w y) X = 0 from (f₄ X).mp s₄]; ring
    · change val H X = 0
      rw [second,show val (p v x) X = 0 from (f₂ X).mp s₂,
        show val (p w z) X = 0 from (f₅ X).mp s₅]; ring
    · change val H X = 0
      rw [third,show val (p v y) X = 0 from (f₃ X).mp s₃,
        show val (p (some 0) z) X = 0 from (f₆ X).mp s₆]; ring

def onSection (side : Bool) (a b c h : ℝ) (P : Four) : Prop :=
  ∃ x y z : ℝ, P = pack side x y z ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
    binary a b c x y + z*(y-h*x) = 0

private def param (side : Bool) (a b c h : ℝ) (t : Dir) : Four :=
  pack side (X t*(Y t-h*X t)) (Y t*(Y t-h*X t)) (-binary a b c (X t) (Y t))

private theorem reprXY {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ (t : Dir) (k : ℝ), k ≠ 0 ∧ x = k*X t ∧ y = k*Y t := by
  by_cases hx : x = 0
  · exact ⟨none,y,h.resolve_left (not_not.mpr hx), by simp [X,hx], by simp [Y]⟩
  · exact ⟨some (y/x),x,hx,by simp [X],by simp [Y]; field_simp⟩

private theorem scaled_pack (side : Bool) {x y z X' Y' Z' A B : ℝ}
    (ha : A ≠ 0) (hb : B ≠ 0)
    (ex : A*x=B*X') (ey : A*y=B*Y') (ez : A*z=B*Z') :
    samePoint (pack side x y z) (pack side X' Y' Z') := by
  intro L
  have eq : A * val L (pack side x y z) = B * val L (pack side X' Y' Z') := by
    cases side
    · dsimp [val,pack]; linear_combination L.x*ex + L.y*ey + L.u*ez
    · dsimp [val,pack]; linear_combination L.x*ex + L.y*ey + L.v*ez
  unfold onPlane
  constructor
  · intro e; rw [e,mul_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left hb
  · intro e; rw [e,mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left ha

/-- Every projective point of a smooth section is represented, including
points on the common line and the parameter at infinity. -/
private theorem section_cover (side : Bool) {a b c h : ℝ} {P : Four}
    (hq : quad a b c h ≠ 0) (mem : onSection side a b c h P) :
    ∃ t, samePoint P (param side a b c h t) := by
  obtain ⟨x,y,z,rfl,nz,eq⟩ := mem
  by_cases zero : x = 0 ∧ y = 0
  · obtain ⟨rfl,rfl⟩ := zero
    have hz : z ≠ 0 := by simpa using nz
    refine ⟨some h, ?_⟩
    unfold param
    apply scaled_pack side (A := -(quad a b c h)) (B := z) (neg_ne_zero.mpr hq) hz
    · simp [X,Y]
    · simp [X,Y]
    · dsimp [X,Y,quad,binary]; ring
  · have nn : x ≠ 0 ∨ y ≠ 0 := by tauto
    have nonlin : y-h*x ≠ 0 := by
      intro e
      have hy := sub_eq_zero.mp e
      have eq' : x^2*quad a b c h = 0 := by
        rw [hy] at eq
        unfold quad
        unfold binary at eq
        linear_combination eq
      have xx : x=0 := by
        have := (mul_eq_zero.mp eq').resolve_right hq
        simpa using this
      exact zero ⟨xx,by simpa [xx] using hy⟩
    obtain ⟨t,k,hk,hx,hy⟩ := reprXY nn
    refine ⟨t, ?_⟩
    unfold param
    apply scaled_pack side (A := y-h*x) (B := k^2) nonlin (pow_ne_zero 2 hk)
    · rw [hx,hy]; ring
    · rw [hx,hy]; ring
    · rw [hx,hy] at eq ⊢
      unfold binary at eq ⊢
      linear_combination eq

theorem step_rep {P a b c d a' b' c' d' : Four}
    (ea : samePoint a a') (eb : samePoint b b') (ec : samePoint c c')
    (ed : samePoint d d') (e : step P a b c d) : step P a' b' c' d' := by
  obtain ⟨aa,bb,cc,dd,pp,uniq⟩ := e
  exact ⟨(ea _).mp aa, (eb _).mp bb, (ec _).mp cc, (ed _).mp dd, pp,
    fun H hp e₁ e₂ e₃ => uniq H hp ((ea _).mpr e₁) ((eb _).mpr e₂) ((ec _).mpr e₃)⟩

private theorem reprA {a b c : ℝ} {P : Four} (ha : a ≠ 0)
    (h : onSection false a b c 0 P) : ∃ t, samePoint P (ptA a b c t) := by
  have q : quad a b c 0 ≠ 0 := by simpa [quad] using ha
  obtain ⟨t,tt⟩ := section_cover false q h
  exact ⟨t,by simpa [param,pack,ptA,pow_two] using tt⟩

private theorem reprB {a b c h : ℝ} {P : Four} (hq : quad a b c h ≠ 0)
    (mem : onSection true a b c h P) : ∃ t, samePoint P (ptB a b c h t) := by
  simpa [param,pack,ptB] using section_cover true hq mem

private theorem baseA {a b c : ℝ} (ha : a ≠ 0) :
    samePoint ⟨0,0,1,0⟩ (ptA a b c (some 0)) := by
  intro L
  simp [onPlane,val,ptA,X,Y,binary,ha]

private theorem baseB {a b c h : ℝ} (hq : quad a b c h ≠ 0) :
    samePoint ⟨0,0,0,1⟩ (ptB a b c h (some h)) := by
  intro L
  simpa [onPlane,val,ptB,X,Y,binary,quad] using
    (show L.v = 0 ↔ L.v * (-(quad a b c h)) = 0 by simp [hq])

private theorem not_same {A B : Four} {p q : Dir} {F : Dir → Four}
    (a : samePoint A (F p)) (b : samePoint B (F q)) (h : ¬samePoint A B) : p ≠ q := by
  rintro rfl
  exact h fun L => (a L).trans (b L).symm

/-- The construction directly on the zeros of the quadratic equation.
A₁ and B₁ are the two projective coordinate vertices fixed by the frame. -/
theorem geometric (a b c h : ℝ) (A₂ A₃ A₄ A₅ A₆ B₂ B₃ B₄ B₅ B₆ B₇ : Four)
    (P₁ P₂ P₃ P₄ P₅ P₆ : Four)
    (ha : a ≠ 0) (hq : quad a b c h ≠ 0)
    (as : ∀ A ∈ [A₂,A₃,A₄,A₅,A₆], onSection false a b c 0 A)
    (bs : ∀ B ∈ [B₂,B₃,B₄,B₅,B₆,B₇], onSection true a b c h B)
    (av : ¬samePoint A₃ ⟨0,0,1,0⟩) (axz : ¬samePoint A₂ A₆)
    (different : ¬samePoint ⟨0,0,0,1⟩ B₂ ∧ ¬samePoint B₂ B₃ ∧ ¬samePoint B₃ B₄ ∧
      ¬samePoint B₄ B₅ ∧ ¬samePoint B₅ B₆ ∧ ¬samePoint B₆ B₇)
    (distinctPlanes : ∃ X, onPlane P₁ X ∧ ¬ onPlane P₄ X)
    (e₁ : step P₁ ⟨0,0,1,0⟩ A₂ ⟨0,0,0,1⟩ B₂)
    (e₂ : step P₂ A₂ A₃ B₂ B₃) (e₃ : step P₃ A₃ A₄ B₃ B₄)
    (e₄ : step P₄ A₄ A₅ B₄ B₅) (e₅ : step P₅ A₅ A₆ B₅ B₆)
    (e₆ : step P₆ A₆ ⟨0,0,1,0⟩ B₆ B₇) :
    samePoint B₇ ⟨0,0,0,1⟩ ∧ ∃ H, proper H ∧ oppositeLines H P₁ P₂ P₃ P₄ P₅ P₆ := by
  have aa₁ := @baseA a b c ha
  have bb₁ := @baseB a b c h hq
  obtain ⟨a₂,aa₂⟩ := reprA ha (as A₂ (by simp))
  obtain ⟨a₃,aa₃⟩ := reprA ha (as A₃ (by simp))
  obtain ⟨a₄,aa₄⟩ := reprA ha (as A₄ (by simp))
  obtain ⟨a₅,aa₅⟩ := reprA ha (as A₅ (by simp))
  obtain ⟨a₆,aa₆⟩ := reprA ha (as A₆ (by simp))
  obtain ⟨b₂,bb₂⟩ := reprB hq (bs B₂ (by simp))
  obtain ⟨b₃,bb₃⟩ := reprB hq (bs B₃ (by simp))
  obtain ⟨b₄,bb₄⟩ := reprB hq (bs B₄ (by simp))
  obtain ⟨b₅,bb₅⟩ := reprB hq (bs B₅ (by simp))
  obtain ⟨b₆,bb₆⟩ := reprB hq (bs B₆ (by simp))
  obtain ⟨b₇,bb₇⟩ := reprB hq (bs B₇ (by simp))
  obtain ⟨n₁,n₂,n₃,n₄,n₅,n₆⟩ := different
  obtain ⟨closure, plane⟩ := pascal a b c h a₂ a₄ a₆ a₃ a₅ b₂ b₃ b₄ b₅ b₆ b₇
    P₁ P₂ P₃ P₄ P₅ P₆ ha hq (not_same aa₃ aa₁ av) (not_same aa₂ aa₆ axz)
    ⟨not_same bb₁ bb₂ n₁, not_same bb₂ bb₃ n₂, not_same bb₃ bb₄ n₃,
     not_same bb₄ bb₅ n₄, not_same bb₅ bb₆ n₅, not_same bb₆ bb₇ n₆⟩ distinctPlanes
    (step_rep aa₁ aa₂ bb₁ bb₂ e₁) (step_rep aa₂ aa₃ bb₂ bb₃ e₂)
    (step_rep aa₃ aa₄ bb₃ bb₄ e₃) (step_rep aa₄ aa₅ bb₄ bb₅ e₄)
    (step_rep aa₅ aa₆ bb₅ bb₆ e₅) (step_rep aa₆ aa₁ bb₆ bb₇ e₆)
  subst b₇
  exact ⟨fun L => (bb₇ L).trans (bb₁ L).symm, plane⟩



/-- A change of projective coordinates and its induced change on plane forms. -/
structure Frame where
  pt : Four ≃ Four
  pl : Four ≃ Four
  pair : ∀ p x, val (pl p) (pt x) = val p x

namespace Frame
variable (F : Frame)
theorem on_iff (p x : Four) : onPlane (F.pl p) (F.pt x) ↔ onPlane p x := by
  simp [onPlane,F.pair]

theorem proper_iff (p : Four) : proper (F.pl p) ↔ proper p := by
  constructor
  · rintro ⟨y,h⟩; obtain ⟨x,rfl⟩ := F.pt.surjective y
    exact ⟨x,by simpa [F.pair] using h⟩
  · rintro ⟨x,h⟩; exact ⟨F.pt x,by simpa [F.pair] using h⟩

theorem samePt_iff (x y : Four) : samePoint (F.pt x) (F.pt y) ↔ samePoint x y := by
  constructor
  · intro H p; simpa only [F.on_iff] using H (F.pl p)
  · intro H p; obtain ⟨p,rfl⟩ := F.pl.surjective p
    simpa only [F.on_iff] using H p

theorem mapStep {p x y z w : Four} (e : step p x y z w) :
    step (F.pl p) (F.pt x) (F.pt y) (F.pt z) (F.pt w) := by
  obtain ⟨a,b,c,d,pp,uniq⟩ := e
  refine ⟨(F.on_iff ..).mpr a,(F.on_iff ..).mpr b,(F.on_iff ..).mpr c,
    (F.on_iff ..).mpr d,(F.proper_iff ..).mpr pp,?_⟩
  intro L; obtain ⟨L,rfl⟩ := F.pl.surjective L
  simp only [F.proper_iff,F.on_iff]
  intro lp ax by' cz X'; obtain ⟨x',rfl⟩ := F.pt.surjective X'
  simpa only [F.on_iff] using uniq L lp ax by' cz x'

theorem unmapPlane {P Q R S T U : Four}
    (H : ∃ L, proper L ∧ oppositeLines L (F.pl P) (F.pl Q) (F.pl R)
      (F.pl S) (F.pl T) (F.pl U)) :
    ∃ L, proper L ∧ oppositeLines L P Q R S T U := by
  obtain ⟨L,h,k⟩ := H
  obtain ⟨L,rfl⟩ := F.pl.surjective L
  refine ⟨L,(F.proper_iff _).mp h,?_⟩
  intro x s
  have w := k (F.pt x)
  simp only [F.on_iff] at w
  exact w s
end Frame

private def angle (i j k l : ℝ) := i*l-j*k
private def pushed (i j k l g : ℝ) (p : Four) : Four :=
  ⟨i*p.x+j*p.y,k*p.x+l*p.y,p.u,g*p.v⟩
private noncomputable def pulled (i j k l g : ℝ) (p : Four) : Four :=
  ⟨(l*p.x-j*p.y)/angle i j k l,(-k*p.x+i*p.y)/angle i j k l,p.u,p.v/g⟩

private noncomputable def planeChange (i j k l g : ℝ) (hd : angle i j k l ≠ 0) (hg : g ≠ 0) : Frame where
  pt := {
    toFun := pushed i j k l g
    invFun := pulled i j k l g
    left_inv := by
      intro p
      apply four_ext <;> dsimp [pushed,pulled] <;> try rfl
      all_goals field_simp <;> unfold angle <;> ring
    right_inv := by
      intro p
      apply four_ext <;> dsimp [pushed,pulled] <;> try rfl
      all_goals field_simp <;> unfold angle <;> ring }
  pl := {
    toFun := fun p => ⟨(l*p.x-k*p.y)/angle i j k l,(-j*p.x+i*p.y)/angle i j k l,p.u,p.v/g⟩
    invFun := fun p => ⟨i*p.x+k*p.y,j*p.x+l*p.y,p.u,g*p.v⟩
    left_inv := by
      intro p
      apply four_ext <;> dsimp <;> try rfl
      all_goals field_simp <;> unfold angle <;> ring
    right_inv := by
      intro p
      apply four_ext <;> dsimp <;> try rfl
      all_goals field_simp <;> unfold angle <;> ring }
  pair := by
    intro p x
    dsimp [val,pushed]
    field_simp
    unfold angle
    ring

private theorem normal_axes (k l m n : ℝ) (hL : k ≠ 0 ∨ l ≠ 0)
    (hM : m ≠ 0 ∨ n ≠ 0) :
    ∃ i j g h : ℝ, angle i j k l ≠ 0 ∧ g ≠ 0 ∧
      (∀ x y : ℝ, m*x+n*y = g*((k*x+l*y)-h*(i*x+j*y))) := by
  by_cases cross : k*n-l*m = 0
  · by_cases hk : k = 0
    · subst k
      have hl := hL.resolve_left (by simp)
      have hm : m = 0 := by
        have : l*m = 0 := by simpa using cross
        exact (mul_eq_zero.mp this).resolve_left hl
      subst m
      have hn := hM.resolve_left (by simp)
      refine ⟨1,0,n/l,0,by simpa [angle] using hl,div_ne_zero hn hl,?_⟩
      intro x y; field_simp; ring
    · have hm : m ≠ 0 := by
        intro e; rw [e] at cross
        have hn : n = 0 := (mul_eq_zero.mp (by simpa using cross : k*n=0)).resolve_left hk
        exact hM.elim (fun h => h e) (fun h => h hn)
      refine ⟨0,1,m/k,0,by simpa [angle] using hk,div_ne_zero hm hk,?_⟩
      intro x y; field_simp; linear_combination y*cross
  · refine ⟨k-m,l-n,1,1,?_,one_ne_zero,?_⟩
    · unfold angle; convert cross using 1; ring
    · intro x y; ring

private theorem binary_change (A B C i j k l : ℝ) (hd : angle i j k l ≠ 0) :
    ∃ a b c : ℝ, ∀ x y : ℝ, binary a b c (i*x+j*y) (k*x+l*y) = binary A B C x y := by
  let d := angle i j k l
  refine ⟨(A*l^2-B*l*k+C*k^2)/d^2,
    (-2*A*l*j+B*(l*i+j*k)-2*C*k*i)/d^2,
    (A*j^2-B*j*i+C*i^2)/d^2,?_⟩
  intro x y
  dsimp [binary,d]
  field_simp
  unfold angle
  ring

private theorem xy_ne {i j k l x y : ℝ} (hd : angle i j k l ≠ 0) (h : x ≠ 0 ∨ y ≠ 0) :
    i*x+j*y ≠ 0 ∨ k*x+l*y ≠ 0 := by
  by_contra! hn
  obtain ⟨e,f⟩ := hn
  have z : angle i j k l * x = 0 := by unfold angle; linear_combination l*e-j*f
  have w : angle i j k l * y = 0 := by unfold angle; linear_combination i*f-k*e
  exact h.elim (fun a => a ((mul_eq_zero.mp z).resolve_left hd))
    (fun a => a ((mul_eq_zero.mp w).resolve_left hd))

private theorem normalize (A B C k l m n : ℝ) (ss : smoothSection A B C k l)
    (tt : smoothSection A B C m n) :
    ∃ (F : Frame) (a b c h : ℝ), a ≠ 0 ∧ quad a b c h ≠ 0 ∧
      samePoint (F.pt ⟨0,0,1,0⟩) ⟨0,0,1,0⟩ ∧
      samePoint (F.pt ⟨0,0,0,1⟩) ⟨0,0,0,1⟩ ∧
      (∀ p, conic false A B C k l p → onSection false a b c 0 (F.pt p)) ∧
      (∀ p, conic true A B C m n p → onSection true a b c h (F.pt p)) := by
  obtain ⟨i,j,g,h,hd,hg,axes⟩ := normal_axes k l m n ss.1 tt.1
  obtain ⟨a,b,c,qeq⟩ := binary_change A B C i j k l hd
  let F := planeChange i j k l g hd hg
  have onto (r : ℝ) : ∃ x y : ℝ, i*x+j*y=1 ∧ k*x+l*y=r := by
    obtain ⟨p,hp⟩ := F.pt.surjective ⟨1,r,0,0⟩
    exact ⟨p.x,p.y,congrArg Four.x hp,congrArg Four.y hp⟩
  have away (r : ℝ) (form : ℝ → ℝ → ℝ)
      (smooth : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → form x y = 0 → binary A B C x y ≠ 0)
      (van : ∀ x y : ℝ, i*x+j*y=1 → k*x+l*y=r → form x y=0) :
      binary a b c 1 r ≠ 0 := by
    obtain ⟨x,y,hx,hy⟩ := onto r
    have nz : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! z
      simp [z.1,z.2] at hx
    have e := qeq x y
    rw [hx,hy] at e
    rw [e]
    exact smooth x y nz (van _ _ hx hy)
  have ha := away 0 _ ss.2 (fun _ _ _ hy => hy)
  have hh := away h _ tt.2 (by intro x y hx hy; rw [axes,hx,hy]; ring)
  refine ⟨F,a,b,c,h,by simpa [binary] using ha,by simpa [quad,binary] using hh,?_,?_,?_,?_⟩
  · intro L; simp [F,planeChange,pushed,onPlane,val]
  · intro L; simp [F,planeChange,pushed,onPlane,val,hg]
  · rintro p ⟨x,y,z,rfl,nz,mem⟩
    refine ⟨i*x+j*y,k*x+l*y,z,by simp [F,planeChange,pushed,pack],?_,?_⟩
    · by_cases zz : z=0
      · have hxy : x ≠ 0 ∨ y ≠ 0 := by tauto
        rcases xy_ne hd hxy with hx | hy
        · exact Or.inl hx
        · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr zz)
    · simpa [qeq] using mem
  · rintro p ⟨x,y,z,rfl,nz,mem⟩
    refine ⟨i*x+j*y,k*x+l*y,g*z,by simp [F,planeChange,pushed,pack],?_,?_⟩
    · by_cases zz : z=0
      · have hxy : x ≠ 0 ∨ y ≠ 0 := by tauto
        rcases xy_ne hd hxy with hx | hy
        · exact Or.inl hx
        · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr (mul_ne_zero hg zz))
    · rw [qeq,axes] at *
      linear_combination mem

private theorem spTrans {p q r : Four} (a : samePoint p q) (b : samePoint q r) :
    samePoint p r := fun L => (a L).trans (b L)
private theorem spSym {p q : Four} (h : samePoint p q) : samePoint q p :=
  fun L => (h L).symm
private theorem spRefl (p : Four) : samePoint p p := fun _ => Iff.rfl

/-- Three-dimensional Pascal for the two plane sections of an arbitrary
quadric through the two distinguished initial vertices. Coordinates use
any basis of the common line together with the two initial vertices.
The mixed u*v coefficient of the ambient quadric drops out on both sections. -/
theorem geometric_general (A B C k l m n : ℝ) (A₂ A₃ A₄ A₅ A₆ B₂ B₃ B₄ B₅ B₆ B₇ : Four)
    (P₁ P₂ P₃ P₄ P₅ P₆ : Four)
    (smA : smoothSection A B C k l) (smB : smoothSection A B C m n)
    (as : ∀ p ∈ [A₂,A₃,A₄,A₅,A₆], conic false A B C k l p)
    (bs : ∀ p ∈ [B₂,B₃,B₄,B₅,B₆,B₇], conic true A B C m n p)
    (av : ¬samePoint A₃ ⟨0,0,1,0⟩) (axz : ¬samePoint A₂ A₆)
    (different : ¬samePoint ⟨0,0,0,1⟩ B₂ ∧ ¬samePoint B₂ B₃ ∧ ¬samePoint B₃ B₄ ∧
      ¬samePoint B₄ B₅ ∧ ¬samePoint B₅ B₆ ∧ ¬samePoint B₆ B₇)
    (distinctPlanes : ∃ X, onPlane P₁ X ∧ ¬ onPlane P₄ X)
    (e₁ : step P₁ ⟨0,0,1,0⟩ A₂ ⟨0,0,0,1⟩ B₂)
    (e₂ : step P₂ A₂ A₃ B₂ B₃) (e₃ : step P₃ A₃ A₄ B₃ B₄)
    (e₄ : step P₄ A₄ A₅ B₄ B₅) (e₅ : step P₅ A₅ A₆ B₅ B₆)
    (e₆ : step P₆ A₆ ⟨0,0,1,0⟩ B₆ B₇) :
    samePoint B₇ ⟨0,0,0,1⟩ ∧ ∃ H, proper H ∧ oppositeLines H P₁ P₂ P₃ P₄ P₅ P₆ := by
  obtain ⟨F,a,b,c,h,ha,hq,aa,bb,al,bl⟩ := normalize A B C k l m n smA smB
  have sa (p) (hp : p ∈ [A₂,A₃,A₄,A₅,A₆]) := al p (as p hp)
  have sb (p) (hp : p ∈ [B₂,B₃,B₄,B₅,B₆,B₇]) := bl p (bs p hp)
  obtain ⟨n₁,n₂,n₃,n₄,n₅,n₆⟩ := different
  obtain ⟨X,hx,hy⟩ := distinctPlanes
  obtain ⟨closure,plane⟩ := geometric a b c h (F.pt A₂) (F.pt A₃) (F.pt A₄) (F.pt A₅) (F.pt A₆)
    (F.pt B₂) (F.pt B₃) (F.pt B₄) (F.pt B₅) (F.pt B₆) (F.pt B₇)
    (F.pl P₁) (F.pl P₂) (F.pl P₃) (F.pl P₄) (F.pl P₅) (F.pl P₆) ha hq
    (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply sa <;> simp)
    (by intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> apply sb <;> simp)
    (fun e => av ((F.samePt_iff ..).mp (spTrans e (spSym aa))))
    (fun e => axz ((F.samePt_iff ..).mp e))
    ⟨fun e => n₁ ((F.samePt_iff ..).mp (spTrans bb e)),
     fun e => n₂ ((F.samePt_iff ..).mp e), fun e => n₃ ((F.samePt_iff ..).mp e),
     fun e => n₄ ((F.samePt_iff ..).mp e), fun e => n₅ ((F.samePt_iff ..).mp e),
     fun e => n₆ ((F.samePt_iff ..).mp e)⟩
    ⟨F.pt X,(F.on_iff ..).mpr hx,fun q => hy ((F.on_iff ..).mp q)⟩
    (step_rep aa (spRefl _) bb (spRefl _) (F.mapStep e₁)) (F.mapStep e₂)
    (F.mapStep e₃) (F.mapStep e₄) (F.mapStep e₅)
    (step_rep (spRefl _) aa (spRefl _) (spRefl _) (F.mapStep e₆))
  exact ⟨(F.samePt_iff ..).mp (spTrans closure (spSym bb)),F.unmapPlane plane⟩


end OMA.S_mo_304096

theorem OMA.solution : type_of% @OMA.S_mo_304096.main := by
  exact OMA.S_mo_304096.geometric_general
