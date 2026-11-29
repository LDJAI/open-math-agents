import GeneralResult
import A2Families

namespace SixSquare.Window
open Real

/-- The specialization of Schmidt's simultaneous approximation theorem used below.
The exponent in |q α - p| is -5/9; its distance from the critical exponent -1/2
permits a constant valid for every positive denominator. -/
def SchmidtPairEstimate : Prop :=
  ∀ a : ℤ, 3≤a → ¬IsSquare a → ¬IsSquare (a-1) →
    ∃ E : ℤ, 1≤E ∧ ∀ u s w : ℤ, 0<u →
    (1:ℝ) ≤ (E:ℝ)*(u:ℝ)^5*(max |√(a:ℝ)*(u:ℝ)-(s:ℝ)| |√((a:ℝ)-1)*(u:ℝ)-(w:ℝ)|)^9

private theorem root' {n : ℤ} (H : IsSquare n) : ∃ x : ℤ, 0≤x ∧ x^2=n := by
  obtain ⟨w,h⟩ := H
  exact ⟨|w|, abs_nonneg w, by rw [sq_abs,pow_two,← h]⟩

private theorem scaled_error {d u s H : ℝ} (hd : 1≤d) (hu : 0≤u) (hs : 0≤s)
    (bound : |d*u^2-s^2|≤H) : u*|√d*u-s|≤H := by
  have r1 : 1≤√d := by simpa using Real.sqrt_le_sqrt hd
  have big : u≤√d*u+s := by nlinarith only [mul_le_mul_of_nonneg_right r1 hu,hs]
  calc
    _ ≤ (√d*u+s)*|√d*u-s| := mul_le_mul_of_nonneg_right big (abs_nonneg _)
    _ = |d*u^2-s^2| := by
      have n : 0≤√d*u+s := by positivity
      rw [← abs_of_nonneg n, ← abs_mul]
      congr 1
      nlinarith only [congrArg (fun z : ℝ => z*u^2) (Real.sq_sqrt (by linarith : 0≤d))]
    _ ≤ _ := bound

theorem fourth_bound {a : ℤ} (ha : 3≤a) (schmidt : SchmidtPairEstimate) : FourthBound a := by
  have ap : 0<a := by omega
  by_cases sq : IsSquare a ∨ IsSquare (a-1)
  · refine ⟨a^5,by nlinarith only [pow_le_pow_left₀ (by decide : (0:ℤ)≤3) ha 5],?_⟩
    intro b c s hab hbc H s0 hs
    obtain ⟨_,_,h3,u,_,w⟩ := H
    have old := upper_of_square_coefficient ha (by omega : 2≤b) u
      (show IsSquare (a*c-1) by simpa [mul_comm] using h3)
      (show IsSquare ((a-1)*c+b-a) by convert w using 1; ring) sq
    have D : s^2 ≤ a^4*b^2 := by
      have b0 : 0≤b-1 := by omega
      have g := pow_le_pow_left₀ b0 (show b-1≤b by omega) 2
      nlinarith only [mul_lt_mul_of_pos_left old ap, mul_le_mul_of_nonneg_left g (pow_nonneg ap.le 4),
        hs, mul_nonneg (show 0≤c by omega) ap.le]
    -- The elementary coefficient bound gives s^4 ≤ a^8 b^4.  Since b>a, absorb a^3 into b^5.
    have D2 := pow_le_pow_left₀ (sq_nonneg s) D 2
    have ab3 := pow_le_pow_left₀ ap.le hab.le 3
    have bb := pow_le_pow_right₀ (show 1≤b by omega) (by decide : 3≤5)
    nlinarith only [D2,mul_le_mul_of_nonneg_right (ab3.trans bb) (show 0≤a^5*b^4 by positivity)]
  push Not at sq
  obtain ⟨E,ep,lower⟩ := schmidt a ha sq.1 sq.2
  let D := a^2*E*(a^2)^9
  have Dp : 1≤D := by
    change 1≤a^2*E*(a^2)^9
    have a2 : 1≤a^2 := by nlinarith only [sq_nonneg (a-2),ha]
    have aq : 1≤(a^2)^9 := by simpa only [one_pow] using (pow_le_pow_left₀ (by decide : (0:ℤ)≤1) a2 9)
    have p := mul_le_mul a2 ep (by decide : (0:ℤ)≤1) (sq_nonneg a)
    have p' : 1≤a^2*E := by linarith only [p]
    simpa using mul_le_mul p' aq (by decide : (0:ℤ)≤1) (by positivity : 0≤a^2*E)
  refine ⟨D,Dp,?_⟩
  intro b c s hab hbc H s0 hs
  obtain ⟨u,u0,eqU⟩ := root' H.2.2.2.1
  obtain ⟨w,w0,eqW⟩ := root' H.2.2.2.2.2
  have ab : 0≤a*b-a-b := by nlinarith only [mul_nonneg (by omega : 0≤a-2) (by omega : 0≤b-2),hab,ha]
  have up : 0<u := by
    by_contra! z
    have eq : u=0 := by omega
    rw [eq] at eqU
    omega
  have e1 : |a*u^2-s^2|≤ a^2*b := by
    rw [eqU,hs]
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_nonneg ap.le ab,mul_nonneg (sq_nonneg a) (by omega : 0≤b)]
    · nlinarith only [sq_nonneg a, mul_nonneg ap.le (by omega : 0≤b),ha,hab]
  have e2 : |(a-1)*u^2-w^2|≤ a^2*b := by
    rw [eqU,eqW]
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_nonneg (mul_nonneg ap.le (by omega : 0≤a-2)) (by omega : 0≤b-1),
        mul_nonneg (sq_nonneg a) (by omega : 0≤b)]
    · nlinarith only [sq_nonneg a,mul_nonneg ap.le (by omega : 0≤b-1)]
  have ar : (3:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have o1 := scaled_error (d:=(a:ℝ)) (u:=(u:ℝ)) (s:=(s:ℝ)) (H:=((a:ℝ)^2*(b:ℝ)))
    (by linarith) (by exact_mod_cast u0) (by exact_mod_cast s0) (by exact_mod_cast e1)
  have o2 := scaled_error (d:=(a:ℝ)-1) (u:=(u:ℝ)) (s:=(w:ℝ)) (H:=((a:ℝ)^2*(b:ℝ)))
    (by linarith) (by exact_mod_cast u0) (by exact_mod_cast w0) (by exact_mod_cast e2)
  let m := max |√(a:ℝ)*(u:ℝ)-(s:ℝ)| |√((a:ℝ)-1)*(u:ℝ)-(w:ℝ)|
  have mp : 0≤m := (abs_nonneg _).trans (le_max_left _ _)
  have ur : 0≤(u:ℝ) := by exact_mod_cast u0
  have er : 0≤(E:ℝ) := by exact_mod_cast (show 0≤E by omega)
  have mupper : (u:ℝ)*m ≤ (a:ℝ)^2*b := by
    dsimp [m]; rcases max_cases |√(a:ℝ)*(u:ℝ)-(s:ℝ)| |√((a:ℝ)-1)*(u:ℝ)-(w:ℝ)| with h|h
    · rw [h.1]; exact o1
    · rw [h.1]; exact o2
  have low := lower u s w up
  change 1≤(E:ℝ)*(u:ℝ)^5*m^9 at low
  have gu : u^4≤E*(a^2*b)^9 := by
    have g' : (u:ℝ)^4≤(E:ℝ)*((a:ℝ)^2*b)^9 := by
      nlinarith only [mul_le_mul_of_nonneg_right low (pow_nonneg ur 4),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ur mp) mupper 9) er]
    exact_mod_cast g'
  have sqs : s^2≤a*u^2 := by rw [eqU,hs]; nlinarith only [mul_nonneg ap.le ab]
  have one := pow_le_pow_left₀ (sq_nonneg s) sqs 2
  dsimp [D]
  nlinarith only [one,mul_le_mul_of_nonneg_left gu (sq_nonneg a)]

/-- With the cited estimates as explicit premises, counterexamples for any
prescribed least entry are confined to a finite box. -/
theorem fixed_first_finite (F : A2.FujitaEstimate) (R : A2.RickertEstimate)
    (S : SchmidtPairEstimate) {a : ℤ} (ha : 2≤a) :
    ∃ M : ℤ, ∀ b c : ℤ, a<b → b<c → Six a b c → ¬ Three a b c → b≤M ∧ c≤M := by
  by_cases h : a=2
  · exact ⟨0,fun _ _ hab hbc H n => (n (A2.up_to_twelve F R ha (by omega) hab hbc H)).elim⟩
  exact finite_box_of_fourth_bound ha (fourth_bound (by omega) S)

end SixSquare.Window
