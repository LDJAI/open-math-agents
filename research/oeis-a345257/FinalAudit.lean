import TripleBound
import AdaptiveGame
import MeasurableStrategy

namespace HatBlocks

theorem triple_adaptive_upper (p q : Policy) (n : Nat) (h : History) :
    value p q n h ≤ 7/20 :=
  adaptive_upper_of_certificate triple_score p q n h

theorem triple_limit_upper (p q : Policy) (h : History) (v : ℝ)
    (hv : Filter.Tendsto (fun n => (value p q n h : ℝ)) Filter.atTop (nhds v)) :
    v ≤ 7/20 := by
  apply le_of_tendsto' hv
  intro n
  calc
    (value p q n h : ℝ) ≤ ((7/20 : ℚ) : ℝ) := Rat.cast_le.mpr (triple_adaptive_upper p q n h)
    _ = 7/20 := by norm_num

theorem tief_value_limit (h : History) :
    Filter.Tendsto (fun n => (value (fun _ => tiefRule) (fun _ => tiefRule) n h : ℝ))
      Filter.atTop (nhds (7/20)) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1/16 by norm_num) (show (1 : ℝ)/16 < 1 by norm_num)
  have ht := (tendsto_const_nhds (x := (7/20 : ℝ))).sub
    ((tendsto_const_nhds (x := (1/10 : ℝ))).mul hp)
  simpa [tief_horizon] using ht

end HatBlocks

#print axioms HatBlocks.measurable_tiefenbruck
#print axioms HatBlocks.triple_adaptive_upper
#print axioms HatBlocks.triple_limit_upper
#print axioms HatBlocks.tief_value_limit
