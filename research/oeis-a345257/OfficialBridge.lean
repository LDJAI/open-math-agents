import AdaptiveGame
import MeasurableStrategy

open OMA.S_oeis_a345257

open scoped Classical

namespace HatBlocks

/-- The local rule in the finite model uses exactly the selector in the LTS file. -/
theorem local_rule_agrees (word : Nat) (h : word < 8) :
    action tiefRule word =
      (if word = 0 ∨ word = 7 then 3 else positionInBlock word) := by
  interval_cases word <;> decide

theorem blockCode_lt (h : Hats) (b : Nat) : blockCode h b < 8 := by
  unfold blockCode
  split <;> split <;> split <;> decide

theorem official_block_action (h : Hats) (b : Nat) :
    action tiefRule (blockCode h b) =
      (if mixedBlock h b then positionInBlock (blockCode h b) else 3) := by
  classical
  rw [local_rule_agrees _ (blockCode_lt _ _)]
  unfold mixedBlock
  by_cases h0 : blockCode h b = 0 <;> by_cases h7 : blockCode h b = 7 <;> simp [h0,h7]

end HatBlocks
#print axioms HatBlocks.official_block_action
