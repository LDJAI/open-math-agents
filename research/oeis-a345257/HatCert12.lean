import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk192 : (List.range 256).all (fun k => decide (best (49152 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk193 : (List.range 256).all (fun k => decide (best (49408 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk194 : (List.range 256).all (fun k => decide (best (49664 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk195 : (List.range 256).all (fun k => decide (best (49920 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk196 : (List.range 256).all (fun k => decide (best (50176 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk197 : (List.range 256).all (fun k => decide (best (50432 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk198 : (List.range 256).all (fun k => decide (best (50688 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk199 : (List.range 256).all (fun k => decide (best (50944 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk200 : (List.range 256).all (fun k => decide (best (51200 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk201 : (List.range 256).all (fun k => decide (best (51456 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk202 : (List.range 256).all (fun k => decide (best (51712 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk203 : (List.range 256).all (fun k => decide (best (51968 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk204 : (List.range 256).all (fun k => decide (best (52224 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk205 : (List.range 256).all (fun k => decide (best (52480 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk206 : (List.range 256).all (fun k => decide (best (52736 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk207 : (List.range 256).all (fun k => decide (best (52992 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
