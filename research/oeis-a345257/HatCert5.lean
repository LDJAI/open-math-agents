import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk80 : (List.range 256).all (fun k => decide (best (20480 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk81 : (List.range 256).all (fun k => decide (best (20736 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk82 : (List.range 256).all (fun k => decide (best (20992 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk83 : (List.range 256).all (fun k => decide (best (21248 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk84 : (List.range 256).all (fun k => decide (best (21504 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk85 : (List.range 256).all (fun k => decide (best (21760 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk86 : (List.range 256).all (fun k => decide (best (22016 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk87 : (List.range 256).all (fun k => decide (best (22272 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk88 : (List.range 256).all (fun k => decide (best (22528 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk89 : (List.range 256).all (fun k => decide (best (22784 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk90 : (List.range 256).all (fun k => decide (best (23040 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk91 : (List.range 256).all (fun k => decide (best (23296 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk92 : (List.range 256).all (fun k => decide (best (23552 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk93 : (List.range 256).all (fun k => decide (best (23808 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk94 : (List.range 256).all (fun k => decide (best (24064 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk95 : (List.range 256).all (fun k => decide (best (24320 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
