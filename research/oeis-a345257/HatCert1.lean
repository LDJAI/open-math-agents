import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk16 : (List.range 256).all (fun k => decide (best (4096 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk17 : (List.range 256).all (fun k => decide (best (4352 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk18 : (List.range 256).all (fun k => decide (best (4608 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk19 : (List.range 256).all (fun k => decide (best (4864 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk20 : (List.range 256).all (fun k => decide (best (5120 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk21 : (List.range 256).all (fun k => decide (best (5376 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk22 : (List.range 256).all (fun k => decide (best (5632 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk23 : (List.range 256).all (fun k => decide (best (5888 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk24 : (List.range 256).all (fun k => decide (best (6144 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk25 : (List.range 256).all (fun k => decide (best (6400 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk26 : (List.range 256).all (fun k => decide (best (6656 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk27 : (List.range 256).all (fun k => decide (best (6912 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk28 : (List.range 256).all (fun k => decide (best (7168 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk29 : (List.range 256).all (fun k => decide (best (7424 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk30 : (List.range 256).all (fun k => decide (best (7680 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk31 : (List.range 256).all (fun k => decide (best (7936 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
