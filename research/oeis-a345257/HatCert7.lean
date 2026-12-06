import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk112 : (List.range 256).all (fun k => decide (best (28672 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk113 : (List.range 256).all (fun k => decide (best (28928 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk114 : (List.range 256).all (fun k => decide (best (29184 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk115 : (List.range 256).all (fun k => decide (best (29440 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk116 : (List.range 256).all (fun k => decide (best (29696 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk117 : (List.range 256).all (fun k => decide (best (29952 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk118 : (List.range 256).all (fun k => decide (best (30208 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk119 : (List.range 256).all (fun k => decide (best (30464 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk120 : (List.range 256).all (fun k => decide (best (30720 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk121 : (List.range 256).all (fun k => decide (best (30976 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk122 : (List.range 256).all (fun k => decide (best (31232 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk123 : (List.range 256).all (fun k => decide (best (31488 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk124 : (List.range 256).all (fun k => decide (best (31744 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk125 : (List.range 256).all (fun k => decide (best (32000 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk126 : (List.range 256).all (fun k => decide (best (32256 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk127 : (List.range 256).all (fun k => decide (best (32512 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
