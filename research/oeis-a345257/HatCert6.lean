import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk96 : (List.range 256).all (fun k => decide (best (24576 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk97 : (List.range 256).all (fun k => decide (best (24832 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk98 : (List.range 256).all (fun k => decide (best (25088 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk99 : (List.range 256).all (fun k => decide (best (25344 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk100 : (List.range 256).all (fun k => decide (best (25600 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk101 : (List.range 256).all (fun k => decide (best (25856 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk102 : (List.range 256).all (fun k => decide (best (26112 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk103 : (List.range 256).all (fun k => decide (best (26368 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk104 : (List.range 256).all (fun k => decide (best (26624 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk105 : (List.range 256).all (fun k => decide (best (26880 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk106 : (List.range 256).all (fun k => decide (best (27136 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk107 : (List.range 256).all (fun k => decide (best (27392 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk108 : (List.range 256).all (fun k => decide (best (27648 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk109 : (List.range 256).all (fun k => decide (best (27904 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk110 : (List.range 256).all (fun k => decide (best (28160 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk111 : (List.range 256).all (fun k => decide (best (28416 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
