import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk224 : (List.range 256).all (fun k => decide (best (57344 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk225 : (List.range 256).all (fun k => decide (best (57600 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk226 : (List.range 256).all (fun k => decide (best (57856 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk227 : (List.range 256).all (fun k => decide (best (58112 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk228 : (List.range 256).all (fun k => decide (best (58368 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk229 : (List.range 256).all (fun k => decide (best (58624 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk230 : (List.range 256).all (fun k => decide (best (58880 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk231 : (List.range 256).all (fun k => decide (best (59136 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk232 : (List.range 256).all (fun k => decide (best (59392 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk233 : (List.range 256).all (fun k => decide (best (59648 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk234 : (List.range 256).all (fun k => decide (best (59904 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk235 : (List.range 256).all (fun k => decide (best (60160 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk236 : (List.range 256).all (fun k => decide (best (60416 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk237 : (List.range 256).all (fun k => decide (best (60672 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk238 : (List.range 256).all (fun k => decide (best (60928 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk239 : (List.range 256).all (fun k => decide (best (61184 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
