import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk32 : (List.range 256).all (fun k => decide (best (8192 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk33 : (List.range 256).all (fun k => decide (best (8448 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk34 : (List.range 256).all (fun k => decide (best (8704 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk35 : (List.range 256).all (fun k => decide (best (8960 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk36 : (List.range 256).all (fun k => decide (best (9216 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk37 : (List.range 256).all (fun k => decide (best (9472 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk38 : (List.range 256).all (fun k => decide (best (9728 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk39 : (List.range 256).all (fun k => decide (best (9984 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk40 : (List.range 256).all (fun k => decide (best (10240 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk41 : (List.range 256).all (fun k => decide (best (10496 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk42 : (List.range 256).all (fun k => decide (best (10752 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk43 : (List.range 256).all (fun k => decide (best (11008 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk44 : (List.range 256).all (fun k => decide (best (11264 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk45 : (List.range 256).all (fun k => decide (best (11520 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk46 : (List.range 256).all (fun k => decide (best (11776 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk47 : (List.range 256).all (fun k => decide (best (12032 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
