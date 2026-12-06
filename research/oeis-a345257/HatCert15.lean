import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk240 : (List.range 256).all (fun k => decide (best (61440 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk241 : (List.range 256).all (fun k => decide (best (61696 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk242 : (List.range 256).all (fun k => decide (best (61952 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk243 : (List.range 256).all (fun k => decide (best (62208 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk244 : (List.range 256).all (fun k => decide (best (62464 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk245 : (List.range 256).all (fun k => decide (best (62720 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk246 : (List.range 256).all (fun k => decide (best (62976 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk247 : (List.range 256).all (fun k => decide (best (63232 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk248 : (List.range 256).all (fun k => decide (best (63488 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk249 : (List.range 256).all (fun k => decide (best (63744 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk250 : (List.range 256).all (fun k => decide (best (64000 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk251 : (List.range 256).all (fun k => decide (best (64256 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk252 : (List.range 256).all (fun k => decide (best (64512 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk253 : (List.range 256).all (fun k => decide (best (64768 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk254 : (List.range 256).all (fun k => decide (best (65024 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk255 : (List.range 256).all (fun k => decide (best (65280 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
