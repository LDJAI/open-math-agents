import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk208 : (List.range 256).all (fun k => decide (best (53248 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk209 : (List.range 256).all (fun k => decide (best (53504 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk210 : (List.range 256).all (fun k => decide (best (53760 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk211 : (List.range 256).all (fun k => decide (best (54016 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk212 : (List.range 256).all (fun k => decide (best (54272 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk213 : (List.range 256).all (fun k => decide (best (54528 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk214 : (List.range 256).all (fun k => decide (best (54784 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk215 : (List.range 256).all (fun k => decide (best (55040 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk216 : (List.range 256).all (fun k => decide (best (55296 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk217 : (List.range 256).all (fun k => decide (best (55552 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk218 : (List.range 256).all (fun k => decide (best (55808 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk219 : (List.range 256).all (fun k => decide (best (56064 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk220 : (List.range 256).all (fun k => decide (best (56320 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk221 : (List.range 256).all (fun k => decide (best (56576 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk222 : (List.range 256).all (fun k => decide (best (56832 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk223 : (List.range 256).all (fun k => decide (best (57088 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
