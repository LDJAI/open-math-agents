import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk0 : (List.range 256).all (fun k => decide (best (0 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk1 : (List.range 256).all (fun k => decide (best (256 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk2 : (List.range 256).all (fun k => decide (best (512 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk3 : (List.range 256).all (fun k => decide (best (768 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk4 : (List.range 256).all (fun k => decide (best (1024 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk5 : (List.range 256).all (fun k => decide (best (1280 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk6 : (List.range 256).all (fun k => decide (best (1536 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk7 : (List.range 256).all (fun k => decide (best (1792 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk8 : (List.range 256).all (fun k => decide (best (2048 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk9 : (List.range 256).all (fun k => decide (best (2304 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk10 : (List.range 256).all (fun k => decide (best (2560 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk11 : (List.range 256).all (fun k => decide (best (2816 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk12 : (List.range 256).all (fun k => decide (best (3072 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk13 : (List.range 256).all (fun k => decide (best (3328 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk14 : (List.range 256).all (fun k => decide (best (3584 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk15 : (List.range 256).all (fun k => decide (best (3840 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
