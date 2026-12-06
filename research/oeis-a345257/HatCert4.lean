import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk64 : (List.range 256).all (fun k => decide (best (16384 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk65 : (List.range 256).all (fun k => decide (best (16640 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk66 : (List.range 256).all (fun k => decide (best (16896 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk67 : (List.range 256).all (fun k => decide (best (17152 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk68 : (List.range 256).all (fun k => decide (best (17408 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk69 : (List.range 256).all (fun k => decide (best (17664 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk70 : (List.range 256).all (fun k => decide (best (17920 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk71 : (List.range 256).all (fun k => decide (best (18176 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk72 : (List.range 256).all (fun k => decide (best (18432 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk73 : (List.range 256).all (fun k => decide (best (18688 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk74 : (List.range 256).all (fun k => decide (best (18944 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk75 : (List.range 256).all (fun k => decide (best (19200 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk76 : (List.range 256).all (fun k => decide (best (19456 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk77 : (List.range 256).all (fun k => decide (best (19712 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk78 : (List.range 256).all (fun k => decide (best (19968 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk79 : (List.range 256).all (fun k => decide (best (20224 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
