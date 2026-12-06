import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk128 : (List.range 256).all (fun k => decide (best (32768 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk129 : (List.range 256).all (fun k => decide (best (33024 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk130 : (List.range 256).all (fun k => decide (best (33280 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk131 : (List.range 256).all (fun k => decide (best (33536 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk132 : (List.range 256).all (fun k => decide (best (33792 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk133 : (List.range 256).all (fun k => decide (best (34048 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk134 : (List.range 256).all (fun k => decide (best (34304 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk135 : (List.range 256).all (fun k => decide (best (34560 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk136 : (List.range 256).all (fun k => decide (best (34816 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk137 : (List.range 256).all (fun k => decide (best (35072 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk138 : (List.range 256).all (fun k => decide (best (35328 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk139 : (List.range 256).all (fun k => decide (best (35584 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk140 : (List.range 256).all (fun k => decide (best (35840 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk141 : (List.range 256).all (fun k => decide (best (36096 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk142 : (List.range 256).all (fun k => decide (best (36352 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk143 : (List.range 256).all (fun k => decide (best (36608 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
