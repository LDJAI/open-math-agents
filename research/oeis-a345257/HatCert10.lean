import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk160 : (List.range 256).all (fun k => decide (best (40960 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk161 : (List.range 256).all (fun k => decide (best (41216 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk162 : (List.range 256).all (fun k => decide (best (41472 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk163 : (List.range 256).all (fun k => decide (best (41728 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk164 : (List.range 256).all (fun k => decide (best (41984 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk165 : (List.range 256).all (fun k => decide (best (42240 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk166 : (List.range 256).all (fun k => decide (best (42496 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk167 : (List.range 256).all (fun k => decide (best (42752 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk168 : (List.range 256).all (fun k => decide (best (43008 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk169 : (List.range 256).all (fun k => decide (best (43264 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk170 : (List.range 256).all (fun k => decide (best (43520 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk171 : (List.range 256).all (fun k => decide (best (43776 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk172 : (List.range 256).all (fun k => decide (best (44032 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk173 : (List.range 256).all (fun k => decide (best (44288 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk174 : (List.range 256).all (fun k => decide (best (44544 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk175 : (List.range 256).all (fun k => decide (best (44800 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
