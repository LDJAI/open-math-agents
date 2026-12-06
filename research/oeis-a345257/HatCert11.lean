import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk176 : (List.range 256).all (fun k => decide (best (45056 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk177 : (List.range 256).all (fun k => decide (best (45312 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk178 : (List.range 256).all (fun k => decide (best (45568 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk179 : (List.range 256).all (fun k => decide (best (45824 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk180 : (List.range 256).all (fun k => decide (best (46080 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk181 : (List.range 256).all (fun k => decide (best (46336 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk182 : (List.range 256).all (fun k => decide (best (46592 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk183 : (List.range 256).all (fun k => decide (best (46848 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk184 : (List.range 256).all (fun k => decide (best (47104 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk185 : (List.range 256).all (fun k => decide (best (47360 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk186 : (List.range 256).all (fun k => decide (best (47616 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk187 : (List.range 256).all (fun k => decide (best (47872 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk188 : (List.range 256).all (fun k => decide (best (48128 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk189 : (List.range 256).all (fun k => decide (best (48384 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk190 : (List.range 256).all (fun k => decide (best (48640 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk191 : (List.range 256).all (fun k => decide (best (48896 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
