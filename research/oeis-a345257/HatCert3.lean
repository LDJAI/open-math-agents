import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk48 : (List.range 256).all (fun k => decide (best (12288 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk49 : (List.range 256).all (fun k => decide (best (12544 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk50 : (List.range 256).all (fun k => decide (best (12800 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk51 : (List.range 256).all (fun k => decide (best (13056 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk52 : (List.range 256).all (fun k => decide (best (13312 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk53 : (List.range 256).all (fun k => decide (best (13568 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk54 : (List.range 256).all (fun k => decide (best (13824 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk55 : (List.range 256).all (fun k => decide (best (14080 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk56 : (List.range 256).all (fun k => decide (best (14336 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk57 : (List.range 256).all (fun k => decide (best (14592 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk58 : (List.range 256).all (fun k => decide (best (14848 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk59 : (List.range 256).all (fun k => decide (best (15104 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk60 : (List.range 256).all (fun k => decide (best (15360 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk61 : (List.range 256).all (fun k => decide (best (15616 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk62 : (List.range 256).all (fun k => decide (best (15872 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk63 : (List.range 256).all (fun k => decide (best (16128 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
