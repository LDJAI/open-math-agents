import BlockGame

namespace HatBlocks
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk144 : (List.range 256).all (fun k => decide (best (36864 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk145 : (List.range 256).all (fun k => decide (best (37120 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk146 : (List.range 256).all (fun k => decide (best (37376 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk147 : (List.range 256).all (fun k => decide (best (37632 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk148 : (List.range 256).all (fun k => decide (best (37888 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk149 : (List.range 256).all (fun k => decide (best (38144 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk150 : (List.range 256).all (fun k => decide (best (38400 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk151 : (List.range 256).all (fun k => decide (best (38656 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk152 : (List.range 256).all (fun k => decide (best (38912 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk153 : (List.range 256).all (fun k => decide (best (39168 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk154 : (List.range 256).all (fun k => decide (best (39424 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk155 : (List.range 256).all (fun k => decide (best (39680 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk156 : (List.range 256).all (fun k => decide (best (39936 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk157 : (List.range 256).all (fun k => decide (best (40192 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk158 : (List.range 256).all (fun k => decide (best (40448 + k) ≤ 448)) = true := by
  decide +kernel

theorem chunk159 : (List.range 256).all (fun k => decide (best (40704 + k) ≤ 448)) = true := by
  decide +kernel

end HatBlocks
