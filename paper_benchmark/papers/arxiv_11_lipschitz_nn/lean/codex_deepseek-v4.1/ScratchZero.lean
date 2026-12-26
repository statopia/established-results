import ScannerScalar
import ScanCore
open LipschitzNN Scan
#check fullScan
#check Scan.fullScan (m := 0) (lev := (fun i : Fin 1 => 2)) (e := (fun a a0 => 0)) (A := 1)
#check Scan.fullScan_depth
#check Scan.fullScan_width_le
#check crossDetailNet
#check crossDetailNet_eval_of_ge_two
#check scanFactorProd_current
#check scanReadoutVal_strict
