import ScannerLiftNet
open LipschitzNN LipschitzNN.Scan
set_option pp.all true
#check (fun {q m : ℕ} (B : SigBlock (CrossIdx m)) =>
  IActNet.sumMap (P := Fin q) B.block.hidden)
#check (fun {q m : ℕ} (B : SigBlock (CrossIdx m)) =>
  (liftedScanIAct (m := m) (q := q) B))
