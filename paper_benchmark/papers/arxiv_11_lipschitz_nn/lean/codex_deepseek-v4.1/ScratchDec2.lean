import ScannerLiftNet
open LipschitzNN.Scan
#synth DecidableEq (CrossIdx 3)
#synth DecidableEq (Fin 2 ⊕ CrossIdx 3)
#check (inferInstance : DecidableEq (Fin 2 ⊕ CrossIdx 3))
