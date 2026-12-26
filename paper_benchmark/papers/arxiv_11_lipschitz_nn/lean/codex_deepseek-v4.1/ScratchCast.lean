import ScannerLiftSSNP2

open LipschitzNN Scan

example {S : Type} [Fintype S] (A B : SigBlock S) (h : A = B) (C : BoundedSig A) :
    (h ▸ C).bound = C.bound := by
  exact BoundedSig.bound_cast h C

example {S : Type} [Fintype S] (A B : SigBlock S) (h : A = B) (C : BoundedSig A) :
    (h ▸ C).bound = C.bound := by
  simp only [BoundedSig.bound_cast]
