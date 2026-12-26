import Mathlib
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable def rowNorm {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (M i)‖

#check Finset.univ_nonempty
#check Finset.univ_nonempty_iff
#check Finset.sup'_le
#check Finset.le_sup'
#check Finset.sup'_mem
#check Finset.sup'_eq_biSup
#check Finset.sup'_le_iff
