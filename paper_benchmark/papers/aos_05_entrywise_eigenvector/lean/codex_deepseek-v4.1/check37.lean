import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix MeasureTheory

#synth TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ)
#synth OpensMeasurableSpace (Matrix (Fin 3) (Fin 3) ℝ)
#synth OpensMeasurableSpace (Fin 3 → Fin 3 → ℝ)
#synth MeasurableSpace (Fin 3 → Fin 3 → ℝ)

set_option pp.all true in
#check (inferInstance : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ))
