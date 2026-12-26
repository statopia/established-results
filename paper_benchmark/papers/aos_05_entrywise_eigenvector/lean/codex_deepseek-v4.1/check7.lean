import Mathlib
open Matrix
#synth MeasurableSpace (Fin 2 → Fin 3 → ℝ)
#synth MeasurableSpace (EuclideanSpace ℝ (Fin 3))
example : MeasurableSpace (Matrix (Fin 2) (Fin 3) ℝ) := inferInstanceAs (MeasurableSpace (Fin 2 → Fin 3 → ℝ))
#check MeasurableSpace.pi
#check measurable_pi_iff
