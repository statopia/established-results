import Mathlib
example {r : ℕ} (x y : Fin r → ℝ) :
    (EuclideanSpace.equiv (Fin r) ℝ).symm x + (EuclideanSpace.equiv (Fin r) ℝ).symm y =
      (EuclideanSpace.equiv (Fin r) ℝ).symm (x + y) := by
  apply WithLp.ofLp_injective (p := 2)
  ext i
  simp
