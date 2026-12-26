import Mathlib
#check WithLp.ofLp_injective
#check WithLp.toLp_inj
#check WithLp.ofLp_toLp
#check WithLp.equiv
#check EuclideanSpace.equiv
#check EuclideanSpace.ext
example {r : ℕ} (x y : EuclideanSpace ℝ (Fin r)) (h : x.ofLp = y.ofLp) : x = y := by
  exact WithLp.ofLp_injective h
