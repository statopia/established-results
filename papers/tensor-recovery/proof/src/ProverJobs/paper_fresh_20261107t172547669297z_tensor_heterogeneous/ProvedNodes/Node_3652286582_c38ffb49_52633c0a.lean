import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_3652286582_c38ffb49 : ∀ (m n r : ℕ)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ)
    (hUorth : Matrix.transpose U * U = 1)
    (hVorth : Matrix.transpose V * V = 1)
    (hUtW : Matrix.transpose U * W = 0)
    (hWV : W * V = 0)
    (hWop : Statlib.HighDim.MatrixAnalysis.opNorm W ≤ 1),
    Statlib.HighDim.MatrixAnalysis.opNorm (U * Matrix.transpose V + W) ≤ 1 := by
  /- @proof-region region.target-node.session.4ef1d52f7a24d7e7 begin -/
  intro m n r U V W hU hV hUW hWV hWop
  have hinnerR : ∀ a b : ℝ, inner ℝ a b = b * a := fun a b => by simp
  have inner_transpose : ∀ {k l : ℕ} (Q : Matrix (Fin k) (Fin l) ℝ)
      (z : EuclideanSpace ℝ (Fin l)) (w : EuclideanSpace ℝ (Fin k)),
      inner ℝ ((Matrix.toEuclideanLin Q) z) w
        = inner ℝ z ((Matrix.toEuclideanLin (Matrix.transpose Q)) w) := by
    intro k l Q z w
    simp only [PiLp.inner_apply, Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, hinnerR, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have one_apply : ∀ {k : ℕ} (v : EuclideanSpace ℝ (Fin k)),
      (Matrix.toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℝ)) v = v := by
    intro k v
    rw [Matrix.toEuclideanLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have nms : ∀ {k : ℕ} (v : EuclideanSpace ℝ (Fin k)), ‖v‖ * ‖v‖ = inner ℝ v v := by
    intro k v
    rw [← pow_two, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.norm_eq_abs, sq_abs, pow_two, hinnerR]
  rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  change ‖(Matrix.toEuclideanLin (U * Matrix.transpose V + W)) x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  set y := (Matrix.toEuclideanLin (Matrix.transpose V)) x with hy
  set p := (Matrix.toEuclideanLin V) y with hp
  set a := (Matrix.toEuclideanLin U) y with ha
  set b := (Matrix.toEuclideanLin W) x with hb
  set d := x - p with hd
  have hMx : (Matrix.toEuclideanLin (U * Matrix.transpose V + W)) x = a + b := by
    rw [map_add, LinearMap.add_apply,
      Statlib.HighDim.MatrixAnalysis.toEuclideanLin_mul, LinearMap.comp_apply,
      ← hy, ← ha, ← hb]
  have horth : inner ℝ a b = 0 := by
    rw [ha, hb,
      inner_transpose (Q := U) (z := y) (w := (Matrix.toEuclideanLin W) x)]
    rw [← LinearMap.comp_apply, ← Statlib.HighDim.MatrixAnalysis.toEuclideanLin_mul, hUW,
      map_zero, LinearMap.zero_apply, inner_zero_right]
  have hUinner : inner ℝ ((Matrix.toEuclideanLin U) y) ((Matrix.toEuclideanLin U) y)
      = inner ℝ y y := by
    rw [inner_transpose (Q := U) (z := y) (w := (Matrix.toEuclideanLin U) y)]
    rw [← LinearMap.comp_apply, ← Statlib.HighDim.MatrixAnalysis.toEuclideanLin_mul, hU,
      one_apply]
  have hVinner : inner ℝ ((Matrix.toEuclideanLin V) y) ((Matrix.toEuclideanLin V) y)
      = inner ℝ y y := by
    rw [inner_transpose (Q := V) (z := y) (w := (Matrix.toEuclideanLin V) y)]
    rw [← LinearMap.comp_apply, ← Statlib.HighDim.MatrixAnalysis.toEuclideanLin_mul, hV,
      one_apply]
  have hVx : inner ℝ ((Matrix.toEuclideanLin V) y) x = inner ℝ y y := by
    rw [inner_transpose (Q := V) (z := y) (w := x), ← hy]
  have hWp : (Matrix.toEuclideanLin W) ((Matrix.toEuclideanLin V) y) = 0 := by
    rw [← LinearMap.comp_apply, ← Statlib.HighDim.MatrixAnalysis.toEuclideanLin_mul, hWV,
      map_zero, LinearMap.zero_apply]
  have hUnorm : ‖a‖ * ‖a‖ = ‖y‖ * ‖y‖ := by
    have hv : ‖a‖ * ‖a‖ = inner ℝ a a := nms a
    rw [hv, ha, hUinner, ← nms y]
  have hVnorm : ‖p‖ * ‖p‖ = ‖y‖ * ‖y‖ := by
    have hv : ‖p‖ * ‖p‖ = inner ℝ p p := nms p
    rw [hv, hp, hVinner, ← nms y]
  have hb_eq : b = (Matrix.toEuclideanLin W) d := by
    rw [hd, hp, hb, map_sub, hWp, sub_zero]
  have hproj : inner ℝ p d = 0 := by
    have h1 : inner ℝ p x = inner ℝ y y := by rw [hp, hVx]
    have h2 : inner ℝ p p = inner ℝ y y := by rw [hp, hVinner]
    rw [hd, inner_sub_right, h1, h2, sub_self]
  have hbb : ‖b‖ * ‖b‖ ≤ ‖d‖ * ‖d‖ := by
    have h1 : ‖b‖ ≤ ‖d‖ := by
      rw [hb_eq]
      refine le_trans (Statlib.HighDim.MatrixAnalysis.opNorm_vec_le W d) ?_
      calc Statlib.HighDim.MatrixAnalysis.opNorm W * ‖d‖ ≤ 1 * ‖d‖ :=
            mul_le_mul_of_nonneg_right hWop (norm_nonneg d)
        _ = ‖d‖ := one_mul ‖d‖
    calc ‖b‖ * ‖b‖ ≤ ‖d‖ * ‖b‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg b)
      _ ≤ ‖d‖ * ‖d‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg d)
  have hpyth : ‖a + b‖ * ‖a + b‖ = ‖a‖ * ‖a‖ + ‖b‖ * ‖b‖ :=
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) a b horth
  have hd_pyth : ‖x‖ * ‖x‖ = ‖p‖ * ‖p‖ + ‖d‖ * ‖d‖ := by
    have hpd : p + d = x := by rw [hd, add_comm, sub_add_cancel]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) p d hproj
    rw [hpd] at h
    exact h
  have hfin : ‖a + b‖ * ‖a + b‖ ≤ ‖x‖ * ‖x‖ := by
    rw [hpyth, hd_pyth]
    linarith [hUnorm, hVnorm, hbb]
  rw [hMx]
  have hfinal := Real.sqrt_le_sqrt hfin
  rwa [Real.sqrt_mul_self (norm_nonneg (a + b)), Real.sqrt_mul_self (norm_nonneg x)] at hfinal
  /- @proof-region region.target-node.session.4ef1d52f7a24d7e7 end -/

end Statlib.Imported
