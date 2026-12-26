import Statlib.StatFoundation.Convergence.AnalysisTools.GaussianSteinGeneral
import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem logistic_gaussian_derivatives_b3e416ed : ∀ {ΩG : Type*} [MeasurableSpace ΩG] (Q : Measure ΩG) [IsProbabilityMeasure Q]
    (p r : ℕ) (R : Matrix (Fin (p + p)) (Fin r) ℝ)
    (G : ΩG → Fin r → ℝ) (ell t : ℝ)
    (hp : 0 < p) (hr : 0 < r)
    (hrows : ∀ j : Fin (p + p), (∑ a : Fin r, (R j a) ^ (2 : ℕ)) = 1)
    (hell : 0 < ell) (ht0 : 0 < t)
    (hG : Measurable G) (hGaussian : IsGaussian (Measure.map G Q))
    (hMean : (∫ g : ΩG, G g ∂Q) = 0)
    (hCov : ∀ a b : Fin r,
      covariance (fun g : ΩG => G g a) (fun g : ΩG => G g b) Q =
        (1 : Matrix (Fin r) (Fin r) ℝ) a b),
    let J := Fin (p + p)
    let Omega : Matrix J J ℝ := R * R.transpose
    let B : ΩG → J → ℝ := fun g => Real.sqrt t • R.mulVec (G g)
    let e : J → J → ℝ := fun j => Pi.single j (1 : ℝ)
    let F : (J → ℝ) → ℝ := fun x => (1 + ∑ k : J, Real.exp (x k / ell))⁻¹
    let pi : J → (J → ℝ) → ℝ := fun j x => F x * Real.exp (x j / ell)
    let w : J → (J → ℝ) → ℝ := fun j x => F x * pi j x / ell
    let U : (J → ℝ) → ℝ := fun x => -(∫ g : ΩG, F (x + B g) ∂Q)
    let P : J → (J → ℝ) → ℝ := fun j x => fderiv ℝ U x (e j)
    ContDiff ℝ 2 U ∧
      (∀ (x : J → ℝ) (j : J),
        P j x = (∫ g : ΩG, w j (x + B g) ∂Q) ∧
        Real.sqrt t * fderiv ℝ (P j) x (Omega.mulVec (e j)) =
          (∫ g : ΩG, R.mulVec (G g) j * w j (x + B g) ∂Q)) ∧
      (∀ (x : J → ℝ) (j k : J), j ≠ k →
        -(fderiv ℝ (P j) x (e k)) =
          (∫ g : ΩG,
            2 * F (x + B g) * pi j (x + B g) * pi k (x + B g) / ell ^ (2 : ℕ) ∂Q)) := by
  /- @proof-region region.target-node.session.a9d242c000ae82ad begin -/
  intro ΩG _ Q _ p r R G ell t hp hr hrows hell ht0 hG hGaussian hMean hCov
  intro J Omega B e F pi w U P
  classical
  let A : J → (J → ℝ) → ℝ := fun j x => Real.exp (x j / ell)
  let S : (J → ℝ) → ℝ := fun x => 1 + ∑ j, A j x
  let L : J → (J → ℝ) →L[ℝ] ℝ := fun j => ContinuousLinearMap.proj j
  have hS (x : J → ℝ) : 0 < S x := by
    dsimp [S, A]
    positivity
  have hFpos (x : J → ℝ) : 0 < F x := inv_pos.mpr (hS x)
  have hFA (j : J) (x : J → ℝ) : 0 < pi j x := mul_pos (hFpos x) (Real.exp_pos _)
  have hsum (x : J → ℝ) : ∑ j, pi j x = 1 - F x := by
    change ∑ j, F x * A j x = 1 - F x
    rw [← Finset.mul_sum]
    change (S x)⁻¹ * (∑ j, A j x) = 1 - (S x)⁻¹
    field_simp [(hS x).ne']
    simp [S]
  have hFone (x : J → ℝ) : F x ≤ 1 := by
    have h : 0 ≤ ∑ j, pi j x := Finset.sum_nonneg fun j _ => (hFA j x).le
    linarith [hsum x]
  have hpione (j : J) (x : J → ℝ) : pi j x ≤ 1 := by
    have h := Finset.single_le_sum (f := fun k => pi k x)
      (fun k _ => (hFA k x).le) (Finset.mem_univ j)
    linarith [hsum x, hFpos x]
  have hwpos (j : J) (x : J → ℝ) : 0 < w j x := div_pos (mul_pos (hFpos x) (hFA j x)) hell
  have hwle (j : J) (x : J → ℝ) : w j x ≤ ell⁻¹ := by
    change F x * pi j x / ell ≤ ell⁻¹
    rw [← one_div]
    exact div_le_div_of_nonneg_right
      (by simpa using mul_le_mul (hFone x) (hpione j x) (hFA j x).le (by norm_num : (0 : ℝ) ≤ 1))
      hell.le
  have hA' (j : J) (x : J → ℝ) : HasFDerivAt (A j) ((A j x / ell) • L j) x := by
    have h := ((L j).hasFDerivAt.const_mul ell⁻¹).exp (x := x)
    simpa [A, L, div_eq_mul_inv, mul_comm, smul_smul] using h
  let T : (J → ℝ) → (J → ℝ) →L[ℝ] ℝ := fun x => ∑ j, pi j x • L j
  let DF : (J → ℝ) → (J → ℝ) →L[ℝ] ℝ := fun x => ∑ j, w j x • L j
  let Dw : J → (J → ℝ) → (J → ℝ) →L[ℝ] ℝ :=
    fun j x => (w j x / ell) • (L j - (2 : ℝ) • T x)
  have hDF (x : J → ℝ) : HasFDerivAt F (-DF x) x := by
    have hs := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hA' j x)).const_add (1 : ℝ)
    refine ((hasDerivAt_inv (hS x).ne').comp_hasFDerivAt x hs).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.neg_apply, smul_eq_mul, DF]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change -(S x ^ 2)⁻¹ * (A j x / ell * L j v) = -(w j x * L j v)
    change -(S x ^ 2)⁻¹ * (A j x / ell * L j v) =
      -((S x)⁻¹ * ((S x)⁻¹ * A j x) / ell * L j v)
    rw [← inv_pow]
    ring
  have hDFT (x : J → ℝ) : DF x = (F x / ell) • T x := by
    ext v
    simp only [DF, T, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change F x * pi j x / ell * L j v = _
    ring
  have hDw (j : J) (x : J → ℝ) : HasFDerivAt (w j) (Dw j x) x := by
    have heq : (fun y => ell⁻¹ * (F * (F * A j)) y) = w j := by
      funext y
      change ell⁻¹ * (F y * (F y * A j y)) = F y * (F y * A j y) / ell
      ring
    rw [← heq]
    refine (((hDF x).mul ((hDF x).mul (hA' j x))).const_mul ell⁻¹).congr_fderiv ?_
    · rw [hDFT]
      ext v
      simp only [Dw, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_eq_mul,
        Pi.mul_apply]
      change ell⁻¹ * (F x * (F x * (A j x / ell * L j v) +
        A j x * -(F x / ell * T x v)) + F x * A j x * -(F x / ell * T x v)) =
        (F x * (F x * A j x) / ell / ell) * (L j v - 2 * T x v)
      ring
  have hTbd (x : J → ℝ) : ‖T x‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    simp only [T, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Real.norm_eq_abs, one_mul]
    calc
      |∑ j, pi j x * L j v| ≤ ∑ j, |pi j x * L j v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, pi j x * ‖v‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_pos (hFA j x)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (hFA j x).le
      _ ≤ ‖v‖ := by
        rw [← Finset.sum_mul, hsum]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hFpos x])
  have hLbd (j : J) : ‖L j‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    simpa only [one_mul] using norm_le_pi_norm v j
  have hDFbd (x : J → ℝ) : ‖DF x‖ ≤ ell⁻¹ := by
    rw [hDFT, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hFpos x) hell)]
    calc
      F x / ell * ‖T x‖ ≤ F x / ell := mul_le_of_le_one_right (by positivity) (hTbd x)
      _ ≤ ell⁻¹ := by simpa only [one_div] using div_le_div_of_nonneg_right (hFone x) hell.le
  have hDwbd (j : J) (x : J → ℝ) : ‖Dw j x‖ ≤ (ell⁻¹ / ell) * 3 := by
    dsimp only [Dw]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hwpos j x) hell)]
    apply mul_le_mul (div_le_div_of_nonneg_right (hwle j x) hell.le) _ (norm_nonneg _) (by positivity)
    calc
      ‖L j - 2 • T x‖ ≤ ‖L j‖ + ‖(2 : ℝ) • T x‖ := norm_sub_le _ _
      _ ≤ 3 := by rw [norm_smul]; norm_num; linarith [hLbd j, hTbd x]
  let M : (Fin r → ℝ) →L[ℝ] (J → ℝ) := R.mulVecLin.toContinuousLinearMap
  let N : (Fin r → ℝ) →L[ℝ] (J → ℝ) := Real.sqrt t • M
  have hB : Measurable B := N.continuous.measurable.comp hG
  have hcF : Continuous F := continuous_iff_continuousAt.mpr fun x => (hDF x).continuousAt
  have hcw (j : J) : Continuous (w j) := continuous_iff_continuousAt.mpr fun x => (hDw j x).continuousAt
  have hcpi (j : J) : Continuous (pi j) :=
    hcF.mul (continuous_iff_continuousAt.mpr fun x => (hA' j x).continuousAt)
  have hcDF : Continuous DF := by
    dsimp only [DF]
    fun_prop (disch := assumption)
  have hcDw (j : J) : Continuous (Dw j) := by
    have hcT : Continuous T := by
      dsimp only [T]
      fun_prop (disch := assumption)
    dsimp only [Dw]
    fun_prop (disch := assumption)
  have hAvg (f : (J → ℝ) → ℝ) (D : (J → ℝ) → (J → ℝ) →L[ℝ] ℝ)
      (c d : ℝ) (hf : ∀ x, HasFDerivAt f (D x) x) (hc : Continuous D)
      (hb : ∀ x, ‖f x‖ ≤ c) (hd : ∀ x, ‖D x‖ ≤ d) :
      (∀ x, HasFDerivAt (fun y => ∫ g, f (y + B g) ∂Q) (∫ g, D (x + B g) ∂Q) x) ∧
        (∀ x, Integrable (fun g => D (x + B g)) Q) ∧
        Continuous (fun x => ∫ g, D (x + B g) ∂Q) := by
    have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
    have hm (x : J → ℝ) : Measurable (fun g => x + B g) := measurable_const.add hB
    have hfm (x : J → ℝ) : AEStronglyMeasurable (fun g => f (x + B g)) Q :=
      (hcf.measurable.comp (hm x)).aestronglyMeasurable
    have hdm (x : J → ℝ) : AEStronglyMeasurable (fun g => D (x + B g)) Q :=
      (hc.measurable.comp (hm x)).aestronglyMeasurable
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
        (F' := fun y g => D (y + B g))
        (bound := fun _ => d) (by simp) (Filter.Eventually.of_forall hfm)
        ((integrable_const c).mono' (hfm x) (Filter.Eventually.of_forall fun g => hb _))
        (hdm x) (Filter.Eventually.of_forall fun g y _ => hd _) (integrable_const d) ?_
      exact Filter.Eventually.of_forall fun g y _ => by
        simpa using (hf (y + B g)).comp y
          ((ContinuousLinearMap.id ℝ (J → ℝ)).hasFDerivAt.add_const (B g))
    · intro x
      exact (integrable_const d).mono' (hdm x) (Filter.Eventually.of_forall fun g => hd _)
    · exact continuous_of_dominated hdm (fun x => Filter.Eventually.of_forall fun g => hd _)
        (integrable_const d) (Filter.Eventually.of_forall fun g => hc.comp (continuous_id.add continuous_const))
  have hU' := hAvg (fun x => -F x) DF 1 ell⁻¹
    (fun x => by
      have hd := (hDF x).neg
      rw [neg_neg] at hd
      exact hd) hcDF
    (fun x => by simpa [Real.norm_eq_abs, abs_of_pos (hFpos x)] using hFone x) hDFbd
  have hU (x : J → ℝ) : HasFDerivAt U (∫ g, DF (x + B g) ∂Q) x := by
    simpa only [U, integral_neg] using hU'.1 x
  have hevalDF (x : J → ℝ) (j : J) : DF x (e j) = w j x := by
    dsimp only [DF]
    rw [ContinuousLinearMap.sum_apply, Finset.sum_eq_single j]
    · simp [L, e]
    · intro k _ hkj
      simp [L, e, hkj]
    · simp
  have hP (j : J) (x : J → ℝ) : P j x = ∫ g, w j (x + B g) ∂Q := by
    change fderiv ℝ U x (e j) = _
    rw [(hU x).fderiv]
    let L' := ContinuousLinearMap.apply ℝ ℝ (e j)
    change L' (∫ g, DF (x + B g) ∂Q) = _
    rw [← L'.integral_comp_comm (hU'.2.1 x)]
    simp only [L', ContinuousLinearMap.apply_apply, hevalDF]
  have hwAvg (j : J) := hAvg (w j) (Dw j) ell⁻¹ ((ell⁻¹ / ell) * 3)
    (hDw j) (hcDw j) (fun x => by simpa [Real.norm_eq_abs, abs_of_pos (hwpos j x)] using hwle j x)
    (hDwbd j)
  have hDP (j : J) (x : J → ℝ) : HasFDerivAt (P j) (∫ g, Dw j (x + B g) ∂Q) x := by
    rw [show P j = (fun y => ∫ g, w j (y + B g) ∂Q) from funext (hP j)]
    exact (hwAvg j).1 x
  have hDPapply (j : J) (x v : J → ℝ) :
      fderiv ℝ (P j) x v = ∫ g, Dw j (x + B g) v ∂Q := by
    rw [(hDP j x).fderiv]
    exact ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm ((hwAvg j).2.1 x)).symm
  have hPcd (j : J) : ContDiff ℝ 1 (P j) := by
    apply contDiff_one_iff_fderiv.mpr
    refine ⟨fun x => (hDP j x).differentiableAt, ?_⟩
    rw [show fderiv ℝ (P j) = (fun x => ∫ g, Dw j (x + B g) ∂Q) from
      funext fun x => (hDP j x).fderiv]
    exact (hwAvg j).2.2
  have hUcd : ContDiff ℝ 2 U := by
    have heq : fderiv ℝ U = fun x => ∑ j, P j x • L j := by
      funext x
      rw [(hU x).fderiv]
      ext v
      let Lv := ContinuousLinearMap.apply ℝ ℝ v
      change Lv (∫ g, DF (x + B g) ∂Q) = _
      rw [← Lv.integral_comp_comm (hU'.2.1 x)]
      simp only [Lv, ContinuousLinearMap.apply_apply, DF, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [hP, ← integral_mul_const]
      · intro j _
        refine ((integrable_const ell⁻¹).mono' ?_ ?_).mul_const (L j v)
        · exact ((hcw j).measurable.comp (measurable_const.add hB)).aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun g => by
            rw [Real.norm_eq_abs, abs_of_pos (hwpos j _)]
            exact hwle j _
    change ContDiff ℝ (1 + 1) U
    refine contDiff_succ_iff_fderiv.mpr ⟨fun x => (hU x).differentiableAt, by simp, ?_⟩
    rw [heq]
    fun_prop (disch := exact hPcd _)
  have hTe (z : J → ℝ) (k : J) : T z (e k) = pi k z := by
    dsimp only [T]
    rw [ContinuousLinearMap.sum_apply, Finset.sum_eq_single k]
    · simp [L, e]
    · intro i _ hik
      simp [L, e, hik]
    · simp
  refine ⟨hUcd, ?_, ?_⟩
  · intro x j
    refine ⟨hP j x, ?_⟩
    let I := Fin r
    let K : I → (I → ℝ) →L[ℝ] ℝ := fun a => ContinuousLinearMap.proj a
    have hmG : MeasurePreserving G Q (Measure.map G Q) := ⟨hG, rfl⟩
    have hiG : Integrable G Q := by
      have h := (IsGaussian.memLp_id (Measure.map G Q) 1 (by norm_num)).comp_measurePreserving hmG
      exact memLp_one_iff_integrable.mp h
    have hcoord (a : I) : MemLp (fun g => G g a) 2 Q :=
      (IsGaussian.memLp_dual (Measure.map G Q) (K a) 2 (by norm_num)).comp_measurePreserving hmG
    have hzero (a : I) : (∫ g, G g a ∂Q) = 0 := by
      change (∫ g, K a (G g) ∂Q) = 0
      rw [(K a).integral_comp_comm hiG, hMean, map_zero]
    have hsecond (a b : I) : (∫ g, G g a * G g b ∂Q) = (1 : Matrix I I ℝ) a b := by
      have h := covariance_eq_sub (hcoord a) (hcoord b)
      rw [hCov, hzero, hzero, zero_mul, sub_zero] at h
      exact h.symm
    have hCentered : Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
        Q G (1 : Matrix I I ℝ) := by
      constructor <;> try assumption
      · intro u
        let Lu : (I → ℝ) →L[ℝ] ℝ := ∑ a, u a • K a
        have hLu (z : I → ℝ) : Lu z = ∑ a, u a * z a := by
          simp [Lu, K, ContinuousLinearMap.sum_apply]
        have hmap : Measure.map (Lu ∘ G) Q =
            gaussianReal (∫ z, Lu z ∂Measure.map G Q)
              (variance Lu (Measure.map G Q)).toNNReal := by
          rw [← Measure.map_map Lu.continuous.measurable hG]
          exact IsGaussian.map_eq_gaussianReal Lu
        have hint := integrable_exp_mul_gaussianReal (μ := ∫ z, Lu z ∂Measure.map G Q)
          (v := (variance Lu (Measure.map G Q)).toNNReal) 1
        rw [← hmap] at hint
        have h := (integrable_map_measure (by fun_prop) (Lu.continuous.measurable.comp hG).aemeasurable).mp hint
        simpa [Function.comp_def, hLu] using h
      · intro u
        let Lu : (I → ℝ) →L[ℝ] ℝ := ∑ a, u a • K a
        have hLu (z : I → ℝ) : Lu z = ∑ a, u a * z a := by
          simp [Lu, K, ContinuousLinearMap.sum_apply]
        have hz : (∫ z, Lu z ∂Measure.map G Q) = 0 := by
          rw [integral_map hG.aemeasurable Lu.continuous.measurable.aestronglyMeasurable,
            Lu.integral_comp_comm hiG, hMean, map_zero]
        have hv : variance Lu (Measure.map G Q) = ∑ a, ∑ b, u a * (1 : Matrix I I ℝ) a b * u b := by
          rw [variance_map Lu.continuous.measurable.aemeasurable hG.aemeasurable,
            variance_eq_integral (Lu.continuous.measurable.comp hG).aemeasurable]
          have hz' : (∫ g, (Lu ∘ G) g ∂Q) = 0 := by
            change (∫ g, Lu (G g) ∂Q) = 0
            rw [Lu.integral_comp_comm hiG, hMean, map_zero]
          rw [hz']
          have hi (a b : I) : Integrable (fun g => u a * u b * (G g a * G g b)) Q :=
            ((hcoord a).integrable_mul (hcoord b)).const_mul _
          calc
            (∫ g, ((Lu ∘ G) g - 0) ^ 2 ∂Q) =
                ∫ g, ∑ a, ∑ b, u a * u b * (G g a * G g b) ∂Q := by
              apply integral_congr_ae
              filter_upwards with g
              simp only [Function.comp_apply, sub_zero, hLu, pow_two, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro a _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
            _ = _ := by
              rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ fun b _ => hi a b)]
              apply Finset.sum_congr rfl
              intro a _
              rw [integral_finset_sum _ (fun b _ => hi a b)]
              apply Finset.sum_congr rfl
              intro b _
              rw [integral_const_mul, hsecond]
              ring
        have hmap : Measure.map (Lu ∘ G) Q = gaussianReal 0
            (variance Lu (Measure.map G Q)).toNNReal := by
          rw [← Measure.map_map Lu.continuous.measurable hG, IsGaussian.map_eq_gaussianReal, hz]
        have h := mgf_gaussianReal hmap 1
        rw [Real.coe_toNNReal _ (variance_nonneg _ _), hv] at h
        simpa [mgf, Function.comp_def, hLu] using h
    let Φ : (I → ℝ) → ℝ := fun z => w j (x + N z)
    let DΦ : (I → ℝ) → (I → ℝ) →L[ℝ] ℝ := fun z => (Dw j (x + N z)).comp N
    have hΦ (z : I → ℝ) : HasFDerivAt Φ (DΦ z) z := by
      have hN : HasFDerivAt (fun y => x + N y) N z := N.hasFDerivAt.const_add x
      exact (hDw j (x + N z)).comp z hN
    have hcΦ : ContDiff ℝ 1 Φ := by
      apply contDiff_one_iff_fderiv.mpr
      refine ⟨fun z => (hΦ z).differentiableAt, ?_⟩
      rw [show fderiv ℝ Φ = DΦ from funext fun z => (hΦ z).fderiv]
      let C := ContinuousLinearMap.compL ℝ (I → ℝ) (J → ℝ) ℝ
      have hc : Continuous (fun z : I → ℝ => Dw j (x + N z)) := by
        exact (hcDw j).comp (continuous_const.add N.continuous)
      have h := (C.flip N).continuous.comp hc
      simpa only [C, Function.comp_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] using h
    let E : I → I → ℝ := fun a => Pi.single a 1
    have hup (z : I → ℝ) (a : I) (s : ℝ) :
        Function.update z a s = z + (s - z a) • E a := by
      ext b
      by_cases h : b = a
      · subst b
        simp [E]
      · simp [E, h]
    have hder (a : I) (g : ΩG) :
        deriv (fun s => Φ (Function.update (G g) a s)) (G g a) =
          Dw j (x + B g) (N (E a)) := by
      have hpath : HasDerivAt (fun s => Function.update (G g) a s) (E a) (G g a) := by
        simp only [hup]
        simpa using (((hasDerivAt_id (G g a)).sub_const (G g a)).smul_const (E a)).const_add (G g)
      have hz : Function.update (G g) a (G g a) = G g := by rw [hup, sub_self, zero_smul, add_zero]
      have hh : HasFDerivAt Φ (DΦ (G g)) (Function.update (G g) a (G g a)) := by
        rw [hz]
        exact hΦ (G g)
      exact (hh.comp_hasDerivAt (G g a) hpath).deriv
    have hdi (a : I) : Integrable (fun g => Dw j (x + B g) (N (E a))) Q :=
      (ContinuousLinearMap.apply ℝ ℝ (N (E a))).integrable_comp ((hwAvg j).2.1 x)
    have hstein := Statlib.StatFoundation.RandomVariable.Gaussian.gaussian_stein_integration_by_parts
      Q r hr G 1 hCentered Φ
      (by
        let C := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)
        change ContDiff ℝ 1 (Φ ∘ C)
        exact hcΦ.comp C.toContinuousLinearMap.contDiff)
      (fun a => by
        simp only [hder, ← Real.norm_eq_abs]
        exact (hdi a).norm)
    have hstein' (a : I) : (∫ g, G g a * w j (x + B g) ∂Q) =
        ∫ g, Dw j (x + B g) (N (E a)) ∂Q := by
      have h := hstein a
      simp only [hsecond, hder, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
      exact h
    have hwint (a : I) : Integrable (fun g => G g a * w j (x + B g)) Q := by
      refine (((K a).integrable_comp hiG).norm.const_mul ell⁻¹).mono' ?_ ?_
      · exact (((K a).continuous.measurable.comp hG).mul
          ((hcw j).measurable.comp (measurable_const.add hB))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun g => by
          rw [norm_mul, Real.norm_eq_abs (w j (x + B g)), abs_of_pos (hwpos j _), mul_comm ell⁻¹]
          exact mul_le_mul_of_nonneg_left (hwle j _) (norm_nonneg _)
    have hE : (∑ a, R j a • E a) = R.transpose.mulVec (e j) := by
      rw [show e j = Pi.single j 1 from rfl, Matrix.mulVec_single_one]
      ext a
      rw [Finset.sum_apply, Finset.sum_eq_single a]
      · simp [E, Matrix.col_apply, Matrix.transpose_apply]
      · intro b _ hba
        simp [E, Ne.symm hba]
      · simp
    rw [hDPapply, ← integral_const_mul]
    calc
      (∫ g, Real.sqrt t * Dw j (x + B g) (Omega.mulVec (e j)) ∂Q) =
          ∫ g, ∑ a, R j a * Dw j (x + B g) (N (E a)) ∂Q := by
        apply integral_congr_ae
        filter_upwards with g
        rw [← smul_eq_mul, ← map_smul]
        have heq : Real.sqrt t • Omega.mulVec (e j) = N (∑ a, R j a • E a) := by
          rw [hE]
          change Real.sqrt t • (R * R.transpose).mulVec (e j) =
            Real.sqrt t • R.mulVec (R.transpose.mulVec (e j))
          rw [Matrix.mulVec_mulVec]
        rw [heq, map_sum, map_sum]
        simp only [map_smul, smul_eq_mul]
      _ = ∑ a, R j a * ∫ g, Dw j (x + B g) (N (E a)) ∂Q := by
        rw [integral_finset_sum _ (fun a _ => (hdi a).const_mul (R j a))]
        simp only [integral_const_mul]
        rfl
      _ = ∫ g, R.mulVec (G g) j * w j (x + B g) ∂Q := by
        simp only [← hstein', ← integral_const_mul]
        rw [← integral_finset_sum _ (fun a _ => (hwint a).const_mul (R j a))]
        apply integral_congr_ae
        filter_upwards with g
        change (∑ a, R j a * (G g a * w j (x + B g))) =
          (∑ a, R j a * G g a) * w j (x + B g)
        rw [Finset.sum_mul]
        simp only [mul_assoc]
  · intro x j k hjk
    rw [hDPapply, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with g
    simp only [Dw, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul, hTe]
    have hz : L j (e k) = 0 := by simp [L, e, hjk]
    rw [hz]
    change -(F (x + B g) * pi j (x + B g) / ell / ell *
      (0 - 2 * pi k (x + B g))) = _
    ring
  /- @proof-region region.target-node.session.a9d242c000ae82ad end -/

end Statlib.Imported

