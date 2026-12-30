import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ProvedNodes.Node_366314830_b7eb105d_4c470533

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

set_option autoImplicit false in
theorem gaussian_shift_prior_quadratic_lower_3e6d5d33 : ∀ {p m : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (J : Vec p →L[ℝ] Vec m) (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (t : ℝ) (ht : 0 < t) (D : Kernel (Vec p) (Vec m)) (hD : IsMarkovKernel D),
    let G : Measure (Fin p → ℝ) := Measure.pi (fun _ : Fin p => gaussianReal 0 1)
    let N : (Fin p → ℝ) → Vec p := fun u => WithLp.toLp 2 (A.mulVec u)
    let mu : Measure (Vec p) := Measure.map N G
    let prior : Measure (Vec p) := Measure.map (fun u => t • N u) G
    let Y : Vec p → Measure (Vec p) := fun h => Measure.map (fun u => h + N u) G
    let B : ℝ≥0∞ := ∫⁻ x, EndpointConstants.loss W (J x) 0 ∂mu
    ENNReal.ofReal (t ^ 2 / (1 + t ^ 2)) * B ≤
      (∫⁻ h, ∫⁻ y, ∫⁻ z, EndpointConstants.loss W z (J h) ∂(D y) ∂(Y h) ∂prior) := by
  /- @proof-region region.target-node.session.e0444dc2a33ceddf begin -/
  intro p m A J W hW t ht D hD
  dsimp only
  let G : Measure (Fin p → ℝ) := Measure.pi (fun _ : Fin p => gaussianReal 0 1)
  let N : (Fin p → ℝ) → Vec p := fun u => WithLp.toLp 2 (A.mulVec u)
  have hNc : Continuous N := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    change Continuous (fun u : Fin p → ℝ => ∑ j, A i j * u j)
    fun_prop
  have hNm : Measurable N := hNc.measurable
  letI : IsProbabilityMeasure G := by dsimp [G]; infer_instance
  let d := Real.sqrt (1 + t ^ 2)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hd2 : d ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  let E := Fin p → ℝ
  let R : E × E → E × E := fun uv =>
    (fun i => (t * uv.1 i + uv.2 i) / d, fun i => (uv.1 i - t * uv.2 i) / d)
  have hR : MeasurePreserving R (G.prod G) (G.prod G) :=
    standard_gaussian_pair_rotation_b7eb105d p t
  let L : Vec m × Vec m → ℝ≥0∞ := fun zb => EndpointConstants.loss W zb.1 zb.2
  have hL : Measurable L := by
    unfold L EndpointConstants.loss
    have hc (i : Fin m) : Continuous (fun zb : Vec m × Vec m => zb.1 i - zb.2 i) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).comp continuous_fst).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).comp continuous_snd)
    fun_prop
  let F : Vec p × Vec p → ℝ≥0∞ := fun hy => ∫⁻ z, L (z, J hy.1) ∂D hy.2
  have hF : Measurable F := by
    have hs : Measurable (Prod.snd : Vec p × Vec p → Vec p) := measurable_snd
    let K : Kernel (Vec p × Vec p) (Vec m) := D.comap Prod.snd hs
    letI : IsMarkovKernel K := Kernel.IsMarkovKernel.comap D hs
    have hf : Measurable (fun q : (Vec p × Vec p) × Vec m => L (q.2, J q.1.1)) :=
      hL.comp (measurable_snd.prodMk (J.continuous.measurable.comp
        (measurable_fst.comp measurable_fst)))
    simpa only [F, K, Kernel.comap_apply] using hf.lintegral_kernel_prod_right' (κ := K)
  let P : E × E → ℝ≥0∞ := fun uv => F (t • N uv.1, t • N uv.1 + N uv.2)
  have hP : Measurable P := by
    apply hF.comp
    dsimp
    fun_prop
  have hFh (h : Vec p) : Measurable (fun y => F (h,y)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hYu (h : Vec p) : Measurable (fun u => h + N u) := measurable_const.add hNm
  have hShift (h : Vec p) :
      (∫⁻ y, F (h,y) ∂Measure.map (fun u => h + N u) G) =
        ∫⁻ u, F (h,h + N u) ∂G := lintegral_map (hFh h) (hYu h)
  have hAvg : Measurable (fun h => ∫⁻ u, F (h,h + N u) ∂G) := by
    have h : Measurable (fun hu : Vec p × E => F (hu.1, hu.1 + N hu.2)) :=
      hF.comp (measurable_fst.prodMk (measurable_fst.add (hNm.comp measurable_snd)))
    exact h.lintegral_prod_right'
  have hPrior : Measurable (fun u => t • N u) := measurable_const.smul hNm
  let B : ℝ≥0∞ := ∫⁻ u, L (J (N u), 0) ∂G
  have hB : (∫⁻ x, EndpointConstants.loss W (J x) 0 ∂Measure.map N G) = B :=
    lintegral_map (hL.comp (J.continuous.measurable.prodMk measurable_const)) hNm
  change _ * (∫⁻ x, EndpointConstants.loss W (J x) 0 ∂Measure.map N G) ≤
    ∫⁻ h, ∫⁻ y, F (h,y) ∂Measure.map (fun u => h + N u) G ∂Measure.map (fun u => t • N u) G
  rw [hB]
  simp_rw [hShift]
  rw [lintegral_map hAvg hPrior]
  change _ ≤ ∫⁻ u, ∫⁻ v, P (u,v) ∂G ∂G
  rw [← lintegral_prod P hP.aemeasurable, ← hR.map_eq, lintegral_map hP hR.measurable]
  have hPR : Measurable (fun uv => P (R uv)) := hP.comp hR.measurable
  rw [lintegral_prod _ hPR.aemeasurable]
  let a := t * t / d
  let b := t / d
  have hObs (s w : E) : t • N (R (s,w)).1 + N (R (s,w)).2 = d • N s := by
    ext i
    change t * (∑ j, A i j * ((t * s j + w j) / d)) +
        (∑ j, A i j * ((s j - t * w j) / d)) = d * (∑ j, A i j * s j)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [ne_of_gt hd]
    linear_combination -(A i j * s j) * hd2
  have hPar (s w : E) : t • N (R (s,w)).1 = a • N s + b • N w := by
    ext i
    change t * (∑ j, A i j * ((t * s j + w j) / d)) =
        a * (∑ j, A i j * s j) + b * (∑ j, A i j * w j)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a,b]
    ring
  have hb : b ^ 2 = t ^ 2 / (1 + t ^ 2) := by
    dsimp [b]
    rw [div_pow, hd2]
  simp_rw [P, hObs, hPar, ← hb, F]
  have hgn : Measure.map (fun w : E => -w) G = G := by
    letI (i : Fin p) : IsProbabilityMeasure (Measure.map (fun u : ℝ => -u) (gaussianReal 0 1)) :=
      Measure.isProbabilityMeasure_map (measurable_id.neg.aemeasurable)
    change Measure.map (fun w : E => fun i => -w i) (Measure.pi (fun _ : Fin p => gaussianReal 0 1)) = _
    rw [Measure.pi_map_pi (f := fun (_ : Fin p) (u : ℝ) => -u)
      (fun _ => measurable_id.neg.aemeasurable)]
    simp [G, gaussianReal_map_neg]
  have hNeg (w : E) : N (-w) = - N w := by
    ext i
    change A.mulVec (-w) i = -(A.mulVec w i)
    rw [Matrix.mulVec_neg]
    rfl
  let q : (Fin m → ℝ) → ℝ := fun x => ∑ i, x i * ∑ j, W i j * x j
  have hq (x : Fin m → ℝ) : 0 ≤ q x := by
    simpa [q, dotProduct, Matrix.mulVec] using hW.posSemidef.dotProduct_mulVec_nonneg x
  have hqPar (x y : Fin m → ℝ) :
      q (fun i => x i - y i) + q (fun i => x i + y i) = 2 * q x + 2 * q y := by
    simp only [q, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hqScale (c : ℝ) (x : Fin m → ℝ) : q (fun i => c * x i) = c ^ 2 * q x := by
    simp only [q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hlow (s : E) (z : Vec m) : ENNReal.ofReal (b ^ 2) * B ≤
      ∫⁻ w, L (z, J (a • N s + b • N w)) ∂G := by
    let f : E → ℝ≥0∞ := fun w => L (z, J (a • N s + b • N w))
    let g : E → ℝ≥0∞ := fun w => L (J (N w), 0)
    have hf : Measurable f := by
      apply hL.comp
      have h : Measurable (fun w => a • N s + b • N w) :=
        measurable_const.add (measurable_const.smul hNm)
      exact measurable_const.prodMk (J.continuous.measurable.comp h)
    have hg : Measurable g :=
      hL.comp ((J.continuous.measurable.comp hNm).prodMk measurable_const)
    have hsym : (∫⁻ w, f (-w) ∂G) = ∫⁻ w, f w ∂G := by
      rw [← lintegral_map (μ := G) (g := fun w : E => -w) hf measurable_id.neg, hgn]
    have hpoint (w : E) : 2 * (ENNReal.ofReal (b ^ 2) * g w) ≤ f w + f (-w) := by
      let x : Fin m → ℝ := fun i => z i - J (a • N s) i
      let y : Fin m → ℝ := fun i => b * J (N w) i
      have he₁ : f w = ENNReal.ofReal (q (fun i => x i - y i)) := by
        change ENNReal.ofReal (q (fun i => z i - J (a • N s + b • N w) i)) = _
        congr 2
        funext i
        rw [map_add, map_smul J b (N w)]
        change z i - (J (a • N s) i + b * J (N w) i) = _
        dsimp [x,y]
        ring
      have he₂ : f (-w) = ENNReal.ofReal (q (fun i => x i + y i)) := by
        change ENNReal.ofReal (q (fun i => z i - J (a • N s + b • N (-w)) i)) = _
        congr 2
        funext i
        rw [hNeg, map_add, map_smul J b (-N w), map_neg]
        change z i - (J (a • N s) i + b * -J (N w) i) = _
        dsimp [x,y]
        ring
      have he₃ : ENNReal.ofReal (q y) = ENNReal.ofReal (b ^ 2) * g w := by
        change ENNReal.ofReal (q (fun i => b * J (N w) i)) = _
        rw [hqScale, ENNReal.ofReal_mul (sq_nonneg b)]
        simp [g, L, EndpointConstants.loss, q]
      rw [← he₃, he₁, he₂, ← ENNReal.ofReal_add (hq _) (hq _), hqPar,
        ENNReal.ofReal_add (mul_nonneg (by norm_num) (hq x)) (mul_nonneg (by norm_num) (hq y)),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simpa using (le_add_of_nonneg_left (zero_le (ENNReal.ofReal (2 * q x))) :
        ENNReal.ofReal 2 * ENNReal.ofReal (q y) ≤
          ENNReal.ofReal (2 * q x) + ENNReal.ofReal 2 * ENNReal.ofReal (q y))
    have hi := lintegral_mono (μ := G) hpoint
    rw [lintegral_add_left hf, hsym, ← two_mul, lintegral_const_mul _ (measurable_const.mul hg),
      lintegral_const_mul _ hg] at hi
    exact (ENNReal.mul_le_mul_left (by norm_num) (by simp)).1 hi
  calc
    ENNReal.ofReal (b ^ 2) * B = ∫⁻ s : E, ∫⁻ _ : Vec m, ENNReal.ofReal (b ^ 2) * B ∂D (d • N s) ∂G := by
      simp only [lintegral_const, measure_univ, mul_one]
      rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ s : E, ∫⁻ w : E, ∫⁻ z, L (z, J (a • N s + b • N w)) ∂D (d • N s) ∂G ∂G := by
      apply lintegral_mono
      intro s
      have hm : Measurable (fun wz : E × Vec m => L (wz.2, J (a • N s + b • N wz.1))) := by
        apply hL.comp
        exact measurable_snd.prodMk (J.continuous.measurable.comp
          (measurable_const.add (measurable_const.smul (hNm.comp measurable_fst))))
      have hs : (∫⁻ w : E, ∫⁻ z, L (z, J (a • N s + b • N w)) ∂D (d • N s) ∂G) =
          ∫⁻ z, ∫⁻ w : E, L (z, J (a • N s + b • N w)) ∂G ∂D (d • N s) :=
        lintegral_lintegral_swap (f := fun w z => L (z, J (a • N s + b • N w))) hm.aemeasurable
      dsimp only
      rw [hs]
      exact lintegral_mono (hlow s)
  /- @proof-region region.target-node.session.e0444dc2a33ceddf end -/

end Statlib.Imported

