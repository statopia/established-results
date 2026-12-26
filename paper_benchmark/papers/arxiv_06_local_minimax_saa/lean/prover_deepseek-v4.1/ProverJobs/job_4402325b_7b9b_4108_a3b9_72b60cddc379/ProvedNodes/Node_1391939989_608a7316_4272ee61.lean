import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem gaussian_vector_ball_positive_and_square_608a7316 : ∀ (d : ℕ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pos : Matrix.PosDef Sigma)
    (c : ℝ) (hc : 0 < c)
    (nu : Measure (Vec d))
    (hnu : nu =
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) (c • Sigma)),
    IsProbabilityMeasure nu ∧
    Integrable (fun t : Vec d => (eucNorm t) ^ 2) nu ∧
    (∀ M : ℝ, 0 < M → 0 < nu (localBall M)) ∧
    (∀ M : ℝ, 0 < M →
      let p : ENNReal := nu (localBall M)
      let nuM : Measure (Vec d) := p⁻¹ • nu.restrict (localBall M)
      IsProbabilityMeasure nuM ∧
      nuM (localBall M) = 1 ∧
      Prior M nuM) := by
  /- @proof-region region.target-node.session.49593443b2a5c442 begin -/
  intro d Sigma hSigma_symm hSigma_pos c hc nu hnu
  have hcsymm : (c • Sigma).transpose = c • Sigma := by
    rw [Matrix.transpose_smul, hSigma_symm]
  have hcpos : (c • Sigma).PosDef := hSigma_pos.smul hc
  have hpsd : ((1 / 2 : ℝ) • (c • Sigma + (c • Sigma)ᵀ)).PosSemidef := by
    rw [hcsymm, ← two_smul ℝ (c • Sigma), smul_smul]
    simpa using hcpos.posSemidef
  have hnu_repr : nu =
      Measure.map (fun y : Fin d → ℝ => hpsd.sqrt *ᵥ y)
        (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) := by
    rw [hnu]
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hpsd]
    simp
  have hnu_prob : IsProbabilityMeasure nu := by
    rw [hnu_repr]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hnu_int : Integrable (fun t : Vec d => (eucNorm t) ^ 2) nu := by
    rw [hnu_repr]
    rw [MeasureTheory.integrable_map_measure]
    · have hsum :
          Integrable (fun y : Fin d → ℝ => (eucNorm (hpsd.sqrt *ᵥ y)) ^ 2)
            (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) := by
        by_cases hd : 0 < d
        · let μstd : Measure (Fin d → ℝ) :=
            Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1
          have heuc_sq : ∀ t : Vec d, (eucNorm t) ^ 2 = ∑ i : Fin d, (t i) ^ 2 := by
            intro t
            unfold eucNorm eucDot
            rw [Real.sq_sqrt]
            · simp [sq]
            · exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (t i))
          have hrow : ∀ i : Fin d,
              Integrable (fun y : Fin d → ℝ => ((hpsd.sqrt *ᵥ y) i) ^ 2) μstd := by
            intro i
            let cvec : Fin d → ℝ := fun j => hpsd.sqrt i j
            have hmap : Measure.map (fun y : Fin d → ℝ => ∑ j : Fin d, cvec j * y j) μstd =
                ProbabilityTheory.gaussianReal 0
                  (∑ j : Fin d, ⟨cvec j ^ 2, sq_nonneg (cvec j)⟩) := by
              simpa [μstd, cvec] using
                Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian
                  d hd cvec
            have hmem : MemLp id (2 : ENNReal) (Measure.map
                (fun y : Fin d → ℝ => ∑ j : Fin d, cvec j * y j) μstd) := by
              rw [hmap]
              exact ProbabilityTheory.memLp_id_gaussianReal' (μ := 0)
                (v := ∑ j : Fin d, ⟨cvec j ^ 2, sq_nonneg (cvec j)⟩) (p := 2) (by norm_num)
            have hsq : Integrable (fun x : ℝ => x ^ 2) (Measure.map
                (fun y : Fin d → ℝ => ∑ j : Fin d, cvec j * y j) μstd) :=
              hmem.integrable_sq
            have hmeas : Measurable (fun y : Fin d → ℝ => ∑ j : Fin d, cvec j * y j) := by
              fun_prop
            have hcomp := hsq.comp_measurable hmeas
            simpa [μstd, cvec, Matrix.mulVec, Function.comp_def] using hcomp
          have hsum_coord : Integrable
              (fun y : Fin d → ℝ => ∑ i : Fin d, ((hpsd.sqrt *ᵥ y) i) ^ 2) μstd :=
            MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => hrow i)
          have hfun : (fun y : Fin d → ℝ => (eucNorm (hpsd.sqrt *ᵥ y)) ^ 2) =
              (fun y : Fin d → ℝ => ∑ i : Fin d, ((hpsd.sqrt *ᵥ y) i) ^ 2) := by
            funext y
            exact heuc_sq (hpsd.sqrt *ᵥ y)
          rw [hfun]
          exact hsum_coord
        · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
          subst d
          have hzero : (fun y : Fin 0 → ℝ => (eucNorm (hpsd.sqrt *ᵥ y)) ^ 2) =
              fun _ => 0 := by
            funext y
            simp [eucNorm, eucDot]
          rw [hzero]
          exact integrable_zero _ _ _
      exact hsum
    · have hgcont : Continuous (fun t : Fin d → ℝ => (eucNorm t) ^ 2) := by
        unfold eucNorm eucDot
        fun_prop
      exact hgcont.aestronglyMeasurable
    · fun_prop
  have hball_pos : ∀ M : ℝ, 0 < M → 0 < nu (localBall M) := by
    intro M hM
    have hAmeas : Measurable (fun y : Fin d → ℝ => hpsd.sqrt *ᵥ y) := by
      fun_prop
    have heuc_cont : Continuous (fun t : Vec d => eucNorm t) := by
      unfold eucNorm eucDot
      fun_prop
    have hBmeas : MeasurableSet (localBall M) :=
      (isClosed_le heuc_cont continuous_const).measurableSet
    rw [hnu_repr, Measure.map_apply hAmeas hBmeas]
    let μstd : Measure (Fin d → ℝ) :=
      Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1
    let U : Set (Fin d → ℝ) := {y | eucNorm (hpsd.sqrt *ᵥ y) < M}
    have hcontA : Continuous (fun y : Fin d → ℝ => eucNorm (hpsd.sqrt *ᵥ y)) :=
      heuc_cont.comp (by fun_prop)
    have hUopen : IsOpen U := isOpen_lt hcontA continuous_const
    have hUne : U.Nonempty := by
      refine ⟨0, ?_⟩
      simp [U, eucNorm, eucDot, hM]
    have hgaussOpen : (ProbabilityTheory.gaussianReal 0 (1 : NNReal)).IsOpenPosMeasure := by
      refine ⟨fun U hU hUne => ?_⟩
      rw [ProbabilityTheory.gaussianReal_apply (μ := 0) (v := (1 : NNReal)) (by norm_num) U]
      apply ne_of_gt
      rw [MeasureTheory.setLIntegral_pos_iff
        (ProbabilityTheory.measurable_gaussianPDF 0 (1 : NNReal))]
      have hsupp : Function.support (ProbabilityTheory.gaussianPDF 0 (1 : NNReal)) = Set.univ := by
        ext x
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact ne_of_gt (ProbabilityTheory.gaussianPDF_pos 0 (by norm_num : (1 : NNReal) ≠ 0) x)
      rw [hsupp, Set.univ_inter]
      haveI : (volume : Measure ℝ).IsOpenPosMeasure := inferInstance
      have hne := Measure.IsOpenPosMeasure.open_pos (μ := (volume : Measure ℝ)) U hU hUne
      exact lt_of_le_of_ne (zero_le _) (Ne.symm hne)
    haveI : (ProbabilityTheory.gaussianReal 0 (1 : NNReal)).IsOpenPosMeasure := hgaussOpen
    haveI : μstd.IsOpenPosMeasure := by
      dsimp [μstd]
      infer_instance
    have hUne0 : μstd U ≠ 0 := Measure.IsOpenPosMeasure.open_pos U hUopen hUne
    have hUpos : 0 < μstd U := lt_of_le_of_ne (zero_le _) (Ne.symm hUne0)
    have hsub : U ⊆ (fun y : Fin d → ℝ => hpsd.sqrt *ᵥ y) ⁻¹' localBall M := by
      intro y hy
      change eucNorm (hpsd.sqrt *ᵥ y) < M at hy
      exact le_of_lt hy
    exact lt_of_lt_of_le hUpos (measure_mono hsub)
  refine ⟨hnu_prob, hnu_int, hball_pos, ?_⟩
  intro M hM
  dsimp only
  set p : ENNReal := nu (localBall M) with hp_def
  set nuM : Measure (Vec d) := p⁻¹ • nu.restrict (localBall M) with hnuM_def
  have hp_ne0 : p ≠ 0 := ne_of_gt (hball_pos M hM)
  have hp_le_one : p ≤ 1 := by
    calc p ≤ nu Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by simp [hnu_prob.measure_univ]
  have hp_fin : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp_le_one
  have hmass : nuM Set.univ = 1 := by
    rw [hnuM_def, Measure.smul_apply, Measure.restrict_apply_univ]
    change p⁻¹ • p = 1
    rw [smul_eq_mul]
    exact ENNReal.inv_mul_cancel hp_ne0 hp_fin
  have hprobM : IsProbabilityMeasure nuM :=
    MeasureTheory.isProbabilityMeasure_iff.mpr hmass
  have hballmass : nuM (localBall M) = 1 := by
    rw [hnuM_def, Measure.smul_apply, Measure.restrict_apply_self]
    change p⁻¹ • p = 1
    rw [smul_eq_mul]
    exact ENNReal.inv_mul_cancel hp_ne0 hp_fin
  exact ⟨hprobM, hballmass, hprobM, hballmass⟩
  /- @proof-region region.target-node.session.49593443b2a5c442 end -/

end Statlib.Imported

