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
theorem gaussian_residual_integrable_zero_mean_8f351c6b : ∀ (d : ℕ)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pos : Sigma.PosDef)
    (tau : ℝ) (htau : 0 < tau),
    let μ : Measure (Vec d × Vec d) :=
      jointMeasure Sigma
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) ((tau ^ 2) • Sigma))
    let alpha : ℝ := tau ^ 2 / (1 + tau ^ 2)
    let R : Vec d × Vec d → Vec d :=
      fun p => p.1 - alpha • (p.1 + p.2)
    Integrable R μ ∧ ∫ p : Vec d × Vec d, R p ∂μ = (0 : Vec d) := by
  /- @proof-region region.target-node.session.c3ba578f7e7d9dcf begin -/
  intro d Sigma hSigma_symm hSigma_pos tau htau
  dsimp only
  refine ⟨?_, ?_⟩
  · by_cases hd0 : d = 0
    · subst d
      have hR0 : (fun p : Vec 0 × Vec 0 => p.1 - (tau ^ 2 / (1 + tau ^ 2)) • (p.1 + p.2)) = fun _ => 0 := by
        funext p
        ext i
        exact Fin.elim0 i
      rw [hR0]
      simp
    · unfold jointMeasure Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      have hpos_semi : Sigma.PosSemidef := hSigma_pos.posSemidef
      have hA1_psd : ((tau ^ 2) • Sigma).PosSemidef := hpos_semi.smul (sq_nonneg tau)
      have hcond1 : ((1 / 2 : ℝ) • ((tau ^ 2 • Sigma) + (tau ^ 2 • Sigma).transpose)).PosSemidef := by
        have htr : (tau ^ 2 • Sigma).transpose = tau ^ 2 • Sigma := by
          ext i j
          have hsij : Sigma j i = Sigma i j := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun hSigma_symm i) j
          simp [Matrix.transpose_apply, hsij]
        have hhalf : (1 / 2 : ℝ) • ((tau ^ 2 • Sigma) + (tau ^ 2 • Sigma).transpose) =
            tau ^ 2 • Sigma := by
          rw [htr, ← two_smul ℝ (tau ^ 2 • Sigma), smul_smul]
          norm_num
        rw [hhalf]
        exact hA1_psd
      have hcond2 : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
        have hhalf : (1 / 2 : ℝ) • (Sigma + Sigma.transpose) = Sigma := by
          rw [hSigma_symm, ← two_smul ℝ Sigma, smul_smul]
          norm_num
        rw [hhalf]
        exact hpos_semi
      rw [dif_pos hcond1, dif_pos hcond2]
      simp only [zero_add]
      have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hcoordStd : ∀ (B : Matrix (Fin d) (Fin d) ℝ) (j : Fin d),
          Integrable (fun y : Vec d => (B.mulVec y) j)
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) ∧
          ∫ y : Vec d, (B.mulVec y) j
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) = 0 := by
        intro B j
        let c : Fin d → ℝ := fun i => B j i
        let f : Vec d → ℝ := fun y => ∑ i, c i * y i
        let v : NNReal := ∑ i : Fin d, ⟨c i ^ 2, sq_nonneg (c i)⟩
        have hdist : Measure.map f
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) =
            gaussianReal 0 v := by
          simpa [f, v] using
            Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian d hdpos c
        have hf_cont : Continuous f := by
          apply continuous_finset_sum
          intro i _
          exact continuous_const.mul (continuous_apply i)
        have hf_meas : Measurable f := hf_cont.measurable
        have hid_int : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
          (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) (1 : NNReal)).integrable
            (by norm_num)
        have hid_map : Integrable (fun x : ℝ => x) (Measure.map f
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) := by
          rw [hdist]
          exact hid_int
        have hcomp_int : Integrable f
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
          simpa [Function.comp_def, f] using
            (MeasureTheory.integrable_map_measure (f := f) (g := fun x : ℝ => x)
              measurable_id.aestronglyMeasurable hf_meas.aemeasurable).mp hid_map
        have hcomp_mean : ∫ y : Vec d, f y
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) = 0 := by
          calc
            ∫ y : Vec d, f y
                ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
                = ∫ x : ℝ, x ∂Measure.map f
                    (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
                  symm
                  exact MeasureTheory.integral_map (μ :=
                    Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
                    (φ := f) hf_meas.aemeasurable (f := fun x : ℝ => x)
                    measurable_id.aestronglyMeasurable
            _ = ∫ x : ℝ, x ∂gaussianReal 0 v := by rw [hdist]
            _ = 0 := by simp [ProbabilityTheory.integral_id_gaussianReal]
        have hfun : (fun y : Vec d => (B.mulVec y) j) = f := by
          funext y
          simp [f, c, Matrix.mulVec, dotProduct]
        constructor
        · rw [hfun]
          exact hcomp_int
        · rw [hfun]
          exact hcomp_mean
      have hcoordMap : ∀ (B : Matrix (Fin d) (Fin d) ℝ) (j : Fin d),
          Integrable (fun x : Vec d => x j)
            (Measure.map (fun y : Vec d => B.mulVec y)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) ∧
          ∫ x : Vec d, x j
            ∂(Measure.map (fun y : Vec d => B.mulVec y)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) = 0 := by
        intro B j
        have hc := hcoordStd B j
        have hlin_cont : Continuous (fun y : Vec d => B.mulVec y) := by
          apply continuous_pi
          intro i
          simp only [Matrix.mulVec, dotProduct]
          apply continuous_finset_sum
          intro k _
          exact continuous_const.mul (continuous_apply k)
        have hlin_meas : Measurable (fun y : Vec d => B.mulVec y) := hlin_cont.measurable
        have hcoord_cont : Continuous (fun x : Vec d => x j) := continuous_apply j
        have hAE : AEStronglyMeasurable (fun x : Vec d => x j)
            (Measure.map (fun y : Vec d => B.mulVec y)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) :=
          hcoord_cont.aestronglyMeasurable
        constructor
        · have hmap_int : Integrable (fun x : Vec d => x j)
              (Measure.map (fun y : Vec d => B.mulVec y)
                (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) := by
            refine (MeasureTheory.integrable_map_measure
              (f := fun y : Vec d => B.mulVec y)
              (g := fun x : Vec d => x j) hAE hlin_meas.aemeasurable).mpr ?_
            simpa [Function.comp_def] using hc.1
          exact hmap_int
        · have hint := MeasureTheory.integral_map (μ :=
              Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
              (φ := fun y : Vec d => B.mulVec y) hlin_meas.aemeasurable
              (f := fun x : Vec d => x j) hAE
          simpa [Function.comp_def, hc.2] using hint
      let ν₁ : Measure (Vec d) :=
        Measure.map (fun y : Vec d => hcond1.sqrt.mulVec y)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
      let ν₂ : Measure (Vec d) :=
        Measure.map (fun y : Vec d => hcond2.sqrt.mulVec y)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
      have hν1_meas : Measurable (fun y : Vec d => hcond1.sqrt.mulVec y) := by
        apply Continuous.measurable
        apply continuous_pi
        intro i
        simp only [Matrix.mulVec, dotProduct]
        apply continuous_finset_sum
        intro k _
        exact continuous_const.mul (continuous_apply k)
      have hν2_meas : Measurable (fun y : Vec d => hcond2.sqrt.mulVec y) := by
        apply Continuous.measurable
        apply continuous_pi
        intro i
        simp only [Matrix.mulVec, dotProduct]
        apply continuous_finset_sum
        intro k _
        exact continuous_const.mul (continuous_apply k)
      have hsp : IsProbabilityMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) :=
        Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability_integralIneq d
      haveI : IsProbabilityMeasure ν₁ := ⟨by
        dsimp [ν₁]
        rw [MeasureTheory.Measure.map_apply hν1_meas MeasurableSet.univ]
        exact hsp.measure_univ⟩
      haveI : IsProbabilityMeasure ν₂ := ⟨by
        dsimp [ν₂]
        rw [MeasureTheory.Measure.map_apply hν2_meas MeasurableSet.univ]
        exact hsp.measure_univ⟩
      have hfstProd : ∀ j : Fin d,
          Integrable (fun p : Vec d × Vec d => p.1 j) (ν₁.prod ν₂) ∧
          ∫ p : Vec d × Vec d, p.1 j ∂(ν₁.prod ν₂) = 0 := by
        intro j
        have hmapfst : Measure.map Prod.fst (ν₁.prod ν₂) = ν₁ := by
          rw [MeasureTheory.Measure.map_fst_prod]
          simp
        have hcoord_cont : Continuous (fun x : Vec d => x j) := continuous_apply j
        have hAE : AEStronglyMeasurable (fun x : Vec d => x j)
            (Measure.map Prod.fst (ν₁.prod ν₂)) := by
          rw [hmapfst]
          exact hcoord_cont.aestronglyMeasurable
        have hν := hcoordMap hcond1.sqrt j
        constructor
        · have hL : Integrable (fun x : Vec d => x j) (Measure.map Prod.fst (ν₁.prod ν₂)) := by
            rw [hmapfst]
            exact hν.1
          have hR := (MeasureTheory.integrable_map_measure
            (f := Prod.fst) (g := fun x : Vec d => x j)
            hAE measurable_fst.aemeasurable).mp hL
          simpa [Function.comp_def] using hR
        · have hint := MeasureTheory.integral_map (μ := ν₁.prod ν₂)
            (φ := Prod.fst) measurable_fst.aemeasurable
            (f := fun x : Vec d => x j) hAE
          have hL : ∫ x : Vec d, x j ∂(Measure.map Prod.fst (ν₁.prod ν₂)) = 0 := by
            rw [hmapfst]
            exact hν.2
          rw [hL] at hint
          simpa [Function.comp_def] using hint.symm
      have hsndProd : ∀ j : Fin d,
          Integrable (fun p : Vec d × Vec d => p.2 j) (ν₁.prod ν₂) ∧
          ∫ p : Vec d × Vec d, p.2 j ∂(ν₁.prod ν₂) = 0 := by
        intro j
        have hmapsnd : Measure.map Prod.snd (ν₁.prod ν₂) = ν₂ := by
          rw [MeasureTheory.Measure.map_snd_prod]
          simp
        have hcoord_cont : Continuous (fun x : Vec d => x j) := continuous_apply j
        have hAE : AEStronglyMeasurable (fun x : Vec d => x j)
            (Measure.map Prod.snd (ν₁.prod ν₂)) := by
          rw [hmapsnd]
          exact hcoord_cont.aestronglyMeasurable
        have hν := hcoordMap hcond2.sqrt j
        constructor
        · have hL : Integrable (fun x : Vec d => x j) (Measure.map Prod.snd (ν₁.prod ν₂)) := by
            rw [hmapsnd]
            exact hν.1
          have hR := (MeasureTheory.integrable_map_measure
            (f := Prod.snd) (g := fun x : Vec d => x j)
            hAE measurable_snd.aemeasurable).mp hL
          simpa [Function.comp_def] using hR
        · have hint := MeasureTheory.integral_map (μ := ν₁.prod ν₂)
            (φ := Prod.snd) measurable_snd.aemeasurable
            (f := fun x : Vec d => x j) hAE
          have hL : ∫ x : Vec d, x j ∂(Measure.map Prod.snd (ν₁.prod ν₂)) = 0 := by
            rw [hmapsnd]
            exact hν.2
          rw [hL] at hint
          simpa [Function.comp_def] using hint.symm
      have hRcoordInt : ∀ j : Fin d,
          Integrable (fun p : Vec d × Vec d =>
            (p.1 - (tau ^ 2 / (1 + tau ^ 2)) • (p.1 + p.2)) j) (ν₁.prod ν₂) := by
        intro j
        have hf := (hfstProd j).1
        have hs := (hsndProd j).1
        have hsum := hf.add hs
        have hmul := hsum.const_mul (tau ^ 2 / (1 + tau ^ 2))
        have hsub := hf.sub hmul
        simpa only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] using hsub
      have hRint : Integrable (fun p : Vec d × Vec d =>
          p.1 - (tau ^ 2 / (1 + tau ^ 2)) • (p.1 + p.2)) (ν₁.prod ν₂) :=
        MeasureTheory.integrable_pi_iff.mpr hRcoordInt
      exact hRint
  · by_cases hd0 : d = 0
    · subst d
      have hR0 : (fun p : Vec 0 × Vec 0 => p.1 - (tau ^ 2 / (1 + tau ^ 2)) • (p.1 + p.2)) = fun _ => 0 := by
        funext p
        ext i
        exact Fin.elim0 i
      simp [hR0]
    · unfold jointMeasure Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      have hpos_semi : Sigma.PosSemidef := hSigma_pos.posSemidef
      have hA1_psd : ((tau ^ 2) • Sigma).PosSemidef := hpos_semi.smul (sq_nonneg tau)
      have hcond1 : ((1 / 2 : ℝ) • ((tau ^ 2 • Sigma) + (tau ^ 2 • Sigma).transpose)).PosSemidef := by
        have htr : (tau ^ 2 • Sigma).transpose = tau ^ 2 • Sigma := by
          ext i j
          have hsij : Sigma j i = Sigma i j := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun hSigma_symm i) j
          simp [Matrix.transpose_apply, hsij]
        have hhalf : (1 / 2 : ℝ) • ((tau ^ 2 • Sigma) + (tau ^ 2 • Sigma).transpose) =
            tau ^ 2 • Sigma := by
          rw [htr, ← two_smul ℝ (tau ^ 2 • Sigma), smul_smul]
          norm_num
        rw [hhalf]
        exact hA1_psd
      have hcond2 : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
        have hhalf : (1 / 2 : ℝ) • (Sigma + Sigma.transpose) = Sigma := by
          rw [hSigma_symm, ← two_smul ℝ Sigma, smul_smul]
          norm_num
        rw [hhalf]
        exact hpos_semi
      rw [dif_pos hcond1, dif_pos hcond2]
      simp only [zero_add]
      have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hcoordStd : ∀ (B : Matrix (Fin d) (Fin d) ℝ) (j : Fin d),
          Integrable (fun y : Vec d => (B.mulVec y) j)
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) ∧
          ∫ y : Vec d, (B.mulVec y) j
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) = 0 := by
        intro B j
        let c : Fin d → ℝ := fun i => B j i
        let f : Vec d → ℝ := fun y => ∑ i, c i * y i
        let v : NNReal := ∑ i : Fin d, ⟨c i ^ 2, sq_nonneg (c i)⟩
        have hdist : Measure.map f
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) =
            gaussianReal 0 v := by
          simpa [f, v] using
            Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian d hdpos c
        have hf_cont : Continuous f := by
          apply continuous_finset_sum
          intro i _
          exact continuous_const.mul (continuous_apply i)
        have hf_meas : Measurable f := hf_cont.measurable
        have hid_int : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
          (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) (1 : NNReal)).integrable
            (by norm_num)
        have hid_map : Integrable (fun x : ℝ => x) (Measure.map f
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) := by
          rw [hdist]
          exact hid_int
        have hcomp_int : Integrable f
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
          simpa [Function.comp_def, f] using
            (MeasureTheory.integrable_map_measure (f := f) (g := fun x : ℝ => x)
              measurable_id.aestronglyMeasurable hf_meas.aemeasurable).mp hid_map
        have hcomp_mean : ∫ y : Vec d, f y
            ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) = 0 := by
          calc
            ∫ y : Vec d, f y
                ∂(Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
                = ∫ x : ℝ, x ∂Measure.map f
                    (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
                  symm
                  exact MeasureTheory.integral_map (μ :=
                    Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
                    (φ := f) hf_meas.aemeasurable (f := fun x : ℝ => x)
                    measurable_id.aestronglyMeasurable
            _ = ∫ x : ℝ, x ∂gaussianReal 0 v := by rw [hdist]
            _ = 0 := by simp [ProbabilityTheory.integral_id_gaussianReal]
        have hfun : (fun y : Vec d => (B.mulVec y) j) = f := by
          funext y
          simp [f, c, Matrix.mulVec, dotProduct]
        constructor
        · rw [hfun]
          exact hcomp_int
        · rw [hfun]
          exact hcomp_mean
      have hcoordMap : ∀ (B : Matrix (Fin d) (Fin d) ℝ) (j : Fin d),
          Integrable (fun x : Vec d => x j)
            (Measure.map (fun y : Vec d => B.mulVec y)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) ∧
          ∫ x : Vec d, x j
            ∂(Measure.map (fun y : Vec d => B.mulVec y)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) = 0 := by
        intro B j
        have hc := hcoordStd B j
        have hlin_cont : Continuous (fun y : Vec d => B.mulVec y) := by
          apply continuous_pi
          intro i
          simp only [Matrix.mulVec, dotProduct]
          apply continuous_finset_sum
          intro k _
          exact continuous_const.mul (continuous_apply k)
        have hlin_meas : Measurable (fun y : Vec d => B.mulVec y) := hlin_cont.measurable
        have hcoord_cont : Continuous (fun x : Vec d => x j) := continuous_apply j
        have hAE : AEStronglyMeasurable (fun x : Vec d => x j)
            (Measure.map (fun y : Vec d => B.mulVec y)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) :=
          hcoord_cont.aestronglyMeasurable
        constructor
        · refine (MeasureTheory.integrable_map_measure
            (f := fun y : Vec d => B.mulVec y)
            (g := fun x : Vec d => x j) hAE hlin_meas.aemeasurable).mpr ?_
          simpa [Function.comp_def] using hc.1
        · have hint := MeasureTheory.integral_map (μ :=
              Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
              (φ := fun y : Vec d => B.mulVec y) hlin_meas.aemeasurable
              (f := fun x : Vec d => x j) hAE
          simpa [Function.comp_def, hc.2] using hint
      let ν₁ : Measure (Vec d) :=
        Measure.map (fun y : Vec d => hcond1.sqrt.mulVec y)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
      let ν₂ : Measure (Vec d) :=
        Measure.map (fun y : Vec d => hcond2.sqrt.mulVec y)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
      have hν1_meas : Measurable (fun y : Vec d => hcond1.sqrt.mulVec y) := by
        apply Continuous.measurable
        apply continuous_pi
        intro i
        simp only [Matrix.mulVec, dotProduct]
        apply continuous_finset_sum
        intro k _
        exact continuous_const.mul (continuous_apply k)
      have hν2_meas : Measurable (fun y : Vec d => hcond2.sqrt.mulVec y) := by
        apply Continuous.measurable
        apply continuous_pi
        intro i
        simp only [Matrix.mulVec, dotProduct]
        apply continuous_finset_sum
        intro k _
        exact continuous_const.mul (continuous_apply k)
      have hsp : IsProbabilityMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) :=
        Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability_integralIneq d
      haveI : IsProbabilityMeasure ν₁ := ⟨by
        dsimp [ν₁]
        rw [MeasureTheory.Measure.map_apply hν1_meas MeasurableSet.univ]
        exact hsp.measure_univ⟩
      haveI : IsProbabilityMeasure ν₂ := ⟨by
        dsimp [ν₂]
        rw [MeasureTheory.Measure.map_apply hν2_meas MeasurableSet.univ]
        exact hsp.measure_univ⟩
      have hfstProd : ∀ j : Fin d,
          Integrable (fun p : Vec d × Vec d => p.1 j) (ν₁.prod ν₂) ∧
          ∫ p : Vec d × Vec d, p.1 j ∂(ν₁.prod ν₂) = 0 := by
        intro j
        have hmapfst : Measure.map Prod.fst (ν₁.prod ν₂) = ν₁ := by
          rw [MeasureTheory.Measure.map_fst_prod]
          simp
        have hcoord_cont : Continuous (fun x : Vec d => x j) := continuous_apply j
        have hAE : AEStronglyMeasurable (fun x : Vec d => x j)
            (Measure.map Prod.fst (ν₁.prod ν₂)) := by
          rw [hmapfst]
          exact hcoord_cont.aestronglyMeasurable
        have hν := hcoordMap hcond1.sqrt j
        constructor
        · have hL : Integrable (fun x : Vec d => x j) (Measure.map Prod.fst (ν₁.prod ν₂)) := by
            rw [hmapfst]
            exact hν.1
          have hR := (MeasureTheory.integrable_map_measure
            (f := Prod.fst) (g := fun x : Vec d => x j)
            hAE measurable_fst.aemeasurable).mp hL
          simpa [Function.comp_def] using hR
        · have hint := MeasureTheory.integral_map (μ := ν₁.prod ν₂)
            (φ := Prod.fst) measurable_fst.aemeasurable
            (f := fun x : Vec d => x j) hAE
          have hL : ∫ x : Vec d, x j ∂(Measure.map Prod.fst (ν₁.prod ν₂)) = 0 := by
            rw [hmapfst]
            exact hν.2
          rw [hL] at hint
          simpa [Function.comp_def] using hint.symm
      have hsndProd : ∀ j : Fin d,
          Integrable (fun p : Vec d × Vec d => p.2 j) (ν₁.prod ν₂) ∧
          ∫ p : Vec d × Vec d, p.2 j ∂(ν₁.prod ν₂) = 0 := by
        intro j
        have hmapsnd : Measure.map Prod.snd (ν₁.prod ν₂) = ν₂ := by
          rw [MeasureTheory.Measure.map_snd_prod]
          simp
        have hcoord_cont : Continuous (fun x : Vec d => x j) := continuous_apply j
        have hAE : AEStronglyMeasurable (fun x : Vec d => x j)
            (Measure.map Prod.snd (ν₁.prod ν₂)) := by
          rw [hmapsnd]
          exact hcoord_cont.aestronglyMeasurable
        have hν := hcoordMap hcond2.sqrt j
        constructor
        · have hL : Integrable (fun x : Vec d => x j) (Measure.map Prod.snd (ν₁.prod ν₂)) := by
            rw [hmapsnd]
            exact hν.1
          have hR := (MeasureTheory.integrable_map_measure
            (f := Prod.snd) (g := fun x : Vec d => x j)
            hAE measurable_snd.aemeasurable).mp hL
          simpa [Function.comp_def] using hR
        · have hint := MeasureTheory.integral_map (μ := ν₁.prod ν₂)
            (φ := Prod.snd) measurable_snd.aemeasurable
            (f := fun x : Vec d => x j) hAE
          have hL : ∫ x : Vec d, x j ∂(Measure.map Prod.snd (ν₁.prod ν₂)) = 0 := by
            rw [hmapsnd]
            exact hν.2
          rw [hL] at hint
          simpa [Function.comp_def] using hint.symm
      have hRcoordInt : ∀ j : Fin d,
          Integrable (fun p : Vec d × Vec d =>
            (p.1 - (tau ^ 2 / (1 + tau ^ 2)) • (p.1 + p.2)) j) (ν₁.prod ν₂) := by
        intro j
        have hf := (hfstProd j).1
        have hs := (hsndProd j).1
        have hsum := hf.add hs
        have hmul := hsum.const_mul (tau ^ 2 / (1 + tau ^ 2))
        have hsub := hf.sub hmul
        simpa only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] using hsub
      have hRint : Integrable (fun p : Vec d × Vec d =>
          p.1 - (tau ^ 2 / (1 + tau ^ 2)) • (p.1 + p.2)) (ν₁.prod ν₂) :=
        MeasureTheory.integrable_pi_iff.mpr hRcoordInt
      have hRcoordMean : ∀ j : Fin d,
          ∫ p : Vec d × Vec d,
            (p.1 - (tau ^ 2 / (1 + tau ^ 2)) • (p.1 + p.2)) j ∂(ν₁.prod ν₂) = 0 := by
        intro j
        have hf := (hfstProd j).1
        have hs := (hsndProd j).1
        have hsum := hf.add hs
        have hmul := hsum.const_mul (tau ^ 2 / (1 + tau ^ 2))
        have hI : ∫ p : Vec d × Vec d,
            (p.1 j - (tau ^ 2 / (1 + tau ^ 2)) * (p.1 j + p.2 j))
            ∂(ν₁.prod ν₂) =
            (∫ p : Vec d × Vec d, p.1 j ∂(ν₁.prod ν₂)) -
              ∫ p : Vec d × Vec d,
                (tau ^ 2 / (1 + tau ^ 2)) * (p.1 j + p.2 j)
                ∂(ν₁.prod ν₂) := by
          simpa only [Pi.sub_apply] using MeasureTheory.integral_sub hf hmul
        have hI2 : ∫ p : Vec d × Vec d,
            (tau ^ 2 / (1 + tau ^ 2)) * (p.1 j + p.2 j)
            ∂(ν₁.prod ν₂) =
            (tau ^ 2 / (1 + tau ^ 2)) *
              ∫ p : Vec d × Vec d, p.1 j + p.2 j ∂(ν₁.prod ν₂) :=
          MeasureTheory.integral_const_mul _ _
        have hI3 : ∫ p : Vec d × Vec d, p.1 j + p.2 j ∂(ν₁.prod ν₂) =
            (∫ p : Vec d × Vec d, p.1 j ∂(ν₁.prod ν₂)) +
              ∫ p : Vec d × Vec d, p.2 j ∂(ν₁.prod ν₂) :=
          MeasureTheory.integral_add hf hs
        have hcalc : ∫ p : Vec d × Vec d,
            (p.1 j - (tau ^ 2 / (1 + tau ^ 2)) * (p.1 j + p.2 j))
            ∂(ν₁.prod ν₂) = 0 := by
          rw [hI, hI2, hI3, (hfstProd j).2, (hsndProd j).2]
          ring
        simpa only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] using hcalc
      have hmeanVec : ∫ p : Vec d × Vec d,
          (p.1 - (tau ^ 2 / (1 + tau ^ 2)) • (p.1 + p.2)) ∂(ν₁.prod ν₂) = 0 := by
        ext j
        rw [Pi.zero_apply]
        let Lj : Vec d →L[ℝ] ℝ := ContinuousLinearMap.proj j
        have hcomm := ContinuousLinearMap.integral_comp_comm (L := Lj) hRint
        have hLj : Lj (∫ p : Vec d × Vec d,
            (p.1 - (tau ^ 2 / (1 + tau ^ 2)) • (p.1 + p.2))
            ∂(ν₁.prod ν₂)) =
            (∫ p : Vec d × Vec d,
              (p.1 - (tau ^ 2 / (1 + tau ^ 2)) • (p.1 + p.2))
              ∂(ν₁.prod ν₂)) j := rfl
        rw [← hLj, ← hcomm]
        simpa [Lj] using hRcoordMean j
      exact hmeanVec
  /- @proof-region region.target-node.session.c3ba578f7e7d9dcf end -/

end Statlib.Imported

