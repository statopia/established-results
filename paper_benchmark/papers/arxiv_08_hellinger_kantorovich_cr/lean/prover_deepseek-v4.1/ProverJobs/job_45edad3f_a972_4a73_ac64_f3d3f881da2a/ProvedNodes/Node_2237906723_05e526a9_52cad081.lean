import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem rg_derivative_estimates_ae_05e526a9 : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (G : (Fin n → DataSpace d) → ℝ)
    (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ HasCompactSupport G),
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (μ : ℝ → Measure (DataSpace d))
        (hμ : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ t))
        (ψ ψtilde : ℝ → DataSpace d → ℝ)
        (gsrc : ℝ → ℝ)
        (hgsrc_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ gsrc t)
        (hgsrc_int : Integrable gsrc (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (H : ℕ → (Fin n → DataSpace d) → ℝ)
        (hH : ∀ k : ℕ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (H k) ∧ HasCompactSupport (H k))
        (hHval : ∀ (k : ℕ) (z : Fin n → DataSpace d),
          |G z - H k z| ≤ (1 : ℝ) / ((k : ℝ) + 1))
        (hHgrad : ∀ (k : ℕ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
          |pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a -
            pderiv (fun y : DataSpace d => H k (Function.update z i y)) (z i) a| ≤
              (1 : ℝ) / ((k : ℝ) + 1))
        (hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          LocallyLipschitz (ψtilde t) ∧
          (ψ t =ᵐ[μ t] ψtilde t) ∧
          Integrable (fun x : DataSpace d =>
            lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) (μ t) ∧
          (∫ x : DataSpace d,
            (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) ∂(μ t)) ≤ gsrc t),
        let R_G : ℝ → ℝ := fun t =>
          (1 - lam) * (∫ z : Fin n → DataSpace d,
            (∑ i : Fin n,
              gradInner (fun y : DataSpace d => G (Function.update z i y))
                (ψtilde t) (z i))
            ∂(Measure.pi (fun _ : Fin n => μ t))) +
          lam * (∫ z : Fin n → DataSpace d,
            (G z * ∑ i : Fin n, ψ t (z i))
            ∂(Measure.pi (fun _ : Fin n => μ t)));
        let R_k : ℕ → ℝ → ℝ := fun k t =>
          (1 - lam) * (∫ z : Fin n → DataSpace d,
            (∑ i : Fin n,
              gradInner (fun y : DataSpace d => H k (Function.update z i y))
                (ψtilde t) (z i))
            ∂(Measure.pi (fun _ : Fin n => μ t))) +
          lam * (∫ z : Fin n → DataSpace d,
            (H k z * ∑ i : Fin n, ψ t (z i))
            ∂(Measure.pi (fun _ : Fin n => μ t)));
        ∃ E : Set ℝ, E ⊆ Set.Icc (0 : ℝ) 1 ∧
          (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ E) ∧
          (∀ t ∈ E,
            (0 < lam → Integrable (fun z : Fin n → DataSpace d =>
                G z * ∑ i : Fin n, ψ t (z i))
              (Measure.pi (fun _ : Fin n => μ t))) ∧
            (lam < 1 → Integrable (fun z : Fin n → DataSpace d =>
                ∑ i : Fin n,
                  gradInner (fun y : DataSpace d => G (Function.update z i y))
                    (ψtilde t) (z i))
              (Measure.pi (fun _ : Fin n => μ t))) ∧
            (∀ k : ℕ,
              (0 < lam → Integrable (fun z : Fin n → DataSpace d =>
                  H k z * ∑ i : Fin n, ψ t (z i))
                (Measure.pi (fun _ : Fin n => μ t))) ∧
              (lam < 1 → Integrable (fun z : Fin n → DataSpace d =>
                  ∑ i : Fin n,
                    gradInner (fun y : DataSpace d => H k (Function.update z i y))
                      (ψtilde t) (z i))
                (Measure.pi (fun _ : Fin n => μ t))) ∧
              |R_G t| ≤ C * Real.sqrt (gsrc t) ∧
              |R_k k t - R_G t| ≤ (C / ((k : ℝ) + 1)) * Real.sqrt (gsrc t))) ∧
          Integrable (fun t : ℝ => Real.sqrt (gsrc t))
            (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  /- @proof-region region.target-node.session.6b1fef050634a6ff begin -/
  intro d n hn lam hlam0 hlam1 G hG
  obtain ⟨M0, hM0⟩ := hG.2.exists_bound_of_continuous hG.1.continuous
  have hM0_nonneg : 0 ≤ M0 := le_trans (norm_nonneg (G 0)) (hM0 0)
  have hM1_exists : ∃ M1 : ℝ, 0 ≤ M1 ∧
      ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        |pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a| ≤ M1 := by
    have hfderiv_cont : Continuous (fderiv ℝ G) :=
      hG.1.continuous_fderiv (by simp)
    obtain ⟨B, hB⟩ := (hG.2.fderiv ℝ).exists_bound_of_continuous hfderiv_cont
    have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
    refine ⟨B, hB_nonneg, ?_⟩
    intro z i a
    let Li : DataSpace d →L[ℝ] (Fin n → DataSpace d) :=
      ContinuousLinearMap.pi (fun j : Fin n =>
        if j = i then ContinuousLinearMap.id ℝ (DataSpace d) else 0)
    have hupd : HasFDerivAt (fun y : DataSpace d => Function.update z i y) Li (z i) := by
      have hlin := (Li.hasFDerivAt (x := z i)).const_add
        (Function.update z i (0 : DataSpace d))
      convert hlin using 1
      ext y j
      by_cases hj : j = i <;> simp [Li, Function.update, hj]
    have hGdiff : DifferentiableAt ℝ G z := (hG.1.differentiable (by simp)) z
    have hGderiv : HasFDerivAt G (fderiv ℝ G z) (Function.update z i (z i)) := by
      simpa using hGdiff.hasFDerivAt
    have hcomp := HasFDerivAt.comp (x := z i) hGderiv hupd
    have hfder : fderiv ℝ (fun y : DataSpace d => G (Function.update z i y)) (z i) =
        (fderiv ℝ G z).comp Li := by
      simpa using hcomp.fderiv
    have hLi_norm : ‖Li (Pi.single a (1 : ℝ) : DataSpace d)‖ ≤ 1 := by
      have hLi_eq : Li (Pi.single a (1 : ℝ) : DataSpace d) =
          (Pi.single i (Pi.single a (1 : ℝ) : DataSpace d) : Fin n → DataSpace d) := by
        ext j
        by_cases hj : j = i <;> simp [Li, ContinuousLinearMap.coe_pi', Pi.single, hj]
      rw [hLi_eq, Pi.norm_single, Pi.norm_single]
      norm_num
    rw [pderiv, hfder, ContinuousLinearMap.comp_apply]
    calc
      |(fderiv ℝ G z) (Li (Pi.single a (1 : ℝ) : DataSpace d))|
          = ‖(fderiv ℝ G z) (Li (Pi.single a (1 : ℝ) : DataSpace d))‖ := by
              rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ G z‖ * ‖Li (Pi.single a (1 : ℝ) : DataSpace d)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * 1 := by
            exact mul_le_mul (hB z) hLi_norm (norm_nonneg _) hB_nonneg
      _ = B := mul_one B
  obtain ⟨M1, hM1_nonneg, hM1⟩ := hM1_exists
  let C : ℝ := (n : ℝ) * (M0 + M1 + (d : ℝ) + M1 * (d : ℝ) + 1)
  have hC_nonneg : 0 ≤ C := by
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hM1d : 0 ≤ M1 * (d : ℝ) := mul_nonneg hM1_nonneg hd
    have hsum : 0 ≤ M0 + M1 + (d : ℝ) + M1 * (d : ℝ) + 1 := by linarith
    exact mul_nonneg (Nat.cast_nonneg n) hsum
  refine ⟨C, hC_nonneg, ?_⟩
  intro μ hμ ψ ψtilde gsrc hgsrc_nonneg hgsrc_int H hH hHval hHgrad hae
  dsimp only
  let E : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧
    (LocallyLipschitz (ψtilde t) ∧
      (ψ t =ᵐ[μ t] ψtilde t) ∧
      Integrable (fun x : DataSpace d =>
        lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) (μ t) ∧
      (∫ x : DataSpace d,
        (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) ∂(μ t)) ≤ gsrc t)}
  have hE_sub : E ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    exact ht.1
  have hE_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ E := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t hP ht
    exact ⟨ht, hP⟩
  have hsqrt_int : Integrable (fun t : ℝ => Real.sqrt (gsrc t))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have hsqrt_meas : AEStronglyMeasurable (fun t : ℝ => Real.sqrt (gsrc t))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hgsrc_int.aestronglyMeasurable
    have hdom_int : Integrable (fun t : ℝ => (1 : ℝ) + gsrc t)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      have hconst : Integrable (fun _ : ℝ => (1 : ℝ))
          (volume.restrict (Set.Icc (0 : ℝ) 1)) := integrable_const 1
      exact hconst.add hgsrc_int
    refine Integrable.mono hdom_int hsqrt_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hnonneg := hgsrc_nonneg t ht
    have h1 : 0 ≤ 1 + gsrc t := by linarith
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg h1]
    rw [Real.sqrt_le_iff]
    exact ⟨h1, by nlinarith [sq_nonneg (gsrc t)]⟩
  refine ⟨E, hE_sub, hE_ae, ?_, hsqrt_int⟩
  intro t ht
  have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ht.1
  haveI hprob_t : IsProbabilityMeasure (μ t) := hμ t htIcc
  obtain ⟨hLL, hEq, hEint, hEbound⟩ := ht.2
  have hgrad_nonneg : ∀ (f : DataSpace d → ℝ) (x : DataSpace d), 0 ≤ gradSq f x := by
    intro f x
    exact Finset.sum_nonneg (fun a _ => sq_nonneg (pderiv f x a))
  have hE_nonneg : ∀ x : DataSpace d,
      0 ≤ lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x := by
    intro x
    exact add_nonneg (mul_nonneg hlam0 (sq_nonneg _))
      (mul_nonneg (by linarith) (hgrad_nonneg _ _))
  have hpsi_cont : Continuous (ψtilde t) := hLL.continuous
  have htrue_int : Integrable (fun x : DataSpace d => lam * (ψtilde t x) ^ 2) (μ t) := by
    by_cases hlam_pos : 0 < lam
    · have hmeas_true : AEStronglyMeasurable
          (fun x : DataSpace d => lam * (ψtilde t x) ^ 2) (μ t) :=
        (continuous_const.mul (hpsi_cont.pow 2)).aestronglyMeasurable
      refine Integrable.mono hEint hmeas_true ?_
      filter_upwards with x
      have htrue_nonneg : 0 ≤ lam * (ψtilde t x) ^ 2 :=
        mul_nonneg hlam0 (sq_nonneg _)
      rw [Real.norm_of_nonneg htrue_nonneg, Real.norm_of_nonneg (hE_nonneg x)]
      have hrest : 0 ≤ (1 - lam) * gradSq (ψtilde t) x :=
        mul_nonneg (by linarith) (hgrad_nonneg _ _)
      linarith
    · have hlam_zero : lam = 0 := le_antisymm (le_of_not_gt hlam_pos) hlam0
      have hzero : (fun x : DataSpace d => lam * (ψtilde t x) ^ 2) = fun _ => 0 := by
        funext x
        simp [hlam_zero]
      rw [hzero]
      exact integrable_const (0 : ℝ)
  have hpsi2_int : 0 < lam → Integrable (fun x : DataSpace d => (ψtilde t x) ^ 2) (μ t) := by
    intro hlam_pos
    have hscaled := htrue_int.const_mul lam⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul] using hscaled
  have hrest_all_int : Integrable
      (fun x : DataSpace d => (1 - lam) * gradSq (ψtilde t) x) (μ t) := by
    have hsub := hEint.sub htrue_int
    have hsub_eq :
        ((fun x : DataSpace d =>
            lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) -
          fun x : DataSpace d => lam * (ψtilde t x) ^ 2) =
        fun x : DataSpace d => (1 - lam) * gradSq (ψtilde t) x := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rwa [hsub_eq] at hsub
  have hgradSq_int : lam < 1 → Integrable (fun x : DataSpace d => gradSq (ψtilde t) x) (μ t) := by
    intro hlam_lt
    have hpos : 0 < 1 - lam := sub_pos.mpr hlam_lt
    have hscaled := hrest_all_int.const_mul (1 - lam)⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] using hscaled
  have hcauchy : ∀ (f : DataSpace d → ℝ),
      AEStronglyMeasurable f (μ t) →
      Integrable (fun x : DataSpace d => f x ^ 2) (μ t) →
      Integrable (fun x : DataSpace d => |f x|) (μ t) ∧
      ∫ x : DataSpace d, |f x| ∂(μ t) ≤
        Real.sqrt (∫ x : DataSpace d, f x ^ 2 ∂(μ t)) := by
    intro f hf_meas hf2
    have hdom : Integrable (fun x : DataSpace d => (1 + f x ^ 2) / 2) (μ t) := by
      have hsum : Integrable (fun x : DataSpace d => (1 : ℝ) + f x ^ 2) (μ t) :=
        (integrable_const (1 : ℝ)).add hf2
      have hscaled := hsum.const_mul (1 / 2 : ℝ)
      convert hscaled using 1
      funext x
      ring
    have hf_abs : Integrable (fun x : DataSpace d => |f x|) (μ t) := by
      refine Integrable.mono hdom (continuous_abs.comp_aestronglyMeasurable hf_meas) ?_
      filter_upwards with x
      have hdom_nonneg : 0 ≤ (1 + f x ^ 2) / 2 := by nlinarith [sq_nonneg (f x)]
      rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg hdom_nonneg]
      have hsq_abs : |f x| ^ 2 = f x ^ 2 := sq_abs (f x)
      nlinarith [sq_nonneg (|f x| - 1)]
    refine ⟨hf_abs, ?_⟩
    let b : ℝ := ∫ x : DataSpace d, f x ^ 2 ∂(μ t)
    have hb_nonneg : 0 ≤ b := integral_nonneg (fun x => sq_nonneg (f x))
    change ∫ x : DataSpace d, |f x| ∂(μ t) ≤ Real.sqrt b
    by_cases hb_zero : b = 0
    · have hf2_ae_zero : (fun x : DataSpace d => f x ^ 2) =ᵐ[μ t] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg
          (fun x => sq_nonneg (f x)) hf2).mp hb_zero
      have hf_abs_ae_zero : (fun x : DataSpace d => |f x|) =ᵐ[μ t] 0 := by
        filter_upwards [hf2_ae_zero] with x hx
        change f x ^ 2 = 0 at hx
        have hfx_zero : f x = 0 := sq_eq_zero_iff.mp hx
        simp [hfx_zero]
      have habs_integral_zero : ∫ x : DataSpace d, |f x| ∂(μ t) = 0 := by
        have h := MeasureTheory.integral_congr_ae hf_abs_ae_zero
        simpa using h
      rw [habs_integral_zero, hb_zero, Real.sqrt_zero]
    · have hb_pos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hb_zero)
      have hsqrt_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
      have hL_int : Integrable
          (fun x : DataSpace d => 2 * Real.sqrt b * |f x|) (μ t) :=
        hf_abs.const_mul (2 * Real.sqrt b)
      have hR_int : Integrable (fun x : DataSpace d => f x ^ 2 + b) (μ t) :=
        hf2.add (integrable_const b)
      have hpoint : ∀ᵐ x ∂(μ t), 2 * Real.sqrt b * |f x| ≤ f x ^ 2 + b := by
        filter_upwards with x
        have hsq_abs : |f x| ^ 2 = f x ^ 2 := sq_abs (f x)
        nlinarith [sq_nonneg (|f x| - Real.sqrt b), Real.sq_sqrt hb_nonneg]
      have hineq := MeasureTheory.integral_mono_ae hL_int hR_int hpoint
      have hleft : ∫ x : DataSpace d, 2 * Real.sqrt b * |f x| ∂(μ t) =
          2 * Real.sqrt b * ∫ x : DataSpace d, |f x| ∂(μ t) := by
        rw [MeasureTheory.integral_const_mul]
      have hreal_univ : (μ t).real Set.univ = 1 := by simp
      have hright : ∫ x : DataSpace d, (f x ^ 2 + b) ∂(μ t) = b + b := by
        rw [MeasureTheory.integral_add hf2 (integrable_const b),
          MeasureTheory.integral_const, hreal_univ, one_smul]
      rw [hleft, hright] at hineq
      have htarget : 2 * Real.sqrt b * Real.sqrt b = b + b := by
        nlinarith [Real.sq_sqrt hb_nonneg]
      have hineq' : 2 * Real.sqrt b * ∫ x : DataSpace d, |f x| ∂(μ t) ≤
          2 * Real.sqrt b * Real.sqrt b := by
        linarith
      have hpos : 0 < 2 * Real.sqrt b := by positivity
      exact le_of_mul_le_mul_left hineq' hpos
  let ν : Measure (Fin n → DataSpace d) := Measure.pi (fun _ : Fin n => μ t)
  have hmp : ∀ i : Fin n, MeasurePreserving (Function.eval i) ν (μ t) := by
    intro i
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => μ t) i
  have hcoord_int : ∀ (g : DataSpace d → ℝ), Integrable g (μ t) →
      ∀ i : Fin n, Integrable (fun z : Fin n → DataSpace d => g (z i)) ν := by
    intro g hg i
    exact ((hmp i).integrable_comp hg.aestronglyMeasurable).mpr hg
  have hcoord_integral : ∀ (g : DataSpace d → ℝ), Integrable g (μ t) →
      ∀ i : Fin n, ∫ z : Fin n → DataSpace d, g (z i) ∂ν = ∫ x : DataSpace d, g x ∂(μ t) := by
    intro g hg i
    have hmap : Measure.map (Function.eval i) ν = μ t := (hmp i).map_eq
    calc
      ∫ z : Fin n → DataSpace d, g (z i) ∂ν =
          ∫ z : Fin n → DataSpace d, g (Function.eval i z) ∂ν := rfl
      _ = ∫ y : DataSpace d, g y ∂(Measure.map (Function.eval i) ν) := by
          exact (MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
            (by simpa [hmap] using hg.aestronglyMeasurable)).symm
      _ = ∫ y : DataSpace d, g y ∂(μ t) := by rw [hmap]
  have hcoord_eq : ∀ i : Fin n,
      (fun z : Fin n → DataSpace d => ψ t (z i)) =ᵐ[ν]
        (fun z : Fin n → DataSpace d => ψtilde t (z i)) := by
    intro i
    have hnull : (μ t) {x : DataSpace d | ψ t x ≠ ψtilde t x} = 0 := by
      have hEq_ae : ∀ᵐ x ∂(μ t), ψ t x = ψtilde t x := hEq
      rwa [ae_iff] at hEq_ae
    have hpre := MeasureTheory.Measure.pi_eval_preimage_null
      (fun _ : Fin n => μ t) (i := i) hnull
    rw [Filter.EventuallyEq, ae_iff]
    simpa [Function.eval, Function.comp_def] using hpre
  have hpsi_cs : 0 < lam →
      Integrable (fun x : DataSpace d => |ψtilde t x|) (μ t) ∧
      ∫ x : DataSpace d, |ψtilde t x| ∂(μ t) ≤
        Real.sqrt (∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t)) := by
    intro hlam_pos
    exact hcauchy (ψtilde t) hpsi_cont.aestronglyMeasurable (hpsi2_int hlam_pos)
  have hgrad_sqrt_cs : lam < 1 →
      Integrable (fun x : DataSpace d => Real.sqrt (gradSq (ψtilde t) x)) (μ t) ∧
      ∫ x : DataSpace d, Real.sqrt (gradSq (ψtilde t) x) ∂(μ t) ≤
        Real.sqrt (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) := by
    intro hlam_lt
    have hgrad_mu := hgradSq_int hlam_lt
    have hgrad_meas : AEStronglyMeasurable
        (fun x : DataSpace d => Real.sqrt (gradSq (ψtilde t) x)) (μ t) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hgrad_mu.aestronglyMeasurable
    have hsqrt_sq_int : Integrable
        (fun x : DataSpace d => (Real.sqrt (gradSq (ψtilde t) x)) ^ 2) (μ t) := by
      convert hgrad_mu using 1
      funext x
      rw [Real.sq_sqrt (hgrad_nonneg (ψtilde t) x)]
    have hres := hcauchy (fun x : DataSpace d => Real.sqrt (gradSq (ψtilde t) x))
      hgrad_meas hsqrt_sq_int
    refine ⟨?_, ?_⟩
    · simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using hres.1
    · have hres2 := hres.2
      have hleft : ∫ x : DataSpace d, |(fun x : DataSpace d =>
            Real.sqrt (gradSq (ψtilde t) x)) x| ∂(μ t) =
          ∫ x : DataSpace d, Real.sqrt (gradSq (ψtilde t) x) ∂(μ t) := by
        congr 1
        funext x
        exact abs_of_nonneg (Real.sqrt_nonneg _)
      have hright : ∫ x : DataSpace d, (fun x : DataSpace d =>
            Real.sqrt (gradSq (ψtilde t) x)) x ^ 2 ∂(μ t) =
          ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t) := by
        congr 1
        funext x
        exact Real.sq_sqrt (hgrad_nonneg (ψtilde t) x)
      rw [hleft, hright] at hres2
      exact hres2
  have hpder_meas : ∀ a : Fin d,
      Measurable (fun x : DataSpace d => pderiv (ψtilde t) x a) := by
    intro a
    have hfder_meas : Measurable (fderiv ℝ (ψtilde t)) := measurable_fderiv ℝ _
    have heval : Continuous (fun L : DataSpace d →L[ℝ] ℝ =>
        L (Pi.single a (1 : ℝ) : DataSpace d)) := by
      fun_prop
    exact heval.measurable.comp hfder_meas
  have hpder_le_sqrt : ∀ (x : DataSpace d) (a : Fin d),
      |pderiv (ψtilde t) x a| ≤ Real.sqrt (gradSq (ψtilde t) x) := by
    intro x a
    have hsq_le : (pderiv (ψtilde t) x a) ^ 2 ≤ gradSq (ψtilde t) x := by
      exact Finset.single_le_sum (fun b _ => sq_nonneg (pderiv (ψtilde t) x b))
        (Finset.mem_univ a)
    have hsqrt_le := Real.sqrt_le_sqrt hsq_le
    simpa [Real.sqrt_sq_eq_abs] using hsqrt_le
  have hpder_update_eq : ∀ (F : (Fin n → DataSpace d) → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F →
      ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a =
          fderiv ℝ F z (Pi.single i (Pi.single a (1 : ℝ) : DataSpace d) :
            Fin n → DataSpace d) := by
    intro F hF z i a
    let Li : DataSpace d →L[ℝ] (Fin n → DataSpace d) :=
      ContinuousLinearMap.pi (fun j : Fin n =>
        if j = i then ContinuousLinearMap.id ℝ (DataSpace d) else 0)
    have hupd : HasFDerivAt (fun y : DataSpace d => Function.update z i y) Li (z i) := by
      have hlin := (Li.hasFDerivAt (x := z i)).const_add
        (Function.update z i (0 : DataSpace d))
      convert hlin using 1
      ext y j
      by_cases hj : j = i <;> simp [Li, Function.update, hj]
    have hFdiff : DifferentiableAt ℝ F z := (hF.differentiable (by simp)) z
    have hFderiv : HasFDerivAt F (fderiv ℝ F z) (Function.update z i (z i)) := by
      simpa using hFdiff.hasFDerivAt
    have hcomp := HasFDerivAt.comp (x := z i) hFderiv hupd
    have hfder : fderiv ℝ (fun y : DataSpace d => F (Function.update z i y)) (z i) =
        (fderiv ℝ F z).comp Li := by
      simpa using hcomp.fderiv
    have hLi_eq : Li (Pi.single a (1 : ℝ) : DataSpace d) =
        (Pi.single i (Pi.single a (1 : ℝ) : DataSpace d) : Fin n → DataSpace d) := by
      ext j
      by_cases hj : j = i <;> simp [Li, ContinuousLinearMap.coe_pi', Pi.single, hj]
    rw [pderiv, hfder, ContinuousLinearMap.comp_apply, hLi_eq]
  have hpder_update_cont : ∀ (F : (Fin n → DataSpace d) → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F →
      ∀ (i : Fin n) (a : Fin d), Continuous (fun z : Fin n → DataSpace d =>
        pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a) := by
    intro F hF i a
    have hFder_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
    have heval : Continuous (fun L : (Fin n → DataSpace d) →L[ℝ] ℝ =>
        L (Pi.single i (Pi.single a (1 : ℝ) : DataSpace d) :
          Fin n → DataSpace d)) := by
      fun_prop
    have hcomp := heval.comp hFder_cont
    convert hcomp using 1
    funext z
    exact hpder_update_eq F hF z i a
  have hsum_psi_ae : (fun z : Fin n → DataSpace d => ∑ i : Fin n, ψ t (z i)) =ᵐ[ν]
      (fun z : Fin n → DataSpace d => ∑ i : Fin n, ψtilde t (z i)) := by
    classical
    have hall : ∀ s : Finset (Fin n),
        (fun z : Fin n → DataSpace d => ∑ i ∈ s, ψ t (z i)) =ᵐ[ν]
          (fun z : Fin n → DataSpace d => ∑ i ∈ s, ψtilde t (z i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          filter_upwards [hcoord_eq a, ih] with z hza hzs
          simp [Finset.sum_insert ha, hza, hzs]
    simpa using hall Finset.univ
  have hsum_tilde_cont : Continuous
      (fun z : Fin n → DataSpace d => ∑ i : Fin n, ψtilde t (z i)) := by
    exact continuous_finset_sum Finset.univ (fun i _ =>
      hpsi_cont.comp (continuous_apply i))
  have hprod_tilde_cont : Continuous
      (fun z : Fin n → DataSpace d => G z * ∑ i : Fin n, ψtilde t (z i)) :=
    hG.1.continuous.mul hsum_tilde_cont
  have hsum_prod_ae : (fun z : Fin n → DataSpace d =>
        G z * ∑ i : Fin n, ψ t (z i)) =ᵐ[ν]
      (fun z : Fin n → DataSpace d => G z * ∑ i : Fin n, ψtilde t (z i)) := by
    filter_upwards [hsum_psi_ae] with z hz
    rw [hz]
  have hvalue_G : 0 < lam →
      Integrable (fun z : Fin n → DataSpace d =>
          G z * ∑ i : Fin n, ψ t (z i)) ν ∧
      |∫ z : Fin n → DataSpace d,
          G z * ∑ i : Fin n, ψ t (z i) ∂ν| ≤
        (n : ℝ) * M0 *
          Real.sqrt (∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t)) := by
    intro hlam_pos
    have hpsi_mu := hpsi_cs hlam_pos
    have hcoord_abs : ∀ i : Fin n, Integrable
        (fun z : Fin n → DataSpace d => |ψtilde t (z i)|) ν :=
      fun i => hcoord_int _ hpsi_mu.1 i
    have hsum_abs : Integrable
        (fun z : Fin n → DataSpace d => ∑ i : Fin n, |ψtilde t (z i)|) ν :=
      MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => hcoord_abs i)
    have hdom_int : Integrable
        (fun z : Fin n → DataSpace d => M0 * ∑ i : Fin n, |ψtilde t (z i)|) ν :=
      hsum_abs.const_mul M0
    have hsum_nonneg : ∀ z : Fin n → DataSpace d,
        0 ≤ M0 * ∑ i : Fin n, |ψtilde t (z i)| := by
      intro z
      exact mul_nonneg hM0_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _))
    have habs_le_ae : ∀ᵐ z ∂ν,
        |G z * ∑ i : Fin n, ψ t (z i)| ≤ M0 * ∑ i : Fin n, |ψtilde t (z i)| := by
      filter_upwards [hsum_psi_ae] with z hz
      rw [hz, abs_mul]
      calc
        |G z| * |∑ i : Fin n, ψtilde t (z i)|
            ≤ |G z| * ∑ i : Fin n, |ψtilde t (z i)| := by
                exact mul_le_mul_of_nonneg_left
                  (Finset.abs_sum_le_sum_abs (fun i => ψtilde t (z i)) Finset.univ)
                  (abs_nonneg _)
        _ ≤ M0 * ∑ i : Fin n, |ψtilde t (z i)| := by
                exact mul_le_mul_of_nonneg_right
                  (by simpa [Real.norm_eq_abs] using hM0 z)
                  (Finset.sum_nonneg (fun i _ => abs_nonneg _))
    have hprod_aesm : AEStronglyMeasurable
        (fun z : Fin n → DataSpace d => G z * ∑ i : Fin n, ψ t (z i)) ν :=
      ⟨_, hprod_tilde_cont.stronglyMeasurable, hsum_prod_ae⟩
    have hprod_int : Integrable
        (fun z : Fin n → DataSpace d => G z * ∑ i : Fin n, ψ t (z i)) ν := by
      refine Integrable.mono hdom_int hprod_aesm ?_
      filter_upwards [habs_le_ae] with z hz
      rw [Real.norm_of_nonneg (hsum_nonneg z)]
      exact hz
    refine ⟨hprod_int, ?_⟩
    calc
        |∫ z : Fin n → DataSpace d, G z * ∑ i : Fin n, ψ t (z i) ∂ν|
            ≤ ∫ z : Fin n → DataSpace d,
                |G z * ∑ i : Fin n, ψ t (z i)| ∂ν := by
              simpa [Real.norm_eq_abs] using
                MeasureTheory.norm_integral_le_integral_norm
                  (fun z : Fin n → DataSpace d => G z * ∑ i : Fin n, ψ t (z i))
        _ ≤ ∫ z : Fin n → DataSpace d,
              M0 * ∑ i : Fin n, |ψtilde t (z i)| ∂ν :=
              MeasureTheory.integral_mono_ae hprod_int.abs hdom_int habs_le_ae
        _ = M0 * ∫ z : Fin n → DataSpace d,
              ∑ i : Fin n, |ψtilde t (z i)| ∂ν := by
              rw [MeasureTheory.integral_const_mul]
        _ = M0 * ∑ i : Fin n,
              ∫ z : Fin n → DataSpace d, |ψtilde t (z i)| ∂ν := by
              rw [MeasureTheory.integral_finset_sum Finset.univ
                (fun i _ => hcoord_abs i)]
        _ = M0 * ∑ i : Fin n,
              ∫ x : DataSpace d, |ψtilde t x| ∂(μ t) := by
              congr 1
              exact Finset.sum_congr rfl (fun i _ =>
                hcoord_integral _ hpsi_mu.1 i)
        _ ≤ M0 * ∑ i : Fin n,
              Real.sqrt (∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t)) := by
              apply mul_le_mul_of_nonneg_left _ hM0_nonneg
              exact Finset.sum_le_sum (fun i _ => hpsi_mu.2)
        _ = (n : ℝ) * M0 *
              Real.sqrt (∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t)) := by
              simp [mul_comm, mul_left_comm, mul_assoc]
  have hgrad_bound : ∀ (F : (Fin n → DataSpace d) → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F → ∀ K : ℝ, 0 ≤ K →
      (∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| ≤ K) →
      lam < 1 →
      Integrable (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradInner (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde t) (z i)) ν ∧
      |∫ z : Fin n → DataSpace d,
          (∑ i : Fin n,
            gradInner (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde t) (z i)) ∂ν| ≤
        (n : ℝ) * (d : ℝ) * K *
          Real.sqrt (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) := by
    intro F hF K hK_nonneg hK_bound hlam_lt
    have hgrad_mu := hgrad_sqrt_cs hlam_lt
    have hcoord_sqrt : ∀ i : Fin n, Integrable
        (fun z : Fin n → DataSpace d => Real.sqrt (gradSq (ψtilde t) (z i))) ν :=
      fun i => hcoord_int _ hgrad_mu.1 i
    have hsum_sqrt : Integrable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n, Real.sqrt (gradSq (ψtilde t) (z i))) ν :=
      MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => hcoord_sqrt i)
    have hconst_nonneg : 0 ≤ (d : ℝ) * K :=
      mul_nonneg (Nat.cast_nonneg d) hK_nonneg
    have hdom_int : Integrable
        (fun z : Fin n → DataSpace d =>
          ((d : ℝ) * K) * ∑ i : Fin n,
            Real.sqrt (gradSq (ψtilde t) (z i))) ν :=
      hsum_sqrt.const_mul ((d : ℝ) * K)
    have hmeas_term : ∀ i : Fin n, Measurable
        (fun z : Fin n → DataSpace d =>
          gradInner (fun y : DataSpace d => F (Function.update z i y))
            (ψtilde t) (z i)) := by
      intro i
      simp only [gradInner]
      exact Finset.measurable_sum Finset.univ (fun a _ =>
        (hpder_update_cont F hF i a).measurable.mul
          ((hpder_meas a).comp (measurable_pi_apply i)))
    have hmeas_fun : Measurable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradInner (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde t) (z i)) :=
      Finset.measurable_sum Finset.univ (fun i _ => hmeas_term i)
    have hpoint_abs : ∀ z : Fin n → DataSpace d,
        |∑ i : Fin n,
            gradInner (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde t) (z i)| ≤
          ((d : ℝ) * K) * ∑ i : Fin n,
            Real.sqrt (gradSq (ψtilde t) (z i)) := by
      intro z
      calc
        |∑ i : Fin n,
            gradInner (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde t) (z i)|
            ≤ ∑ i : Fin n,
                |gradInner (fun y : DataSpace d => F (Function.update z i y))
                  (ψtilde t) (z i)| :=
              Finset.abs_sum_le_sum_abs _ Finset.univ
        _ ≤ ∑ i : Fin n, ((d : ℝ) * K) *
              Real.sqrt (gradSq (ψtilde t) (z i)) := by
              apply Finset.sum_le_sum
              intro i _
              unfold gradInner
              calc
                |∑ a : Fin d,
                    pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a *
                      pderiv (ψtilde t) (z i) a|
                    ≤ ∑ a : Fin d,
                        |pderiv (fun y : DataSpace d =>
                            F (Function.update z i y)) (z i) a *
                          pderiv (ψtilde t) (z i) a| :=
                      Finset.abs_sum_le_sum_abs _ Finset.univ
                _ ≤ ∑ _a : Fin d, K * Real.sqrt (gradSq (ψtilde t) (z i)) := by
                    apply Finset.sum_le_sum
                    intro a _
                    rw [abs_mul]
                    exact mul_le_mul (hK_bound z i a)
                      (hpder_le_sqrt (z i) a) (abs_nonneg _) hK_nonneg
                _ = (d : ℝ) * K * Real.sqrt (gradSq (ψtilde t) (z i)) := by
                    simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ = ((d : ℝ) * K) * ∑ i : Fin n,
              Real.sqrt (gradSq (ψtilde t) (z i)) := by
              rw [Finset.mul_sum]
    have hdom_nonneg : ∀ z : Fin n → DataSpace d,
        0 ≤ ((d : ℝ) * K) * ∑ i : Fin n,
          Real.sqrt (gradSq (ψtilde t) (z i)) := by
      intro z
      exact mul_nonneg hconst_nonneg
        (Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _))
    have hfun_int : Integrable
        (fun z : Fin n → DataSpace d =>
          ∑ i : Fin n,
            gradInner (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde t) (z i)) ν := by
      refine Integrable.mono hdom_int hmeas_fun.aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (hdom_nonneg z)]
      exact hpoint_abs z
    refine ⟨hfun_int, ?_⟩
    calc
      |∫ z : Fin n → DataSpace d,
          (∑ i : Fin n,
            gradInner (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde t) (z i)) ∂ν|
          ≤ ∫ z : Fin n → DataSpace d,
              |∑ i : Fin n,
                gradInner (fun y : DataSpace d => F (Function.update z i y))
                  (ψtilde t) (z i)| ∂ν := by
            simpa [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm
                (fun z : Fin n → DataSpace d =>
                  ∑ i : Fin n,
                    gradInner (fun y : DataSpace d => F (Function.update z i y))
                      (ψtilde t) (z i))
      _ ≤ ∫ z : Fin n → DataSpace d,
            ((d : ℝ) * K) * ∑ i : Fin n,
              Real.sqrt (gradSq (ψtilde t) (z i)) ∂ν := by
            refine MeasureTheory.integral_mono_ae hfun_int.abs hdom_int ?_
            filter_upwards with z
            exact hpoint_abs z
      _ = ((d : ℝ) * K) * ∫ z : Fin n → DataSpace d,
            ∑ i : Fin n, Real.sqrt (gradSq (ψtilde t) (z i)) ∂ν := by
            rw [MeasureTheory.integral_const_mul]
      _ = ((d : ℝ) * K) * ∑ i : Fin n,
            ∫ z : Fin n → DataSpace d,
              Real.sqrt (gradSq (ψtilde t) (z i)) ∂ν := by
            rw [MeasureTheory.integral_finset_sum Finset.univ
              (fun i _ => hcoord_sqrt i)]
      _ = ((d : ℝ) * K) * ∑ i : Fin n,
            ∫ x : DataSpace d, Real.sqrt (gradSq (ψtilde t) x) ∂(μ t) := by
            congr 1
            exact Finset.sum_congr rfl (fun i _ =>
              hcoord_integral _ hgrad_mu.1 i)
      _ ≤ ((d : ℝ) * K) * ∑ i : Fin n,
            Real.sqrt (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) := by
            apply mul_le_mul_of_nonneg_left _ hconst_nonneg
            exact Finset.sum_le_sum (fun i _ => hgrad_mu.2)
      _ = (n : ℝ) * (d : ℝ) * K *
            Real.sqrt (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)) := by
            simp [mul_comm, mul_assoc]
  have hvalue_bound : ∀ (F : (Fin n → DataSpace d) → ℝ),
      Continuous F → ∀ K : ℝ, 0 ≤ K → (∀ z : Fin n → DataSpace d, |F z| ≤ K) →
      0 < lam →
      Integrable (fun z : Fin n → DataSpace d =>
          F z * ∑ i : Fin n, ψ t (z i)) ν ∧
      |∫ z : Fin n → DataSpace d,
          F z * ∑ i : Fin n, ψ t (z i) ∂ν| ≤
        (n : ℝ) * K *
          Real.sqrt (∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t)) := by
    intro F hFcont K hK_nonneg hK_bound hlam_pos
    have hpsi_mu := hpsi_cs hlam_pos
    have hcoord_abs : ∀ i : Fin n, Integrable
        (fun z : Fin n → DataSpace d => |ψtilde t (z i)|) ν :=
      fun i => hcoord_int _ hpsi_mu.1 i
    have hsum_abs : Integrable
        (fun z : Fin n → DataSpace d => ∑ i : Fin n, |ψtilde t (z i)|) ν :=
      MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => hcoord_abs i)
    have hdom_int : Integrable
        (fun z : Fin n → DataSpace d => K * ∑ i : Fin n, |ψtilde t (z i)|) ν :=
      hsum_abs.const_mul K
    have hdom_nonneg : ∀ z : Fin n → DataSpace d,
        0 ≤ K * ∑ i : Fin n, |ψtilde t (z i)| := by
      intro z
      exact mul_nonneg hK_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _))
    have habs_le_ae : ∀ᵐ z ∂ν,
        |F z * ∑ i : Fin n, ψ t (z i)| ≤ K * ∑ i : Fin n, |ψtilde t (z i)| := by
      filter_upwards [hsum_psi_ae] with z hz
      rw [hz, abs_mul]
      calc
        |F z| * |∑ i : Fin n, ψtilde t (z i)|
            ≤ |F z| * ∑ i : Fin n, |ψtilde t (z i)| :=
              mul_le_mul_of_nonneg_left
                (Finset.abs_sum_le_sum_abs (fun i => ψtilde t (z i)) Finset.univ)
                (abs_nonneg _)
        _ ≤ K * ∑ i : Fin n, |ψtilde t (z i)| :=
              mul_le_mul_of_nonneg_right (hK_bound z)
                (Finset.sum_nonneg (fun i _ => abs_nonneg _))
    have hprod_tilde_cont : Continuous
        (fun z : Fin n → DataSpace d => F z * ∑ i : Fin n, ψtilde t (z i)) :=
      hFcont.mul hsum_tilde_cont
    have hFprod_ae : (fun z : Fin n → DataSpace d =>
          F z * ∑ i : Fin n, ψ t (z i)) =ᵐ[ν]
        (fun z : Fin n → DataSpace d => F z * ∑ i : Fin n, ψtilde t (z i)) := by
      filter_upwards [hsum_psi_ae] with z hz
      rw [hz]
    have hprod_aesm : AEStronglyMeasurable
        (fun z : Fin n → DataSpace d =>
          F z * ∑ i : Fin n, ψ t (z i)) ν :=
      ⟨_, hprod_tilde_cont.stronglyMeasurable, hFprod_ae⟩
    have hprod_int : Integrable
        (fun z : Fin n → DataSpace d => F z * ∑ i : Fin n, ψ t (z i)) ν := by
      refine Integrable.mono hdom_int hprod_aesm ?_
      filter_upwards [habs_le_ae] with z hz
      rw [Real.norm_of_nonneg (hdom_nonneg z)]
      exact hz
    refine ⟨hprod_int, ?_⟩
    calc
      |∫ z : Fin n → DataSpace d, F z * ∑ i : Fin n, ψ t (z i) ∂ν|
          ≤ ∫ z : Fin n → DataSpace d,
              |F z * ∑ i : Fin n, ψ t (z i)| ∂ν := by
            simpa [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm
                (fun z : Fin n → DataSpace d =>
                  F z * ∑ i : Fin n, ψ t (z i))
      _ ≤ ∫ z : Fin n → DataSpace d,
            K * ∑ i : Fin n, |ψtilde t (z i)| ∂ν :=
            MeasureTheory.integral_mono_ae hprod_int.abs hdom_int habs_le_ae
      _ = K * ∫ z : Fin n → DataSpace d,
            ∑ i : Fin n, |ψtilde t (z i)| ∂ν := by
            rw [MeasureTheory.integral_const_mul]
      _ = K * ∑ i : Fin n,
            ∫ z : Fin n → DataSpace d, |ψtilde t (z i)| ∂ν := by
            rw [MeasureTheory.integral_finset_sum Finset.univ
              (fun i _ => hcoord_abs i)]
      _ = K * ∑ i : Fin n,
            ∫ x : DataSpace d, |ψtilde t x| ∂(μ t) := by
            congr 1
            exact Finset.sum_congr rfl (fun i _ =>
              hcoord_integral _ hpsi_mu.1 i)
      _ ≤ K * ∑ i : Fin n,
            Real.sqrt (∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t)) := by
            apply mul_le_mul_of_nonneg_left _ hK_nonneg
            exact Finset.sum_le_sum (fun i _ => hpsi_mu.2)
      _ = (n : ℝ) * K *
            Real.sqrt (∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t)) := by
            simp [mul_comm, mul_assoc]
  let A : ℝ := ∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t)
  let B : ℝ := ∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t)
  have hA_nonneg : 0 ≤ A := integral_nonneg (fun x => sq_nonneg (ψtilde t x))
  have hB_nonneg : 0 ≤ B := integral_nonneg (fun x => hgrad_nonneg (ψtilde t) x)
  have hInt_true : ∫ x : DataSpace d, lam * (ψtilde t x) ^ 2 ∂(μ t) = lam * A :=
    MeasureTheory.integral_const_mul lam (fun x : DataSpace d => (ψtilde t x) ^ 2)
  have hInt_rest : ∫ x : DataSpace d,
        (1 - lam) * gradSq (ψtilde t) x ∂(μ t) = (1 - lam) * B :=
    MeasureTheory.integral_const_mul (1 - lam) (fun x : DataSpace d => gradSq (ψtilde t) x)
  have hAB_bound : lam * A + (1 - lam) * B ≤ gsrc t := by
    have heq : ∫ x : DataSpace d,
          (lam * (ψtilde t x) ^ 2 + (1 - lam) * gradSq (ψtilde t) x) ∂(μ t) =
        lam * A + (1 - lam) * B := by
      rw [MeasureTheory.integral_add htrue_int hrest_all_int, hInt_true, hInt_rest]
    simpa [heq] using hEbound
  have hlam_sqrtA_le : 0 < lam → lam * Real.sqrt A ≤ Real.sqrt (gsrc t) := by
    intro hlam_pos
    have hrest_nonneg : 0 ≤ (1 - lam) * B :=
      mul_nonneg (by linarith) hB_nonneg
    have hlamA_le : lam * A ≤ gsrc t := by linarith
    have hgsrc_nonneg_t : 0 ≤ gsrc t := hgsrc_nonneg t htIcc
    have hlam_times_le : lam * gsrc t ≤ gsrc t :=
      (mul_le_mul_of_nonneg_right hlam1 hgsrc_nonneg_t).trans_eq (one_mul _)
    have hsqA_le : (lam * Real.sqrt A) ^ 2 ≤ gsrc t := by
      rw [mul_pow, Real.sq_sqrt hA_nonneg]
      have hident : lam ^ 2 * A = lam * (lam * A) := by ring
      rw [hident]
      exact (mul_le_mul_of_nonneg_left hlamA_le hlam0).trans hlam_times_le
    have hx_nonneg : 0 ≤ lam * Real.sqrt A :=
      mul_nonneg hlam0 (Real.sqrt_nonneg _)
    exact (Real.le_sqrt hx_nonneg hgsrc_nonneg_t).mpr hsqA_le
  have hcomp_sqrtB_le : lam < 1 →
      (1 - lam) * Real.sqrt B ≤ Real.sqrt (gsrc t) := by
    intro hlam_lt
    have hcomp_nonneg : 0 ≤ 1 - lam := by linarith
    have hval_nonneg : 0 ≤ lam * A := mul_nonneg hlam0 hA_nonneg
    have hcompB_le : (1 - lam) * B ≤ gsrc t := by linarith
    have hgsrc_nonneg_t : 0 ≤ gsrc t := hgsrc_nonneg t htIcc
    have hcomp_le_one : 1 - lam ≤ 1 := by linarith
    have hcomp_times_le : (1 - lam) * gsrc t ≤ gsrc t :=
      (mul_le_mul_of_nonneg_right hcomp_le_one hgsrc_nonneg_t).trans_eq (one_mul _)
    have hsqB_le : ((1 - lam) * Real.sqrt B) ^ 2 ≤ gsrc t := by
      rw [mul_pow, Real.sq_sqrt hB_nonneg]
      have hident : (1 - lam) ^ 2 * B = (1 - lam) * ((1 - lam) * B) := by ring
      rw [hident]
      exact (mul_le_mul_of_nonneg_left hcompB_le hcomp_nonneg).trans hcomp_times_le
    have hx_nonneg : 0 ≤ (1 - lam) * Real.sqrt B :=
      mul_nonneg hcomp_nonneg (Real.sqrt_nonneg _)
    exact (Real.le_sqrt hx_nonneg hgsrc_nonneg_t).mpr hsqB_le
  set RG : ℝ :=
    (1 - lam) * (∫ z : Fin n → DataSpace d,
      (∑ i : Fin n,
        gradInner (fun y : DataSpace d => G (Function.update z i y))
          (ψtilde t) (z i)) ∂(Measure.pi (fun _ : Fin n => μ t))) +
    lam * (∫ z : Fin n → DataSpace d,
      (G z * ∑ i : Fin n, ψ t (z i)) ∂(Measure.pi (fun _ : Fin n => μ t))) with hRG
  set Rk : ℕ → ℝ := fun k =>
    (1 - lam) * (∫ z : Fin n → DataSpace d,
      (∑ i : Fin n,
        gradInner (fun y : DataSpace d => H k (Function.update z i y))
          (ψtilde t) (z i)) ∂(Measure.pi (fun _ : Fin n => μ t))) +
    lam * (∫ z : Fin n → DataSpace d,
      (H k z * ∑ i : Fin n, ψ t (z i)) ∂(Measure.pi (fun _ : Fin n => μ t))) with hRk
  have hvalG_cond : 0 < lam →
      Integrable (fun z : Fin n → DataSpace d =>
        G z * ∑ i : Fin n, ψ t (z i)) ν :=
    fun hlam_pos => (hvalue_G hlam_pos).1
  have hgradG_cond : lam < 1 →
      Integrable (fun z : Fin n → DataSpace d =>
        ∑ i : Fin n,
          gradInner (fun y : DataSpace d => G (Function.update z i y))
            (ψtilde t) (z i)) ν :=
    fun hlam_lt =>
      (hgrad_bound G hG.1 M1 hM1_nonneg hM1 hlam_lt).1
  have hRG_bound : |RG| ≤ C * Real.sqrt (gsrc t) := by
    have hval_term : lam * |∫ z : Fin n → DataSpace d,
          G z * ∑ i : Fin n, ψ t (z i) ∂ν| ≤
        (n : ℝ) * M0 * Real.sqrt (gsrc t) := by
      by_cases hlam_pos : 0 < lam
      · have hVG := (hvalue_G hlam_pos).2
        calc
          lam * |∫ z : Fin n → DataSpace d,
              G z * ∑ i : Fin n, ψ t (z i) ∂ν|
              ≤ lam * ((n : ℝ) * M0 *
                  Real.sqrt (∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t))) :=
                mul_le_mul_of_nonneg_left hVG hlam0
          _ = ((n : ℝ) * M0) * (lam * Real.sqrt A) := by
                dsimp [A]
                ring
          _ ≤ ((n : ℝ) * M0) * Real.sqrt (gsrc t) := by
                apply mul_le_mul_of_nonneg_left
                  (hlam_sqrtA_le hlam_pos)
                exact mul_nonneg (Nat.cast_nonneg n) hM0_nonneg
      · have hlam_zero : lam = 0 := le_antisymm (le_of_not_gt hlam_pos) hlam0
        rw [hlam_zero]
        simpa using mul_nonneg
          (mul_nonneg (Nat.cast_nonneg n) hM0_nonneg) (Real.sqrt_nonneg (gsrc t))
    have hgrad_term : (1 - lam) * |∫ z : Fin n → DataSpace d,
          (∑ i : Fin n,
            gradInner (fun y : DataSpace d => G (Function.update z i y))
              (ψtilde t) (z i)) ∂ν| ≤
        (n : ℝ) * (d : ℝ) * M1 * Real.sqrt (gsrc t) := by
      by_cases hlam_lt : lam < 1
      · have hBG := (hgrad_bound G hG.1 M1 hM1_nonneg hM1 hlam_lt).2
        calc
          (1 - lam) * |∫ z : Fin n → DataSpace d,
              (∑ i : Fin n,
                gradInner (fun y : DataSpace d => G (Function.update z i y))
                  (ψtilde t) (z i)) ∂ν|
              ≤ (1 - lam) * ((n : ℝ) * (d : ℝ) * M1 *
                  Real.sqrt (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t))) :=
                mul_le_mul_of_nonneg_left hBG (by linarith)
          _ = ((n : ℝ) * (d : ℝ) * M1) *
                ((1 - lam) * Real.sqrt B) := by
                dsimp [B]
                ring
          _ ≤ ((n : ℝ) * (d : ℝ) * M1) * Real.sqrt (gsrc t) := by
                apply mul_le_mul_of_nonneg_left (hcomp_sqrtB_le hlam_lt)
                exact mul_nonneg
                  (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d)) hM1_nonneg
      · have hlam_one : lam = 1 := le_antisymm hlam1 (le_of_not_gt hlam_lt)
        rw [hlam_one]
        simpa using mul_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d)) hM1_nonneg)
          (Real.sqrt_nonneg (gsrc t))
    rw [hRG]
    calc
      |(1 - lam) * (∫ z : Fin n → DataSpace d,
            (∑ i : Fin n,
              gradInner (fun y : DataSpace d => G (Function.update z i y))
                (ψtilde t) (z i)) ∂ν) +
          lam * (∫ z : Fin n → DataSpace d,
            (G z * ∑ i : Fin n, ψ t (z i)) ∂ν)|
          ≤ |(1 - lam) * (∫ z : Fin n → DataSpace d,
              (∑ i : Fin n,
                gradInner (fun y : DataSpace d => G (Function.update z i y))
                  (ψtilde t) (z i)) ∂ν)| +
            |lam * (∫ z : Fin n → DataSpace d,
              (G z * ∑ i : Fin n, ψ t (z i)) ∂ν)| := abs_add_le _ _
      _ = (1 - lam) * |∫ z : Fin n → DataSpace d,
            (∑ i : Fin n,
              gradInner (fun y : DataSpace d => G (Function.update z i y))
                (ψtilde t) (z i)) ∂ν| +
          lam * |∫ z : Fin n → DataSpace d,
            (G z * ∑ i : Fin n, ψ t (z i)) ∂ν| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
      _ ≤ ((n : ℝ) * (d : ℝ) * M1) * Real.sqrt (gsrc t) +
            ((n : ℝ) * M0) * Real.sqrt (gsrc t) :=
            add_le_add hgrad_term hval_term
      _ = ((n : ℝ) * (M0 + (d : ℝ) * M1)) * Real.sqrt (gsrc t) := by ring
      _ ≤ C * Real.sqrt (gsrc t) := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg (gsrc t))
            have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
            have hinner : M0 + (d : ℝ) * M1 ≤
                M0 + M1 + (d : ℝ) + M1 * (d : ℝ) + 1 := by
              have hmd : 0 ≤ M1 * (d : ℝ) := mul_nonneg hM1_nonneg hd
              nlinarith [hM1_nonneg, hd, hmd]
            have := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n)
            simpa [C, mul_assoc, mul_left_comm, mul_comm] using this
  have hC_ge_nd : (n : ℝ) + (n : ℝ) * (d : ℝ) ≤ C := by
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hmd : 0 ≤ M1 * (d : ℝ) := mul_nonneg hM1_nonneg hd
    have hinner : (d : ℝ) + 1 ≤ M0 + M1 + (d : ℝ) + M1 * (d : ℝ) + 1 := by
      linarith [hM0_nonneg, hM1_nonneg, hmd]
    have := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n)
    calc
      (n : ℝ) + (n : ℝ) * (d : ℝ) = (n : ℝ) * ((d : ℝ) + 1) := by ring
      _ ≤ C := by simpa [C, mul_assoc, mul_left_comm, mul_comm] using this
  refine ⟨hvalG_cond, hgradG_cond, ?_⟩
  intro k
  let eps : ℝ := 1 / ((k : ℝ) + 1)
  have hden_pos : 0 < (k : ℝ) + 1 := by positivity
  have heps_nonneg : 0 ≤ eps := by dsimp [eps]; positivity
  have hH_bound : ∀ z : Fin n → DataSpace d, |H k z| ≤ M0 + eps := by
    intro z
    have htri : |H k z| ≤ |G z| + |G z - H k z| := by
      have hrew : H k z = G z - (G z - H k z) := by ring
      have hleft : G z + (-(G z - H k z)) = H k z := by
        rw [hrew]
        ring
      calc
        |H k z| = |G z + (-(G z - H k z))| := by rw [hleft]
        _ ≤ |G z| + |-(G z - H k z)| := abs_add_le _ _
        _ = |G z| + |G z - H k z| := by rw [abs_neg]
    have hdiff : |G z - H k z| ≤ eps := by simpa [eps] using hHval k z
    have hGle : |G z| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 z
    linarith
  have hH_value := hvalue_bound (H k) (hH k).1.continuous (M0 + eps)
    (add_nonneg hM0_nonneg heps_nonneg) hH_bound
  have hH_value_cond : 0 < lam →
      Integrable (fun z : Fin n → DataSpace d =>
        H k z * ∑ i : Fin n, ψ t (z i)) ν :=
    fun hlam_pos => (hH_value hlam_pos).1
  have hH_partial_bound : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      |pderiv (fun y : DataSpace d => H k (Function.update z i y)) (z i) a| ≤ M1 + eps := by
    intro z i a
    have hpG : |pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a| ≤ M1 :=
      hM1 z i a
    have hdiff : |pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a -
        pderiv (fun y : DataSpace d => H k (Function.update z i y)) (z i) a| ≤ eps := by
      simpa [eps] using hHgrad k z i a
    have hdiff' : |pderiv (fun y : DataSpace d => H k (Function.update z i y)) (z i) a -
        pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a| ≤ eps := by
      simpa [abs_sub_comm] using hdiff
    have htri : |pderiv (fun y : DataSpace d => H k (Function.update z i y)) (z i) a| ≤
        |pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a| +
          |pderiv (fun y : DataSpace d => H k (Function.update z i y)) (z i) a -
            pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a| := by
      have hadd := abs_add_le
        (pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a)
        (pderiv (fun y : DataSpace d => H k (Function.update z i y)) (z i) a -
          pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a)
      have hsum : pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a +
          (pderiv (fun y : DataSpace d => H k (Function.update z i y)) (z i) a -
            pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a) =
          pderiv (fun y : DataSpace d => H k (Function.update z i y)) (z i) a := by
        ring
      simpa [hsum] using hadd
    linarith
  have hH_grad := hgrad_bound (H k) (hH k).1 (M1 + eps)
    (add_nonneg hM1_nonneg heps_nonneg) hH_partial_bound
  have hH_grad_cond : lam < 1 →
      Integrable (fun z : Fin n → DataSpace d =>
        ∑ i : Fin n,
          gradInner (fun y : DataSpace d => H k (Function.update z i y))
            (ψtilde t) (z i)) ν :=
    fun hlam_lt => (hH_grad hlam_lt).1
  let F : (Fin n → DataSpace d) → ℝ := fun z => H k z - G z
  have hF_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := (hH k).1.sub hG.1
  have hF_cont : Continuous F := hF_cd.continuous
  have hF_val_bound : ∀ z : Fin n → DataSpace d, |F z| ≤ eps := by
    intro z
    simpa [F, eps, abs_sub_comm] using hHval k z
  have hF_value := hvalue_bound F hF_cont eps heps_nonneg hF_val_bound
  have hpder_diff_eq : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a =
        pderiv (fun y : DataSpace d => H k (Function.update z i y)) (z i) a -
          pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a := by
    intro z i a
    dsimp [F]
    rw [hpder_update_eq (fun z' : Fin n → DataSpace d => H k z' - G z') hF_cd z i a]
    rw [hpder_update_eq (H k) (hH k).1 z i a]
    rw [hpder_update_eq G hG.1 z i a]
    have hHdiff : DifferentiableAt ℝ (H k) z := ((hH k).1.differentiable (by simp)) z
    have hGdiff : DifferentiableAt ℝ G z := (hG.1.differentiable (by simp)) z
    have hsubder := hHdiff.hasFDerivAt.sub hGdiff.hasFDerivAt
    have hsubder_fun : HasFDerivAt (fun z' : Fin n → DataSpace d => H k z' - G z')
        (fderiv ℝ (H k) z - fderiv ℝ G z) z := by
      simpa [Pi.sub_apply] using hsubder
    rw [hsubder_fun.fderiv]
    simp
  have hF_partial_bound : ∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
      |pderiv (fun y : DataSpace d => F (Function.update z i y)) (z i) a| ≤ eps := by
    intro z i a
    rw [hpder_diff_eq z i a]
    have hdiff : |pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a -
        pderiv (fun y : DataSpace d => H k (Function.update z i y)) (z i) a| ≤ eps := by
      simpa [eps] using hHgrad k z i a
    simpa [abs_sub_comm] using hdiff
  have hF_grad := hgrad_bound F hF_cd eps heps_nonneg hF_partial_bound
  let IGgrad : ℝ := ∫ z : Fin n → DataSpace d,
    (∑ i : Fin n,
      gradInner (fun y : DataSpace d => G (Function.update z i y))
        (ψtilde t) (z i)) ∂ν
  let IGval : ℝ := ∫ z : Fin n → DataSpace d,
    G z * ∑ i : Fin n, ψ t (z i) ∂ν
  let IHgrad : ℝ := ∫ z : Fin n → DataSpace d,
    (∑ i : Fin n,
      gradInner (fun y : DataSpace d => H k (Function.update z i y))
        (ψtilde t) (z i)) ∂ν
  let IHval : ℝ := ∫ z : Fin n → DataSpace d,
    H k z * ∑ i : Fin n, ψ t (z i) ∂ν
  have hval_diff_term : lam * |IHval - IGval| ≤
      (n : ℝ) * eps * Real.sqrt (gsrc t) := by
    by_cases hlam_pos : 0 < lam
    · have hFres := hF_value hlam_pos
      have hHv := (hH_value hlam_pos).1
      have hGv := (hvalue_G hlam_pos).1
      have hIntEq : ∫ z : Fin n → DataSpace d,
            F z * ∑ i : Fin n, ψ t (z i) ∂ν = IHval - IGval := by
        have hsub := MeasureTheory.integral_sub hHv hGv
        dsimp [IHval, IGval, F]
        simpa [sub_mul] using hsub
      calc
        lam * |IHval - IGval| =
            lam * |∫ z : Fin n → DataSpace d,
              F z * ∑ i : Fin n, ψ t (z i) ∂ν| := by rw [hIntEq]
        _ ≤ lam * ((n : ℝ) * eps *
              Real.sqrt (∫ x : DataSpace d, (ψtilde t x) ^ 2 ∂(μ t))) :=
            mul_le_mul_of_nonneg_left hFres.2 hlam0
        _ = ((n : ℝ) * eps) * (lam * Real.sqrt A) := by
            dsimp [A]
            ring
        _ ≤ ((n : ℝ) * eps) * Real.sqrt (gsrc t) :=
            mul_le_mul_of_nonneg_left (hlam_sqrtA_le hlam_pos)
              (mul_nonneg (Nat.cast_nonneg n) heps_nonneg)
    · have hlam_zero : lam = 0 := le_antisymm (le_of_not_gt hlam_pos) hlam0
      rw [hlam_zero]
      simpa using mul_nonneg
        (mul_nonneg (Nat.cast_nonneg n) heps_nonneg) (Real.sqrt_nonneg (gsrc t))
  have hgrad_diff_term : (1 - lam) * |IHgrad - IGgrad| ≤
      ((n : ℝ) * (d : ℝ) * eps) * Real.sqrt (gsrc t) := by
    by_cases hlam_lt : lam < 1
    · have hFgRes := hF_grad hlam_lt
      have hHgI := (hH_grad hlam_lt).1
      have hGgI := (hgrad_bound G hG.1 M1 hM1_nonneg hM1 hlam_lt).1
      have hFgrad_pointwise : ∀ z : Fin n → DataSpace d,
          (∑ i : Fin n,
            gradInner (fun y : DataSpace d => F (Function.update z i y))
              (ψtilde t) (z i)) =
          (∑ i : Fin n,
            gradInner (fun y : DataSpace d => H k (Function.update z i y))
              (ψtilde t) (z i)) -
          (∑ i : Fin n,
            gradInner (fun y : DataSpace d => G (Function.update z i y))
              (ψtilde t) (z i)) := by
        intro z
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [F]
        unfold gradInner
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rw [hpder_diff_eq z i a]
        ring
      have hIntEqGrad : ∫ z : Fin n → DataSpace d,
            (∑ i : Fin n,
              gradInner (fun y : DataSpace d => F (Function.update z i y))
                (ψtilde t) (z i)) ∂ν = IHgrad - IGgrad := by
        have hcongr : ∫ z : Fin n → DataSpace d,
              (∑ i : Fin n,
                gradInner (fun y : DataSpace d => F (Function.update z i y))
                  (ψtilde t) (z i)) ∂ν =
            ∫ z : Fin n → DataSpace d,
              ((∑ i : Fin n,
                gradInner (fun y : DataSpace d => H k (Function.update z i y))
                  (ψtilde t) (z i)) -
                (∑ i : Fin n,
                  gradInner (fun y : DataSpace d => G (Function.update z i y))
                    (ψtilde t) (z i))) ∂ν := by
          congr 1
          funext z
          exact hFgrad_pointwise z
        rw [hcongr, MeasureTheory.integral_sub hHgI hGgI]
      calc
        (1 - lam) * |IHgrad - IGgrad| =
            (1 - lam) * |∫ z : Fin n → DataSpace d,
              (∑ i : Fin n,
                gradInner (fun y : DataSpace d => F (Function.update z i y))
                  (ψtilde t) (z i)) ∂ν| := by rw [hIntEqGrad]
        _ ≤ (1 - lam) * ((n : ℝ) * (d : ℝ) * eps *
              Real.sqrt (∫ x : DataSpace d, gradSq (ψtilde t) x ∂(μ t))) :=
            mul_le_mul_of_nonneg_left hFgRes.2 (by linarith)
        _ = ((n : ℝ) * (d : ℝ) * eps) * ((1 - lam) * Real.sqrt B) := by
            dsimp [B]
            ring
        _ ≤ ((n : ℝ) * (d : ℝ) * eps) * Real.sqrt (gsrc t) :=
            mul_le_mul_of_nonneg_left (hcomp_sqrtB_le hlam_lt)
              (mul_nonneg
                (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d)) heps_nonneg)
    · have hlam_one : lam = 1 := le_antisymm hlam1 (le_of_not_gt hlam_lt)
      rw [hlam_one]
      simpa using mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg d)) heps_nonneg)
        (Real.sqrt_nonneg (gsrc t))
  refine ⟨hH_value_cond, hH_grad_cond, hRG_bound, ?_⟩
  have hRk_sub_eq : Rk k - RG =
      (1 - lam) * (IHgrad - IGgrad) + lam * (IHval - IGval) := by
    rw [hRk, hRG]
    dsimp [IHgrad, IGgrad, IHval, IGval]
    ring
  rw [hRk_sub_eq]
  calc
    |(1 - lam) * (IHgrad - IGgrad) + lam * (IHval - IGval)|
        ≤ |(1 - lam) * (IHgrad - IGgrad)| +
          |lam * (IHval - IGval)| := abs_add_le _ _
    _ = (1 - lam) * |IHgrad - IGgrad| + lam * |IHval - IGval| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
    _ ≤ ((n : ℝ) * (d : ℝ) * eps) * Real.sqrt (gsrc t) +
          ((n : ℝ) * eps) * Real.sqrt (gsrc t) :=
          add_le_add hgrad_diff_term hval_diff_term
    _ = (((n : ℝ) + (n : ℝ) * (d : ℝ)) * eps) * Real.sqrt (gsrc t) := by ring
    _ ≤ (C * eps) * Real.sqrt (gsrc t) := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg (gsrc t))
          exact mul_le_mul_of_nonneg_right hC_ge_nd heps_nonneg
    _ = (C / ((k : ℝ) + 1)) * Real.sqrt (gsrc t) := by
          dsimp [eps]
          ring
  /- @proof-region region.target-node.session.6b1fef050634a6ff end -/

end Statlib.Imported

