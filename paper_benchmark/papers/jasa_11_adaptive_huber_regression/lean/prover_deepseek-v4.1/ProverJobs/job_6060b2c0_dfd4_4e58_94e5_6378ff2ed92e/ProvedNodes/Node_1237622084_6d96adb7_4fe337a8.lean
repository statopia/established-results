import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Vocabulary
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ProvedNodes.Node_1803609429_7ddddc99_1889ce83

namespace PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem conditional_mgf_bound_for_centered_independent_6d96adb7 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → Fin d → ℝ)
    (betaStar : Fin d → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hiid : iIndepFun (fun i ω => (Y i ω, X i ω)) μ)
    (hint : ∀ i, Integrable (fun ω => resid (Y i ω) (X i ω) betaStar) μ)
    (hcenter : ∀ i, condExp (MeasurableSpace.comap (X i)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => resid (Y i ω) (X i ω) betaStar) =ᵐ[μ] 0)
    (beta tau : ℝ) (hbeta1 : 1 < beta) (hbeta2 : beta ≤ 2) (htau : 0 < tau)
    (hmoment : avgErrMoment μ Y X betaStar beta < ⊤)
    (A : (Fin n → Fin d → ℝ) → (Fin n → ℝ))
    (hA : Measurable A)
    (hAbound : ∀ (x : Fin n → Fin d → ℝ) (i : Fin n), |A x i| ≤ 1),
    (Integrable (fun ω => Real.exp (∑ i : Fin n,
        A (fun j => X j ω) i *
          max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1))) μ ∧
      (∫ ω, Real.exp (∑ i : Fin n,
        A (fun j => X j ω) i *
          max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1)) ∂μ) ≤
        Real.exp ((n : ℝ) * (avgErrMoment μ Y X betaStar beta).toReal / tau ^ beta)) ∧
    (Integrable (fun ω => Real.exp (∑ i : Fin n,
        (-(A (fun j => X j ω) i)) *
          max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1))) μ ∧
      (∫ ω, Real.exp (∑ i : Fin n,
        (-(A (fun j => X j ω) i)) *
          max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1)) ∂μ) ≤
        Real.exp ((n : ℝ) * (avgErrMoment μ Y X betaStar beta).toReal / tau ^ beta)) := by
  /- @proof-region region.target-node.session.8c44f332bf89bd5a begin -/
  intro Ω mΩ μ hprob n d hn hd Y X betaStar hY hX hiid hint hcenter beta tau hbeta1 hbeta2 htau hmoment A hA hAbound
  have hclip_cont : Continuous (fun u : ℝ => max (-1 : ℝ) (min u 1)) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hresid_meas : ∀ i : Fin n, Measurable (fun ω => resid (Y i ω) (X i ω) betaStar) := by
    intro i
    unfold resid dotProduct
    fun_prop
  have hS_lt : (∑ i : Fin n, errMoment μ Y X betaStar i beta) < ⊤ := by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hn)
    have hn_top : (n : ℝ≥0∞) ≠ ⊤ := by simp
    have hS_eq : (∑ i : Fin n, errMoment μ Y X betaStar i beta) =
        (n : ℝ≥0∞) * avgErrMoment μ Y X betaStar beta := by
      rw [avgErrMoment, ← mul_assoc, ENNReal.mul_inv_cancel hn0 hn_top, one_mul]
    rw [hS_eq]
    exact ENNReal.mul_lt_top (by simp : (n : ℝ≥0∞) < ⊤) hmoment
  have herr_lt_top : ∀ i : Fin n, errMoment μ Y X betaStar i beta < ⊤ := by
    intro i
    have hle : errMoment μ Y X betaStar i beta ≤
        ∑ j : Fin n, errMoment μ Y X betaStar j beta :=
      Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin n => errMoment μ Y X betaStar j beta)
        (fun j _ => zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt hle hS_lt
  have hmoment_i : ∀ i : Fin n,
      Integrable (fun ω => |resid (Y i ω) (X i ω) betaStar| ^ beta) μ := by
    intro i
    have hmeas_i : Measurable (fun ω => |resid (Y i ω) (X i ω) betaStar| ^ beta) := by
      have hbase : Measurable (fun ω => |resid (Y i ω) (X i ω) betaStar|) :=
        (hresid_meas i).abs
      fun_prop
    have hnonneg : 0 ≤ᶠ[ae μ] fun ω => |resid (Y i ω) (X i ω) betaStar| ^ beta :=
      Filter.Eventually.of_forall (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    have hlint_ne : (∫⁻ ω, ENNReal.ofReal (|resid (Y i ω) (X i ω) betaStar| ^ beta) ∂μ) ≠ ⊤ :=
      ne_of_lt (by simpa [errMoment] using herr_lt_top i)
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hmeas_i.aestronglyMeasurable hnonneg).mp hlint_ne
  have hgen : ∀ (B : (Fin n → Fin d → ℝ) → (Fin n → ℝ)),
      Measurable B → (∀ (x : Fin n → Fin d → ℝ) (i : Fin n), |B x i| ≤ 1) →
      (Integrable (fun ω => Real.exp (∑ i : Fin n,
          B (fun j => X j ω) i *
            max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1))) μ ∧
        (∫ ω, Real.exp (∑ i : Fin n,
          B (fun j => X j ω) i *
            max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1)) ∂μ) ≤
          Real.exp ((n : ℝ) * (avgErrMoment μ Y X betaStar beta).toReal / tau ^ beta)) := by
    intro B hB hBbound
    have hdep := conditional_mgf_factor_bound_7ddddc99 μ n d hn hd Y X betaStar hY hX hiid hint
      beta hbeta1 hbeta2 hmoment_i hcenter tau htau B hB hBbound
    refine ⟨hdep.1, ?_⟩
    let q : Fin n → Ω → ℝ := fun i ω =>
      condExp (MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ζ => |resid (Y i ζ) (X i ζ) betaStar| ^ beta) ω
    have hq_comp_exists : ∀ i : Fin n, ∃ h : (Fin d → ℝ) → ℝ,
        Measurable h ∧ q i = h ∘ X i := by
      intro i
      let mi : MeasurableSpace Ω :=
        MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ))
      have hqi : StronglyMeasurable[mi] (q i) := by
        simpa [q, mi] using
          (MeasureTheory.stronglyMeasurable_condExp (μ := μ) (m := mi)
            (f := fun ζ => |resid (Y i ζ) (X i ζ) betaStar| ^ beta))
      exact Measurable.exists_eq_measurable_comp (f := X i) (g := q i) hqi.measurable
    choose qhat hqhat_meas hqhat_eq using hq_comp_exists
    have hXind : iIndepFun X μ := by
      have h := hiid.comp (fun (_ : Fin n) (z : ℝ × (Fin d → ℝ)) => z.2)
        (fun _ => measurable_snd)
      simpa using h
    have hqind : iIndepFun (fun i : Fin n => q i) μ := by
      have h := hXind.comp qhat hqhat_meas
      simpa [hqhat_eq] using h
    have hfaci : ∀ i : Fin n, Integrable (fun ω => 1 + tau ^ (-beta) * q i ω) μ := by
      intro i
      have hqint : Integrable (q i) μ := by
        simpa [q] using
          (MeasureTheory.integrable_condExp (μ := μ)
            (m := MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ)))
            (f := fun ζ => |resid (Y i ζ) (X i ζ) betaStar| ^ beta))
      exact (integrable_const (1 : ℝ)).add (hqint.const_mul (tau ^ (-beta)))
    have hfac_ae : ∀ i : Fin n,
        AEStronglyMeasurable (fun ω => 1 + tau ^ (-beta) * q i ω) μ := by
      intro i
      have hqi_meas : Measurable (q i) := by
        rw [hqhat_eq i]
        exact (hqhat_meas i).comp (hX i)
      exact ((measurable_const.add (measurable_const.mul hqi_meas))).aestronglyMeasurable
    have hfacind : iIndepFun (fun i : Fin n => fun ω => 1 + tau ^ (-beta) * q i ω) μ := by
      have h := hqind.comp (fun (_ : Fin n) (x : ℝ) => 1 + tau ^ (-beta) * x)
        (fun _ => measurable_const.add (measurable_const.mul measurable_id))
      simpa using h
    have hintprod : ∫ ω, (∏ i : Fin n, (1 + tau ^ (-beta) * q i ω)) ∂μ =
        ∏ i : Fin n, ∫ ω, (1 + tau ^ (-beta) * q i ω) ∂μ :=
      by
        simpa only [Finset.prod_apply] using
          hfacind.integral_prod_eq_prod_integral hfac_ae
    have hcomap_le : ∀ i : Fin n,
        MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ)) ≤
          mΩ := by
      intro i
      exact (hX i).comap_le
    have hq_integral : ∀ i : Fin n,
        ∫ ω, q i ω ∂μ = ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ := by
      intro i
      simpa [q] using
        (MeasureTheory.integral_condExp (μ := μ)
          (m := MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ)))
          (f := fun ζ => |resid (Y i ζ) (X i ζ) betaStar| ^ beta) (hcomap_le i))
    have hqint : ∀ i : Fin n, Integrable (q i) μ := by
      intro i
      simpa [q] using
        (MeasureTheory.integrable_condExp (μ := μ)
          (m := MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ)))
          (f := fun ζ => |resid (Y i ζ) (X i ζ) betaStar| ^ beta))
    have hfac_integral : ∀ i : Fin n,
        ∫ ω, (1 + tau ^ (-beta) * q i ω) ∂μ =
          1 + tau ^ (-beta) * ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ := by
      intro i
      calc
        ∫ ω, (1 + tau ^ (-beta) * q i ω) ∂μ
            = (∫ ω, (1 : ℝ) ∂μ) + ∫ ω, tau ^ (-beta) * q i ω ∂μ :=
                MeasureTheory.integral_add (integrable_const (1 : ℝ)) (hqint i |>.const_mul _)
        _ = 1 + tau ^ (-beta) * ∫ ω, q i ω ∂μ := by
              rw [MeasureTheory.integral_const_mul]
              simp
        _ = 1 + tau ^ (-beta) *
              ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ := by
              rw [hq_integral i]
    have hrag_nonneg : ∀ i : Fin n,
        0 ≤ ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ := by
      intro i
      exact MeasureTheory.integral_nonneg (fun ω => Real.rpow_nonneg (abs_nonneg _) _)
    have hcpos : 0 < tau ^ (-beta) := Real.rpow_pos_of_pos htau _
    have hfac_pos : ∀ i : Fin n, 0 < ∫ ω, (1 + tau ^ (-beta) * q i ω) ∂μ := by
      intro i
      rw [hfac_integral i]
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hcpos.le (hrag_nonneg i))
    have hprod_pos : 0 < ∏ i : Fin n, ∫ ω, (1 + tau ^ (-beta) * q i ω) ∂μ :=
      Finset.prod_pos (fun i _ => hfac_pos i)
    have hintg : Integrable (fun ω => ∏ i : Fin n, (1 + tau ^ (-beta) * q i ω)) μ := by
      by_contra hnot
      have hzero : ∫ ω, (∏ i : Fin n, (1 + tau ^ (-beta) * q i ω)) ∂μ = 0 :=
        MeasureTheory.integral_undef hnot
      rw [hintprod] at hzero
      exact (ne_of_gt hprod_pos) hzero
    have hG_le : (⨆ i : Fin n,
        MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ))) ≤ mΩ := by
      exact iSup_le (fun i => (hX i).comap_le)
    have hcond_ineq :
        condExp (⨆ i : Fin n,
          MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ)))
          μ (fun ω => Real.exp (∑ i : Fin n,
            B (fun j => X j ω) i *
              max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1)))
        ≤ᶠ[ae μ]
        fun ω => ∏ i : Fin n, (1 + tau ^ (-beta) * q i ω) := by
      simpa [q] using hdep.2
    have hint_aeprod : ∫ ω, Real.exp (∑ i : Fin n,
          B (fun j => X j ω) i *
            max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1)) ∂μ ≤
        ∏ i : Fin n, ∫ ω, (1 + tau ^ (-beta) * q i ω) ∂μ := by
      calc
        ∫ ω, Real.exp (∑ i : Fin n,
            B (fun j => X j ω) i *
              max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1)) ∂μ
            = ∫ ω, condExp (⨆ i : Fin n,
                MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ)))
                μ (fun ω => Real.exp (∑ i : Fin n,
                  B (fun j => X j ω) i *
                    max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1))) ω ∂μ :=
                (MeasureTheory.integral_condExp (μ := μ)
                  (m := ⨆ i : Fin n,
                    MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ)))
                  (f := fun ω => Real.exp (∑ i : Fin n,
                    B (fun j => X j ω) i *
                      max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1))) hG_le).symm
        _ ≤ ∫ ω, (∏ i : Fin n, (1 + tau ^ (-beta) * q i ω)) ∂μ :=
              MeasureTheory.integral_mono_ae MeasureTheory.integrable_condExp hintg hcond_ineq
        _ = ∏ i : Fin n, ∫ ω, (1 + tau ^ (-beta) * q i ω) ∂μ := hintprod
    have herr_eq_ofReal : ∀ i : Fin n,
        errMoment μ Y X betaStar i beta =
          ENNReal.ofReal (∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ) := by
      intro i
      unfold errMoment
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hmoment_i i)
        (Filter.Eventually.of_forall (fun _ => Real.rpow_nonneg (abs_nonneg _) _))).symm
    have hsum_err_eq : (∑ i : Fin n, errMoment μ Y X betaStar i beta) =
        ENNReal.ofReal (∑ i : Fin n, ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ) := by
      simp_rw [herr_eq_ofReal]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hrag_nonneg i)]
    have havg_toReal : (avgErrMoment μ Y X betaStar beta).toReal =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ := by
      unfold avgErrMoment
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        hsum_err_eq, ENNReal.toReal_ofReal
          (Finset.sum_nonneg (fun i _ => hrag_nonneg i))]
    have harg_eq : (n : ℝ) * (avgErrMoment μ Y X betaStar beta).toReal / tau ^ beta =
        tau ^ (-beta) * ∑ i : Fin n,
          ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ := by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      rw [havg_toReal, ← mul_assoc, mul_inv_cancel₀ hnR, one_mul, div_eq_mul_inv,
        Real.rpow_neg htau.le beta, mul_comm]
    have hprod_le_exp :
        ∏ i : Fin n, ∫ ω, (1 + tau ^ (-beta) * q i ω) ∂μ ≤
          Real.exp (tau ^ (-beta) * ∑ i : Fin n,
            ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ) := by
      calc
        ∏ i : Fin n, ∫ ω, (1 + tau ^ (-beta) * q i ω) ∂μ
            = ∏ i : Fin n, (1 + tau ^ (-beta) *
                ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ) := by
                  simp_rw [hfac_integral]
        _ ≤ ∏ i : Fin n, Real.exp (tau ^ (-beta) *
              ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ) := by
              refine Finset.prod_le_prod ?_ ?_
              · intro i _
                exact (add_pos_of_pos_of_nonneg zero_lt_one
                  (mul_nonneg hcpos.le (hrag_nonneg i))).le
              · intro i _
                simpa [add_comm] using
                  (Real.add_one_le_exp (tau ^ (-beta) *
                    ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ))
        _ = Real.exp (∑ i : Fin n, tau ^ (-beta) *
              ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ) := by
                rw [← Real.exp_sum]
        _ = Real.exp (tau ^ (-beta) * ∑ i : Fin n,
              ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ) := by
                rw [Finset.mul_sum]
    calc
      ∫ ω, Real.exp (∑ i : Fin n,
          B (fun j => X j ω) i *
            max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1)) ∂μ
          ≤ ∏ i : Fin n, ∫ ω, (1 + tau ^ (-beta) * q i ω) ∂μ := hint_aeprod
      _ ≤ Real.exp (tau ^ (-beta) * ∑ i : Fin n,
            ∫ ω, |resid (Y i ω) (X i ω) betaStar| ^ beta ∂μ) := hprod_le_exp
      _ = Real.exp ((n : ℝ) * (avgErrMoment μ Y X betaStar beta).toReal / tau ^ beta) := by
            rw [harg_eq]
  have hBneg_meas : Measurable (fun x : Fin n → Fin d → ℝ => fun i : Fin n => -(A x i)) := by
    rw [measurable_pi_iff]
    intro i
    exact ((measurable_pi_apply i).comp hA).neg
  have hBneg_bound : ∀ (x : Fin n → Fin d → ℝ) (i : Fin n), |(fun i : Fin n => -(A x i)) i| ≤ 1 := by
    intro x i
    simpa using hAbound x i
  have hAres := hgen A hA hAbound
  have hnegres := hgen (fun x i => -(A x i)) hBneg_meas hBneg_bound
  exact ⟨hAres, hnegres⟩
  /- @proof-region region.target-node.session.8c44f332bf89bd5a end -/

end Statlib.Imported

