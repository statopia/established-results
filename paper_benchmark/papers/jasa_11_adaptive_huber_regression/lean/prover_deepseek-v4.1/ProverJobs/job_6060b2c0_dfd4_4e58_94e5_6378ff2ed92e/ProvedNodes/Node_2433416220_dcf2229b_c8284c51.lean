import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Vocabulary
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ProvedNodes.Node_2529251822_b9d8c8e2_aa7e2fa4
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ProvedNodes.Node_3464313350_81d9644e_05d0c458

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
theorem coordinate_cond_exp_factor_bound_dcf2229b : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → Fin d → ℝ) (betaStar : Fin d → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hiind : iIndepFun (fun i ω => (Y i ω, X i ω)) μ)
    (hint : ∀ i, Integrable (fun ω => resid (Y i ω) (X i ω) betaStar) μ)
    (hcenter : ∀ i, condExp (MeasurableSpace.comap (X i)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => resid (Y i ω) (X i ω) betaStar) =ᵐ[μ] 0)
    (beta : ℝ) (hbeta1 : 1 < beta) (hbeta2 : beta ≤ 2)
    (hmoment : ∀ i, Integrable (fun ω => |resid (Y i ω) (X i ω) betaStar| ^ beta) μ)
    (tau : ℝ) (htau : 0 < tau)
    (B : (Fin n → Fin d → ℝ) → (Fin n → ℝ)) (hB : Measurable B)
    (hBbound : ∀ (x : Fin n → Fin d → ℝ) (i : Fin n), |B x i| ≤ 1),
    ∀ i : Fin n,
      ∀ᵐ ω ∂μ,
        condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
            (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
          (fun ω => Real.exp (B (fun j => X j ω) i *
            max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1))) ω
        ≤ 1 + tau ^ (- beta) *
          condExp (MeasurableSpace.comap (X i)
            (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
            (fun ω => |resid (Y i ω) (X i ω) betaStar| ^ beta) ω := by
  /- @proof-region region.target-node.session.d6952ee33036fbef begin -/
  intro Ω _ μ _ n d hn hd Y X betaStar hY hX hiind hint hcenter beta hbeta1 hbeta2 hmoment
    tau htau B hB hBbound i
  let r : Ω → ℝ := fun ω => resid (Y i ω) (X i ω) betaStar
  let u : Ω → ℝ := fun ω => r ω / tau
  let m : Ω → ℝ := fun ω => |r ω| ^ beta
  let a : Ω → ℝ := fun ω => B (fun j => X j ω) i
  let q : Ω → ℝ := fun ω => Real.exp (a ω * max (-1 : ℝ) (min (u ω) 1))
  let g0 : Ω → ℝ := fun _ => 1
  let g2 : Ω → ℝ := fun ω => a ω * u ω
  let g3 : Ω → ℝ := fun ω => |u ω| ^ beta
  let g : Ω → ℝ := g0 + g2 + g3
  have hpoint : ∀ ω : Ω, q ω ≤ g ω := by
    intro ω
    have h := exp_clamped_linear_affine_bound_81d9644e beta (u ω) (a ω)
      hbeta1 hbeta2 (hBbound (fun j => X j ω) i)
    simpa [q, g, g0, g2, g3, a, u] using h
  change ∀ᵐ ω ∂μ,
    condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ q ω ≤
      1 + tau ^ (-beta) *
        condExp (MeasurableSpace.comap (X i)
          (inferInstance : MeasurableSpace (Fin d → ℝ))) μ m ω
  have hGle : (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) ≤
      (inferInstance : MeasurableSpace Ω) := by
    exact iSup_le fun j => (hX j).comap_le
  have hXG : @Measurable Ω (Fin n → Fin d → ℝ)
      (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ)))
      inferInstance (fun ω : Ω => fun j : Fin n => X j ω) := by
    refine (@measurable_pi_iff Ω (Fin n) (fun _ : Fin n => (Fin d → ℝ))
      (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ)))
      (fun _ : Fin n => (inferInstance : MeasurableSpace (Fin d → ℝ)))
      (fun ω : Ω => fun j : Fin n => X j ω)).mpr ?_
    intro j
    rw [measurable_iff_comap_le]
    exact le_iSup (fun j : Fin n =>
      MeasurableSpace.comap (X j) (inferInstance : MeasurableSpace (Fin d → ℝ))) j
  have hBcompG : @Measurable Ω (Fin n → ℝ)
      (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ)))
      inferInstance (fun ω : Ω => B (fun j => X j ω)) := hB.comp hXG
  have haG : @Measurable Ω ℝ
      (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ)))
      inferInstance a := by
    have h := (measurable_pi_apply i).comp hBcompG
    simpa [a] using h
  have hXamb : @Measurable Ω (Fin n → Fin d → ℝ) inferInstance inferInstance
      (fun ω : Ω => fun j : Fin n => X j ω) := by
    rw [measurable_pi_iff]
    intro j
    exact hX j
  have hBcompAmb : @Measurable Ω (Fin n → ℝ) inferInstance inferInstance
      (fun ω : Ω => B (fun j => X j ω)) := hB.comp hXamb
  have haAmb : @Measurable Ω ℝ inferInstance inferInstance a := by
    have h := (measurable_pi_apply i).comp hBcompAmb
    simpa [a] using h
  have hdot : Measurable (fun x : Fin d → ℝ => dotProduct x betaStar) := by
    unfold dotProduct
    measurability
  have hr_meas : Measurable r := by
    simpa [r, resid] using (hY i).sub (hdot.comp (hX i))
  have hu_meas : Measurable u := by
    dsimp [u]
    measurability
  have hq_meas : Measurable q := by
    dsimp [q]
    measurability
  have hu_int : Integrable u μ := by
    have h := (hint i).const_mul tau⁻¹
    simpa [u, r, div_eq_mul_inv, mul_comm] using h
  have hm_int : Integrable m μ := by
    simpa [m, r] using hmoment i
  have hpow_eq : ∀ ω : Ω, |u ω| ^ beta = tau ^ (-beta) * m ω := by
    intro ω
    calc
      |u ω| ^ beta = |r ω| ^ beta / tau ^ beta := by
        dsimp only [u]
        rw [abs_div, abs_of_pos htau, Real.div_rpow (abs_nonneg _) (le_of_lt htau)]
      _ = |r ω| ^ beta * (tau ^ beta)⁻¹ := by rw [div_eq_mul_inv]
      _ = tau ^ (-beta) * m ω := by
        rw [Real.rpow_neg (le_of_lt htau)]
        simp [m, mul_comm]
  have hmdiv_int : Integrable g3 μ := by
    have hscaled : Integrable (fun ω => tau ^ (-beta) * m ω) μ :=
      hm_int.const_mul (tau ^ (-beta))
    have hfun : g3 = (fun ω : Ω => tau ^ (-beta) * m ω) := by
      funext ω
      exact hpow_eq ω
    rw [hfun]
    exact hscaled
  have hprod_int : Integrable g2 μ := by
    have hbound : ∀ᵐ ω ∂μ, ‖a ω‖ ≤ (1 : ℝ) := by
      filter_upwards with ω
      simpa [a, Real.norm_eq_abs] using hBbound (fun j => X j ω) i
    exact Integrable.bdd_mul hu_int haAmb.aestronglyMeasurable hbound
  have hg1_int : Integrable g0 μ := by
    simpa [g0] using (integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) μ)
  have hg12_int : Integrable (g0 + g2) μ := hg1_int.add hprod_int
  have hg_int : Integrable g μ := by
    simpa [g] using hg12_int.add hmdiv_int
  have hq_int : Integrable q μ := by
    have hψ_abs : ∀ x : ℝ, |max (-1 : ℝ) (min x 1)| ≤ 1 := by
      intro x
      rw [abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by norm_num) (min_le_right _ _)
    have hbound : ∀ᵐ ω ∂μ, ‖q ω‖ ≤ Real.exp 1 := by
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      have hqpos : 0 < q ω := by simp [q, Real.exp_pos]
      rw [abs_of_pos hqpos]
      apply Real.exp_le_exp.mpr
      have hprod : |a ω * max (-1 : ℝ) (min (u ω) 1)| ≤ 1 := by
        rw [abs_mul]
        calc
          |a ω| * |max (-1 : ℝ) (min (u ω) 1)| ≤ 1 * 1 := by
            exact mul_le_mul (hBbound (fun j => X j ω) i) (hψ_abs (u ω))
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact le_trans (le_abs_self _) hprod
    exact Integrable.of_bound hq_meas.aestronglyMeasurable (Real.exp 1) hbound
  have henlarge := cond_exp_enlarge_sigma_of_pair_indep_b9d8c8e2 μ n d hn hd
    Y X betaStar hY hX hiind beta hbeta1 hbeta2
  obtain ⟨_, hrG_cond, hmG_cond⟩ := henlarge
  have hrG_zero : condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ r =ᵐ[μ] 0 := by
    simpa [r] using hrG_cond i (hint i) (by simpa [r] using hcenter i)
  have hmG_eq : condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ m =ᵐ[μ]
      condExp (MeasurableSpace.comap (X i)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ m := by
    simpa [m, r] using hmG_cond i (by simpa [m, r] using hmoment i)
  have hmono : condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ q ≤ᶠ[ae μ]
      condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ g := by
    exact condExp_mono hq_int hg_int (Filter.Eventually.of_forall hpoint)
  have hu_smul : u = tau⁻¹ • r := by
    funext ω
    simp [u, div_eq_mul_inv, mul_comm]
  have hcond_u_smul : condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ u =ᵐ[μ]
      tau⁻¹ • condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ r := by
    rw [hu_smul]
    exact condExp_smul tau⁻¹ r
      (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ)))
  have hscalar_zero : tau⁻¹ • condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ r =ᵐ[μ] (0 : Ω → ℝ) := by
    filter_upwards [hrG_zero] with ω hω
    simp [hω]
  have hcond_u_zero : condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ u =ᵐ[μ] 0 :=
    hcond_u_smul.trans hscalar_zero
  have hcond_g2_pull : condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ g2 =ᵐ[μ]
      a * condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ u := by
    simpa [g2] using condExp_mul_of_stronglyMeasurable_left
      (μ := μ)
      (m := (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))))
      (f := a) (g := u) haG.stronglyMeasurable hprod_int hu_int
  have hcond_g2_zero : condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ g2 =ᵐ[μ] 0 := by
    have hmulzero : a * condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ u =ᵐ[μ] (0 : Ω → ℝ) := by
      filter_upwards [hcond_u_zero] with ω hω
      simp [hω]
    exact hcond_g2_pull.trans hmulzero
  have hg3_smul : g3 = (tau ^ (-beta)) • m := by
    funext ω
    simp [g3, hpow_eq ω]
  have hcond_g3_smul : condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ g3 =ᵐ[μ]
      (tau ^ (-beta)) • condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ m := by
    rw [hg3_smul]
    exact condExp_smul (tau ^ (-beta)) m
      (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ)))
  have hscaled_m : (tau ^ (-beta)) • condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ m =ᵐ[μ]
      (tau ^ (-beta)) • condExp (MeasurableSpace.comap (X i)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ m := by
    filter_upwards [hmG_eq] with ω hω
    simp [hω]
  have hcond_g3_final : condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ g3 =ᵐ[μ]
      (tau ^ (-beta)) • condExp (MeasurableSpace.comap (X i)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ m :=
    hcond_g3_smul.trans hscaled_m
  have houter : condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ g =ᵐ[μ]
      condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ (g0 + g2) +
      condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ g3 := by
    simpa [g] using condExp_add hg12_int hmdiv_int
      (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ)))
  have hinner : condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ (g0 + g2) =ᵐ[μ]
      condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ g0 +
      condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ g2 := by
    exact condExp_add hg1_int hprod_int
      (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ)))
  have hcond_g0 : condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ g0 = g0 := by
    simpa [g0] using condExp_const (μ := μ)
      (m := (⨆ j : Fin n, MeasurableSpace.comap (X j)
        (inferInstance : MeasurableSpace (Fin d → ℝ))))
      (m₀ := (inferInstance : MeasurableSpace Ω)) hGle (1 : ℝ)
  have hg_final : condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
      (inferInstance : MeasurableSpace (Fin d → ℝ))) μ g =ᵐ[μ]
      (fun ω => 1 + tau ^ (-beta) *
        condExp (MeasurableSpace.comap (X i)
          (inferInstance : MeasurableSpace (Fin d → ℝ))) μ m ω) := by
    filter_upwards [houter, hinner, hcond_g2_zero, hcond_g3_final] with ω ho hi h2 h3
    rw [ho, Pi.add_apply, hi, Pi.add_apply, hcond_g0]
    rw [h2, h3]
    simp [g0]
  filter_upwards [hmono, hg_final] with ω hle heq
  rw [heq] at hle
  exact hle
  /- @proof-region region.target-node.session.d6952ee33036fbef end -/

end Statlib.Imported

