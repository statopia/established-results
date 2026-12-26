import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Vocabulary
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ProvedNodes.Node_1567251338_6fdd3deb_92bc1f49
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ProvedNodes.Node_2433416220_dcf2229b_c8284c51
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
theorem conditional_mgf_factor_bound_7ddddc99 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → Fin d → ℝ)
    (betaStar : Fin d → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hiid : iIndepFun (fun i ω => (Y i ω, X i ω)) μ)
    (hint : ∀ i, Integrable (fun ω => resid (Y i ω) (X i ω) betaStar) μ)
    (beta : ℝ) (hbeta1 : 1 < beta) (hbeta2 : beta ≤ 2)
    (hmoment : ∀ i,
      Integrable (fun ω => |resid (Y i ω) (X i ω) betaStar| ^ beta) μ)
    (hcenter : ∀ i,
      condExp (MeasurableSpace.comap (X i)
          (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => resid (Y i ω) (X i ω) betaStar) =ᵐ[μ] 0)
    (tau : ℝ) (htau : 0 < tau)
    (B : (Fin n → Fin d → ℝ) → (Fin n → ℝ))
    (hBmeas : Measurable B)
    (hBbound : ∀ (x : Fin n → Fin d → ℝ) (i : Fin n), |B x i| ≤ 1),
    Integrable (fun ω => Real.exp
      (∑ i : Fin n,
        B (fun j => X j ω) i *
          max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1))) μ ∧
    ∀ᵐ ω ∂μ,
      condExp (⨆ i : Fin n, MeasurableSpace.comap (X i)
          (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ζ => Real.exp
          (∑ i : Fin n,
            B (fun j => X j ζ) i *
              max (-1 : ℝ)
                (min (resid (Y i ζ) (X i ζ) betaStar / tau) 1))) ω
      ≤
      ∏ i : Fin n,
        (1 + tau ^ (-beta) *
          condExp (MeasurableSpace.comap (X i)
            (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
            (fun ζ => |resid (Y i ζ) (X i ζ) betaStar| ^ beta) ω) := by
  /- @proof-region region.target-node.session.da0f4b9c1c9535e5 begin -/
  intro Ω _ μ _ n d hn hd Y X betaStar hY hX hiid hint beta hbeta1 hbeta2 hmoment hcenter
    tau htau B hBmeas hBbound
  let psi : ℝ → ℝ := fun u => max (-1 : ℝ) (min u 1)
  let eps : Fin n → Ω → ℝ := fun i ω => resid (Y i ω) (X i ω) betaStar
  let a : Fin n → Ω → ℝ := fun i ω => B (fun j => X j ω) i
  let q : Fin n → Ω → ℝ := fun i ω => Real.exp (a i ω * psi (eps i ω / tau))
  have hfac :=
    conditional_exp_product_factorization_6fdd3deb μ n d hn hd Y X betaStar hY hX hiid
      tau htau B hBmeas hBbound
  rcases hfac with ⟨hqInt, hprodInt, hprodFact, hExpFact⟩
  have hGeq :
      MeasurableSpace.comap (fun ω (i : Fin n) => X i ω) inferInstance =
        ⨆ i : Fin n, MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace (Fin d → ℝ)) := by
    apply le_antisymm
    · rw [MeasurableSpace.pi_eq_generateFrom_projections, MeasurableSpace.comap_generateFrom]
      rw [MeasurableSpace.generateFrom_le_iff]
      rintro t ⟨B, ⟨i, A, hA, rfl⟩, rfl⟩
      exact (le_iSup (fun i => MeasurableSpace.comap (X i)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) i) ((X i) ⁻¹' A)
        (MeasurableSpace.measurableSet_comap.mpr ⟨A, hA, rfl⟩)
    · exact iSup_le fun i => MeasurableSpace.comap_le_comap_pi i
  constructor
  · have hEq :
        (fun ω => Real.exp
          (∑ i : Fin n,
            B (fun j => X j ω) i *
              max (-1 : ℝ) (min (resid (Y i ω) (X i ω) betaStar / tau) 1))) =
        fun ω => ∏ i : Fin n, q i ω := by
      funext ω
      simp only [q, a, eps, psi]
      rw [Real.exp_sum]
    rw [hEq]
    exact hprodInt
  · have hExpFact' : ∀ᵐ ω ∂μ,
        condExp (⨆ i : Fin n, MeasurableSpace.comap (X i)
            (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
          (fun ζ => Real.exp
            (∑ i : Fin n,
              B (fun j => X j ζ) i *
                max (-1 : ℝ)
                  (min (resid (Y i ζ) (X i ζ) betaStar / tau) 1))) ω =
        ∏ i : Fin n,
          condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
              (inferInstance : MeasurableSpace (Fin d → ℝ))) μ (q i) ω := by
      simpa only [hGeq] using hExpFact
    have hcoord :=
      coordinate_cond_exp_factor_bound_dcf2229b μ n d hn hd Y X betaStar hY hX hiid
        hint hcenter beta hbeta1 hbeta2 hmoment tau htau B hBmeas hBbound
    have hcoordAll : ∀ᵐ ω ∂μ, ∀ i : Fin n,
        condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
            (inferInstance : MeasurableSpace (Fin d → ℝ))) μ (q i) ω ≤
          1 + tau ^ (-beta) *
            condExp (MeasurableSpace.comap (X i)
              (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
              (fun ζ => |eps i ζ| ^ beta) ω := by
      apply Filter.eventually_all.mpr
      intro i
      simpa only [q, a, eps, psi] using hcoord i
    have hnonnegAll : ∀ᵐ ω ∂μ, ∀ i : Fin n,
        0 ≤ condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
            (inferInstance : MeasurableSpace (Fin d → ℝ))) μ (q i) ω := by
      apply Filter.eventually_all.mpr
      intro i
      have hnn := condExp_mono (μ := μ)
        (m := ⨆ j : Fin n, MeasurableSpace.comap (X j)
            (inferInstance : MeasurableSpace (Fin d → ℝ)))
        (f := fun _ => (0 : ℝ)) (g := q i)
        (integrable_const (0 : ℝ)) (hqInt i)
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      have hzero :
          condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
              (inferInstance : MeasurableSpace (Fin d → ℝ))) μ (fun _ => (0 : ℝ)) =
            fun _ => (0 : ℝ) :=
        condExp_const (μ := μ)
          (m := ⨆ j : Fin n, MeasurableSpace.comap (X j)
              (inferInstance : MeasurableSpace (Fin d → ℝ)))
          (iSup_le fun j => (hX j).comap_le) (0 : ℝ)
      simpa only [hzero] using hnn
    filter_upwards [hExpFact', hcoordAll, hnonnegAll] with ω hEq hle hnn
    calc
      condExp (⨆ i : Fin n, MeasurableSpace.comap (X i)
          (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ζ => Real.exp
          (∑ i : Fin n,
            B (fun j => X j ζ) i *
              max (-1 : ℝ)
                (min (resid (Y i ζ) (X i ζ) betaStar / tau) 1))) ω
          = ∏ i : Fin n,
              condExp (⨆ j : Fin n, MeasurableSpace.comap (X j)
                  (inferInstance : MeasurableSpace (Fin d → ℝ))) μ (q i) ω := hEq
      _ ≤ ∏ i : Fin n,
            (1 + tau ^ (-beta) *
              condExp (MeasurableSpace.comap (X i)
                (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
                (fun ζ => |eps i ζ| ^ beta) ω) := by
        exact Finset.prod_le_prod (fun i _ => hnn i) (fun i _ => hle i)
  /- @proof-region region.target-node.session.da0f4b9c1c9535e5 end -/

end Statlib.Imported

