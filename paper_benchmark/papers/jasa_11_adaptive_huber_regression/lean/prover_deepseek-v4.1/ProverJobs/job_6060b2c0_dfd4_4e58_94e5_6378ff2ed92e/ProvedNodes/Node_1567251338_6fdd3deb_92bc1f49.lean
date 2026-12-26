import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Vocabulary
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ProvedNodes.Node_3927320810_6b088506_605a5f6b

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
theorem conditional_exp_product_factorization_6fdd3deb : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → Fin d → ℝ)
    (betaStar : Fin d → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hiind : iIndepFun (fun i ω => (Y i ω, X i ω)) μ)
    (tau : ℝ) (htau : 0 < tau)
    (B : (Fin n → Fin d → ℝ) → (Fin n → ℝ))
    (hB : Measurable B)
    (hBbound : ∀ (x : Fin n → Fin d → ℝ) (i : Fin n), |B x i| ≤ 1),
    let psi : ℝ → ℝ := fun u => max (-1) (min u 1)
    let G : MeasurableSpace Ω :=
      MeasurableSpace.comap (fun ω (i : Fin n) => X i ω) inferInstance
    let a : Fin n → Ω → ℝ := fun i ω => B (fun j => X j ω) i
    let q : Fin n → Ω → ℝ :=
      fun i ω => Real.exp (a i ω * psi (resid (Y i ω) (X i ω) betaStar / tau))
    (∀ i : Fin n, Integrable (q i) μ) ∧
      Integrable (fun ω => ∏ i : Fin n, q i ω) μ ∧
      (∀ᵐ ω ∂μ,
        μ[(fun ω => ∏ i : Fin n, q i ω) | G] ω =
          ∏ i : Fin n, μ[q i | G] ω) ∧
      (∀ᵐ ω ∂μ,
        μ[(fun ω => Real.exp
              (∑ i : Fin n, a i ω *
                psi (resid (Y i ω) (X i ω) betaStar / tau))) | G] ω =
          ∏ i : Fin n, μ[q i | G] ω) := by
  /- @proof-region region.target-node.session.13b8aad35bd2ab3d begin -/
  intro Ω _ μ _ n d hn hd Y X betaStar hY hX hiind tau htau B hB hBbound
  dsimp only
  set psi : ℝ → ℝ := fun u => max (-1) (min u 1)
  set a : Fin n → Ω → ℝ := fun i ω => B (fun j => X j ω) i
  set q : Fin n → Ω → ℝ :=
    fun i ω => Real.exp (a i ω * psi (resid (Y i ω) (X i ω) betaStar / tau))
  have hpsi_bound : ∀ u : ℝ, |psi u| ≤ 1 := by
    intro u
    change |max (-1) (min u 1)| ≤ 1
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_right u 1)
  have hXmap : Measurable (fun ω (j : Fin n) => X j ω) := by
    exact measurable_pi_iff.mpr (fun j => hX j)
  have hBmap : Measurable (fun ω => B (fun j : Fin n => X j ω)) := hB.comp hXmap
  have ha_meas : ∀ i, Measurable (a i) := by
    intro i
    change Measurable (fun ω => B (fun j : Fin n => X j ω) i)
    exact (measurable_pi_iff.mp hBmap) i
  have hdot : ∀ i, Measurable (fun ω => dotProduct (X i ω) betaStar) := by
    intro i
    unfold dotProduct
    fun_prop
  have hresid_meas : ∀ i, Measurable (fun ω => resid (Y i ω) (X i ω) betaStar) := by
    intro i
    unfold resid
    exact (hY i).sub (hdot i)
  have hq_meas : ∀ i, Measurable (q i) := by
    intro i
    have hpsi : Measurable (fun ω => psi (resid (Y i ω) (X i ω) betaStar / tau)) := by
      change Measurable
        (fun ω => max (-1) (min (resid (Y i ω) (X i ω) betaStar / tau) 1))
      have hconst_neg : Measurable (fun _ : Ω => (-1 : ℝ)) := measurable_const
      have hconst_one : Measurable (fun _ : Ω => (1 : ℝ)) := measurable_const
      have hconst_tau : Measurable (fun _ : Ω => tau) := measurable_const
      have hdiv : Measurable
          (fun ω => resid (Y i ω) (X i ω) betaStar / tau) :=
        (hresid_meas i).div hconst_tau
      have hmin : Measurable
          (fun ω => min (resid (Y i ω) (X i ω) betaStar / tau) 1) :=
        hdiv.min hconst_one
      exact hconst_neg.max hmin
    exact Real.measurable_exp.comp ((ha_meas i).mul hpsi)
  have harg_bound : ∀ i ω, |a i ω * psi (resid (Y i ω) (X i ω) betaStar / tau)| ≤ 1 := by
    intro i ω
    have ha_b : |a i ω| ≤ 1 := hBbound (fun j => X j ω) i
    have hpsi_b : |psi (resid (Y i ω) (X i ω) betaStar / tau)| ≤ 1 :=
      hpsi_bound _
    rw [abs_mul]
    calc
      |a i ω| * |psi (resid (Y i ω) (X i ω) betaStar / tau)|
          ≤ 1 * 1 := mul_le_mul ha_b hpsi_b (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hq_abs_le : ∀ i ω, |q i ω| ≤ Real.exp 1 := by
    intro i ω
    change |Real.exp (a i ω * psi (resid (Y i ω) (X i ω) betaStar / tau))| ≤ Real.exp 1
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (harg_bound i ω)).2
  have hq_norm_le : ∀ i ω, ‖q i ω‖ ≤ Real.exp 1 := by
    intro i ω
    rw [Real.norm_eq_abs]
    exact hq_abs_le i ω
  let F : Fin n → (Fin n → Fin d → ℝ) × ℝ → ℝ :=
    fun i p => Real.exp (B p.1 i * psi (resid p.2 (p.1 i) betaStar / tau))
  have hF_meas : ∀ i : Fin n, Measurable (F i) := by
    intro i
    change Measurable (fun p : (Fin n → Fin d → ℝ) × ℝ =>
      Real.exp (B p.1 i * psi (resid p.2 (p.1 i) betaStar / tau)))
    have hB_fst : Measurable (fun p : (Fin n → Fin d → ℝ) × ℝ => B p.1) :=
      hB.comp measurable_fst
    have hBi : Measurable (fun p : (Fin n → Fin d → ℝ) × ℝ => B p.1 i) :=
      (measurable_pi_iff.mp hB_fst) i
    have hdot2 : Measurable
        (fun p : (Fin n → Fin d → ℝ) × ℝ => dotProduct (p.1 i) betaStar) := by
      unfold dotProduct
      fun_prop
    have hres2 : Measurable
        (fun p : (Fin n → Fin d → ℝ) × ℝ => resid p.2 (p.1 i) betaStar) := by
      unfold resid
      exact measurable_snd.sub hdot2
    have hpsi2 : Measurable
        (fun p : (Fin n → Fin d → ℝ) × ℝ =>
          psi (resid p.2 (p.1 i) betaStar / tau)) := by
      change Measurable (fun p : (Fin n → Fin d → ℝ) × ℝ =>
        max (-1) (min (resid p.2 (p.1 i) betaStar / tau) 1))
      have hconst_neg : Measurable
          (fun _ : (Fin n → Fin d → ℝ) × ℝ => (-1 : ℝ)) := measurable_const
      have hconst_one : Measurable
          (fun _ : (Fin n → Fin d → ℝ) × ℝ => (1 : ℝ)) := measurable_const
      have hconst_tau : Measurable
          (fun _ : (Fin n → Fin d → ℝ) × ℝ => tau) := measurable_const
      have hdiv : Measurable
          (fun p : (Fin n → Fin d → ℝ) × ℝ =>
            resid p.2 (p.1 i) betaStar / tau) :=
        hres2.div hconst_tau
      have hmin : Measurable
          (fun p : (Fin n → Fin d → ℝ) × ℝ =>
            min (resid p.2 (p.1 i) betaStar / tau) 1) :=
        hdiv.min hconst_one
      exact hconst_neg.max hmin
    exact Real.measurable_exp.comp (hBi.mul hpsi2)
  have hF_bound : ∀ i : Fin n, ∀ (x : Fin n → Fin d → ℝ) (y : ℝ),
      |F i (x, y)| ≤ Real.exp 1 := by
    intro i x y
    change |Real.exp (B x i * psi (resid y (x i) betaStar / tau))| ≤ Real.exp 1
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hb : |B x i| ≤ 1 := hBbound x i
    have hp : |psi (resid y (x i) betaStar / tau)| ≤ 1 := hpsi_bound _
    have hmul : |B x i * psi (resid y (x i) betaStar / tau)| ≤ 1 := by
      rw [abs_mul]
      calc
        |B x i| * |psi (resid y (x i) betaStar / tau)|
            ≤ 1 * 1 := mul_le_mul hb hp (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    exact (abs_le.mp hmul).2
  have hfactor := indep_pairs_cond_exp_product_factorization_6b088506
    μ n d Y X hY hX hiind F hF_meas (Real.exp 1) (le_of_lt (Real.exp_pos 1)) hF_bound
  have hfactor_ae := hfactor.2.2
  have hsum_prod : (fun ω => Real.exp (∑ i : Fin n, a i ω *
      psi (resid (Y i ω) (X i ω) betaStar / tau))) =
      (fun ω => ∏ i : Fin n, q i ω) := by
    funext ω
    change Real.exp (∑ i : Fin n, a i ω *
      psi (resid (Y i ω) (X i ω) betaStar / tau)) =
      ∏ i : Fin n, Real.exp (a i ω *
        psi (resid (Y i ω) (X i ω) betaStar / tau))
    rw [Real.exp_sum]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact MeasureTheory.Integrable.of_bound (hq_meas i).aestronglyMeasurable (Real.exp 1)
      (Filter.Eventually.of_forall (fun ω => hq_norm_le i ω))
  · have hprod_meas_general :
        ∀ s : Finset (Fin n), Measurable (fun ω => ∏ i ∈ s, q i ω) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using (measurable_const : Measurable fun _ : Ω => (1 : ℝ))
      | insert i s hi ih =>
          simpa [Finset.prod_insert hi] using (hq_meas i).mul ih
    have hprod_meas : Measurable (fun ω => ∏ i : Fin n, q i ω) := by
      simpa using hprod_meas_general Finset.univ
    have hprod_bd : ∀ᵐ ω ∂μ, ‖∏ i : Fin n, q i ω‖ ≤ (Real.exp 1) ^ n := by
      filter_upwards with ω
      rw [Real.norm_eq_abs, Finset.abs_prod]
      calc
        ∏ i : Fin n, |q i ω| ≤ ∏ _i : Fin n, Real.exp 1 := by
          refine Finset.prod_le_prod ?_ ?_
          · intro i _hi
            exact abs_nonneg _
          · intro i _hi
            exact hq_abs_le i ω
        _ = (Real.exp 1) ^ n := by simp
    exact MeasureTheory.Integrable.of_bound hprod_meas.aestronglyMeasurable
      ((Real.exp 1) ^ n) hprod_bd
  · filter_upwards [hfactor_ae] with ω hω
    simpa [F, q, a] using hω
  · filter_upwards [hfactor_ae] with ω hω
    rw [hsum_prod]
    simpa [F, q, a] using hω
  /- @proof-region region.target-node.session.13b8aad35bd2ab3d end -/

end Statlib.Imported

