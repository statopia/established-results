import Lean
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Vocabulary
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Base
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ProvedNodes.Node_4024672141_2c685f23_1ede5982
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ExternalNodes.Node_2432a31a352d451faa8b

namespace PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46.Statlib.Imported
open MeasureTheory ProbabilityTheory
open PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

universe u_3 u_4
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem statopia_math_node_2368642167_6f13b3ae : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : HetDesign d) (F : SourceTensorFrame k E) (hk : 0 < k)
    (hnrow : ∀ r : Fin k, 0 < F.nrows r)
    (X : HetIdx D → Ω → E) (y : HetIdx D → Ω → ℝ)
    (I_SP : Finset (Fin k)) (KSPp : Fin k → ℝ) (t : ℝ) (ht : 1 ≤ t)
    (C1o Co : ℝ) (hC1o : 0 < C1o) (hCo : 0 < Co)
    (hJne : (Jidx D).Nonempty)
    (ha_nonneg : ∀ j ∈ Jidx D, 0 ≤ afun D j)
    (ha_sum : ∑ j ∈ Jidx D, afun D j = 1)
    (hX : ∀ j : HetIdx D, Measurable (X j))
    (hy : ∀ j : HetIdx D, Measurable (y j))
    (hYX : ∀ j ∈ Jidx D, Integrable (fun ω => y j ω • X j ω) P)
    (hU2 : ∀ j ∈ Jidx D, MemLp (centeredScore D X y P j) 2 P)
    (hindep : iIndepFun (fun j : {j : HetIdx D // j ∈ Jidx D} =>
      centeredScore D X y P (j : HetIdx D)) P)
    (hKSP : ∀ p ∈ I_SP, 0 ≤ KSPp p ∧ ∀ j ∈ Jidx D, ∀ r : Fin (F.nrows p),
      psiOne (fun ω => Real.sqrt (∑ c : Fin (F.ncols p),
        (((F.unf p) (centeredScore D X y P j ω)) r c) ^ 2)) P
        ≤ ENNReal.ofReal (KSPp p))
    (hhil : ∀ (m : ℕ), 1 ≤ m →
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
        (c : Fin m → ℝ) (K σ : ℝ), 0 < K → 0 ≤ σ →
        ∀ (Z : Fin m → Ω → H),
          (∀ i, Measurable (Z i)) →
          iIndepFun (fun i => Z i) P →
          (∀ i, Integrable (Z i) P) →
          (∀ i, MemLp (Z i) 2 P) →
          (∀ i, Integrable (fun ω => ‖Z i ω‖ ^ 2) P) →
          (∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P ≤ σ ^ 2) →
          (∀ i, ∫ ω, Z i ω ∂P = 0) →
          (∀ i, wobPsi1Norm (fun ω => ‖Z i ω‖) P ≤ ENNReal.ofReal K) →
          (σ = 0 → ∀ i, Z i =ᵐ[P] 0) →
          ∀ u : ℝ, 1 ≤ u →
            P {ω | Co * (σ * wobCoeffL2 c * Real.sqrt u
                + K * wobEll C1o K σ * wobCoeffLinf c * u)
              < ‖∑ i, c i • Z i ω‖} ≤ ENNReal.ofReal (2 * Real.exp (-u))),
      (∀ j ∈ Jidx D, ∀ (p : Fin k) (r : Fin (F.nrows p)),
        Measurable (fun ω (c : Fin (F.ncols p)) =>
          (F.unf p (centeredScore D X y P j ω)) r c)
        ∧ MemLp (fun ω (c : Fin (F.ncols p)) =>
            (F.unf p (centeredScore D X y P j ω)) r c) 2 P
        ∧ Integrable (fun ω (c : Fin (F.ncols p)) =>
            (F.unf p (centeredScore D X y P j ω)) r c) P
        ∧ ∫ ω, (fun c : Fin (F.ncols p) =>
            (F.unf p (centeredScore D X y P j ω)) r c) ∂P = 0)
      ∧ (∀ (p : Fin k) (r : Fin (F.nrows p)),
        iIndepFun (fun j : {j : HetIdx D // j ∈ Jidx D} =>
          fun ω (c : Fin (F.ncols p)) =>
            (F.unf p (centeredScore D X y P (j : HetIdx D) ω)) r c) P)
      ∧ (∀ j ∈ Jidx D, ∀ (p : Fin k) (r : Fin (F.nrows p)),
        Integrable (fun ω => ∑ c : Fin (F.ncols p),
          ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2) P
        ∧ ∫ ω, (∑ c : Fin (F.ncols p),
            ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2) ∂P
          ≤ (sigmaSP D F.toTensorFrame X y P p) ^ 2)
      ∧ (∀ p ∈ I_SP,
        (sigmaSP D F.toTensorFrame X y P p = 0 ∨ KSPp p = 0) →
        ∀ j ∈ Jidx D, ∀ r : Fin (F.nrows p),
          (fun ω (c : Fin (F.ncols p)) =>
            (F.unf p (centeredScore D X y P j ω)) r c) =ᵐ[P] 0)
      ∧ (∀ p ∈ I_SP, 0 < KSPp p → ∀ r : Fin (F.nrows p),
        P {ω | Co * (sigmaSP D F.toTensorFrame X y P p
              * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D)
            + KSPp p * (1 + logPlus (C1o * KSPp p
                / sigmaSP D F.toTensorFrame X y P p)) * aMax D
              * vSP F.toTensorFrame (I_SP.card : ℝ) p t)
          < Real.sqrt (∑ c : Fin (F.ncols p),
              (∑ j ∈ Jidx D, afun D j
                * (F.unf p (centeredScore D X y P j ω)) r c) ^ 2)}
          ≤ ENNReal.ofReal (2 * Real.exp (-vSP F.toTensorFrame (I_SP.card : ℝ) p t))) := by
  /- @proof-region region.target-node.session.bd713909fd5531dc begin -/
  intro k d E instA instB instC instD instE Ω instΩ P instP D F hk hnrow X y I_SP KSPp t ht C1o Co hC1o hCo hJne ha_nonneg ha_sum hX hy hYX hU2 hindep hKSP hOB
  haveI hfin : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective (F.unf ⟨0, hk⟩).toLinearMap (F.unf ⟨0, hk⟩).injective
  have ha : ∀ j ∈ Jidx D, ∀ (p : Fin k) (r : Fin (F.nrows p)), Measurable (fun ω (c : Fin (F.ncols p)) => (F.unf p (centeredScore D X y P j ω)) r c) ∧ MemLp (fun ω (c : Fin (F.ncols p)) => (F.unf p (centeredScore D X y P j ω)) r c) 2 P ∧ Integrable (fun ω (c : Fin (F.ncols p)) => (F.unf p (centeredScore D X y P j ω)) r c) P ∧ ∫ ω, (fun c : Fin (F.ncols p) => (F.unf p (centeredScore D X y P j ω)) r c) ∂P = 0 := by
    intro j hj p r
    let linrow : E →ₗ[ℝ] (Fin (F.ncols p) → ℝ) :=
      { toFun := fun v => (F.unf p v) r
        map_add' := by intro a b; funext c; simp only [map_add, Matrix.add_apply, Pi.add_apply]
        map_smul' := by intro a b; funext c; simp only [map_smul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply] }
    let T : E →L[ℝ] (Fin (F.ncols p) → ℝ) := LinearMap.toContinuousLinearMap linrow
    have hTv : ∀ v : E, T v = fun c => (F.unf p v) r c := fun v => rfl
    have hcs_meas : Measurable (fun ω => centeredScore D X y P j ω) := by
      have h : Measurable (fun ω => y j ω • X j ω - ∫ ω', y j ω' • X j ω' ∂P) :=
        ((hy j).smul (hX j)).sub measurable_const
      simpa only [centeredScore] using h
    have hcs_int : Integrable (fun ω => centeredScore D X y P j ω) P :=
      (hU2 j hj).integrable (by norm_num : (1:ENNReal) ≤ 2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : Measurable (fun ω => T (centeredScore D X y P j ω)) :=
        T.continuous.measurable.comp hcs_meas
      simpa only [hTv] using h1
    · have h1 : MemLp (fun ω => T (centeredScore D X y P j ω)) 2 P :=
        (hU2 j hj).continuousLinearMap_comp T
      simpa only [hTv] using h1
    · have h1 : Integrable (fun ω => T (centeredScore D X y P j ω)) P :=
        ((hU2 j hj).continuousLinearMap_comp T).integrable (by norm_num : (1:ENNReal) ≤ 2)
      simpa only [hTv] using h1
    · have key : (∫ ω, T (centeredScore D X y P j ω) ∂P) = 0 := by
        rw [ContinuousLinearMap.integral_comp_comm T hcs_int]
        have hzero : (∫ ω, centeredScore D X y P j ω ∂P) = 0 := by
          simp only [centeredScore]
          rw [integral_sub (hYX j hj) (integrable_const _)]
          have hm : (∫ ω, (∫ ω', y j ω' • X j ω' ∂P) ∂P) = ∫ ω', y j ω' • X j ω' ∂P := by
            rw [integral_const]; simp [Measure.real]
          rw [hm, show (∫ ω, y j ω • X j ω ∂P) = ∫ ω', y j ω' • X j ω' ∂P from rfl, sub_self]
        rw [hzero]; simp
      simpa only [hTv] using key
  have hb : ∀ (p : Fin k) (r : Fin (F.nrows p)), iIndepFun (fun j : {j : HetIdx D // j ∈ Jidx D} => fun ω (c : Fin (F.ncols p)) => (F.unf p (centeredScore D X y P (j : HetIdx D) ω)) r c) P := fun p r => by
    have hg : Measurable (fun v : E => fun c : Fin (F.ncols p) => (F.unf p v) r c) := by
      let linrow : E →ₗ[ℝ] (Fin (F.ncols p) → ℝ) :=
        { toFun := fun v => (F.unf p v) r
          map_add' := by intro a b; funext c; simp only [map_add, Matrix.add_apply, Pi.add_apply]
          map_smul' := by intro a b; funext c; simp only [map_smul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply] }
      have hc : Continuous linrow := LinearMap.continuous_of_finiteDimensional linrow
      exact hc.measurable
    have hres := hindep.comp
      (fun (_ : {j : HetIdx D // j ∈ Jidx D}) => fun v : E => fun c : Fin (F.ncols p) => (F.unf p v) r c)
      (fun _ => hg)
    simpa only [Function.comp] using hres
  have hc : ∀ j ∈ Jidx D, ∀ (p : Fin k) (r : Fin (F.nrows p)), Integrable (fun ω => ∑ c : Fin (F.ncols p), ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2) P ∧ ∫ ω, (∑ c : Fin (F.ncols p), ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2) ∂P ≤ (sigmaSP D F.toTensorFrame X y P p) ^ 2 := fun j hj p r => by
    refine ⟨?_, ?_⟩
    · apply integrable_finset_sum
      intro c hc
      let Tclin : E →ₗ[ℝ] ℝ :=
        { toFun := fun v => (F.unf p v) r c
          map_add' := by intro a b; simp only [map_add, Matrix.add_apply]
          map_smul' := by intro a b; simp only [map_smul, Matrix.smul_apply, RingHom.id_apply] }
      let Tc : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap Tclin
      have hTcv : ∀ v : E, Tc v = (F.unf p v) r c := fun v => rfl
      have hmemc : MemLp (fun ω => (F.unf p (centeredScore D X y P j ω)) r c) 2 P := by
        simpa only [hTcv] using (hU2 j hj).continuousLinearMap_comp Tc
      have hmul := MemLp.integrable_mul hmemc hmemc
      simpa [pow_two] using hmul
    · unfold sigmaSP
      let I : HetIdx D → Fin (F.nrows p) → ℝ :=
        fun j' r' => ∫ ω, (∑ c : Fin (F.ncols p), ((F.unf p (centeredScore D X y P j' ω)) r' c) ^ 2) ∂P
      have hInonneg : 0 ≤ I j r := by
        apply integral_nonneg
        intro ω
        exact Finset.sum_nonneg (fun c _ => sq_nonneg _)
      have hb1 : BddAbove (Set.range (fun r' : Fin (F.nrows p) => I j r')) :=
        (Set.finite_range (fun r' : Fin (F.nrows p) => I j r')).bddAbove
      have hb2 : BddAbove (Set.range (fun (_ : j ∈ Jidx D) => (⨆ r' : Fin (F.nrows p), I j r'))) :=
        ⟨_, by rintro _ ⟨_, rfl⟩; exact le_refl _⟩
      have hb3 : BddAbove (Set.range (fun j' : HetIdx D => ⨆ (_ : j' ∈ Jidx D), ⨆ r' : Fin (F.nrows p), I j' r')) :=
        (Set.finite_range (fun j' : HetIdx D => ⨆ (_ : j' ∈ Jidx D), ⨆ r' : Fin (F.nrows p), I j' r')).bddAbove
      have hI_le : I j r ≤ ⨆ j' ∈ Jidx D, ⨆ r' : Fin (F.nrows p), I j' r' :=
        le_trans (le_ciSup hb1 r) (le_trans (le_ciSup hb2 hj) (le_ciSup hb3 j))
      have hS_nonneg : 0 ≤ ⨆ j' ∈ Jidx D, ⨆ r' : Fin (F.nrows p), I j' r' := le_trans hInonneg hI_le
      rw [Real.sq_sqrt hS_nonneg]
      exact hI_le
  have hd : ∀ p ∈ I_SP, (sigmaSP D F.toTensorFrame X y P p = 0 ∨ KSPp p = 0) → ∀ j ∈ Jidx D, ∀ r : Fin (F.nrows p), (fun ω (c : Fin (F.ncols p)) => (F.unf p (centeredScore D X y P j ω)) r c) =ᵐ[P] 0 := fun p hp hdisj j hj r => by
    rcases hdisj with hσ0 | hK0
    · let I : HetIdx D → Fin (F.nrows p) → ℝ :=
        fun j' r' => ∫ ω, (∑ c : Fin (F.ncols p), ((F.unf p (centeredScore D X y P j' ω)) r' c) ^ 2) ∂P
      have hInonneg : 0 ≤ I j r := by
        apply integral_nonneg
        intro ω
        exact Finset.sum_nonneg (fun c _ => sq_nonneg _)
      have hb1 : BddAbove (Set.range (fun r' : Fin (F.nrows p) => I j r')) :=
        (Set.finite_range (fun r' : Fin (F.nrows p) => I j r')).bddAbove
      have hb2 : BddAbove (Set.range (fun (_ : j ∈ Jidx D) => (⨆ r' : Fin (F.nrows p), I j r'))) :=
        ⟨_, by rintro _ ⟨_, rfl⟩; exact le_refl _⟩
      have hb3 : BddAbove (Set.range (fun j' : HetIdx D => ⨆ (_ : j' ∈ Jidx D), ⨆ r' : Fin (F.nrows p), I j' r')) :=
        (Set.finite_range (fun j' : HetIdx D => ⨆ (_ : j' ∈ Jidx D), ⨆ r' : Fin (F.nrows p), I j' r')).bddAbove
      have hI_le : I j r ≤ ⨆ j' ∈ Jidx D, ⨆ r' : Fin (F.nrows p), I j' r' :=
        le_trans (le_ciSup hb1 r) (le_trans (le_ciSup hb2 hj) (le_ciSup hb3 j))
      have hS_nonneg : 0 ≤ ⨆ j' ∈ Jidx D, ⨆ r' : Fin (F.nrows p), I j' r' := le_trans hInonneg hI_le
      have hsqrt0 : Real.sqrt (⨆ j' ∈ Jidx D, ⨆ r' : Fin (F.nrows p), I j' r') = 0 := by
        simpa only [sigmaSP] using hσ0
      have hS0 : (⨆ j' ∈ Jidx D, ⨆ r' : Fin (F.nrows p), I j' r') = 0 := by
        rw [← Real.sq_sqrt hS_nonneg, hsqrt0]; simp
      have hI0 : I j r = 0 := le_antisymm (le_trans hI_le (le_of_eq hS0)) hInonneg
      have hInt : Integrable (fun ω => ∑ c : Fin (F.ncols p), ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2) P := by
        apply integrable_finset_sum
        intro c hc
        let Tclin : E →ₗ[ℝ] ℝ :=
          { toFun := fun v => (F.unf p v) r c
            map_add' := by intro a b; simp only [map_add, Matrix.add_apply]
            map_smul' := by intro a b; simp only [map_smul, Matrix.smul_apply, RingHom.id_apply] }
        let Tc : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap Tclin
        have hTcv : ∀ v : E, Tc v = (F.unf p v) r c := fun v => rfl
        have hmemc : MemLp (fun ω => (F.unf p (centeredScore D X y P j ω)) r c) 2 P := by
          simpa only [hTcv] using (hU2 j hj).continuousLinearMap_comp Tc
        have hmul := MemLp.integrable_mul hmemc hmemc
        simpa [pow_two] using hmul
      have hae := (integral_eq_zero_iff_of_nonneg
        (fun ω => Finset.sum_nonneg (fun c _ => sq_nonneg _)) hInt).mp hI0
      filter_upwards [hae] with ω hω
      funext c
      have hc : ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg _)).mp hω c (Finset.mem_univ c)
      exact sq_eq_zero_iff.mp hc
    · have hpsi_le : psiOne (fun ω => Real.sqrt (∑ c : Fin (F.ncols p), (((F.unf p) (centeredScore D X y P j ω)) r c) ^ 2)) P ≤ 0 := by
        simpa [hK0] using (hKSP p hp).2 j hj r
      have hpsi0 : psiOne (fun ω => Real.sqrt (∑ c : Fin (F.ncols p), (((F.unf p) (centeredScore D X y P j ω)) r c) ^ 2)) P = 0 :=
        le_antisymm hpsi_le (zero_le _)
      have hrow_c : ∀ c : Fin (F.ncols p), Measurable (fun ω => (F.unf p (centeredScore D X y P j ω)) r c) := by
        intro c
        let Tclin : E →ₗ[ℝ] ℝ :=
          { toFun := fun v => (F.unf p v) r c
            map_add' := by intro a b; simp only [map_add, Matrix.add_apply]
            map_smul' := by intro a b; simp only [map_smul, Matrix.smul_apply, RingHom.id_apply] }
        let Tc : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap Tclin
        have hTcv : ∀ v : E, Tc v = (F.unf p v) r c := fun v => rfl
        have hcs_meas : Measurable (fun ω => centeredScore D X y P j ω) := by
          have h : Measurable (fun ω => y j ω • X j ω - ∫ ω', y j ω' • X j ω' ∂P) :=
            ((hy j).smul (hX j)).sub measurable_const
          simpa only [centeredScore] using h
        have h1 : Measurable (fun ω => Tc (centeredScore D X y P j ω)) := Tc.continuous.measurable.comp hcs_meas
        simpa only [hTcv] using h1
      have hf_ae : AEStronglyMeasurable (fun ω => Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2)) P := by
        have hsum_meas : Measurable (fun ω => ∑ c : Fin (F.ncols p), ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2) :=
          Finset.measurable_sum Finset.univ (fun c _ => by simpa [pow_two] using (hrow_c c).mul (hrow_c c))
        exact (Real.continuous_sqrt.measurable.comp hsum_meas).aestronglyMeasurable
      have hg_ae : (fun ω => Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2)) =ᵐ[P] 0 :=
        statopia_math_node_4024672141_2c685f23 (fun ω => Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2)) hf_ae hpsi0
      filter_upwards [hg_ae] with ω hω
      funext c
      have hsum0 : (∑ c' : Fin (F.ncols p), ((F.unf p (centeredScore D X y P j ω)) r c') ^ 2) = 0 := by
        rw [← Real.sq_sqrt (Finset.sum_nonneg (fun c' _ => sq_nonneg _))]
        rw [hω]
        norm_num
      have hc : ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ => sq_nonneg _)).mp hsum0 c (Finset.mem_univ c)
      exact sq_eq_zero_iff.mp hc
  have he : ∀ p ∈ I_SP, 0 < KSPp p → ∀ r : Fin (F.nrows p), P {ω | Co * (sigmaSP D F.toTensorFrame X y P p * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D) + KSPp p * (1 + logPlus (C1o * KSPp p / sigmaSP D F.toTensorFrame X y P p)) * aMax D * vSP F.toTensorFrame (I_SP.card : ℝ) p t) < Real.sqrt (∑ c : Fin (F.ncols p), (∑ j ∈ Jidx D, afun D j * (F.unf p (centeredScore D X y P j ω)) r c) ^ 2)} ≤ ENNReal.ofReal (2 * Real.exp (-vSP F.toTensorFrame (I_SP.card : ℝ) p t)) := fun p hp hKpos r => by
    have hm : 1 ≤ (Jidx D).card := Nat.succ_le_of_lt (Finset.card_pos.mpr hJne)
    let e : ↥(Jidx D) ≃ Fin (Jidx D).card := Finset.equivFin (Jidx D)
    let c : Fin (Jidx D).card → ℝ := fun i => afun D (e.symm i).1
    let Z : Fin (Jidx D).card → Ω → EuclideanSpace ℝ (ULift (Fin (F.ncols p))) :=
      fun i ω => WithLp.toLp 2 (fun cc => (F.unf p (centeredScore D X y P (e.symm i).1 ω)) r cc.down)
    have hσ_nn : 0 ≤ sigmaSP D F.toTensorFrame X y P p := by unfold sigmaSP; exact Real.sqrt_nonneg _
    have hnorm : ∀ (i : Fin (Jidx D).card) (ω : Ω),
        ‖Z i ω‖ = Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p (centeredScore D X y P (e.symm i).1 ω)) r c) ^ 2) := by
      intro i ω
      simp only [EuclideanSpace.norm_eq, Z, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      congr 1
      exact Fintype.sum_equiv Equiv.ulift _ _ (fun _ => rfl)
    have hZm : ∀ i, Measurable (Z i) := by
      intro i
      have hgi : Measurable (fun ω : Ω => fun cc : ULift (Fin (F.ncols p)) =>
          (F.unf p (centeredScore D X y P (e.symm i).1 ω)) r cc.down) := by
        rw [measurable_pi_iff]
        intro cc
        let Tclin : E →ₗ[ℝ] ℝ :=
          { toFun := fun v => (F.unf p v) r cc.down
            map_add' := by intro a b; simp only [map_add, Matrix.add_apply]
            map_smul' := by intro a b; simp only [map_smul, Matrix.smul_apply, RingHom.id_apply] }
        let Tc : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap Tclin
        have hTcv : ∀ v : E, Tc v = (F.unf p v) r cc.down := fun v => rfl
        have hcs_meas : Measurable (fun ω => centeredScore D X y P (e.symm i).1 ω) := by
          have h : Measurable (fun ω => y (e.symm i).1 ω • X (e.symm i).1 ω - ∫ ω', y (e.symm i).1 ω' • X (e.symm i).1 ω' ∂P) :=
            ((hy (e.symm i).1).smul (hX (e.symm i).1)).sub measurable_const
          simpa only [centeredScore] using h
        have h1 : Measurable (fun ω => Tc (centeredScore D X y P (e.symm i).1 ω)) := Tc.continuous.measurable.comp hcs_meas
        simpa only [hTcv] using h1
      have hZeq : Z i = WithLp.toLp 2 ∘ (fun ω : Ω => fun cc : ULift (Fin (F.ncols p)) =>
          (F.unf p (centeredScore D X y P (e.symm i).1 ω)) r cc.down) := rfl
      rw [hZeq]
      exact (WithLp.measurable_toLp 2 (ULift (Fin (F.ncols p)) → ℝ)).comp hgi
    have hZindep : iIndepFun (fun i => Z i) P := by
      have hbase : iIndepFun (fun i : Fin (Jidx D).card => fun ω (c : Fin (F.ncols p)) => (F.unf p (centeredScore D X y P (e.symm i).1 ω)) r c) P :=
        iIndepFun.precomp e.symm.injective (hb p r)
      have hgmeas : Measurable (fun v : (Fin (F.ncols p) → ℝ) => WithLp.toLp 2 (fun cc : ULift (Fin (F.ncols p)) => v cc.down)) := by
        have hh : Measurable (fun v : (Fin (F.ncols p) → ℝ) => fun cc : ULift (Fin (F.ncols p)) => v cc.down) := by
          rw [measurable_pi_iff]
          intro cc
          exact measurable_pi_apply (cc.down)
        exact (WithLp.measurable_toLp 2 (ULift (Fin (F.ncols p)) → ℝ)).comp hh
      have hcomp := hbase.comp (fun (_ : Fin (Jidx D).card) => fun v : (Fin (F.ncols p) → ℝ) => WithLp.toLp 2 (fun cc : ULift (Fin (F.ncols p)) => v cc.down)) (fun _ => hgmeas)
      simpa only [Function.comp, Z] using hcomp
    have hZmemLp : ∀ i, MemLp (Z i) 2 P := by
      intro i
      have hSq : Integrable (fun ω => ‖Z i ω‖ ^ 2) P := by
        have hpoint : (fun ω => ‖Z i ω‖ ^ 2) = (fun ω => ∑ c : Fin (F.ncols p), ((F.unf p (centeredScore D X y P (e.symm i).1 ω)) r c) ^ 2) := by
          funext ω
          rw [hnorm i ω, Real.sq_sqrt (Finset.sum_nonneg (fun c _ => sq_nonneg _))]
        rw [hpoint]
        exact (hc (e.symm i).1 (e.symm i).2 p r).1
      exact (MeasureTheory.memLp_two_iff_integrable_sq_norm (hZm i).aestronglyMeasurable).mpr hSq
    have hZint : ∀ i, Integrable (Z i) P := fun i => (hZmemLp i).integrable (by norm_num : (1:ENNReal) ≤ 2)
    have hZint2 : ∀ i, Integrable (fun ω => ‖Z i ω‖ ^ 2) P := by
      intro i
      have hpoint : (fun ω => ‖Z i ω‖ ^ 2) = (fun ω => ∑ c : Fin (F.ncols p), ((F.unf p (centeredScore D X y P (e.symm i).1 ω)) r c) ^ 2) := by
        funext ω
        rw [hnorm i ω, Real.sq_sqrt (Finset.sum_nonneg (fun c _ => sq_nonneg _))]
      rw [hpoint]
      exact (hc (e.symm i).1 (e.symm i).2 p r).1
    have hZvar : ∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P ≤ (sigmaSP D F.toTensorFrame X y P p) ^ 2 := by
      intro i
      have hpoint : (fun ω => ‖Z i ω‖ ^ 2) = (fun ω => ∑ c : Fin (F.ncols p), ((F.unf p (centeredScore D X y P (e.symm i).1 ω)) r c) ^ 2) := by
        funext ω
        rw [hnorm i ω, Real.sq_sqrt (Finset.sum_nonneg (fun c _ => sq_nonneg _))]
      rw [hpoint]
      exact (hc (e.symm i).1 (e.symm i).2 p r).2
    have hZmean : ∀ i, ∫ ω, Z i ω ∂P = 0 := by
      intro i
      let g : Ω → (ULift (Fin (F.ncols p)) → ℝ) := fun ω cc => (F.unf p (centeredScore D X y P (e.symm i).1 ω)) r cc.down
      let T : (ULift (Fin (F.ncols p)) → ℝ) →L[ℝ] EuclideanSpace ℝ (ULift (Fin (F.ncols p))) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun v => WithLp.toLp 2 v
            map_add' := fun a b => rfl
            map_smul' := fun a b => rfl }
      have hTv : ∀ v, T v = WithLp.toLp 2 v := fun v => rfl
      have hZeq : ∀ ω, Z i ω = T (g ω) := fun ω => by rw [hTv]
      have hrow_int : Integrable (fun ω (c : Fin (F.ncols p)) => (F.unf p (centeredScore D X y P (e.symm i).1 ω)) r c) P :=
        (ha (e.symm i).1 (e.symm i).2 p r).2.2.1
      have hrow_mean : ∫ ω, (fun c : Fin (F.ncols p) => (F.unf p (centeredScore D X y P (e.symm i).1 ω)) r c) ∂P = 0 :=
        (ha (e.symm i).1 (e.symm i).2 p r).2.2.2
      have hg_int : Integrable g P := by
        rw [MeasureTheory.integrable_pi_iff]
        intro cc
        have h := (MeasureTheory.integrable_pi_iff.mp hrow_int) cc.down
        exact h
      have hg_mean : ∫ ω, g ω ∂P = 0 := by
        funext cc
        change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ULift (Fin (F.ncols p)) => ℝ) cc) (∫ ω, g ω ∂P) = 0
        rw [← ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ULift (Fin (F.ncols p)) => ℝ) cc) hg_int]
        change ∫ ω, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (F.ncols p) => ℝ) cc.down) (fun c => (F.unf p (centeredScore D X y P (e.symm i).1 ω)) r c) ∂P = 0
        rw [ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (F.ncols p) => ℝ) cc.down) hrow_int]
        rw [hrow_mean]
        simp
      simp only [hZeq]
      rw [ContinuousLinearMap.integral_comp_comm T hg_int]
      rw [hg_mean]
      exact map_zero T
    have hZpsi : ∀ i, wobPsi1Norm (fun ω => ‖Z i ω‖) P ≤ ENNReal.ofReal (KSPp p) := by
      intro i
      have heq : (fun ω => ‖Z i ω‖) = (fun ω => Real.sqrt (∑ c : Fin (F.ncols p), (((F.unf p) (centeredScore D X y P (e.symm i).1 ω)) r c) ^ 2)) := by
        funext ω; rw [hnorm i ω]
      rw [heq]
      exact (hKSP p hp).2 (e.symm i).1 (e.symm i).2 r
    have hZdegen : sigmaSP D F.toTensorFrame X y P p = 0 → ∀ i, Z i =ᵐ[P] 0 := by
      intro hσ0 i
      have hle0 : ∫ ω, ‖Z i ω‖ ^ 2 ∂P ≤ 0 := by simpa [hσ0] using hZvar i
      have hzero : ∫ ω, ‖Z i ω‖ ^ 2 ∂P = 0 :=
        le_antisymm hle0 (integral_nonneg (fun ω => sq_nonneg (‖Z i ω‖)))
      have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (‖Z i ω‖)) (hZint2 i)).mp hzero
      filter_upwards [hae] with ω hω
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
    have hv : 1 ≤ vSP F.toTensorFrame (I_SP.card : ℝ) p t := by
      unfold vSP
      have hcard : (1 : ℝ) ≤ (I_SP.card : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨p, hp⟩) : 1 ≤ I_SP.card)
      have hnrow' : (1 : ℝ) ≤ (F.nrows p : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (hnrow p) : 1 ≤ F.nrows p)
      have hlog : 0 ≤ Real.log (2 * (I_SP.card : ℝ) * (F.nrows p : ℝ)) := by
        apply Real.log_nonneg
        nlinarith [hcard, hnrow']
      linarith [hlog]
    have hmain := hOB (Jidx D).card hm (EuclideanSpace ℝ (ULift (Fin (F.ncols p)))) c (KSPp p) (sigmaSP D F.toTensorFrame X y P p) hKpos hσ_nn Z hZm hZindep hZint hZmemLp hZint2 hZvar hZmean hZpsi hZdegen (vSP F.toTensorFrame (I_SP.card : ℝ) p t) hv
    have hnorm2 : ∀ ω : Ω, Real.sqrt (∑ c : Fin (F.ncols p), (∑ j ∈ Jidx D, afun D j * (F.unf p (centeredScore D X y P j ω)) r c) ^ 2) = ‖∑ i, c i • Z i ω‖ := by
      intro ω
      have hreindex : ∀ (cc : ULift (Fin (F.ncols p))), (∑ j ∈ Jidx D, afun D j * (F.unf p (centeredScore D X y P j ω)) r cc.down) = ∑ i : Fin (Jidx D).card, c i * ((F.unf p (centeredScore D X y P (e.symm i).1 ω)) r cc.down) := by
        intro cc
        refine Finset.sum_bij (fun (j : HetIdx D) (hj : j ∈ Jidx D) => e ⟨j, hj⟩) (fun j hj => Finset.mem_univ _) ?_ ?_ ?_
        · intro j1 hj1 j2 hj2 heq
          have h2 : (⟨j1, hj1⟩ : ↥(Jidx D)) = ⟨j2, hj2⟩ := e.injective heq
          exact congrArg Subtype.val h2
        · intro i _
          exact ⟨(e.symm i).1, (e.symm i).2, Equiv.apply_symm_apply e i⟩
        · intro j hj
          simp only [c, Equiv.symm_apply_apply, Subtype.coe_mk]
      have hLHS : (∑ i, c i • Z i ω) = WithLp.toLp 2 (fun cc : ULift (Fin (F.ncols p)) => ∑ j ∈ Jidx D, afun D j * (F.unf p (centeredScore D X y P j ω)) r cc.down) := by
        let T : (ULift (Fin (F.ncols p)) → ℝ) →L[ℝ] EuclideanSpace ℝ (ULift (Fin (F.ncols p))) :=
          LinearMap.toContinuousLinearMap
            { toFun := fun v => WithLp.toLp 2 v
              map_add' := fun a b => rfl
              map_smul' := fun a b => rfl }
        have hTv : ∀ v, T v = WithLp.toLp 2 v := fun v => rfl
        have hZi : ∀ i, Z i ω = T (fun cc => (F.unf p (centeredScore D X y P (e.symm i).1 ω)) r cc.down) := fun i => by rw [hTv]
        calc ∑ i, c i • Z i ω
            = ∑ i, c i • T (fun cc => (F.unf p (centeredScore D X y P (e.symm i).1 ω)) r cc.down) := by simp only [hZi]
          _ = ∑ i, T (c i • (fun cc => (F.unf p (centeredScore D X y P (e.symm i).1 ω)) r cc.down)) := by simp only [map_smul]
          _ = T (∑ i, c i • (fun cc => (F.unf p (centeredScore D X y P (e.symm i).1 ω)) r cc.down)) := by rw [← map_sum]
          _ = WithLp.toLp 2 (fun cc => ∑ j ∈ Jidx D, afun D j * (F.unf p (centeredScore D X y P j ω)) r cc.down) := by
            rw [hTv]
            congr 1
            funext cc
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact (hreindex cc).symm
      rw [hLHS, EuclideanSpace.norm_eq]
      simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      congr 1
      rw [Fintype.sum_equiv Equiv.ulift (fun cc : ULift (Fin (F.ncols p)) => (∑ j ∈ Jidx D, afun D j * (F.unf p (centeredScore D X y P j ω)) r cc.down) ^ 2) (fun c : Fin (F.ncols p) => (∑ j ∈ Jidx D, afun D j * (F.unf p (centeredScore D X y P j ω)) r c) ^ 2) (fun _ => rfl)]
    have hrad : Co * (sigmaSP D F.toTensorFrame X y P p * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D) + KSPp p * (1 + logPlus (C1o * KSPp p / sigmaSP D F.toTensorFrame X y P p)) * aMax D * vSP F.toTensorFrame (I_SP.card : ℝ) p t) = Co * (sigmaSP D F.toTensorFrame X y P p * wobCoeffL2 c * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t) + KSPp p * wobEll C1o (KSPp p) (sigmaSP D F.toTensorFrame X y P p) * wobCoeffLinf c * vSP F.toTensorFrame (I_SP.card : ℝ) p t) := by
      have hSq : (∑ j ∈ Jidx D, (afun D j) ^ 2) = ∑ i : Fin (Jidx D).card, (c i) ^ 2 := by
        refine Finset.sum_bij (fun (j : HetIdx D) (hj : j ∈ Jidx D) => e ⟨j, hj⟩) (fun j hj => Finset.mem_univ _) ?_ ?_ ?_
        · intro j1 hj1 j2 hj2 heq; exact congrArg Subtype.val (e.injective heq)
        · intro i _; exact ⟨(e.symm i).1, (e.symm i).2, Equiv.apply_symm_apply e i⟩
        · intro j hj; simp only [c, Equiv.symm_apply_apply, Subtype.coe_mk]
      have hv_nn : 0 ≤ vSP F.toTensorFrame (I_SP.card : ℝ) p t := le_trans (by norm_num) hv
      have hsqrt1 : Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D) = wobCoeffL2 c * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t) := by
        have hmEff : vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D = vSP F.toTensorFrame (I_SP.card : ℝ) p t * (∑ j ∈ Jidx D, (afun D j) ^ 2) := by
          rw [mEff, div_eq_mul_inv, inv_inv]
        rw [hmEff, Real.sqrt_mul hv_nn, wobCoeffL2, hSq]
        ring
      have hT1 : sigmaSP D F.toTensorFrame X y P p * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D) = sigmaSP D F.toTensorFrame X y P p * wobCoeffL2 c * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t) := by
        rw [hsqrt1]; ring
      have hE : 1 + logPlus (C1o * KSPp p / sigmaSP D F.toTensorFrame X y P p) = wobEll C1o (KSPp p) (sigmaSP D F.toTensorFrame X y P p) := by
        by_cases hσ : sigmaSP D F.toTensorFrame X y P p = 0
        · rw [hσ]; simp [wobEll, logPlus]
        · rw [wobEll, if_neg hσ]
          simp only [logPlus, wobLogPlus]
      have hA : aMax D = wobCoeffLinf c := by
        have hbdA : BddAbove (Set.range (fun j' : HetIdx D => ⨆ (_ : j' ∈ Jidx D), afun D j')) :=
          (Set.finite_range _).bddAbove
        have hbdT : BddAbove (Set.range (fun i : Fin (Jidx D).card => |c i|)) :=
          (Set.finite_range _).bddAbove
        have hSnn : 0 ≤ ⨆ j' ∈ Jidx D, afun D j' := by
          obtain ⟨j0, hj0⟩ := hJne
          have hb1 : BddAbove (Set.range (fun (_ : j0 ∈ Jidx D) => afun D j0)) :=
            ⟨_, by rintro _ ⟨_, rfl⟩; exact le_refl _⟩
          exact le_trans (ha_nonneg j0 hj0) (le_trans (le_ciSup hb1 hj0) (le_ciSup hbdA j0))
        have hTnn : 0 ≤ ⨆ i : Fin (Jidx D).card, |c i| := by
          haveI : Nonempty (Fin (Jidx D).card) := ⟨⟨0, hm⟩⟩
          exact le_trans (abs_nonneg (c ⟨0, hm⟩)) (le_ciSup hbdT ⟨0, hm⟩)
        rw [aMax, wobCoeffLinf]
        apply le_antisymm
        · haveI hHne : Nonempty (HetIdx D) := ⟨hJne.choose⟩
          apply ciSup_le
          intro j
          by_cases hj : j ∈ Jidx D
          · haveI : Nonempty (j ∈ Jidx D) := ⟨hj⟩
            apply ciSup_le
            intro _
            have h1 : afun D j = c (e ⟨j, hj⟩) := by
              simp only [c, Equiv.symm_apply_apply, Subtype.coe_mk]
            rw [h1]
            exact le_trans (le_abs_self _) (le_ciSup hbdT (e ⟨j, hj⟩))
          · have h0 : (⨆ (_ : j ∈ Jidx D), afun D j) = 0 := by simp [hj]
            rw [h0]
            exact hTnn
        · haveI : Nonempty (Fin (Jidx D).card) := ⟨⟨0, hm⟩⟩
          apply ciSup_le
          intro i
          show |afun D (e.symm i).1| ≤ ⨆ j' ∈ Jidx D, afun D j'
          rw [abs_le]
          refine ⟨by linarith [hSnn, ha_nonneg (e.symm i).1 (e.symm i).2], ?_⟩
          have hb1 : BddAbove (Set.range (fun (_ : (e.symm i).1 ∈ Jidx D) => afun D (e.symm i).1)) :=
            ⟨_, by rintro _ ⟨_, rfl⟩; exact le_refl _⟩
          exact le_trans (le_ciSup hb1 (e.symm i).2) (le_ciSup hbdA (e.symm i).1)
      have hT2 : KSPp p * (1 + logPlus (C1o * KSPp p / sigmaSP D F.toTensorFrame X y P p)) * aMax D = KSPp p * wobEll C1o (KSPp p) (sigmaSP D F.toTensorFrame X y P p) * wobCoeffLinf c := by
        rw [hE, hA]
      rw [hT1, hT2]
    simp only [hnorm2, hrad]
    exact hmain
  exact ⟨ha, hb, hc, hd, he⟩
  /- @proof-region region.target-node.session.bd713909fd5531dc end -/

end Statlib.Imported

