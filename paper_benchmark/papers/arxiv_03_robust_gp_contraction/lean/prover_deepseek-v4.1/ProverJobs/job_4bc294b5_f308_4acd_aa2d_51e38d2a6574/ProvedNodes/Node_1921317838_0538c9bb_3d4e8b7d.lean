import Lean
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Vocabulary
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Base
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.ProvedNodes.Node_1269471070_32907474_bece03a6
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.ProvedNodes.Node_767675957_3f4b94d1_a13e6ec7
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.ExternalNodes.Node_44507bba082747f693f1

namespace PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Statlib.Imported
open PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem posterior_events_measurable_0538c9bb : ∀ (d n : ℕ)
    (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set ((Fin d → ℝ) → ℝ))
    (hF : ∀ f ∈ F, Continuous f)
    (prior : Measure ↥F) [IsProbabilityMeasure prior]
    (f0 : ↥F)
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (m : ℕ) (eps : ℝ) (c : ℝ),
    MeasurableSet (supCloseSet F f0 eps) ∧
      Measurable (fun D : SampleSpace d n =>
        posteriorMinimum F prior f0 sigma lam D m (supCloseSet F f0 eps)) ∧
      MeasurableSet {D : SampleSpace d n |
        ENNReal.ofReal c ≤
          posteriorMinimum F prior f0 sigma lam D m (supCloseSet F f0 eps)} := by
  /- @proof-region region.target-node.session.5755e17ded8978a5 begin -/
  intro d n P_X _ sigma hsigma F hF prior _ f0 lam hlam_pos hlam_lt m eps c
  classical
  have hS : MeasurableSet (supCloseSet F f0 eps) := by
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Fin d → ℝ)
    have hEq : supCloseSet F f0 eps =
        {f : ↥F | ∀ k : ℕ,
          ENNReal.ofReal
            |((f : (Fin d → ℝ) → ℝ) (u k)) - ((f0 : (Fin d → ℝ) → ℝ) (u k))| ≤
            ENNReal.ofReal eps} := by
      ext f
      constructor
      · intro hf k
        have hle :
            ENNReal.ofReal
              |((f : (Fin d → ℝ) → ℝ) (u k)) - ((f0 : (Fin d → ℝ) → ℝ) (u k))| ≤
              supNorm (fun x : Fin d → ℝ =>
                (f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x) :=
          le_iSup (fun x : Fin d → ℝ =>
            ENNReal.ofReal
              |((f : (Fin d → ℝ) → ℝ) x) - ((f0 : (Fin d → ℝ) → ℝ) x)|) (u k)
        exact le_trans hle hf
      · intro hf
        change (⨆ x : Fin d → ℝ,
          ENNReal.ofReal
            |((f : (Fin d → ℝ) → ℝ) x) - ((f0 : (Fin d → ℝ) → ℝ) x)|) ≤
            ENNReal.ofReal eps
        apply iSup_le
        intro x
        have hcont_f : Continuous (f : (Fin d → ℝ) → ℝ) := hF f.1 f.2
        have hcont_f0 : Continuous (f0 : (Fin d → ℝ) → ℝ) := hF f0.1 f0.2
        have hcont : Continuous (fun z : Fin d → ℝ =>
            ENNReal.ofReal
              |((f : (Fin d → ℝ) → ℝ) z) - ((f0 : (Fin d → ℝ) → ℝ) z)|) :=
          ENNReal.continuous_ofReal.comp
            (continuous_abs.comp (hcont_f.sub hcont_f0))
        have hclose : ∀ n : ℕ, ∃ k : ℕ, dist (u k) x < (1 : ℝ) / (n + 1) := by
          intro n
          have hpos : 0 < (1 : ℝ) / (n + 1) := by positivity
          rcases Metric.mem_closure_iff.mp (hu x) ((1 : ℝ) / (n + 1)) hpos with
            ⟨y, hy, hdist⟩
          rcases hy with ⟨k, rfl⟩
          exact ⟨k, by simpa [dist_comm] using hdist⟩
        choose v hv using hclose
        have hvtend : Tendsto (fun n => u (v n)) atTop (nhds x) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, ?_⟩
          intro n hn
          have hNlt : (1 : ℝ) / (N + 1) < ε := by
            have h1 : (1 : ℝ) / ε < (N : ℝ) := hN
            have h2 : (1 : ℝ) / ε < (N : ℝ) + 1 := by linarith
            have h3 : (1 : ℝ) < ((N : ℝ) + 1) * ε := by
              have h4 := mul_lt_mul_of_pos_right h2 hε
              have h5 : (1 : ℝ) / ε * ε = 1 := by field_simp
              nlinarith
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
            simpa [mul_comm] using h3
          have hden : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
            have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          have hle : (1 : ℝ) / (n + 1) ≤ (1 : ℝ) / (N + 1) :=
            one_div_le_one_div_of_le (by positivity) hden
          exact lt_of_lt_of_le (hv n) (le_trans hle (le_of_lt hNlt))
        have hseq := (hcont.tendsto x).comp hvtend
        exact le_of_tendsto hseq (Filter.Eventually.of_forall (fun k => hf (v k)))
    rw [hEq]
    rw [show {f : ↥F | ∀ k : ℕ,
        ENNReal.ofReal
          |((f : (Fin d → ℝ) → ℝ) (u k)) - ((f0 : (Fin d → ℝ) → ℝ) (u k))| ≤
          ENNReal.ofReal eps} =
        ⋂ k : ℕ, {f : ↥F |
          ENNReal.ofReal
            |((f : (Fin d → ℝ) → ℝ) (u k)) - ((f0 : (Fin d → ℝ) → ℝ) (u k))| ≤
            ENNReal.ofReal eps} by
      ext f
      simp]
    apply MeasurableSet.iInter
    intro k
    let φ : ℝ → ENNReal := fun z =>
      ENNReal.ofReal |z - ((f0 : (Fin d → ℝ) → ℝ) (u k))|
    have hφcont : Continuous φ := by
      dsimp [φ]
      exact ENNReal.continuous_ofReal.comp
        (continuous_abs.comp (continuous_id.sub continuous_const))
    have hmeasφ : Measurable (fun f : ↥F => φ ((f : (Fin d → ℝ) → ℝ) (u k))) :=
      hφcont.measurable.comp ((measurable_pi_apply (u k)).comp measurable_subtype_coe)
    have hpre : {f : ↥F | φ ((f : (Fin d → ℝ) → ℝ) (u k)) ≤ ENNReal.ofReal eps} =
        (fun f : ↥F => φ ((f : (Fin d → ℝ) → ℝ) (u k))) ⁻¹' Set.Iic (ENNReal.ofReal eps) := rfl
    rw [hpre]
    exact hmeasφ (isClosed_Iic.measurableSet)
  refine ⟨hS, ?_, ?_⟩
  · exact posterior_minimum_measurable_3f4b94d1 d n P_X sigma hsigma F hF f0
      lam hlam_pos hlam_lt prior m eps hS
  · have hPost := posterior_minimum_measurable_3f4b94d1 d n P_X sigma hsigma F hF f0
        lam hlam_pos hlam_lt prior m eps hS
    exact hPost (isClosed_Ici.measurableSet)
  /- @proof-region region.target-node.session.5755e17ded8978a5 end -/

end

end Statlib.Imported

