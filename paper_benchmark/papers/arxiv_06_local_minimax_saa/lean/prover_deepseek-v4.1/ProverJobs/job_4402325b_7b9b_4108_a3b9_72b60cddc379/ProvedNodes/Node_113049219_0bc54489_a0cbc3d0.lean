import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1361377419_422301cf_7f5e4866
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_642738590_6abad0ce_8b14226f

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
theorem local_minimax_finite_net_bound_0bc54489 : ∀ (d : ℕ)
    (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (n : ℕ)
    (hn : 1 ≤ n)
    (M : ℝ)
    (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pd : Sigma.PosDef),
    let q : Policy d n Omega → Vec d → ℝ := fun pi t =>
      ∫ x : Fin n → Vec d,
        (supportFunction Omega (localMean n mu t) -
          eucDot (pi.1 x).1 (localMean n mu t))
        ∂(sampleMeasure n (localMean n mu t) Sigma)
    ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset (Vec d), ∃ hF : F.Nonempty,
        (∀ t ∈ F, t ∈ localBall M) ∧
        R n M Sigma mu Omega ≤
          sInf { r : ℝ | ∃ pi : Policy d n Omega,
            r = F.sup' hF (fun t => q pi t) } + ε := by
  /- @proof-region region.target-node.session.4b81b856651f5d93 begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_pd
  intro q
  intro ε hε
  obtain ⟨F, hF, hFsub, hFapprox⟩ :=
    uniform_finite_net_q_approximation_6abad0ce d Omega hOmega_compact hOmega_zero mu n hn M hM
      Sigma hSigma_symm hSigma_pd ε hε
  refine ⟨F, hF, hFsub, ?_⟩
  let Bfun : Policy d n Omega → ℝ := fun pi => F.sup' hF (fun t => q pi t)
  let T : Set ℝ := {r : ℝ | ∃ pi : Policy d n Omega, r = Bfun pi}
  have h0mem : (0 : Vec d) ∈ localBall M := by
    simp [localBall, eucNorm, eucDot, hM.le]
  have hrisk_le : ∀ pi : Policy d n Omega,
      policyRisk n M Sigma mu Omega pi ≤ Bfun pi + ε := by
    intro pi
    unfold policyRisk
    apply csSup_le
    · exact ⟨q pi 0, 0, h0mem, rfl⟩
    · rintro r ⟨t, ht, rfl⟩
      exact hFapprox pi t ht
  have hdot_cont : ∀ z : Vec d, Continuous (fun w : Vec d => eucDot w z) := by
    intro z
    unfold eucDot
    exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)
  have hle_support : ∀ (z : Vec d) (w : Omega), eucDot (w : Vec d) z ≤ supportFunction Omega z := by
    intro z w
    unfold supportFunction
    refine le_ciSup (f := fun v : Omega => eucDot (v : Vec d) z) ?_ w
    rcases (hOmega_compact.image (hdot_cont z)).bddAbove with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact hC ⟨(v : Vec d), v.2, rfl⟩
  have h_nonneg : ∀ (pi : Policy d n Omega) (t : Vec d), 0 ≤ q pi t := by
    intro pi t
    apply integral_nonneg
    intro x
    exact sub_nonneg.mpr (hle_support (localMean n mu t) (pi.1 x))
  have hrisk_nonneg : ∀ pi : Policy d n Omega,
      0 ≤ policyRisk n M Sigma mu Omega pi := by
    intro pi
    have hbdd : BddAbove {r : ℝ | ∃ t : Vec d, t ∈ localBall M ∧ r = q pi t} := by
      refine ⟨Bfun pi + ε, ?_⟩
      rintro r ⟨t, ht, rfl⟩
      exact hFapprox pi t ht
    have hq0_le : q pi 0 ≤ policyRisk n M Sigma mu Omega pi := by
      unfold policyRisk
      exact le_csSup hbdd ⟨0, h0mem, rfl⟩
    exact le_trans (h_nonneg pi 0) hq0_le
  have hR_bddBelow : BddBelow {r : ℝ | ∃ pi : Policy d n Omega,
      r = policyRisk n M Sigma mu Omega pi} := by
    refine ⟨0, ?_⟩
    rintro r ⟨pi, rfl⟩
    exact hrisk_nonneg pi
  let pi0 : Policy d n Omega := ⟨fun _ => ⟨0, hOmega_zero⟩, measurable_const⟩
  have hR_le_each : ∀ pi : Policy d n Omega,
      R n M Sigma mu Omega ≤ Bfun pi + ε := by
    intro pi
    have h1 : R n M Sigma mu Omega ≤ policyRisk n M Sigma mu Omega pi := by
      unfold R
      exact csInf_le hR_bddBelow ⟨pi, rfl⟩
    exact le_trans h1 (hrisk_le pi)
  have hR_sub : R n M Sigma mu Omega - ε ≤ sInf T := by
    apply le_csInf
    · exact ⟨Bfun pi0, pi0, rfl⟩
    · intro r hr
      rcases hr with ⟨pi, rfl⟩
      exact sub_le_iff_le_add.mpr (hR_le_each pi)
  change R n M Sigma mu Omega ≤ sInf T + ε
  linarith
  /- @proof-region region.target-node.session.4b81b856651f5d93 end -/

end Statlib.Imported

