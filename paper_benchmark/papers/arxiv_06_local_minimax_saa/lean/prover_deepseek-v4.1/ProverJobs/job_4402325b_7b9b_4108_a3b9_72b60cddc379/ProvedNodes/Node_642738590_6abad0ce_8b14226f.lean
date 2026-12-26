import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4190332545_8ed26dc9_2e39034d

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
theorem uniform_finite_net_q_approximation_6abad0ce : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pos : Matrix.PosDef Sigma),
    ∀ eta : ℝ, 0 < eta →
      ∃ F : Finset (Vec d), ∃ hF : F.Nonempty,
        (∀ f ∈ F, f ∈ localBall M) ∧
          ∀ (π : Policy d n Omega) (t : Vec d), t ∈ localBall M →
            (∫ x : Fin n → Vec d,
              (supportFunction Omega (localMean n mu t) -
                eucDot (π.1 x).1 (localMean n mu t))
              ∂(sampleMeasure n (localMean n mu t) Sigma)) ≤
            F.sup' hF (fun f =>
              ∫ x : Fin n → Vec d,
                (supportFunction Omega (localMean n mu f) -
                  eucDot (π.1 x).1 (localMean n mu f))
                ∂(sampleMeasure n (localMean n mu f) Sigma)) + eta := by
  /- @proof-region region.target-node.session.36b8f5065d6e449d begin -/
  intro d Omega hOmega_compact hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_pos
  intro eta heta
  obtain ⟨delta, hdelta_pos, hdelta⟩ :=
    uniform_equicontinuity_q_pi_on_local_ball_8ed26dc9 d Omega hOmega_compact
      hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_pos eta heta
  have hcont : Continuous (eucNorm : Vec d → ℝ) := by
    unfold eucNorm eucDot
    continuity
  have hclosed : IsClosed (localBall (d := d) M) := by
    simpa [localBall] using
      (isClosed_le (f := eucNorm) (g := fun _ : Vec d => M) hcont continuous_const)
  have hbox_compact : IsCompact {x : Vec d | ∀ i : Fin d, x i ∈ Set.Icc (-M) M} := by
    simpa using
      (isCompact_pi_infinite
        (fun _ : Fin d => (isCompact_Icc : IsCompact (Set.Icc (-M) M))))
  have hsubset : localBall (d := d) M ⊆ {x : Vec d | ∀ i : Fin d, x i ∈ Set.Icc (-M) M} := by
    intro x hx i
    have hxi_sum : x i ^ 2 ≤ ∑ j : Fin d, x j ^ 2 := by
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have habs : |x i| ≤ eucNorm x := by
      unfold eucNorm eucDot
      simpa [sq] using (Real.abs_le_sqrt hxi_sum)
    exact abs_le.mp (le_trans habs hx)
  have hKcompact : IsCompact (localBall (d := d) M) :=
    hbox_compact.of_isClosed_subset hclosed hsubset
  let U : Vec d → Set (Vec d) := fun x => {y : Vec d | eucNorm (y - x) < delta}
  have hU_nhds : ∀ x ∈ localBall (d := d) M, U x ∈ 𝓝 x := by
    intro x hx
    have hopen : IsOpen (U x) := by
      have hsubcont : Continuous (fun y : Vec d => eucNorm (y - x)) :=
        hcont.comp (continuous_id.sub continuous_const)
      exact isOpen_lt hsubcont continuous_const
    exact hopen.mem_nhds (by simp [U, eucNorm, eucDot, hdelta_pos])
  obtain ⟨F, hFsub, hFcover⟩ := hKcompact.elim_nhds_subcover U hU_nhds
  have hzeroK : (0 : Vec d) ∈ localBall (d := d) M := by
    simpa [localBall, eucNorm, eucDot] using hM.le
  have hFne : F.Nonempty := by
    have hmem : (0 : Vec d) ∈ ⋃ x ∈ F, U x := hFcover hzeroK
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨x, hxF, _⟩ := hmem
    exact ⟨x, hxF⟩
  refine ⟨F, hFne, hFsub, ?_⟩
  intro π t ht
  let q : Vec d → ℝ := fun z =>
    ∫ x : Fin n → Vec d,
      (supportFunction Omega (localMean n mu z) -
        eucDot (π.1 x).1 (localMean n mu z))
      ∂(sampleMeasure n (localMean n mu z) Sigma)
  change q t ≤ F.sup' hFne q + eta
  have hmem : t ∈ ⋃ x ∈ F, U x := hFcover ht
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨f, hfF, hdist⟩ := hmem
  have hfK : f ∈ localBall (d := d) M := hFsub f hfF
  have hdiff : |q t - q f| < eta := hdelta f hfK t ht hdist π
  have hle : q t ≤ q f + eta := by
    have hlt : q t - q f < eta := (abs_sub_lt_iff.mp hdiff).1
    linarith
  have hsup : q f ≤ F.sup' hFne q := Finset.le_sup' (s := F) (f := q) hfF
  linarith
  /- @proof-region region.target-node.session.36b8f5065d6e449d end -/

end Statlib.Imported

