import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1168846978_a43cfaab_8e3075f6
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3179403748_a6527564_fdc6cb1c
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4102786802_edbdfa3c_440507a8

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
theorem fiber_equicontinuity_finite_net_1b29a645 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef)
    (t : Vec d) (ht : t ∈ localBall M)
    (rho : ℝ) (hrho : 0 < rho),
    ∃ S : Set (Vec d),
      S.Finite ∧
      S ⊆ { s : Vec d | s ∈ localBall M ∧
        ∀ w : Vec d, Sigma.mulVec w = 0 →
          eucDot w (localMean n mu t) = eucDot w (localMean n mu s) } ∧
      ∀ s ∈ { s : Vec d | s ∈ localBall M ∧
        ∀ w : Vec d, Sigma.mulVec w = 0 →
          eucDot w (localMean n mu t) = eucDot w (localMean n mu s) },
        ∃ s' ∈ S, ∀ π : Policy d n Omega,
          |(∫ x : Fin n → Vec d,
              (supportFunction Omega (localMean n mu s) -
                eucDot (π.1 x).1 (localMean n mu s))
              ∂(sampleMeasure n (localMean n mu s) Sigma)) -
            (∫ x : Fin n → Vec d,
              (supportFunction Omega (localMean n mu s') -
                eucDot (π.1 x).1 (localMean n mu s'))
              ∂(sampleMeasure n (localMean n mu s') Sigma))| ≤ rho := by
  /- @proof-region region.target-node.session.208bfd38bb16b21f begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_psd t ht rho hrho
  classical
  let F : Set (Vec d) :=
    { s : Vec d | s ∈ localBall M ∧
      ∀ w : Vec d, Sigma.mulVec w = 0 →
        eucDot w (localMean n mu t) = eucDot w (localMean n mu s) }
  let q : Policy d n Omega → Vec d → ℝ := fun π s =>
    ∫ x : Fin n → Vec d,
      (supportFunction Omega (localMean n mu s) -
        eucDot (π.1 x).1 (localMean n mu s))
      ∂(sampleMeasure n (localMean n mu s) Sigma)
  have heucNorm_cont : Continuous (fun x : Vec d => eucNorm x) := by
    unfold eucNorm eucDot
    exact Real.continuous_sqrt.comp
      (continuous_finset_sum _ fun i _ =>
        (continuous_apply i).mul (continuous_apply i))
  have hF_compact : IsCompact F := by
    have hpiDot_le_norm : ∀ (x : Vec d) (i : Fin d), |x i| ≤ eucNorm x := by
      intro x i
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      unfold eucDot
      simpa [pow_two] using
        Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    have hK_closed : IsClosed (localBall (d := d) M) := by
      change IsClosed {x : Vec d | eucNorm x ≤ M}
      exact isClosed_le heucNorm_cont continuous_const
    have hK_subset : localBall (d := d) M ⊆ Metric.closedBall (0 : Vec d) M := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
      rw [pi_norm_le_iff_of_nonneg hM.le]
      intro i
      rw [Real.norm_eq_abs]
      exact (hpiDot_le_norm x i).trans hx
    have hK_compact : IsCompact (localBall (d := d) M) :=
      (ProperSpace.isCompact_closedBall (0 : Vec d) M).of_isClosed_subset hK_closed hK_subset
    have hF_closed : IsClosed F := by
      have hFeq :
          F = localBall (d := d) M ∩ ⋂ w : {w : Vec d // Sigma.mulVec w = 0},
            {s : Vec d |
              eucDot w.1 (localMean n mu t) = eucDot w.1 (localMean n mu s)} := by
        ext s
        simp only [F, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨hs, hproj⟩
          refine ⟨hs, ?_⟩
          intro w
          exact hproj w.1 w.2
        · rintro ⟨hs, hproj⟩
          refine ⟨hs, ?_⟩
          intro w hw
          exact hproj ⟨w, hw⟩
      rw [hFeq]
      apply IsClosed.inter hK_closed
      apply isClosed_iInter
      intro w
      apply isClosed_eq
      · unfold eucDot localMean
        continuity
      · unfold eucDot localMean
        continuity
    exact hK_compact.of_isClosed_subset hF_closed (fun s hs => hs.1)
  have hdelta :
      ∃ delta : ℝ, 0 < delta ∧
        ∀ s ∈ F, ∀ s' ∈ F, eucNorm (s - s') < delta →
          ∀ π : Policy d n Omega, |q π s - q π s'| ≤ rho := by
    obtain ⟨eta, heta_pos, delta0, hdelta0_pos, hrisk_bound⟩ :=
      local_policy_risk_lipschitz_from_tv_a43cfaab d n hn Omega
        hOmega_compact hOmega_zero mu M hM Sigma hSigma_symm hSigma_psd rho hrho
    obtain ⟨deltaTV, hdeltaTV_pos, hTV_bound⟩ :=
      uniform_tv_modulus_on_kernel_fiber_a6527564 d n hn Sigma
        hSigma_symm hSigma_psd mu t M hM ht eta heta_pos
    let delta : ℝ := min delta0 deltaTV
    have hdelta_pos : 0 < delta := lt_min hdelta0_pos hdeltaTV_pos
    refine ⟨delta, hdelta_pos, ?_⟩
    intro s hsF s' hs'F hs_dist π
    have hs_dist0 : eucNorm (s - s') < delta0 :=
      hs_dist.trans_le (min_le_left _ _)
    have hs_distTV : eucNorm (s - s') < deltaTV :=
      hs_dist.trans_le (min_le_right _ _)
    have hTV : sSup { r : ℝ |
        ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
          r = |((sampleMeasure n (localMean n mu s) Sigma) A).toReal -
                ((sampleMeasure n (localMean n mu s') Sigma) A).toReal| } < eta :=
      hTV_bound s s' hsF.1 hsF.2 hs'F.1 hs'F.2 hs_distTV
    have hπ := hrisk_bound s hsF.1 s' hs'F.1 hs_dist0 hTV π
    simpa [q] using hπ
  obtain ⟨delta, hdelta_pos, hdelta_bound⟩ := hdelta
  have hfinite_net :
      ∃ S : Set (Vec d), S.Finite ∧ S ⊆ F ∧
        ∀ s ∈ F, ∃ s' ∈ S, eucNorm (s - s') < delta := by
    let U : F → Set (Vec d) := fun s0 => {s : Vec d | eucNorm (s - s0.1) < delta}
    have hUopen : ∀ s0 : F, IsOpen (U s0) := by
      intro s0
      exact isOpen_lt (heucNorm_cont.comp (continuous_id.sub continuous_const)) continuous_const
    have hFcover : F ⊆ ⋃ s0 : F, U s0 := by
      intro s hs
      simp only [Set.mem_iUnion]
      refine ⟨⟨s, hs⟩, ?_⟩
      simp [U, eucNorm, eucDot, hdelta_pos]
    obtain ⟨T, hTcover⟩ := hF_compact.elim_finite_subcover U hUopen hFcover
    let S : Set (Vec d) := (fun s0 : F => s0.1) '' (T : Set F)
    refine ⟨S, ?_, ?_, ?_⟩
    · exact T.finite_toSet.image _
    · rintro _ ⟨s0, _, rfl⟩
      exact s0.2
    · intro s hs
      have hscover := hTcover hs
      simp only [Set.mem_iUnion] at hscover
      obtain ⟨s0, hs0T, hs0U⟩ := hscover
      refine ⟨s0.1, ⟨s0, hs0T, rfl⟩, ?_⟩
      simpa [U] using hs0U
  obtain ⟨S, hS_finite, hS_subset, hS_net⟩ := hfinite_net
  refine ⟨S, hS_finite, ?_, ?_⟩
  · simpa [F] using hS_subset
  · intro s hs
    have hsF : s ∈ F := by simpa [F] using hs
    obtain ⟨s', hs'S, hs'dist⟩ := hS_net s hsF
    refine ⟨s', hs'S, ?_⟩
    intro π
    simpa [q] using hdelta_bound s hsF s' (hS_subset hs'S) hs'dist π
  /- @proof-region region.target-node.session.208bfd38bb16b21f end -/

end Statlib.Imported

