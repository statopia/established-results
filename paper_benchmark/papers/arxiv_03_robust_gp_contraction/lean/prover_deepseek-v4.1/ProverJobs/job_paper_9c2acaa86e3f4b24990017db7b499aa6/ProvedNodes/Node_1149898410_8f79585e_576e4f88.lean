import Lean
import ProverJobs.job_paper_9c2acaa86e3f4b24990017db7b499aa6.Vocabulary
import ProverJobs.job_paper_9c2acaa86e3f4b24990017db7b499aa6.Base
import ProverJobs.job_paper_9c2acaa86e3f4b24990017db7b499aa6.ProvedNodes.Node_2234967202_24a266e4_c3835573
import ProverJobs.job_paper_9c2acaa86e3f4b24990017db7b499aa6.ProvedNodes.Node_3585040698_34d5bf7b_47d04408

namespace PaperProofTasks.job_paper_9c2acaa86e3f4b24990017db7b499aa6


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9c2acaa86e3f4b24990017db7b499aa6.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section

set_option autoImplicit false in
theorem fixed_sample_posterior_bound_8f79585e : ∀ (d : ℕ) (n : ℕ) (hn : 1 ≤ n) (m : ℕ)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (w : ℝ → ℝ)
    (lam : ℝ) (hlam : 0 ≤ lam) (tau : ℝ)
    (F0 : ℝ) (hF0_pos : 0 < F0)
    (epsilon : ℝ) (heps_nonneg : 0 ≤ epsilon) (heps_le : epsilon ≤ F0)
    (hw_nonneg : ∀ y : ℝ, 0 ≤ w y)
    (hw_le : ∀ y : ℝ, w y ≤ lam)
    (hw_sq : ∀ y : ℝ, y ^ 2 * w y ≤ lam * tau ^ 2)
    (F : Set ((Fin d → ℝ) → ℝ))
    (hF : ∀ f ∈ F, Continuous f)
    (f0 : ↥F)
    (hF0 : supNorm (f0 : (Fin d → ℝ) → ℝ) ≤ ENNReal.ofReal F0)
    (prior : Measure ↥F) [IsProbabilityMeasure prior]
    (z z' : SampleSpace d n)
    (hzz' : coordinateDifferenceCount z z' ≤ m)
    (S : Set ↥F) (hS : MeasurableSet S),
    generalizedPosteriorW F prior w sigma z' S
      ≤ ENNReal.ofReal
          (Real.exp ((m : ℝ) * lam / sigma ^ 2 * (tau ^ 2 + 4 * F0 ^ 2)))
        * posteriorRatio
            (maxPosteriorIntegral prior w sigma z f0 m S)
            (minPosteriorIntegral prior w sigma z f0 m (ballAround F f0 epsilon)) := by
  /- @proof-region region.target-node.session.3a336e4d821fb969 begin -/
  intro d n hn m sigma hsigma w lam hlam tau F0 hF0_pos epsilon heps_nonneg heps_le
    hw_nonneg hw_le hw_sq F hF f0 hF0 prior instPrior z z' hzz' S hS
  classical
  let O : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => z' i ≠ z i)
  let J : Finset (Fin n) := Finset.univ \ O
  have hOcard : O.card ≤ m := by
    have hcount : coordinateDifferenceCount z z' = O.card := by
      unfold coordinateDifferenceCount O
      congr 1
      ext i
      simp [ne_comm]
    simpa [hcount] using hzz'
  have hsand : ∀ f : (Fin d → ℝ) → ℝ,
      weightedSubLoss w sigma z J f ≤ weightedSubLoss w sigma z' Finset.univ f ∧
        weightedSubLoss w sigma z' Finset.univ f ≤
          weightedSubLoss w sigma z J f +
            (lam / sigma ^ 2) * ∑ i ∈ O, (tau ^ 2 + f (z' i).1 ^ 2) := by
    intro f
    simpa [O, J] using
      weighted_loss_contamination_sandwich_34d5bf7b d n hn sigma hsigma lam hlam tau
        w hw_nonneg hw_le hw_sq z z' f
  let h' : ↥F → ℝ := fun f =>
    Real.exp (- weightedSubLoss w sigma z' Finset.univ (f : (Fin d → ℝ) → ℝ))
  let hc : ↥F → ℝ := fun f =>
    Real.exp (- weightedSubLoss w sigma z J (f : (Fin d → ℝ) → ℝ))
  have hgen := generalized_posterior_mass_24a266e4 d n F prior sigma hsigma w hw_nonneg z' S hS
  dsimp only at hgen
  obtain ⟨h'_meas, h'_bound, hZ'_pos, hprob, hratio_eq, hpost_le_one⟩ := hgen
  have hloss_nonneg : ∀ (data : SampleSpace d n) (K : Finset (Fin n))
      (f : (Fin d → ℝ) → ℝ), 0 ≤ weightedSubLoss w sigma data K f := by
    intro data K f
    unfold weightedSubLoss
    refine mul_nonneg ?_ (Finset.sum_nonneg ?_)
    · positivity
    · intro i hi
      exact mul_nonneg (hw_nonneg _) (sq_nonneg _)
  have hc_bound : ∀ f : ↥F, 0 < hc f ∧ hc f ≤ 1 := by
    intro f
    constructor
    · exact Real.exp_pos _
    · have h := hloss_nonneg z J (f : (Fin d → ℝ) → ℝ)
      calc
        hc f = Real.exp (-weightedSubLoss w sigma z J (f : (Fin d → ℝ) → ℝ)) := rfl
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
  have heval_meas : ∀ x : Fin d → ℝ, Measurable (fun f : ↥F =>
      (f : (Fin d → ℝ) → ℝ) x) := by
    intro x
    exact (measurable_pi_apply x).comp measurable_subtype_coe
  have hc_meas : Measurable hc := by
    have hsum_meas : Measurable (fun f : ↥F =>
        ∑ i ∈ J, w (z i).2 *
          (((f : (Fin d → ℝ) → ℝ) (z i).1 - (z i).2) ^ 2)) := by
      refine Finset.measurable_sum J ?_
      intro i hi
      have hconst : Measurable (fun _ : ↥F => (z i).2) := measurable_const
      have hbase := (heval_meas (z i).1).sub hconst
      have hpow := hbase.pow (measurable_const : Measurable (fun _ : ↥F => (2 : ℕ)))
      exact (measurable_const : Measurable (fun _ : ↥F => w (z i).2)).mul hpow
    have hloss_meas : Measurable (fun f : ↥F =>
        weightedSubLoss w sigma z J (f : (Fin d → ℝ) → ℝ)) := by
      unfold weightedSubLoss
      exact measurable_const.mul hsum_meas
    exact Real.measurable_exp.comp hloss_meas.neg
  have h'_int : Integrable h' prior := by
    refine Integrable.of_bound h'_meas.aestronglyMeasurable 1 ?_
    filter_upwards with f
    rw [Real.norm_eq_abs, abs_of_pos (h'_bound f).1]
    exact (h'_bound f).2
  have hc_int : Integrable hc prior := by
    refine Integrable.of_bound hc_meas.aestronglyMeasurable 1 ?_
    filter_upwards with f
    rw [Real.norm_eq_abs, abs_of_pos (hc_bound f).1]
    exact (hc_bound f).2
  have hf0_abs : ∀ x : Fin d → ℝ,
      |(f0 : (Fin d → ℝ) → ℝ) x| ≤ F0 := by
    intro x
    have hx : ENNReal.ofReal |(f0 : (Fin d → ℝ) → ℝ) x| ≤ ENNReal.ofReal F0 := by
      refine le_trans (le_iSup
        (fun y : Fin d → ℝ => ENNReal.ofReal |(f0 : (Fin d → ℝ) → ℝ) y|) x) ?_
      simpa [supNorm] using hF0
    exact (ENNReal.ofReal_le_ofReal_iff (le_of_lt hF0_pos)).mp hx
  have hball_abs : ∀ {f : ↥F}, f ∈ ballAround F f0 epsilon →
      ∀ x : Fin d → ℝ,
        |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| ≤ epsilon := by
    intro f hf x
    have hx : ENNReal.ofReal
        |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x|
        ≤ ENNReal.ofReal epsilon := by
      refine le_trans (le_iSup
        (fun y : Fin d → ℝ => ENNReal.ofReal
          |(f : (Fin d → ℝ) → ℝ) y - (f0 : (Fin d → ℝ) → ℝ) y|) x) ?_
      simpa [ballAround, supNorm] using hf
    exact (ENNReal.ofReal_le_ofReal_iff heps_nonneg).mp hx
  have hC_le : ∀ {f : ↥F}, f ∈ ballAround F f0 epsilon →
      (lam / sigma ^ 2) * ∑ i ∈ O,
          (tau ^ 2 + (f : (Fin d → ℝ) → ℝ) (z' i).1 ^ 2)
        ≤ (m : ℝ) * lam / sigma ^ 2 * (tau ^ 2 + 4 * F0 ^ 2) := by
    intro f hf
    have hf_sq : ∀ x : Fin d → ℝ, (f : (Fin d → ℝ) → ℝ) x ^ 2 ≤ 4 * F0 ^ 2 := by
      intro x
      have hfx : |(f : (Fin d → ℝ) → ℝ) x| ≤ 2 * F0 := by
        have h1 := hball_abs hf x
        have h2 := hf0_abs x
        calc
          |(f : (Fin d → ℝ) → ℝ) x|
              = |((f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x)
                    + (f0 : (Fin d → ℝ) → ℝ) x| := by ring_nf
          _ ≤ |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x|
                + |(f0 : (Fin d → ℝ) → ℝ) x| := abs_add_le _ _
          _ ≤ epsilon + F0 := add_le_add h1 h2
          _ ≤ 2 * F0 := by linarith
      have hpow := pow_le_pow_left₀ (abs_nonneg ((f : (Fin d → ℝ) → ℝ) x)) hfx 2
      have hs := sq_abs ((f : (Fin d → ℝ) → ℝ) x)
      nlinarith
    have hsum_le : ∑ i ∈ O,
        (tau ^ 2 + (f : (Fin d → ℝ) → ℝ) (z' i).1 ^ 2)
          ≤ O.card * (tau ^ 2 + 4 * F0 ^ 2) := by
      calc
        ∑ i ∈ O, (tau ^ 2 + (f : (Fin d → ℝ) → ℝ) (z' i).1 ^ 2)
            ≤ ∑ _i ∈ O, (tau ^ 2 + 4 * F0 ^ 2) := by
              refine Finset.sum_le_sum ?_
              intro i hi
              linarith [hf_sq (z' i).1]
        _ = O.card * (tau ^ 2 + 4 * F0 ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hOcard_real : (O.card : ℝ) ≤ m := by exact_mod_cast hOcard
    have hbase_nonneg : 0 ≤ tau ^ 2 + 4 * F0 ^ 2 := by positivity
    have hsum_le_m : ∑ i ∈ O,
        (tau ^ 2 + (f : (Fin d → ℝ) → ℝ) (z' i).1 ^ 2)
          ≤ (m : ℝ) * (tau ^ 2 + 4 * F0 ^ 2) := by
      calc
        _ ≤ (O.card : ℝ) * (tau ^ 2 + 4 * F0 ^ 2) := hsum_le
        _ ≤ (m : ℝ) * (tau ^ 2 + 4 * F0 ^ 2) :=
          mul_le_mul_of_nonneg_right hOcard_real hbase_nonneg
    have hcoef_nonneg : 0 ≤ lam / sigma ^ 2 := by
      exact div_nonneg hlam (by positivity)
    calc
      (lam / sigma ^ 2) * ∑ i ∈ O,
          (tau ^ 2 + (f : (Fin d → ℝ) → ℝ) (z' i).1 ^ 2)
          ≤ (lam / sigma ^ 2) * ((m : ℝ) * (tau ^ 2 + 4 * F0 ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_le_m hcoef_nonneg
      _ = (m : ℝ) * lam / sigma ^ 2 * (tau ^ 2 + 4 * F0 ^ 2) := by ring
  have hball_meas : MeasurableSet (ballAround F f0 epsilon) := by
    obtain ⟨D, hD_count, hD_dense⟩ :=
      TopologicalSpace.SeparableSpace.exists_countable_dense (α := Fin d → ℝ)
    have hD_nonempty : D.Nonempty := hD_dense.nonempty
    obtain ⟨q, hqD⟩ := hD_count.exists_eq_range hD_nonempty
    have hq_dense : DenseRange q := by
      simpa [DenseRange, hqD] using hD_dense
    have hball_eq : ballAround F f0 epsilon =
        ⋂ k : ℕ, {f : ↥F |
          |(f : (Fin d → ℝ) → ℝ) (q k) -
            (f0 : (Fin d → ℝ) → ℝ) (q k)| ≤ epsilon} := by
      ext f
      constructor
      · intro hf
        rw [Set.mem_iInter]
        intro k
        exact hball_abs hf (q k)
      · intro hf
        rw [Set.mem_iInter] at hf
        have hmem_all : ∀ x : Fin d → ℝ,
            |(f : (Fin d → ℝ) → ℝ) x -
              (f0 : (Fin d → ℝ) → ℝ) x| ≤ epsilon := by
          intro x
          have hcont : Continuous (fun y : Fin d → ℝ =>
              |(f : (Fin d → ℝ) → ℝ) y -
                (f0 : (Fin d → ℝ) → ℝ) y|) := by
            exact ((hF f f.2).sub (hF f0 f0.2)).abs
          have hclosed : IsClosed {y : Fin d → ℝ |
              |(f : (Fin d → ℝ) → ℝ) y -
                (f0 : (Fin d → ℝ) → ℝ) y| ≤ epsilon} :=
            isClosed_Iic.preimage hcont
          have hsubset : Set.range q ⊆ {y : Fin d → ℝ |
              |(f : (Fin d → ℝ) → ℝ) y -
                (f0 : (Fin d → ℝ) → ℝ) y| ≤ epsilon} := by
            rintro y ⟨k, rfl⟩
            exact hf k
          have hclosure_sub : closure (Set.range q) ⊆ {y : Fin d → ℝ |
              |(f : (Fin d → ℝ) → ℝ) y -
                (f0 : (Fin d → ℝ) → ℝ) y| ≤ epsilon} :=
            (closure_mono hsubset).trans hclosed.closure_subset
          exact hclosure_sub (hq_dense x)
        change supNorm (fun x : Fin d → ℝ =>
          (f : (Fin d → ℝ) → ℝ) x -
            (f0 : (Fin d → ℝ) → ℝ) x) ≤ ENNReal.ofReal epsilon
        rw [supNorm]
        exact iSup_le (fun x =>
          (ENNReal.ofReal_le_ofReal_iff heps_nonneg).mpr (hmem_all x))
    rw [hball_eq]
    refine MeasurableSet.iInter ?_
    intro k
    have hconst : Measurable (fun _ : ↥F =>
        (f0 : (Fin d → ℝ) → ℝ) (q k)) := measurable_const
    have hbase := (heval_meas (q k)).sub hconst
    have hcoord : Measurable (fun f : ↥F =>
        |(f : (Fin d → ℝ) → ℝ) (q k) -
          (f0 : (Fin d → ℝ) → ℝ) (q k)|) :=
      continuous_abs.measurable.comp hbase
    exact hcoord measurableSet_Iic
  let M : ℝ := (m : ℝ) * lam / sigma ^ 2 * (tau ^ 2 + 4 * F0 ^ 2)
  let L0 : ℝ := weightedSubLoss w sigma z J (f0 : (Fin d → ℝ) → ℝ)
  have h_hle : ∀ f : ↥F, h' f ≤ hc f := by
    intro f
    have h1 := (hsand (f : (Fin d → ℝ) → ℝ)).1
    dsimp only [h', hc]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_hge_ball : ∀ {f : ↥F}, f ∈ ballAround F f0 epsilon →
      Real.exp (-M) * hc f ≤ h' f := by
    intro f hf
    have hup := (hsand (f : (Fin d → ℝ) → ℝ)).2
    have hC := hC_le hf
    have hL' : weightedSubLoss w sigma z' Finset.univ (f : (Fin d → ℝ) → ℝ) ≤
        weightedSubLoss w sigma z J (f : (Fin d → ℝ) → ℝ) + M := by
      calc
        weightedSubLoss w sigma z' Finset.univ (f : (Fin d → ℝ) → ℝ)
            ≤ weightedSubLoss w sigma z J (f : (Fin d → ℝ) → ℝ) +
                (lam / sigma ^ 2) * ∑ i ∈ O,
                  (tau ^ 2 + (f : (Fin d → ℝ) → ℝ) (z' i).1 ^ 2) := hup
        _ ≤ weightedSubLoss w sigma z J (f : (Fin d → ℝ) → ℝ) + M := by
              linarith
    dsimp only [h', hc]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hS_upper : ∫ f in S, h' f ∂prior ≤ ∫ f in S, hc f ∂prior := by
    exact MeasureTheory.setIntegral_mono_on h'_int.integrableOn hc_int.integrableOn hS
      (fun f hf => h_hle f)
  have hB_le_den : ∫ f in ballAround F f0 epsilon, h' f ∂prior
      ≤ ∫ f, h' f ∂prior := by
    have h := MeasureTheory.setIntegral_mono_set (μ := prior) (f := h')
      (s := ballAround F f0 epsilon) (t := Set.univ) h'_int.integrableOn
      (Filter.Eventually.of_forall (fun f => (h'_bound f).1.le))
      (Filter.Eventually.of_forall (fun f _ => Set.mem_univ f))
    simpa using h
  have hB_lower : Real.exp (-M) * (∫ f in ballAround F f0 epsilon, hc f ∂prior)
      ≤ ∫ f in ballAround F f0 epsilon, h' f ∂prior := by
    have hscaled_int : Integrable (fun f : ↥F => Real.exp (-M) * hc f) prior :=
      hc_int.const_mul (Real.exp (-M))
    have hmono := MeasureTheory.setIntegral_mono_on
      (hscaled_int.integrableOn) (h'_int.integrableOn) hball_meas
      (fun f hf => h_hge_ball hf)
    have hmul : ∫ f in ballAround F f0 epsilon,
        (Real.exp (-M) * hc f) ∂prior
          = Real.exp (-M) * ∫ f in ballAround F f0 epsilon, hc f ∂prior := by
      rw [MeasureTheory.integral_const_mul]
    linarith
  have hden_lower : Real.exp (-M) * (∫ f in ballAround F f0 epsilon, hc f ∂prior)
      ≤ ∫ f, h' f ∂prior := le_trans hB_lower hB_le_den
  have hpostIntegral_eq : ∀ A : Set ↥F,
      posteriorIntegral prior w sigma z f0 J A =
        Real.exp L0 * ∫ f in A, hc f ∂prior := by
    intro A
    unfold posteriorIntegral
    dsimp only [L0, hc]
    have hrewrite : ∀ f : ↥F,
        Real.exp (weightedSubLoss w sigma z J (f0 : (Fin d → ℝ) → ℝ) -
            weightedSubLoss w sigma z J (f : (Fin d → ℝ) → ℝ)) =
          Real.exp (weightedSubLoss w sigma z J (f0 : (Fin d → ℝ) → ℝ)) *
            Real.exp (-weightedSubLoss w sigma z J (f : (Fin d → ℝ) → ℝ)) := by
      intro f
      rw [show weightedSubLoss w sigma z J (f0 : (Fin d → ℝ) → ℝ) -
            weightedSubLoss w sigma z J (f : (Fin d → ℝ) → ℝ)
          = weightedSubLoss w sigma z J (f0 : (Fin d → ℝ) → ℝ) +
            (-weightedSubLoss w sigma z J (f : (Fin d → ℝ) → ℝ)) by ring]
      rw [Real.exp_add]
    simp_rw [hrewrite]
    rw [MeasureTheory.integral_const_mul]
  have hint_hc_eq : ∀ A : Set ↥F,
      (∫ f in A, hc f ∂prior) =
        Real.exp (-L0) * posteriorIntegral prior w sigma z f0 J A := by
    intro A
    rw [hpostIntegral_eq A]
    have hexp : Real.exp (-L0) * Real.exp L0 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      (∫ f in A, hc f ∂prior)
          = 1 * (∫ f in A, hc f ∂prior) := by rw [one_mul]
      _ = (Real.exp (-L0) * Real.exp L0) * (∫ f in A, hc f ∂prior) := by
            rw [hexp]
      _ = Real.exp (-L0) * (Real.exp L0 * (∫ f in A, hc f ∂prior)) := by
            rw [mul_assoc]
  have hpostNonneg : ∀ (K : Finset (Fin n)) {A : Set ↥F}, MeasurableSet A →
      0 ≤ posteriorIntegral prior w sigma z f0 K A := by
    intro K A hA
    unfold posteriorIntegral
    exact MeasureTheory.setIntegral_nonneg hA
      (fun f hf => (Real.exp_pos _).le)
  let Nmax : ℝ := maxPosteriorIntegral prior w sigma z f0 m S
  let Dmin : ℝ := minPosteriorIntegral prior w sigma z f0 m
    (ballAround F f0 epsilon)
  have hO_mem : O ∈ admissibleIndexSets n m := by
    simp [admissibleIndexSets, hOcard]
  have hIJ_le_N : posteriorIntegral prior w sigma z f0 J S ≤ Nmax := by
    have h := Finset.le_sup' (s := admissibleIndexSets n m)
      (f := fun K => posteriorIntegral prior w sigma z f0 (Finset.univ \ K) S) hO_mem
    simpa [Nmax, maxPosteriorIntegral, J] using h
  have hD_le_IJB : Dmin ≤
      posteriorIntegral prior w sigma z f0 J (ballAround F f0 epsilon) := by
    have h := Finset.inf'_le (s := admissibleIndexSets n m)
      (f := fun K => posteriorIntegral prior w sigma z f0 (Finset.univ \ K)
        (ballAround F f0 epsilon)) hO_mem
    simpa [Dmin, minPosteriorIntegral, J] using h
  have hN_nonneg : 0 ≤ Nmax := by
    have hmem : (∅ : Finset (Fin n)) ∈ admissibleIndexSets n m := by
      simp [admissibleIndexSets]
    have hle := Finset.le_sup' (s := admissibleIndexSets n m)
      (f := fun K => posteriorIntegral prior w sigma z f0 (Finset.univ \ K) S) hmem
    have h0 := hpostNonneg (Finset.univ \ (∅ : Finset (Fin n))) hS
    exact le_trans h0 (by simpa [Nmax, maxPosteriorIntegral] using hle)
  have hD_nonneg : 0 ≤ Dmin := by
    refine Finset.le_inf' (admissibleIndexSets_nonempty n m)
      (fun K => posteriorIntegral prior w sigma z f0 (Finset.univ \ K)
        (ballAround F f0 epsilon)) ?_
    intro K hK
    exact hpostNonneg (Finset.univ \ K) hball_meas
  have hM_nonneg : 0 ≤ M := by
    dsimp only [M]
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hnum_nonneg : 0 ≤ (m : ℝ) * lam := mul_nonneg hm_nonneg hlam
    have hquot_nonneg : 0 ≤ (m : ℝ) * lam / sigma ^ 2 :=
      div_nonneg hnum_nonneg (sq_nonneg sigma)
    have hlast_nonneg : 0 ≤ tau ^ 2 + 4 * F0 ^ 2 := by
      have hF0sq : 0 < F0 ^ 2 := pow_pos hF0_pos 2
      nlinarith [sq_nonneg tau]
    exact mul_nonneg hquot_nonneg hlast_nonneg
  have hL0_nonneg : 0 ≤ L0 := hloss_nonneg z J (f0 : (Fin d → ℝ) → ℝ)
  have hE_le_one : Real.exp (-L0) ≤ 1 := by
    calc
      Real.exp (-L0) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hF_le_one : Real.exp (-M) ≤ 1 := by
    calc
      Real.exp (-M) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hG_ge_one : 1 ≤ Real.exp M := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hM_nonneg
  change generalizedPosteriorW F prior w sigma z' S ≤
    ENNReal.ofReal (Real.exp M) * posteriorRatio Nmax Dmin
  rcases lt_or_eq_of_le hD_nonneg with hDpos | hDzero
  · have hNum_upper_E : (∫ f in S, h' f ∂prior) ≤ Real.exp (-L0) * Nmax := by
      calc
        (∫ f in S, h' f ∂prior) ≤ ∫ f in S, hc f ∂prior := hS_upper
        _ = Real.exp (-L0) *
              posteriorIntegral prior w sigma z f0 J S := hint_hc_eq S
        _ ≤ Real.exp (-L0) * Nmax :=
              mul_le_mul_of_nonneg_left hIJ_le_N (Real.exp_pos _).le
    have hDen_lower_E : Real.exp (-M) * (Real.exp (-L0) * Dmin) ≤
        ∫ f, h' f ∂prior := by
      have hE_D : Real.exp (-L0) * Dmin ≤ Real.exp (-L0) *
          posteriorIntegral prior w sigma z f0 J (ballAround F f0 epsilon) :=
        mul_le_mul_of_nonneg_left hD_le_IJB (Real.exp_pos _).le
      have hFE_D : Real.exp (-M) * (Real.exp (-L0) * Dmin) ≤
          Real.exp (-M) * (∫ f in ballAround F f0 epsilon, hc f ∂prior) := by
        rw [hint_hc_eq (ballAround F f0 epsilon)]
        exact mul_le_mul_of_nonneg_left hE_D (Real.exp_pos _).le
      exact le_trans hFE_D hden_lower
    have hRealRatio : (∫ f in S, h' f ∂prior) / (∫ f, h' f ∂prior) ≤
        Real.exp M * (Nmax / Dmin) := by
      have hUE_nonneg : 0 ≤ Real.exp (-L0) * Nmax :=
        mul_nonneg (Real.exp_pos _).le hN_nonneg
      have hd_pos : 0 < Real.exp (-M) * (Real.exp (-L0) * Dmin) :=
        mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) hDpos)
      have hdiv := div_le_div₀ hUE_nonneg hNum_upper_E hd_pos hDen_lower_E
      have hE0 : Real.exp (-L0) ≠ 0 := (Real.exp_pos _).ne'
      have hF0 : Real.exp (-M) ≠ 0 := (Real.exp_pos _).ne'
      have hD0 : Dmin ≠ 0 := hDpos.ne'
      have hGF : Real.exp M * Real.exp (-M) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hFD0 : Real.exp (-M) * Dmin ≠ 0 := mul_ne_zero hF0 hD0
      have hcancel : (Real.exp (-L0) * Nmax) /
          (Real.exp (-M) * (Real.exp (-L0) * Dmin)) =
          Real.exp M * (Nmax / Dmin) := by
        calc
          (Real.exp (-L0) * Nmax) /
              (Real.exp (-M) * (Real.exp (-L0) * Dmin))
              = (Real.exp (-L0) * Nmax) /
                  (Real.exp (-L0) * (Real.exp (-M) * Dmin)) := by
                    congr 1
                    ring
          _ = Nmax / (Real.exp (-M) * Dmin) :=
                mul_div_mul_left Nmax (Real.exp (-M) * Dmin) hE0
          _ = Real.exp M * (Nmax / Dmin) := by
                rw [div_eq_iff hFD0]
                calc
                  Nmax = (Nmax / Dmin) * Dmin := by field_simp [hD0]
                  _ = (Real.exp M * Real.exp (-M)) *
                        ((Nmax / Dmin) * Dmin) := by
                          rw [hGF]
                          ring
                  _ = Real.exp M * (Nmax / Dmin) *
                        (Real.exp (-M) * Dmin) := by ring
      exact le_trans hdiv (le_of_eq hcancel)
    rw [hratio_eq, posteriorRatio]
    rw [if_neg (not_le.mpr hDpos)]
    rw [← ENNReal.ofReal_mul (Real.exp_pos M).le]
    exact ENNReal.ofReal_le_ofReal hRealRatio
  · have hDmin_zero : Dmin = 0 := hDzero.symm
    by_cases hNpos : 0 < Nmax
    · have hDle0 : Dmin ≤ 0 := by rw [hDmin_zero]
      have hNnotle0 : ¬ Nmax ≤ 0 := not_le.mpr hNpos
      rw [hratio_eq, posteriorRatio]
      rw [if_pos hDle0, if_neg hNnotle0]
      have hpos : ENNReal.ofReal (Real.exp M) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.exp_pos M)).ne'
      rw [ENNReal.mul_top hpos]
      exact le_top
    · have hNzero : Nmax = 0 := le_antisymm (le_of_not_gt hNpos) hN_nonneg
      have hIS_zero : posteriorIntegral prior w sigma z f0 J S = 0 := by
        have hIS_nonneg := hpostNonneg J hS
        have hle : posteriorIntegral prior w sigma z f0 J S ≤ 0 := by
          simpa [hNzero] using hIJ_le_N
        exact le_antisymm hle hIS_nonneg
      have hSc_zero : ∫ f in S, hc f ∂prior = 0 := by
        rw [hint_hc_eq S, hIS_zero, mul_zero]
      have hNum_nonneg : 0 ≤ ∫ f in S, h' f ∂prior :=
        MeasureTheory.setIntegral_nonneg hS (fun f hf => (h'_bound f).1.le)
      have hNum_zero : ∫ f in S, h' f ∂prior = 0 :=
        le_antisymm (le_trans hS_upper (le_of_eq hSc_zero)) hNum_nonneg
      have hLHS_zero : generalizedPosteriorW F prior w sigma z' S = 0 := by
        rw [hratio_eq]
        change ENNReal.ofReal
          ((∫ f in S, h' f ∂prior) / (∫ f, h' f ∂prior)) = 0
        rw [hNum_zero]
        simp
      rw [hLHS_zero, hDmin_zero, hNzero]
      simp [posteriorRatio]
  /- @proof-region region.target-node.session.3a336e4d821fb969 end -/

end

end Statlib.Imported
-- Main formalization revision f7f16f0fd9ffb4ba4c12e90f

