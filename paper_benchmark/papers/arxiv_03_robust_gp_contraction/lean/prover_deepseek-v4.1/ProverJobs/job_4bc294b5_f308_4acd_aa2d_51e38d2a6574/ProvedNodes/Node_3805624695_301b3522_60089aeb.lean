import Lean
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Vocabulary
import ProverJobs.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Base

namespace PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4bc294b5_f308_4acd_aa2d_51e38d2a6574.Statlib.Imported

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
theorem continuous_function_eval_parameter_measurable_301b3522 : ∀ (d n : ℕ)
    (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set ((Fin d → ℝ) → ℝ))
    (hF : ∀ f ∈ F, Continuous f ∧ MemLp f 2 P_X)
    (prior : Measure ↥F) [IsProbabilityMeasure prior]
    (f0 : ↥F)
    (J : Finset (Fin n))
    (lam : ℝ) (hlam : 0 < lam)
    (S : Set ↥F) (hS : MeasurableSet S),
    let PhiJ : SampleSpace d n → ↥F → ℝ := fun omega f =>
      Real.exp ((lam / (2 * sigma ^ 2)) *
        ∑ i ∈ J,
          (((f0 : (Fin d → ℝ) → ℝ) (omega i).1 - (omega i).2) ^ 2 -
           (((f : ↥F) : (Fin d → ℝ) → ℝ) (omega i).1 - (omega i).2) ^ 2))
    Measurable (fun p : SampleSpace d n × ↥F => PhiJ p.1 p.2) ∧
      Measurable (fun omega : SampleSpace d n =>
        ∫⁻ f in S, ENNReal.ofReal (PhiJ omega f) ∂prior) ∧
      (∀ omega : SampleSpace d n,
        IntegrableOn (fun f : ↥F => PhiJ omega f) S prior) ∧
      AEStronglyMeasurable
        (fun omega : SampleSpace d n => ∫ f in S, PhiJ omega f ∂prior)
        (cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n) := by
  /- @proof-region region.target-node.session.6768b8c716e89f36 begin -/
  intro d n P_X _ sigma hsigma F hF prior _ f0 J lam hlam S hS
  dsimp only
  have hEval : Measurable (fun p : (Fin d → ℝ) × ↥F =>
      ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) p.1) := by
    obtain ⟨Q, hQcnt, hQdense⟩ :=
      TopologicalSpace.exists_countable_dense (Fin d → ℝ)
    haveI : Countable Q := hQcnt
    apply measurable_of_Ioi
    intro c
    let Rpos := {r : ℚ // (0 : ℝ) < (r : ℝ)}
    let T : Set ((Fin d → ℝ) × ↥F) :=
      ⋃ ε : Rpos, ⋃ δ : Rpos, ⋂ q : Q,
        {p : (Fin d → ℝ) × ↥F |
          dist (q : Fin d → ℝ) p.1 < ((δ : ℚ) : ℝ) →
            c + ((ε : ℚ) : ℝ) <
              ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ)}
    have hTm : MeasurableSet T := by
      apply MeasurableSet.iUnion
      intro ε
      apply MeasurableSet.iUnion
      intro δ
      apply MeasurableSet.iInter
      intro q
      have hdist : Measurable (fun p : (Fin d → ℝ) × ↥F =>
          dist (q : Fin d → ℝ) p.1) := by
        have hcont : Continuous (fun x : Fin d → ℝ =>
            dist (q : Fin d → ℝ) x) :=
          continuous_const.dist continuous_id
        exact hcont.measurable.comp measurable_fst
      have hfq : Measurable (fun p : (Fin d → ℝ) × ↥F =>
          ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ)) :=
        ((measurable_pi_apply (q : Fin d → ℝ)).comp measurable_subtype_coe).comp
          measurable_snd
      have hA : MeasurableSet {p : (Fin d → ℝ) × ↥F |
          dist (q : Fin d → ℝ) p.1 < ((δ : ℚ) : ℝ)} :=
        hdist measurableSet_Iio
      have hB : MeasurableSet {p : (Fin d → ℝ) × ↥F |
          c + ((ε : ℚ) : ℝ) <
            ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ)} :=
        hfq measurableSet_Ioi
      have hEq : {p : (Fin d → ℝ) × ↥F |
          dist (q : Fin d → ℝ) p.1 < ((δ : ℚ) : ℝ) →
            c + ((ε : ℚ) : ℝ) <
              ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ)} =
          {p : (Fin d → ℝ) × ↥F |
            dist (q : Fin d → ℝ) p.1 < ((δ : ℚ) : ℝ)}ᶜ ∪
          {p : (Fin d → ℝ) × ↥F |
            c + ((ε : ℚ) : ℝ) <
              ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ)} := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_union]
        tauto
      rw [hEq]
      exact hA.compl.union hB
    have hT_eq : {p : (Fin d → ℝ) × ↥F |
        c < ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) p.1} = T := by
      ext p
      constructor
      · intro hp
        have hpval : c < ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) p.1 := hp
        obtain ⟨εq, hεpos, hεlt⟩ := exists_rat_btwn
          (show (0 : ℝ) <
            (((p.2 : ↥F) : (Fin d → ℝ) → ℝ) p.1 - c) / 2 by linarith)
        let ε : Rpos := ⟨εq, hεpos⟩
        have hfcont : Continuous ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) :=
          (hF ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) (p.2).2).1
        obtain ⟨r, hrpos, hr⟩ :=
          (Metric.continuousAt_iff.mp (hfcont.continuousAt (x := p.1))) (εq : ℝ) hεpos
        obtain ⟨δq, hδpos, hδlt⟩ := exists_rat_btwn hrpos
        let δ : Rpos := ⟨δq, hδpos⟩
        refine Set.mem_iUnion.mpr ⟨ε, ?_⟩
        refine Set.mem_iUnion.mpr ⟨δ, ?_⟩
        refine Set.mem_iInter.mpr ?_
        intro q
        change dist (q : Fin d → ℝ) p.1 < (δq : ℝ) →
          c + (εq : ℝ) <
            ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ)
        intro hqd
        have hclose := hr (lt_trans hqd hδlt)
        have habs := abs_lt.mp (by simpa [Real.dist_eq] using hclose)
        have hlow : ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) p.1 - (εq : ℝ) <
            ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) := by linarith
        have hmid : c + (εq : ℝ) <
            ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) p.1 - (εq : ℝ) := by linarith
        exact lt_trans hmid hlow
      · intro hpT
        obtain ⟨ε, hp1⟩ := Set.mem_iUnion.mp hpT
        obtain ⟨δ, hp2⟩ := Set.mem_iUnion.mp hp1
        have hcond : ∀ q : Q,
            dist (q : Fin d → ℝ) p.1 < ((δ : ℚ) : ℝ) →
              c + ((ε : ℚ) : ℝ) <
                ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) := by
          intro q
          exact Set.mem_iInter.mp hp2 q
        by_contra hnot
        have hle : ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) p.1 ≤ c :=
          le_of_not_gt hnot
        have hfcont : Continuous ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) :=
          (hF ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) (p.2).2).1
        have hεpos_real : (0 : ℝ) < ((ε : ℚ) : ℝ) := ε.2
        have hgap : 0 < (c + ((ε : ℚ) : ℝ) -
            ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) p.1) / 2 := by
          linarith
        obtain ⟨r, hrpos, hr⟩ :=
          (Metric.continuousAt_iff.mp (hfcont.continuousAt (x := p.1)))
            ((c + ((ε : ℚ) : ℝ) -
              ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) p.1) / 2) hgap
        have hmin : 0 < min r ((δ : ℚ) : ℝ) := lt_min hrpos δ.2
        have hxcl : p.1 ∈ closure Q := by
          rw [hQdense.closure_eq]
          trivial
        obtain ⟨q, hqQ, hqdist⟩ :=
          Metric.mem_closure_iff.mp hxcl _ hmin
        have hqd : dist (q : Fin d → ℝ) p.1 < ((δ : ℚ) : ℝ) := by
          have hlt := lt_of_lt_of_le hqdist (min_le_right r ((δ : ℚ) : ℝ))
          simpa [dist_comm] using hlt
        have hcloser := hr
          (by
            have hlt := lt_of_lt_of_le hqdist (min_le_left r ((δ : ℚ) : ℝ))
            simpa [dist_comm] using hlt)
        have hbig := hcond ⟨q, hqQ⟩ hqd
        have habs := abs_lt.mp (by simpa [Real.dist_eq] using hcloser)
        linarith
    change MeasurableSet {p : (Fin d → ℝ) × ↥F |
      c < ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) p.1}
    rw [hT_eq]
    exact hTm
  have hPhi : Measurable (fun p : SampleSpace d n × ↥F =>
      Real.exp ((lam / (2 * sigma ^ 2)) *
        ∑ i ∈ J,
          (((f0 : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2 -
           (((p.2 : ↥F) : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2))) := by
    have hpi : ∀ i : Fin n, Measurable (fun p : SampleSpace d n × ↥F => p.1 i) :=
      fun i => (measurable_pi_apply i).comp measurable_fst
    have hx : ∀ i : Fin n, Measurable (fun p : SampleSpace d n × ↥F => (p.1 i).1) :=
      fun i => measurable_fst.comp (hpi i)
    have hy : ∀ i : Fin n, Measurable (fun p : SampleSpace d n × ↥F => (p.1 i).2) :=
      fun i => measurable_snd.comp (hpi i)
    have hf0x : ∀ i : Fin n, Measurable (fun p : SampleSpace d n × ↥F =>
        (f0 : (Fin d → ℝ) → ℝ) ((p.1 i).1)) :=
      fun i => ((hF (f0 : (Fin d → ℝ) → ℝ) f0.2).1).measurable.comp (hx i)
    have hfx : ∀ i : Fin n, Measurable (fun p : SampleSpace d n × ↥F =>
        ((p.2 : ↥F) : (Fin d → ℝ) → ℝ) ((p.1 i).1)) :=
      fun i => hEval.comp (Measurable.prodMk (hx i) measurable_snd)
    have hterm : ∀ i : Fin n, Measurable (fun p : SampleSpace d n × ↥F =>
        (((f0 : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2 -
         (((p.2 : ↥F) : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2)) := by
      intro i
      have h0 : Measurable (fun p : SampleSpace d n × ↥F =>
          ((f0 : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2) := by
        simpa only [pow_two] using ((hf0x i).sub (hy i)).mul ((hf0x i).sub (hy i))
      have h1 : Measurable (fun p : SampleSpace d n × ↥F =>
          (((p.2 : ↥F) : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2) := by
        simpa only [pow_two] using ((hfx i).sub (hy i)).mul ((hfx i).sub (hy i))
      exact h0.sub h1
    have hsum : Measurable (fun p : SampleSpace d n × ↥F =>
        ∑ i ∈ J,
          (((f0 : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2 -
           (((p.2 : ↥F) : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2)) :=
      Finset.measurable_sum J (fun i _ => hterm i)
    exact Real.continuous_exp.measurable.comp
      (hsum.const_mul (lam / (2 * sigma ^ 2)))
  have hLint : Measurable (fun omega : SampleSpace d n =>
      ∫⁻ f in S, ENNReal.ofReal (Real.exp ((lam / (2 * sigma ^ 2)) *
        ∑ i ∈ J,
          (((f0 : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2 -
           (((f : ↥F) : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2))) ∂prior) := by
    have hPhiENN : Measurable (fun p : SampleSpace d n × ↥F =>
        ENNReal.ofReal (Real.exp ((lam / (2 * sigma ^ 2)) *
          ∑ i ∈ J,
            (((f0 : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2 -
             (((p.2 : ↥F) : (Fin d → ℝ) → ℝ) ((p.1 i).1) - (p.1 i).2) ^ 2)))) :=
      ENNReal.continuous_ofReal.measurable.comp hPhi
    exact hPhiENN.lintegral_prod_right' (ν := prior.restrict S)
  refine ⟨hPhi, hLint, ?_, ?_⟩
  · intro omega
    have hcoef_pos : 0 < lam / (2 * sigma ^ 2) := by
      have hsigma2 : 0 < sigma ^ 2 := sq_pos_of_pos hsigma
      exact div_pos hlam (by positivity)
    have hmeas : AEStronglyMeasurable (fun f : ↥F =>
        Real.exp ((lam / (2 * sigma ^ 2)) *
          ∑ i ∈ J,
            (((f0 : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2 -
             (((f : ↥F) : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2)))
        (prior.restrict S) := by
      have hpair : Measurable (fun f : ↥F => (omega, f)) :=
        Measurable.prodMk measurable_const measurable_id
      exact (hPhi.comp hpair).aestronglyMeasurable
    have hbound : ∀ᵐ f : ↥F ∂(prior.restrict S),
        ‖Real.exp ((lam / (2 * sigma ^ 2)) *
          ∑ i ∈ J,
            (((f0 : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2 -
             (((f : ↥F) : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2))‖ ≤
        Real.exp ((lam / (2 * sigma ^ 2)) *
          ∑ i ∈ J,
            (((f0 : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2)) := by
      apply Filter.Eventually.of_forall
      intro f
      have hsum_le : (∑ i ∈ J,
            (((f0 : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2 -
             (((f : ↥F) : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2)) ≤
          ∑ i ∈ J,
            (((f0 : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        have hb : 0 ≤ ((((f : ↥F) : (Fin d → ℝ) → ℝ) ((omega i).1) -
            (omega i).2) ^ 2) := sq_nonneg _
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hcoef_pos)
      have hexp := Real.exp_le_exp.mpr hmul
      have hpos : 0 < Real.exp ((lam / (2 * sigma ^ 2)) *
          ∑ i ∈ J,
            (((f0 : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2 -
             (((f : ↥F) : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2)) :=
        Real.exp_pos _
      rw [Real.norm_eq_abs, abs_of_pos hpos]
      exact hexp
    have hSfin : prior S < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.subset_univ S)) (by simp)
    exact IntegrableOn.of_bound hSfin hmeas _ hbound
  · have hEq : (fun omega : SampleSpace d n =>
        ∫ f in S,
          Real.exp ((lam / (2 * sigma ^ 2)) *
            ∑ i ∈ J,
              (((f0 : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2 -
               (((f : ↥F) : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2))
          ∂prior) =
        (fun omega : SampleSpace d n =>
          (∫⁻ f in S,
            ENNReal.ofReal (Real.exp ((lam / (2 * sigma ^ 2)) *
              ∑ i ∈ J,
                (((f0 : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2 -
                 (((f : ↥F) : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2)))
            ∂prior).toReal) := by
      funext omega
      have hpair : Measurable (fun f : ↥F => (omega, f)) :=
        Measurable.prodMk measurable_const measurable_id
      have hmeas : AEStronglyMeasurable (fun f : ↥F =>
          Real.exp ((lam / (2 * sigma ^ 2)) *
            ∑ i ∈ J,
              (((f0 : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2 -
               (((f : ↥F) : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2)))
          (prior.restrict S) :=
        (hPhi.comp hpair).aestronglyMeasurable
      exact integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (fun f =>
          le_of_lt (Real.exp_pos _))) hmeas
    have hRealMeas : Measurable (fun omega : SampleSpace d n =>
        (∫⁻ f in S, ENNReal.ofReal (Real.exp ((lam / (2 * sigma ^ 2)) *
          ∑ i ∈ J,
            (((f0 : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2 -
             (((f : ↥F) : (Fin d → ℝ) → ℝ) ((omega i).1) - (omega i).2) ^ 2)))
          ∂prior).toReal) :=
      hLint.ennreal_toReal
    rw [hEq]
    exact hRealMeas.aestronglyMeasurable
  /- @proof-region region.target-node.session.6768b8c716e89f36 end -/

end

end Statlib.Imported

