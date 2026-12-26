import Lean
import ProverJobs.job_paper_430c515445314a6ea54aa2d5f4ff575a.Vocabulary
import ProverJobs.job_paper_430c515445314a6ea54aa2d5f4ff575a.Base
import ProverJobs.job_paper_430c515445314a6ea54aa2d5f4ff575a.ProvedNodes.Node_677739720_90644621_f5ec364e

namespace PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a.Statlib

open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a.Statlib
noncomputable section

set_option autoImplicit false in
theorem scalar_strong_contamination_pushforward_cf462804 : ∀ (p : ℕ) (chi : Set (Fin p → ℝ)) (n : ℕ) (eps : ℝ)
    (μ : Measure (Covariate p chi)) (hμ : IsProbabilityMeasure μ)
    (f g : Func p chi) (hf : Measurable f) (hg : Measurable g)
    (hr : 0 < l2Dist μ f g)
    (fstar : Func p chi) (PxiX : Measure (ℝ × Covariate p chi))
    (Q : Measure (ObsSample p chi n × ObsSample p chi n))
    (hQ : IsStrongAdversary eps fstar PxiX Q),
    let W : Covariate p chi × ℝ → ℝ := normalizedLossDiff μ f g
    let A : ObsSample p chi n → (Fin n → ℝ) := fun s i => W (s i)
    let Phi : ObsSample p chi n × ObsSample p chi n → (Fin n → ℝ) × (Fin n → ℝ) :=
      fun q => (A q.1, A q.2)
    let R : Measure ((Fin n → ℝ) × (Fin n → ℝ)) := Q.map Phi
    IsProbabilityMeasure R ∧
      R.map Prod.fst = Measure.pi (fun _ : Fin n => (cleanObservationLaw fstar PxiX).map W) ∧
      R {xy : (Fin n → ℝ) × (Fin n → ℝ) |
          (Finset.univ.filter (fun i : Fin n => xy.1 i ≠ xy.2 i)).card ≤
            Nat.floor (eps * (n : ℝ))} = 1 := by
  /- @proof-region region.target-node.session.392ec18d51004cf9 begin -/
  intro p chi n eps μ hμ f g hf hg hr fstar PxiX Q hQ
  dsimp only
  let W : Covariate p chi × ℝ → ℝ := normalizedLossDiff μ f g
  let A : ObsSample p chi n → (Fin n → ℝ) := fun s i => W (s i)
  let Phi : ObsSample p chi n × ObsSample p chi n → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun q => (A q.1, A q.2)
  let R : Measure ((Fin n → ℝ) × (Fin n → ℝ)) := Q.map Phi
  change IsProbabilityMeasure R ∧
    R.map Prod.fst = Measure.pi (fun _ : Fin n => (cleanObservationLaw fstar PxiX).map W) ∧
    R {xy : (Fin n → ℝ) × (Fin n → ℝ) |
        (Finset.univ.filter (fun i : Fin n => xy.1 i ≠ xy.2 i)).card ≤
          Nat.floor (eps * (n : ℝ))} = 1
  have hW_meas : Measurable W := by
    dsimp [W]
    unfold normalizedLossDiff
    have h1 : Measurable (fun obs : Covariate p chi × ℝ => obs.2 - f obs.1) :=
      measurable_snd.sub (hf.comp measurable_fst)
    have h2 : Measurable (fun obs : Covariate p chi × ℝ => obs.2 - g obs.1) :=
      measurable_snd.sub (hg.comp measurable_fst)
    simpa only [pow_two] using
      ((h1.mul h1).sub (h2.mul h2)).div_const (l2Dist μ f g)
  have hA_meas : Measurable A := by
    dsimp [A]
    exact measurable_pi_iff.mpr fun i => hW_meas.comp (measurable_pi_apply i)
  have hPhi_meas : Measurable Phi := by
    dsimp [Phi]
    exact Measurable.prodMk (hA_meas.comp measurable_fst) (hA_meas.comp measurable_snd)
  haveI : IsProbabilityMeasure Q := hQ.1
  have hν_sigma : ∀ i : Fin n, SigmaFinite ((cleanObservationLaw fstar PxiX).map W) := by
    intro i
    by_cases hn : n = 0
    · subst n
      exact i.elim0
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      haveI hQfst_prob : IsProbabilityMeasure (Q.map Prod.fst) :=
        Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
      have hpiProb : IsProbabilityMeasure
          (Measure.pi (fun _ : Fin n => cleanObservationLaw fstar PxiX)) := by
        change IsProbabilityMeasure (cleanSampleLaw n fstar PxiX)
        rw [← hQ.2.1]
        exact hQfst_prob
      have hfactor := finite_factor_of_probability_pi_90644621 n hn1
        (cleanObservationLaw fstar PxiX) hpiProb W hW_meas
      exact hfactor.2.2.2.2.2.2
  haveI : ∀ i : Fin n, SigmaFinite ((cleanObservationLaw fstar PxiX).map W) := hν_sigma
  refine ⟨?_, ?_, ?_⟩
  · dsimp [R]
    exact Measure.isProbabilityMeasure_map hPhi_meas.aemeasurable
  · calc
      R.map Prod.fst = Q.map (A ∘ Prod.fst) := by
        dsimp [R, Phi]
        rw [Measure.map_map measurable_fst hPhi_meas]
        rfl
      _ = (Q.map Prod.fst).map A := by
        symm
        exact Measure.map_map hA_meas measurable_fst
      _ = (cleanSampleLaw n fstar PxiX).map A := by rw [hQ.2.1]
      _ = Measure.pi (fun _ : Fin n => (cleanObservationLaw fstar PxiX).map W) := by
        dsimp [A, cleanSampleLaw]
        exact Measure.pi_map_pi (hμ := hν_sigma)
          (μ := fun _ : Fin n => cleanObservationLaw fstar PxiX)
          (f := fun _ : Fin n => W) (fun _ => hW_meas.aemeasurable)
  · let B : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
      {xy | (Finset.univ.filter (fun i : Fin n => xy.1 i ≠ xy.2 i)).card ≤
        Nat.floor (eps * (n : ℝ))}
    have hQ_good : ∀ᵐ q ∂Q, Phi q ∈ B := by
      filter_upwards [hQ.2.2] with q hq
      simp only [B, Set.mem_setOf_eq, Phi, A]
      refine le_trans (Finset.card_le_card ?_) hq
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro heq
      apply hi
      rw [heq]
    have hE : ∀ i : Fin n,
        MeasurableSet {xy : (Fin n → ℝ) × (Fin n → ℝ) | xy.1 i = xy.2 i} := by
      intro i
      have hf : Measurable (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => (xy.1 i, xy.2 i)) :=
        Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst)
          ((measurable_pi_apply i).comp measurable_snd)
      have hdiag : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      exact hdiag.preimage hf
    have hC_meas : ∀ S : Finset (Fin n),
        MeasurableSet {xy : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i ∈ S, xy.1 i = xy.2 i} := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        have hset : {xy : (Fin n → ℝ) × (Fin n → ℝ) |
            ∀ i ∈ insert a S, xy.1 i = xy.2 i} =
            {xy : (Fin n → ℝ) × (Fin n → ℝ) | xy.1 a = xy.2 a} ∩
              {xy : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i ∈ S, xy.1 i = xy.2 i} := by
          ext xy
          simp [ha]
        rw [hset]
        exact (hE a).inter ih
    have hB_eq : B = ⋃ S : Finset (Fin n),
        {xy : (Fin n → ℝ) × (Fin n → ℝ) |
          S.card ≤ Nat.floor (eps * (n : ℝ)) ∧ ∀ i, i ∉ S → xy.1 i = xy.2 i} := by
      ext xy
      simp only [B, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro hcard
        refine ⟨Finset.univ.filter (fun i : Fin n => xy.1 i ≠ xy.2 i), hcard, ?_⟩
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
      · rintro ⟨S, hS, heq⟩
        refine le_trans (Finset.card_le_card ?_) hS
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hmem
        exact hi (heq i hmem)
    have hB_meas : MeasurableSet B := by
      rw [hB_eq]
      apply MeasurableSet.iUnion
      intro S
      by_cases hS : S.card ≤ Nat.floor (eps * (n : ℝ))
      · have hset : {xy : (Fin n → ℝ) × (Fin n → ℝ) |
            S.card ≤ Nat.floor (eps * (n : ℝ)) ∧ ∀ i, i ∉ S → xy.1 i = xy.2 i} =
            {xy : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i ∈ Finset.univ \ S, xy.1 i = xy.2 i} := by
          ext xy
          simp [hS]
        rw [hset]
        exact hC_meas (Finset.univ \ S)
      · have hset : {xy : (Fin n → ℝ) × (Fin n → ℝ) |
            S.card ≤ Nat.floor (eps * (n : ℝ)) ∧ ∀ i, i ∉ S → xy.1 i = xy.2 i} = ∅ := by
          ext xy
          simp [hS]
        rw [hset]
        exact MeasurableSet.empty
    have hpre_meas : MeasurableSet (Phi ⁻¹' B) := hB_meas.preimage hPhi_meas
    have hQpre : Q (Phi ⁻¹' B) = 1 := by
      have hz : Q (Phi ⁻¹' B)ᶜ = 0 := by
        simpa [Set.preimage] using (ae_iff.mp hQ_good)
      have hadd := measure_add_measure_compl (μ := Q) hpre_meas
      rw [hz, add_zero] at hadd
      simpa using hadd
    change R B = 1
    rw [show R = Q.map Phi from rfl, Measure.map_apply hPhi_meas hB_meas, hQpre]
  /- @proof-region region.target-node.session.392ec18d51004cf9 end -/

end

end Statlib.Imported

