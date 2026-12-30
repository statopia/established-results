import Lean
import ProverJobs.job_paper_aa287005286d4281ab8cc578f24831df.Vocabulary
import ProverJobs.job_paper_aa287005286d4281ab8cc578f24831df.Base

namespace PaperProofTasks.job_paper_aa287005286d4281ab8cc578f24831df

open Filter MeasureTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_aa287005286d4281ab8cc578f24831df.Statlib.Imported

open Filter MeasureTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem event_profile_to_continuous_tests_700faf3d : ∀ {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (P Q : ProbabilityMeasure Z) (a d : ℝ) (ha : 0 ≤ a)
    (hprofile : ∀ A : Set Z, MeasurableSet A →
      (P : Measure Z).real A ≤ a * (Q : Measure Z).real A + d),
    ∀ phi : BoundedContinuousFunction Z ℝ,
      (∀ z : Z, 0 ≤ phi z ∧ phi z ≤ 1) →
      (∫ z, phi z ∂(P : Measure Z)) ≤ a * (∫ z, phi z ∂(Q : Measure Z)) + d := by
  /- @proof-region region.target-node.session.3e18eccdcb8c4301 begin -/
  intro Z _ _ _ _ P Q a d ha hprofile phi hphi
  let tail (M : ProbabilityMeasure Z) (t : ℝ) : ℝ :=
    (M : Measure Z).real {z | t < phi z}
  let I := Set.Ioo (0 : ℝ) 1
  have hI : MeasurableSet I := measurableSet_Ioo
  have hvolume : volume I = ENNReal.ofReal 1 := by
    simp [I, Real.volume_Ioo]
  have htint (M : ProbabilityMeasure Z) : IntegrableOn (tail M) I volume := by
    have hanti : Antitone (tail M) := by
      intro s t hst
      exact measureReal_mono (fun z hz => lt_of_le_of_lt hst hz)
        (measure_ne_top (M : Measure Z) _)
    refine IntegrableOn.of_bound (by rw [hvolume]; simp) hanti.measurable.aestronglyMeasurable 1 ?_
    filter_upwards with t
    have hnonneg : 0 ≤ tail M t := measureReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc
      tail M t ≤ (M : Measure Z).real Set.univ :=
        measureReal_mono (Set.subset_univ _) (measure_ne_top (M : Measure Z) _)
      _ = 1 := measureReal_univ_eq_one
  have hlayer (M : ProbabilityMeasure Z) :
      (∫ z, phi z ∂(M : Measure Z)) = ∫ t in I, tail M t := by
    rw [(phi.integrable (M : Measure Z)).integral_eq_integral_meas_lt
      (ae_of_all _ fun z => (hphi z).1)]
    change (∫ t in Set.Ioi (0 : ℝ), tail M t) = ∫ t in I, tail M t
    let F : ℝ → ℝ := Set.indicator (Set.Ioi (0 : ℝ)) (tail M)
    have hz (t : ℝ) (ht : t ∉ I) : F t = 0 := by
      by_cases hpos : 0 < t
      · have h1 : 1 ≤ t := le_of_not_gt (fun h => ht ⟨hpos, h⟩)
        have hempty : {z : Z | t < phi z} = ∅ := by
          ext z
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          exact not_lt_of_ge ((hphi z).2.trans h1)
        simp [F, hpos, tail, hempty, measureReal_def]
      · simp [F, hpos]
    have hFI : (∫ t in I, F t) = ∫ t, F t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hz
    rw [← integral_indicator measurableSet_Ioi]
    change (∫ t, F t) = ∫ t in I, tail M t
    rw [← hFI]
    apply setIntegral_congr_fun hI
    intro t ht
    exact Set.indicator_of_mem ht.1 _
  rw [hlayer P, hlayer Q]
  have hd : IntegrableOn (fun _ : ℝ => d) I volume :=
    IntegrableOn.of_bound (by rw [hvolume]; simp)
      (by fun_prop) ‖d‖ (ae_of_all _ fun _ => le_rfl)
  have hconst : (∫ _ : ℝ in I, d) = d := by
    rw [setIntegral_const, measureReal_def, hvolume, ENNReal.toReal_ofReal zero_le_one]
    exact one_smul ℝ d
  calc
    (∫ t in I, tail P t) ≤ ∫ t in I, a * tail Q t + d := by
      refine setIntegral_mono_on (htint P) (((htint Q).const_mul a).add hd) hI ?_
      intro t _
      exact hprofile {z | t < phi z} (isOpen_lt continuous_const phi.continuous).measurableSet
    _ = a * (∫ t in I, tail Q t) + d := by
      rw [integral_add ((htint Q).const_mul a) hd, integral_const_mul, hconst]
  /- @proof-region region.target-node.session.3e18eccdcb8c4301 end -/

end Statlib.Imported

