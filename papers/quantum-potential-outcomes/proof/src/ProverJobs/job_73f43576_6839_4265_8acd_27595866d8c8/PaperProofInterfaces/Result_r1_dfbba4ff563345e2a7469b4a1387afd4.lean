import Lean
import ProverJobs.job_73f43576_6839_4265_8acd_27595866d8c8.ExternalNodes.Node_4227d19aa2724dbc953f
import ProverJobs.job_73f43576_6839_4265_8acd_27595866d8c8.Vocabulary
import ProverJobs.job_73f43576_6839_4265_8acd_27595866d8c8.ProvedNodes
import ProverJobs.job_73f43576_6839_4265_8acd_27595866d8c8.Base

namespace PaperProofTasks.job_73f43576_6839_4265_8acd_27595866d8c8

open MeasureTheory
open scoped BigOperators ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

theorem Simultaneous_confidence_region_inversion_for_the_ATE
    {d : ℕ} {S R : Type*} [Fintype S] [Fintype R] {Outcome : R → Type*}
    [∀ r : R, Fintype (Outcome r)] {s t : S} (distinct : s ≠ t) :
    (∀ (n : ℕ) (Omega : Type u) [MeasurableSpace Omega]
        (D : ATEInversion d n (Outcome := Outcome) s t Omega),
      D.coverageMeasurable →
      D.jointCoverage ≤ D.simultaneousCoverage ∧
        (∀ alpha : ℝ, 0 ≤ alpha → alpha ≤ 1 →
          1 - alpha ≤ D.jointCoverage → 1 - alpha ≤ D.simultaneousCoverage)) ∧
    (∀ (n0 : ℕ) (Sample : ATESampleTail n0 → Type u)
        [∀ k : ATESampleTail n0, MeasurableSpace (Sample k)]
        (D : ∀ k : ATESampleTail n0,
          ATEInversion d k.val (Outcome := Outcome) s t (Sample k))
        (hCoverage : ∀ k : ATESampleTail n0, (D k).coverageMeasurable)
        (alpha : ℝ), 0 ≤ alpha → alpha ≤ 1 →
      1 - alpha ≤ Filter.liminf (fun k : ATESampleTail n0 => (D k).jointCoverage) Filter.atTop →
      1 - alpha ≤ Filter.liminf (fun k : ATESampleTail n0 => (D k).simultaneousCoverage)
        Filter.atTop)
:= by
  /- @proof-region region.root.67d747a9cb7b begin -/
  classical
  have hfinite : ∀ (n : ℕ) (Omega : Type u) [MeasurableSpace Omega]
      (D : ATEInversion d n (Outcome := Outcome) s t Omega),
      D.jointCoverage ≤ D.simultaneousCoverage := by
    intro n Omega _ D
    letI := D.experiment.probability
    refine measureReal_mono ?_ (measure_ne_top D.experiment.law _)
    intro w hw
    change D.leftBasis.trueVector ∈ D.leftRegion w ∧
      D.rightBasis.trueVector ∈ D.rightRegion w at hw
    change ∀ F : ATEHermitian d, D.effect F ∈ D.interval w F
    have havg (a : S) : ATEAverageState D.experiment a ∈ ATEDensitySet d := by
      have hstate (i : Fin n) :
          (D.experiment.potentialState i a).val.PosSemidef ∧
            (D.experiment.potentialState i a).val.trace = 1 :=
        (D.experiment.potentialState i a).property
      unfold ATEAverageState
      refine ⟨(Matrix.posSemidef_sum Finset.univ (fun i _ => (hstate i).1)).smul (by positivity), ?_⟩
      apply Complex.ext <;>
        simp [Matrix.trace_smul, Matrix.trace_sum, fun i => (hstate i).2,
          Nat.ne_of_gt D.experiment.pop_pos]
    have hs : ATEAverageState D.experiment s ∈ D.leftBasis.compatible (D.leftRegion w) :=
      ⟨havg s, hw.1⟩
    have ht : ATEAverageState D.experiment t ∈ D.rightBasis.compatible (D.rightRegion w) :=
      ⟨havg t, hw.2⟩
    intro F
    have hcont : Continuous (ATETracePair F.val) := by
      exact Complex.continuous_re.comp
        ((continuous_const : Continuous fun _ : ATEMatrix d => F.val).matrix_mul continuous_id).matrix_trace
    have hcompact := (density_set_compact_39e15532 d D.experiment.dim_pos).image hcont
    have hend {C : Set (ATEMatrix d)} (hC : C ⊆ ATEDensitySet d)
        {rho : ATEMatrix d} (hrho : rho ∈ C) :
        ATELowerEndpoint F C ≤ ATETracePair F.val rho ∧
          ATETracePair F.val rho ≤ ATEUpperEndpoint F C := by
      have hsub : ATETracePair F.val '' C ⊆ ATETracePair F.val '' ATEDensitySet d := by
        rintro x ⟨r, hr, rfl⟩
        exact ⟨r, hC hr, rfl⟩
      have hmem : ATETracePair F.val rho ∈ ATETracePair F.val '' C := ⟨rho, hrho, rfl⟩
      have hne : C.Nonempty := ⟨rho, hrho⟩
      simpa only [ATELowerEndpoint, ATEUpperEndpoint, if_pos hne] using
        And.intro (csInf_le (hcompact.bddBelow.mono hsub) hmem)
          (le_csSup (hcompact.bddAbove.mono hsub) hmem)
    have hleft := hend (C := D.leftBasis.compatible (D.leftRegion w)) (fun _ h => h.1) hs
    have hright := hend (C := D.rightBasis.compatible (D.rightRegion w)) (fun _ h => h.1) ht
    have heff : D.effect F = ATETracePair F.val (ATEAverageState D.experiment s) -
        ATETracePair F.val (ATEAverageState D.experiment t) := by
      simp only [ATEInversion.effect, ATETracePair, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [heff]
    exact ⟨sub_le_sub hleft.1 hright.2, sub_le_sub hleft.2 hright.1⟩
  constructor
  · intro n Omega _ D _
    exact ⟨hfinite n Omega D, fun _ _ _ h => h.trans (hfinite n Omega D)⟩
  · intro n0 Sample _ D _ alpha _ _ h
    letI : Nonempty (ATESampleTail n0) := ⟨⟨n0, le_rfl⟩⟩
    refine h.trans (Filter.liminf_le_liminf ?_ ?_ ?_)
    · exact Filter.Eventually.of_forall (fun k => hfinite k.val (Sample k) (D k))
    · refine Filter.isBoundedUnder_of ⟨0, fun k => ?_⟩
      exact measureReal_nonneg
    · apply Filter.IsBoundedUnder.isCoboundedUnder_ge
      refine Filter.isBoundedUnder_of ⟨1, fun k => ?_⟩
      letI := (D k).experiment.probability
      exact measureReal_le_one
  /- @proof-region region.root.67d747a9cb7b end -/

end Statlib.Imported

