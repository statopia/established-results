import Lean
import ProverJobs.job_paper_8134fe64ce9945b48037b4910070d116.ExternalNodes.Node_471190b09785404694d8
import ProverJobs.job_paper_8134fe64ce9945b48037b4910070d116.Vocabulary
import ProverJobs.job_paper_8134fe64ce9945b48037b4910070d116.ProvedNodes
import ProverJobs.job_paper_8134fe64ce9945b48037b4910070d116.Base

namespace PaperProofTasks.job_paper_8134fe64ce9945b48037b4910070d116

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
noncomputable section

theorem paper_8134fe64ce9945b48037b4910070d116
    {S R : Type*} [Finite S] [Finite R] [DecidableEq S] [DecidableEq R]
    (Y : R → Type*) [∀ r : R, Fintype (Y r)] (arms : Finset (S × R))
    (n : ℕ) (hnTwo : 2 ≤ n)
    (size : ATEArm arms → ℕ)
    (hsizePos : ∀ g : ATEArm arms, 0 < size g)
    (hsizeSum : (∑ g : ATEArm arms, size g) = n)
    (d : ℕ) (rho : Fin n → S → ATEMatrix d)
    (hrho : ∀ (i : Fin n) (s : S),
      (rho i s).PosSemidef ∧ Matrix.trace (rho i s) = 1)
    (M : (r : R) → Y r → ATEMatrix d)
    (hMPos : ∀ (r : R) (y : Y r), (M r y).PosSemidef)
    (hMSum : ∀ r : R, (∑ y : Y r, M r y) = (1 : ATEMatrix d))
    (b : (g : ATEArm arms) → Y g.val.2 → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (trial : ATETrial arms Y n Ω)
    (hcomplete : trial.completeRandomization size)
    (hborn : ∀ (i : Fin n) (g : ATEArm arms) (y : Y g.val.2),
      trial.law.toMeasure.real (trial.potentialEvent i g y) =
        ateBorn (M g.val.2 y) (rho i g.val.1))
    (hconsistent : trial.quantumConsistency)
    (hrandomized : trial.randomizedAssignment)
    (hindep : trial.conditionallyIndependent) :
    let P : Measure Ω := trial.law.toMeasure
    let p := fun (i : Fin n) (g : ATEArm arms) (y : Y g.val.2) =>
      ateBorn (M g.val.2 y) (rho i g.val.1)
    let mu := fun (g : ATEArm arms) (i : Fin n) => ateWeightedMean (p i g) (b g)
    let vbar := fun g : ATEArm arms =>
      atePopMean (fun i : Fin n => ateWeightedVar (p i g) (b g))
    (∀ g : ATEArm arms, 2 ≤ size g →
      (∫ ω, trial.sampleVar size b g ω ∂P) = atePopCov (mu g) (mu g) + vbar g) ∧
    (∀ c : ATEArm arms → ℝ, (∀ g : ATEArm arms, c g ≠ 0 → 2 ≤ size g) →
      let tau : Fin n → ℝ := fun i => ∑ g : ATEArm arms, c g * mu g i
      let tauHat : Ω → ℝ := fun ω =>
        ∑ g : ATEArm arms, c g * trial.armMean size b g ω
      let neyman : Ω → ℝ := fun ω =>
        ∑ g ∈ Finset.univ.filter (fun g : ATEArm arms => c g ≠ 0),
          c g ^ (2 : ℕ) * trial.sampleVar size b g ω / (size g : ℝ)
      let gap : ℝ := atePopCov tau tau / (n : ℝ)
      (∫ ω, neyman ω ∂P) - ProbabilityTheory.variance tauHat P = gap ∧ 0 ≤ gap)
:= by
  /- @proof-region region.root.4b32a0120696 begin -/
  classical
  dsimp only
  let P : Measure Ω := trial.law.toMeasure
  let μ (g : ATEArm arms) (i : Fin n) :=
    ateWeightedMean (fun y => ateBorn (M g.val.2 y) (rho i g.val.1)) (b g)
  let v (g : ATEArm arms) (i : Fin n) :=
    ateWeightedVar (fun y => ateBorn (M g.val.2 y) (rho i g.val.1)) (b g)
  change (∀ g, 2 ≤ size g → (∫ ω, trial.sampleVar size b g ω ∂P) =
    atePopCov (μ g) (μ g) + atePopMean (v g)) ∧ _
  let valid (a : Fin n → ATEArm arms) := ∀ g, (ATETrial.assigned a g).card = size g
  let A := Finset.univ.filter valid
  have hmass (a : Fin n → ATEArm arms) :
      P.real (trial.allocEvent a) = if valid a then (A.card : ℝ)⁻¹ else 0 :=
    hcomplete a
  let record (ω : Ω) (i : Fin n) : Σ g : ATEArm arms, Y g.val.2 :=
    ⟨trial.alloc ω i, trial.obs ω i⟩
  letI : MeasurableSpace (Fin n → Σ g : ATEArm arms, Y g.val.2) := ⊤
  letI : DiscreteMeasurableSpace (Fin n → Σ g : ATEArm arms, Y g.val.2) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  letI : MeasurableSpace (Fin n → ATEArm arms) := ⊤
  letI : DiscreteMeasurableSpace (Fin n → ATEArm arms) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hRecord : Measurable record := trial.measurableRecord
  have hAlloc : Measurable trial.alloc :=
    (measurable_of_finite (fun r : Fin n → Σ g : ATEArm arms, Y g.val.2 => fun i => (r i).1)).comp
      hRecord
  have hAm (a : Fin n → ATEArm arms) : MeasurableSet (trial.allocEvent a) := by
    change MeasurableSet (trial.alloc ⁻¹' {a})
    exact (measurableSet_singleton a).preimage hAlloc
  have hInt (g : ATEArm arms) : Integrable (trial.sampleVar size b g) P := by
    let F (r : Fin n → Σ h : ATEArm arms, Y h.val.2) : ℝ :=
      let u := ATETrial.assigned (fun i => (r i).1) g
      let x := fun i => b (r i).1 (r i).2
      let m := (size g : ℝ)
      (∑ i ∈ u, (x i - (∑ j ∈ u, x j) / m) ^ 2) / (m - 1)
    let f := (SimpleFunc.ofFinite F).comp record hRecord
    exact f.integrable_of_isFiniteMeasure
  have htotal : (∑ a : Fin n → ATEArm arms, P.real (trial.allocEvent a)) = 1 := by
    change (∑ a : Fin n → ATEArm arms, P.real (trial.alloc ⁻¹' {a})) = 1
    rw [sum_measureReal_preimage_singleton Finset.univ (fun a _ => hAm a)]
    simp
  have hA : A.Nonempty := by
    by_contra h
    have hn : ∀ a, ¬ valid a := by
      intro a ha
      exact h ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    simp [hmass, hn] at htotal
  have hP : P = ∑ a : Fin n → ATEArm arms, P.restrict (trial.allocEvent a) := by
    have hu : (⋃ a : Fin n → ATEArm arms, trial.allocEvent a) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨trial.alloc ω, rfl⟩
    have hd : Pairwise (Function.onFun Disjoint trial.allocEvent) := by
      intro a a' hne
      apply Set.disjoint_left.mpr
      intro ω ha ha'
      exact hne ((show trial.alloc ω = a from ha).symm.trans ha')
    have he := Measure.restrict_iUnion (μ := P) hd hAm
    rw [hu, Measure.restrict_univ, Measure.sum_fintype] at he
    exact he
  have hArm (g : ATEArm arms) (hg : 2 ≤ size g) :
      (∫ ω, trial.sampleVar size b g ω ∂P) =
        atePopCov (μ g) (μ g) + atePopMean (v g) := by
    let term (a : Fin n → ATEArm arms) : ℝ :=
      let u := ATETrial.assigned a g
      let m := (size g : ℝ)
      let avg := (∑ i ∈ u, μ g i) / m
      (∑ i ∈ u, (μ g i - avg) ^ 2) / (m - 1) + (∑ i ∈ u, v g i) / m
    have hpart (a : Fin n → ATEArm arms) :
        (∫ ω, trial.sampleVar size b g ω ∂(P.restrict (trial.allocEvent a))) =
          if valid a then (A.card : ℝ)⁻¹ * term a else 0 := by
      by_cases ha : valid a
      · rw [if_pos ha]
        have hp : 0 < P.real (trial.allocEvent a) := by
          rw [hmass, if_pos ha]
          exact inv_pos.mpr (by exact_mod_cast Finset.card_pos.mpr hA)
        have hcond := conditional_arm_sample_variance_c4e1449a Y arms n size b trial
          hconsistent hrandomized hindep g hg a hp (ha g)
        have he : (∫ ω, trial.sampleVar size b g ω ∂(P.restrict (trial.allocEvent a))) =
            P.real (trial.allocEvent a) * term a := by
          simpa only [hborn, μ, v, term] using hcond
        rw [he, hmass, if_pos ha]
      · rw [if_neg ha]
        have hz : P.real (trial.allocEvent a) = 0 := by rw [hmass, if_neg ha]
        have hz' : P (trial.allocEvent a) = 0 := (measureReal_eq_zero_iff (μ := P)).mp hz
        rw [Measure.restrict_eq_zero.mpr hz', integral_zero_measure]
    calc
      (∫ ω, trial.sampleVar size b g ω ∂P) =
          ∑ a : Fin n → ATEArm arms,
            ∫ ω, trial.sampleVar size b g ω ∂(P.restrict (trial.allocEvent a)) := by
        conv_lhs => rw [hP]
        exact integral_finset_sum_measure (fun _ _ => (hInt g).integrableOn)
      _ = ∑ a : Fin n → ATEArm arms, if valid a then (A.card : ℝ)⁻¹ * term a else 0 := by
        simp only [hpart]
      _ = (A.card : ℝ)⁻¹ * ∑ a ∈ A, term a := by
        rw [Finset.mul_sum, Finset.sum_filter]
      _ = atePopCov (μ g) (μ g) + atePopMean (v g) :=
        complete_randomization_average_arm_terms_89964b00 n hnTwo size g hg (μ g) (v g) hA
  refine ⟨hArm, ?_⟩
  intro c hc
  let tau : Fin n → ℝ := fun i => ∑ g, c g * μ g i
  let tauHat : Ω → ℝ := fun ω => ∑ g, c g * trial.armMean size b g ω
  let support := Finset.univ.filter (fun g => c g ≠ 0)
  let gap := atePopCov tau tau / (n : ℝ)
  let total := ∑ g, (c g ^ 2 / (size g : ℝ)) *
    (atePopCov (μ g) (μ g) + atePopMean (v g))
  change ((∫ ω, ∑ g ∈ support, c g ^ 2 * trial.sampleVar size b g ω / (size g : ℝ) ∂P) -
    ProbabilityTheory.variance tauHat P = gap) ∧ 0 ≤ gap
  have hVar : ProbabilityTheory.variance tauHat P = total - gap :=
    (PaperProofTasks.job_paper_b4cb5f86864541ea9f6f90c14f79621e.Statlib.Imported.paper_b4cb5f86864541ea9f6f90c14f79621e
      Y arms n hnTwo size hsizePos hsizeSum d rho hrho M hMPos hMSum trial hcomplete
      hborn hconsistent hrandomized hindep b).1 c
  have hN : (∫ ω, ∑ g ∈ support, c g ^ 2 * trial.sampleVar size b g ω / (size g : ℝ) ∂P) = total := by
    simp only [mul_div_right_comm (c _ ^ 2) (trial.sampleVar size b _ _) (_ : ℝ)]
    rw [integral_finset_sum support (fun g _ => (hInt g).const_mul _)]
    calc
      _ = ∑ g ∈ support, (c g ^ 2 / (size g : ℝ)) *
            (atePopCov (μ g) (μ g) + atePopMean (v g)) := by
        apply Finset.sum_congr rfl
        intro g hg
        rw [integral_const_mul, hArm g (hc g (Finset.mem_filter.mp hg).2)]
      _ = total := by
        unfold support total
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro g _
        by_cases h : c g = 0 <;> simp [h]
  constructor
  · rw [hN, hVar]
    ring
  · unfold gap atePopCov
    apply div_nonneg _ (Nat.cast_nonneg _)
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    first | apply div_nonneg _ (sub_nonneg.mpr hn) | apply mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hn))
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  /- @proof-region region.root.4b32a0120696 end -/

end

end Statlib.Imported

