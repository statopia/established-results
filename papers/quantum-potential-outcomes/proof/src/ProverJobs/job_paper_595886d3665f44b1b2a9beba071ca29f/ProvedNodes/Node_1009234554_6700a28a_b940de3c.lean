import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Vocabulary
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base

namespace PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
noncomputable section

set_option autoImplicit false in
theorem ate_positive_fiber_residual_moments_6700a28a : ∀ {S R Ω : Type*} [DecidableEq S] [DecidableEq R] [MeasurableSpace Ω]
    {arms : Finset (S × R)} {Y : R → Type*} [∀ r : R, Fintype (Y r)]
    {N : ℕ} (trial : ATETrial arms Y N Ω)
    (hconsistent : trial.quantumConsistency)
    (hrandomized : trial.randomizedAssignment)
    (hindep : trial.conditionallyIndependent)
    (b : (g : ATEArm arms) → Y g.val.2 → ℝ) (d : ATEArm arms → ℝ)
    (γ : Fin N → ATEArm arms)
    (hγ : trial.law.toMeasure (trial.allocEvent γ) ≠ 0),
    let P : Measure Ω := trial.law.toMeasure
    let p := fun (i : Fin N) (g : ATEArm arms) (y : Y g.val.2) =>
      P.real (trial.potentialEvent i g y)
    let mu := fun (g : ATEArm arms) (i : Fin N) => ateWeightedMean (p i g) (b g)
    let v := fun (g : ATEArm arms) (i : Fin N) => ateWeightedVar (p i g) (b g)
    let Q : Ω → ℝ := fun ω =>
      ∑ i : Fin N, d (trial.alloc ω i) *
        (trial.score b ω i - mu (trial.alloc ω i) i)
    let Pγ : Measure Ω := ProbabilityTheory.cond P (trial.allocEvent γ)
    (∫ ω, Q ω ∂Pγ) = 0 ∧
      ProbabilityTheory.variance Q Pγ = ∑ i : Fin N, d (γ i) ^ (2 : ℕ) * v (γ i) i := by
  /- @proof-region region.target-node.session.595ab3ce86549722 begin -/
  classical
  intro S R Ω _ _ _ arms Y _ N trial hconsistent hrandomized hindep b d γ hγ P p mu v Q Pγ
  unfold ATETrial.quantumConsistency at hconsistent
  unfold ATETrial.randomizedAssignment at hrandomized
  unfold ATETrial.conditionallyIndependent at hindep
  let T := (g : ATEArm arms) × Y g.val.2
  letI : MeasurableSpace T := ⊤
  letI : DiscreteMeasurableSpace T := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  letI : MeasurableSpace (ATEArm arms) := ⊤
  letI : DiscreteMeasurableSpace (ATEArm arms) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hrecTop : @Measurable Ω (Fin N → T) _ ⊤ trial.record := trial.measurableRecord
  have hri (i : Fin N) : Measurable (fun ω => trial.record ω i) := by
    letI : MeasurableSpace (Fin N → T) := ⊤
    letI : DiscreteMeasurableSpace (Fin N → T) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    exact (Measurable.of_discrete (f := fun t : Fin N → T => t i)).comp hrecTop
  have hrec : Measurable trial.record := measurable_pi_iff.mpr hri
  have halloc : Measurable trial.alloc := by
    apply measurable_pi_iff.mpr
    intro i
    exact (Measurable.of_discrete (f := fun t : T => t.1)).comp (hri i)
  let F := trial.allocEvent γ
  have hF : MeasurableSet F := by
    change MeasurableSet (trial.alloc ⁻¹' {γ})
    exact halloc (measurableSet_singleton _)
  have hP : P F ≠ 0 := hγ
  letI : IsProbabilityMeasure Pγ := cond_isProbabilityMeasure hP
  have hpos : 0 < P.real F := by
    exact ENNReal.toReal_pos hP (by finiteness)
  have hcond (A : Set Ω) : Pγ.real A = P.real (F ∩ A) / P.real F := by
    change (P[|F]).real A = _
    rw [Measure.real, cond_apply hF, ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp only [Measure.real, div_eq_mul_inv, mul_comm]
  have hcp (A : Set Ω) : trial.condProb A F = Pγ.real A := by
    rw [hcond]
    unfold ATETrial.condProb
    first | rfl | rw [inter_comm]
  have hsingle (i : Fin N) (y : Y (γ i).val.2) :
      Pγ.real {ω | trial.record ω i = ⟨γ i, y⟩} = p i (γ i) y := by
    rw [← hcp, hconsistent γ hpos i y, hcp, hcond, hrandomized]
    change P.real F * p i (γ i) y / P.real F = p i (γ i) y
    field_simp [ne_of_gt hpos]
  let M (i : Fin N) : Measure T := Pγ.map (fun ω => trial.record ω i)
  letI (i : Fin N) : IsProbabilityMeasure (M i) :=
    Measure.isProbabilityMeasure_map (hri i).aemeasurable
  have hmass (i : Fin N) (y : T) : (M i).real {y} =
      Pγ.real {ω | trial.record ω i = y} := by
    change ((Pγ.map (fun ω => trial.record ω i)) {y}).toReal = _
    rw [Measure.map_apply (hri i) (measurableSet_singleton y)]
    rfl
  have hjoint : Pγ.map trial.record = Measure.pi M := by
    apply ext_iff_measureReal_singleton.mpr
    intro y
    rw [Measure.real, Measure.map_apply hrec (measurableSet_singleton _), Measure.real,
      Measure.pi_singleton, ENNReal.toReal_prod]
    change Pγ.real {ω | trial.record ω = y} = ∏ i, (M i).real {y i}
    have he : {ω | trial.record ω = y} = {ω | ∀ i, trial.record ω i = y i} := by
      ext ω
      exact funext_iff
    rw [he, ← hcp, hindep γ hpos]
    exact Finset.prod_congr rfl (fun i _ => (hcp _).trans (hmass i _).symm)
  have hInd : iIndepFun (fun (i : Fin N) ω => trial.record ω i) Pγ :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hri i).aemeasurable)).mpr hjoint
  have hoff (i : Fin N) (g : ATEArm arms) (y : Y g.val.2) (hg : g ≠ γ i) :
      (M i).real {⟨g, y⟩} = 0 := by
    rw [hmass, hcond]
    have he : F ∩ {ω | trial.record ω i = (⟨g, y⟩ : T)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨hω, hy⟩
      have ha : trial.alloc ω = γ := hω
      have hb : trial.alloc ω i = g := congrArg Sigma.fst hy
      exact hg (hb.symm.trans (congrFun ha i))
    rw [he]
    simp
  have hformula (i : Fin N) (f : T → ℝ) :
      (∫ ω, f (trial.record ω i) ∂Pγ) = ∑ y, p i (γ i) y * f ⟨γ i, y⟩ := by
    have hf : Measurable f := Measurable.of_discrete
    calc
      (∫ ω, f (trial.record ω i) ∂Pγ) = ∫ t, f t ∂M i :=
        (integral_map (hri i).aemeasurable hf.aestronglyMeasurable).symm
      _ = ∑ t : T, (M i).real {t} * f t := by
        rw [integral_fintype f Integrable.of_finite]
        rfl
      _ = ∑ g : ATEArm arms, ∑ y : Y g.val.2, (M i).real {⟨g, y⟩} * f ⟨g, y⟩ :=
        Fintype.sum_sigma' (fun (g : ATEArm arms) (y : Y g.val.2) =>
          (M i).real {⟨g, y⟩} * f ⟨g, y⟩)
      _ = ∑ y, p i (γ i) y * f ⟨γ i, y⟩ := by
        rw [Finset.sum_eq_single_of_mem (γ i) (Finset.mem_univ _)]
        · exact Finset.sum_congr rfl fun y _ => by rw [hmass, hsingle]
        · intro g _ hg
          simp [hoff i g _ hg]
  have hnorm (i : Fin N) : ∑ y, p i (γ i) y = 1 := by
    simpa using (hformula i (fun _ => 1)).symm
  let f (i : Fin N) (t : T) : ℝ := d t.1 * (b t.1 t.2 - mu t.1 i)
  let X (i : Fin N) (ω : Ω) : ℝ := f i (trial.record ω i)
  have hmean (i : Fin N) : (∫ ω, X i ω ∂Pγ) = 0 := by
    change (∫ ω, f i (trial.record ω i) ∂Pγ) = 0
    rw [hformula]
    change (∑ y, p i (γ i) y * (d (γ i) * (b (γ i) y - mu (γ i) i))) = 0
    calc
      _ = d (γ i) * ((∑ y, p i (γ i) y * b (γ i) y) -
          (∑ y, p i (γ i) y) * mu (γ i) i) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      _ = 0 := by
        rw [hnorm, one_mul]
        have hm : mu (γ i) i = ∑ y, p i (γ i) y * b (γ i) y := by
          unfold mu ateWeightedMean
          exact Finset.sum_congr rfl (fun y _ => mul_comm _ _)
        rw [hm, sub_self, mul_zero]
  have hsecond (i : Fin N) : (∫ ω, X i ω ^ 2 ∂Pγ) = d (γ i) ^ 2 * v (γ i) i := by
    change (∫ ω, (fun t => f i t ^ 2) (trial.record ω i) ∂Pγ) = _
    rw [hformula i (fun t => f i t ^ 2)]
    change (∑ y, p i (γ i) y * (d (γ i) * (b (γ i) y - mu (γ i) i)) ^ 2) = _
    have hv : v (γ i) i = ∑ y, p i (γ i) y * (b (γ i) y - mu (γ i) i) ^ 2 := by
      unfold v ateWeightedVar
      exact Finset.sum_congr rfl (fun y _ => mul_comm _ _)
    rw [hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hfm (i : Fin N) : Measurable (f i) := Measurable.of_discrete
  have hxm (i : Fin N) : Measurable (X i) := (hfm i).comp (hri i)
  have hInt (i : Fin N) : Integrable (X i) Pγ :=
    (integrable_map_measure (hfm i).aestronglyMeasurable (hri i).aemeasurable).mp
      (Integrable.of_finite (μ := M i))
  have hLp (i : Fin N) : MemLp (X i) 2 Pγ := by
    apply MemLp.of_bound (hxm i).aestronglyMeasurable (∑ t : T, ‖f i t‖)
    exact Filter.Eventually.of_forall fun ω =>
      Finset.single_le_sum (f := fun t : T => ‖f i t‖) (fun t _ => norm_nonneg _)
        (Finset.mem_univ (trial.record ω i))
  have hQ : Q = ∑ i, X i := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  constructor
  · rw [hQ]
    simp only [Finset.sum_apply]
    rw [integral_finset_sum _ (fun i _ => hInt i)]
    simp [hmean]
  · rw [hQ, IndepFun.variance_sum (fun i _ => hLp i)]
    · exact Finset.sum_congr rfl fun i _ =>
        (variance_of_integral_eq_zero (hxm i).aemeasurable (hmean i)).trans (hsecond i)
    · intro i _ j _ hij
      exact (hInd.indepFun hij).comp (hfm i) (hfm j)
  /- @proof-region region.target-node.session.595ab3ce86549722 end -/

end

end Statlib.Imported

