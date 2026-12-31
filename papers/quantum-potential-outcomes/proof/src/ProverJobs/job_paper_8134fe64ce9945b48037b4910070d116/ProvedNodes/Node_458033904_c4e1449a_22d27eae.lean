import Lean
import ProverJobs.job_paper_8134fe64ce9945b48037b4910070d116.Vocabulary
import ProverJobs.job_paper_8134fe64ce9945b48037b4910070d116.Base
import ProverJobs.job_paper_8134fe64ce9945b48037b4910070d116.ProvedNodes.Node_1190299499_50c17259_dddbeb01

namespace PaperProofTasks.job_paper_8134fe64ce9945b48037b4910070d116
open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_8134fe64ce9945b48037b4910070d116.Statlib.Imported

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

set_option autoImplicit false in
theorem conditional_arm_sample_variance_c4e1449a : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    (Y : R → Type*) [∀ r : R, Fintype (Y r)]
    (arms : Finset (S × R)) (n : ℕ)
    (size : ATEArm arms → ℕ) (b : (g : ATEArm arms) → Y g.val.2 → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (trial : ATETrial arms Y n Ω)
    (hconsistent : trial.quantumConsistency)
    (hrandomized : trial.randomizedAssignment)
    (hindep : trial.conditionallyIndependent)
    (g : ATEArm arms) (hsize : 2 ≤ size g)
    (gamma : Fin n → ATEArm arms)
    (hmass : 0 < trial.law.toMeasure.real (trial.allocEvent gamma))
    (hcard : (ATETrial.assigned gamma g).card = size g),
    let P : Measure Ω := trial.law.toMeasure
    let A : Set Ω := trial.allocEvent gamma
    let assigned : Finset (Fin n) := ATETrial.assigned gamma g
    let m : ℝ := (size g : ℝ)
    let p (i : Fin n) (y : Y g.val.2) : ℝ := P.real (trial.potentialEvent i g y)
    let mu (i : Fin n) : ℝ := ateWeightedMean (p i) (b g)
    let v (i : Fin n) : ℝ := ateWeightedVar (p i) (b g)
    let muS : ℝ := (∑ i ∈ assigned, mu i) / m
    (∫ ω, trial.sampleVar size b g ω ∂(P.restrict A)) =
      P.real A *
        ((∑ i ∈ assigned, (mu i - muS) ^ (2 : ℕ)) / (m - 1) +
          (∑ i ∈ assigned, v i) / m) := by
  /- @proof-region region.target-node.session.80208cd736226c83 begin -/
  classical
  intro S R _ _ Y _ arms n size b Ω _ trial hconsistent hrandomized hindep g hsize gamma hmass hcard
  intro P A assigned m p mu v muS
  have hm : (2 : ℝ) ≤ m := by
    change (2 : ℝ) ≤ (size g : ℝ)
    exact_mod_cast hsize
  have hm0 : m ≠ 0 := by linarith
  have hm1 : m - 1 ≠ 0 := by linarith
  have hcount : (assigned.card : ℝ) = m := by
    change ((ATETrial.assigned gamma g).card : ℝ) = (size g : ℝ)
    exact_mod_cast hcard
  unfold ATETrial.quantumConsistency at hconsistent
  unfold ATETrial.randomizedAssignment at hrandomized
  unfold ATETrial.conditionallyIndependent at hindep
  have hcm (i : Fin n) (y : Y (g.val.2)) (hi : gamma i = g) :
      trial.condProb {ω | trial.record ω i = ⟨g, y⟩} A = p i y := by
    have hc : trial.condProb {ω | trial.record ω i = ⟨g, y⟩} A =
        trial.condProb (trial.potentialEvent i g y) A := by
      revert y
      rw [← hi]
      exact hconsistent gamma hmass i
    rw [hc]
    unfold ATETrial.condProb
    change P.real (trial.potentialEvent i g y ∩ trial.allocEvent gamma) / P.real A = p i y
    rw [Set.inter_comm, hrandomized i g y gamma]
    change P.real A * p i y / P.real A = p i y
    have hA0 : P.real A ≠ 0 := ne_of_gt hmass
    field_simp
  have hsample (ω : Ω) (hω : ω ∈ A) : trial.sampleVar size b g ω =
      (∑ i ∈ assigned, (trial.score b ω i - (∑ j ∈ assigned, trial.score b ω j) / m)^2) /
        (m - 1) := by
    have ha : trial.alloc ω = gamma := hω
    unfold ATETrial.sampleVar ATETrial.armMean
    rw [ha]
  let T := (a : ATEArm arms) × Y a.val.2
  let e : Y g.val.2 → T := fun y => ⟨g, y⟩
  let B : T → ℝ := fun r => b r.1 r.2
  let Q := P.restrict A
  let c (i : Fin n) (t : T) := Q.real {ω : Ω | trial.record ω i = t} / P.real A
  letI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hmem (i : Fin n) (hi : i ∈ assigned) : gamma i = g := by
    simpa [assigned, ATETrial.assigned] using hi
  have hatom (i : Fin n) (t : T) : MeasurableSet {ω : Ω | trial.record ω i = t} := by
    letI : MeasurableSpace (Fin n → T) := ⊤
    have hr : Measurable (fun ω : Ω => fun j : Fin n => (trial.record ω j : T)) :=
      trial.measurableRecord
    exact (@MeasurableSpace.measurableSet_top (Fin n → T) {r | r i = t}).preimage hr
  have ha : MeasurableSet A := by
    have hAeq : A = ⋂ i : Fin n, ⋃ t : T, ⋃ (_ : t.1 = gamma i),
        {ω : Ω | trial.record ω i = t} := by
      ext ω
      change (trial.alloc ω = gamma) ↔ _
      simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · intro hh i
        exact ⟨trial.record ω i, congrFun hh i, rfl⟩
      · intro hh
        funext i
        obtain ⟨t, ht, heq⟩ := hh i
        exact (congrArg Sigma.fst heq).trans ht
    rw [hAeq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun t =>
      MeasurableSet.iUnion fun _ => hatom i t
  have hre (F : Set Ω) : Q.real F / P.real A = trial.condProb F A := by
    unfold Q Measure.real ATETrial.condProb
    rw [Measure.restrict_apply' ha]
    rfl
  have hfac (t : Fin n → T) : Q.real {ω : Ω | ∀ k, trial.record ω k = t k} / P.real A =
      ∏ k, c k (t k) := by
    simp only [c, hre]
    exact hindep gamma hmass t
  have him (i : Fin n) (hi : i ∈ assigned) (ω : Ω) (hω : ω ∈ A) :
      trial.record ω i ∈ Set.range e := by
    have haω : trial.alloc ω = gamma := hω
    have hiω : (trial.record ω i).1 = g := by
      change trial.alloc ω i = g
      rw [haω, hmem i hi]
    generalize trial.record ω i = r at hiω ⊢
    rcases r with ⟨a, y⟩
    change a = g at hiω
    subst a
    exact ⟨y, rfl⟩
  have he : Function.Injective e := by
    intro y z hyz
    exact heq_iff_eq.mp (Sigma.mk.inj_iff.mp hyz).2
  have hc (i : Fin n) (hi : i ∈ assigned) (y : Y g.val.2) : c i (e y) = p i y := by
    simp only [c, hre, e]
    exact hcm i y (hmem i hi)
  obtain ⟨hone, htwo⟩ := conditional_score_moments_50c17259 P A ha hmass assigned
    (fun i ω => trial.record ω i) B e he hatom hfac him
  let X : Fin n → Ω → ℝ := fun i ω => trial.score b ω i
  let a : ℝ := P.real A
  have huni (i : Fin n) (hi : i ∈ assigned) (f : ℝ → ℝ) :
      Integrable (fun ω => f (X i ω)) Q ∧
      (∫ ω, f (X i ω) ∂Q) = a * ∑ y, p i y * f (b g y) := by
    have hh := hone i hi f
    change Integrable (fun ω => f (X i ω)) Q ∧
      (∫ ω, f (X i ω) ∂Q) = a * ∑ y, c i (e y) * f (b g y) at hh
    simpa only [hc i hi] using hh
  have hbi (i j : Fin n) (hi : i ∈ assigned) (hj : j ∈ assigned) (hij : i ≠ j) :
      Integrable (fun ω => X i ω * X j ω) Q ∧
      (∫ ω, X i ω * X j ω ∂Q) = a * mu i * mu j := by
    have hh := htwo i j hi hj hij
    change Integrable (fun ω => X i ω * X j ω) Q ∧
      (∫ ω, X i ω * X j ω ∂Q) =
        a * ateWeightedMean (fun y => c i (e y)) (b g) *
          ateWeightedMean (fun y => c j (e y)) (b g) at hh
    have hpi : (fun y => c i (e y)) = p i := funext (hc i hi)
    have hpj : (fun y => c j (e y)) = p j := funext (hc j hj)
    rw [hpi, hpj] at hh
    exact hh
  have hp1 (i : Fin n) (hi : i ∈ assigned) : (∑ y, p i y) = 1 := by
    have ha0 : a ≠ 0 := ne_of_gt hmass
    have hh := (huni i hi (fun _ => 1)).2
    rw [integral_const] at hh
    have hQa : Q.real Set.univ = a := by
      unfold Q a Measure.real
      rw [Measure.restrict_apply_univ]
    simp only [hQa, smul_eq_mul, mul_one] at hh
    exact (mul_left_cancel₀ ha0 (show a * 1 = a * ∑ y, p i y by simpa only [mul_one] using hh)).symm
  have hv (i : Fin n) (hi : i ∈ assigned) :
      v i = (∑ y, p i y * (b g y)^2) - (mu i)^2 := by
    change ateWeightedVar (p i) (b g) = _
    unfold ateWeightedVar
    change (∑ y, (b g y - mu i)^2 * p i y) = _
    have hterm (y : Y g.val.2) : (b g y - mu i)^2 * p i y =
        p i y * (b g y)^2 - (b g y * p i y) * (2 * mu i) + p i y * (mu i)^2 := by
      ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1 i hi]
    change (∑ y, p i y * (b g y)^2) - mu i * (2 * mu i) + 1 * (mu i)^2 = _
    ring
  have hsq (i : Fin n) (hi : i ∈ assigned) :
      Integrable (fun ω => X i ω ^ 2) Q ∧
      (∫ ω, X i ω ^ 2 ∂Q) = a * ((mu i)^2 + v i) := by
    obtain ⟨hI, hE⟩ := huni i hi (fun x => x^2)
    refine ⟨hI, ?_⟩
    change (∫ ω, X i ω ^ 2 ∂Q) = a * ∑ y, p i y * (b g y)^2 at hE
    rw [hE, hv i hi]
    ring
  have hprod (i j : Fin n) (hi : i ∈ assigned) (hj : j ∈ assigned) :
      Integrable (fun ω => X i ω * X j ω) Q ∧
      (∫ ω, X i ω * X j ω ∂Q) = a * mu i * mu j + if i = j then a * v i else 0 := by
    by_cases hij : i = j
    · subst j
      simpa only [pow_two, if_pos rfl, mul_add, mul_assoc] using hsq i hi
    · simpa only [if_neg hij, add_zero] using hbi i j hi hj hij
  let L (x : Fin n → ℝ) : ℝ := ∑ i ∈ assigned, x i
  have hcenter (x : Fin n → ℝ) :
      (∑ i ∈ assigned, (x i - L x / m)^2) = L (fun i => (x i)^2) - (L x)^2 / m := by
    let t := L x / m
    change (∑ i ∈ assigned, (x i - t)^2) = L (fun i => (x i)^2) - (L x)^2 / m
    have hex (i : Fin n) : (x i - t)^2 = (x i)^2 - x i * (2 * t) + t^2 := by ring
    simp only [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul, hcount]
    change L (fun i => (x i)^2) - L x * (2 * t) + m * t^2 = _
    dsimp only [t]
    field_simp
    <;> ring
  have hdouble (x : Fin n → ℝ) :
      (L x)^2 = ∑ i ∈ assigned, ∑ j ∈ assigned, x i * x j := by
    unfold L
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
  have hI1 : Integrable (fun ω => L (fun i => X i ω ^ 2)) Q :=
    integrable_finset_sum assigned (fun i hi => (hsq i hi).1)
  have hI2 : Integrable (fun ω => (L (fun i => X i ω))^2) Q := by
    simp only [hdouble]
    exact integrable_finset_sum assigned (fun i hi =>
      integrable_finset_sum assigned (fun j hj => (hprod i j hi hj).1))
  have hE1 : (∫ ω, L (fun i => X i ω ^ 2) ∂Q) =
      a * (L (fun i => (mu i)^2) + L v) := by
    change (∫ ω, ∑ i ∈ assigned, X i ω ^ 2 ∂Q) = _
    rw [integral_finset_sum assigned (fun i hi => (hsq i hi).1)]
    calc
      _ = ∑ i ∈ assigned, a * ((mu i)^2 + v i) := by
        exact Finset.sum_congr rfl (fun i hi => (hsq i hi).2)
      _ = _ := by simp only [L, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hE2 : (∫ ω, (L (fun i => X i ω))^2 ∂Q) = a * ((L mu)^2 + L v) := by
    simp only [hdouble]
    rw [integral_finset_sum assigned (fun i hi =>
      integrable_finset_sum assigned (fun j hj => (hprod i j hi hj).1))]
    calc
      _ = ∑ i ∈ assigned, ∑ j ∈ assigned,
          (a * mu i * mu j + if i = j then a * v i else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [integral_finset_sum assigned (fun j hj => (hprod i j hi hj).1)]
        exact Finset.sum_congr rfl (fun j hj => (hprod i j hi hj).2)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq]
        have hdiag : (∑ i ∈ assigned, if i ∈ assigned then a * v i else 0) = a * L v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i hi => if_pos hi)
        rw [hdiag, mul_add]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hpoint (ω : Ω) (hω : ω ∈ A) : trial.sampleVar size b g ω =
      (m - 1)⁻¹ * (L (fun i => X i ω ^ 2) - m⁻¹ * (L (fun i => X i ω))^2) := by
    rw [hsample ω hω]
    change (∑ i ∈ assigned, (X i ω - L (fun j => X j ω) / m)^2) / (m - 1) = _
    rw [hcenter]
    ring
  change (∫ ω, trial.sampleVar size b g ω ∂Q) = _
  calc
    _ = ∫ ω, (m - 1)⁻¹ * (L (fun i => X i ω ^ 2) - m⁻¹ * (L (fun i => X i ω))^2) ∂Q := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := P) ha] with ω hω
      exact hpoint ω hω
    _ = (m - 1)⁻¹ * (a * (L (fun i => (mu i)^2) + L v) - m⁻¹ * (a * ((L mu)^2 + L v))) := by
      rw [integral_const_mul, integral_sub hI1 (hI2.const_mul m⁻¹), integral_const_mul, hE1, hE2]
    _ = _ := by
      change _ = a * ((∑ i ∈ assigned, (mu i - L mu / m)^2) / (m - 1) + L v / m)
      rw [hcenter]
      field_simp
      <;> ring
  /- @proof-region region.target-node.session.80208cd736226c83 end -/

end

end Statlib.Imported

