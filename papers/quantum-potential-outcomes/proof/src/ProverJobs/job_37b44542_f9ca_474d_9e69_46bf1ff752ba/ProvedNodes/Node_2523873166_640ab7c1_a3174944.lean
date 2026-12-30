import Lean
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Vocabulary
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Base

namespace PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ATETrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ATETrial))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported.ATETrial

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem ate_conditional_score_law_640ab7c1 : ∀ {S R Ω : Type*} [MeasurableSpace Ω]
    {arms : Finset (S × R)} {Y : R → Type*} [∀ r : R, Fintype (Y r)]
    {n : ℕ} (E : ATETrial arms Y n Ω)
    (hrandomized : E.randomizedAssignment)
    (hconsistent : E.quantumConsistency)
    (hindep : E.conditionallyIndependent)
    (b : (g : ATEArm arms) → Y g.val.2 → ℝ),
    let P := E.law.toMeasure
    let p := fun (i : Fin n) (g : ATEArm arms) (y : Y g.val.2) =>
      P (E.potentialEvent i g y)
    ∀ γ : Fin n → ATEArm arms,
      let H := E.allocEvent γ
      0 < P H →
        Measure.map (E.score b) ((P H)⁻¹ • P.restrict H) =
          ∑ y : ((i : Fin n) → Y (γ i).val.2),
            (∏ i : Fin n, p i (γ i) (y i)) •
              Measure.dirac (fun i : Fin n => b (γ i) (y i)) := by
  /- @proof-region region.target-node.session.ebd0b3030908137f begin -/
  classical
  intro S R Ω mΩ arms Y fY n E hrandomized hconsistent hindep b P p γ H hH
  letI : IsFiniteMeasure P := inferInstanceAs (IsFiniteMeasure E.law.toMeasure)
  have hHr : 0 < P.real H :=
    ENNReal.toReal_pos (ne_of_gt hH) (measure_ne_top P H)
  let T := (i : Fin n) → Y (γ i).val.2
  let Rec := Fin n → (Σ g : ATEArm arms, Y g.val.2)
  let tag : T → Rec := fun y i => ⟨γ i, y i⟩
  let C : T → Set Ω := fun y => {ω | ∀ i, E.record ω i = tag y i}
  let v : T → Fin n → ℝ := fun y i => b (γ i) (y i)
  let w : T → ENNReal := fun y => ∏ i : Fin n, p i (γ i) (y i)
  have hunit (i : Fin n) (y : Y (γ i).val.2) :
      E.condProb {ω | E.record ω i = ⟨γ i, y⟩} H = (p i (γ i) y).toReal := by
    rw [hconsistent γ hHr i y, ATETrial.condProb,
      Set.inter_comm (E.potentialEvent i (γ i) y), hrandomized i (γ i) y γ]
    change P.real H * (p i (γ i) y).toReal / P.real H = _
    field_simp [ne_of_gt hHr]
  have hmass (y : T) : (P H)⁻¹ * P (C y ∩ H) = w y := by
    have hjoint := hindep γ hHr (tag y)
    change E.condProb (C y) H = ∏ i : Fin n,
      E.condProb {ω | E.record ω i = ⟨γ i, y i⟩} H at hjoint
    simp only [hunit] at hjoint
    have hleft : (P H)⁻¹ * P (C y ∩ H) ≠ ⊤ := by
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ne_of_gt hH)) (measure_ne_top P _)
    have hright : w y ≠ ⊤ := by
      exact ENNReal.prod_ne_top (fun i _ => measure_ne_top P (E.potentialEvent i (γ i) (y i)))
    apply (ENNReal.toReal_eq_toReal hleft hright).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
    change (P.real H)⁻¹ * P.real (C y ∩ H) = (w y).toReal
    rw [show (P.real H)⁻¹ * P.real (C y ∩ H) = E.condProb (C y) H by
      unfold ATETrial.condProb
      change (P.real H)⁻¹ * P.real (C y ∩ H) = P.real (C y ∩ H) / P.real H
      rw [div_eq_mul_inv, mul_comm]]
    exact hjoint.trans ENNReal.toReal_prod.symm
  have hrec : @Measurable Ω Rec mΩ ⊤ E.record := E.measurableRecord
  have hscore : Measurable (E.score b) := by
    let sc : Rec → Fin n → ℝ := fun r i => b (r i).1 (r i).2
    have hsc : @Measurable Rec (Fin n → ℝ) ⊤ _ sc :=
      fun _ _ => MeasurableSpace.measurableSet_top
    exact hsc.comp hrec
  have hC (y : T) : MeasurableSet (C y) := by
    have heq : C y = E.record ⁻¹' {tag y} := by
      ext ω
      change (∀ i, E.record ω i = tag y i) ↔ E.record ω = tag y
      exact ⟨funext, fun h i => congrFun h i⟩
    rw [heq]
    exact hrec MeasurableSpace.measurableSet_top
  have hCH (y : T) : C y ⊆ H := by
    intro ω hω
    change E.alloc ω = γ
    funext i
    exact congrArg Sigma.fst (hω i)
  have hv (y : T) (ω : Ω) (hω : ω ∈ C y) : E.score b ω = v y := by
    funext i
    exact congrArg (fun a : Σ g : ATEArm arms, Y g.val.2 => b a.1 a.2) (hω i)
  have hcover (ω : Ω) (hω : ω ∈ H) : ∃ y : T, ω ∈ C y := by
    have hi (i : Fin n) : ∃ z : Y (γ i).val.2, E.record ω i = ⟨γ i, z⟩ := by
      have ha : (E.record ω i).1 = γ i := congrFun hω i
      generalize E.record ω i = r at ha ⊢
      obtain ⟨g, z⟩ := r
      change g = γ i at ha
      subst g
      exact ⟨z, rfl⟩
    exact ⟨fun i => (hi i).choose, fun i => (hi i).choose_spec⟩
  have hdis : Pairwise (Function.onFun Disjoint C) := by
    intro y z hyz
    apply Set.disjoint_left.mpr
    intro ω hy hz
    apply hyz
    funext i
    have hi := (hy i).symm.trans (hz i)
    change (⟨γ i, y i⟩ : Σ g : ATEArm arms, Y g.val.2) = ⟨γ i, z i⟩ at hi
    simpa using (Sigma.mk.inj_iff.mp hi).2
  letI : Fintype T := inferInstanceAs (Fintype ((i : Fin n) → Y (γ i).val.2))
  apply Measure.ext
  intro s hs
  let D : T → Set Ω := fun y => if v y ∈ s then C y else ∅
  have hDsub (y : T) : D y ⊆ C y := by
    by_cases hy : v y ∈ s <;> simp [D, hy]
  have hD (y : T) : MeasurableSet (D y) := by
    by_cases hy : v y ∈ s <;> simp [D, hy, hC]
  have hDdis : Pairwise (Function.onFun Disjoint D) := by
    intro y z hyz
    exact (hdis hyz).mono (hDsub y) (hDsub z)
  have hpre : E.score b ⁻¹' s ∩ H = ⋃ y : T, D y := by
    ext ω
    constructor
    · intro hω
      obtain ⟨y, hy⟩ := hcover ω hω.2
      have hvs : v y ∈ s := hv y ω hy ▸ hω.1
      exact Set.mem_iUnion.mpr ⟨y, by simpa [D, hvs] using hy⟩
    · intro hω
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hω
      have hcy := hDsub y hy
      have hvs : v y ∈ s := by
        by_contra hn
        simpa [D, hn] using hy
      exact ⟨show E.score b ω ∈ s by rw [hv y ω hcy]; exact hvs, hCH y hcy⟩
  let Q : Measure Ω := (P H)⁻¹ • P.restrict H
  have hQmass (y : T) : Q (C y) = w y := by
    change ((P H)⁻¹ • P.restrict H) (C y) = w y
    rw [Measure.smul_apply, Measure.restrict_apply (hC y)]
    exact hmass y
  have hQpre : Q (E.score b ⁻¹' s) = Q (⋃ y : T, D y) := by
    change ((P H)⁻¹ • P.restrict H) (E.score b ⁻¹' s) = _
    rw [Measure.smul_apply, Measure.restrict_apply (hscore hs), hpre]
    symm
    change ((P H)⁻¹ • P.restrict H) (⋃ y : T, D y) = _
    rw [Measure.smul_apply, Measure.restrict_apply]
    · congr 2
      rw [← hpre]
      ext ω
      simp [and_assoc]
    · rw [← hpre]
      exact (hscore hs).inter (by
        change MeasurableSet (E.record ⁻¹' {r : Rec | (fun i => (r i).1) = γ})
        exact hrec MeasurableSpace.measurableSet_top)
  change (Measure.map (E.score b) Q) s = (∑ y : T, w y • Measure.dirac (v y)) s
  rw [Measure.map_apply hscore hs, hQpre, measure_iUnion hDdis hD, tsum_fintype,
    Measure.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro y _
  rw [Measure.smul_apply (w y) (Measure.dirac (v y)) s, Measure.dirac_apply]
  by_cases hy : v y ∈ s
  · simpa [D, hy] using hQmass y
  · simp [D, hy]
  /- @proof-region region.target-node.session.ebd0b3030908137f end -/

end

end Statlib.Imported

