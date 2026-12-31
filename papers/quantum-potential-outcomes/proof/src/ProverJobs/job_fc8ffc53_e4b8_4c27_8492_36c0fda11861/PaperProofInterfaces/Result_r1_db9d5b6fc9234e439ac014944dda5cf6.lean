import Lean
import ProverJobs.job_paper_05ea1362cdbd42718ac73b0f540aa8e0.Vocabulary
import ProverJobs.job_paper_05ea1362cdbd42718ac73b0f540aa8e0.ProvedNodes
import ProverJobs.job_paper_05ea1362cdbd42718ac73b0f540aa8e0.Base

namespace PaperProofTasks.job_paper_05ea1362cdbd42718ac73b0f540aa8e0

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumATE then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumATE))
open _root_.PaperProofTasks.job_paper_05ea1362cdbd42718ac73b0f540aa8e0.Statlib.Imported.QuantumATE

theorem paper_05ea1362cdbd42718ac73b0f540aa8e0
    {n d : ℕ} (n_ge_two : 2 ≤ n) {S R A : Type*} [Fintype S] [Fintype R] [Fintype A]
    (O : R → Type*) [∀ r : R, Fintype (O r)]
    (arm : A ↪ S × R) (size : A → ℕ) (size_pos : ∀ g : A, 0 < size g)
    (size_total : (∑ g : A, size g) = n)
    (rho : Fin n → S → Density d) (M : ∀ r : R, POVM d (O r))
    (b : (g : A) → O (arm g).2 → ℝ)
    (assignment : FiniteLaw (Allocation n size))
    (complete : ∀ gamma : Allocation n size,
      assignment.mass gamma = 1 / (Fintype.card (Allocation n size) : ℝ))
    (measurements : (gamma : Allocation n size) → FiniteLaw (Observed arm O gamma))
    (potentialGiven : Allocation n size → Fin n → (g : A) → FiniteLaw (O (arm g).2))
    
    (consistency : ∀ (gamma : Allocation n size) (i : Fin n) (y : O (arm (gamma.val i)).2),
      observedMarginal (measurements gamma) i y = (potentialGiven gamma i (gamma.val i)).mass y)
    (randomization : ∀ (gamma : Allocation n size) (i : Fin n) (g : A) (y : O (arm g).2),
      (potentialGiven gamma i g).mass y = born rho M i (arm g).1 (arm g).2 y)
    (c : A → ℝ) :
    let theta : A → ℝ := fun g => populationMean (fun i => weightedMean rho M b i g)
    let hat_theta : (gamma : Allocation n size) → Observed arm O gamma → A → ℝ :=
      observedArmMean b
    let tau : ℝ := ∑ g : A, c g * theta g
    let hat_tau : (gamma : Allocation n size) → Observed arm O gamma → ℝ :=
      fun gamma z => ∑ g : A, c g * hat_theta gamma z g
    (∀ g : A, jointMean assignment measurements (fun gamma z => hat_theta gamma z g) = theta g) ∧
      jointMean assignment measurements hat_tau = tau
:= by
  /- @proof-region region.root.1a54c8889218 begin -/
  classical
  let mu (i : Fin n) (g : A) : ℝ := weightedMean rho M b i g
  have hscore (gamma : Allocation n size) (i : Fin n) :
      (∑ z : Observed arm O gamma, (measurements gamma).mass z * b (gamma.val i) (z i)) =
        mu i (gamma.val i) := by
    calc
      _ = ∑ y : O (arm (gamma.val i)).2,
          ∑ z ∈ Finset.univ.filter (fun z : Observed arm O gamma => z i = y),
            (measurements gamma).mass z * b (gamma.val i) (z i) :=
        (Finset.sum_fiberwise Finset.univ (fun z : Observed arm O gamma => z i) _).symm
      _ = ∑ y : O (arm (gamma.val i)).2,
          observedMarginal (measurements gamma) i y * b (gamma.val i) y := by
        apply Finset.sum_congr rfl
        intro y _
        unfold observedMarginal
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro z hz
        rw [(Finset.mem_filter.mp hz).2]
      _ = _ := by
        change _ = ∑ y : O (arm (gamma.val i)).2,
          born rho M i (arm (gamma.val i)).1 (arm (gamma.val i)).2 y * b (gamma.val i) y
        simp only [consistency, randomization]
  have hcond (gamma : Allocation n size) (g : A) :
      (∑ z : Observed arm O gamma, (measurements gamma).mass z * observedArmMean b gamma z g) =
        (∑ i ∈ assignedUnits gamma.val g, mu i g) / (size g : ℝ) := by
    calc
      _ = (∑ z : Observed arm O gamma, ∑ i ∈ assignedUnits gamma.val g,
          (measurements gamma).mass z * b (gamma.val i) (z i)) / (size g : ℝ) := by
        simp only [observedArmMean, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hei : gamma.val i = g := (Finset.mem_filter.mp hi).2
        rw [hscore]
        exact congrArg (mu i) hei
  have hfilter (gamma : Allocation n size) (g : A) :
      (∑ i ∈ assignedUnits gamma.val g, mu i g) =
        ∑ i : Fin n, (if gamma.val i = g then (1 : ℝ) else 0) * mu i g := by
    unfold assignedUnits
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : gamma.val i = g <;> simp [h]
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) n_ge_two
  have harm (g : A) :
      jointMean assignment measurements (fun gamma z => observedArmMean b gamma z g) =
        populationMean (fun i => mu i g) := by
    calc
      _ = (∑ gamma : Allocation n size, ∑ i : Fin n,
          assignment.mass gamma * ((if gamma.val i = g then (1 : ℝ) else 0) * mu i g)) /
            (size g : ℝ) := by
        simp only [jointMean, hcond, ← mul_div_assoc, ← Finset.sum_div, hfilter, Finset.mul_sum]
      _ = (∑ i : Fin n, ((size g : ℝ) / (n : ℝ)) * mu i g) / (size g : ℝ) := by
        rw [Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        simp only [← mul_assoc, ← Finset.sum_mul]
        rw [complete_randomization_inclusion_c04fb5ca hn size assignment complete g i]
      _ = _ := by
        rw [← Finset.mul_sum]
        unfold populationMean
        have hs : (size g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (size_pos g))
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        field_simp
  refine ⟨harm, ?_⟩
  change jointMean assignment measurements (fun gamma z => ∑ g : A, c g * observedArmMean b gamma z g) =
    ∑ g : A, c g * populationMean (fun i => mu i g)
  have hcontrast (gamma : Allocation n size) :
      (∑ z : Observed arm O gamma, (measurements gamma).mass z *
        ∑ g : A, c g * observedArmMean b gamma z g) =
      ∑ g : A, c g * ∑ z : Observed arm O gamma,
        (measurements gamma).mass z * observedArmMean b gamma z g := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro z _
    ring
  calc
    _ = ∑ g : A, c g * jointMean assignment measurements (fun gamma z => observedArmMean b gamma z g) := by
      simp only [jointMean, hcontrast]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro gamma _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by simp only [harm]
  /- @proof-region region.root.1a54c8889218 end -/

end
end Statlib.Imported

