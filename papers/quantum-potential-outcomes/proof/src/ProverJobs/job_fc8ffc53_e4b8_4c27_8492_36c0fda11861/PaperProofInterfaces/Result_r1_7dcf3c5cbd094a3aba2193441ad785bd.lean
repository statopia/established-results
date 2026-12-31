import Lean
import ProverJobs.job_paper_a86c91bf9e9545858ac01f1b80db5a74.ExternalNodes.Node_bfc6b15ca11e47ea84db
import ProverJobs.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Vocabulary
import ProverJobs.job_paper_a86c91bf9e9545858ac01f1b80db5a74.ProvedNodes
import ProverJobs.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Base

namespace PaperProofTasks.job_paper_a86c91bf9e9545858ac01f1b80db5a74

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
open _root_.PaperProofTasks.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Statlib.Imported.QuantumATE

theorem paper_a86c91bf9e9545858ac01f1b80db5a74
    {n d : ℕ} {S R A : Type*} [Fintype S] [Fintype R] [Fintype A]
    (O : R → Type*) [∀ r : R, Fintype (O r)] (arm : A ↪ S × R)
    (n_ge_two : 2 ≤ n) (size : A → ℕ)
    (size_pos : ∀ g : A, 0 < size g) (size_total : (∑ g : A, size g) = n)
    (rho : Fin n → S → Density d) (M : ∀ r : R, POVM d (O r))
    (b : (g : A) → O (arm g).2 → ℝ)
    (assignment : FiniteLaw (Allocation n size))
    (complete : ∀ gamma : Allocation n size,
      assignment.mass gamma = 1 / (Fintype.card (Allocation n size) : ℝ))
    (measurements : (gamma : Allocation n size) → FiniteLaw (Observed arm O gamma))
    
    (potentialGiven : Allocation n size → Fin n → (g : A) → FiniteLaw (O (arm g).2))
    (consistency : ∀ gamma : Allocation n size, 0 < assignment.mass gamma →
      ∀ (i : Fin n) (y : O (arm (gamma.val i)).2),
        observedMarginal (measurements gamma) i y = (potentialGiven gamma i (gamma.val i)).mass y)
    (randomization : ∀ gamma : Allocation n size, 0 < assignment.mass gamma →
      ∀ (i : Fin n) (g : A) (y : O (arm g).2),
        (potentialGiven gamma i g).mass y = born rho M i (arm g).1 (arm g).2 y)
    (unit_independence : ∀ gamma : Allocation n size, 0 < assignment.mass gamma →
      ∀ z : Observed arm O gamma,
        (measurements gamma).mass z = ∏ i : Fin n, observedMarginal (measurements gamma) i (z i)) :
    let mu : Fin n → A → ℝ := weightedMean rho M b
    let S_mu_sq : A → ℝ := fun g => populationVariance (fun i : Fin n => mu i g)
    let v_bar : A → ℝ := fun g => populationMean (fun i : Fin n => weightedVariance rho M b i g)
    (∀ g : A, 2 ≤ size g →
      jointMean assignment measurements (sampleVariance b g) = S_mu_sq g + v_bar g) ∧
    (∀ c : A → ℝ, (∀ g : A, c g ≠ 0 → 2 ≤ size g) →
      let S_tau_sq : ℝ := populationVariance (fun i : Fin n => ∑ g : A, c g * mu i g)
      jointMean assignment measurements (neymanContrastVariance b c) -
        jointVariance assignment measurements (contrastEstimate b c) = S_tau_sq / (n : ℝ) ∧
      0 ≤ S_tau_sq / (n : ℝ))
:= by
  /- @proof-region region.root.53c8e5452a1c begin -/
  classical
  intro mu S_mu_sq v_bar
  have mass_pos (gamma : Allocation n size) : 0 < assignment.mass gamma := by
    rw [complete gamma]
    letI : Nonempty (Allocation n size) := ⟨gamma⟩
    positivity
  have hArm (g : A) (hg : 2 ≤ size g) :
      jointMean assignment measurements (sampleVariance b g) = S_mu_sq g + v_bar g := by
    let units (gamma : Allocation n size) := assignedUnits gamma.val g
    let k : ℝ := size g
    let x : Fin n → ℝ := fun i => mu i g
    let w : Fin n → ℝ := fun i => weightedVariance rho M b i g
    let m (gamma : Allocation n size) := (∑ i ∈ units gamma, x i) / k
    have hCond (gamma : Allocation n size) :
        (∑ z : Observed arm O gamma, (measurements gamma).mass z * sampleVariance b g gamma z) =
          (∑ i ∈ units gamma, (x i - m gamma) ^ (2 : ℕ)) / (k - 1) +
            (∑ i ∈ units gamma, w i) / k :=
      conditional_arm_sample_variance_d3d90738 O arm size gamma rho M b (measurements gamma)
        (fun i y => (consistency gamma (mass_pos gamma) i y).trans
          (randomization gamma (mass_pos gamma) i (gamma.val i) y))
        (unit_independence gamma (mass_pos gamma)) g hg
    calc
      jointMean assignment measurements (sampleVariance b g) =
          ∑ gamma : Allocation n size, assignment.mass gamma *
            ((∑ i ∈ units gamma, (x i - m gamma) ^ (2 : ℕ)) / (k - 1) +
              (∑ i ∈ units gamma, w i) / k) := by
        unfold jointMean
        exact Finset.sum_congr rfl (fun gamma _ => congrArg (assignment.mass gamma * ·) (hCond gamma))
      _ = S_mu_sq g + v_bar g :=
        average_arm_variance_components_b6d91ac0 n_ge_two size assignment complete g hg x w
  refine ⟨hArm, ?_⟩
  intro c hc S_tau_sq
  let a (g : A) : ℝ := (c g) ^ 2 / (size g : ℝ)
  have pointwise (gamma : Allocation n size) (z : Observed arm O gamma) :
      neymanContrastVariance b c gamma z = ∑ g : A, a g * sampleVariance b g gamma z := by
    unfold neymanContrastVariance
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : c g = 0
    · simp [h, a]
    · simp only [h, ne_eq, not_false_eq_true, if_true, a]
      ring
  have lin (gamma : Allocation n size) :
      (∑ z : Observed arm O gamma, (measurements gamma).mass z * ∑ g : A, a g * sampleVariance b g gamma z) =
        ∑ g : A, a g * ∑ z : Observed arm O gamma, (measurements gamma).mass z * sampleVariance b g gamma z := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hN : jointMean assignment measurements (neymanContrastVariance b c) =
      ∑ g : A, a g * (S_mu_sq g + v_bar g) := by
    let f (g : A) (gamma : Allocation n size) :=
      ∑ z : Observed arm O gamma, (measurements gamma).mass z * sampleVariance b g gamma z
    calc
      _ = ∑ gamma : Allocation n size, assignment.mass gamma * ∑ g : A, a g * f g gamma := by
        unfold jointMean
        simp only [pointwise, lin, f]
      _ = ∑ g : A, a g * ∑ gamma : Allocation n size, assignment.mass gamma * f g gamma := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro g _
        apply Finset.sum_congr rfl
        intro gamma _
        ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro g _
        by_cases h : c g = 0
        · simp [a, h]
        · exact congrArg (a g * ·) (hArm g (hc g h))
  have hExact : jointVariance assignment measurements (contrastEstimate b c) =
      (∑ g : A, a g * (S_mu_sq g + v_bar g)) - S_tau_sq / (n : ℝ) := by
    exact open PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404.Statlib.Imported.ExactFinitePopulationVariance
      renaming Density → EDensity, POVM → EPOVM, FiniteLaw → ELaw, Allocation → EAlloc, Observed → EObs in by
      let rho' (i : Fin n) (s : S) : EDensity d :=
        ⟨(rho i s).mat, (rho i s).positive, (rho i s).trace_one⟩
      let M' (r : R) : EPOVM d (O r) := ⟨(M r).element, (M r).positive, (M r).sum_one⟩
      let assign' : ELaw (EAlloc n size) := ⟨assignment.mass, assignment.nonneg, assignment.total⟩
      let meas' (gamma : EAlloc n size) : ELaw (EObs arm O gamma) :=
        ⟨(measurements gamma).mass, (measurements gamma).nonneg, (measurements gamma).total⟩
      let pot' (gamma : EAlloc n size) (i : Fin n) (g : A) : ELaw (O (arm g).2) :=
        ⟨(potentialGiven gamma i g).mass, (potentialGiven gamma i g).nonneg, (potentialGiven gamma i g).total⟩
      exact (PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404.Statlib.Imported.paper_f30625881c024928a08967f7f974f404
        O arm n_ge_two size size_pos size_total rho' M' b assign' complete meas' pot'
        (fun gamma => consistency gamma (mass_pos gamma))
        (fun gamma => randomization gamma (mass_pos gamma))
        (fun gamma => unit_independence gamma (mass_pos gamma))).1 c
  constructor
  · rw [hN, hExact]
    ring
  · have hn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n_ge_two
    have hn1 : 0 ≤ (n : ℝ) - 1 := by linarith
    have hn0 : 0 ≤ (n : ℝ) := by linarith
    dsimp [S_tau_sq, populationVariance]
    exact div_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hn1) hn0
  /- @proof-region region.root.53c8e5452a1c end -/

end
end Statlib.Imported

