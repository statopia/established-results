import Lean
import ProverJobs.job_fc8ffc53_e4b8_4c27_8492_36c0fda11861.ExternalNodes.Node_58355e9055cb404da0aa
import ProverJobs.job_fc8ffc53_e4b8_4c27_8492_36c0fda11861.ExternalNodes.Node_f05c2795ba974d72a4d4
import ProverJobs.job_fc8ffc53_e4b8_4c27_8492_36c0fda11861.ExternalNodes.Node_fabe307d7f3646dcbecb
import ProverJobs.job_fc8ffc53_e4b8_4c27_8492_36c0fda11861.Vocabulary
import ProverJobs.job_fc8ffc53_e4b8_4c27_8492_36c0fda11861.ProvedNodes
import ProverJobs.job_fc8ffc53_e4b8_4c27_8492_36c0fda11861.Base

namespace PaperProofTasks.job_fc8ffc53_e4b8_4c27_8492_36c0fda11861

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
open _root_.PaperProofTasks.job_fc8ffc53_e4b8_4c27_8492_36c0fda11861.Statlib.Imported.QuantumATE

theorem Unbiased_estimation_and_exact_variance_of_the_ATE
    {n d : ℕ} {S R A : Type*} [Fintype S] [Fintype R] [Fintype A]
    (O : R → Type*) [∀ r : R, Fintype (O r)]
    (arm : A ↪ S × R) (s s' : S) (distinct : s ≠ s')
    (available_s : (treatmentArms arm s).Nonempty)
    (available_s' : (treatmentArms arm s').Nonempty)
    (size : A → ℕ) (size_pos : ∀ g : A, 0 < size g) (size_total : (∑ g : A, size g) = n)
    (rho : Fin n → S → Density d) (M : ∀ r : R, POVM d (O r))
    (F : Operator d) (F_hermitian : F.IsHermitian)
    (b : (g : A) → O (arm g).2 → ℝ)
    (representation : ∀ a : S, a = s ∨ a = s' →
      F = ∑ g ∈ treatmentArms arm a, ∑ y : O (arm g).2, b g y • (M (arm g).2).element y)
    (assignment : FiniteLaw (Allocation n size))
    (complete : ∀ gamma : Allocation n size,
      assignment.mass gamma = 1 / (Fintype.card (Allocation n size) : ℝ))
    (measurements : (gamma : Allocation n size) → FiniteLaw (Observed arm O gamma))
    
    (potentialGiven : Allocation n size → Fin n → (g : A) → FiniteLaw (O (arm g).2))
    (consistency : ∀ (gamma : Allocation n size) (i : Fin n) (y : O (arm (gamma.val i)).2),
      observedMarginal (measurements gamma) i y = (potentialGiven gamma i (gamma.val i)).mass y)
    (randomization : ∀ (gamma : Allocation n size) (i : Fin n) (g : A) (y : O (arm g).2),
      (potentialGiven gamma i g).mass y = born rho M i (arm g).1 (arm g).2 y) :
    let estimate := observedATE (size := size) b s s'
    let S_mu_sq := fun g : A => populationVariance (fun i : Fin n => weightedMean rho M b i g)
    let v_bar := fun g : A => populationMean (fun i : Fin n => weightedVariance rho M b i g)
    let S_tau_sq := populationVariance (unitEffect rho F s s')
    jointMean assignment measurements estimate = targetATE rho F s s' ∧
      ((∀ (gamma : Allocation n size) (z : Observed arm O gamma),
          (measurements gamma).mass z = ∏ i : Fin n, observedMarginal (measurements gamma) i (z i)) →
        (jointVariance assignment measurements estimate =
          (∑ g ∈ comparisonArms arm s s', (S_mu_sq g + v_bar g) / (size g : ℝ)) - S_tau_sq / (n : ℝ)) ∧
        (∀ g : A, g ∈ comparisonArms arm s s' → 2 ≤ size g →
          jointMean assignment measurements (sampleVariance b g) = S_mu_sq g + v_bar g) ∧
        ((∀ g : A, g ∈ comparisonArms arm s s' → 2 ≤ size g) →
          jointMean assignment measurements (neymanVariance b s s') -
            jointVariance assignment measurements estimate = S_tau_sq / (n : ℝ) ∧
          0 ≤ S_tau_sq / (n : ℝ)))
:= by
  /- @proof-region region.root.976b742605e7 begin -/
  classical
  intro estimate S_mu_sq v_bar S_tau_sq
  have memT (a : S) (g : A) : g ∈ treatmentArms arm a ↔ (arm g).1 = a := by
    simp [treatmentArms]
  have disj : Disjoint (treatmentArms arm s) (treatmentArms arm s') := by
    rw [Finset.disjoint_left]
    intro g h h'
    exact distinct (((memT s g).mp h).symm.trans ((memT s' g).mp h'))
  have hn : 2 ≤ n := by
    obtain ⟨g, hg⟩ := available_s
    obtain ⟨k, hk⟩ := available_s'
    have hne : g ≠ k := by
      intro h
      subst k
      exact (Finset.disjoint_left.mp disj) hg hk
    have hle : (∑ j ∈ ({g, k} : Finset A), size j) ≤ ∑ j, size j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    simp [hne] at hle
    have hgpos := size_pos g
    have hkpos := size_pos k
    omega
  let c : A → ℝ := fun g => if g ∈ treatmentArms arm s then 1 else if g ∈ treatmentArms arm s' then -1 else 0
  have split (x : A → ℝ) : (∑ g, c g * x g) =
      (∑ g ∈ treatmentArms arm s, x g) - ∑ g ∈ treatmentArms arm s', x g := by
    have hc (g : A) : c g * x g = (if g ∈ treatmentArms arm s then x g else 0) -
        (if g ∈ treatmentArms arm s' then x g else 0) := by
      by_cases hs : g ∈ treatmentArms arm s
      · have ht := Finset.disjoint_left.mp disj hs
        simp [c, hs, ht]
      · by_cases ht : g ∈ treatmentArms arm s' <;> simp [c, hs, ht]
    simp only [hc, Finset.sum_sub_distrib]
    simp [treatmentArms, Finset.sum_filter]
  have hEst : (fun (gamma : Allocation n size) (z : Observed arm O gamma) =>
      ∑ g, c g * observedArmMean b gamma z g) = estimate := by
    funext gamma z
    exact split (observedArmMean b gamma z)
  have hTrace (i : Fin n) (a : S) (ha : a = s ∨ a = s') :
      (∑ g ∈ treatmentArms arm a, weightedMean rho M b i g) =
        (F * (rho i a).mat).trace.re := by
    rw [representation a ha]
    simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [weightedMean]
    apply Finset.sum_congr rfl
    intro y _
    rw [born, (memT a g).mp hg]
    simp [mul_comm]
  have hUnit : (fun i : Fin n => ∑ g, c g * weightedMean rho M b i g) =
      unitEffect rho F s s' := by
    funext i
    rw [split (weightedMean rho M b i), hTrace i s (Or.inl rfl), hTrace i s' (Or.inr rfl)]
    simp [unitEffect, mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hTarget : populationMean (unitEffect rho F s s') = targetATE rho F s s' := by
    simp only [populationMean, unitEffect, targetATE, averageState, mul_sub, Matrix.trace_sub,
      Complex.sub_re, Finset.sum_sub_distrib, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_sum,
      Matrix.trace_smul]
    simp <;> ring
  have hAvg : (∑ g, c g * populationMean (fun i => weightedMean rho M b i g)) =
      targetATE rho F s s' := by
    rw [← hTarget, ← hUnit]
    simp only [populationMean, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hUnbiased := PaperProofTasks.job_paper_05ea1362cdbd42718ac73b0f540aa8e0.Statlib.Imported.paper_05ea1362cdbd42718ac73b0f540aa8e0
    hn O arm size size_pos size_total
    (fun i a => ⟨(rho i a).mat, (rho i a).positive, (rho i a).trace_one⟩)
    (fun r => ⟨(M r).element, (M r).positive, (M r).sum_one⟩) b
    ⟨assignment.mass, assignment.nonneg, assignment.total⟩ complete
    (fun gamma => ⟨(measurements gamma).mass, (measurements gamma).nonneg, (measurements gamma).total⟩)
    (fun gamma i g => ⟨(potentialGiven gamma i g).mass, (potentialGiven gamma i g).nonneg, (potentialGiven gamma i g).total⟩)
    consistency randomization c
  constructor
  · calc
      jointMean assignment measurements estimate =
          jointMean assignment measurements (fun gamma z => ∑ g, c g * observedArmMean b gamma z g) := by rw [hEst]
      _ = ∑ g, c g * populationMean (fun i => weightedMean rho M b i g) := hUnbiased.2
      _ = targetATE rho F s s' := hAvg
  · intro independent
    have hSq (g : A) : c g ^ (2 : ℕ) = if g ∈ comparisonArms arm s s' then 1 else 0 := by
      by_cases hs : g ∈ treatmentArms arm s <;>
        by_cases ht : g ∈ treatmentArms arm s' <;> simp [c, comparisonArms, hs, ht]
    have hArmSum : (∑ g, c g ^ (2 : ℕ) / (size g : ℝ) * (S_mu_sq g + v_bar g)) =
        ∑ g ∈ comparisonArms arm s s', (S_mu_sq g + v_bar g) / (size g : ℝ) := by
      have hFilter : (Finset.univ.filter fun g => g ∈ comparisonArms arm s s') = comparisonArms arm s s' := by
        ext g
        simp
      rw [← hFilter]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g _
      rw [hSq]
      by_cases hg : g ∈ comparisonArms arm s s' <;> simp [hg, div_eq_mul_inv, mul_comm]
    have hTau : populationVariance (fun i : Fin n => ∑ g, c g * weightedMean rho M b i g) = S_tau_sq :=
      congrArg populationVariance hUnit
    have hExact := PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404.Statlib.Imported.paper_f30625881c024928a08967f7f974f404
      O arm hn size size_pos size_total
      (fun i a => ⟨(rho i a).mat, (rho i a).positive, (rho i a).trace_one⟩)
      (fun r => ⟨(M r).element, (M r).positive, (M r).sum_one⟩) b
      ⟨assignment.mass, assignment.nonneg, assignment.total⟩ complete
      (fun gamma => ⟨(measurements gamma).mass, (measurements gamma).nonneg, (measurements gamma).total⟩)
      (fun gamma i g => ⟨(potentialGiven gamma i g).mass, (potentialGiven gamma i g).nonneg, (potentialGiven gamma i g).total⟩)
      consistency randomization independent
    have hVariance : jointVariance assignment measurements estimate =
        (∑ g ∈ comparisonArms arm s s', (S_mu_sq g + v_bar g) / (size g : ℝ)) - S_tau_sq / (n : ℝ) := by
      calc
        jointVariance assignment measurements estimate =
            jointVariance assignment measurements (fun gamma z => ∑ g, c g * observedArmMean b gamma z g) := by rw [hEst]
        _ = (∑ g, c g ^ (2 : ℕ) / (size g : ℝ) * (S_mu_sq g + v_bar g)) -
            populationVariance (fun i : Fin n => ∑ g, c g * weightedMean rho M b i g) / (n : ℝ) := hExact.1 c
        _ = _ := by rw [hArmSum, hTau]
    have hSamples := PaperProofTasks.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Statlib.Imported.paper_a86c91bf9e9545858ac01f1b80db5a74
      O arm hn size size_pos size_total
      (fun i a => ⟨(rho i a).mat, (rho i a).positive, (rho i a).trace_one⟩)
      (fun r => ⟨(M r).element, (M r).positive, (M r).sum_one⟩) b
      ⟨assignment.mass, assignment.nonneg, assignment.total⟩ complete
      (fun gamma => ⟨(measurements gamma).mass, (measurements gamma).nonneg, (measurements gamma).total⟩)
      (fun gamma i g => ⟨(potentialGiven gamma i g).mass, (potentialGiven gamma i g).nonneg, (potentialGiven gamma i g).total⟩)
      (fun gamma _ => consistency gamma) (fun gamma _ => randomization gamma) (fun gamma _ => independent gamma)
    have hSample (g : A) (hg : 2 ≤ size g) :
        jointMean assignment measurements (sampleVariance b g) = S_mu_sq g + v_bar g := hSamples.1 g hg
    refine ⟨hVariance, fun g _ hg => hSample g hg, fun hSizes => ?gap⟩
    have hNeyman : jointMean assignment measurements (neymanVariance b s s') =
        ∑ g ∈ comparisonArms arm s s', (S_mu_sq g + v_bar g) / (size g : ℝ) := by
      simp only [neymanVariance, jointMean, Finset.mul_sum]
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := comparisonArms arm s s')]
      apply Finset.sum_congr rfl
      intro g hg
      rw [← hSample g (hSizes g hg)]
      simp only [jointMean, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    constructor
    · rw [hNeyman, hVariance]
      ring
    · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      exact div_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sub_nonneg.mpr hn')) (Nat.cast_nonneg n)
  /- @proof-region region.root.976b742605e7 end -/

end
end Statlib.Imported

