import Lean
import ProverJobs.job_paper_f30625881c024928a08967f7f974f404.Vocabulary
import ProverJobs.job_paper_f30625881c024928a08967f7f974f404.ProvedNodes
import ProverJobs.job_paper_f30625881c024928a08967f7f974f404.Base

namespace PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ExactFinitePopulationVariance then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ExactFinitePopulationVariance))
open _root_.PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404.Statlib.Imported.ExactFinitePopulationVariance

lemma paper_f30625881c024928a08967f7f974f404
    {n d : ℕ} {S R A : Type*} [Fintype A]
    (O : R → Type*) [∀ r : R, Fintype (O r)]
    (arm : A ↪ S × R) (hn : 2 ≤ n)
    (size : A → ℕ) (size_pos : ∀ g : A, 0 < size g)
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
    (conditional_independence : ∀ (gamma : Allocation n size) (z : Observed arm O gamma),
      (measurements gamma).mass z = ∏ i : Fin n, observedMarginal (measurements gamma) i (z i)) :
    let mu : Fin n → A → ℝ := weightedMean (arm := arm) rho M b
    let v : Fin n → A → ℝ := weightedVariance (arm := arm) rho M b
    let S_mu_sq : A → ℝ := fun g => populationVariance (fun i : Fin n => mu i g)
    let v_bar : A → ℝ := fun g => populationMean (fun i : Fin n => v i g)
    (∀ c : A → ℝ,
      let S_tau_sq : ℝ := populationVariance (fun i : Fin n => ∑ g : A, c g * mu i g)
      jointVariance assignment measurements (observedContrast (arm := arm) b c) =
        (∑ g : A, (c g ^ (2 : ℕ) / (size g : ℝ)) * (S_mu_sq g + v_bar g)) -
          S_tau_sq / (n : ℝ)) ∧
    (∀ g : A,
      jointVariance assignment measurements
        (fun gamma z => observedArmMean (arm := arm) b gamma z g) =
        (1 / (size g : ℝ) - 1 / (n : ℝ)) * S_mu_sq g + v_bar g / (size g : ℝ))
:= by
  /- @proof-region region.root.e1f44f1c5690 begin -/
  classical
  intro mu v S_mu_sq v_bar
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hs0 (g : A) : (size g : ℝ) ≠ 0 := by
    exact_mod_cast (show size g ≠ 0 by have := size_pos g; omega)
  have regroup (gamma : Allocation n size) (w : A → ℝ) (x : Fin n → A → ℝ) :
      (∑ g : A, w g * ∑ i ∈ assignedUnits gamma.val g, x i g) =
        ∑ i : Fin n, w (gamma.val i) * x i (gamma.val i) := by
    simp only [assignedUnits, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hMarg (gamma : Allocation n size) (i : Fin n) (y : O (arm (gamma.val i)).2) :
      observedMarginal (measurements gamma) i y =
        born rho M i (arm (gamma.val i)).1 (arm (gamma.val i)).2 y :=
    (consistency gamma i y).trans (randomization gamma i (gamma.val i) y)
  let Z (gamma : Allocation n size) (i : Fin n) (g : A) : ℝ :=
    if gamma.val i = g then 1 else 0
  have countZ (gamma : Allocation n size) (g : A) :
      (∑ i : Fin n, Z gamma i g) = (size g : ℝ) := by
    have hc := gamma.property g
    rw [assignedUnits, Finset.card_filter] at hc
    have hc' : (∑ i : Fin n, ((if gamma.val i = g then 1 else 0 : ℕ) : ℝ)) =
        (size g : ℝ) := by exact_mod_cast hc
    simpa [Z, apply_ite] using hc'
  let E (F : Allocation n size → ℝ) : ℝ := ∑ gamma, assignment.mass gamma * F gamma
  have exch (i j : Fin n) (g : A) :
      E (fun gamma => Z gamma i g) = E (fun gamma => Z gamma j g) := by
    let p := Equiv.swap i j
    have count_swap (gamma : Allocation n size) (h : A) :
        (assignedUnits (fun k => gamma.val (p k)) h).card = size h := by
      rw [assignedUnits, Finset.card_filter, ← gamma.property h, assignedUnits, Finset.card_filter]
      exact Fintype.sum_equiv p _ _ (fun _ => rfl)
    let T (gamma : Allocation n size) : Allocation n size :=
      ⟨fun k => gamma.val (p k), count_swap gamma⟩
    have TT (gamma : Allocation n size) : T (T gamma) = gamma := by
      apply Subtype.ext
      funext k
      change gamma.val (p (p k)) = gamma.val k
      rw [Equiv.swap_apply_self]
    let e : Allocation n size ≃ Allocation n size := ⟨T, T, TT, TT⟩
    unfold E
    apply Fintype.sum_equiv e
    intro gamma
    change assignment.mass gamma * Z gamma i g = assignment.mass (T gamma) * Z (T gamma) j g
    rw [complete gamma, complete (T gamma)]
    change _ * (if gamma.val i = g then (1 : ℝ) else 0) =
      _ * (if gamma.val (p j) = g then (1 : ℝ) else 0)
    rw [Equiv.swap_apply_right]
  have incl (i : Fin n) (g : A) : E (fun gamma => Z gamma i g) = (size g : ℝ) / n := by
    have h : (n : ℝ) * E (fun gamma => Z gamma i g) = (size g : ℝ) := by
      calc
        _ = ∑ j : Fin n, E (fun gamma => Z gamma j g) := by
          calc
            _ = ∑ _j : Fin n, E (fun gamma => Z gamma i g) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = _ := Finset.sum_congr rfl (fun j _ => exch i j g)
        _ = ∑ gamma : Allocation n size, assignment.mass gamma * ∑ j : Fin n, Z gamma j g := by
          simp only [E, Finset.mul_sum]
          rw [Finset.sum_comm]
        _ = (size g : ℝ) := by
          simp only [countZ, ← Finset.sum_mul, assignment.total, one_mul]
    apply (eq_div_iff hn0).2
    rw [mul_comm]
    exact h
  have contrast (c : A → ℝ) :
      jointVariance assignment measurements (observedContrast (arm := arm) b c) =
        (∑ g : A, c g ^ 2 / (size g : ℝ) * (S_mu_sq g + v_bar g)) -
          populationVariance (fun i : Fin n => ∑ g : A, c g * mu i g) / (n : ℝ) := by
    let X := observedContrast (n := n) (arm := arm) (size := size) b c
    let w (g : A) := c g / (size g : ℝ)
    let D (gamma : Allocation n size) : ℝ :=
      ∑ g : A, c g * ((∑ i ∈ assignedUnits gamma.val g, mu i g) / (size g : ℝ))
    let V (gamma : Allocation n size) : ℝ :=
      ∑ i : Fin n, w (gamma.val i) ^ 2 * v i (gamma.val i)
    let C (gamma : Allocation n size) (f : Observed arm O gamma → ℝ) : ℝ :=
      ∑ z, (measurements gamma).mass z * f z
    have hX (gamma : Allocation n size) (z : Observed arm O gamma) :
        X gamma z = ∑ i : Fin n, w (gamma.val i) * b (gamma.val i) (z i) := by
      unfold X observedContrast observedArmMean
      simp only [← mul_div_assoc, ← div_mul_eq_mul_div]
      exact regroup gamma w (fun i _ => b (gamma.val i) (z i))
    have hD (gamma : Allocation n size) :
        D gamma = ∑ i : Fin n, w (gamma.val i) * mu i (gamma.val i) := by
      unfold D
      simp only [← mul_div_assoc, ← div_mul_eq_mul_div]
      exact regroup gamma w mu
    have moments (gamma : Allocation n size) :
        (C gamma (X gamma) = D gamma) ∧
          (C gamma (fun z => (X gamma z - C gamma (X gamma)) ^ 2) = V gamma) := by
      let H (z : Observed arm O gamma) := ∑ i : Fin n, w (gamma.val i) * b (gamma.val i) (z i)
      let m (i : Fin n) := ∑ y : O (arm (gamma.val i)).2,
        observedMarginal (measurements gamma) i y * b (gamma.val i) y
      let q (i : Fin n) := ∑ y : O (arm (gamma.val i)).2,
        observedMarginal (measurements gamma) i y * (b (gamma.val i) y - m i) ^ 2
      have hm (i : Fin n) : m i = mu i (gamma.val i) := by
        simp only [m, hMarg, mu, weightedMean]
      have hq (i : Fin n) : q i = v i (gamma.val i) := by
        simp only [q, hm, hMarg, v, mu, weightedVariance]
      have h := conditional_product_score_moments_ae833a7c
        (measurements gamma) (fun i y => b (gamma.val i) y) (fun i => w (gamma.val i))
        (conditional_independence gamma)
      change (C gamma H = ∑ i : Fin n, w (gamma.val i) * m i) ∧
        (C gamma (fun z => (H z - C gamma H) ^ 2) = ∑ i : Fin n, w (gamma.val i) ^ 2 * q i) at h
      have he : X gamma = H := funext (hX gamma)
      simpa only [← he, hm, hq, ← hD gamma, V] using h
    have mean_eq : (fun gamma => C gamma (X gamma)) = D := funext (fun gamma => (moments gamma).1)
    have var_eq : (fun gamma => C gamma (fun z => (X gamma z - C gamma (X gamma)) ^ 2)) = V :=
      funext (fun gamma => (moments gamma).2)
    have joint_eq : jointMean assignment measurements X = E D := by
      change E (fun gamma => C gamma (X gamma)) = E D
      rw [mean_eq]
    have total := finite_allocation_total_variance_41f22a5a O arm assignment measurements X
    change jointVariance assignment measurements X =
      E (fun gamma => (C gamma (X gamma) - jointMean assignment measurements X) ^ 2) +
        E (fun gamma => C gamma (fun z => (X gamma z - C gamma (X gamma)) ^ 2)) at total
    rw [var_eq, joint_eq] at total
    have total' : jointVariance assignment measurements X =
        E (fun gamma => (D gamma - E D) ^ 2) + E V := by
      simpa only [show ∀ gamma, C gamma (X gamma) = D gamma from fun gamma => (moments gamma).1] using total
    have assign_var : E (fun gamma => (D gamma - E D) ^ 2) =
        (∑ g : A, c g ^ 2 / (size g : ℝ) * S_mu_sq g) -
          populationVariance (fun i : Fin n => ∑ g : A, c g * mu i g) / (n : ℝ) :=
      fixed_array_assignment_variance_581fce32 hn size size_pos size_total assignment complete mu c
    have v_expand (gamma : Allocation n size) : V gamma =
        ∑ g : A, ∑ i : Fin n, (w g ^ 2 * v i g) * Z gamma i g := by
      unfold V
      rw [← regroup gamma (fun g => w g ^ 2) v]
      simp only [assignedUnits, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : gamma.val i = g <;> simp [Z, h]
    have meas_var : E V = ∑ g : A, c g ^ 2 / (size g : ℝ) * v_bar g := by
      calc
        E V = ∑ gamma : Allocation n size, ∑ g : A, ∑ i : Fin n,
            (w g ^ 2 * v i g) * (assignment.mass gamma * Z gamma i g) := by
          simp only [E, v_expand, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro gamma _
          apply Finset.sum_congr rfl
          intro g _
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = ∑ g : A, ∑ i : Fin n, (w g ^ 2 * v i g) * E (fun gamma => Z gamma i g) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro g _
          rw [Finset.sum_comm]
          simp only [E, Finset.mul_sum]
        _ = ∑ g : A, c g ^ 2 / (size g : ℝ) * v_bar g := by
          apply Finset.sum_congr rfl
          intro g _
          simp only [incl, v_bar, populationMean, Finset.sum_div, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [w]
          field_simp [hs0 g, hn0]
          <;> ring
    rw [total', assign_var, meas_var]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  refine ⟨contrast, ?_⟩
  intro g
  let e (h : A) : ℝ := if h = g then 1 else 0
  have select (F : A → ℝ → ℝ) (hF : ∀ h, F h 0 = 0) : (∑ h : A, F h (e h)) = F g 1 := by
    calc
      _ = ∑ h : A, if h = g then F h 1 else 0 := by
        apply Finset.sum_congr rfl
        intro h _
        by_cases hh : h = g <;> simp [e, hh, hF]
      _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hX : observedContrast (n := n) (arm := arm) (size := size) b e =
      fun gamma z => observedArmMean (arm := arm) b gamma z g := by
    funext gamma z
    exact (select (fun h a => a * observedArmMean (arm := arm) b gamma z h)
      (fun _ => zero_mul _)).trans (one_mul _)
  have hT : (fun i : Fin n => ∑ h : A, e h * mu i h) = fun i => mu i g := by
    funext i
    exact (select (fun h a => a * mu i h) (fun _ => zero_mul _)).trans (one_mul _)
  have hSum : (∑ h : A, e h ^ 2 / (size h : ℝ) * (S_mu_sq h + v_bar h)) =
      1 / (size g : ℝ) * (S_mu_sq g + v_bar g) := by
    calc
      _ = (1 : ℝ) ^ 2 / (size g : ℝ) * (S_mu_sq g + v_bar g) :=
        select (fun h a => a ^ 2 / (size h : ℝ) * (S_mu_sq h + v_bar h)) (fun h => by simp)
      _ = _ := by rw [one_pow]
  have h := contrast e
  rw [hX, hSum, hT] at h
  rw [h]
  change (1 / (size g : ℝ)) * (S_mu_sq g + v_bar g) - S_mu_sq g / (n : ℝ) = _
  ring
  /- @proof-region region.root.e1f44f1c5690 end -/

end
end Statlib.Imported

