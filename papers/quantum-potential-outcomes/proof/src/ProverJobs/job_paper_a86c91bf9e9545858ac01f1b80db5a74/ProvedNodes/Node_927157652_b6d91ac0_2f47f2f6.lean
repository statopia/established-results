import Lean
import ProverJobs.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Vocabulary
import ProverJobs.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Base
import ProverJobs.job_paper_a86c91bf9e9545858ac01f1b80db5a74.ProvedNodes.Node_1579692497_f1220c89_c5604b03

namespace PaperProofTasks.job_paper_a86c91bf9e9545858ac01f1b80db5a74

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumATE then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumATE))
open _root_.PaperProofTasks.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Statlib.Imported.QuantumATE
open QuantumATE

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

set_option autoImplicit false in
theorem average_arm_variance_components_b6d91ac0 : ∀ {n : ℕ} {A : Type*} [Fintype A]
    (n_ge_two : 2 ≤ n) (size : A → ℕ)
    (assignment : FiniteLaw (Allocation n size))
    (complete : ∀ gamma : Allocation n size,
      assignment.mass gamma = 1 / (Fintype.card (Allocation n size) : ℝ))
    (g : A) (size_ge_two : 2 ≤ size g) (x w : Fin n → ℝ),
    let k : ℝ := (size g : ℝ)
    let units : Allocation n size → Finset (Fin n) := fun gamma => assignedUnits gamma.val g
    let m : Allocation n size → ℝ := fun gamma => (∑ i ∈ units gamma, x i) / k
    (∑ gamma : Allocation n size, assignment.mass gamma *
      ((∑ i ∈ units gamma, (x i - m gamma) ^ (2 : ℕ)) / (k - 1) +
        (∑ i ∈ units gamma, w i) / k)) = populationVariance x + populationMean w := by
  /- @proof-region region.target-node.session.3ea603cfb1417aeb begin -/
  classical
  intro n A _ n_ge_two size assignment complete g size_ge_two x w k units m
  let Z : Allocation n size → Fin n → ℝ := fun gamma i =>
    @ite ℝ (gamma.val i = g) (Classical.propDecidable (gamma.val i = g)) 1 0
  have hZ := complete_randomization_inclusion_f1220c89 n_ge_two size assignment complete g
  have hfirst (i : Fin n) :
      (∑ gamma, assignment.mass gamma * Z gamma i) = k / (n : ℝ) := hZ.1 i
  have hsecond (i j : Fin n) (hij : i ≠ j) :
      (∑ gamma, assignment.mass gamma * Z gamma i * Z gamma j) =
        k * (k - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := hZ.2 i j hij
  have hk : (2 : ℝ) ≤ k := by
    dsimp [k]
    exact_mod_cast size_ge_two
  have hn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n_ge_two
  have hk0 : k ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hcard (gamma : Allocation n size) : ((units gamma).card : ℝ) = k := by
    change ((assignedUnits gamma.val g).card : ℝ) = (size g : ℝ)
    rw [gamma.property g]
  have hfull : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by simp
  let D : Fin n → Fin n → ℝ := fun i j => (x i - x j) ^ 2
  have pair_identity (s : Finset (Fin n)) (r : ℝ) (hr : (s.card : ℝ) = r)
      (hr0 : r ≠ 0) :
      (∑ i ∈ s, ∑ j ∈ s, D i j) =
        2 * r * (∑ i ∈ s, (x i - (∑ j ∈ s, x j) / r) ^ 2) := by
    let a : Fin n → ℝ := fun i => x i - (∑ j ∈ s, x j) / r
    have ha : (∑ i ∈ s, a i) = 0 := by
      simp only [a, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hr]
      field_simp
      <;> ring
    have hrow (i : Fin n) : (∑ j ∈ s, D i j) = r * a i ^ 2 + ∑ j ∈ s, a j ^ 2 := by
      calc
        (∑ j ∈ s, D i j) = ∑ j ∈ s, (a i ^ 2 + a j ^ 2 - (2 * a i) * a j) := by
          apply Finset.sum_congr rfl
          intro j _
          dsimp [D, a]
          ring
        _ = _ := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul, hr, ← Finset.mul_sum, ha, mul_zero, sub_zero]
    change (∑ i ∈ s, ∑ j ∈ s, D i j) = 2 * r * (∑ i ∈ s, a i ^ 2)
    simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hr, ← Finset.mul_sum]
    ring
  have selected (gamma : Allocation n size) (f : Fin n → ℝ) :
      (∑ i ∈ units gamma, f i) = ∑ i, Z gamma i * f i := by
    change (∑ i ∈ Finset.univ.filter (fun i => gamma.val i = g), f i) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : gamma.val i = g <;> simp [Z, h]
  have selected_pair (gamma : Allocation n size) :
      (∑ i ∈ units gamma, ∑ j ∈ units gamma, D i j) =
        ∑ i, ∑ j, Z gamma i * Z gamma j * D i j := by
    rw [selected gamma]
    apply Finset.sum_congr rfl
    intro i _
    rw [selected gamma, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let E : (Allocation n size → ℝ) → ℝ := fun f => ∑ gamma, assignment.mass gamma * f gamma
  have commute (f : Allocation n size → Fin n → ℝ) :
      E (fun gamma => ∑ i, f gamma i) = ∑ i, E (fun gamma => f gamma i) := by
    dsimp [E]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  have pull_div (f : Allocation n size → ℝ) (d : ℝ) :
      E (fun gamma => f gamma / d) = E f / d := by
    change (∑ gamma, assignment.mass gamma * (f gamma / d)) =
      (∑ gamma, assignment.mass gamma * f gamma) / d
    simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  have mean_sum : E (fun gamma => ∑ i ∈ units gamma, w i) =
      (k / (n : ℝ)) * ∑ i, w i := by
    calc
      _ = E (fun gamma => ∑ i, Z gamma i * w i) := by
        congr 1
        funext gamma
        exact selected gamma w
      _ = ∑ i, E (fun gamma => Z gamma i * w i) := commute _
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change (∑ gamma, assignment.mass gamma * (Z gamma i * w i)) = _
        simp only [← mul_assoc, ← Finset.sum_mul, hfirst]
  let c : ℝ := k * (k - 1) / ((n : ℝ) * ((n : ℝ) - 1))
  have pair_sum : E (fun gamma => ∑ i ∈ units gamma, ∑ j ∈ units gamma, D i j) =
      c * ∑ i, ∑ j, D i j := by
    calc
      _ = E (fun gamma => ∑ i, ∑ j, Z gamma i * Z gamma j * D i j) := by
        congr 1
        funext gamma
        exact selected_pair gamma
      _ = ∑ i, E (fun gamma => ∑ j, Z gamma i * Z gamma j * D i j) := commute _
      _ = _ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [commute]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j
        · subst j
          simp [E, D]
        · change (∑ gamma, assignment.mass gamma * (Z gamma i * Z gamma j * D i j)) = _
          simp only [← mul_assoc, ← Finset.sum_mul, hsecond i j hij, c]
  have mean_component : E (fun gamma => (∑ i ∈ units gamma, w i) / k) = populationMean w := by
    rw [pull_div, mean_sum, populationMean]
    field_simp
    <;> ring
  have sample_pair (gamma : Allocation n size) :
      (∑ i ∈ units gamma, (x i - m gamma) ^ 2) / (k - 1) =
        (∑ i ∈ units gamma, ∑ j ∈ units gamma, D i j) / (2 * k * (k - 1)) := by
    rw [pair_identity (units gamma) k (hcard gamma) hk0]
    change (∑ i ∈ units gamma, (x i - m gamma) ^ 2) / (k - 1) =
      (2 * k * (∑ i ∈ units gamma, (x i - m gamma) ^ 2)) / (2 * k * (k - 1))
    field_simp
  have var_component : E (fun gamma => (∑ i ∈ units gamma, (x i - m gamma) ^ 2) / (k - 1)) =
      populationVariance x := by
    calc
      _ = E (fun gamma => (∑ i ∈ units gamma, ∑ j ∈ units gamma, D i j) / (2 * k * (k - 1))) := by
        congr 1
        funext gamma
        exact sample_pair gamma
      _ = populationVariance x := by
        rw [pull_div, pair_sum, pair_identity Finset.univ (n : ℝ) hfull hn0]
        unfold populationVariance populationMean
        dsimp [c]
        field_simp
        <;> ring
  change E (fun gamma => (∑ i ∈ units gamma, (x i - m gamma) ^ 2) / (k - 1) +
    (∑ i ∈ units gamma, w i) / k) = _
  have addE (f h : Allocation n size → ℝ) : E (fun gamma => f gamma + h gamma) = E f + E h := by
    simp only [E, mul_add, Finset.sum_add_distrib]
  rw [addE, var_component, mean_component]
  /- @proof-region region.target-node.session.3ea603cfb1417aeb end -/

end
end Statlib.Imported

