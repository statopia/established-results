import Lean
import ProverJobs.job_paper_05ea1362cdbd42718ac73b0f540aa8e0.Vocabulary
import ProverJobs.job_paper_05ea1362cdbd42718ac73b0f540aa8e0.Base

namespace PaperProofTasks.job_paper_05ea1362cdbd42718ac73b0f540aa8e0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_05ea1362cdbd42718ac73b0f540aa8e0.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumATE then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumATE))
open _root_.PaperProofTasks.job_paper_05ea1362cdbd42718ac73b0f540aa8e0.Statlib.Imported.QuantumATE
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
open _root_.PaperProofTasks.job_paper_05ea1362cdbd42718ac73b0f540aa8e0.Statlib.Imported.QuantumATE

set_option autoImplicit false in
theorem complete_randomization_inclusion_c04fb5ca : ∀ {n : ℕ} (n_pos : 0 < n) {A : Type*} [Fintype A] (size : A → ℕ)
    (assignment : FiniteLaw (Allocation n size))
    (complete : ∀ gamma : Allocation n size,
      assignment.mass gamma = 1 / (Fintype.card (Allocation n size) : ℝ))
    (g : A),
    ∀ i : Fin n,
      (∑ gamma : Allocation n size,
        assignment.mass gamma *
          @ite ℝ (gamma.val i = g) (Classical.propDecidable (gamma.val i = g)) 1 0) =
        (size g : ℝ) / (n : ℝ) := by
  /- @proof-region region.target-node.session.621763d495bacd98 begin -/
  classical
  intro n n_pos A _ size assignment complete g i
  let ind (f : Fin n → A) (a : A) (k : Fin n) : ℝ :=
    @ite ℝ (f k = a) (Classical.propDecidable (f k = a)) 1 0
  have hcount (f : Fin n → A) (a : A) :
      (∑ k : Fin n, ind f a k) = ((assignedUnits f a).card : ℝ) := by
    calc
      (∑ k : Fin n, ind f a k) = ∑ k ∈ assignedUnits f a, (1 : ℝ) := by
        unfold assignedUnits ind
        exact (Finset.sum_filter (fun k => f k = a) (fun _ => (1 : ℝ))).symm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  let q (k : Fin n) : ℝ := ∑ γ : Allocation n size, assignment.mass γ * ind γ.val g k
  have hsym (j : Fin n) : q j = q i := by
    let σ := Equiv.swap i j
    have hσ (k : Fin n) : σ (σ k) = k := Equiv.swap_apply_self i j k
    have hσi : σ i = j := Equiv.swap_apply_left i j
    let perm (γ : Allocation n size) : Allocation n size :=
      ⟨fun k => γ.val (σ k), by
        intro a
        have hc : ((assignedUnits (fun k => γ.val (σ k)) a).card : ℝ) =
            (size a : ℝ) := by
          rw [← hcount, ← γ.prop a, ← hcount]
          exact Equiv.sum_comp σ (ind γ.val a)
        exact_mod_cast hc⟩
    have hperm (γ : Allocation n size) : perm (perm γ) = γ := by
      apply Subtype.ext
      funext k
      change γ.val (σ (σ k)) = γ.val k
      rw [hσ]
    let e : Allocation n size ≃ Allocation n size :=
      ⟨perm, perm, hperm, hperm⟩
    have hreindex := e.sum_comp (fun γ : Allocation n size => assignment.mass γ * ind γ.val g i)
    refine Eq.trans ?_ hreindex
    apply Finset.sum_congr rfl
    intro γ _
    change assignment.mass γ * ind γ.val g j =
      assignment.mass (perm γ) * ind γ.val g (σ i)
    rw [hσi, complete γ, complete (perm γ)]
  have htotal : (∑ k : Fin n, q k) = (size g : ℝ) := by
    calc
      (∑ k : Fin n, q k) =
          ∑ γ : Allocation n size, ∑ k : Fin n, assignment.mass γ * ind γ.val g k := by
        unfold q
        rw [Finset.sum_comm]
      _ = ∑ γ : Allocation n size, assignment.mass γ * (size g : ℝ) := by
        apply Finset.sum_congr rfl
        intro γ _
        rw [← Finset.mul_sum, hcount, γ.prop g]
      _ = _ := by rw [← Finset.sum_mul, assignment.total, one_mul]
  have heq : (∑ k : Fin n, q k) = (n : ℝ) * q i := by
    calc
      (∑ k : Fin n, q k) = ∑ _ : Fin n, q i := Finset.sum_congr rfl (fun k _ => hsym k)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  change q i = (size g : ℝ) / (n : ℝ)
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt n_pos))).mpr
  rw [mul_comm, ← heq, htotal]
  /- @proof-region region.target-node.session.621763d495bacd98 end -/

end
end Statlib.Imported

