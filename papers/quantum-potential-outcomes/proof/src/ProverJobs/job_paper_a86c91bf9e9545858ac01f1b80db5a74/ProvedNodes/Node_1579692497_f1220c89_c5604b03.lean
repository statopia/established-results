import Lean
import ProverJobs.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Vocabulary
import ProverJobs.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Base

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
theorem complete_randomization_inclusion_f1220c89 : ∀ {n : ℕ} {A : Type*} [Fintype A]
    (n_ge_two : 2 ≤ n) (size : A → ℕ)
    (assignment : FiniteLaw (Allocation n size))
    (complete : ∀ gamma : Allocation n size,
      assignment.mass gamma = 1 / (Fintype.card (Allocation n size) : ℝ))
    (g : A),
    let k : ℝ := (size g : ℝ)
    let Z : Allocation n size → Fin n → ℝ := fun gamma i =>
      @ite ℝ (gamma.val i = g) (Classical.propDecidable (gamma.val i = g)) 1 0
    (∀ i : Fin n,
      (∑ gamma : Allocation n size, assignment.mass gamma * Z gamma i) = k / (n : ℝ)) ∧
    (∀ i j : Fin n, i ≠ j →
      (∑ gamma : Allocation n size, assignment.mass gamma * Z gamma i * Z gamma j) =
        k * (k - 1) / ((n : ℝ) * ((n : ℝ) - 1))) := by
  /- @proof-region region.target-node.session.7bad20de6aa296c2 begin -/
  classical
  intro n A _ n_ge_two size assignment complete g k Z
  let reindex (e : Equiv.Perm (Fin n)) (gamma : Allocation n size) : Allocation n size :=
    ⟨fun i => gamma.val (e i), by
      intro a
      rw [← gamma.property a]
      unfold assignedUnits
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i _ j _ hij
        exact e.injective hij
      · intro j hj
        refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply j⟩
        change gamma.val (e (e.symm j)) = a
        rw [e.apply_symm_apply]
        exact (Finset.mem_filter.mp hj).2⟩
  let perm (e : Equiv.Perm (Fin n)) : Allocation n size ≃ Allocation n size :=
    { toFun := reindex e
      invFun := reindex e.symm
      left_inv := by
        intro gamma
        apply Subtype.ext
        funext i
        change gamma.val (e (e.symm i)) = gamma.val i
        rw [e.apply_symm_apply]
      right_inv := by
        intro gamma
        apply Subtype.ext
        funext i
        change gamma.val (e.symm (e i)) = gamma.val i
        rw [e.symm_apply_apply] }
  have hinv (e : Equiv.Perm (Fin n)) (f : Allocation n size → ℝ) :
      (∑ gamma, assignment.mass gamma * f (perm e gamma)) =
        ∑ gamma, assignment.mass gamma * f gamma := by
    simp only [complete]
    exact (perm e).sum_comp (fun gamma =>
      (1 / (Fintype.card (Allocation n size) : ℝ)) * f gamma)
  have hzperm (e : Equiv.Perm (Fin n)) (gamma : Allocation n size) (i : Fin n) :
      Z (perm e gamma) i = Z gamma (e i) := by
    rfl
  let m (i : Fin n) : ℝ := ∑ gamma, assignment.mass gamma * Z gamma i
  let p (i j : Fin n) : ℝ := ∑ gamma, assignment.mass gamma * Z gamma i * Z gamma j
  have hm (i j : Fin n) : m j = m i := by
    simpa only [m, hzperm, Equiv.swap_apply_left] using
      hinv (Equiv.swap i j) (fun gamma => Z gamma i)
  have hp (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) : p i l = p i j := by
    have he := hinv (Equiv.swap j l) (fun gamma => Z gamma i * Z gamma j)
    simp only [hzperm, Equiv.swap_apply_of_ne_of_ne hij hil, Equiv.swap_apply_left] at he
    simpa only [p, mul_assoc] using he
  have hz (gamma : Allocation n size) : (∑ i, Z gamma i) = k := by
    have hc := gamma.property g
    unfold assignedUnits at hc
    change (∑ i, Z gamma i) = (size g : ℝ)
    rw [← hc]
    change (∑ i, Z gamma i) = (((Finset.univ.filter fun i => gamma.val i = g).card : ℕ) : ℝ)
    calc
      (∑ i, Z gamma i) = ∑ i ∈ Finset.univ.filter (fun i => gamma.val i = g), (1 : ℝ) := by
        rw [Finset.sum_filter]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast n_ge_two
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hfirst (i : Fin n) : m i = k / (n : ℝ) := by
    apply (eq_div_iff hn0).2
    calc
      m i * (n : ℝ) = ∑ j : Fin n, m j := by
        simp only [hm i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ = ∑ gamma, assignment.mass gamma * (∑ j, Z gamma j) := by
        simp only [m, Finset.mul_sum]
        exact Finset.sum_comm
      _ = k := by rw [show (∑ gamma, assignment.mass gamma * ∑ j, Z gamma j) =
          ∑ gamma, assignment.mass gamma * k by simp only [hz],
        ← Finset.sum_mul, assignment.total, one_mul]
  refine ⟨hfirst, ?_⟩
  intro i j hij
  change p i j = k * (k - 1) / ((n : ℝ) * ((n : ℝ) - 1))
  let s : Finset (Fin n) := Finset.univ.erase i
  have hcard : (s.card : ℝ) = (n : ℝ) - 1 := by
    have h := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have hr : (s.card : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h
    linarith
  have hrest (gamma : Allocation n size) :
      (∑ l ∈ s, Z gamma l) = k - Z gamma i := by
    have h := Finset.sum_erase_add Finset.univ (Z gamma) (Finset.mem_univ i)
    rw [hz] at h
    change (∑ l ∈ s, Z gamma l) + Z gamma i = k at h
    linarith
  have hpoint (gamma : Allocation n size) :
      assignment.mass gamma * Z gamma i * (∑ l ∈ s, Z gamma l) =
        (assignment.mass gamma * Z gamma i) * (k - 1) := by
    rw [hrest]
    by_cases h : gamma.val i = g <;> simp [Z, h]
  have htotal : p i j * ((n : ℝ) - 1) = m i * (k - 1) := calc
    p i j * ((n : ℝ) - 1) = ∑ l ∈ s, p i l := by
      rw [← hcard, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun l hl => ?_)
      exact (hp i j l hij (Finset.mem_erase.mp hl).1.symm).symm
    _ = ∑ gamma, assignment.mass gamma * Z gamma i * (∑ l ∈ s, Z gamma l) := by
      simp only [p, Finset.mul_sum]
      exact Finset.sum_comm
    _ = m i * (k - 1) := by simp only [hpoint, m, Finset.sum_mul]
  apply (eq_div_iff (mul_ne_zero hn0 hn1)).2
  calc
    p i j * ((n : ℝ) * ((n : ℝ) - 1)) =
        (p i j * ((n : ℝ) - 1)) * (n : ℝ) := by ring
    _ = k * (k - 1) := by
      rw [htotal, hfirst i]
      field_simp
  /- @proof-region region.target-node.session.7bad20de6aa296c2 end -/

end
end Statlib.Imported

