import Lean
import ProverJobs.job_paper_f30625881c024928a08967f7f974f404.Vocabulary
import ProverJobs.job_paper_f30625881c024928a08967f7f974f404.Base

namespace PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ExactFinitePopulationVariance then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ExactFinitePopulationVariance))
open _root_.PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404.Statlib.Imported.ExactFinitePopulationVariance
open ExactFinitePopulationVariance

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

set_option autoImplicit false in
theorem complete_randomization_inclusion_ab0c2ada : ∀ {n : ℕ} {A : Type*} [Fintype A] (hn : 2 ≤ n)
    (s : A → ℕ) (s_pos : ∀ g : A, 0 < s g)
    (s_total : (∑ g : A, s g) = n)
    (P : FiniteLaw (Allocation n s))
    (uniform : ∀ gamma : Allocation n s,
      P.mass gamma = 1 / (Fintype.card (Allocation n s) : ℝ)),
    let Z : Fin n → A → Allocation n s → ℝ := fun i g gamma =>
      @ite ℝ (gamma.val i = g) (Classical.propDecidable _) 1 0
    let E : (Allocation n s → ℝ) → ℝ := fun F =>
      ∑ gamma : Allocation n s, P.mass gamma * F gamma
    (∀ (i : Fin n) (g : A), E (Z i g) = (s g : ℝ) / (n : ℝ)) ∧
    (∀ (i j : Fin n) (g h : A), i ≠ j →
      E (fun gamma => Z i g gamma * Z j h gamma) =
        (s g : ℝ) * ((s h : ℝ) - @ite ℝ (g = h) (Classical.propDecidable _) 1 0) /
          ((n : ℝ) * ((n : ℝ) - 1))) := by
  /- @proof-region region.target-node.session.5167d7cde085cf71 begin -/
  classical
  intro n A _ hn s s_pos s_total P uniform Z E
  let act (σ : Equiv.Perm (Fin n)) (γ : Allocation n s) : Allocation n s :=
    ⟨fun i => γ.val (σ i), by
      intro g
      rw [← γ.property g]
      refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi
        simpa [assignedUnits] using hi
      · intro i hi j hj hij
        exact σ.injective hij
      · intro j hj
        refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
        simpa [assignedUnits] using hj⟩
  have invariant (σ : Equiv.Perm (Fin n)) (F : Allocation n s → ℝ) :
      E (fun γ => F (act σ γ)) = E F := by
    let e : Allocation n s ≃ Allocation n s :=
      { toFun := act σ
        invFun := act σ.symm
        left_inv := by
          intro γ
          apply Subtype.ext
          funext i
          change γ.val (σ (σ.symm i)) = γ.val i
          rw [σ.apply_symm_apply]
        right_inv := by
          intro γ
          apply Subtype.ext
          funext i
          change γ.val (σ.symm (σ i)) = γ.val i
          rw [σ.symm_apply_apply] }
    change (∑ γ, P.mass γ * F (act σ γ)) = ∑ γ, P.mass γ * F γ
    calc
      _ = ∑ γ, P.mass (e γ) * F (e γ) := by
        apply Finset.sum_congr rfl
        intro γ _
        rw [uniform γ, uniform (e γ)]
        rfl
      _ = _ := e.sum_comp (fun γ => P.mass γ * F γ)
  have zAct (σ : Equiv.Perm (Fin n)) (i : Fin n) (g : A) (γ : Allocation n s) :
      Z i g (act σ γ) = Z (σ i) g γ := rfl
  have count (γ : Allocation n s) (g : A) :
      (∑ i : Fin n, Z i g γ) = (s g : ℝ) := by
    change (∑ i : Fin n, if γ.val i = g then (1 : ℝ) else 0) = (s g : ℝ)
    rw [Finset.sum_ite]
    simpa [Finset.sum_const, nsmul_eq_mul, assignedUnits] using
      (show ((assignedUnits γ.val g).card : ℝ) = (s g : ℝ) by rw [γ.property g])
  have eSum (u : Finset (Fin n)) (F : Fin n → Allocation n s → ℝ) :
      (∑ k ∈ u, E (F k)) = E (fun γ => ∑ k ∈ u, F k γ) := by
    change (∑ k ∈ u, ∑ γ, P.mass γ * F k γ) = ∑ γ, P.mass γ * ∑ k ∈ u, F k γ
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have eScale (c : ℝ) (F : Allocation n s → ℝ) :
      E (fun γ => c * F γ) = c * E F := by
    change (∑ γ, P.mass γ * (c * F γ)) = c * ∑ γ, P.mass γ * F γ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    ring
  have eConst (c : ℝ) : E (fun _ => c) = c := by
    change (∑ γ, P.mass γ * c) = c
    rw [← Finset.sum_mul, P.total]
    ring
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have first (i : Fin n) (g : A) : E (Z i g) = (s g : ℝ) / (n : ℝ) := by
    have same (k : Fin n) : E (Z k g) = E (Z i g) := by
      simpa only [zAct, Equiv.swap_apply_left] using invariant (Equiv.swap i k) (Z i g)
    have hm : (n : ℝ) * E (Z i g) = (s g : ℝ) := calc
      _ = ∑ _k : Fin n, E (Z i g) := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ = ∑ k : Fin n, E (Z k g) := by
        exact Finset.sum_congr rfl (fun k _ => (same k).symm)
      _ = E (fun γ => ∑ k : Fin n, Z k g γ) := eSum Finset.univ (fun k => Z k g)
      _ = (s g : ℝ) := by simpa only [count] using eConst (s g : ℝ)
    apply (eq_div_iff hn0).2
    linarith only [hm]
  refine ⟨first, ?_⟩
  intro i j g h hij
  let u : Finset (Fin n) := Finset.univ.erase i
  let c : ℝ := (s h : ℝ) - if g = h then 1 else 0
  let F (k : Fin n) (γ : Allocation n s) : ℝ := Z i g γ * Z k h γ
  change E (F j) = (s g : ℝ) * c / ((n : ℝ) * ((n : ℝ) - 1))
  have same (k : Fin n) (hk : k ∈ u) : E (F k) = E (F j) := by
    have hik : i ≠ k := ((Finset.mem_erase.mp hk).1).symm
    simpa only [F, zAct, Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_left] using
      invariant (Equiv.swap j k) (F j)
  have pointwise (γ : Allocation n s) : (∑ k ∈ u, F k γ) = c * Z i g γ := by
    have hr := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
      (fun k => Z k h γ) (Finset.mem_univ i)
    change (∑ k ∈ u, Z k h γ) + Z i h γ = ∑ k : Fin n, Z k h γ at hr
    rw [count] at hr
    have hsum : (∑ k ∈ u, Z k h γ) = (s h : ℝ) - Z i h γ := by linarith only [hr]
    calc
      _ = Z i g γ * ∑ k ∈ u, Z k h γ := (Finset.mul_sum _ _ _).symm
      _ = c * Z i g γ := by
        rw [hsum]
        change (if γ.val i = g then (1 : ℝ) else 0) *
          ((s h : ℝ) - (if γ.val i = h then 1 else 0)) =
          c * (if γ.val i = g then 1 else 0)
        by_cases hg : γ.val i = g
        · simp [hg, c]
        · simp [hg]
  have hu : (u.card : ℝ) = (n : ℝ) - 1 := by
    change ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1
    rw [Finset.cast_card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hm : ((n : ℝ) - 1) * E (F j) = c * ((s g : ℝ) / (n : ℝ)) := calc
    _ = ∑ _k ∈ u, E (F j) := by rw [Finset.sum_const, nsmul_eq_mul, hu]
    _ = ∑ k ∈ u, E (F k) := Finset.sum_congr rfl (fun k hk => (same k hk).symm)
    _ = E (fun γ => ∑ k ∈ u, F k γ) := eSum u F
    _ = E (fun γ => c * Z i g γ) := by simp only [pointwise]
    _ = _ := by rw [eScale, first]
  have hm' : E (F j) = (c * ((s g : ℝ) / (n : ℝ))) / ((n : ℝ) - 1) := by
    apply (eq_div_iff hn1).2
    linarith only [hm]
  rw [hm']
  field_simp [hn0, hn1]
  <;> ring
  /- @proof-region region.target-node.session.5167d7cde085cf71 end -/

end
end Statlib.Imported

