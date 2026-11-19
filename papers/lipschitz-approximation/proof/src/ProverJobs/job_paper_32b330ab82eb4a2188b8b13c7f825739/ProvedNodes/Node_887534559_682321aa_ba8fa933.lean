import Lean
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Vocabulary
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Base
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.ProvedNodes.Node_74165053_e12541b6_d740346d

namespace PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739
open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported.Net

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_887534559_682321aa : ∀ (c : ℝ) (hc2 : c ^ 2 = 1 / 2) (hcpos : 0 ≤ c),
    let A : Matrix (Fin 5) (Fin 3) ℝ := !![c, c, 0; -c, -c, 0; c, -c, 0; -c, c, 0; 0, 0, 1]
    let B : Matrix (Fin 2) (Fin 5) ℝ := !![c, -c, c, c, 0; 0, 0, 0, 0, 1]
    let z : Fin 5 → ℝ := fun _ => 0
    (∀ I : Finset (Fin 5), I ∈ admissible A z →
        opNorm (fun (i : ↑I) (j : ↑(Finset.univ : Finset (Fin 3))) => A i.1 j.1) ≤ 1) ∧
      (∀ J : Finset (Fin 5), J ∈ admissible A z →
        opNorm (fun (i : ↑(Finset.univ : Finset (Fin 2))) (j : ↑J) => B i.1 j.1) ≤ 1) := by
  /- @proof-region region.target-node.session.413db8fca7752152 begin -/
  intro c hc2 hcpos
  dsimp only
  constructor
  · intro I hI
    set M : Matrix (↑I) (↑(Finset.univ : Finset (Fin 3))) ℝ
        := (fun (i : ↑I) (j : ↑(Finset.univ : Finset (Fin 3))) =>
              !![c, c, 0; -c, -c, 0; c, -c, 0; -c, c, 0; 0, 0, 1] i.1 j.1) with hM
    show opNorm M ≤ 1
    unfold opNorm
    rw [ContinuousLinearMap.opNorm_le_iff (by norm_num : (0:ℝ) ≤ 1)]
    intro x
    rw [one_mul]
    change ‖(Matrix.toEuclideanLin M) x‖ ≤ ‖x‖
    suffices hsq : ‖(Matrix.toEuclideanLin M) x‖ ^ 2 ≤ ‖x‖ ^ 2 by
      nlinarith [norm_nonneg ((Matrix.toEuclideanLin M) x), norm_nonneg x]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Matrix.ofLp_toEuclideanLin_apply]
    set y : Fin 3 → ℝ := fun k => x.ofLp ⟨k, Finset.mem_univ k⟩ with hy
    set φ : Fin 3 → ℝ := ![c ^ 2 * (y 0 + y 1) ^ 2, c ^ 2 * (y 0 - y 1) ^ 2, (y 2) ^ 2] with hφ
    set d : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2] with hd
    have hstep1 : (∑ i : ↑I, (M.mulVec x.ofLp i) ^ 2) = ∑ i : ↑I, φ (d i.1) := by
      set A' : Matrix (Fin 5) (Fin 3) ℝ := !![c, c, 0; -c, -c, 0; c, -c, 0; -c, c, 0; 0, 0, 1] with hA'
      let e₂ : ↑(Finset.univ : Finset (Fin 3)) ≃ Fin 3 :=
        ⟨fun j => j.1, fun k => ⟨k, Finset.mem_univ k⟩, fun j => Subtype.ext rfl, fun k => rfl⟩
      have hsub : M = A'.submatrix (fun i : ↑I => i.1) (⇑e₂) := by
        ext i j
        rfl
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨r, hr⟩ := i
      have hmv : M.mulVec x.ofLp ⟨r, hr⟩ = A'.mulVec y r := by
        have key := Matrix.submatrix_mulVec_equiv A' x.ofLp (fun i : ↑I => i.1) e₂
        rw [← hsub] at key
        have k2 := congrFun key ⟨r, hr⟩
        rw [Function.comp_apply] at k2
        rw [k2]
        rfl
      rw [hmv]
      dsimp only
      rw [show A'.mulVec y r = ∑ k : Fin 3, A' r k * y k from rfl]
      rw [Fin.sum_univ_three]
      fin_cases r <;>
        simp [hA', hφ, hd] <;>
        ring
    have hstep2 : (∑ i : ↑I, φ (d i.1)) ≤ ∑ m : Fin 3, φ m := by
      have hφnn : ∀ m : Fin 3, 0 ≤ φ m := by
        intro m
        fin_cases m <;> simp [hφ] <;> positivity
      have keygen : ∀ a b : Fin 5, d a = d b → a ≠ b →
          (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by
        decide
      have hWgen : ∀ a b : Fin 5,
          (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) →
          (!![c, c, 0; -c, -c, 0; c, -c, 0; -c, c, 0; 0, 0, 1] : Matrix (Fin 5) (Fin 3) ℝ) a
            = -(!![c, c, 0; -c, -c, 0; c, -c, 0; -c, c, 0; 0, 0, 1] : Matrix (Fin 5) (Fin 3) ℝ) b := by
        intro a b hk
        rcases hk with h | h | h | h <;> rw [h.1, h.2] <;> (funext j; fin_cases j <;> simp)
      have hinj : ∀ a ∈ I, ∀ b ∈ I, d a = d b → a = b := by
        intro a ha b hb hdab
        by_contra hne
        exact hI a ha b hb hne (by rw [hWgen a b (keygen a b hdab hne)]; simp)
      rw [Finset.sum_coe_sort I (fun k => φ (d k))]
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun m _ _ => hφnn m)
    have hstep3 : (∑ m : Fin 3, φ m) = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := by
      rw [Fin.sum_univ_three, hφ]
      simp
      nlinarith [hc2]
    have hR : (∑ j : ↑(Finset.univ : Finset (Fin 3)), (x.ofLp j) ^ 2)
        = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := by
      have hcongr : (∑ j : ↑(Finset.univ : Finset (Fin 3)), (x.ofLp j) ^ 2)
          = ∑ k : Fin 3, (y k) ^ 2 := by
        have h2 : (∑ j : ↑(Finset.univ : Finset (Fin 3)), (x.ofLp j) ^ 2)
            = ∑ j : ↑(Finset.univ : Finset (Fin 3)), (y (j.1)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          have h1 : x.ofLp j = y j.1 := by
            show x.ofLp j = x.ofLp ⟨j.1, Finset.mem_univ j.1⟩
            congr 1
          rw [h1]
        rw [h2]
        exact Finset.sum_coe_sort (Finset.univ : Finset (Fin 3)) (fun k : Fin 3 => (y k) ^ 2)
      rw [hcongr, Fin.sum_univ_three]
    rw [hR]
    calc (∑ i : ↑I, (M.mulVec x.ofLp i) ^ 2) = ∑ i : ↑I, φ (d i.1) := hstep1
      _ ≤ ∑ m : Fin 3, φ m := hstep2
      _ = (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := hstep3
  · intro J hJ
    exact statopia_math_node_74165053_e12541b6 c J hc2 hcpos hJ
  /- @proof-region region.target-node.session.413db8fca7752152 end -/

end Statlib.Imported

