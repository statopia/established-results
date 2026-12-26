import Lean
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.Vocabulary
import ProverJobs.job_paper_158000960e604483908feb67dc2053ab.Base

namespace PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab

open scoped BigOperators Matrix Matrix.Norms.L2Operator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma2))
open _root_.PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.EigenvectorLemma2
open EigenvectorLemma2

open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma2))
open _root_.PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.EigenvectorLemma2

set_option autoImplicit false in
theorem ordered_basis_weyl_872ebfc6 : ∀ (n : ℕ)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (lam lamStar : Fin n → ℝ)
    (Q Qstar : Matrix (Fin n) (Fin n) ℝ)
    (hEig : OrderedEigenbasis A lam Q)
    (hEigStar : OrderedEigenbasis Astar lamStar Qstar),
    ∀ i : Fin n, |lam i - lamStar i| ≤ ‖A - Astar‖ := by
  /- @proof-region region.target-node.session.cd1bfc2b3b7fb16b begin -/
  classical
  intro n A Astar lam lamStar Q Qstar hEig hEigStar i
  have oneSide (B C : Matrix (Fin n) (Fin n) ℝ) (l m : Fin n → ℝ)
      (P R : Matrix (Fin n) (Fin n) ℝ)
      (hB : OrderedEigenbasis B l P) (hC : OrderedEigenbasis C m R) :
      l i - m i ≤ ‖B - C‖ := by
    obtain ⟨hl, hP, hB⟩ := hB
    obtain ⟨hm, hR, hC⟩ := hC
    have hWitness : ∃ x : Fin n → ℝ, x ≠ 0 ∧
        (∀ j, i < j → (Pᵀ *ᵥ x) j = 0) ∧
        (∀ j, j < i → (Rᵀ *ᵥ x) j = 0) := by
      let J : (Fin (i.val + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun c j => if hj : j ≤ i then c ⟨j.val, by change j.val ≤ i.val at hj; omega⟩ else 0
          map_add' := by
            intro c d
            funext j
            by_cases hj : j ≤ i <;> simp [hj]
          map_smul' := by
            intro a c
            funext j
            by_cases hj : j ≤ i <;> simp [hj] }
      let K : (Fin n → ℝ) →ₗ[ℝ] (Fin i.val → ℝ) :=
        { toFun := fun v j => v ⟨j.val, j.isLt.trans i.isLt⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let F := K.comp ((Matrix.toLin' Rᵀ).comp ((Matrix.toLin' P).comp J))
      have hF : F.ker ≠ ⊥ := by
        apply LinearMap.ker_ne_bot_of_finrank_lt
        simp only [Module.finrank_fin_fun]
        omega
      obtain ⟨c, hc, hcn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF
      let x := P *ᵥ J c
      have hcP : Pᵀ *ᵥ x = J c := by
        dsimp only [x]
        rw [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
      refine ⟨x, ?_, ?_, ?_⟩
      · intro hz
        have hJ : J c = 0 := by rw [← hcP, hz]; simp
        apply hcn
        funext j
        have hj : j.val < n := by have := j.isLt; have := i.isLt; omega
        have hle : (⟨j.val, hj⟩ : Fin n) ≤ i := by
          change j.val ≤ i.val
          have := j.isLt
          omega
        have he := congrFun hJ (⟨j.val, hj⟩ : Fin n)
        simpa [J, hle] using he
      · intro j hj
        rw [hcP]
        simp [J, not_le_of_gt hj]
      · intro j hj
        have he := congrFun (LinearMap.mem_ker.mp hc) (⟨j.val, hj⟩ : Fin i.val)
        simpa [F, K, Matrix.toLin'_apply, x] using he
    obtain ⟨x, hx, hxP, hxR⟩ := hWitness
    have hpos : 0 < x ⬝ᵥ x := by
      have hnz : ∃ j, x j ≠ 0 := by
        by_contra! h
        exact hx (funext h)
      obtain ⟨j, hj⟩ := hnz
      unfold dotProduct
      exact Finset.sum_pos' (fun k _ => mul_self_nonneg (x k))
        ⟨j, Finset.mem_univ _, by nlinarith [sq_pos_of_ne_zero hj]⟩
    have hRay (D : Matrix (Fin n) (Fin n) ℝ) (T : Matrix (Fin n) (Fin n) ℝ)
        (d : Fin n → ℝ) (hT : Tᵀ * T = 1)
        (hD : D = T * Matrix.diagonal d * Tᵀ) :
        x ⬝ᵥ D *ᵥ x = ∑ j, d j * ((Tᵀ *ᵥ x) j * (Tᵀ *ᵥ x) j) ∧
        x ⬝ᵥ x = ∑ j, (Tᵀ *ᵥ x) j * (Tᵀ *ᵥ x) j := by
      constructor
      · rw [hD, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        unfold dotProduct
        simp only [Matrix.mulVec_diagonal]
        apply Finset.sum_congr rfl
        intro j _
        ring
      · have hTT : T * Tᵀ = 1 :=
          (Matrix.mul_eq_one_comm_of_card_eq (Fin n) (Fin n) ℝ rfl).mp hT
        change x ⬝ᵥ x = (Tᵀ *ᵥ x) ⬝ᵥ (Tᵀ *ᵥ x)
        calc
          x ⬝ᵥ x = x ⬝ᵥ (T *ᵥ (Tᵀ *ᵥ x)) := by
            rw [Matrix.mulVec_mulVec, hTT, Matrix.one_mulVec]
          _ = (Tᵀ *ᵥ x) ⬝ᵥ (Tᵀ *ᵥ x) := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose T x]
    obtain ⟨hBq, hPq⟩ := hRay B P l hP hB
    obtain ⟨hCq, hRq⟩ := hRay C R m hR hC
    have hLower : l i * (x ⬝ᵥ x) ≤ x ⬝ᵥ B *ᵥ x := by
      rw [hPq, hBq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j ≤ i
      · exact mul_le_mul_of_nonneg_right (hl hj) (mul_self_nonneg _)
      · simp [hxP j (lt_of_not_ge hj)]
    have hUpper : x ⬝ᵥ C *ᵥ x ≤ m i * (x ⬝ᵥ x) := by
      rw [hRq, hCq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : i ≤ j
      · exact mul_le_mul_of_nonneg_right (hm hj) (mul_self_nonneg _)
      · simp [hxR j (lt_of_not_ge hj)]
    have hNorm : (x ⬝ᵥ B *ᵥ x) - (x ⬝ᵥ C *ᵥ x) ≤ ‖B - C‖ * (x ⬝ᵥ x) := by
      let u := (EuclideanSpace.equiv (Fin n) ℝ).symm x
      let v := (EuclideanSpace.equiv (Fin n) ℝ).symm ((B - C) *ᵥ x)
      have hInner (a b : Fin n → ℝ) :
          inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm a)
            ((EuclideanSpace.equiv (Fin n) ℝ).symm b) = a ⬝ᵥ b := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        change b ⬝ᵥ star a = a ⬝ᵥ b
        simp [dotProduct, mul_comm]
      have huu : inner ℝ u u = x ⬝ᵥ x := hInner x x
      have huv : inner ℝ u v = x ⬝ᵥ (B - C) *ᵥ x := hInner x _
      have hv : ‖v‖ ≤ ‖B - C‖ * ‖u‖ := Matrix.l2_opNorm_mulVec (B - C) u
      rw [← dotProduct_sub, ← Matrix.sub_mulVec, ← huv, ← huu,
        real_inner_self_eq_norm_mul_norm]
      calc
        inner ℝ u v ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
        _ ≤ ‖u‖ * (‖B - C‖ * ‖u‖) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ = ‖B - C‖ * (‖u‖ * ‖u‖) := by ring
    apply le_of_mul_le_mul_right _ hpos
    rw [sub_mul]
    linarith only [hLower, hUpper, hNorm]
  apply abs_le.mpr
  constructor
  · have h := oneSide Astar A lamStar lam Qstar Q hEigStar hEig
    rw [norm_sub_rev Astar A] at h
    linarith only [h]
  · exact oneSide A Astar lam lamStar Q Qstar hEig hEigStar
  /- @proof-region region.target-node.session.cd1bfc2b3b7fb16b end -/

end Statlib.Imported

