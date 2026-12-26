import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Vocabulary
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem scalar_output_scale_ssnp_a73dd249 : ∀ (d L : ℕ) (N : ReLUNet d L) (b : ℝ) (hb : 0 ≤ b),
    ∃ M : ReLUNet d L, M.p = N.p ∧
      (∀ x : Fin d → ℝ, M.eval x = b * N.eval x) ∧
      M.ssnp = b * N.ssnp := by
  /- @proof-region region.target-node.session.631514372f772d97 begin -/
  classical
  intro d L N b hb
  let M : ReLUNet d L := { N with
    weight := fun k => if k.val = L then b • N.weight k else N.weight k
    bias := fun k => if k.val = L then b • N.bias k else N.bias k }
  have hw (k : Fin (L + 1)) (hk : k.val < L) : M.weight k = N.weight k := by
    simp [M, ne_of_lt hk]
  have hB (k : Fin (L + 1)) (hk : k.val < L) : M.bias k = N.bias k := by
    simp [M, ne_of_lt hk]
  have hwLast : M.weight (Fin.last L) = b • N.weight (Fin.last L) := by
    simp [M, Fin.val_last]
  have hBLast : M.bias (Fin.last L) = b • N.bias (Fin.last L) := by
    simp [M, Fin.val_last]
  have hhidden (x : Fin d → ℝ) (j : ℕ) (hj : j ≤ L) :
      M.hiddenEval x j hj = N.hiddenEval x j hj := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < L := by omega
      simp only [ReLUNet.hiddenEval, ReLUNet.affine, ih (Nat.le_of_lt hj')]
      rw [hw _ hj', hB _ hj']
  have hadm (j : ℕ) (I : Finset (Fin (N.p j))) : M.admissible j I ↔ N.admissible j I := by
    cases j with
    | zero => rfl
    | succ j =>
      by_cases hj : j < L
      · simp only [ReLUNet.admissible, dif_pos hj]
        rw [hw ⟨j, by omega⟩ hj, hB ⟨j, by omega⟩ hj]
      · simp only [ReLUNet.admissible, dif_neg hj]
  have hsub (k : Fin (L + 1)) (hk : k.val < L)
      (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))) :
      M.submatrixNorm k I J = N.submatrixNorm k I J := by
    unfold ReLUNet.submatrixNorm
    rw [hw k hk]
  have hsubLast (I : Finset (Fin (N.p (L + 1)))) (J : Finset (Fin (N.p L))) :
      M.submatrixNorm (Fin.last L) I J = b * N.submatrixNorm (Fin.last L) I J := by
    unfold ReLUNet.submatrixNorm
    rw [hwLast]
    by_cases h : I = ∅ ∨ J = ∅
    · simp [h]
    · let A := (N.weight (Fin.last L)).submatrix
          (fun i : {i : Fin (N.p (L + 1)) // i ∈ I} => i.val)
          (fun j : {j : Fin (N.p L) // j ∈ J} => j.val)
      have hmap : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (b • A)) =
          b • LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) := by
        apply ContinuousLinearMap.ext
        intro x
        rw [map_smul Matrix.toEuclideanLin]
        rfl
      simp only [if_neg h, Matrix.submatrix_smul]
      change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (b • A))‖ =
        b * ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖
      rw [hmap, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  refine ⟨M, rfl, ?_, ?_⟩
  · intro x
    change M.affine (Fin.last L) (M.hiddenEval x L le_rfl) _ =
      b * N.affine (Fin.last L) (N.hiddenEval x L le_rfl) _
    rw [hhidden]
    change M.affine (Fin.last L) (N.hiddenEval x L le_rfl)
      (Fin.cast N.outputWidth.symm (0 : Fin 1)) = _
    simp only [ReLUNet.affine, hwLast, hBLast, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]
    rfl
  · let S (k : Fin (L + 1)) : Set ℝ :=
      {a | ∃ (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))),
        N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧ a = N.submatrixNorm k I J}
    let T (k : Fin (L + 1)) : Set ℝ :=
      {a | ∃ (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))),
        M.admissible (k.val + 1) I ∧ M.admissible k.val J ∧ a = M.submatrixNorm k I J}
    have hSel (j : ℕ) (hj : j < L + 2) : ∃ I, N.admissible j I := by
      cases j with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ j =>
        by_cases hj' : j < L
        · let i : Fin (N.p (j + 1)) := ⟨0, N.positiveWidth ⟨j + 1, hj⟩⟩
          refine ⟨{i}, ?_⟩
          simp only [ReLUNet.admissible, dif_pos hj', Finset.mem_singleton]
          intro u v hu hv huv
          exact (huv (hu.trans hv.symm)).elim
        · refine ⟨Finset.univ, ?_⟩
          simp only [ReLUNet.admissible, dif_neg hj']
    have hSne (k : Fin (L + 1)) : (S k).Nonempty := by
      obtain ⟨I, hI⟩ := hSel (k.val + 1) (by omega)
      obtain ⟨J, hJ⟩ := hSel k.val (by omega)
      exact ⟨N.submatrixNorm k I J, I, J, hI, hJ, rfl⟩
    have hSfin (k : Fin (L + 1)) : (S k).Finite := by
      let f : Finset (Fin (N.p (k.val + 1))) × Finset (Fin (N.p k.val)) → ℝ :=
        fun q => N.submatrixNorm k q.1 q.2
      apply (Set.finite_range f).subset
      intro a ha
      obtain ⟨I, J, _, _, rfl⟩ := ha
      exact ⟨(I, J), rfl⟩
    have hLayer (k : Fin (L + 1)) (hk : k.val < L) : M.layerSSNP k = N.layerSSNP k := by
      change sSup (T k) = sSup (S k)
      congr 1
      ext a
      change (∃ I J, M.admissible (k.val + 1) I ∧ M.admissible k.val J ∧
          a = M.submatrixNorm k I J) ↔ _
      simp only [hadm, hsub k hk]
      rfl
    have hLayerLast : M.layerSSNP (Fin.last L) = b * N.layerSSNP (Fin.last L) := by
      let k := Fin.last L
      change sSup (T k) = b * sSup (S k)
      obtain ⟨I, J, hI, hJ, he⟩ := (hSne k).csSup_mem (hSfin k)
      have hmax : b * sSup (S k) ∈ T k := by
        refine ⟨I, J, (hadm _ _).2 hI, (hadm _ _).2 hJ, ?_⟩
        rw [he, hsubLast]
      have hub : ∀ a ∈ T k, a ≤ b * sSup (S k) := by
        intro a ha
        obtain ⟨I', J', hI', hJ', ha'⟩ := ha
        rw [ha', hsubLast]
        apply mul_le_mul_of_nonneg_left _ hb
        exact le_csSup (hSfin k).bddAbove
          ⟨I', J', (hadm _ _).1 hI', (hadm _ _).1 hJ', rfl⟩
      exact le_antisymm (csSup_le ⟨_, hmax⟩ hub) (le_csSup ⟨_, hub⟩ hmax)
    unfold ReLUNet.ssnp
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, hLayerLast]
    have hProd : (∏ k : Fin L, M.layerSSNP k.castSucc) =
        ∏ k : Fin L, N.layerSSNP k.castSucc := by
      apply Finset.prod_congr rfl
      intro k _
      exact hLayer k.castSucc k.isLt
    rw [hProd]
    ring
  /- @proof-region region.target-node.session.631514372f772d97 end -/

end Statlib.Imported
