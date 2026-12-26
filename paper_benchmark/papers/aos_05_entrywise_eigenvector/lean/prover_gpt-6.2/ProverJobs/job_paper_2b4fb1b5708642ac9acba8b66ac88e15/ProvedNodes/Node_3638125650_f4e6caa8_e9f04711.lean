import Lean
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Vocabulary
import ProverJobs.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Base

import Mathlib.Analysis.Matrix.Spectrum
import Statlib.HighDim.SpectralPerturbation.Eigenvalues

namespace PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15
open scoped BigOperators Matrix Matrix.Norms.L2Operator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma3 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma3))
open _root_.PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported.EigenvectorLemma3
open EigenvectorLemma3

open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EigenvectorLemma3 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EigenvectorLemma3))
open _root_.PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported.EigenvectorLemma3

set_option autoImplicit false in
theorem statopia_math_node_3638125650_f4e6caa8 : ∀ (n : ℕ) (hn : 1 ≤ n)
    (X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian),
    ∀ i : Fin n,
      |Statlib.HighDim.Vocabulary.sortedEigenvalues X hX i.rev -
        Statlib.HighDim.Vocabulary.sortedEigenvalues Y hY i.rev| ≤ ‖X - Y‖ := by
  /- @proof-region region.external.c9485e6ccfd565d04a87dcd868723f9c begin -/
  classical
  intro n hn X Y hX hY i
  let E := EuclideanSpace ℝ (Fin n)
  let ev (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :=
    Statlib.HighDim.Vocabulary.sortedEigenvalues A hA
  have ordered (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
      ∃ b : OrthonormalBasis (Fin n) ℝ E,
        ∀ j, Matrix.toEuclideanLin A (b j) = ev A hA j • b j := by
    obtain ⟨σ, hσ⟩ := Statlib.HighDim.SpectralPerturbation.sortedEigenvalues_perm A hA
    refine ⟨hA.eigenvectorBasis.reindex σ.symm, ?_⟩
    intro j
    rw [OrthonormalBasis.reindex_apply, Matrix.toEuclideanLin_apply]
    simp only [Equiv.symm_symm, hA.mulVec_eigenvectorBasis]
    rw [show ev A hA j = hA.eigenvalues (σ j) from hσ j]
    rfl
  have bound (A B : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
      (hB : B.IsHermitian) (k : Fin n) : ev A hA k - ev B hB k ≤ ‖A - B‖ := by
    obtain ⟨a, ha⟩ := ordered A hA
    obtain ⟨b, hb⟩ := ordered B hB
    let coord (c : OrthonormalBasis (Fin n) ℝ E) (j : Fin n) : E →ₗ[ℝ] ℝ :=
      (LinearMap.proj j).comp
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap.comp c.repr.toLinearEquiv.toLinearMap)
    let J := Fin k.val ⊕ Fin (n - (k.val + 1))
    let f : E →ₗ[ℝ] (J → ℝ) := LinearMap.pi (fun j =>
      match j with
      | Sum.inl l => coord a ⟨l.val, lt_trans l.isLt k.isLt⟩
      | Sum.inr l => coord b ⟨k.val + 1 + l.val, by have := l.isLt; have := k.isLt; omega⟩)
    have hdim : Module.finrank ℝ (J → ℝ) < Module.finrank ℝ E := by
      rw [(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).finrank_eq]
      simp only [Module.finrank_pi, J, Fintype.card_sum, Fintype.card_fin]
      have := k.isLt
      omega
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff f.ker).mp
      (LinearMap.ker_ne_bot_of_finrank_lt hdim)
    have hz := LinearMap.mem_ker.mp hv
    have hza (j : Fin n) (hj : ¬ k ≤ j) : (a.repr v).ofLp j = 0 := by
      have hj' : j.val < k.val := by rw [Fin.le_def] at hj; omega
      have hh := congrFun hz (Sum.inl ⟨j.val, hj'⟩)
      exact hh
    have hzb (j : Fin n) (hj : ¬ j ≤ k) : (b.repr v).ofLp j = 0 := by
      have hj' : k.val < j.val := by rw [Fin.le_def] at hj; omega
      have hlt : j.val - (k.val + 1) < n - (k.val + 1) := by have := j.isLt; omega
      have hh := congrFun hz (Sum.inr ⟨j.val - (k.val + 1), hlt⟩)
      change (b.repr v).ofLp ⟨k.val + 1 + (j.val - (k.val + 1)), _⟩ = 0 at hh
      have he : k.val + 1 + (j.val - (k.val + 1)) = j.val := by omega
      have he' : (⟨k.val + 1 + (j.val - (k.val + 1)), by rw [he]; exact j.isLt⟩ : Fin n) = j :=
        Fin.ext he
      rw [he'] at hh
      exact hh
    have quad (c : OrthonormalBasis (Fin n) ℝ E) (T : E →ₗ[ℝ] E) (d : Fin n → ℝ)
        (hd : ∀ j, T (c j) = d j • c j) :
        inner ℝ (T v) v = ∑ j, d j * ((c.repr v).ofLp j) ^ 2 := by
      calc
        inner ℝ (T v) v = inner ℝ (T (∑ j, (c.repr v).ofLp j • c j)) v := by
          rw [c.sum_repr]
        _ = ∑ j, d j * ((c.repr v).ofLp j) ^ 2 := by
          simp only [map_sum, map_smul, hd, sum_inner, real_inner_smul_left,
            ← c.repr_apply_apply]
          apply Finset.sum_congr rfl
          intro j _
          ring
    have parseval (c : OrthonormalBasis (Fin n) ℝ E) :
        ‖v‖ ^ 2 = ∑ j, ((c.repr v).ofLp j) ^ 2 := by
      have hh := quad c LinearMap.id (fun _ => 1) (fun _ => by simp)
      simpa [real_inner_self_eq_norm_sq] using hh
    have hlo : ev A hA k * ‖v‖ ^ 2 ≤ inner ℝ (Matrix.toEuclideanLin A v) v := by
      rw [parseval a, quad a _ _ ha, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : k ≤ j
      · exact mul_le_mul_of_nonneg_right
          (Statlib.HighDim.SpectralPerturbation.sortedEigenvalues_mono A hA hj) (sq_nonneg _)
      · simp [hza j hj]
    have hhi : inner ℝ (Matrix.toEuclideanLin B v) v ≤ ev B hB k * ‖v‖ ^ 2 := by
      rw [parseval b, quad b _ _ hb, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j ≤ k
      · exact mul_le_mul_of_nonneg_right
          (Statlib.HighDim.SpectralPerturbation.sortedEigenvalues_mono B hB hj) (sq_nonneg _)
      · simp [hzb j hj]
    have hop : ‖Matrix.toEuclideanLin (A - B) v‖ ≤ ‖A - B‖ * ‖v‖ := by
      rw [Matrix.toEuclideanLin_apply]
      exact Matrix.l2_opNorm_mulVec (A - B) v
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hv0))
    calc
      (ev A hA k - ev B hB k) * ‖v‖ ^ 2 ≤
          inner ℝ (Matrix.toEuclideanLin A v) v - inner ℝ (Matrix.toEuclideanLin B v) v := by
        rw [sub_mul]
        linarith only [hlo, hhi]
      _ = inner ℝ (Matrix.toEuclideanLin (A - B) v) v := by
        rw [map_sub]
        exact (inner_sub_left _ _ _).symm
      _ ≤ ‖Matrix.toEuclideanLin (A - B) v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ ‖A - B‖ * ‖v‖ ^ 2 := by
        rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hop (norm_nonneg _)
  change |ev X hX i.rev - ev Y hY i.rev| ≤ ‖X - Y‖
  rw [abs_le]
  refine ⟨?_, bound X Y hX hY i.rev⟩
  have h := bound Y X hY hX i.rev
  rw [norm_sub_rev Y X] at h
  linarith
  /- @proof-region region.external.c9485e6ccfd565d04a87dcd868723f9c end -/

end Statlib.Imported

