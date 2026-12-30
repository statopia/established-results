import Lean
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Vocabulary
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Base

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Operator.Basic

namespace PaperProofTasks.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.HighDim.MatrixAnalysis (frobeniusNorm singularValues)

set_option autoImplicit false in
theorem statopia_math_node_3741808677_4f73b988 : ∀ (n : ℕ) (_hn : 1 ≤ n)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin n),
    |hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) -
      hB.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (A - B)‖ := by
  /- @proof-region region.external.814fe40fa1adcb5b97513d4bbff3b787 begin -/
  intro n hn A B hA hB j
  classical
  have oneSide : ∀ (C D : Matrix (Fin n) (Fin n) ℂ)
      (hC : C.IsHermitian) (hD : D.IsHermitian),
      hC.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) -
        hD.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j) ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (C - D)‖ := by
    intro C D hC hD
    let V := EuclideanSpace ℂ (Fin n)
    let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
    let e₀ : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (by simp)
    let f : Fin n ≃ Fin n := (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans e₀
    let b (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) :
        OrthonormalBasis (Fin n) ℂ V := hM.eigenvectorBasis.reindex f.symm
    let l (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) (i : Fin n) :=
      hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)
    have hanti (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) : Antitone (l M hM) := by
      intro i k hik
      exact hM.eigenvalues₀_antitone hik
    have hev (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) (i : Fin n) :
        T M (b M hM i) = (l M hM i : ℂ) • b M hM i := by
      change T M ((hM.eigenvectorBasis.reindex f.symm) i) =
        (l M hM i : ℂ) • (hM.eigenvectorBasis.reindex f.symm) i
      simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
      apply WithLp.ofLp_injective 2
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) M
        (hM.eigenvectorBasis (f i))).ofLp = _
      rw [Matrix.ofLp_toEuclideanCLM, hM.mulVec_eigenvectorBasis]
      have hl : hM.eigenvalues (f i) = l M hM i := by
        change hM.eigenvalues₀ (e₀.symm (e₀ (Fin.cast (Fintype.card_fin n).symm i))) = _
        simp [l]
      rw [hl]
      rfl
    let U : Submodule ℂ V := Submodule.span ℂ (Set.range (fun i : Set.Iic j => b C hC i))
    let W : Submodule ℂ V := Submodule.span ℂ (Set.range (fun i : Set.Ici j => b D hD i))
    have hU : Module.finrank ℂ U = j.val + 1 := by
      change Module.finrank ℂ ↥(Submodule.span ℂ (Set.range (fun i : Set.Iic j => b C hC i))) = _
      rw [finrank_span_eq_card, Fintype.card_Iic, Fin.card_Iic]
      exact (b C hC).toBasis.linearIndependent.comp _ Subtype.val_injective
    have hW : Module.finrank ℂ W = n - j.val := by
      change Module.finrank ℂ ↥(Submodule.span ℂ (Set.range (fun i : Set.Ici j => b D hD i))) = _
      rw [finrank_span_eq_card, Fintype.card_Ici, Fin.card_Ici]
      exact (b D hD).toBasis.linearIndependent.comp _ Subtype.val_injective
    have dimV : Module.finrank ℂ V = n := by
      rw [Module.finrank_eq_card_basis (b C hC).toBasis, Fintype.card_fin]
    have hUW : U ⊓ W ≠ ⊥ := by
      intro heq
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
      have hle := Submodule.finrank_le (U ⊔ W)
      rw [hU, hW, heq, finrank_bot] at hsum
      rw [dimV] at hle
      have hj := j.isLt
      omega
    obtain ⟨x, hxUW, hxne⟩ := (Submodule.ne_bot_iff (U ⊓ W)).mp hUW
    obtain ⟨hxU, hxW⟩ := Submodule.mem_inf.mp hxUW
    have zeroCoord (a : OrthonormalBasis (Fin n) ℂ V) (S : Set (Fin n))
        {y : V} (hy : y ∈ Submodule.span ℂ (Set.range (fun i : S => a i)))
        (i : Fin n) (hi : i ∉ S) : (a.repr y).ofLp i = 0 := by
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        have hik : i ≠ k.val := fun he => hi (he.symm ▸ k.property)
        rw [OrthonormalBasis.repr_self, EuclideanSpace.single_apply, if_neg hik]
      | zero => simp
      | add y z hy hz hy' hz' =>
        simp only [OrthonormalBasis.repr_apply_apply] at hy' hz' ⊢
        rw [inner_add_right, hy', hz', add_zero]
      | smul c y hy hy' =>
        simp only [OrthonormalBasis.repr_apply_apply] at hy' ⊢
        rw [inner_smul_right, hy', mul_zero]
    let w (a : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) := ‖(a.repr x).ofLp i‖ ^ 2
    have hw (a : OrthonormalBasis (Fin n) ℂ V) : ∑ i, w a i = ‖x‖ ^ 2 := by
      change (∑ i, ‖(a.repr x).ofLp i‖ ^ 2) = ‖x‖ ^ 2
      rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
    have hquad (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) :
        (inner ℂ x (T M x)).re = ∑ i, l M hM i * w (b M hM) i := by
      let a := b M hM
      let c (i : Fin n) := (a.repr x).ofLp i
      have hTx : T M x = ∑ i, c i • ((l M hM i : ℂ) • a i) := by
        calc
          T M x = T M (∑ i, c i • a i) := congrArg (T M) (a.sum_repr x).symm
          _ = _ := by simp only [map_sum, map_smul, a, hev]
      have hpair (i : Fin n) : inner ℂ x (a i) = (starRingEnd ℂ) (c i) := by
        rw [show c i = inner ℂ (a i) x from a.repr_apply_apply x i, inner_conj_symm]
      rw [hTx, inner_sum]
      change Complex.reLm (∑ i, inner ℂ x (c i • ((l M hM i : ℂ) • a i))) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_smul_right, inner_smul_right, hpair]
      rw [show c i * ((l M hM i : ℂ) * (starRingEnd ℂ) (c i)) =
        (l M hM i : ℂ) * (c i * (starRingEnd ℂ) (c i)) from mul_left_comm _ _ _]
      rw [RCLike.mul_conj]
      change (((l M hM i : ℂ) * (‖c i‖ : ℂ) ^ 2)).re = _
      simp [← Complex.ofReal_pow, ← Complex.ofReal_mul, w, c, a]
    have lower : l C hC j * ‖x‖ ^ 2 ≤ (inner ℂ x (T C x)).re := by
      rw [hquad C hC, ← hw (b C hC), Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ≤ j
      · exact mul_le_mul_of_nonneg_right (hanti C hC hi) (sq_nonneg _)
      · have hz := zeroCoord (b C hC) (Set.Iic j) hxU i hi
        simp [w, hz]
    have upper : (inner ℂ x (T D x)).re ≤ l D hD j * ‖x‖ ^ 2 := by
      rw [hquad D hD, ← hw (b D hD), Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : j ≤ i
      · exact mul_le_mul_of_nonneg_right (hanti D hD hi) (sq_nonneg _)
      · have hz := zeroCoord (b D hD) (Set.Ici j) hxW i hi
        simp [w, hz]
    have hsub : (inner ℂ x (T (C - D) x)).re =
        (inner ℂ x (T C x)).re - (inner ℂ x (T D x)).re := by
      rw [map_sub, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
    change l C hC j - l D hD j ≤ ‖T (C - D)‖
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hxne))
    calc
      (l C hC j - l D hD j) * ‖x‖ ^ 2 ≤ (inner ℂ x (T (C - D) x)).re := by
        rw [sub_mul, hsub]
        exact sub_le_sub lower upper
      _ ≤ ‖x‖ * ‖T (C - D) x‖ := by
        simpa only [RCLike.re_to_complex] using
          (re_inner_le_norm (𝕜 := ℂ) x (T (C - D) x))
      _ ≤ ‖x‖ * (‖T (C - D)‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((T (C - D)).le_opNorm x) (norm_nonneg _)
      _ = ‖T (C - D)‖ * ‖x‖ ^ 2 := by ring
  apply abs_sub_le_iff.mpr
  refine ⟨oneSide A B hA hB, ?_⟩
  have hneg : B - A = -(A - B) := by abel
  simpa only [hneg, map_neg, norm_neg] using oneSide B A hB hA
  /- @proof-region region.external.814fe40fa1adcb5b97513d4bbff3b787 end -/

end Statlib.Imported

