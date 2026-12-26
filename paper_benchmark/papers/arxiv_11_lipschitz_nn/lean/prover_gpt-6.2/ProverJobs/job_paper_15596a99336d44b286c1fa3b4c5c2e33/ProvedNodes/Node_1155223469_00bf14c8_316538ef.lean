import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem split_affine_coordinate_wiring_00bf14c8 : ∀ (d e r : ℕ) (hd : 0 < d) (he : 0 < e)
    (f : Fin e → Option (Fin d))
    (hf : ∀ k : Fin d,
      ((Finset.univ : Finset (Fin e)).filter (fun j : Fin e => f j = some k)).card ≤ r),
    ∃ N : VectorReLUNet d e 0,
      N.width ≤ max d e ∧
      N.ssnp ≤ Real.sqrt (r : ℝ) ∧
      (∀ (layer : Fin 1) (i : Fin (N.p (layer.val + 1))), N.bias layer i = 0) ∧
      (∀ (x : Fin d → ℝ) (j : Fin e),
        N.eval x j = (match f j with | some k => x k | none => 0)) := by
  /- @proof-region region.target-node.session.4c3f1b936137ae09 begin -/
  classical
  intro d e r hd he f hf
  let p : ℕ → ℕ := fun k => if k = 0 then d else e
  let N : VectorReLUNet d e 0 :=
    { p := p
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := by
        intro k
        change 0 < (if k.val = 0 then d else e)
        split <;> assumption
      weight := fun k i j => if f (Fin.cast (by rw [Fin.val_eq_zero k]; rfl) i) =
        some (Fin.cast (by rw [Fin.val_eq_zero k]; rfl) j) then 1 else 0
      bias := fun _ _ => 0 }
  have hrow (x : Fin d → ℝ) (i : Fin e) :
      (∑ k : Fin d, if f i = some k then x k else 0) =
        (match f i with | some k => x k | none => 0) := by
    cases h : f i with
    | none => simp
    | some k => simpa using (Finset.sum_ite_eq Finset.univ k x)
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · apply Finset.sup_le
    intro k _
    change (if k.val = 0 then d else e) ≤ max d e
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  · rw [VectorReLUNet.ssnp, Fin.prod_univ_one]
    have hout (I : Finset (Fin e)) : N.admissible 1 I ↔ I = Finset.univ := by
      simp [VectorReLUNet.admissible]
    change sSup {a : ℝ | ∃ (I : Finset (Fin e)) (J : Finset (Fin d)),
      N.admissible 1 I ∧ N.admissible 0 J ∧ a = N.submatrixNorm 0 I J} ≤ _
    apply csSup_le
    · exact ⟨N.submatrixNorm 0 Finset.univ Finset.univ, Finset.univ, Finset.univ,
        (hout _).2 rfl, rfl, rfl⟩
    · rintro a ⟨I, J, hI, hJ, rfl⟩
      have hi : I = Finset.univ := (hout _).1 hI
      have hj : J = Finset.univ := hJ
      subst I
      subst J
      unfold VectorReLUNet.submatrixNorm
      split
      · exact Real.sqrt_nonneg _
      · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
        intro v
        apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
        rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        let D := {k : Fin d // k ∈ (Finset.univ : Finset (Fin d))}
        let E := {i : Fin e // i ∈ (Finset.univ : Finset (Fin e))}
        let ed : D ≃ Fin d := Equiv.subtypeUnivEquiv Finset.mem_univ
        let ee : E ≃ Fin e := Equiv.subtypeUnivEquiv Finset.mem_univ
        let x : Fin d → ℝ := fun k => v.ofLp (ed.symm k)
        let A : Matrix E D ℝ := fun i k => if f i.val = some k.val then 1 else 0
        change (∑ i : E, ‖((Matrix.toEuclideanLin A) v).ofLp i‖ ^ 2) ≤
          (r : ℝ) * ∑ k : D, ‖v.ofLp k‖ ^ 2
        have hv (i : E) : ((Matrix.toEuclideanLin A) v).ofLp i =
            (match f i.val with | some k => x k | none => 0) := by
          rw [Matrix.ofLp_toEuclideanLin_apply]
          change (∑ k : D, (if f i.val = some k.val then (1 : ℝ) else 0) * v.ofLp k) = _
          rw [← hrow x i.val]
          apply Finset.sum_equiv ed (fun _ => by simp)
          intro k _
          change (if f i.val = some (ed k) then (1 : ℝ) else 0) * v.ofLp k =
            if f i.val = some (ed k) then x (ed k) else 0
          simp [x, ite_mul]
        have hdSum : (∑ k : D, ‖v.ofLp k‖ ^ 2) = ∑ k : Fin d, x k ^ 2 := by
          apply Finset.sum_equiv ed (fun _ => by simp)
          intro k _
          simp [x, Real.norm_eq_abs, sq_abs]
        have heSum : (∑ i : E, ‖((Matrix.toEuclideanLin A) v).ofLp i‖ ^ 2) =
            ∑ i : Fin e, ∑ k : Fin d, if f i = some k then x k ^ 2 else 0 := by
          apply Finset.sum_equiv ee (fun _ => by simp)
          intro i _
          rw [hv, Real.norm_eq_abs, sq_abs, hrow (fun k => x k ^ 2)]
          change (match f i.val with | some k => x k | none => 0) ^ 2 =
            (match f i.val with | some k => x k ^ 2 | none => 0)
          cases f i.val <;> simp
        rw [hdSum, heSum, Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf k)) (by positivity)
  · intros
    rfl
  · intro x i
    change (∑ k : Fin d, (if f i = some k then (1 : ℝ) else 0) * x k) + 0 = _
    simpa only [add_zero, ite_mul, one_mul, zero_mul] using hrow x i
  /- @proof-region region.target-node.session.4c3f1b936137ae09 end -/

end

end Statlib.Imported
