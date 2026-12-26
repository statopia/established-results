import ProverJobs.job_paper_ed50745a2f304546bb7f678c2f40461a.Vocabulary
import ProverJobs.job_paper_ed50745a2f304546bb7f678c2f40461a.Base

open scoped BigOperators
open MeasureTheory
open Statlib.Imported
open Statlib.Imported.MaskedTent
open Statlib.Imported.MaskedTent.ReLUNet
open MaskedTent

open scoped BigOperators
open MeasureTheory
noncomputable section
namespace Statlib.Imported
open MaskedTent

set_option autoImplicit false in
theorem merge_split_affine_c273b1d5 : ∀ (n p m q o : ℕ) (hn : 0 < n) (hp : 0 < p) (hm : 0 < m)
    (hq : 0 < q) (ho : 0 < o) (K : ℝ) (hK : 0 ≤ K)
    (U : Matrix (Fin p) (Fin n) ℝ) (a : Fin p → ℝ)
    (A : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ)
    (V : Matrix (Fin q) (Fin m) ℝ) (e : Fin q → ℝ)
    (R : Matrix (Fin o) (Fin q) ℝ) (r : Fin o → ℝ)
    (hUA : ∀ J : Finset (Fin p),
      (∀ i j : Fin p, i ∈ J → j ∈ J → i ≠ j → (U i, a i) ≠ (-U j, -a j)) →
      (∀ xi : Fin n → ℝ,
        (∑ i ∈ J, (Matrix.mulVec U xi i) ^ 2) ≤ K ^ 2 * (∑ j : Fin n, (xi j) ^ 2)) ∧
      (∀ eta : Fin p → ℝ, (∀ j : Fin p, j ∉ J → eta j = 0) →
        (∑ i : Fin m, (Matrix.mulVec A eta i) ^ 2) ≤ ∑ j : Fin p, (eta j) ^ 2))
    (hVR : ∀ I : Finset (Fin q),
      (∀ i j : Fin q, i ∈ I → j ∈ I → i ≠ j → (V i, e i) ≠ (-V j, -e j)) →
      (∀ zeta : Fin m → ℝ,
        (∑ i ∈ I, (Matrix.mulVec V zeta i) ^ 2) ≤ ∑ j : Fin m, (zeta j) ^ 2) ∧
      (∀ theta : Fin q → ℝ, (∀ j : Fin q, j ∉ I → theta j = 0) →
        (∑ i : Fin o, (Matrix.mulVec R theta i) ^ 2) ≤ ∑ j : Fin q, (theta j) ^ 2)),
    ∃ N : MaskedTent.ReLUNet n o 2,
      N.p 0 = n ∧ N.p 1 = p ∧ N.p 2 = q ∧ N.p 3 = o ∧ N.ssnp ≤ K ∧
      ∀ xi : Fin n → ℝ,
        let hidden1 : Fin p → ℝ := fun i => MaskedTent.relu (Matrix.mulVec U xi i + a i)
        let middle : Fin m → ℝ := Matrix.mulVec A hidden1 + b
        let hidden2 : Fin q → ℝ := fun i => MaskedTent.relu (Matrix.mulVec V middle i + e i)
        N.eval xi = Matrix.mulVec R hidden2 + r := by
  /- @proof-region region.target-node.session.25ac1fe005155f6c begin -/
  classical
  intro n p m q o hn hp hm hq ho K hK U a A b V e R r hUA hVR
  let widths : ℕ → ℕ := fun | 0 => n | 1 => p | 2 => q | _ => o
  let W : (t : ℕ) → Matrix (Fin (widths (t + 1))) (Fin (widths t)) ℝ :=
    fun | 0 => U | 1 => V * A | 2 => R | _ => 0
  let B : (t : ℕ) → Fin (widths (t + 1)) → ℝ :=
    fun | 0 => a | 1 => V.mulVec b + e | 2 => r | _ => 0
  let N : MaskedTent.ReLUNet n o 2 :=
    { p := widths
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := by
        rintro ⟨k, hk⟩
        change k < 4 at hk
        interval_cases k <;> assumption
      weight := fun k => W k.val
      bias := fun k => B k.val }
  have allowed1 (J : Finset (Fin p)) (hJ : N.admissible 1 J) :
      ∀ i j : Fin p, i ∈ J → j ∈ J → i ≠ j → (U i, a i) ≠ (-U j, -a j) := by
    simpa [ReLUNet.admissible, N, W, B] using hJ
  have allowed2 (I : Finset (Fin q)) (hI : N.admissible 2 I) :
      ∀ i j : Fin q, i ∈ I → j ∈ I → i ≠ j → (V i, e i) ≠ (-V j, -e j) := by
    have hh : ∀ i j : Fin q, i ∈ I → j ∈ I → i ≠ j →
        ((V * A) i, (V.mulVec b + e) i) ≠ (-(V * A) j, -(V.mulVec b + e) j) := by
      simpa [ReLUNet.admissible, N, W, B] using hI
    intro i j hi hj hij heq
    have hw (k : Fin m) : V i k = - V j k :=
      congrFun (congrArg Prod.fst heq) k
    have hb : e i = -e j := congrArg Prod.snd heq
    apply hh i j hi hj hij
    apply Prod.ext
    · funext k
      change (V * A) i k = - (V * A) j k
      simp only [Matrix.mul_apply, hw, neg_mul, Finset.sum_neg_distrib]
    · change V.mulVec b i + e i = -(V.mulVec b j + e j)
      have hv : V.mulVec b i = -V.mulVec b j := by
        change (∑ k : Fin m, V i k * b k) = -(∑ k : Fin m, V j k * b k)
        simp only [hw, neg_mul, Finset.sum_neg_distrib]
      rw [hv, hb]
      ring
  have eval_eq (xi : Fin n → ℝ) :
      N.eval xi = R.mulVec (fun i => MaskedTent.relu
        (V.mulVec (A.mulVec (fun j => MaskedTent.relu (U.mulVec xi j + a j)) + b) i + e i)) + r := by
    let x : Fin p → ℝ := fun j => MaskedTent.relu (U.mulVec xi j + a j)
    change R.mulVec (fun i => MaskedTent.relu ((V * A).mulVec x i + (V.mulVec b i + e i))) + r =
      R.mulVec (fun i => MaskedTent.relu (V.mulVec (A.mulVec x + b) i + e i)) + r
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    congr 2
    funext i
    change MaskedTent.relu ((V * A).mulVec x i + (V.mulVec b i + e i)) =
      MaskedTent.relu (((V * A).mulVec x i + V.mulVec b i) + e i)
    rw [add_assoc]
  have sub_le (k : Fin 3) (I : Finset (Fin (N.p (k.val + 1))))
      (J : Finset (Fin (N.p k.val))) (C : ℝ) (hC : 0 ≤ C)
      (h : ∀ y : Fin (N.p k.val) → ℝ, (∀ j ∉ J, y j = 0) →
        (∑ i ∈ I, ((N.weight k).mulVec y i) ^ 2) ≤ C ^ 2 * ∑ j, (y j) ^ 2) :
      N.submatrixNorm k I J ≤ C := by
    unfold ReLUNet.submatrixNorm
    split_ifs with hEmpty
    · exact hC
    let S := (N.weight k).submatrix
      (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)
    let T := (Matrix.toEuclideanLin S).toContinuousLinearMap
    change ‖T‖ ≤ C
    apply ContinuousLinearMap.opNorm_le_bound T hC
    intro x
    let y : Fin (N.p k.val) → ℝ := fun j => if hj : j ∈ J then x.ofLp ⟨j, hj⟩ else 0
    have hy (j : Fin (N.p k.val)) (hj : j ∉ J) : y j = 0 := by
      simp [y, hj]
    have hy' (j : {j // j ∈ J}) : y j.val = x.ofLp j := by
      simp [y, j.property]
    have sumJ (f : Fin (N.p k.val) → ℝ) (hf : ∀ j ∉ J, f j = 0) :
        (∑ j, f j) = ∑ j : {j // j ∈ J}, f j.val := by
      rw [← Finset.sum_subset (show J ⊆ Finset.univ from fun _ _ => Finset.mem_univ _) (fun j _ hj => hf j hj)]
      exact Finset.sum_subtype J (fun _ => Iff.rfl) f
    have hx : ‖x‖ ^ 2 = ∑ j, (y j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, sumJ (fun j => (y j) ^ 2) (by simp +contextual [hy])]
      simp only [hy', Real.norm_eq_abs, sq_abs]
    have hmul (i : {i // i ∈ I}) : S.mulVec x.ofLp i = (N.weight k).mulVec y i.val := by
      change (∑ j : {j // j ∈ J}, N.weight k i.val j.val * x.ofLp j) =
        ∑ j, N.weight k i.val j * y j
      rw [sumJ _ (by simp +contextual [hy])]
      simp only [hy']
    have hTx : ‖T x‖ ^ 2 = ∑ i ∈ I, ((N.weight k).mulVec y i) ^ 2 := by
      have hsum : (∑ i ∈ I, ((N.weight k).mulVec y i) ^ 2) =
          ∑ i : {i // i ∈ I}, ((N.weight k).mulVec y i.val) ^ 2 :=
        Finset.sum_subtype I (fun _ => Iff.rfl) _
      rw [EuclideanSpace.norm_sq_eq, hsum]
      change (∑ i : {i // i ∈ I}, ‖(S.mulVec x.ofLp) i‖ ^ 2) = _
      simp only [Real.norm_eq_abs, sq_abs, hmul]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [mul_pow, hx, hTx]
    exact h y hy
  have layer_le (k : Fin 3) (C : ℝ)
      (h0 : ∃ (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))),
        N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧ N.submatrixNorm k I J = 0)
      (h : ∀ I J, N.admissible (k.val + 1) I → N.admissible k.val J →
        N.submatrixNorm k I J ≤ C) : 0 ≤ N.layerSSNP k ∧ N.layerSSNP k ≤ C := by
    unfold ReLUNet.layerSSNP
    have hz : (0 : ℝ) ∈ {s : ℝ | ∃ (I : Finset (Fin (N.p (k.val + 1))))
        (J : Finset (Fin (N.p k.val))), N.admissible (k.val + 1) I ∧
          N.admissible k.val J ∧ s = N.submatrixNorm k I J} := by
      obtain ⟨I, J, hI, hJ, hz⟩ := h0
      exact ⟨I, J, hI, hJ, hz.symm⟩
    have hub : ∀ s ∈ {s : ℝ | ∃ (I : Finset (Fin (N.p (k.val + 1))))
        (J : Finset (Fin (N.p k.val))), N.admissible (k.val + 1) I ∧
          N.admissible k.val J ∧ s = N.submatrixNorm k I J}, s ≤ C := by
      rintro s ⟨I, J, hI, hJ, rfl⟩
      exact h I J hI hJ
    exact ⟨le_csSup ⟨C, hub⟩ hz, csSup_le ⟨0, hz⟩ hub⟩
  have L0 : 0 ≤ N.layerSSNP 0 ∧ N.layerSSNP 0 ≤ K := by
    apply layer_le 0 K
    · refine ⟨∅, Finset.univ, ?_, rfl, ?_⟩
      · simp [ReLUNet.admissible]
      · simp [ReLUNet.submatrixNorm]
    · intro I J hI hJ
      exact sub_le 0 I J K hK (fun y _ => (hUA I (allowed1 I hI)).1 y)
  have L1 : 0 ≤ N.layerSSNP 1 ∧ N.layerSSNP 1 ≤ 1 := by
    apply layer_le 1 1
    · refine ⟨∅, ∅, ?_, ?_, ?_⟩
      · simp [ReLUNet.admissible]
      · simp [ReLUNet.admissible]
      · simp [ReLUNet.submatrixNorm]
    · intro I J hI hJ
      apply sub_le 1 I J 1 (by norm_num)
      intro y hy
      change (∑ i ∈ I, ((V * A).mulVec y i) ^ 2) ≤ (1 : ℝ) ^ 2 * ∑ j, (y j) ^ 2
      rw [← Matrix.mulVec_mulVec, one_pow, one_mul]
      exact ((hVR I (allowed2 I hI)).1 (A.mulVec y)).trans ((hUA J (allowed1 J hJ)).2 y hy)
  have L2 : 0 ≤ N.layerSSNP 2 ∧ N.layerSSNP 2 ≤ 1 := by
    apply layer_le 2 1
    · refine ⟨Finset.univ, ∅, ?_, ?_, ?_⟩
      · simp [ReLUNet.admissible]
      · simp [ReLUNet.admissible]
      · simp [ReLUNet.submatrixNorm]
    · intro I J hI hJ
      change I = Finset.univ at hI
      subst I
      apply sub_le 2 Finset.univ J 1 (by norm_num)
      intro y hy
      change (∑ i : Fin o, (R.mulVec y i) ^ 2) ≤ (1 : ℝ) ^ 2 * ∑ j, (y j) ^ 2
      rw [one_pow, one_mul]
      exact (hVR J (allowed2 J hJ)).2 y hy
  refine ⟨N, rfl, rfl, rfl, rfl, ?_, eval_eq⟩
  have hp01 : N.layerSSNP 0 * N.layerSSNP 1 ≤ K := by
    simpa only [mul_one] using mul_le_mul L0.2 L1.2 L1.1 hK
  have hp012 : (N.layerSSNP 0 * N.layerSSNP 1) * N.layerSSNP 2 ≤ K := by
    simpa only [mul_one] using mul_le_mul hp01 L2.2 L2.1 hK
  unfold ReLUNet.ssnp
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero,
    mul_one, ← mul_assoc]
  exact hp012
  /- @proof-region region.target-node.session.25ac1fe005155f6c end -/

end Statlib.Imported

end
