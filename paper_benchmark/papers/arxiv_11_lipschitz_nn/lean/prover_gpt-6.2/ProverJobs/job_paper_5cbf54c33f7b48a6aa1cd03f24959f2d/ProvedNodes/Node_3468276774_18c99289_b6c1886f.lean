import ProverJobs.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.Vocabulary
import ProverJobs.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem parallel_binary_copies_18c99289 : ∀ (B n W : ℕ) (hB : 1 ≤ B) (hn : 1 ≤ n)
    (N : ReLUNet 2 B) (hwidth : ∀ k : Fin (B + 2), N.p k.val ≤ W),
    ∃ M : VectorReLUNet (2 * n) n B,
      (∀ k : Fin (B + 2), M.p k.val ≤ n * W) ∧
      M.ssnp ≤ N.ssnp ∧
      (∀ a : Fin (2 * n) → ℝ,
        M.eval a = fun j : Fin n =>
          N.eval (fun i : Fin 2 => a ⟨2 * j.val + i.val, by
            have hj := j.isLt
            have hi := i.isLt
            omega⟩)) := by
  /- @proof-region region.target-node.session.5ebfe82511c38671 begin -/
  classical
  intro B n W hB hn N hwidth
  let e (l : ℕ) : Fin n × Fin (N.p l) ≃ Fin (n * N.p l) := finProdFinEquiv
  have he (l : ℕ) (j : Fin n) (i : Fin (N.p l)) :
      (e l (j, i)).val = N.p l * j.val + i.val := by
    first | rfl | exact Nat.add_comm _ _ | exact congrArg (· + i.val) (Nat.mul_comm _ _) | (dsimp [e, finProdFinEquiv]; ac_rfl)
  let M : VectorReLUNet (2 * n) n B :=
    { p := fun l => n * N.p l
      inputWidth := by rw [N.inputWidth, Nat.mul_comm]
      outputWidth := by rw [N.outputWidth, Nat.mul_one]
      positiveWidth := fun k => Nat.mul_pos (by omega) (N.positiveWidth k)
      weight := fun k r c =>
        let r' := (e (k.val + 1)).symm r
        let c' := (e k.val).symm c
        if r'.1 = c'.1 then N.weight k r'.2 c'.2 else 0
      bias := fun k r => N.bias k ((e (k.val + 1)).symm r).2 }
  have hw (k : Fin (B + 1)) (a b : Fin n) (i : Fin (N.p (k.val + 1)))
      (j : Fin (N.p k.val)) :
      M.weight k (e (k.val + 1) (a, i)) (e k.val (b, j)) =
        if a = b then N.weight k i j else 0 := by
    simp [M]
  have hb (k : Fin (B + 1)) (a : Fin n) (i : Fin (N.p (k.val + 1))) :
      M.bias k (e (k.val + 1) (a, i)) = N.bias k i := by
    simp [M]
  have haff (k : Fin (B + 1)) (z : Fin (M.p k.val) → ℝ) (a : Fin n)
      (i : Fin (N.p (k.val + 1))) :
      M.affine k z (e (k.val + 1) (a, i)) =
        N.affine k (fun j => z (e k.val (a, j))) i := by
    unfold VectorReLUNet.affine ReLUNet.affine
    rw [hb]
    congr 1
    rw [← Fintype.sum_equiv (e k.val) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [hw, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Fintype.sum_ite_eq]
  refine ⟨M, fun k => Nat.mul_le_mul_left n (hwidth k), ?_, ?_⟩
  · let cut (l : ℕ) (I : Finset (Fin (M.p l))) (a : Fin n) : Finset (Fin (N.p l)) :=
      Finset.univ.filter (fun i => e l (a, i) ∈ I)
    have hcut (l : ℕ) (I : Finset (Fin (M.p l))) (a : Fin n) (i : Fin (N.p l)) :
        i ∈ cut l I a ↔ e l (a, i) ∈ I := by simp [cut]
    let liftI (l : ℕ) (I : Finset (Fin (M.p l))) (a : Fin n)
        (i : {t // t ∈ cut l I a}) : {t // t ∈ I} :=
      ⟨e l (a, i.val), (hcut l I a i.val).mp i.property⟩
    have hsplit (l : ℕ) (I : Finset (Fin (M.p l))) (f : {t // t ∈ I} → ℝ) :
        (∑ i, f i) = ∑ a : Fin n, ∑ i : {t // t ∈ cut l I a}, f (liftI l I a i) := by
      let g : (Σ a : Fin n, {t // t ∈ cut l I a}) → {t // t ∈ I} :=
        fun x => liftI l I x.1 x.2
      have hg : Function.Bijective g := by
        constructor
        · rintro ⟨a, i⟩ ⟨b, j⟩ h
          have hp : (a, i.val) = (b, j.val) := (e l).injective (congrArg Subtype.val h)
          have ha : a = b := congrArg Prod.fst hp
          subst b
          have hij : i = j := Subtype.ext (congrArg Prod.snd hp)
          rw [hij]
        · intro i
          obtain ⟨⟨a, t⟩, ht⟩ := (e l).surjective i.val
          exact ⟨⟨a, ⟨t, (hcut l I a t).mpr (ht ▸ i.property)⟩⟩, Subtype.ext ht⟩
      calc
        (∑ i, f i) = ∑ x, f (g x) :=
          (Fintype.sum_equiv (Equiv.ofBijective g hg) _ f (fun _ => rfl)).symm
        _ = _ := Fintype.sum_sigma _
    have hadm (l : ℕ) (I : Finset (Fin (M.p l))) (hI : M.admissible l I)
        (a : Fin n) : N.admissible l (cut l I a) := by
      cases l with
      | zero =>
          change I = Finset.univ at hI
          change cut 0 I a = Finset.univ
          simp [cut, hI]
      | succ l =>
          simp only [VectorReLUNet.admissible] at hI
          simp only [ReLUNet.admissible]
          by_cases hl : l < B
          · simp only [dif_pos hl] at hI ⊢
            intro i j hi hj hij hopp
            apply hI (e (l + 1) (a, i)) (e (l + 1) (a, j))
              ((hcut _ _ _ _).mp hi) ((hcut _ _ _ _).mp hj)
            · intro h
              exact hij (congrArg Prod.snd ((e (l + 1)).injective h))
            · have hr := congrArg Prod.fst hopp
              have hs := congrArg Prod.snd hopp
              apply Prod.ext
              · funext c
                obtain ⟨⟨b, t⟩, rfl⟩ := (e l).surjective c
                change M.weight ⟨l, _⟩ (e (l + 1) (a, i)) (e l (b, t)) =
                  -M.weight ⟨l, _⟩ (e (l + 1) (a, j)) (e l (b, t))
                rw [hw, hw]
                split
                · exact congrFun hr t
                · simp
              · simpa only [Prod.fst, Prod.snd, hb] using hs
          · simp only [dif_neg hl] at hI ⊢
            simp [cut, hI]
    have hMN (k : Fin (B + 1)) : 0 ≤ M.layerSSNP k := by
      apply Real.sSup_nonneg
      rintro _ ⟨I, J, _, _, rfl⟩
      unfold VectorReLUNet.submatrixNorm
      split <;> positivity
    have hNN (k : Fin (B + 1)) : 0 ≤ N.layerSSNP k := by
      apply Real.sSup_nonneg
      rintro _ ⟨I, J, _, _, rfl⟩
      unfold ReLUNet.submatrixNorm
      split <;> positivity
    have hbound (k : Fin (B + 1)) (I : Finset (Fin (N.p (k.val + 1))))
        (J : Finset (Fin (N.p k.val))) (hI : N.admissible (k.val + 1) I)
        (hJ : N.admissible k.val J) : N.submatrixNorm k I J ≤ N.layerSSNP k := by
      unfold ReLUNet.layerSSNP
      refine le_csSup ?_ ?_
      swap
      · exact ⟨I, J, hI, hJ, rfl⟩
      refine ((Set.finite_range (fun s : Finset (Fin (N.p (k.val + 1))) ×
        Finset (Fin (N.p k.val)) => N.submatrixNorm k s.1 s.2)).subset ?_).bddAbove
      rintro _ ⟨I', J', _, _, rfl⟩
      exact ⟨(I', J'), rfl⟩
    have hnonempty (l : ℕ) : ∃ I, M.admissible l I := by
      cases l with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ l =>
          by_cases h : l < B
          · exact ⟨∅, by simp [VectorReLUNet.admissible, h]⟩
          · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, h]⟩
    unfold VectorReLUNet.ssnp ReLUNet.ssnp
    apply Finset.prod_le_prod (fun k _ => hMN k)
    intro k _
    obtain ⟨I₀, hI₀⟩ := hnonempty (k.val + 1)
    obtain ⟨J₀, hJ₀⟩ := hnonempty k.val
    unfold VectorReLUNet.layerSSNP
    refine csSup_le ?_ ?_
    · exact ⟨M.submatrixNorm k I₀ J₀, I₀, J₀, hI₀, hJ₀, rfl⟩
    rintro _ ⟨I, J, hI, hJ, rfl⟩
    by_cases hE : I = ∅ ∨ J = ∅
    · simpa only [VectorReLUNet.submatrixNorm, if_pos hE] using hNN k
    rw [VectorReLUNet.submatrixNorm, if_neg hE]
    let l := k.val
    let A : Matrix {t // t ∈ I} {t // t ∈ J} ℝ :=
      (M.weight k).submatrix Subtype.val Subtype.val
    let D (a : Fin n) : Matrix {t // t ∈ cut (l + 1) I a} {t // t ∈ cut l J a} ℝ :=
      (N.weight k).submatrix Subtype.val Subtype.val
    let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
    let S (a : Fin n) := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (D a))
    change ‖T‖ ≤ N.layerSSNP k
    apply ContinuousLinearMap.opNorm_le_bound T (hNN k)
    intro z
    let v (a : Fin n) : EuclideanSpace ℝ {t // t ∈ cut l J a} :=
      WithLp.toLp 2 (fun j => z.ofLp (liftI l J a j))
    have hcoord {R C : Type} [Fintype R] [Fintype C] [DecidableEq C] (Q : Matrix R C ℝ)
        (u : EuclideanSpace ℝ C) (i : R) :
        ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q)) u).ofLp i =
          ∑ j, Q i j * u.ofLp j := by
      change ((Matrix.toEuclideanLin Q) u).ofLp i = _
      rw [Matrix.toEuclideanLin_apply]
      rfl
    have hact (a : Fin n) (i : {t // t ∈ cut (l + 1) I a}) :
        (T z).ofLp (liftI (l + 1) I a i) = (S a (v a)).ofLp i := by
      dsimp only [T, S]
      rw [hcoord, hcoord, hsplit l J]
      change (∑ b : Fin n, ∑ j : {t // t ∈ cut l J b},
          M.weight k (e (l + 1) (a, i.val)) (e l (b, j.val)) *
            z.ofLp (liftI l J b j)) =
        ∑ j : {t // t ∈ cut l J a}, N.weight k i.val j.val * z.ofLp (liftI l J a j)
      calc
        _ = ∑ b : Fin n, ∑ j : {t // t ∈ cut l J b},
            (if a = b then N.weight k i.val j.val else 0) * z.ofLp (liftI l J b j) := by
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro j _
          exact congrArg (· * z.ofLp (liftI l J b j)) (hw k a b i.val j.val)
        _ = _ := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
            Fintype.sum_ite_eq]
    let K := N.layerSSNP k
    have hK : 0 ≤ K := hNN k
    have hblock (a : Fin n) : ‖S a (v a)‖ ^ 2 ≤ K ^ 2 * ‖v a‖ ^ 2 := by
      have hle : ‖S a (v a)‖ ≤ K * ‖v a‖ := by
        by_cases h : cut (l + 1) I a = ∅ ∨ cut l J a = ∅
        · have hz : ‖S a (v a)‖ ^ 2 = 0 := by
            rw [EuclideanSpace.norm_sq_eq]
            apply Finset.sum_eq_zero
            intro i _
            rcases h with h | h
            · have hi := i.property
              simp [h] at hi
            · have hzero : (S a (v a)).ofLp i = 0 := by
                dsimp only [S]
                rw [hcoord]
                apply Finset.sum_eq_zero
                intro j _
                have hj := j.property
                simp [h] at hj
              simp [hzero]
          have hz' : ‖S a (v a)‖ = 0 := by
            nlinarith [sq_nonneg (‖S a (v a)‖ - 1)]
          rw [hz']
          exact mul_nonneg hK (norm_nonneg _)
        · have hs := hbound k (cut (l + 1) I a) (cut l J a) (hadm _ _ hI a) (hadm _ _ hJ a)
          rw [ReLUNet.submatrixNorm, if_neg h] at hs
          exact (ContinuousLinearMap.le_opNorm (S a) (v a)).trans
            (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mpr hle
    have houtSq : ‖T z‖ ^ 2 = ∑ a : Fin n, ‖S a (v a)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsplit (l + 1) I]
      apply Finset.sum_congr rfl
      intro a _
      simp only [EuclideanSpace.norm_sq_eq, hact]
    have hinSq : ‖z‖ ^ 2 = ∑ a : Fin n, ‖v a‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsplit l J]
      simp only [EuclideanSpace.norm_sq_eq, v]
    change ‖T z‖ ≤ K * ‖z‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
    calc
      ‖T z‖ ^ 2 = ∑ a : Fin n, ‖S a (v a)‖ ^ 2 := houtSq
      _ ≤ ∑ a : Fin n, K ^ 2 * ‖v a‖ ^ 2 := Finset.sum_le_sum (fun a _ => hblock a)
      _ = (K * ‖z‖) ^ 2 := by rw [mul_pow, hinSq, Finset.mul_sum]
  · intro a
    funext j
    let x : Fin 2 → ℝ := fun i => a ⟨2 * j.val + i.val, by
      have hj := j.isLt
      have hi := i.isLt
      omega⟩
    change M.eval a j = N.eval x
    have hhidden (l : ℕ) (hl : l ≤ B) (i : Fin (N.p l)) :
        M.hiddenEval a l hl (e l (j, i)) = N.hiddenEval x l hl i := by
      induction l with
      | zero =>
          simp only [VectorReLUNet.hiddenEval, ReLUNet.hiddenEval]
          congr 1
          apply Fin.eq_of_val_eq
          change (e 0 (j, i)).val = 2 * j.val + i.val
          rw [he]
          exact congrArg (fun m : ℕ => m * j.val + i.val) N.inputWidth
      | succ l ih =>
          simp only [VectorReLUNet.hiddenEval, ReLUNet.hiddenEval]
          rw [haff]
          congr 2
          funext t
          exact ih (by omega) t
    have hout : Fin.cast M.outputWidth.symm j =
        e (B + 1) (j, Fin.cast N.outputWidth.symm (0 : Fin 1)) := by
      apply Fin.eq_of_val_eq
      rw [Fin.val_cast, he, Fin.val_cast, N.outputWidth]
      simp
    unfold VectorReLUNet.eval ReLUNet.eval
    rw [hout, haff]
    congr 1
    funext i
    exact hhidden B le_rfl i
  /- @proof-region region.target-node.session.5ebfe82511c38671 end -/

end Statlib.Imported
