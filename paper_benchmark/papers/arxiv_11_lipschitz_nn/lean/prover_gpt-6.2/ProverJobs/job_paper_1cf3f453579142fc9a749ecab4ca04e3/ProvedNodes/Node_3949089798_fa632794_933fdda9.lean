import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem vector_relu_binary_concat_fa632794 : ∀ (q L M w : ℕ) (hq : 0 < q) (hL : 0 < L) (hM : 0 < M)
    (A : VectorReLUNet q q L) (B : VectorReLUNet q q M)
    (hA : ∀ k : Fin (L + 2), A.p k.val ≤ w)
    (hB : ∀ k : Fin (M + 2), B.p k.val ≤ w),
    ∃ C : VectorReLUNet q q (L + M),
      (∀ k : Fin (L + M + 2), C.p k.val ≤ w) ∧
      C.ssnp ≤ A.ssnp * B.ssnp ∧
      (∀ x : Fin q → ℝ, C.eval x = B.eval (A.eval x)) := by
  /- @proof-region region.target-node.session.ab0a4327842a55ec begin -/
  classical
  intro q L M w hq hL hM A B hA hB
  let p := fun k : ℕ => if k ≤ L then A.p k else B.p (k - L)
  have pa (k : ℕ) (hk : k ≤ L) : p k = A.p k := if_pos hk
  have pb (k : ℕ) (hk : L < k) : p k = B.p (k - L) := if_neg (by omega)
  let la : Fin (L + 1) := ⟨L, by omega⟩
  let fb : Fin (M + 1) := ⟨0, by omega⟩
  let P : Matrix (Fin q) (Fin (A.p L)) ℝ :=
    fun i j => A.weight la (Fin.cast A.outputWidth.symm i) j
  let Q : Matrix (Fin (B.p 1)) (Fin q) ℝ :=
    fun i j => B.weight fb i (Fin.cast B.inputWidth.symm j)
  let a : Fin q → ℝ := fun i => A.bias la (Fin.cast A.outputWidth.symm i)
  let C : VectorReLUNet q q (L + M) := {
    p := p
    inputWidth := (pa 0 (by omega)).trans A.inputWidth
    outputWidth := (pb (L + M + 1) (by omega)).trans (by
      have h : L + M + 1 - L = M + 1 := by omega
      rw [h, B.outputWidth])
    positiveWidth := fun k => by
      by_cases hk : k.val ≤ L
      · rw [pa _ hk]
        exact A.positiveWidth ⟨k.val, by omega⟩
      · rw [pb _ (by omega)]
        exact B.positiveWidth ⟨k.val - L, by have := k.isLt; omega⟩
    weight := fun k i j =>
      if h : k.val < L then
        A.weight ⟨k.val, by omega⟩ (Fin.cast (pa (k.val + 1) (by omega)) i)
          (Fin.cast (pa k.val (by omega)) j)
      else if h' : k.val = L then
        (Q * P) (Fin.cast ((pb _ (by omega)).trans (congrArg B.p (by omega))) i)
          (Fin.cast ((pa _ (by omega)).trans (congrArg A.p h')) j)
      else
        B.weight ⟨k.val - L, by have := k.isLt; omega⟩
          (Fin.cast ((pb (k.val + 1) (by omega)).trans
            (congrArg B.p (show k.val + 1 - L = (k.val - L) + 1 by omega))) i)
          (Fin.cast (pb k.val (by omega)) j)
    bias := fun k i =>
      if h : k.val < L then A.bias ⟨k.val, by omega⟩ (Fin.cast (pa (k.val + 1) (by omega)) i)
      else if h' : k.val = L then
        let b := Fin.cast ((pb _ (by omega)).trans (congrArg B.p (by omega))) i
        (∑ j : Fin q, Q b j * a j) + B.bias fb b
      else B.bias ⟨k.val - L, by have := k.isLt; omega⟩
          (Fin.cast ((pb (k.val + 1) (by omega)).trans
            (congrArg B.p (show k.val + 1 - L = (k.val - L) + 1 by omega))) i) }
  have sumCast {n m : ℕ} (e : n = m) (f : Fin m → ℝ) :
      (∑ i : Fin n, f (Fin.cast e i)) = ∑ i : Fin m, f i :=
    (finCongr e).sum_comp f
  have haffA (k : ℕ) (hk : k < L) (z : Fin (A.p k) → ℝ) (i : Fin (p (k + 1))) :
      C.affine ⟨k, by omega⟩ (fun j => z (Fin.cast (pa k (by omega)) j)) i =
        A.affine ⟨k, by omega⟩ z (Fin.cast (pa (k + 1) (by omega)) i) := by
    unfold VectorReLUNet.affine
    simp only [C, dif_pos hk]
    exact congrArg (fun t : ℝ => t + _) (sumCast (pa k (by omega))
      (fun j => A.weight ⟨k, by omega⟩ (Fin.cast (pa (k + 1) (by omega)) i) j * z j))
  have haffB (k : ℕ) (hk : L < k) (hk' : k ≤ L + M)
      (z : Fin (B.p (k - L)) → ℝ) (i : Fin (p (k + 1))) :
      C.affine ⟨k, by omega⟩ (fun j => z (Fin.cast (pb k hk) j)) i =
        B.affine ⟨k - L, by omega⟩ z
          (Fin.cast ((pb (k + 1) (by omega)).trans
            (congrArg B.p (show k + 1 - L = (k - L) + 1 by omega))) i) := by
    unfold VectorReLUNet.affine
    simp only [C, dif_neg (show ¬ k < L by omega), dif_neg (show k ≠ L by omega)]
    exact congrArg (fun t : ℝ => t + _) (sumCast (pb k hk)
      (fun j => B.weight ⟨k - L, by omega⟩ (Fin.cast ((pb (k + 1) (by omega)).trans
        (congrArg B.p (show k + 1 - L = (k - L) + 1 by omega))) i) j * z j))
  let seam : Fin (L + M + 1) := ⟨L, by omega⟩
  have ps : p (L + 1) = B.p 1 := (pb _ (by omega)).trans (congrArg B.p (by omega))
  have haffS (z : Fin (A.p L) → ℝ) (i : Fin (p (L + 1))) :
      C.affine seam (fun j => z (Fin.cast (pa L le_rfl) j)) i =
        B.affine fb (fun j => A.affine la z (Fin.cast (B.inputWidth.trans A.outputWidth.symm) j))
          (Fin.cast ps i) := by
    unfold VectorReLUNet.affine
    have hl := sumCast (pa L le_rfl) (fun j => (Q * P) (Fin.cast ps i) j * z j)
    have hr := sumCast B.inputWidth (fun j => Q (Fin.cast ps i) j *
      ((∑ k, P j k * z k) + a j))
    have inter (j : Fin (B.p 0)) : Fin.cast B.inputWidth.symm (Fin.cast B.inputWidth j) = j := by
      apply Fin.ext
      rfl
    simp only [Q, P, a, Fin.cast_cast, inter] at hr
    simp only [C, seam, dif_neg (show ¬ L < L by omega), dif_pos (show L = L from rfl),
      dif_pos True.intro, Fin.cast_cast]
    rw [hl, hr]
    change (∑ j, (Q * P) (Fin.cast ps i) j * z j) +
        ((∑ j, Q (Fin.cast ps i) j * a j) + B.bias fb (Fin.cast ps i)) =
      (∑ j, Q (Fin.cast ps i) j * ((∑ k, P j k * z k) + a j)) + B.bias fb (Fin.cast ps i)
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have hs : (∑ j : Fin (A.p L), ∑ k : Fin q, Q (Fin.cast ps i) k * P k j * z j) =
        ∑ k : Fin q, ∑ j : Fin (A.p L), Q (Fin.cast ps i) k * (P k j * z j) := by
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hs]
    ring
  refine ⟨C, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k.val ≤ L
    · change p k.val ≤ w
      rw [pa _ hk]
      exact hA ⟨k.val, by omega⟩
    · change p k.val ≤ w
      rw [pb _ (by omega)]
      exact hB ⟨k.val - L, by have := k.isLt; omega⟩
  · have admExists {D : ℕ} (N : VectorReLUNet q q D) (k : ℕ) :
        ∃ I, N.admissible k I := by
      cases k with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ k =>
        by_cases h : k < D
        · refine ⟨∅, ?_⟩
          simp [VectorReLUNet.admissible, h]
        · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, h]⟩
    have subNonneg {D : ℕ} (N : VectorReLUNet q q D) (k : Fin (D + 1))
        (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))) :
        0 ≤ N.submatrixNorm k I J := by
      unfold VectorReLUNet.submatrixNorm
      split
      · exact le_rfl
      · exact norm_nonneg _
    have layerUpper {D : ℕ} (N : VectorReLUNet q q D) (k : Fin (D + 1)) (b : ℝ)
        (h : ∀ I J, N.admissible (k.val + 1) I → N.admissible k.val J → N.submatrixNorm k I J ≤ b) :
        N.layerSSNP k ≤ b := by
      obtain ⟨I, hI⟩ := admExists N (k.val + 1)
      obtain ⟨J, hJ⟩ := admExists N k.val
      unfold VectorReLUNet.layerSSNP
      apply csSup_le
      · exact ⟨N.submatrixNorm k I J, I, J, hI, hJ, rfl⟩
      · rintro _ ⟨I, J, hI, hJ, rfl⟩
        exact h I J hI hJ
    have layerLower {D : ℕ} (N : VectorReLUNet q q D) (k : Fin (D + 1))
        (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val)))
        (hI : N.admissible (k.val + 1) I) (hJ : N.admissible k.val J) :
        N.submatrixNorm k I J ≤ N.layerSSNP k := by
      unfold VectorReLUNet.layerSSNP
      refine le_csSup ?_ ?_
      swap
      · exact ⟨I, J, hI, hJ, rfl⟩
      have hfin : (Set.range (fun ij : Finset (Fin (N.p (k.val + 1))) ×
          Finset (Fin (N.p k.val)) => N.submatrixNorm k ij.1 ij.2)).Finite := Set.finite_range _
      apply hfin.bddAbove.mono
      rintro _ ⟨I, J, _, _, rfl⟩
      exact ⟨(I, J), rfl⟩
    have layerNonneg {D : ℕ} (N : VectorReLUNet q q D) (k : Fin (D + 1)) :
        0 ≤ N.layerSSNP k := by
      obtain ⟨I, hI⟩ := admExists N (k.val + 1)
      obtain ⟨J, hJ⟩ := admExists N k.val
      exact (subNonneg N k I J).trans (layerLower N k I J hI hJ)
    let op {r s : Type} [Fintype r] [Fintype s] [DecidableEq s] (W : Matrix r s ℝ) : ℝ :=
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin W)‖
    have opRelabelLe {r r' s s' : Type} [Fintype r] [Fintype r'] [Fintype s] [Fintype s']
        [DecidableEq s] [DecidableEq s'] (er : r ≃ r') (es : s ≃ s') (W : Matrix r' s' ℝ) :
        op (W.submatrix er es) ≤ op W := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      let y : EuclideanSpace ℝ s' := WithLp.toLp 2 (fun j => x.ofLp (es.symm j))
      have hy : ‖y‖ = ‖x‖ := by
        simp only [EuclideanSpace.norm_eq]
        exact congrArg Real.sqrt (es.symm.sum_comp (fun j => ‖x.ofLp j‖ ^ 2))
      have hv (i : r) : (W.submatrix er es).mulVec x.ofLp i = W.mulVec y.ofLp (er i) := by
        calc
          _ = ∑ j, W (er i) (es j) * y.ofLp (es j) := by
            simp [y, Matrix.mulVec, dotProduct, Matrix.submatrix]
          _ = _ := es.sum_comp (fun j => W (er i) j * y.ofLp j)
      change ‖Matrix.toEuclideanLin (W.submatrix er es) x‖ ≤ op W * ‖x‖
      have hn : ‖Matrix.toEuclideanLin (W.submatrix er es) x‖ = ‖Matrix.toEuclideanLin W y‖ := by
        simp only [Matrix.toEuclideanLin_apply, EuclideanSpace.norm_eq]
        apply congrArg Real.sqrt
        change (∑ i : r, ‖(W.submatrix er es).mulVec x.ofLp i‖ ^ 2) =
          ∑ i : r', ‖W.mulVec y.ofLp i‖ ^ 2
        simp only [hv]
        exact er.sum_comp (fun i => ‖W.mulVec y.ofLp i‖ ^ 2)
      rw [hn, ← hy]
      exact ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin W)) y
    have memMap {r s : Type} (e : r ≃ s) (I : Finset r) (i : r) :
        i ∈ I ↔ e i ∈ I.map e.toEmbedding := by
      rw [Finset.mem_map]
      exact ⟨fun h => ⟨i, h, rfl⟩, fun ⟨j, hj, e'⟩ => e.injective e' ▸ hj⟩
    have opSelectLe {r r' s s' : Type} (er : r ≃ r') (es : s ≃ s')
        (I : Finset r) (J : Finset s) (W : Matrix r' s' ℝ) :
        op ((W.submatrix er es).submatrix (fun i : {i // i ∈ I} => i.val)
          (fun j : {j // j ∈ J} => j.val)) ≤
        op (W.submatrix (fun i : {i // i ∈ I.map er.toEmbedding} => i.val)
          (fun j : {j // j ∈ J.map es.toEmbedding} => j.val)) := by
      let W' := W.submatrix (fun i : {i // i ∈ I.map er.toEmbedding} => i.val)
        (fun j : {j // j ∈ J.map es.toEmbedding} => j.val)
      let er' := er.subtypeEquiv (memMap er I)
      let es' := es.subtypeEquiv (memMap es J)
      have eqW : (W.submatrix er es).submatrix (fun i : {i // i ∈ I} => i.val)
          (fun j : {j // j ∈ J} => j.val) = W'.submatrix er' es' := rfl
      rw [eqW]
      exact opRelabelLe er' es' W'
    have subRelabel {D E : ℕ} (N : VectorReLUNet q q D) (T : VectorReLUNet q q E)
        (k : Fin (D + 1)) (l : Fin (E + 1))
        (er : Fin (N.p (k.val + 1)) ≃ Fin (T.p (l.val + 1)))
        (es : Fin (N.p k.val) ≃ Fin (T.p l.val))
        (hw : N.weight k = (T.weight l).submatrix er es)
        (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))) :
        N.submatrixNorm k I J ≤ T.submatrixNorm l (I.map er.toEmbedding) (J.map es.toEmbedding) := by
      unfold VectorReLUNet.submatrixNorm
      simp only [Finset.map_eq_empty, hw]
      split
      · exact le_rfl
      · exact opSelectLe er es I J (T.weight l)
    have admRelabel {D E k l : ℕ} (N : VectorReLUNet q q D) (T : VectorReLUNet q q E)
        (hk : k < D) (hl : l < E) (e : Fin (N.p (k + 1)) ≃ Fin (T.p (l + 1)))
        (opp : ∀ i j : Fin (N.p (k + 1)),
          (T.weight ⟨l, by omega⟩ (e i), T.bias ⟨l, by omega⟩ (e i)) =
            (-T.weight ⟨l, by omega⟩ (e j), -T.bias ⟨l, by omega⟩ (e j)) →
          (N.weight ⟨k, by omega⟩ i, N.bias ⟨k, by omega⟩ i) =
            (-N.weight ⟨k, by omega⟩ j, -N.bias ⟨k, by omega⟩ j))
        (I : Finset (Fin (N.p (k + 1)))) (hI : N.admissible (k + 1) I) :
        T.admissible (l + 1) (I.map e.toEmbedding) := by
      simp only [VectorReLUNet.admissible, dif_pos hk] at hI
      simp only [VectorReLUNet.admissible, dif_pos hl]
      intro i j hi hj hij h
      obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
      exact hI i' j' hi' hj' (fun eq => hij (congrArg e eq)) (opp i' j' h)
    have rowOpp {D : ℕ} (N : VectorReLUNet q q D) (k : Fin (D + 1))
        {i j : Fin (N.p (k.val + 1))}
        (h : (N.weight k i, N.bias k i) = (-N.weight k j, -N.bias k j)) :
        (∀ t, N.weight k i t = -N.weight k j t) ∧ N.bias k i = -N.bias k j :=
      ⟨fun t => congrFun (congrArg Prod.fst h) t, congrArg Prod.snd h⟩
    have admA (k : ℕ) (hk : k ≤ L) (I : Finset (Fin (p k)))
        (hi : C.admissible k I) : A.admissible k (I.map (finCongr (pa k hk)).toEmbedding) := by
      cases k with
      | zero =>
        change I = Finset.univ at hi
        subst I
        exact Finset.map_univ_equiv _
      | succ k =>
        refine admRelabel C A (by omega) (by omega) (finCongr (pa (k + 1) hk)) ?_ I hi
        intro i j h
        obtain ⟨hw, hb⟩ := rowOpp A ⟨k, by omega⟩ h
        apply Prod.ext
        · funext t
          simpa only [C, dif_pos (show k < L by omega)] using hw (Fin.cast (pa k (by omega)) t)
        · simpa only [C, dif_pos (show k < L by omega)] using hb
    have seamOpp (i j : Fin (p (L + 1)))
        (h : (B.weight fb (Fin.cast ps i), B.bias fb (Fin.cast ps i)) =
          (-B.weight fb (Fin.cast ps j), -B.bias fb (Fin.cast ps j))) :
        (C.weight seam i, C.bias seam i) = (-C.weight seam j, -C.bias seam j) := by
      obtain ⟨hw, hb⟩ := rowOpp B fb h
      have hn (t : Fin q) : Q (Fin.cast ps i) t = -Q (Fin.cast ps j) t :=
        hw (Fin.cast B.inputWidth.symm t)
      apply Prod.ext
      · funext t
        simp only [C, seam, dif_neg (show ¬ L < L by omega), dif_pos True.intro,
          Matrix.mul_apply, Pi.neg_apply, hn, neg_mul, Finset.sum_neg_distrib]
      · simp only [C, seam, dif_neg (show ¬ L < L by omega), dif_pos True.intro,
          hn, hb, neg_mul, Finset.sum_neg_distrib, neg_add]
    have admS (I : Finset (Fin (p (L + 1)))) (hi : C.admissible (L + 1) I) :
        B.admissible 1 (I.map (finCongr ps).toEmbedding) :=
      admRelabel C B (k := L) (l := 0) (by omega) hM (finCongr ps) seamOpp I hi
    have admB (k : ℕ) (hk : L < k) (hk' : k ≤ L + M + 1) (I : Finset (Fin (p k)))
        (hi : C.admissible k I) : B.admissible (k - L) (I.map (finCongr (pb k hk)).toEmbedding) := by
      cases k with
      | zero => omega
      | succ k =>
        have transport (t : ℕ) (e : k + 1 - L = t) :
            B.admissible t (I.map (finCongr ((pb (k + 1) hk).trans (congrArg B.p e))).toEmbedding) →
              B.admissible (k + 1 - L) (I.map (finCongr (pb (k + 1) hk)).toEmbedding) := by
          subst t
          exact id
        by_cases he : k = L
        · subst k
          exact transport 1 (by omega) (admS I hi)
        · apply transport ((k - L) + 1) (by omega)
          by_cases ht : k < L + M
          · refine admRelabel C B ht (by omega) _ ?_ I hi
            intro i j h
            obtain ⟨hw, hb⟩ := rowOpp B ⟨k - L, by omega⟩ h
            apply Prod.ext
            · funext t
              simpa only [C, dif_neg (show ¬ k < L by omega), dif_neg he] using
                hw (Fin.cast (pb k (by omega)) t)
            · simpa only [C, dif_neg (show ¬ k < L by omega), dif_neg he] using hb
          · simp only [VectorReLUNet.admissible, dif_neg ht] at hi
            subst I
            simp only [VectorReLUNet.admissible, dif_neg (show ¬ k - L < M by omega)]
            exact Finset.map_univ_equiv _
    have layerA (k : ℕ) (hk : k < L) :
        C.layerSSNP ⟨k, by omega⟩ ≤ A.layerSSNP ⟨k, by omega⟩ := by
      apply layerUpper
      intro I J hi hj
      let er := finCongr (pa (k + 1) (by omega))
      let es := finCongr (pa k (by omega))
      have hw : C.weight ⟨k, by omega⟩ = (A.weight ⟨k, by omega⟩).submatrix er es := by
        funext i j
        simp only [C, dif_pos hk]
        rfl
      exact (subRelabel C A ⟨k, by omega⟩ ⟨k, by omega⟩ er es hw I J).trans
        (layerLower A ⟨k, by omega⟩ _ _ (admA (k + 1) (by omega) I hi) (admA k (by omega) J hj))
    have layerB (k : ℕ) (hk : L < k) (hk' : k ≤ L + M) :
        C.layerSSNP ⟨k, by omega⟩ ≤ B.layerSSNP ⟨k - L, by omega⟩ := by
      apply layerUpper
      intro I J hi hj
      have erEq : k + 1 - L = (k - L) + 1 := by omega
      let er := finCongr ((pb (k + 1) (by omega)).trans (congrArg B.p erEq))
      let es := finCongr (pb k hk)
      have hw : C.weight ⟨k, by omega⟩ = (B.weight ⟨k - L, by omega⟩).submatrix er es := by
        funext i j
        simp only [C, dif_neg (show ¬ k < L by omega), dif_neg (show k ≠ L by omega)]
        rfl
      have hi' : B.admissible ((k - L) + 1) (I.map er.toEmbedding) := by
        have aux (t : ℕ) (e : k + 1 - L = t) :
            B.admissible t (I.map (finCongr ((pb (k + 1) (by omega)).trans (congrArg B.p e))).toEmbedding) := by
          subst t
          exact admB (k + 1) (by omega) (by omega) I hi
        exact aux _ erEq
      exact (subRelabel C B ⟨k, by omega⟩ ⟨k - L, by omega⟩ er es hw I J).trans
        (layerLower B ⟨k - L, by omega⟩ _ _ hi' (admB k hk (by omega) J hj))
    have opMul {r s t : Type} [Fintype r] [Fintype s] [Fintype t]
        [DecidableEq s] [DecidableEq t] (X : Matrix r s ℝ) (Y : Matrix s t ℝ) :
        op (X * Y) ≤ op X * op Y := by
      let f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)
      let g := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Y)
      have he : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (X * Y)) = f.comp g := by
        ext v : 1
        change (Matrix.toEuclideanLin (X * Y)) v = Matrix.toEuclideanLin X (Matrix.toEuclideanLin Y v)
        simp only [Matrix.toEuclideanLin_apply]
        exact congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec v.ofLp X Y).symm
      change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (X * Y))‖ ≤ ‖f‖ * ‖g‖
      rw [he]
      exact ContinuousLinearMap.opNorm_comp_le f g
    have layerS : C.layerSSNP seam ≤ B.layerSSNP fb * A.layerSSNP la := by
      apply layerUpper
      intro I J hi hj
      by_cases hE : I = ∅ ∨ J = ∅
      · simpa only [VectorReLUNet.submatrixNorm, if_pos hE] using
          mul_nonneg (layerNonneg B fb) (layerNonneg A la)
      have hi0 : I ≠ ∅ := fun h => hE (Or.inl h)
      have hj0 : J ≠ ∅ := fun h => hE (Or.inr h)
      let er := finCongr ps
      let es := finCongr (pa L le_rfl)
      let BI := I.map er.toEmbedding
      let AJ := J.map es.toEmbedding
      let QI : Matrix {i // i ∈ I} (Fin q) ℝ := Q.submatrix (fun i => er i.val) id
      let PJ : Matrix (Fin q) {j // j ∈ J} ℝ := P.submatrix id (fun j => es j.val)
      have fused : (C.weight seam).submatrix (fun i : {i // i ∈ I} => i.val)
          (fun j : {j // j ∈ J} => j.val) = QI * PJ := by
        funext i j
        change C.weight seam i.val j.val = _
        simp only [C, seam, dif_neg (show ¬ L < L by omega), dif_pos True.intro]
        rfl
      have hAU : A.admissible (L + 1) Finset.univ := by
        simp [VectorReLUNet.admissible]
      have hBU : B.admissible 0 Finset.univ := rfl
      have hA0 : (Finset.univ : Finset (Fin (A.p (L + 1)))) ≠ ∅ := by
        letI : Nonempty (Fin (A.p (L + 1))) := ⟨Fin.cast A.outputWidth.symm ⟨0, hq⟩⟩
        exact Finset.nonempty_iff_ne_empty.mp Finset.univ_nonempty
      have hB0 : (Finset.univ : Finset (Fin (B.p 0))) ≠ ∅ := by
        letI : Nonempty (Fin (B.p 0)) := ⟨Fin.cast B.inputWidth.symm ⟨0, hq⟩⟩
        exact Finset.nonempty_iff_ne_empty.mp Finset.univ_nonempty
      have hBI : BI ≠ ∅ := fun h => hi0 (Finset.map_eq_empty.mp h)
      have hAJ : AJ ≠ ∅ := fun h => hj0 (Finset.map_eq_empty.mp h)
      have boundQ : op QI ≤ B.layerSSNP fb := by
        let W := (B.weight fb).submatrix (fun i : {i // i ∈ BI} => i.val)
          (fun j : {j : Fin (B.p 0) // j ∈ Finset.univ} => j.val)
        let e := er.subtypeEquiv (memMap er I)
        let f := (finCongr B.inputWidth.symm).trans (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
        have eqW : QI = W.submatrix e f := rfl
        calc
          op QI ≤ op W := by rw [eqW]; exact opRelabelLe e f W
          _ = B.submatrixNorm fb BI Finset.univ := by
            simp only [VectorReLUNet.submatrixNorm, if_neg (not_or.mpr ⟨hBI, hB0⟩)]
            rfl
          _ ≤ B.layerSSNP fb := layerLower B fb BI _ (admS I hi) hBU
      have boundP : op PJ ≤ A.layerSSNP la := by
        let W := (A.weight la).submatrix (fun i : {i : Fin (A.p (L + 1)) // i ∈ Finset.univ} => i.val)
          (fun j : {j // j ∈ AJ} => j.val)
        let e := (finCongr A.outputWidth.symm).trans (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
        let f := es.subtypeEquiv (memMap es J)
        have eqW : PJ = W.submatrix e f := rfl
        calc
          op PJ ≤ op W := by rw [eqW]; exact opRelabelLe e f W
          _ = A.submatrixNorm la Finset.univ AJ := by
            simp only [VectorReLUNet.submatrixNorm, if_neg (not_or.mpr ⟨hA0, hAJ⟩)]
            rfl
          _ ≤ A.layerSSNP la := layerLower A la _ AJ hAU (admA L le_rfl J hj)
      calc
        C.submatrixNorm seam I J = op (QI * PJ) := by
          simp only [VectorReLUNet.submatrixNorm, if_neg hE, fused]
          rfl
        _ ≤ op QI * op PJ := opMul QI PJ
        _ ≤ B.layerSSNP fb * A.layerSSNP la :=
          mul_le_mul boundQ boundP (norm_nonneg _) (layerNonneg B fb)
    let ec : Fin (L + (M + 1)) ≃ Fin (L + M + 1) := finCongr (by omega)
    let f : Fin (L + (M + 1)) → ℝ := fun k => C.layerSSNP (ec k)
    let cA : Fin L → ℝ := fun i => f (Fin.castAdd (M + 1) i)
    let cB : Fin M → ℝ := fun i => f (Fin.natAdd L i.succ)
    let aA : Fin L → ℝ := fun i => A.layerSSNP i.castSucc
    let bB : Fin M → ℝ := fun i => B.layerSSNP i.succ
    have hc : C.ssnp = (∏ i, cA i) * (C.layerSSNP seam * ∏ i, cB i) := by
      calc
        C.ssnp = ∏ i, f i := (ec.prod_comp C.layerSSNP).symm
        _ = (∏ i, cA i) * (∏ i : Fin (M + 1), f (Fin.natAdd L i)) := Fin.prod_univ_add f
        _ = _ := by
          rw [Fin.prod_univ_succ (fun i : Fin (M + 1) => f (Fin.natAdd L i))]
          rfl
    have ha : A.ssnp = (∏ i, aA i) * A.layerSSNP la := Fin.prod_univ_castSucc A.layerSSNP
    have hb : B.ssnp = B.layerSSNP fb * ∏ i, bB i := Fin.prod_univ_succ B.layerSSNP
    have ha' : (∏ i, cA i) ≤ ∏ i, aA i := by
      apply Finset.prod_le_prod (fun i _ => layerNonneg C (ec (Fin.castAdd (M + 1) i)))
      intro i _
      exact layerA i.val i.isLt
    have hb' : (∏ i, cB i) ≤ ∏ i, bB i := by
      apply Finset.prod_le_prod (fun i _ => layerNonneg C (ec (Fin.natAdd L i.succ)))
      intro i _
      have h := layerB (L + (i.val + 1)) (by omega) (by have := i.isLt; omega)
      have ee : (⟨L + (i.val + 1) - L, by have := i.isLt; omega⟩ : Fin (M + 1)) = i.succ := by
        apply Fin.ext
        change L + (i.val + 1) - L = i.val + 1
        omega
      rw [ee] at h
      exact h
    rw [hc, ha, hb]
    calc
      _ ≤ (∏ i, aA i) * ((B.layerSSNP fb * A.layerSSNP la) * ∏ i, bB i) := by
        refine mul_le_mul ha' (mul_le_mul layerS hb' ?_ ?_) ?_ ?_
        · exact Finset.prod_nonneg (fun i _ => layerNonneg C (ec (Fin.natAdd L i.succ)))
        · exact mul_nonneg (layerNonneg B fb) (layerNonneg A la)
        · exact mul_nonneg (layerNonneg C seam)
            (Finset.prod_nonneg (fun i _ => layerNonneg C (ec (Fin.natAdd L i.succ))))
        · exact Finset.prod_nonneg (fun i _ => layerNonneg A i.castSucc)
      _ = _ := by ring
  · intro x
    have evalA (k : ℕ) (hk : k ≤ L) :
        C.hiddenEval x k (by omega) =
          fun i => A.hiddenEval x k hk (Fin.cast (pa k hk) i) := by
      induction k with
      | zero =>
        funext i
        simp only [VectorReLUNet.hiddenEval, Fin.cast_cast]
      | succ k ih =>
        funext i
        simp only [VectorReLUNet.hiddenEval]
        rw [ih (by omega), haffA k (by omega)]
    have bstep (k t : ℕ) (e : t = k + 1) (ht : t ≤ M) (i : Fin (B.p t)) :
        B.hiddenEval (A.eval x) t ht i =
          max (B.affine ⟨k, by omega⟩
            (B.hiddenEval (A.eval x) k (by omega)) (Fin.cast (congrArg B.p e) i)) 0 := by
      subst t
      rfl
    have evalB (k : ℕ) (hk : L < k) (hk' : k ≤ L + M) :
        C.hiddenEval x k hk' =
          fun i => B.hiddenEval (A.eval x) (k - L) (by omega) (Fin.cast (pb k hk) i) := by
      induction k with
      | zero => omega
      | succ k ih =>
        funext i
        by_cases e : k = L
        · subst k
          rw [bstep 0 (L + 1 - L) (by omega)]
          simp only [VectorReLUNet.hiddenEval]
          rw [evalA L le_rfl, haffS]
          simp only [VectorReLUNet.eval, Fin.cast_cast]
          rfl
        · rw [bstep (k - L) (k + 1 - L) (by omega)]
          conv_lhs => rw [VectorReLUNet.hiddenEval]
          dsimp only
          rw [ih (by omega) (by omega), haffB k (by omega) (by omega)]
          simp only [Fin.cast_cast]
    have bout (t : ℕ) (e : t = M) (ht : t ≤ M) (i : Fin (B.p (t + 1))) :
        B.affine ⟨t, by omega⟩ (B.hiddenEval (A.eval x) t ht) i =
          B.eval (A.eval x) (Fin.cast ((congrArg (fun n => B.p (n + 1)) e).trans B.outputWidth) i) := by
      subst t
      simp only [VectorReLUNet.eval, Fin.cast_cast]
      rfl
    funext i
    conv_lhs => rw [VectorReLUNet.eval]
    rw [evalB (L + M) (by omega) le_rfl, haffB (L + M) (by omega) le_rfl,
      bout (L + M - L) (by omega)]
    simp only [Fin.cast_cast]
    rfl
  /- @proof-region region.target-node.session.ab0a4327842a55ec end -/

end Statlib.Imported
