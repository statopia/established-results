import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base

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
theorem vector_relu_serial_composition_ec9a3221 : ∀ (n m q D E W : ℕ) (hn : 0 < n) (hm : 0 < m) (hq : 0 < q)
    (N : VectorReLUNet n m D) (P : VectorReLUNet m q E)
    (hN : N.width ≤ W) (hP : P.width ≤ W),
    ∃ R : VectorReLUNet n q (D + E),
      R.width ≤ W ∧
      (∀ x : Fin n → ℝ, R.eval x = P.eval (N.eval x)) ∧
      R.ssnp ≤ P.ssnp * N.ssnp := by
  /- @proof-region region.target-node.session.9f4dd220d7a102c1 begin -/
  intro n m q D E W hn hm hq N P hN hP
  let p : ℕ → ℕ := fun k => if k ≤ D then N.p k else P.p (k - D)
  have pN (k : ℕ) (hk : k ≤ D) : p k = N.p k := if_pos hk
  have pP (k : ℕ) (hk : 0 < k) : p (D + k) = P.p k := by
    simp [p, show ¬ D + k ≤ D by omega]
  have pTail (k : ℕ) (hk : D < k) : p k = P.p (k - D) := if_neg (by omega)
  let a : Fin (D + 1) := ⟨D, by omega⟩
  let b : Fin (E + 1) := ⟨0, by omega⟩
  let mid : Fin (P.p 0) ≃ Fin (N.p (D + 1)) :=
    Fin.castOrderIso (P.inputWidth.trans N.outputWidth.symm)
  let A : Matrix (Fin (P.p 0)) (Fin (N.p D)) ℝ := fun i j => N.weight a (mid i) j
  let B := P.weight b
  let C := B * A
  let c : Fin (P.p 1) → ℝ := fun i =>
    (∑ t : Fin (P.p 0), B i t * N.bias a (mid t)) + P.bias b i
  let R : VectorReLUNet n q (D + E) := {
    p := p
    inputWidth := (pN 0 (by omega)).trans N.inputWidth
    outputWidth := (show p (D + E + 1) = P.p (E + 1) by
      rw [show D + E + 1 = D + (E + 1) by omega, pP _ (by omega)]).trans P.outputWidth
    positiveWidth := fun k => by
      by_cases hk : k.val ≤ D
      · rw [pN _ hk]
        exact N.positiveWidth ⟨k.val, by omega⟩
      · rw [pTail _ (by omega)]
        exact P.positiveWidth ⟨k.val - D, by omega⟩
    weight := fun k i j =>
      if hlt : k.val < D then
        N.weight ⟨k.val, by omega⟩ (Fin.cast (pN (k.val + 1) (by omega)) i)
          (Fin.cast (pN _ (by omega)) j)
      else if heq : k.val = D then
        C (Fin.cast (show p (k.val + 1) = P.p 1 by rw [heq, pP 1 (by omega)]) i)
          (Fin.cast (show p k.val = N.p D by rw [heq, pN _ le_rfl]) j)
      else
        P.weight ⟨k.val - D, by omega⟩
          (Fin.cast ((pTail (k.val + 1) (by omega)).trans
            (congrArg P.p (show k.val + 1 - D = (k.val - D) + 1 by omega))) i)
          (Fin.cast (pTail k.val (by omega)) j)
    bias := fun k i =>
      if hlt : k.val < D then
        N.bias ⟨k.val, by omega⟩ (Fin.cast (pN (k.val + 1) (by omega)) i)
      else if heq : k.val = D then
        c (Fin.cast (show p (k.val + 1) = P.p 1 by rw [heq, pP 1 (by omega)]) i)
      else
        P.bias ⟨k.val - D, by omega⟩
          (Fin.cast ((pTail (k.val + 1) (by omega)).trans
            (congrArg P.p (show k.val + 1 - D = (k.val - D) + 1 by omega))) i)
  }
  have wN (k : ℕ) (hk : k < D) (i : Fin (p (k + 1))) (j : Fin (p k)) :
      R.weight ⟨k, by omega⟩ i j = N.weight ⟨k, by omega⟩
        (Fin.cast (pN (k + 1) (by omega)) i) (Fin.cast (pN k (by omega)) j) := by
    simp only [R, dif_pos hk]
  have bN (k : ℕ) (hk : k < D) (i : Fin (p (k + 1))) :
      R.bias ⟨k, by omega⟩ i = N.bias ⟨k, by omega⟩ (Fin.cast (pN (k + 1) (by omega)) i) := by
    simp only [R, dif_pos hk]
  have castHEq {s t u : ℕ} (e : s = t) (f : s = u) (i : Fin s) :
      HEq (Fin.cast e i) (Fin.cast f i) := by
    subst t
    subst u
    rfl
  have wP (k : ℕ) (hk : 0 < k) (hk' : k ≤ E)
      (i : Fin (p (D + k + 1))) (j : Fin (p (D + k))) :
      R.weight ⟨D + k, by omega⟩ i j = P.weight ⟨k, by omega⟩
        (Fin.cast (pP (k + 1) (by omega)) i) (Fin.cast (pP k hk) j) := by
    simp only [R, dif_neg (show ¬ D + k < D by omega), dif_neg (show D + k ≠ D by omega)]
    have e : D + k - D = k := by omega
    congr 1 <;> first | apply castHEq | exact Fin.ext e
  have bP (k : ℕ) (hk : 0 < k) (hk' : k ≤ E) (i : Fin (p (D + k + 1))) :
      R.bias ⟨D + k, by omega⟩ i = P.bias ⟨k, by omega⟩ (Fin.cast (pP (k + 1) (by omega)) i) := by
    simp only [R, dif_neg (show ¬ D + k < D by omega), dif_neg (show D + k ≠ D by omega)]
    have e : D + k - D = k := by omega
    congr 1 <;> first | apply castHEq | exact Fin.ext e
  have wS (i : Fin (p (D + 1))) (j : Fin (p D)) :
      R.weight ⟨D, by omega⟩ i j = C (Fin.cast (pP 1 (by omega)) i) (Fin.cast (pN D le_rfl) j) := by
    simp only [R, dif_neg (Nat.lt_irrefl D)]
    rfl
  have bS (i : Fin (p (D + 1))) :
      R.bias ⟨D, by omega⟩ i = c (Fin.cast (pP 1 (by omega)) i) := by
    simp only [R, dif_neg (Nat.lt_irrefl D)]
    rfl
  have sumCast {s t : ℕ} (h : s = t) (f : Fin t → ℝ) :
      (∑ j : Fin s, f (Fin.cast h j)) = ∑ j : Fin t, f j := by
    subst t
    rfl
  have affN (k : ℕ) (hk : k < D) (z : Fin (p k) → ℝ) (v : Fin (N.p k) → ℝ)
      (hz : ∀ j, z j = v (Fin.cast (pN k (by omega)) j)) (i : Fin (p (k + 1))) :
      R.affine ⟨k, by omega⟩ z i =
        N.affine ⟨k, by omega⟩ v (Fin.cast (pN (k + 1) (by omega)) i) := by
    simp only [VectorReLUNet.affine, wN k hk, bN k hk, hz]
    congr 1
    exact sumCast (pN k (by omega)) (fun j => N.weight ⟨k, by omega⟩
      (Fin.cast (pN (k + 1) (by omega)) i) j * v j)
  have affP (k : ℕ) (hk : 0 < k) (hle : k ≤ E) (z : Fin (p (D + k)) → ℝ)
      (v : Fin (P.p k) → ℝ) (hz : ∀ j, z j = v (Fin.cast (pP k hk) j))
      (i : Fin (p (D + k + 1))) :
      R.affine ⟨D + k, by omega⟩ z i =
        P.affine ⟨k, by omega⟩ v (Fin.cast (pP (k + 1) (by omega)) i) := by
    simp only [VectorReLUNet.affine, wP k hk hle, bP k hk hle, hz]
    congr 1
    exact sumCast (pP k hk) (fun j => P.weight ⟨k, by omega⟩
      (Fin.cast (pP (k + 1) (by omega)) i) j * v j)
  have affS (z : Fin (p D) → ℝ) (v : Fin (N.p D) → ℝ)
      (hz : ∀ j, z j = v (Fin.cast (pN D le_rfl) j)) (i : Fin (p (D + 1))) :
      R.affine ⟨D, by omega⟩ z i = P.affine b (fun t => N.affine a v (mid t))
        (Fin.cast (pP 1 (by omega)) i) := by
    let r := Fin.cast (pP 1 (by omega)) i
    simp only [VectorReLUNet.affine, wS, bS, hz]
    change (∑ j : Fin (p D), C r (Fin.cast (pN D le_rfl) j) * v (Fin.cast (pN D le_rfl) j)) + c r = _
    rw [sumCast (pN D le_rfl) (fun j => C r j * v j)]
    simp only [C, c, Matrix.mul_apply, A, B, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp only [mul_assoc, add_assoc, r]
    rfl
  have width_le {d r L : ℕ} (T : VectorReLUNet d r L) (k : Fin (L + 2)) :
      T.p k.val ≤ T.width := by
    exact Finset.le_sup (f := fun j : Fin (L + 2) => T.p j.val) (Finset.mem_univ k)
  refine ⟨R, ?_, ?_, ?_⟩
  · apply Finset.sup_le
    intro k hk
    change p k.val ≤ W
    by_cases h : k.val ≤ D
    · rw [pN _ h]
      exact (width_le N ⟨k.val, by omega⟩).trans hN
    · rw [pTail _ (by omega)]
      exact (width_le P ⟨k.val - D, by omega⟩).trans hP
  · intro x
    have hiddenN (k : ℕ) (hk : k ≤ D) (i : Fin (p k)) :
        R.hiddenEval x k (by omega) i = N.hiddenEval x k hk (Fin.cast (pN k hk) i) := by
      induction k with
      | zero =>
        rw [VectorReLUNet.hiddenEval, VectorReLUNet.hiddenEval]
        congr 1
      | succ k ih =>
        rw [VectorReLUNet.hiddenEval, VectorReLUNet.hiddenEval]
        exact congrArg (fun a : ℝ => max a 0) (affN k (by omega) _ _ (ih (by omega)) i)
    have midEval (t : Fin (P.p 0)) :
        N.affine a (N.hiddenEval x D le_rfl) (mid t) = P.hiddenEval (N.eval x) 0 (by omega) t := by
      rw [VectorReLUNet.hiddenEval]
      unfold VectorReLUNet.eval
      rfl
    have atSplice (i : Fin (p (D + 1))) :
        R.affine ⟨D, by omega⟩ (R.hiddenEval x D (by omega)) i =
          P.affine b (P.hiddenEval (N.eval x) 0 (by omega)) (Fin.cast (pP 1 (by omega)) i) := by
      rw [affS _ _ (hiddenN D le_rfl)]
      simp only [midEval]
    have hiddenP (k : ℕ) (hk : 0 < k) (hle : k ≤ E) (i : Fin (p (D + k))) :
        R.hiddenEval x (D + k) (by omega) i =
          P.hiddenEval (N.eval x) k hle (Fin.cast (pP k hk) i) := by
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          change max _ 0 = max _ 0
          exact congrArg (fun a : ℝ => max a 0) (atSplice i)
        | succ k =>
          change max _ 0 = max _ 0
          exact congrArg (fun a : ℝ => max a 0)
            (affP (k + 1) (by omega) (by omega) _ _ (ih (by omega) (by omega)) i)
    funext i
    unfold VectorReLUNet.eval
    by_cases hE : E = 0
    · subst E
      exact atSplice _
    · exact affP E (by omega) le_rfl _ _ (hiddenP E (by omega) le_rfl) _
  · classical
    let S {d r L : ℕ} (T : VectorReLUNet d r L) (k : Fin (L + 1)) :=
      { a : ℝ | ∃ I J, T.admissible (k.val + 1) I ∧ T.admissible k.val J ∧
        a = T.submatrixNorm k I J }
    have admExists {d r L : ℕ} (T : VectorReLUNet d r L) (k : ℕ) :
        ∃ I, T.admissible k I := by
      cases k with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ k =>
        by_cases h : k < L
        · exact ⟨∅, by simp [VectorReLUNet.admissible, h]⟩
        · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, h]⟩
    have Sne {d r L : ℕ} (T : VectorReLUNet d r L) (k : Fin (L + 1)) :
        (S T k).Nonempty := by
      obtain ⟨I, hI⟩ := admExists T (k.val + 1)
      obtain ⟨J, hJ⟩ := admExists T k.val
      exact ⟨_, I, J, hI, hJ, rfl⟩
    have Sbdd {d r L : ℕ} (T : VectorReLUNet d r L) (k : Fin (L + 1)) :
        BddAbove (S T k) := by
      apply Set.Finite.bddAbove
      refine (Set.finite_range (fun IJ : Finset (Fin (T.p (k.val + 1))) × Finset (Fin (T.p k.val)) =>
        T.submatrixNorm k IJ.1 IJ.2)).subset ?_
      rintro _ ⟨I, J, hI, hJ, rfl⟩
      exact ⟨(I, J), rfl⟩
    have sub_le {d r L : ℕ} (T : VectorReLUNet d r L) (k : Fin (L + 1))
        (I : Finset (Fin (T.p (k.val + 1)))) (J : Finset (Fin (T.p k.val)))
        (hI : T.admissible (k.val + 1) I) (hJ : T.admissible k.val J) :
        T.submatrixNorm k I J ≤ T.layerSSNP k :=
      le_csSup (Sbdd T k) ⟨I, J, hI, hJ, rfl⟩
    have layer_nonneg {d r L : ℕ} (T : VectorReLUNet d r L) (k : Fin (L + 1)) :
        0 ≤ T.layerSSNP k := by
      obtain ⟨I, hI⟩ := admExists T (k.val + 1)
      obtain ⟨J, hJ⟩ := admExists T k.val
      apply le_trans _ (sub_le T k I J hI hJ)
      unfold VectorReLUNet.submatrixNorm
      split
      · exact le_rfl
      · exact norm_nonneg _
    have layer_le {d r L : ℕ} (T : VectorReLUNet d r L) (k : Fin (L + 1)) (v : ℝ)
        (hv : ∀ I J, T.admissible (k.val + 1) I → T.admissible k.val J →
          T.submatrixNorm k I J ≤ v) : T.layerSSNP k ≤ v := by
      apply csSup_le (Sne T k)
      rintro _ ⟨I, J, hI, hJ, rfl⟩
      exact hv I J hI hJ
    let fcast {s t : ℕ} (h : s = t) : Fin s ≃ Fin t := (Fin.castOrderIso h).toEquiv
    let sel {s t : ℕ} (h : s = t) (I : Finset (Fin s)) := I.map (fcast h).toEmbedding
    have sel_adm {d' r' L' d r L k l : ℕ} (T : VectorReLUNet d' r' L') (U : VectorReLUNet d r L)
        (e : T.p (k + 1) = U.p (l + 1)) (hkl : k < L' ↔ l < L)
        (hOpp : ∀ (hk : k < L') (hl : l < L) i j,
          (U.weight ⟨l, by omega⟩ (Fin.cast e i), U.bias ⟨l, by omega⟩ (Fin.cast e i)) =
          (-U.weight ⟨l, by omega⟩ (Fin.cast e j), -U.bias ⟨l, by omega⟩ (Fin.cast e j)) →
          (T.weight ⟨k, by omega⟩ i, T.bias ⟨k, by omega⟩ i) =
          (-T.weight ⟨k, by omega⟩ j, -T.bias ⟨k, by omega⟩ j))
        (I : Finset (Fin (T.p (k + 1)))) (hI : T.admissible (k + 1) I) :
        U.admissible (l + 1) (sel e I) := by
      by_cases hk : k < L'
      · have hl := hkl.mp hk
        simp only [VectorReLUNet.admissible, dif_pos hk] at hI
        simp only [VectorReLUNet.admissible, dif_pos hl]
        intro i j hi hj hij he
        obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
        obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
        exact hI i' j' hi' hj' (fun h => hij (congrArg (fcast e) h)) (hOpp hk hl i' j' he)
      · have hl : ¬ l < L := fun h => hk (hkl.mpr h)
        simp only [VectorReLUNet.admissible, dif_neg hk] at hI
        simp only [VectorReLUNet.admissible, dif_neg hl]
        exact hI ▸ Finset.map_univ_equiv (fcast e)
    have admN (k : ℕ) (hk : k ≤ D) (I : Finset (Fin (p k))) (hI : R.admissible k I) :
        N.admissible k (sel (pN k hk) I) := by
      cases k with
      | zero =>
        change I = Finset.univ at hI
        exact hI ▸ Finset.map_univ_equiv (fcast (pN 0 hk))
      | succ k =>
        refine sel_adm R N (pN (k + 1) hk) (by omega) ?_ I hI
        intro hr hn i j h
        apply Prod.ext
        · funext t
          simp only [Pi.neg_apply, wN k hn]
          exact congrFun (congrArg Prod.fst h) (Fin.cast (pN k (by omega)) t)
        · simp only [bN k hn]
          exact congrArg Prod.snd h
    have admP (k : ℕ) (hk : 0 < k) (hle : k ≤ E + 1) (I : Finset (Fin (p (D + k))))
        (hI : R.admissible (D + k) I) : P.admissible k (sel (pP k hk) I) := by
      cases k with
      | zero => omega
      | succ k =>
        refine sel_adm (k := D + k) (l := k) R P (pP (k + 1) hk) (by omega) ?_ I hI
        intro hr hp i j h
        cases k with
        | zero =>
          have hw (t : Fin (P.p 0)) : B (Fin.cast (pP 1 hk) i) t = - B (Fin.cast (pP 1 hk) j) t :=
            congrFun (congrArg Prod.fst h) t
          have hb : P.bias b (Fin.cast (pP 1 hk) i) = -P.bias b (Fin.cast (pP 1 hk) j) :=
            congrArg Prod.snd h
          apply Prod.ext
          · funext t
            change R.weight ⟨D, by omega⟩ i t = -R.weight ⟨D, by omega⟩ j t
            rw [wS, wS]
            simp only [C, Matrix.mul_apply, hw, neg_mul, Finset.sum_neg_distrib]
          · change R.bias ⟨D, by omega⟩ i = -R.bias ⟨D, by omega⟩ j
            rw [bS, bS]
            simp only [c, hw, hb, neg_mul, Finset.sum_neg_distrib, neg_add]
        | succ k =>
          apply Prod.ext
          · funext t
            change R.weight ⟨D + (k + 1), by omega⟩ i t = -R.weight ⟨D + (k + 1), by omega⟩ j t
            rw [wP (k + 1) (by omega) (by omega), wP (k + 1) (by omega) (by omega)]
            exact congrFun (congrArg Prod.fst h) (Fin.cast (pP (k + 1) (by omega)) t)
          · change R.bias ⟨D + (k + 1), by omega⟩ i = -R.bias ⟨D + (k + 1), by omega⟩ j
            rw [bP (k + 1) (by omega) (by omega), bP (k + 1) (by omega) (by omega)]
            exact congrArg Prod.snd h
    let Mclm {i j : Type} [Fintype i] [Fintype j] [DecidableEq j] (M : Matrix i j ℝ) :=
      (Matrix.toEuclideanLin M).toContinuousLinearMap
    have matApply {i j : Type} [Fintype i] [Fintype j] [DecidableEq j] (M : Matrix i j ℝ)
        (x : EuclideanSpace ℝ j) : Mclm M x = WithLp.toLp 2 (M.mulVec x.ofLp) := by
      change (Matrix.toEuclideanLin M) x = _
      conv_lhs => rw [← WithLp.toLp_ofLp 2 x]
      rw [Matrix.toEuclideanLin_toLp, Matrix.toLin'_apply]
    have mat_mul_le {i j k : Type} [Fintype i] [Fintype j] [Fintype k] [DecidableEq j] [DecidableEq k]
        (U : Matrix i j ℝ) (V : Matrix j k ℝ) : ‖Mclm (U * V)‖ ≤ ‖Mclm U‖ * ‖Mclm V‖ := by
      have he : Mclm (U * V) = (Mclm U).comp (Mclm V) := by
        ext x
        simp only [ContinuousLinearMap.comp_apply, matApply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
      rw [he]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    have mat_reindex_le {i j i' j' : Type} [Fintype i] [Fintype i']
        [Fintype j] [Fintype j'] [DecidableEq j] [DecidableEq j']
        (M : Matrix i j ℝ) (ei : i' ≃ i) (ej : j' ≃ j) :
        ‖Mclm (M.submatrix ei ej)‖ ≤ ‖Mclm M‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      let y : EuclideanSpace ℝ j := WithLp.toLp 2 (x.ofLp ∘ ej.symm)
      have hy : ‖y‖ = ‖x‖ := by
        simp only [EuclideanSpace.norm_eq, y, WithLp.ofLp_toLp, Function.comp_apply]
        rw [ej.symm.sum_comp (fun u => ‖x.ofLp u‖ ^ 2)]
      have hout : ‖Mclm (M.submatrix ei ej) x‖ = ‖Mclm M y‖ := by
        simp only [matApply, Matrix.submatrix_mulVec_equiv, EuclideanSpace.norm_eq,
          y, WithLp.ofLp_toLp, Function.comp_apply]
        rw [ei.sum_comp (fun u => ‖(M.mulVec (x.ofLp ∘ ej.symm)) u‖ ^ 2)]
      rw [hout, ← hy]
      exact ContinuousLinearMap.le_opNorm _ _
    let selectMatrix {i j : Type} (M : Matrix i j ℝ) (I : Finset i) (J : Finset j) :=
      M.submatrix (fun u : {u // u ∈ I} => u.val) (fun v : {v // v ∈ J} => v.val)
    let subEquiv {i j : Type} (e : i ≃ j) (I : Finset i) :
        {u // u ∈ I} ≃ {v // v ∈ I.map e.toEmbedding} :=
      Equiv.ofBijective (fun u => ⟨e u.val, Finset.mem_map.mpr ⟨u.val, u.property, rfl⟩⟩) (by
        constructor
        · intro u v h
          apply Subtype.ext
          exact e.injective (congrArg Subtype.val h)
        · intro v
          obtain ⟨u, hu, ehu⟩ := Finset.mem_map.mp v.property
          exact ⟨⟨u, hu⟩, Subtype.ext ehu⟩)
    have subEquiv_val {i j : Type} (e : i ≃ j) (I : Finset i) (u : {u // u ∈ I}) :
        (subEquiv e I u).val = e u.val := rfl
    have sub_reindex {d r L d' r' L' : ℕ} (T : VectorReLUNet d r L) (U : VectorReLUNet d' r' L')
        (k : Fin (L + 1)) (l : Fin (L' + 1))
        (er : T.p (k.val + 1) = U.p (l.val + 1)) (ec : T.p k.val = U.p l.val)
        (hw : ∀ i j, T.weight k i j = U.weight l (Fin.cast er i) (Fin.cast ec j))
        (I : Finset (Fin (T.p (k.val + 1)))) (J : Finset (Fin (T.p k.val))) :
        T.submatrixNorm k I J ≤ U.submatrixNorm l (sel er I) (sel ec J) := by
      unfold VectorReLUNet.submatrixNorm
      simp only [sel, Finset.map_eq_empty]
      split
      · exact le_rfl
      · change ‖Mclm (selectMatrix (T.weight k) I J)‖ ≤
          ‖Mclm (selectMatrix (U.weight l) (sel er I) (sel ec J))‖
        have he : selectMatrix (T.weight k) I J =
            (selectMatrix (U.weight l) (sel er I) (sel ec J)).submatrix
              (subEquiv (fcast er) I) (subEquiv (fcast ec) J) := by
          funext i j
          exact hw i.val j.val
        rw [he]
        exact mat_reindex_le _ _ _
    have layN (k : ℕ) (hk : k < D) :
        R.layerSSNP ⟨k, by omega⟩ ≤ N.layerSSNP ⟨k, by omega⟩ := by
      apply layer_le
      intro I J hI hJ
      exact (sub_reindex R N _ _ (pN (k + 1) (by omega)) (pN k (by omega)) (wN k hk) I J).trans
        (sub_le N _ _ _ (admN (k + 1) (by omega) I hI) (admN k (by omega) J hJ))
    have layP (k : ℕ) (hk : 0 < k) (hle : k ≤ E) :
        R.layerSSNP ⟨D + k, by omega⟩ ≤ P.layerSSNP ⟨k, by omega⟩ := by
      apply layer_le
      intro I J hI hJ
      exact (sub_reindex R P _ _ (pP (k + 1) (by omega)) (pP k hk) (wP k hk hle) I J).trans
        (sub_le P _ _ _ (admP (k + 1) (by omega) (by omega) I hI) (admP k hk (by omega) J hJ))
    let fullEquiv (i : Type) [Fintype i] : i ≃ {u : i // u ∈ (Finset.univ : Finset i)} :=
      { toFun := fun u => ⟨u, Finset.mem_univ u⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have fullNe (s : ℕ) (hs : 0 < s) : (Finset.univ : Finset (Fin s)) ≠ ∅ := by
      intro h
      have hx := Finset.mem_univ (⟨0, hs⟩ : Fin s)
      simpa only [h, Finset.notMem_empty] using hx
    have layS : R.layerSSNP ⟨D, by omega⟩ ≤ P.layerSSNP b * N.layerSSNP a := by
      apply layer_le
      intro I J hI hJ
      by_cases hempty : I = ∅ ∨ J = ∅
      · rw [VectorReLUNet.submatrixNorm, if_pos hempty]
        exact mul_nonneg (layer_nonneg P b) (layer_nonneg N a)
      let er := pP 1 (by omega)
      let ec := pN D le_rfl
      let I' := sel er I
      let J' := sel ec J
      have admI : P.admissible 1 I' := admP 1 (by omega) (by omega) I hI
      have admJ : N.admissible D J' := admN D le_rfl J hJ
      have hfP : P.admissible 0 Finset.univ := rfl
      have hfN : N.admissible (D + 1) Finset.univ := by simp [VectorReLUNet.admissible]
      have hneP : ¬ (I' = ∅ ∨ (Finset.univ : Finset (Fin (P.p 0))) = ∅) := by
        rintro (h | h)
        · exact hempty (Or.inl (Finset.map_eq_empty.mp h))
        · exact fullNe _ (P.positiveWidth ⟨0, by omega⟩) h
      have hneN : ¬ ((Finset.univ : Finset (Fin (N.p (D + 1)))) = ∅ ∨ J' = ∅) := by
        rintro (h | h)
        · exact fullNe _ (N.positiveWidth ⟨D + 1, by omega⟩) h
        · exact hempty (Or.inr (Finset.map_eq_empty.mp h))
      let eI := subEquiv (fcast er) I
      let eJ := subEquiv (fcast ec) J
      let BB := selectMatrix B I' Finset.univ
      let AA := selectMatrix (N.weight a) Finset.univ J'
      let e0 := fullEquiv (Fin (P.p 0))
      let e1 := mid.trans (fullEquiv (Fin (N.p (D + 1))))
      let BB' := BB.submatrix (Equiv.refl _) e0
      let AA' := AA.submatrix e1 (Equiv.refl _)
      have hb' : ‖Mclm BB'‖ ≤ ‖Mclm BB‖ := mat_reindex_le BB _ _
      have ha' : ‖Mclm AA'‖ ≤ ‖Mclm AA‖ := mat_reindex_le AA _ _
      have hBB : ‖Mclm BB‖ ≤ P.layerSSNP b := by
        have h := sub_le P b I' Finset.univ admI hfP
        rw [VectorReLUNet.submatrixNorm, if_neg hneP] at h
        exact h
      have hAA : ‖Mclm AA‖ ≤ N.layerSSNP a := by
        have h := sub_le N a Finset.univ J' hfN admJ
        rw [VectorReLUNet.submatrixNorm, if_neg hneN] at h
        exact h
      have hm' : selectMatrix (R.weight ⟨D, by omega⟩) I J = (BB' * AA').submatrix eI eJ := by
        funext i j
        change R.weight ⟨D, by omega⟩ i.val j.val = (BB' * AA') (eI i) (eJ j)
        rw [wS]
        rfl
      rw [VectorReLUNet.submatrixNorm, if_neg hempty]
      change ‖Mclm (selectMatrix (R.weight ⟨D, by omega⟩) I J)‖ ≤ _
      rw [hm']
      calc
        _ ≤ ‖Mclm (BB' * AA')‖ := mat_reindex_le _ eI eJ
        _ ≤ ‖Mclm BB'‖ * ‖Mclm AA'‖ := mat_mul_le _ _
        _ ≤ _ := mul_le_mul (hb'.trans hBB) (ha'.trans hAA) (norm_nonneg _) (layer_nonneg P b)
    have prodR : R.ssnp = (∏ k : Fin D, R.layerSSNP (Fin.castAdd (E + 1) k)) *
        (R.layerSSNP (Fin.natAdd D (0 : Fin (E + 1))) *
          ∏ k : Fin E, R.layerSSNP (Fin.natAdd D k.succ)) := by
      calc
        R.ssnp = (∏ k : Fin D, R.layerSSNP (Fin.castAdd (E + 1) k)) *
            ∏ k : Fin (E + 1), R.layerSSNP (Fin.natAdd D k) :=
          Fin.prod_univ_add (a := D) (b := E + 1) (fun k => R.layerSSNP k)
        _ = _ := congrArg (fun z : ℝ => (∏ k : Fin D, R.layerSSNP (Fin.castAdd (E + 1) k)) * z)
          (Fin.prod_univ_succ (fun k : Fin (E + 1) => R.layerSSNP (Fin.natAdd D k)))
    have prodN : N.ssnp = (∏ k : Fin D, N.layerSSNP k.castSucc) * N.layerSSNP a :=
      Fin.prod_univ_castSucc (fun k : Fin (D + 1) => N.layerSSNP k)
    have prodP : P.ssnp = P.layerSSNP b * ∏ k : Fin E, P.layerSSNP k.succ :=
      Fin.prod_univ_succ (fun k : Fin (E + 1) => P.layerSSNP k)
    rw [prodR, prodN, prodP]
    have hleft : (∏ k : Fin D, R.layerSSNP (Fin.castAdd (E + 1) k)) ≤
        ∏ k : Fin D, N.layerSSNP k.castSucc := by
      apply Finset.prod_le_prod (fun k _ => layer_nonneg R _)
      intro k _
      exact layN k.val k.isLt
    have hright : (∏ k : Fin E, R.layerSSNP (Fin.natAdd D k.succ)) ≤
        ∏ k : Fin E, P.layerSSNP k.succ := by
      apply Finset.prod_le_prod (fun k _ => layer_nonneg R _)
      intro k _
      exact layP (k.val + 1) (by omega) (by omega)
    have hmid : R.layerSSNP (Fin.natAdd D (0 : Fin (E + 1))) ≤ P.layerSSNP b * N.layerSSNP a := by
      have e : Fin.natAdd D (0 : Fin (E + 1)) = (⟨D, by omega⟩ : Fin (D + E + 1)) := by
        apply Fin.ext
        rw [Fin.val_natAdd]
        exact Nat.add_zero D
      rw [e]
      exact layS
    calc
      _ ≤ (∏ k : Fin D, N.layerSSNP k.castSucc) *
          ((P.layerSSNP b * N.layerSSNP a) * ∏ k : Fin E, P.layerSSNP k.succ) :=
        mul_le_mul hleft
          (mul_le_mul hmid hright (Finset.prod_nonneg (fun k _ => layer_nonneg R _))
            (mul_nonneg (layer_nonneg P b) (layer_nonneg N a)))
          (mul_nonneg (layer_nonneg R _) (Finset.prod_nonneg (fun k _ => layer_nonneg R _)))
          (Finset.prod_nonneg (fun k _ => layer_nonneg N _))
      _ = _ := by
        change (∏ k : Fin D, N.layerSSNP k.castSucc) *
          ((P.layerSSNP b * N.layerSSNP a) * ∏ k : Fin E, P.layerSSNP k.succ) =
          (P.layerSSNP b * ∏ k : Fin E, P.layerSSNP k.succ) *
            ((∏ k : Fin D, N.layerSSNP k.castSucc) * N.layerSSNP a)
        ring
  /- @proof-region region.target-node.session.9f4dd220d7a102c1 end -/

end

end Statlib.Imported
