import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes.Node_3949089798_fa632794_933fdda9
open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem serial_vector_relu_assembly_114ca97f : ∀ (d E t w : ℕ) (hd : 0 < d) (hE : 0 < E) (ht : 0 < t) (hw : d + 1 ≤ w)
    (U : Fin t → VectorReLUNet (d + 1) (d + 1) E)
    (hwidth : ∀ (i : Fin t) (k : Fin (E + 2)), (U i).p k.val ≤ w)
    (g : Fin t → ℝ) (hg : ∀ i : Fin t, 0 ≤ g i)
    (hssnp : ∀ i : Fin t, (U i).ssnp ≤ g i),
    ∃ R : ReLUNet d (t * E),
      (∀ k : Fin (t * E + 2), R.p k.val ≤ w) ∧
      R.ssnp ≤ (∏ i : Fin t, g i) ∧
      ∀ x : Fin d → ℝ,
        R.eval x =
          (List.finRange t).foldl (fun z (i : Fin t) => (U i).eval z)
            (Fin.snoc x (1 : ℝ)) (Fin.last d) - 1 := by
  /- @proof-region region.target-node.session.78c8110e82eb8995 begin -/
  classical
  intro d E t w hd hE ht hw U hwidth g hg hssnp
  have vLayer (n : ℕ) (N : VectorReLUNet (d + 1) (d + 1) n)
      (k : Fin (n + 1)) :
      0 ≤ N.layerSSNP k ∧
        ∀ I J, N.admissible (k.val + 1) I → N.admissible k.val J →
          N.submatrixNorm k I J ≤ N.layerSSNP k := by
    let S : Set ℝ := { a | ∃ I J, N.admissible (k.val + 1) I ∧
      N.admissible k.val J ∧ a = N.submatrixNorm k I J }
    have hb : BddAbove S := by
      apply Set.Finite.bddAbove
      apply (Set.finite_range (fun ij : Finset (Fin (N.p (k.val + 1))) ×
        Finset (Fin (N.p k.val)) => N.submatrixNorm k ij.1 ij.2)).subset
      rintro a ⟨I, J, _, _, rfl⟩
      exact ⟨(I, J), rfl⟩
    have ha (m : ℕ) (hm : m < n + 2) : ∃ I, N.admissible m I := by
      cases m with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ j =>
        by_cases hj : j < n
        · have hp := N.positiveWidth ⟨j + 1, hm⟩
          let i : Fin (N.p (j + 1)) := ⟨0, hp⟩
          refine ⟨{i}, ?_⟩
          simp only [VectorReLUNet.admissible, dif_pos hj]
          intro a b ha hb hab
          exact (hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
        · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hj]⟩
    have hle I J (hI : N.admissible (k.val + 1) I) (hJ : N.admissible k.val J) :
        N.submatrixNorm k I J ≤ N.layerSSNP k :=
      le_csSup hb ⟨I, J, hI, hJ, rfl⟩
    refine ⟨?_, hle⟩
    obtain ⟨I, hI⟩ := ha (k.val + 1) (by have := k.isLt; omega)
    obtain ⟨J, hJ⟩ := ha k.val (by have := k.isLt; omega)
    apply le_trans _ (hle I J hI hJ)
    unfold VectorReLUNet.submatrixNorm
    split
    · exact le_rfl
    · exact norm_nonneg _
  have vNonneg (n : ℕ) (N : VectorReLUNet (d + 1) (d + 1) n) : 0 ≤ N.ssnp := by
    unfold VectorReLUNet.ssnp
    exact Finset.prod_nonneg (fun k _ => (vLayer n N k).1)
  have serial (n : ℕ) (hn : 0 < n)
      (F : Fin n → VectorReLUNet (d + 1) (d + 1) E)
      (hF : ∀ i (k : Fin (E + 2)), (F i).p k.val ≤ w)
      (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (hf : ∀ i, (F i).ssnp ≤ b i) :
      ∃ N : VectorReLUNet (d + 1) (d + 1) (n * E),
        (∀ k : Fin (n * E + 2), N.p k.val ≤ w) ∧ N.ssnp ≤ (∏ i, b i) ∧
        ∀ z : Fin (d + 1) → ℝ, N.eval z =
          (List.finRange n).foldl (fun z i => (F i).eval z) z := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 0
      · subst n
        rw [Nat.one_mul, Fin.prod_univ_one]
        refine ⟨F 0, hF 0, hf 0, ?_⟩
        intro z
        rfl
      · have hn' : 0 < n := by omega
        obtain ⟨A, hAw, hAb, hAe⟩ := ih hn' (fun i => F i.castSucc)
          (fun i => hF i.castSucc) (fun i => b i.castSucc)
          (fun i => hb i.castSucc) (fun i => hf i.castSucc)
        obtain ⟨C, hCw, hCb, hCe⟩ := vector_relu_binary_concat_fa632794
          (d + 1) (n * E) E w (by omega) (Nat.mul_pos hn' hE) hE
          A (F (Fin.last n)) hAw (hF (Fin.last n))
        rw [Nat.succ_mul]
        refine ⟨C, hCw, ?_, ?_⟩
        · rw [Fin.prod_univ_castSucc]
          exact hCb.trans (mul_le_mul hAb (hf (Fin.last n))
            (vNonneg E (F (Fin.last n)))
            (Finset.prod_nonneg (fun i _ => hb i.castSucc)))
        · intro z
          rw [hCe, hAe, List.finRange_succ_last, List.foldl_append, List.foldl_map]
          rfl
  obtain ⟨N, hNw, hNb, hNe⟩ := serial t ht U hwidth g hg hssnp
  generalize hL : t * E = L at N hNw hNb hNe ⊢
  have hLpos : 0 < L := hL ▸ Nat.mul_pos ht hE
  let p (m : ℕ) := if m = 0 then d else if m = L + 1 then 1 else N.p m
  have p0 : p 0 = d := by simp [p]
  have pEnd : p (L + 1) = 1 := by simp [p]
  have pMid (m : ℕ) (hm : 0 < m) (hmL : m ≤ L) : p m = N.p m := by
    have hm0 : m ≠ 0 := by omega
    have hm1 : m ≠ L + 1 := by omega
    simp [p, hm0, hm1]
  let inLast : Fin (N.p 0) := Fin.cast N.inputWidth.symm (Fin.last d)
  let outLast : Fin (N.p (L + 1)) := Fin.cast N.outputWidth.symm (Fin.last d)
  let emb (m : ℕ) (hm : m ≤ L + 1) : Fin (p m) ↪ Fin (N.p m) := by
    by_cases h0 : m = 0
    · subst m
      exact ⟨fun i => Fin.cast N.inputWidth.symm (Fin.castSucc (Fin.cast p0 i)),
        (Fin.cast_injective _).comp ((Fin.castSucc_injective _).comp (Fin.cast_injective _))⟩
    by_cases h1 : m = L + 1
    · subst m
      exact ⟨fun _ => outLast, fun a b _ => by
        apply Fin.ext
        have ha := (Fin.cast pEnd a).isLt
        have hb := (Fin.cast pEnd b).isLt
        change a.val < 1 at ha
        change b.val < 1 at hb
        omega⟩
    exact ⟨Fin.cast (pMid m (by omega) (by omega)), Fin.cast_injective _⟩
  have e0 (hm : 0 ≤ L + 1) (j : Fin (p 0)) :
      emb 0 hm j = Fin.cast N.inputWidth.symm (Fin.castSucc (Fin.cast p0 j)) := by
    simp [emb]
  have eEnd (hm : L + 1 ≤ L + 1) (i : Fin (p (L + 1))) :
      emb (L + 1) hm i = outLast := by
    simp [emb]
  have eMid (m : ℕ) (hm : 0 < m) (hmL : m ≤ L) (h : m ≤ L + 1) (i : Fin (p m)) :
      emb m h i = Fin.cast (pMid m hm hmL) i := by
    have hm0 : m ≠ 0 := by omega
    have hm1 : m ≠ L + 1 := by omega
    simp [emb, hm0, hm1]
  have esurj (m : ℕ) (hm : 0 < m) (hmL : m ≤ L) (h : m ≤ L + 1) :
      Function.Surjective (emb m h) := by
    intro j
    refine ⟨Fin.cast (pMid m hm hmL).symm j, ?_⟩
    rw [eMid m hm hmL]
    apply Fin.ext
    rfl
  let R : ReLUNet d L := {
    p := p
    inputWidth := p0
    outputWidth := pEnd
    positiveWidth := fun k => by
      by_cases h0 : k.val = 0
      · rw [h0, p0]; exact hd
      by_cases h1 : k.val = L + 1
      · rw [h1, pEnd]; omega
      rw [pMid k.val (by omega) (by have := k.isLt; omega)]
      exact N.positiveWidth k
    weight := fun k i j => N.weight k (emb (k.val + 1) (by have := k.isLt; omega) i)
      (emb k.val (by have := k.isLt; omega) j)
    bias := fun k i =>
      let i' := emb (k.val + 1) (by have := k.isLt; omega) i
      N.bias k i' + if h : k.val = 0 then
        N.weight k i' (Fin.cast (congrArg N.p h.symm) inLast)
      else if k.val = L then -1 else 0 }
  have hRw (k : Fin (L + 2)) : R.p k.val ≤ w := by
    change p k.val ≤ w
    by_cases h0 : k.val = 0
    · rw [h0, p0]; omega
    by_cases h1 : k.val = L + 1
    · rw [h1, pEnd]; omega
    rw [pMid k.val (by omega) (by have := k.isLt; omega)]
    exact hNw k
  have hRe (x : Fin d → ℝ) : R.eval x = N.eval (Fin.snoc x (1 : ℝ)) (Fin.last d) - 1 := by
    let z : Fin (d + 1) → ℝ := Fin.snoc x (1 : ℝ)
    have b0 : ∀ i : Fin (p (0 + 1)),
        R.affine ⟨0, by omega⟩ (R.hiddenEval x 0 (by omega)) i =
          N.affine ⟨0, by omega⟩ (N.hiddenEval z 0 (by omega)) (emb 1 (by omega) i) := by
      intro i
      let i' := emb 1 (by omega) i
      let W := N.weight ⟨0, by omega⟩ i'
      let b := N.bias ⟨0, by omega⟩ i'
      change (∑ j : Fin (p 0), W (emb 0 (by omega) j) * x (Fin.cast p0 j)) +
          (b + (if h : (0 : ℕ) = 0 then W (Fin.cast (congrArg N.p h.symm) inLast)
            else if (0 : ℕ) = L then -1 else 0)) =
        (∑ j : Fin (N.p 0), W j * z (Fin.cast N.inputWidth j)) + b
      have h1 : (∑ j : Fin (p 0), W (emb 0 (by omega) j) * x (Fin.cast p0 j)) =
          ∑ j : Fin d, W (Fin.cast N.inputWidth.symm j.castSucc) * x j := by
        apply Fintype.sum_bijective (Fin.cast p0)
        · refine ⟨Fin.cast_injective _, ?_⟩
          intro j
          exact ⟨Fin.cast p0.symm j, Fin.ext rfl⟩
        · intro j
          rw [e0]
      have h2 : (∑ j : Fin (N.p 0), W j * z (Fin.cast N.inputWidth j)) =
          ∑ j : Fin (d + 1), W (Fin.cast N.inputWidth.symm j) * z j := by
        apply Fintype.sum_bijective (Fin.cast N.inputWidth)
        · refine ⟨Fin.cast_injective _, ?_⟩
          intro j
          exact ⟨Fin.cast N.inputWidth.symm j, Fin.ext rfl⟩
        · intro j
          simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [h1, h2, Fin.sum_univ_castSucc]
      rw [dif_pos (show (0 : ℕ) = 0 from rfl)]
      simp only [Fin.cast_eq_self, z, Fin.snoc_castSucc, Fin.snoc_last, mul_one, inLast]
      ring
    have aff (k : Fin (L + 1)) (hk : 0 < k.val)
        (y : Fin (N.p k.val) → ℝ) (i : Fin (p (k.val + 1))) :
        R.affine k (fun j => y (emb k.val (by have := k.isLt; omega) j)) i =
          N.affine k y (emb (k.val + 1) (by have := k.isLt; omega) i) +
            (if k.val = L then -1 else 0) := by
      let j' := emb (k.val + 1) (by have := k.isLt; omega) i
      have hsum : (∑ j : Fin (p k.val), N.weight k j'
            (emb k.val (by have := k.isLt; omega) j) * y (emb k.val (by have := k.isLt; omega) j)) =
          ∑ j : Fin (N.p k.val), N.weight k j' j * y j := by
        apply Fintype.sum_bijective (emb k.val (by have := k.isLt; omega))
        · exact ⟨(emb k.val _).injective, esurj k.val hk (by have := k.isLt; omega) _⟩
        · intro j; rfl
      have hk0 : k.val ≠ 0 := by omega
      change (∑ j : Fin (p k.val), N.weight k j' (emb k.val (by have := k.isLt; omega) j) *
        y (emb k.val (by have := k.isLt; omega) j)) +
          (N.bias k j' + (if h : k.val = 0 then N.weight k j' (Fin.cast (congrArg N.p h.symm) inLast)
            else if k.val = L then -1 else 0)) =
        (∑ j : Fin (N.p k.val), N.weight k j' j * y j) + N.bias k j' +
          (if k.val = L then -1 else 0)
      rw [hsum, dif_neg hk0]
      ring
    have hs (m : ℕ) (hm : 0 < m) (hmL : m ≤ L) (i : Fin (p m)) :
        R.hiddenEval x m hmL i = N.hiddenEval z m hmL (emb m (by omega) i) := by
      induction m with
      | zero => omega
      | succ m ih =>
        simp only [ReLUNet.hiddenEval, VectorReLUNet.hiddenEval]
        by_cases h0 : m = 0
        · subst m
          rw [b0]
        · have he : R.hiddenEval x m (by omega) =
              fun j => N.hiddenEval z m (by omega) (emb m (by omega) j) :=
            funext (ih (by omega) (by omega))
          rw [he, aff _ (by exact Nat.pos_of_ne_zero h0)]
          simp [show m ≠ L by omega]
    have he : R.hiddenEval x L le_rfl =
        fun j => N.hiddenEval z L le_rfl (emb L (by omega) j) :=
      funext (hs L hLpos le_rfl)
    unfold ReLUNet.eval VectorReLUNet.eval
    rw [he, aff _ hLpos, eEnd]
    rw [if_pos (show (L : ℕ) = L from rfl)]
    rfl
  let sel (m : ℕ) (hm : m ≤ L + 1) (I : Finset (Fin (p m))) : Finset (Fin (N.p m)) :=
    if m = 0 ∨ m = L + 1 then Finset.univ else I.map (emb m hm)
  have memSel (m : ℕ) (hm : m ≤ L + 1) (I : Finset (Fin (p m))) (i : Fin (p m))
      (hi : i ∈ I) : emb m hm i ∈ sel m hm I := by
    by_cases h : m = 0 ∨ m = L + 1
    · simp [sel, h]
    · simp only [sel, if_neg h]
      exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  have hadm (m : ℕ) (hm : m ≤ L + 1) (I : Finset (Fin (p m)))
      (hI : R.admissible m I) : N.admissible m (sel m hm I) := by
    cases m with
    | zero => simp [sel, VectorReLUNet.admissible]
    | succ m =>
      by_cases h : m < L
      · have hn : ¬ (m + 1 = 0 ∨ m + 1 = L + 1) := by omega
        simp only [VectorReLUNet.admissible, dif_pos h, sel, if_neg hn]
        simp only [ReLUNet.admissible, dif_pos h] at hI
        intro a b ha hb hab hop
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
        have hij : i ≠ j := fun e => hab (congrArg (emb (m + 1) hm) e)
        apply hI i j hi hj hij
        let k : Fin (L + 1) := ⟨m, by omega⟩
        let a' := emb (m + 1) hm i
        let b' := emb (m + 1) hm j
        have hw' : N.weight k a' = -N.weight k b' := congrArg Prod.fst hop
        have hb' : N.bias k a' = -N.bias k b' := congrArg Prod.snd hop
        have hwAt (v : Fin (N.p k.val)) : N.weight k a' v = - N.weight k b' v :=
          congrFun hw' v
        apply Prod.ext
        · funext v
          exact hwAt (emb m (by omega) v)
        · change N.bias k a' + (if h0 : m = 0 then
              N.weight k a' (Fin.cast (congrArg N.p h0.symm) inLast) else if m = L then -1 else 0) =
            -(N.bias k b' + (if h0 : m = 0 then
              N.weight k b' (Fin.cast (congrArg N.p h0.symm) inLast) else if m = L then -1 else 0))
          by_cases h0 : m = 0
          · rw [dif_pos h0, dif_pos h0, hb', hwAt]
            ring
          · rw [dif_neg h0, dif_neg h0, if_neg (show m ≠ L by omega), hb']
            ring
      · have he : m + 1 = L + 1 := by omega
        simp [VectorReLUNet.admissible, h, sel, he]
  have restrictNorm {a b c e : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype e]
      [DecidableEq b] [DecidableEq e] (A : Matrix a b ℝ) (r : c ↪ a) (s : e ↪ b) :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.submatrix r s))‖ ≤
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := by
    let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
    let S := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.submatrix r s))
    change ‖S‖ ≤ ‖T‖
    apply ContinuousLinearMap.opNorm_le_bound S (norm_nonneg T)
    intro x
    let z (j : b) : ℝ := if h : ∃ i, s i = j then x.ofLp (Classical.choose h) else 0
    have zs (i : e) : z (s i) = x.ofLp i := by
      have h : ∃ i', s i' = s i := ⟨i, rfl⟩
      dsimp only [z]
      rw [dif_pos h, s.injective (Classical.choose_spec h)]
    have z0 (j : b) (hj : j ∉ Finset.univ.map s) : z j = 0 := by
      have hn : ¬ ∃ i, s i = j := fun ⟨i, hi⟩ => hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
      exact dif_neg hn
    have sumZ (f : b → ℝ) (hf : ∀ j, j ∉ Finset.univ.map s → f j = 0) :
        (∑ j : b, f j) = ∑ i : e, f (s i) := by
      rw [← Finset.sum_map Finset.univ s f]
      exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hf j hj)).symm
    let y : EuclideanSpace ℝ b := WithLp.toLp 2 z
    have hy : ‖y‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      change Real.sqrt (∑ j : b, ‖z j‖ ^ 2) = _
      rw [sumZ _ (fun j hj => by simp [z0 j hj])]
      simp only [zs]
    have hcoord (i : c) : (S x).ofLp i = (T y).ofLp (r i) := by
      change ((Matrix.toEuclideanLin (A.submatrix r s)) x).ofLp i =
        ((Matrix.toEuclideanLin A) y).ofLp (r i)
      rw [Matrix.toEuclideanLin_apply, Matrix.toEuclideanLin_apply]
      change (∑ j : e, A (r i) (s j) * x.ofLp j) = ∑ j : b, A (r i) j * z j
      rw [sumZ _ (fun j hj => by simp [z0 j hj])]
      simp only [zs]
    calc
      ‖S x‖ ≤ ‖T y‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        apply Real.sqrt_le_sqrt
        simp only [hcoord]
        rw [← Finset.sum_map Finset.univ r (fun i => ‖(T y).ofLp i‖ ^ 2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by positivity)
      _ ≤ ‖T‖ * ‖y‖ := T.le_opNorm y
      _ = ‖T‖ * ‖x‖ := by rw [hy]
  have radm (m : ℕ) (hm : m < L + 2) : ∃ I, R.admissible m I := by
    cases m with
    | zero => exact ⟨Finset.univ, rfl⟩
    | succ j =>
      by_cases hj : j < L
      · let i : Fin (R.p (j + 1)) := ⟨0, R.positiveWidth ⟨j + 1, hm⟩⟩
        refine ⟨{i}, ?_⟩
        simp only [ReLUNet.admissible, dif_pos hj]
        intro a b ha hb hab
        exact (hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
      · exact ⟨Finset.univ, by simp [ReLUNet.admissible, hj]⟩
  have suble (k : Fin (L + 1)) (I : Finset (Fin (p (k.val + 1))))
      (J : Finset (Fin (p k.val))) (hI : R.admissible (k.val + 1) I)
      (hJ : R.admissible k.val J) : R.submatrixNorm k I J ≤ N.layerSSNP k := by
    have hk := k.isLt
    by_cases h0 : I = ∅ ∨ J = ∅
    · unfold ReLUNet.submatrixNorm
      rw [if_pos h0]
      exact (vLayer L N k).1
    let I' := sel (k.val + 1) (by omega) I
    let J' := sel k.val (by omega) J
    let r : {i // i ∈ I} ↪ {i // i ∈ I'} :=
      ⟨fun i => ⟨emb (k.val + 1) (by omega) i.val, memSel _ _ _ _ i.property⟩,
        fun a b h => by
          apply Subtype.ext
          apply (emb (k.val + 1) (by omega)).injective
          exact congrArg (fun v : {i // i ∈ I'} => v.val) h⟩
    let s : {j // j ∈ J} ↪ {j // j ∈ J'} :=
      ⟨fun j => ⟨emb k.val (by omega) j.val, memSel _ _ _ _ j.property⟩,
        fun a b h => by
          apply Subtype.ext
          apply (emb k.val (by omega)).injective
          exact congrArg (fun v : {j // j ∈ J'} => v.val) h⟩
    have hsel : ¬ (I' = ∅ ∨ J' = ∅) := by
      intro hz
      apply h0
      rcases hz with hz | hz
      · left
        by_contra hn
        have hne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hn
        obtain ⟨i, hi⟩ := hne
        have hi' : (r ⟨i, hi⟩).val ∈ I' := (r ⟨i, hi⟩).property
        simp [hz] at hi'
      · right
        by_contra hn
        have hne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hn
        obtain ⟨j, hj⟩ := hne
        have hj' : (s ⟨j, hj⟩).val ∈ J' := (s ⟨j, hj⟩).property
        simp [hz] at hj'
    apply le_trans _ ((vLayer L N k).2 I' J' (hadm _ _ _ hI) (hadm _ _ _ hJ))
    unfold ReLUNet.submatrixNorm VectorReLUNet.submatrixNorm
    rw [if_neg h0, if_neg hsel]
    exact restrictNorm ((N.weight k).submatrix
      (fun i : {i // i ∈ I'} => i.val) (fun j : {j // j ∈ J'} => j.val)) r s
  have layers (k : Fin (L + 1)) : 0 ≤ R.layerSSNP k ∧ R.layerSSNP k ≤ N.layerSSNP k := by
    let S : Set ℝ := { a | ∃ I J, R.admissible (k.val + 1) I ∧
      R.admissible k.val J ∧ a = R.submatrixNorm k I J }
    have hub (b : ℝ) (hb : b ∈ S) : b ≤ N.layerSSNP k := by
      obtain ⟨I, J, hI, hJ, rfl⟩ := hb
      exact suble k I J hI hJ
    obtain ⟨I, hI⟩ := radm (k.val + 1) (by have := k.isLt; omega)
    obtain ⟨J, hJ⟩ := radm k.val (by have := k.isLt; omega)
    have hx : R.submatrixNorm k I J ∈ S := ⟨I, J, hI, hJ, rfl⟩
    change 0 ≤ sSup S ∧ sSup S ≤ N.layerSSNP k
    refine ⟨le_trans ?_ (le_csSup ⟨N.layerSSNP k, fun b hb => hub b hb⟩ hx),
      csSup_le ⟨_, hx⟩ hub⟩
    unfold ReLUNet.submatrixNorm
    split
    · exact le_rfl
    · exact norm_nonneg _
  refine ⟨R, hRw, ?_, ?_⟩
  · exact (Finset.prod_le_prod (fun k _ => (layers k).1) (fun k _ => (layers k).2)).trans hNb
  · intro x
    rw [hRe, hNe]
  /- @proof-region region.target-node.session.78c8110e82eb8995 end -/

end Statlib.Imported
