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
theorem vector_relu_ordered_compose_bdd4e644 : ∀ (d m q n : ℕ)
    (A : VectorReLUNet d m n) (B : VectorReLUNet m q 2),
    ∃ C : VectorReLUNet d q (n + 2),
      C.eval = B.eval ∘ A.eval ∧
      C.width ≤ max A.width B.width ∧
      (∀ i : Fin n,
        C.layerSSNP ⟨i.val, by have hi := i.isLt; omega⟩ ≤
          A.layerSSNP ⟨i.val, by have hi := i.isLt; omega⟩) ∧
      C.layerSSNP ⟨n, by omega⟩ ≤ B.layerSSNP 0 * A.layerSSNP ⟨n, by omega⟩ ∧
      C.layerSSNP ⟨n + 1, by omega⟩ ≤ B.layerSSNP 1 ∧
      C.layerSSNP ⟨n + 2, by omega⟩ ≤ B.layerSSNP 2 := by
  /- @proof-region region.target-node.session.fcfd6970af6f90fa begin -/
  classical
  intro d m q n A B
  let p (k : ℕ) := if k ≤ n then A.p k else B.p (k - n)
  have pa (k : ℕ) (h : k ≤ n) : p k = A.p k := if_pos h
  have pb (k : ℕ) (h : n < k) : p k = B.p (k - n) := if_neg (by omega)
  have p1 : p (n + 1) = B.p 1 := (pb _ (by omega)).trans (congrArg B.p (by omega))
  have p2 : p (n + 2) = B.p 2 := (pb _ (by omega)).trans (congrArg B.p (by omega))
  have p3 : p (n + 3) = B.p 3 := (pb _ (by omega)).trans (congrArg B.p (by omega))
  let a : Fin (n + 1) := ⟨n, by omega⟩
  let iface : Fin (B.p 0) ≃ Fin (A.p (n + 1)) :=
    finCongr (B.inputWidth.trans A.outputWidth.symm)
  let W (k : Fin (n + 2 + 1)) (i : Fin (p (k.val + 1))) (j : Fin (p k.val)) : ℝ :=
    if h : k.val < n then
      A.weight ⟨k.val, by omega⟩ (Fin.cast (pa (k.val + 1) (by omega)) i) (Fin.cast (pa _ (by omega)) j)
    else if e : k.val = n then
      ∑ l : Fin (B.p 0),
        B.weight 0 (Fin.cast (by rw [e]; exact p1) i) l *
          A.weight a (iface l) (Fin.cast (by rw [e]; exact pa _ le_rfl) j)
    else
      B.weight ⟨k.val - n, by have hk := k.isLt; omega⟩
        (Fin.cast ((pb (k.val + 1) (by omega)).trans
          (congrArg B.p (show k.val + 1 - n = k.val - n + 1 by omega))) i)
        (Fin.cast (pb _ (by omega)) j)
  let b (k : Fin (n + 2 + 1)) (i : Fin (p (k.val + 1))) : ℝ :=
    if h : k.val < n then
      A.bias ⟨k.val, by omega⟩ (Fin.cast (pa (k.val + 1) (by omega)) i)
    else if e : k.val = n then
      (∑ l : Fin (B.p 0), B.weight 0 (Fin.cast (by rw [e]; exact p1) i) l * A.bias a (iface l)) +
        B.bias 0 (Fin.cast (by rw [e]; exact p1) i)
    else
      B.bias ⟨k.val - n, by have hk := k.isLt; omega⟩
        (Fin.cast ((pb (k.val + 1) (by omega)).trans
          (congrArg B.p (show k.val + 1 - n = k.val - n + 1 by omega))) i)
  let C : VectorReLUNet d q (n + 2) :=
    { p := p
      inputWidth := (pa _ (by omega)).trans A.inputWidth
      outputWidth := p3.trans B.outputWidth
      positiveWidth := by
        intro k
        have hk := k.isLt
        change 0 < p k.val
        by_cases h : k.val ≤ n
        · rw [pa _ h]
          exact A.positiveWidth ⟨k.val, by omega⟩
        · rw [pb _ (by omega)]
          exact B.positiveWidth ⟨k.val - n, by omega⟩
      weight := W
      bias := b }
  let ac (k : ℕ) (h : k ≤ n) : Fin (p k) ≃ Fin (A.p k) := finCongr (pa k h)
  let bc (t : ℕ) (h : 0 < t) : Fin (p (n + t)) ≃ Fin (B.p t) :=
    finCongr ((pb _ (by omega)).trans (congrArg B.p (by omega)))
  have wA (k : ℕ) (h : k < n) (i j) :
      C.weight ⟨k, by omega⟩ i j =
        A.weight ⟨k, by omega⟩ (ac (k + 1) (by omega) i) (ac k (by omega) j) := by
    change W ⟨k, by omega⟩ i j = _
    simp only [W, dif_pos h, ac] <;> rfl
  have bA (k : ℕ) (h : k < n) (i) :
      C.bias ⟨k, by omega⟩ i = A.bias ⟨k, by omega⟩ (ac (k + 1) (by omega) i) := by
    change b ⟨k, by omega⟩ i = _
    simp only [b, dif_pos h, ac] <;> rfl
  have wM (i j) : C.weight ⟨n, by omega⟩ i j =
      ∑ l : Fin (B.p 0), B.weight 0 (bc 1 (by omega) i) l * A.weight a (iface l) (ac n le_rfl j) := by
    change W ⟨n, by omega⟩ i j = _
    simp only [W, dif_neg (Nat.lt_irrefl n), dif_pos rfl, bc, ac] <;> rfl
  have bM (i) : C.bias ⟨n, by omega⟩ i =
      (∑ l : Fin (B.p 0), B.weight 0 (bc 1 (by omega) i) l * A.bias a (iface l)) +
        B.bias 0 (bc 1 (by omega) i) := by
    change b ⟨n, by omega⟩ i = _
    simp only [b, dif_neg (Nat.lt_irrefl n), dif_pos rfl, bc] <;> rfl
  have wB (t : ℕ) (h : 0 < t) (ht : t ≤ 2) (i j) :
      C.weight ⟨n + t, by omega⟩ i j = B.weight ⟨t, by omega⟩
        (bc (t + 1) (by omega) i) (bc t h j) := by
    change W ⟨n + t, by omega⟩ i j = _
    have h1 : ¬ n + t < n := by omega
    have h2 : ¬ n + t = n := by omega
    simp only [W, dif_neg h1, dif_neg h2, bc]
    let f (s : Fin 3) (ei : p (n + (t + 1)) = B.p (s.val + 1))
        (ej : p (n + t) = B.p s.val) := B.weight s (Fin.cast ei i) (Fin.cast ej j)
    change f ⟨n + t - n, by omega⟩
      (by change p (n + (t + 1)) = B.p (n + t - n + 1); rw [pb _ (by omega)]; congr 1; omega)
      (pb _ (by omega)) = f ⟨t, by omega⟩
      (by change p (n + (t + 1)) = B.p (t + 1); rw [pb _ (by omega)]; congr 1; omega)
      (by change p (n + t) = B.p t; rw [pb _ (by omega)]; congr 1; omega)
    have he : (⟨n + t - n, by omega⟩ : Fin 3) = ⟨t, by omega⟩ := by
      apply Fin.ext
      change n + t - n = t
      omega
    congr
  have bB (t : ℕ) (h : 0 < t) (ht : t ≤ 2) (i) :
      C.bias ⟨n + t, by omega⟩ i = B.bias ⟨t, by omega⟩ (bc (t + 1) (by omega) i) := by
    change b ⟨n + t, by omega⟩ i = _
    have h1 : ¬ n + t < n := by omega
    have h2 : ¬ n + t = n := by omega
    simp only [b, dif_neg h1, dif_neg h2, bc]
    let f (s : Fin 3) (ei : p (n + (t + 1)) = B.p (s.val + 1)) := B.bias s (Fin.cast ei i)
    change f ⟨n + t - n, by omega⟩
      (by change p (n + (t + 1)) = B.p (n + t - n + 1); rw [pb _ (by omega)]; congr 1; omega) =
      f ⟨t, by omega⟩
      (by change p (n + (t + 1)) = B.p (t + 1); rw [pb _ (by omega)]; congr 1; omega)
    have he : (⟨n + t - n, by omega⟩ : Fin 3) = ⟨t, by omega⟩ := by
      apply Fin.ext
      change n + t - n = t
      omega
    congr
  let good {r s : Type} (M : Matrix r s ℝ) (v : r → ℝ) (I : Finset r) :=
    ∀ i j : r, i ∈ I → j ∈ I → i ≠ j → (M i, v i) ≠ (-M j, -v j)
  have goodMap {r s r' s' : Type} (e : r ≃ r') (f : s ≃ s')
      (M : Matrix r s ℝ) (v : r → ℝ) (M' : Matrix r' s' ℝ) (v' : r' → ℝ) (I : Finset r)
      (hw : ∀ i j, M i j = M' (e i) (f j)) (hb : ∀ i, v i = v' (e i))
      (hg : good M v I) : good M' v' (I.map e.toEmbedding) := by
    intro i j hi hj hij hneg
    obtain ⟨i, hi', rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j, hj', rfl⟩ := Finset.mem_map.mp hj
    apply hg i j hi' hj' (fun h => hij (congrArg e h))
    apply Prod.ext
    · funext l
      have h := congrFun (congrArg Prod.fst hneg) (f l)
      change M' (e i) (f l) = -M' (e j) (f l) at h
      change M i l = -M j l
      simpa only [hw] using h
    · change v i = -v j
      rw [hb, hb]
      exact congrArg Prod.snd hneg
  have admA (k : ℕ) (hk : k ≤ n) (I : Finset (Fin (p k))) (hI : C.admissible k I) :
      A.admissible k (I.map (ac k hk).toEmbedding) := by
    cases k with
    | zero =>
      change I = Finset.univ at hI
      subst I
      exact Finset.map_univ_equiv _
    | succ k =>
      have h : k < n := by omega
      have hc : k < n + 2 := by omega
      simp only [VectorReLUNet.admissible, dif_pos h, dif_pos hc] at hI ⊢
      exact goodMap (ac (k + 1) hk) (ac k (by omega)) _ _ _ _ I (wA k h) (bA k h) hI
  have admM (I : Finset (Fin (p (n + 1)))) (hI : C.admissible (n + 1) I) :
      B.admissible 1 (I.map (bc 1 (by omega)).toEmbedding) := by
    have hc : n < n + 2 := by omega
    have hb : 0 < (2 : ℕ) := by omega
    simp only [VectorReLUNet.admissible, dif_pos hc, dif_pos hb] at hI ⊢
    intro i j hi hj hij hneg
    obtain ⟨i, hi', rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j, hj', rfl⟩ := Finset.mem_map.mp hj
    apply hI i j hi' hj' (fun h => hij (congrArg (bc 1 (by omega)) h))
    have hw (l : Fin (B.p 0)) : B.weight 0 (bc 1 (by omega) i) l = -B.weight 0 (bc 1 (by omega) j) l :=
      congrFun (congrArg Prod.fst hneg) l
    have hv : B.bias 0 (bc 1 (by omega) i) = -B.bias 0 (bc 1 (by omega) j) := congrArg Prod.snd hneg
    apply Prod.ext
    · funext l
      change C.weight ⟨n, by omega⟩ i l = -C.weight ⟨n, by omega⟩ j l
      simp only [wM, hw, neg_mul, Finset.sum_neg_distrib]
    · change C.bias ⟨n, by omega⟩ i = -C.bias ⟨n, by omega⟩ j
      simp only [bM, hw, hv, neg_mul, Finset.sum_neg_distrib, neg_add_rev, add_comm]
  have admB2 (I : Finset (Fin (p (n + 2)))) (hI : C.admissible (n + 2) I) :
      B.admissible 2 (I.map (bc 2 (by omega)).toEmbedding) := by
    have hc : n + 1 < n + 2 := by omega
    have hb : 1 < (2 : ℕ) := by omega
    change C.admissible ((n + 1) + 1) I at hI
    simp only [VectorReLUNet.admissible, dif_pos hc, dif_pos hb] at hI ⊢
    exact goodMap (bc 2 (by omega)) (bc 1 (by omega)) _ _ _ _ I
      (wB 1 (by omega) (by omega)) (bB 1 (by omega) (by omega)) hI
  have admB3 (I : Finset (Fin (p (n + 3)))) (hI : C.admissible (n + 3) I) :
      B.admissible 3 (I.map (bc 3 (by omega)).toEmbedding) := by
    change C.admissible ((n + 2) + 1) I at hI
    simp only [VectorReLUNet.admissible, dif_neg (Nat.lt_irrefl _)] at hI ⊢
    rw [hI, Finset.map_univ_equiv]
  let vals {d' q' L : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1)) : Set ℝ :=
    { z | ∃ I J, N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧ z = N.submatrixNorm k I J }
  have bd {d' q' L : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1)) : BddAbove (vals N k) := by
    obtain ⟨z, hz⟩ := (Set.finite_range (fun IJ : Finset (Fin (N.p (k.val + 1))) × Finset (Fin (N.p k.val)) =>
      N.submatrixNorm k IJ.1 IJ.2)).bddAbove
    refine ⟨z, ?_⟩
    intro y hy
    obtain ⟨I, J, hI, hJ, rfl⟩ := hy
    exact hz ⟨(I, J), rfl⟩
  have admEx {d' q' L : ℕ} (N : VectorReLUNet d' q' L) (k : ℕ) : ∃ I, N.admissible k I := by
    cases k with
    | zero => exact ⟨Finset.univ, rfl⟩
    | succ k =>
      by_cases h : k < L
      · refine ⟨∅, ?_⟩
        simp [VectorReLUNet.admissible, h]
      · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, h]⟩
  have selLe {d' q' L : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1))
      (I J) (hI : N.admissible (k.val + 1) I) (hJ : N.admissible k.val J) :
      N.submatrixNorm k I J ≤ N.layerSSNP k :=
    le_csSup (bd N k) (show N.submatrixNorm k I J ∈ vals N k from ⟨I, J, hI, hJ, rfl⟩)
  have supLe {d' q' L : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1)) (z : ℝ)
      (h : ∀ I J, N.admissible (k.val + 1) I → N.admissible k.val J → N.submatrixNorm k I J ≤ z) :
      N.layerSSNP k ≤ z := by
    change sSup (vals N k) ≤ z
    obtain ⟨I, hI⟩ := admEx N (k.val + 1)
    obtain ⟨J, hJ⟩ := admEx N k.val
    refine csSup_le (show (vals N k).Nonempty from ⟨N.submatrixNorm k I J, I, J, hI, hJ, rfl⟩) ?_
    rintro y ⟨I', J', hI', hJ', rfl⟩
    exact h I' J' hI' hJ'
  have selNN {d' q' L : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1)) (I J) :
      0 ≤ N.submatrixNorm k I J := by
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  have layerNN {d' q' L : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1)) : 0 ≤ N.layerSSNP k := by
    obtain ⟨I, hI⟩ := admEx N (k.val + 1)
    obtain ⟨J, hJ⟩ := admEx N k.val
    exact (selNN N k I J).trans (selLe N k I J hI hJ)
  let op {r s : Type} [Fintype r] [Fintype s] [DecidableEq s] (M : Matrix r s ℝ) :
      EuclideanSpace ℝ s →L[ℝ] EuclideanSpace ℝ r := (Matrix.toEuclideanLin M).toContinuousLinearMap
  have opEval {r s : Type} [Fintype r] [Fintype s] [DecidableEq s] (M : Matrix r s ℝ)
      (x : EuclideanSpace ℝ s) (i : r) : (op M x).ofLp i = ∑ j, M i j * x.ofLp j := by
    change ((Matrix.toEuclideanLin M) x).ofLp i = _
    rw [Matrix.ofLp_toEuclideanLin_apply]
    rfl
  have opLe {r s r' s' : Type} [Fintype r] [Fintype s] [Fintype r'] [Fintype s']
      [DecidableEq s] [DecidableEq s'] (e : r ≃ r') (f : s ≃ s') (M : Matrix r s ℝ)
      (N : Matrix r' s' ℝ) (h : ∀ i j, M i j = N (e i) (f j)) : ‖op M‖ ≤ ‖op N‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    let y : EuclideanSpace ℝ s' := WithLp.toLp 2 (fun j => x.ofLp (f.symm j))
    have hy (j : s) : y.ofLp (f j) = x.ofLp j := by
      change x.ofLp (f.symm (f j)) = x.ofLp j
      rw [f.symm_apply_apply]
    have hn : ‖y‖ = ‖x‖ := by
      simp only [EuclideanSpace.norm_eq]
      congr 1
      exact (Fintype.sum_equiv f _ _ (fun j => by rw [hy j])).symm
    have hxy (i : r) : (op M x).ofLp i = (op N y).ofLp (e i) := by
      rw [opEval, opEval]
      exact Fintype.sum_equiv f _ _ (fun j => by rw [h, hy])
    have hnorm : ‖op M x‖ = ‖op N y‖ := by
      simp only [EuclideanSpace.norm_eq]
      congr 1
      exact Fintype.sum_equiv e _ _ (fun i => by rw [hxy])
    rw [hnorm, ← hn]
    exact ContinuousLinearMap.le_opNorm (op N) y
  have opMul {r s t : Type} [Fintype r] [Fintype s] [Fintype t]
      [DecidableEq s] [DecidableEq t] (M : Matrix r s ℝ) (N : Matrix s t ℝ) :
      ‖op (M * N)‖ ≤ ‖op M‖ * ‖op N‖ := by
    have he (x : EuclideanSpace ℝ t) : op (M * N) x = op M (op N x) := by
      change (Matrix.toEuclideanLin (M * N)) x = (Matrix.toEuclideanLin M) ((Matrix.toEuclideanLin N) x)
      simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro x
    rw [he, mul_assoc]
    exact (ContinuousLinearMap.le_opNorm (op M) _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (op N) x) (norm_nonneg _))
  let emap {r r' : Type} (e : r ≃ r') (I : Finset r) :
      {i : r // i ∈ I} ≃ {i : r' // i ∈ I.map e.toEmbedding} :=
    e.subtypeEquiv (fun i => by rw [Finset.mem_map_equiv, e.symm_apply_apply])
  have subLe {d' q' L d'' q'' L' : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1))
      (N' : VectorReLUNet d'' q'' L') (k' : Fin (L' + 1))
      (e : Fin (N.p (k.val + 1)) ≃ Fin (N'.p (k'.val + 1)))
      (f : Fin (N.p k.val) ≃ Fin (N'.p k'.val)) (I J)
      (h : ∀ i j, N.weight k i j = N'.weight k' (e i) (f j)) :
      N.submatrixNorm k I J ≤ N'.submatrixNorm k' (I.map e.toEmbedding) (J.map f.toEmbedding) := by
    unfold VectorReLUNet.submatrixNorm
    simp only [Finset.map_eq_empty]
    split
    · exact le_rfl
    · apply opLe (emap e I) (emap f J)
      intro i j
      exact h i.val j.val
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x i
    have hA (k : ℕ) (hk : k ≤ n) (j : Fin (p k)) :
        C.hiddenEval x k (by omega) j = A.hiddenEval x k hk (ac k hk j) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [VectorReLUNet.hiddenEval, VectorReLUNet.affine]
        rw [bA k (by omega)]
        congr 2
        apply Fintype.sum_equiv (ac k (by omega))
        intro j'
        rw [wA k (by omega), ih (by omega)]
    have hM (i' : Fin (p (n + 1))) :
        C.hiddenEval x (n + 1) (by omega) i' =
          B.hiddenEval (A.eval x) 1 (by omega) (bc 1 (by omega) i') := by
      simp only [VectorReLUNet.hiddenEval, VectorReLUNet.affine, VectorReLUNet.eval]
      rw [bM]
      congr 1
      have hsum (l : Fin (B.p 0)) :
          (∑ j : Fin (p n), A.weight a (iface l) (ac n le_rfl j) * C.hiddenEval x n (by omega) j) =
          ∑ j : Fin (A.p n), A.weight a (iface l) j * A.hiddenEval x n le_rfl j := by
        apply Fintype.sum_equiv (ac n le_rfl)
        intro j
        rw [hA n le_rfl]
      simp only [wM, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      rw [← add_assoc]
      simp only [← Finset.mul_sum]
      have hw (l : Fin (B.p 0)) :
          Fin.cast A.outputWidth.symm (Fin.cast B.inputWidth l) = iface l := Fin.ext rfl
      simp only [hw]
      congr 2
      apply Finset.sum_congr rfl
      intro l hl
      exact congrArg (fun v => B.weight 0 (bc 1 (by omega) i') l * v) (hsum l)
    have hB (i' : Fin (p (n + 2))) :
        C.hiddenEval x (n + 2) le_rfl i' = B.hiddenEval (A.eval x) 2 le_rfl (bc 2 (by omega) i') := by
      simp only [VectorReLUNet.hiddenEval, VectorReLUNet.affine]
      rw [bB 1 (by omega) (by omega)]
      congr 2
      apply Fintype.sum_equiv (bc 1 (by omega))
      intro j
      rw [wB 1 (by omega) (by omega)]
      exact congrArg (fun v => B.weight ⟨1, by omega⟩ (bc 2 (by omega) i') (bc 1 (by omega) j) * v) (hM j)
    simp only [VectorReLUNet.eval, Function.comp_apply, VectorReLUNet.affine]
    rw [bB 2 (by omega) (by omega)]
    have hi : bc 3 (by omega) (Fin.cast C.outputWidth.symm i) = Fin.cast B.outputWidth.symm i := Fin.ext rfl
    rw [hi]
    congr 1
    apply Fintype.sum_equiv (bc 2 (by omega))
    intro j
    rw [wB 2 (by omega) (by omega), hi, hB]
  · unfold VectorReLUNet.width
    apply Finset.sup_le
    intro k hk
    have hk' := k.isLt
    change p k.val ≤ max _ _
    by_cases h : k.val ≤ n
    · rw [pa _ h]
      exact le_trans (Finset.le_sup (f := fun j : Fin (n + 2) => A.p j.val)
        (Finset.mem_univ (⟨k.val, by omega⟩ : Fin (n + 2)))) (le_max_left ..)
    · rw [pb _ (by omega)]
      exact le_trans (Finset.le_sup (f := fun j : Fin (2 + 2) => B.p j.val)
        (Finset.mem_univ (⟨k.val - n, by omega⟩ : Fin (2 + 2)))) (le_max_right ..)
  · intro k
    have hk := k.isLt
    apply supLe C ⟨k.val, by omega⟩
    intro I J hI hJ
    exact (subLe C ⟨k.val, by omega⟩ A ⟨k.val, by omega⟩
      (ac (k.val + 1) (by omega)) (ac k.val (by omega)) I J (wA k.val hk)).trans
        (selLe A ⟨k.val, by omega⟩ _ _ (admA (k.val + 1) (by omega) I hI) (admA k.val (by omega) J hJ))
  · apply supLe C ⟨n, by omega⟩
    intro I J hI hJ
    by_cases h : I = ∅ ∨ J = ∅
    · simpa only [VectorReLUNet.submatrixNorm, if_pos h] using mul_nonneg (layerNN B 0) (layerNN A a)
    let e := bc 1 (by omega)
    let f := ac n le_rfl
    let I' := I.map e.toEmbedding
    let J' := J.map f.toEmbedding
    have hI' : B.admissible 1 I' := admM I hI
    have hJ' : A.admissible n J' := admA n le_rfl J hJ
    have hB0 : B.admissible 0 Finset.univ := rfl
    have hAo : A.admissible (n + 1) Finset.univ := by
      simp only [VectorReLUNet.admissible, dif_neg (Nat.lt_irrefl n)]
    have hIne : I' ≠ ∅ := fun hh => h (Or.inl (Finset.map_eq_empty.mp hh))
    have hJne : J' ≠ ∅ := fun hh => h (Or.inr (Finset.map_eq_empty.mp hh))
    have hBne : (Finset.univ : Finset (Fin (B.p 0))) ≠ ∅ := by
      have hp := B.positiveWidth (0 : Fin 4)
      exact Finset.Nonempty.ne_empty ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    have hAne : (Finset.univ : Finset (Fin (A.p (n + 1)))) ≠ ∅ := by
      have hp := A.positiveWidth ⟨n + 1, by omega⟩
      exact Finset.Nonempty.ne_empty ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    let M : Matrix {i // i ∈ I} (Fin (B.p 0)) ℝ := fun i l => B.weight 0 (e i.val) l
    let N : Matrix (Fin (B.p 0)) {j // j ∈ J} ℝ := fun l j => A.weight a (iface l) (f j.val)
    let eB : Fin (B.p 0) ≃ {l : Fin (B.p 0) // l ∈ (Finset.univ : Finset (Fin (B.p 0)))} :=
      (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm
    let eA : Fin (B.p 0) ≃ {l : Fin (A.p (n + 1)) // l ∈ (Finset.univ : Finset (Fin (A.p (n + 1))))} :=
      iface.trans (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm
    have hMop : ‖op M‖ ≤ B.submatrixNorm 0 I' Finset.univ := by
      unfold VectorReLUNet.submatrixNorm
      rw [if_neg (fun hh => hh.elim hIne hBne)]
      apply opLe (emap e I) eB
      intro i l
      rfl
    have hNop : ‖op N‖ ≤ A.submatrixNorm a Finset.univ J' := by
      unfold VectorReLUNet.submatrixNorm
      rw [if_neg (fun hh => hh.elim hAne hJne)]
      apply opLe eA (emap f J)
      intro l j
      rfl
    have hmat : (C.weight ⟨n, by omega⟩).submatrix
        (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val) = M * N := by
      ext i j
      rw [Matrix.mul_apply]
      exact wM i.val j.val
    unfold VectorReLUNet.submatrixNorm
    rw [if_neg h, hmat]
    exact (opMul M N).trans (mul_le_mul
      (hMop.trans (selLe B 0 I' Finset.univ hI' hB0))
      (hNop.trans (selLe A a Finset.univ J' hAo hJ')) (norm_nonneg _) (layerNN B 0))
  · apply supLe C ⟨n + 1, by omega⟩
    intro I J hI hJ
    exact (subLe C ⟨n + 1, by omega⟩ B 1 (bc 2 (by omega)) (bc 1 (by omega)) I J
      (wB 1 (by omega) (by omega))).trans (selLe B 1 _ _ (admB2 I hI) (admM J hJ))
  · apply supLe C ⟨n + 2, by omega⟩
    intro I J hI hJ
    exact (subLe C ⟨n + 2, by omega⟩ B 2 (bc 3 (by omega)) (bc 2 (by omega)) I J
      (wB 2 (by omega) (by omega))).trans (selLe B 2 _ _ (admB3 I hI) (admB2 J hJ))
  /- @proof-region region.target-node.session.fcfd6970af6f90fa end -/

end

end Statlib.Imported
