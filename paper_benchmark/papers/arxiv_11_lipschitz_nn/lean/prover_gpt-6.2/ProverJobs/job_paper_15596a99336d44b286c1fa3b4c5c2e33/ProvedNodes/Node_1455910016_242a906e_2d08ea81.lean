import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_2585676536_91b1ecb8_f2ed983a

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
theorem split_tent_gates_242a906e : (∀ (m : ℕ) (eps : ℝ), eps = 1 ∨ eps = -1 →
      ∃ N : VectorReLUNet (m + 2) (m + 1) 1,
        N.width ≤ m + 4 ∧
        (∀ k : Fin 2, N.layerSSNP k ≤ 1) ∧
        (∀ (u v : ℝ) (w : Fin m → ℝ), (∀ j : Fin m, 0 ≤ w j) →
          N.eval (Fin.cons u (Fin.cons v w)) = Fin.cons ((u + v + eps * |u - v|) / 2) w)) ∧
    (∀ (n m : ℕ), 1 ≤ n →
      ∀ (c t a : ℝ) (mu beta : Fin (n - 1) → ℝ),
        0 ≤ c → (∀ j : Fin (n - 1), 0 ≤ mu j) → 0 < a →
        ∃ N : VectorReLUNet (n - 1 + 2 + m) (n - 1 + 2 + m) 2,
          N.width ≤ max (2 * n + 2) (n + 4) + m ∧
          N.layerSSNP 0 ≤ Real.sqrt (1 + c ^ (2 : ℕ) + ∑ j : Fin (n - 1), mu j ^ (2 : ℕ)) ∧
          N.layerSSNP 1 ≤ 1 ∧ N.layerSSNP 2 ≤ 1 ∧
          (∀ (H : ℝ) (x : Set.Icc (0 : ℝ) 1) (z : UnitCube (n - 1)) (w : Fin m → ℝ),
            0 ≤ H → (∀ j : Fin m, 0 ≤ w j) →
            let tail := Fin.cons (x : ℝ) (fun j : Fin (n - 1) => (z j : ℝ))
            let update := max H (c * (a / 2 - |(x : ℝ) - t|) -
              ∑ j : Fin (n - 1), mu j * max (beta j - (z j : ℝ)) 0)
            N.eval (Fin.append (Fin.cons H tail) w) = Fin.append (Fin.cons update tail) w)) ∧
    (∀ (n m : ℕ), 2 ≤ n →
      ∀ (R beta : Fin (n - 1) → ℝ), (∀ j : Fin (n - 1), 0 ≤ R j) →
        ∃ N : VectorReLUNet (n - 1 + 1 + m) (n - 1 + 1 + m) 2,
          N.width ≤ 2 * n + 1 + m ∧
          N.layerSSNP 0 ≤ Real.sqrt (1 + ∑ j : Fin (n - 1), R j ^ (2 : ℕ)) ∧
          N.layerSSNP 1 ≤ 1 ∧ N.layerSSNP 2 ≤ 1 ∧
          (∀ (H : ℝ) (z : UnitCube (n - 1)) (w : Fin m → ℝ),
            0 ≤ H → (∀ j : Fin m, 0 ≤ w j) →
            let tail := fun j : Fin (n - 1) => (z j : ℝ)
            let update := min H (∑ j : Fin (n - 1), R j * max (beta j - (z j : ℝ)) 0)
            N.eval (Fin.append (Fin.cons H tail) w) = Fin.append (Fin.cons update tail) w)) := by
  /- @proof-region region.target-node.session.a885a23cdd68fd30 begin -/
  classical
  have layer_bound {d e L : ℕ} (N : VectorReLUNet d e L) (k : Fin (L + 1))
      (C : ℝ) (hC : 0 ≤ C)
      (h : ∀ (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))),
        N.admissible (k.val + 1) I → N.admissible k.val J →
        ∀ x : Fin (N.p k.val) → ℝ, (∀ j ∉ J, x j = 0) →
          (∑ i ∈ I, (∑ j, N.weight k i j * x j) ^ 2) ≤ C ^ 2 * ∑ j, x j ^ 2) :
      N.layerSSNP k ≤ C := by
    have exists_sel (l : ℕ) : ∃ I, N.admissible l I := by
      cases l with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ l =>
        by_cases hl : l < L
        · exact ⟨∅, by simp [VectorReLUNet.admissible, hl]⟩
        · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hl]⟩
    obtain ⟨I₀, hI₀⟩ := exists_sel (k.val + 1)
    obtain ⟨J₀, hJ₀⟩ := exists_sel k.val
    unfold VectorReLUNet.layerSSNP
    apply csSup_le
    · exact ⟨N.submatrixNorm k I₀ J₀, I₀, J₀, hI₀, hJ₀, rfl⟩
    rintro _ ⟨I, J, hI, hJ, rfl⟩
    unfold VectorReLUNet.submatrixNorm
    split
    · exact hC
    · apply ContinuousLinearMap.opNorm_le_bound _ hC
      intro v
      let x : Fin (N.p k.val) → ℝ := fun j => if hj : j ∈ J then v.ofLp ⟨j, hj⟩ else 0
      have hx : ∀ j ∉ J, x j = 0 := fun j hj => dif_neg hj
      have hx' (j : {j // j ∈ J}) : x j = v.ofLp j := dif_pos j.property
      have sum_J (f : Fin (N.p k.val) → ℝ) (hf : ∀ j ∉ J, f j = 0) :
          (∑ j : {j // j ∈ J}, f j) = ∑ j, f j := by
        rw [← Finset.sum_subtype J (fun _ => Iff.rfl)]
        apply Finset.sum_subset (Finset.subset_univ _)
        exact fun j _ hj => hf j hj
      have hin : ‖v‖ ^ 2 = ∑ j, x j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [← sum_J (fun j => x j ^ 2) (fun j hj => by simp [hx j hj])]
        simp only [hx']
      have hout : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          ((N.weight k).submatrix (fun i : {i // i ∈ I} => i.val)
            (fun j : {j // j ∈ J} => j.val))) v‖ ^ 2 =
          ∑ i ∈ I, (∑ j, N.weight k i j * x j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [Finset.sum_subtype I (fun _ => Iff.rfl)]
        apply Finset.sum_congr rfl
        intro i _
        change (((Matrix.toEuclideanLin ((N.weight k).submatrix
          (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val))) v).ofLp i) ^ 2 = _
        rw [Matrix.ofLp_toEuclideanLin_apply]
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        rw [← sum_J (fun j => N.weight k i j * x j) (fun j hj => by simp [hx j hj])]
        simp only [hx']
      have he := h I J hI hJ x hx
      rw [← hin, ← hout, ← mul_pow] at he
      nlinarith [norm_nonneg v, mul_nonneg hC (norm_nonneg v)]
  have width_bound {d e L : ℕ} (N : VectorReLUNet d e L) (W : ℕ)
      (h : ∀ k : Fin (L + 2), N.p k.val ≤ W) : N.width ≤ W :=
    Finset.sup_le_iff.mpr fun k _ => h k
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r ^ 2 = 1 / 2 := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  let delta {p : ℕ} (i j : Fin p) : ℝ := if j = i then 1 else 0
  have dot_delta {p : ℕ} (i : Fin p) (x : Fin p → ℝ) :
      (∑ j, delta i j * x j) = x i := by simp [delta]
  let fold {p m : ℕ} (A B : Fin p → ℝ) (W : Fin m → Fin p → ℝ) :
      Fin (4 + m) → Fin p → ℝ :=
    Fin.append ![fun j => r * (A j + B j), fun j => -(r * (A j + B j)),
      fun j => r * (A j - B j), fun j => -(r * (A j - B j))] W
  let fBias {m : ℕ} (a b : ℝ) : Fin (4 + m) → ℝ :=
    Fin.append ![r * (a + b), -(r * (a + b)), r * (a - b), -(r * (a - b))] (fun _ => 0)
  let read {m : ℕ} (eps : ℝ) : Fin (m + 1) → Fin (4 + m) → ℝ :=
    Fin.cons (Fin.append ![r, -r, eps * r, eps * r] (fun _ => 0))
      (fun i => Fin.append (fun _ => 0) (delta i))
  let dot {p : ℕ} (v x : Fin p → ℝ) : ℝ := ∑ j, v j * x j
  have fold_dot {p m : ℕ} (A B : Fin p → ℝ) (W : Fin m → Fin p → ℝ)
      (x : Fin p → ℝ) :
      (fun i => dot (fold A B W i) x) =
        Fin.append ![r * (dot A x + dot B x), -(r * (dot A x + dot B x)),
          r * (dot A x - dot B x), -(r * (dot A x - dot B x))] (fun i => dot (W i) x) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · fin_cases j <;>
        simp only [fold, Fin.append_left, dot] <;> dsimp <;>
        simp only [neg_mul, mul_assoc, add_mul, sub_mul, Finset.sum_neg_distrib,
          ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    · simp only [fold, Fin.append_right]
  have read_dot {m : ℕ} (eps : ℝ) (x : Fin (4 + m) → ℝ) :
      (fun i => dot (read eps i) x) =
        Fin.cons (r * x (Fin.castAdd m 0) - r * x (Fin.castAdd m 1) +
          eps * r * (x (Fin.castAdd m 2) + x (Fin.castAdd m 3)))
          (fun i => x (Fin.natAdd 4 i)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (∑ k, Fin.append ![r, -r, eps * r, eps * r] (fun _ : Fin m => (0 : ℝ)) k * x k) = _
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero,
        Fin.sum_univ_four]
      change r * x (Fin.castAdd m 0) + (-r) * x (Fin.castAdd m 1) +
        (eps * r) * x (Fin.castAdd m 2) + (eps * r) * x (Fin.castAdd m 3) =
        r * x (Fin.castAdd m 0) - r * x (Fin.castAdd m 1) +
          eps * r * (x (Fin.castAdd m 2) + x (Fin.castAdd m 3))
      ring
    · change (∑ k, Fin.append (fun _ : Fin 4 => (0 : ℝ)) (delta j) k * x k) = x (Fin.natAdd 4 j)
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, zero_add]
      exact dot_delta j _
  have sum_mask {p : ℕ} (I : Finset (Fin p)) (f : Fin p → ℝ) :
      (∑ i ∈ I, f i) = ∑ i, if i ∈ I then f i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  let head (m : ℕ) (i : Fin 4) : Fin (4 + m) := Fin.castAdd m i
  let tail (m : ℕ) (i : Fin m) : Fin (4 + m) := Fin.natAdd 4 i
  have fold_opp {p m : ℕ} (A B : Fin p → ℝ) (W : Fin m → Fin p → ℝ) (a b : ℝ) :
      ((fold A B W (head m 1), fBias a b (head m 1)) =
        (-fold A B W (head m 0), -fBias a b (head m 0))) ∧
      ((fold A B W (head m 3), fBias a b (head m 3)) =
        (-fold A B W (head m 2), -fBias a b (head m 2))) := by
    constructor <;> apply Prod.ext <;> simp only [fold, fBias, head, Fin.append_left] <;> rfl
  have exclude {p q : ℕ} (F : Fin q → Fin p → ℝ) (b : Fin q → ℝ) (I : Finset (Fin q))
      (hI : ∀ i j, i ∈ I → j ∈ I → i ≠ j → (F i, b i) ≠ (-F j, -b j))
      (i j : Fin q) (hn : i ≠ j) (he : (F j, b j) = (-F i, -b i)) :
      ¬ (i ∈ I ∧ j ∈ I) := fun h => hI j i h.2 h.1 (Ne.symm hn) he
  have fold_energy {p m : ℕ} (A B : Fin p → ℝ) (W : Fin m → Fin p → ℝ)
      (I : Finset (Fin (4 + m))) (e01 : ¬ (head m 0 ∈ I ∧ head m 1 ∈ I))
      (e23 : ¬ (head m 2 ∈ I ∧ head m 3 ∈ I)) (x : Fin p → ℝ) :
      (∑ i ∈ I, (dot (fold A B W i) x) ^ 2) ≤
        (dot A x) ^ 2 + (dot B x) ^ 2 + ∑ i, (dot (W i) x) ^ 2 := by
    have pair (i j : Fin (4 + m)) (s : ℝ) (he : ¬ (i ∈ I ∧ j ∈ I)) :
        (if i ∈ I then s ^ 2 else 0) + (if j ∈ I then (-s) ^ 2 else 0) ≤ s ^ 2 := by
      by_cases hi : i ∈ I
      · have hj : j ∉ I := fun hj => he ⟨hi, hj⟩
        rw [if_pos hi, if_neg hj, add_zero]
      · by_cases hj : j ∈ I
        · rw [if_neg hi, if_pos hj, zero_add, neg_sq]
        · rw [if_neg hi, if_neg hj, zero_add]
          exact sq_nonneg s
    have hs := pair _ _ (r * (dot A x + dot B x)) e01
    have hd := pair _ _ (r * (dot A x - dot B x)) e23
    have hw : (∑ i : Fin m, if tail m i ∈ I then (dot (W i) x) ^ 2 else 0) ≤
        ∑ i, (dot (W i) x) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      split <;> simp [sq_nonneg]
    have heq : (r * (dot A x + dot B x)) ^ 2 + (r * (dot A x - dot B x)) ^ 2 =
        (dot A x) ^ 2 + (dot B x) ^ 2 := by rw [mul_pow, mul_pow, hr2]; ring
    rw [sum_mask, Fin.sum_univ_add]
    have hf (i : Fin (4 + m)) := congrFun (fold_dot A B W x) i
    simp only [hf, Fin.append_left, Fin.append_right, Fin.sum_univ_four]
    change (((if head m 0 ∈ I then (r * (dot A x + dot B x)) ^ 2 else 0) +
      (if head m 1 ∈ I then (-(r * (dot A x + dot B x))) ^ 2 else 0)) +
      (if head m 2 ∈ I then (r * (dot A x - dot B x)) ^ 2 else 0) +
      (if head m 3 ∈ I then (-(r * (dot A x - dot B x))) ^ 2 else 0)) +
      (∑ i : Fin m, if tail m i ∈ I then (dot (W i) x) ^ 2 else 0) ≤ _
    linarith only [hs, hd, hw, heq]
  have read_energy {m : ℕ} (eps : ℝ) (he : eps = 1 ∨ eps = -1) (x : Fin (4 + m) → ℝ)
      (h01 : x (head m 0) = 0 ∨ x (head m 1) = 0)
      (h23 : x (head m 2) = 0 ∨ x (head m 3) = 0) :
      (∑ i, (dot (read eps i) x) ^ 2) ≤ ∑ j, x j ^ 2 := by
    let P := x (head m 0) - x (head m 1)
    let Q := x (head m 2) + x (head m 3)
    have hP : P ^ 2 = x (head m 0) ^ 2 + x (head m 1) ^ 2 := by
      dsimp [P]
      rcases h01 with h | h <;> simp [h]
    have hQ : Q ^ 2 = x (head m 2) ^ 2 + x (head m 3) ^ 2 := by
      dsimp [Q]
      rcases h23 with h | h <;> simp [h]
    have hb : (r * (P + eps * Q)) ^ 2 ≤ P ^ 2 + Q ^ 2 := by
      rw [mul_pow, hr2]
      rcases he with h | h
      · rw [h]; nlinarith only [sq_nonneg (P - Q)]
      · rw [h]; nlinarith only [sq_nonneg (P + Q)]
    have hsum : r * x (head m 0) - r * x (head m 1) +
        eps * r * (x (head m 2) + x (head m 3)) = r * (P + eps * Q) := by
      dsimp [P, Q]; ring
    have hf (i : Fin (m + 1)) := congrFun (read_dot eps x) i
    simp only [hf, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_add (fun j => x j ^ 2), Fin.sum_univ_four, hsum]
    change (r * (P + eps * Q)) ^ 2 + (∑ i : Fin m, x (tail m i) ^ 2) ≤
      x (head m 0) ^ 2 + x (head m 1) ^ 2 + x (head m 2) ^ 2 + x (head m 3) ^ 2 +
        (∑ i : Fin m, x (tail m i) ^ 2)
    linarith only [hP, hQ, hb]
  have fold_selection {p m : ℕ} (A B : Fin p → ℝ) (W : Fin m → Fin p → ℝ) (a b : ℝ)
      (I : Finset (Fin (4 + m)))
      (hI : ∀ i j, i ∈ I → j ∈ I → i ≠ j →
        (fold A B W i, fBias a b i) ≠ (-fold A B W j, -fBias a b j)) :
      (¬ (head m 0 ∈ I ∧ head m 1 ∈ I)) ∧ (¬ (head m 2 ∈ I ∧ head m 3 ∈ I)) := by
    obtain ⟨h01, h23⟩ := fold_opp A B W a b
    refine ⟨exclude _ _ _ hI _ _ ?_ h01, exclude _ _ _ hI _ _ ?_ h23⟩
    · intro h
      have hv : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    · intro h
      have hv : (2 : ℕ) = 3 := congrArg Fin.val h
      omega
  have zero_pair {p : ℕ} (J : Finset (Fin p)) (x : Fin p → ℝ) (hx : ∀ j ∉ J, x j = 0)
      (i j : Fin p) (h : ¬ (i ∈ J ∧ j ∈ J)) : x i = 0 ∨ x j = 0 := by
    by_cases hi : i ∈ J
    · exact Or.inr (hx j fun hj => h ⟨hi, hj⟩)
    · exact Or.inl (hx i hi)
  have sum_full {p : ℕ} (I : Finset (Fin p)) (f : Fin p → ℝ) :
      (∑ i ∈ I, f i ^ 2) ≤ ∑ i, f i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg (f i))
  have relu_diff (s : ℝ) : max s 0 - max (-s) 0 = s := by
    rcases le_total 0 s with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have relu_sum (s : ℝ) : max s 0 + max (-s) 0 = |s| := by
    rcases le_total 0 s with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  have fold_eval {p m : ℕ} (A B : Fin p → ℝ) (W : Fin m → Fin p → ℝ) (a b eps : ℝ)
      (x : Fin p → ℝ) (hw : ∀ i, 0 ≤ dot (W i) x) :
      (fun i => dot (read eps i) (fun j => max (dot (fold A B W j) x + fBias a b j) 0)) =
        Fin.cons (((dot A x + a) + (dot B x + b) + eps * |(dot A x + a) - (dot B x + b)|) / 2)
          (fun i => dot (W i) x) := by
    rw [read_dot]
    have hf (i : Fin (4 + m)) := congrFun (fold_dot A B W x) i
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, hf, fBias, Fin.append_left]
      let u := dot A x + a
      let v := dot B x + b
      have hs : r * (dot A x + dot B x) + r * (a + b) = r * (u + v) := by dsimp [u, v]; ring
      have hd : r * (dot A x - dot B x) + r * (a - b) = r * (u - v) := by dsimp [u, v]; ring
      have hsn : -(r * (dot A x + dot B x)) + -(r * (a + b)) = -(r * (u + v)) := by rw [← neg_add, hs]
      have hdn : -(r * (dot A x - dot B x)) + -(r * (a - b)) = -(r * (u - v)) := by rw [← neg_add, hd]
      change r * max (r * (dot A x + dot B x) + r * (a + b)) 0 -
        r * max (-(r * (dot A x + dot B x)) + -(r * (a + b))) 0 +
        eps * r * (max (r * (dot A x - dot B x) + r * (a - b)) 0 +
          max (-(r * (dot A x - dot B x)) + -(r * (a - b))) 0) = _
      rw [hs, hsn, hd, hdn, ← mul_sub, relu_diff, relu_sum, abs_mul, abs_of_pos hr]
      change r * (r * (u + v)) + eps * r * (r * |u - v|) = (u + v + eps * |u - v|) / 2
      calc
        _ = r ^ 2 * (u + v + eps * |u - v|) := by ring
        _ = _ := by rw [hr2]; ring
    · simp only [Fin.cons_succ, hf, fBias, Fin.append_right, add_zero, max_eq_left (hw j)]
  have sum_inj_le {h q : ℕ} (S : Finset (Fin h)) (f : Fin h → Fin q)
      (hf : Set.InjOn f ↑S) (x : Fin q → ℝ) :
      (∑ i ∈ S, x (f i) ^ 2) ≤ ∑ j, x j ^ 2 := by
    calc
      _ = ∑ j ∈ S.image f, x j ^ 2 := (Finset.sum_image (f := fun j => x j ^ 2) hf).symm
      _ ≤ _ := sum_full _ x
  have relu_scale (M y : ℝ) (hM : 0 ≤ M) : max (M * y) 0 = M * max y 0 := by
    rcases le_total 0 y with hy | hy
    · rw [max_eq_left hy, max_eq_left (mul_nonneg hM hy)]
    · rw [max_eq_right hy, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hM hy), mul_zero]
  have signed_cmp (eps u v : ℝ) (he : eps = 1 ∨ eps = -1) :
      (u + v + eps * |u - v|) / 2 = if eps = 1 then max u v else min u v := by
    rcases le_total u v with huv | hvu <;> rcases he with rfl | rfl
    · rw [if_pos rfl, max_eq_right huv, abs_of_nonpos (sub_nonpos.mpr huv)]; ring
    · rw [if_neg (by norm_num : (-1 : ℝ) ≠ 1), min_eq_left huv, abs_of_nonpos (sub_nonpos.mpr huv)]; ring
    · rw [if_pos rfl, max_eq_left hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]; ring
    · rw [if_neg (by norm_num : (-1 : ℝ) ≠ 1), min_eq_right hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]; ring
  have hinge_gate (q m h d : ℕ) (hd : d = q + m + 1)
      (f : Fin h → Fin q) (sg b : Fin h → ℝ) (coeff : Fin q → ℝ) (bias eps : ℝ)
      (he : eps = 1 ∨ eps = -1) (hsg : ∀ i, (sg i) ^ 2 = 1)
      (hop : ∀ i j, i ≠ j → f i = f j → sg j = -sg i ∧ b j = -b i) :
      ∃ N : VectorReLUNet d d 2,
        N.width ≤ max (q + m + 1 + h) (4 + (q + m)) ∧
        N.layerSSNP 0 ≤ Real.sqrt (1 + ∑ i, coeff i ^ 2) ∧
        N.layerSSNP 1 ≤ 1 ∧ N.layerSSNP 2 ≤ 1 ∧
        ∀ (H : ℝ) (y : Fin q → ℝ) (w : Fin m → ℝ), 0 ≤ H →
          (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ w i) →
          let C := bias + ∑ i, coeff (f i) * max (sg i * y (f i) + b i) 0
          N.eval (Fin.cons H (Fin.append y w) ∘ Fin.cast hd) =
            Fin.cons (if eps = 1 then max H C else min H C) (Fin.append y w) ∘ Fin.cast hd := by
    subst d
    let s := q + m
    let d := s + 1
    let K := d + h
    let cp (i : Fin d) : Fin K := Fin.castAdd h i
    let hp (i : Fin h) : Fin K := Fin.natAdd d i
    let idx (i : Fin h) : Fin d := (Fin.castAdd m (f i)).succ
    let M := Real.sqrt (∑ i, coeff i ^ 2)
    have hM : 0 ≤ M := Real.sqrt_nonneg _
    have hM2 : M ^ 2 = ∑ i, coeff i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (coeff i))
    let F : Fin K → Fin d → ℝ := Fin.append delta (fun i j => (M * sg i) * delta (idx i) j)
    let Fb : Fin K → ℝ := Fin.append (fun _ => 0) (fun i => M * b i)
    let A : Fin K → ℝ := delta (cp 0)
    let B : Fin K → ℝ := Fin.append (fun _ => 0) (fun i => coeff (f i) / M)
    let W : Fin s → Fin K → ℝ := fun i => delta (cp i.succ)
    let p (k : ℕ) := if k = 0 then d else if k = 1 then K else if k = 2 then 4 + s else d
    let N : VectorReLUNet d d 2 := {
      p := p
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := by intro k; fin_cases k <;> simp [p, K, d]
      weight := by
        intro k
        refine Fin.cases F (fun j => ?_) k
        refine Fin.cases (fold A B W) (fun l => ?_) j
        have hl : l = 0 := Subsingleton.elim _ _
        subst l
        exact read eps
      bias := by
        intro k
        refine Fin.cases Fb (fun j => ?_) k
        refine Fin.cases (fBias 0 bias) (fun l => ?_) j
        have hl : l = 0 := Subsingleton.elim _ _
        subst l
        exact fun _ => 0 }
    have Fcopy (i : Fin d) (x : Fin d → ℝ) : dot (F (cp i)) x = x i := by
      change dot (Fin.append delta (fun i j => (M * sg i) * delta (idx i) j) (Fin.castAdd h i)) x = x i
      rw [Fin.append_left]
      exact dot_delta i x
    have Fhinge (i : Fin h) (x : Fin d → ℝ) : dot (F (hp i)) x = M * sg i * x (idx i) := by
      change dot (Fin.append delta (fun i j => (M * sg i) * delta (idx i) j) (Fin.natAdd d i)) x = _
      rw [Fin.append_right]
      change (∑ j, (M * sg i * delta (idx i) j) * x j) = _
      simp only [mul_assoc, ← Finset.mul_sum, dot_delta]
    have Bdot (x : Fin K → ℝ) : dot B x = ∑ i, (coeff (f i) / M) * x (hp i) := by
      dsimp only [dot, B, hp]
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, zero_add]
    have selected_inj (I : Finset (Fin K))
        (hI : ∀ i j, i ∈ I → j ∈ I → i ≠ j → (F i, Fb i) ≠ (-F j, -Fb j)) :
        Set.InjOn f ↑(Finset.univ.filter fun i => hp i ∈ I) := by
      intro i hi j hj hij
      change i ∈ (Finset.univ.filter fun a => hp a ∈ I) at hi
      change j ∈ (Finset.univ.filter fun a => hp a ∈ I) at hj
      have hi' : hp i ∈ I := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
      have hj' : hp j ∈ I := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
      by_contra hn
      obtain ⟨hs, hb⟩ := hop i j hn hij
      have hne : hp i ≠ hp j := by
        intro hh
        have hv := congrArg Fin.val hh
        change d + i.val = d + j.val at hv
        exact hn (Fin.ext (by omega))
      apply exclude F Fb I hI _ _ hne _ ⟨hi', hj'⟩
      apply Prod.ext
      · funext k
        simp only [F, hp, Fin.append_right, Pi.neg_apply, idx, hij, hs]
        ring
      · simp only [Fb, hp, Fin.append_right, hb]
        ring
    refine ⟨N, width_bound N _ (fun k => ?_), ?_, ?_, ?_, ?_⟩
    · fin_cases k <;> simp [N, p, d, K] <;> omega
    · apply layer_bound N 0 _ (Real.sqrt_nonneg _)
      intro I J hI _ x _
      change (∀ i j, i ∈ I → j ∈ I → i ≠ j → (F i, Fb i) ≠ (-F j, -Fb j)) at hI
      change (∑ i ∈ I, (dot (F i) x) ^ 2) ≤
        (Real.sqrt (1 + ∑ i, coeff i ^ 2)) ^ 2 * ∑ j : Fin d, x j ^ 2
      have hroot : (Real.sqrt (1 + ∑ i, coeff i ^ 2)) ^ 2 = 1 + M ^ 2 := by
        rw [hM2, Real.sq_sqrt (by positivity)]
      rw [hroot]
      let g : Fin K → ℝ := fun i => dot (F i) x ^ 2
      change (∑ i ∈ I, g i) ≤ (1 + M ^ 2) * ∑ j : Fin d, x j ^ 2
      rw [sum_mask I g]
      let gg : Fin (d + h) → ℝ := fun i => if i ∈ I then g i else 0
      change (∑ i : Fin (d + h), gg i) ≤ _
      rw [Fin.sum_univ_add gg]
      change (∑ i : Fin d, if cp i ∈ I then (dot (F (cp i)) x) ^ 2 else 0) +
        (∑ i : Fin h, if hp i ∈ I then (dot (F (hp i)) x) ^ 2 else 0) ≤ _
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      simp only [Fcopy, Fhinge, mul_pow, hsg, mul_one, ← Finset.mul_sum]
      have hc := sum_full (Finset.univ.filter fun i => cp i ∈ I) x
      have hh := sum_inj_le (Finset.univ.filter fun i => hp i ∈ I) f (selected_inj I hI)
        (fun j => x (Fin.castAdd m j).succ)
      have ht : (∑ j : Fin q, x (Fin.castAdd m j).succ ^ 2) ≤ ∑ j : Fin d, x j ^ 2 := by
        have hsum : (∑ j : Fin d, x j ^ 2) = x 0 ^ 2 +
            (∑ j : Fin (q + m), x j.succ ^ 2) := Fin.sum_univ_succ (fun j : Fin (q + m + 1) => x j ^ 2)
        rw [hsum]
        have hs₂ : (∑ j : Fin (q + m), x j.succ ^ 2) =
            (∑ j : Fin q, x (Fin.castAdd m j).succ ^ 2) +
              (∑ j : Fin m, x (Fin.natAdd q j).succ ^ 2) :=
          Fin.sum_univ_add (fun j : Fin (q + m) => x j.succ ^ 2)
        rw [hs₂]
        have ha : 0 ≤ ∑ j : Fin m, x (Fin.natAdd q j).succ ^ 2 := by positivity
        linarith only [ha, sq_nonneg (x 0)]
      have hm := mul_le_mul_of_nonneg_left (hh.trans ht) (sq_nonneg M)
      change (∑ i ∈ Finset.univ.filter (fun i => cp i ∈ I), x i ^ 2) +
        M ^ 2 * (∑ i ∈ Finset.univ.filter (fun i => hp i ∈ I), x (Fin.castAdd m (f i)).succ ^ 2) ≤ _
      rw [add_mul, one_mul]
      exact add_le_add hc hm
    · apply layer_bound N 1 1 zero_le_one
      intro I J hI hJ x hx
      change (∀ i j, i ∈ I → j ∈ I → i ≠ j →
        (fold A B W i, fBias 0 bias i) ≠ (-fold A B W j, -fBias 0 bias j)) at hI
      change (∀ i j, i ∈ J → j ∈ J → i ≠ j → (F i, Fb i) ≠ (-F j, -Fb j)) at hJ
      obtain ⟨h01, h23⟩ := fold_selection A B W 0 bias I hI
      change (∑ i ∈ I, (dot (fold A B W i) x) ^ 2) ≤ 1 ^ 2 * ∑ j : Fin K, x j ^ 2
      refine (fold_energy A B W I h01 h23 x).trans ?_
      have hA : dot A x = x (cp 0) := dot_delta _ _
      have hW (i : Fin s) : dot (W i) x = x (cp i.succ) := dot_delta _ _
      have hB : (dot B x) ^ 2 ≤ ∑ i : Fin h, x (hp i) ^ 2 := by
        let S := Finset.univ.filter fun i => hp i ∈ J
        have hn : (∑ i ∈ S, (coeff (f i) / M) ^ 2) ≤ 1 := by
          have hh := sum_inj_le S f (selected_inj J hJ) coeff
          calc
            _ = (∑ i ∈ S, coeff (f i) ^ 2) / M ^ 2 := by
              simp only [div_pow, Finset.sum_div]
            _ ≤ M ^ 2 / M ^ 2 := by rw [hM2]; gcongr
            _ ≤ 1 := by by_cases hz : M = 0 <;> simp [hz]
        rw [Bdot]
        have hsum : (∑ i ∈ S, (coeff (f i) / M) * x (hp i)) =
            ∑ i, (coeff (f i) / M) * x (hp i) := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          have hi' : hp i ∉ J := by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hi
          rw [hx _ hi', mul_zero]
        rw [← hsum]
        have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => coeff (f i) / M) (fun i => x (hp i))
        refine hc.trans ?_
        calc
          _ ≤ 1 * (∑ i ∈ S, x (hp i) ^ 2) := mul_le_mul_of_nonneg_right hn (by positivity)
          _ ≤ _ := by rw [one_mul]; exact sum_full S (fun i => x (hp i))
      simp only [hA, hW, one_pow, one_mul]
      rw [Fin.sum_univ_add (fun j : Fin K => x j ^ 2)]
      change x (cp 0) ^ 2 + dot B x ^ 2 + (∑ i : Fin s, x (cp i.succ) ^ 2) ≤
        (∑ i : Fin d, x (cp i) ^ 2) + ∑ i : Fin h, x (hp i) ^ 2
      have hsum : (∑ i : Fin d, x (cp i) ^ 2) = x (cp 0) ^ 2 +
          (∑ i : Fin s, x (cp i.succ) ^ 2) := Fin.sum_univ_succ (fun i : Fin (s + 1) => x (cp i) ^ 2)
      rw [hsum]
      linarith only [hB]
    · apply layer_bound N 2 1 zero_le_one
      intro I J _ hJ x hx
      change (∀ i j, i ∈ J → j ∈ J → i ≠ j →
        (fold A B W i, fBias 0 bias i) ≠ (-fold A B W j, -fBias 0 bias j)) at hJ
      obtain ⟨h01, h23⟩ := fold_selection A B W 0 bias J hJ
      change (∑ i ∈ I, (dot (read eps i) x) ^ 2) ≤ 1 ^ 2 * ∑ j, x j ^ 2
      simp only [one_pow, one_mul]
      exact (sum_full I fun i => dot (read eps i) x).trans
        (read_energy eps he x (zero_pair J x hx _ _ h01) (zero_pair J x hx _ _ h23))
    · intro H y w hH hy hw
      let x : Fin d → ℝ := Fin.cons H (Fin.append y w)
      let v : Fin K → ℝ := fun j => max (dot (F j) x + Fb j) 0
      have hx (i : Fin d) : 0 ≤ x i := by
        refine Fin.cases hH (fun j => ?_) i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [x, Fin.cons_succ, Fin.append_left] using hy j
        · simpa only [x, Fin.cons_succ, Fin.append_right] using hw j
      have vc (i : Fin d) : v (cp i) = x i := by
        have hbc : Fb (cp i) = 0 := Fin.append_left _ _ i
        change max (dot (F (cp i)) x + Fb (cp i)) 0 = _
        rw [Fcopy, hbc, add_zero, max_eq_left (hx i)]
      have vh (i : Fin h) : v (hp i) = M * max (sg i * y (f i) + b i) 0 := by
        have hbh : Fb (hp i) = M * b i := Fin.append_right _ _ i
        have hxi : x (idx i) = y (f i) := Fin.append_left _ _ (f i)
        change max (dot (F (hp i)) x + Fb (hp i)) 0 = _
        rw [Fhinge, hbh, hxi, mul_assoc, ← mul_add, relu_scale M _ hM]
      have hA : dot A v = H := (dot_delta _ _).trans (vc 0)
      have hW (i : Fin s) : dot (W i) v = Fin.append y w i := (dot_delta _ _).trans (vc i.succ)
      have hcoeff (i : Fin q) : coeff i / M * M = coeff i := by
        by_cases hz : M = 0
        · have hs : coeff i ^ 2 ≤ ∑ j, coeff j ^ 2 := by
            simpa only [Finset.sum_singleton] using sum_full ({i} : Finset (Fin q)) coeff
          rw [← hM2, hz] at hs
          have hi : coeff i = 0 := by nlinarith only [hs, sq_nonneg (coeff i)]
          rw [hi, zero_div, zero_mul]
        · field_simp
      have hB : dot B v = ∑ i, coeff (f i) * max (sg i * y (f i) + b i) 0 := by
        rw [Bdot]
        apply Finset.sum_congr rfl
        intro i _
        rw [vh, ← mul_assoc, hcoeff]
      have hf := fold_eval A B W 0 bias eps v (fun i => by rw [hW]; exact hx i.succ)
      change (fun i => dot (read eps i) (fun j => max (dot (fold A B W j) v + fBias 0 bias j) 0) + 0) =
        Fin.cons (if eps = 1 then max H _ else min H _) (Fin.append y w)
      simp only [add_zero, hA, hB, hW] at hf ⊢
      rw [hf, signed_cmp _ _ _ he, add_comm (∑ i, coeff (f i) * max (sg i * y (f i) + b i) 0) bias]
  constructor
  · intro m eps he
    let A : Fin (m + 2) → ℝ := delta 0
    let B : Fin (m + 2) → ℝ := delta (Fin.succ 0)
    let W : Fin m → Fin (m + 2) → ℝ := fun i => delta i.succ.succ
    let p (k : ℕ) := if k = 0 then m + 2 else if k = 1 then 4 + m else m + 1
    let N : VectorReLUNet (m + 2) (m + 1) 1 := {
      p := p
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := by intro k; fin_cases k <;> simp [p] <;> omega
      weight := by
        intro k
        refine Fin.cases (fold A B W) (fun j => ?_) k
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact read eps
      bias := by
        intro k
        refine Fin.cases (fBias 0 0) (fun j => ?_) k
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact fun _ => 0 }
    refine ⟨N, width_bound N _ (fun k => ?_), ?_, ?_⟩
    · fin_cases k <;> simp [N, p] <;> omega
    · intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · apply layer_bound N 0 1 zero_le_one
        intro I J hI _ x _
        change (∀ i j, i ∈ I → j ∈ I → i ≠ j →
          (fold A B W i, fBias 0 0 i) ≠ (-fold A B W j, -fBias 0 0 j)) at hI
        obtain ⟨h01, h23⟩ := fold_selection A B W 0 0 I hI
        change (∑ i ∈ I, (dot (fold A B W i) x) ^ 2) ≤ 1 ^ 2 * ∑ j, x j ^ 2
        refine (fold_energy A B W I h01 h23 x).trans ?_
        simp only [A, B, W, dot, dot_delta, one_pow, one_mul]
        change x 0 ^ 2 + x (Fin.succ 0) ^ 2 + (∑ j : Fin m, x j.succ.succ ^ 2) ≤
          ∑ j : Fin (m + 2), x j ^ 2
        simp only [Fin.sum_univ_succ]
        linarith only []
      · have hj : j = 0 := Subsingleton.elim _ _
        subst j
        apply layer_bound N 1 1 zero_le_one
        intro I J _ hJ x hx
        change (∀ i j, i ∈ J → j ∈ J → i ≠ j →
          (fold A B W i, fBias 0 0 i) ≠ (-fold A B W j, -fBias 0 0 j)) at hJ
        obtain ⟨h01, h23⟩ := fold_selection A B W 0 0 J hJ
        change (∑ i ∈ I, (dot (read eps i) x) ^ 2) ≤ 1 ^ 2 * ∑ j, x j ^ 2
        simp only [one_pow, one_mul]
        exact (sum_full I fun i => dot (read eps i) x).trans
          (read_energy eps he x (zero_pair J x hx _ _ h01) (zero_pair J x hx _ _ h23))
    · intro u v w hw
      let x : Fin (m + 2) → ℝ := Fin.cons u (Fin.cons v w)
      have hA : dot A x = u := dot_delta 0 x
      have hB : dot B x = v := dot_delta (Fin.succ 0) x
      have hW (i : Fin m) : dot (W i) x = w i := dot_delta i.succ.succ x
      have h := fold_eval A B W 0 0 eps x (fun i => (hW i).symm ▸ hw i)
      change (fun i => dot (read eps i) (fun j => max (dot (fold A B W j) x + fBias 0 0 j) 0) + 0) = _
      simp only [add_zero, hA, hB, hW] at h ⊢
      exact h
  · constructor
    · intro n m hn c t a mu beta hc hmu ha
      let q := n - 1 + 1
      let d := n - 1 + 2 + m
      have hd : d = q + m + 1 := by dsimp [d, q]; omega
      let f : Fin (q + 1) → Fin q := Fin.cons 0 id
      let sg : Fin (q + 1) → ℝ := Fin.cons 1 (fun _ => -1)
      let b : Fin (q + 1) → ℝ := Fin.cons (-t) (Fin.cons t beta)
      let coeff : Fin q → ℝ := Fin.cons (-c) (fun j => -mu j)
      have hs (i : Fin (q + 1)) : sg i ^ 2 = 1 := by
        refine Fin.cases ?_ (fun j => ?_) i <;> norm_num [sg, Fin.cons_zero, Fin.cons_succ]
      have hop (i j : Fin (q + 1)) (hn : i ≠ j) (he : f i = f j) :
          sg j = -sg i ∧ b j = -b i := by
        revert j
        refine Fin.cases ?_ (fun i => ?_) i
        · intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · intro hn _; exact (hn rfl).elim
          · intro _ he
            have hj : j = 0 := he.symm
            subst j
            simp only [sg, b, Fin.cons_zero, Fin.cons_succ, neg_neg, eq_self_iff_true, and_self]
        · intro j
          refine Fin.cases ?_ (fun j => ?_) j
          · intro _ he
            have hi : i = 0 := he
            subst i
            simp only [sg, b, Fin.cons_zero, Fin.cons_succ, neg_neg, neg_one_mul]
            norm_num
          · intro hn he
            have hij : i = j := he
            exact (hn (congrArg Fin.succ hij)).elim
      obtain ⟨N, hwidth, h0, h1, h2, hev⟩ :=
        hinge_gate q m (q + 1) d hd f sg b coeff (c * (a / 2)) 1 (Or.inl rfl) hs hop
      refine ⟨N, hwidth.trans ?_, ?_, h1, h2, ?_⟩
      · apply max_le
        · have h := le_max_left (2 * n + 2) (n + 4)
          dsimp [q]
          omega
        · have h := le_max_right (2 * n + 2) (n + 4)
          dsimp [q]
          omega
      · have hs₂ : (∑ i : Fin q, coeff i ^ 2) = c ^ 2 + ∑ j, mu j ^ 2 := by
          change (∑ i : Fin (n - 1 + 1), coeff i ^ 2) = _
          simp only [Fin.sum_univ_succ, coeff, Fin.cons_zero, Fin.cons_succ, neg_sq]
        rw [hs₂, ← add_assoc] at h0
        exact h0
      · intro H x z w hH hw
        let y : Fin q → ℝ := Fin.cons (x : ℝ) (fun j => (z j : ℝ))
        have hy (i : Fin q) : 0 ≤ y i := by
          refine Fin.cases x.property.1 (fun j => ?_) i
          exact (z j).property.1
        have hh := hev H y w hH hy hw
        have hsum : (∑ i, coeff (f i) * max (sg i * y (f i) + b i) 0) =
            -c * |(x : ℝ) - t| - ∑ j : Fin (n - 1), mu j * max (beta j - (z j : ℝ)) 0 := by
          have hsplit := Fin.sum_univ_succ (fun i : Fin (q + 1) =>
            coeff (f i) * max (sg i * y (f i) + b i) 0)
          rw [hsplit]
          simp only [f, sg, b, y, coeff, Fin.cons_zero, Fin.cons_succ, id_eq]
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul, neg_one_mul, ← sub_eq_add_neg]
          have hu : -(x : ℝ) + t = -((x : ℝ) - t) := by ring
          have ht : (x : ℝ) + -t = (x : ℝ) - t := rfl
          have hz (j : Fin (n - 1)) : -(z j : ℝ) + beta j = beta j - (z j : ℝ) := by ring
          simp only [hu, ht, hz, Finset.sum_neg_distrib]
          have hh := relu_sum ((x : ℝ) - t)
          rw [← hh]
          ring
        dsimp only at hh ⊢
        rw [if_pos rfl, hsum] at hh
        have hval : c * (a / 2) + (-c * |(x : ℝ) - t| -
            ∑ j : Fin (n - 1), mu j * max (beta j - (z j : ℝ)) 0) =
          c * (a / 2 - |(x : ℝ) - t|) - ∑ j : Fin (n - 1), mu j * max (beta j - (z j : ℝ)) 0 := by ring
        rw [hval] at hh
        simpa only [Fin.append_cons, y] using hh
    · intro n m hn R beta hR
      let q := n - 1
      let d := n - 1 + 1 + m
      have hd : d = q + m + 1 := by dsimp [d, q]; omega
      obtain ⟨N, hwidth, h0, h1, h2, hev⟩ :=
        hinge_gate q m q d hd id (fun _ => -1) beta R 0 (-1) (Or.inr rfl)
          (fun _ => by norm_num) (fun i j hn he => (hn he).elim)
      refine ⟨N, hwidth.trans ?_, h0, h1, h2, ?_⟩
      · apply max_le <;> dsimp [q] <;> omega
      · intro H z w hH hw
        have hh := hev H (fun j => (z j : ℝ)) w hH (fun j => (z j).property.1) hw
        have hh' (j : Fin q) : (-1 : ℝ) * (z j : ℝ) + beta j = beta j - (z j : ℝ) := by ring
        simpa only [id_eq, hh', if_neg (by norm_num : (-1 : ℝ) ≠ 1), zero_add, Fin.append_cons] using hh
  /- @proof-region region.target-node.session.a885a23cdd68fd30 end -/

end

end Statlib.Imported
