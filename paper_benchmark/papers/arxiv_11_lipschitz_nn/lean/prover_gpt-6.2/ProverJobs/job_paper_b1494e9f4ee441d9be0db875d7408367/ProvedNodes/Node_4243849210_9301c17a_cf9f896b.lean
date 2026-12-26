import ProverJobs.job_paper_b1494e9f4ee441d9be0db875d7408367.Vocabulary
import ProverJobs.job_paper_b1494e9f4ee441d9be0db875d7408367.Base

open scoped BigOperators
open Statlib.Imported
open Statlib.Imported.MultivariateReset
open Statlib.Imported.MultivariateReset.ReLUNet
open _root_.Statlib
open MultivariateReset

open scoped BigOperators
namespace Statlib.Imported
noncomputable section
open MultivariateReset

set_option autoImplicit false in
theorem scaled_hinge_block_9301c17a : ∀ (d : ℕ) (hd : 2 ≤ d) (R beta : Fin (d - 1) → ℝ)
    (hr : 0 < Real.sqrt (∑ k : Fin (d - 1), (R k) ^ (2 : ℕ))),
    let r : ℝ := Real.sqrt (∑ k : Fin (d - 1), (R k) ^ (2 : ℕ))
    ∃ F : (Fin d → ℝ) → (Fin (d + 1) → ℝ),
      F ∈ MultivariateReset.SSNN d (d + 1) 1 (2 * d - 1) (Real.sqrt (1 + r ^ (2 : ℕ))) ∧
      ∀ (H : ℝ) (z : Fin (d - 1) → ℝ),
        0 ≤ H → (∀ k : Fin (d - 1), 0 ≤ z k) →
        F (MultivariateReset.prepend hd H z) =
          Fin.cons (α := fun _ => ℝ) H
            (MultivariateReset.prepend hd
              (∑ k : Fin (d - 1), R k * MultivariateReset.relu (beta k - z k)) z) := by
  /- @proof-region region.target-node.session.ce91012a30163d46 begin -/
  intro d hd R beta hr
  dsimp only
  let m := d - 1
  let r : ℝ := Real.sqrt (∑ k : Fin m, (R k)^2)
  let G : ℝ := Real.sqrt (1 + r^2)
  have hr' : 0 < r := hr
  have hG : 0 < G := by dsimp [G]; positivity
  have e : m + 1 = d := by dsimp [m]; omega
  let D {n : ℕ} (i : Fin n) (c : ℝ) : Fin n → ℝ := fun j => if i = j then c else 0
  let V : Matrix (Fin ((m + m) + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of (Fin.cons (D 0 1) (Fin.append (fun i : Fin m => D i.succ 1)
      (fun i : Fin m => D i.succ (-r))))
  let b : Fin ((m + m) + 1) → ℝ := Fin.cons 0 (Fin.append (fun _ : Fin m => 0) (fun i => r * beta i))
  let A : Matrix (Fin ((m + 1) + 1)) (Fin ((m + m) + 1)) ℝ :=
    Matrix.of (Fin.cons (D 0 1) (Fin.cons (Fin.cons 0 (Fin.append (fun _ : Fin m => 0)
      (fun i => R i / r))) (fun i : Fin m => D (Fin.castAdd m i).succ 1)))
  let p : ℕ → ℕ := fun k => match k with
    | 0 => m + 1
    | 1 => (m + m) + 1
    | _ => (m + 1) + 1
  let N : ReLUNet d (d + 1) 1 := {
    p := p
    inputWidth := e
    outputWidth := congrArg (fun a : ℕ => a + 1) e
    positiveWidth := by
      intro k
      have hk : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      rcases hk with hk | hk | hk <;> rw [hk] <;> simp [p]
    weight := fun k => Fin.cases (motive := fun j => Matrix (Fin (p (j.val + 1))) (Fin (p j.val)) ℝ)
      V (Fin.cases A (fun i => False.elim (by have := i.isLt; omega))) k
    bias := fun k => Fin.cases (motive := fun j => Fin (p (j.val + 1)) → ℝ)
      b (Fin.cases (fun _ => 0) (fun i => False.elim (by have := i.isLt; omega))) k }
  have hD {n : ℕ} (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
      (∑ j, D i c j * x j) = c * x i := by
    simp [D, ite_mul, Finset.sum_ite_eq]
  have hV (x : Fin (m + 1) → ℝ) : V.mulVec x =
      Fin.cons (x 0) (Fin.append (fun i : Fin m => x i.succ) (fun i : Fin m => -r * x i.succ)) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · change (∑ j, D 0 1 j * x j) = x 0
      rw [hD, one_mul]
    · change (∑ j, Fin.append (fun i : Fin m => D i.succ 1)
          (fun i : Fin m => D i.succ (-r)) k j * x j) = _
      rw [Fin.cons_succ]
      obtain hk | hk := lt_or_ge k.val m
      · let l : Fin m := ⟨k.val, hk⟩
        have he : Fin.castAdd m l = k := by ext; rfl
        rw [← he]
        simp only [Fin.append_left, hD, one_mul]
      · let l : Fin m := ⟨k.val - m, by have := k.isLt; omega⟩
        have he : Fin.natAdd m l = k := by ext; change m + (k.val - m) = k.val; omega
        rw [← he]
        simp only [Fin.append_right, hD]
  have hA (x : Fin ((m + m) + 1) → ℝ) : A.mulVec x =
      Fin.cons (x 0) (Fin.cons (∑ k : Fin m, (R k / r) * x (Fin.natAdd m k).succ)
        (fun k : Fin m => x (Fin.castAdd m k).succ)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (∑ j, D 0 1 j * x j) = x 0
      rw [hD, one_mul]
    · refine Fin.cases ?_ (fun k => ?_) j
      · change (∑ j, Fin.cons (α := fun _ => ℝ) 0 (Fin.append (fun _ : Fin m => 0)
            (fun k => R k / r)) j * x j) = _
        rw [Fin.cons_succ, Fin.cons_zero, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ]
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, zero_add]
        rfl
      · change (∑ j, D (Fin.castAdd m k).succ 1 j * x j) = x (Fin.castAdd m k).succ
        rw [hD, one_mul]
  have hVs (x : Fin (m + 1) → ℝ) :
      (∑ i, (V.mulVec x i)^2) ≤ G^2 * ∑ j, (x j)^2 := by
    have hG2 : G^2 = 1 + r^2 := Real.sq_sqrt (by positivity)
    rw [hV, hG2, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_add]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right, mul_pow, neg_sq]
    rw [← Finset.mul_sum]
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (x 0))]
  have hAs (x : Fin ((m + m) + 1) → ℝ) :
      (∑ i, (A.mulVec x i)^2) ≤ (1 : ℝ)^2 * ∑ j, (x j)^2 := by
    have hr2 : r^2 = ∑ k : Fin m, (R k)^2 := Real.sq_sqrt (by positivity)
    have hunit : (∑ k : Fin m, (R k / r)^2) = 1 := by
      simp only [div_pow]
      rw [← Finset.sum_div, ← hr2]
      field_simp [ne_of_gt hr']
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin m => R k / r)
      (fun k : Fin m => x (Fin.natAdd m k).succ)
    rw [hunit, one_mul] at hcs
    rw [hA, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_pow, one_mul]
    rw [Fin.sum_univ_add]
    linarith
  have hrestrict {a c : ℕ} (M : Matrix (Fin a) (Fin c) ℝ) (B : ℝ) (hB : 0 ≤ B)
      (hM : ∀ x : Fin c → ℝ, (∑ i, (M.mulVec x i)^2) ≤ B^2 * ∑ j, (x j)^2)
      (I : Finset (Fin a)) (J : Finset (Fin c)) :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (M.submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)))‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    let x : Fin c → ℝ := fun j => if hj : j ∈ J then v.ofLp ⟨j, hj⟩ else 0
    have hs (f : Fin c → ℝ) (hf : ∀ j, j ∉ J → f j = 0) : (∑ j, f j) = ∑ j ∈ J, f j := by
      calc
        (∑ j, f j) = ∑ j : Fin c, if j ∈ J then f j else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ∈ J <;> simp [hj, hf]
        _ = _ := by
          rw [← Finset.sum_filter]
          congr 1
          ext j
          simp
    have hx : (∑ j, (x j)^2) = ∑ j : {j // j ∈ J}, (v.ofLp j)^2 := by
      rw [hs (fun j => (x j)^2) (by intro j hj; simp [x, hj])]
      rw [Finset.sum_subtype J (fun _ => Iff.rfl)]
      apply Finset.sum_congr rfl
      intro j _
      simp [x, j.property]
    have hm (i : {i // i ∈ I}) :
        (M.submatrix (fun i : {i // i ∈ I} => i.val)
          (fun j : {j // j ∈ J} => j.val)).mulVec v.ofLp i = M.mulVec x i.val := by
      change (∑ j : {j // j ∈ J}, M i.val j.val * v.ofLp j) = ∑ j, M i.val j * x j
      rw [hs (fun j => M i.val j * x j) (by intro j hj; simp [x, hj])]
      rw [Finset.sum_subtype J (fun _ => Iff.rfl)]
      apply Finset.sum_congr rfl
      intro j _
      simp [x, j.property]
    change (∑ i : {i // i ∈ I}, ((Matrix.toEuclideanLin
      (M.submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val))) v).ofLp i ^ 2)
        ≤ B^2 * ∑ j : {j // j ∈ J}, (v.ofLp j)^2
    simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, hm]
    rw [← Finset.sum_subtype I (fun _ => Iff.rfl) (fun i => (M.mulVec x i)^2), ← hx]
    calc
      (∑ i ∈ I, (M.mulVec x i)^2) ≤ ∑ i, (M.mulVec x i)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ => sq_nonneg _)
      _ ≤ _ := hM x
  have hN : N.ssnp ≤ G := by
    have hLayer (k : Fin 2) (B : ℝ) (hB : 0 ≤ B)
        (hM : ∀ x : Fin (N.p k.val) → ℝ,
          (∑ i, ((N.weight k).mulVec x i)^2) ≤ B^2 * ∑ j, (x j)^2)
        (hne : ∃ I J, N.admissible (k.val + 1) I ∧ N.admissible k.val J) :
        0 ≤ N.layerSSNP k ∧ N.layerSSNP k ≤ B := by
      let S : Set ℝ := {a | ∃ I J, N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧
        a = N.submatrixNorm k I J}
      have hb : ∀ a ∈ S, a ≤ B := by
        rintro a ⟨I, J, _, _, rfl⟩
        unfold ReLUNet.submatrixNorm
        split
        · exact hB
        · exact hrestrict (N.weight k) B hB hM I J
      obtain ⟨I, J, hI, hJ⟩ := hne
      have hmem : N.submatrixNorm k I J ∈ S := ⟨I, J, hI, hJ, rfl⟩
      have hnn : 0 ≤ N.submatrixNorm k I J := by
        unfold ReLUNet.submatrixNorm
        split
        · rfl
        · exact norm_nonneg _
      exact ⟨hnn.trans (le_csSup ⟨B, hb⟩ hmem), csSup_le ⟨_, hmem⟩ hb⟩
    have hempty : N.admissible 1 ∅ := by
      simp [ReLUNet.admissible]
    have h0 := hLayer 0 G hG.le hVs ⟨∅, Finset.univ, hempty, rfl⟩
    have h1 := hLayer 1 1 (by norm_num) hAs ⟨Finset.univ, ∅, rfl, hempty⟩
    unfold ReLUNet.ssnp
    rw [Fin.prod_univ_two]
    calc
      N.layerSSNP 0 * N.layerSSNP 1 ≤ G * 1 := mul_le_mul h0.2 h1.2 h1.1 hG.le
      _ = G := mul_one G
  refine ⟨N.eval, ⟨by decide, hG, N, ?_, hN, rfl⟩, ?_⟩
  · intro k
    have hk : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    change p k.val ≤ 2 * d - 1
    rcases hk with hk | hk | hk <;> rw [hk] <;> dsimp [p, m] <;> omega
  · intro H z hH hz
    let x : Fin (m + 1) → ℝ := Fin.cons H z
    let y : Fin ((m + m) + 1) → ℝ := Fin.cons H
      (Fin.append z (fun k => r * relu (beta k - z k)))
    have hx : N.hiddenEval (prepend hd H z) 0 (by omega) = x := by
      funext i
      change Fin.cons (α := fun _ => ℝ) H z (Fin.cast e.symm (Fin.cast e i)) = x i
      congr 1
    have hrel (t : ℝ) : relu (r * t) = r * relu t := by
      by_cases ht : 0 ≤ t
      · rw [relu, max_eq_left (mul_nonneg hr'.le ht), relu, max_eq_left ht]
      · rw [relu, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr'.le (le_of_not_ge ht)),
          relu, max_eq_right (le_of_not_ge ht), mul_zero]
    have hy : N.hiddenEval (prepend hd H z) 1 le_rfl = y := by
      funext i
      change relu (V.mulVec (N.hiddenEval (prepend hd H z) 0 (by omega)) i + b i) = y i
      rw [hx, hV]
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [b, y, x, Fin.cons_zero, add_zero, relu, max_eq_left hH]
      · simp only [b, y, x, Fin.cons_succ]
        obtain hk | hk := lt_or_ge k.val m
        · let l : Fin m := ⟨k.val, hk⟩
          have he : Fin.castAdd m l = k := by ext; rfl
          rw [← he]
          simp only [Fin.append_left, add_zero, relu, max_eq_left (hz l)]
        · let l : Fin m := ⟨k.val - m, by have := k.isLt; omega⟩
          have he : Fin.natAdd m l = k := by ext; change m + (k.val - m) = k.val; omega
          rw [← he]
          simp only [Fin.append_right]
          rw [show -r * z l + r * beta l = r * (beta l - z l) by ring, hrel]
    have hout : A.mulVec y = Fin.cons H
        (Fin.cons (∑ k : Fin m, R k * relu (beta k - z k)) z) := by
      rw [hA]
      simp only [y, Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right]
      congr 2
      apply Finset.sum_congr rfl
      intro k _
      field_simp [ne_of_gt hr']
    funext i
    change (A.mulVec (N.hiddenEval (prepend hd H z) 1 le_rfl)) (Fin.cast N.outputWidth.symm i) + 0 = _
    rw [add_zero, hy, hout]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have he : Fin.cast N.outputWidth.symm j.succ = (Fin.cast e.symm j).succ := by ext; rfl
      rw [he, Fin.cons_succ, Fin.cons_succ]
      rfl
  /- @proof-region region.target-node.session.ce91012a30163d46 end -/

end

end Statlib.Imported
