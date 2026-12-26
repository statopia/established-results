import ProverJobs.job_paper_7a58f8b2547041b7a75601b439ce68cb.Vocabulary
import ProverJobs.job_paper_7a58f8b2547041b7a75601b439ce68cb.Base

open BigOperators
open Statlib.Imported
open Statlib.Imported.TentInsertion
open Statlib.Imported.TentInsertion.ReLUNet
open TentInsertion

noncomputable section
open BigOperators
namespace Statlib.Imported
open TentInsertion

set_option autoImplicit false in
theorem split_maximum_block_2906540d : let a : ℝ := 1 / Real.sqrt 2
    let V : Matrix (Fin 5) (Fin 3) ℝ :=
      Matrix.of ![![a, a, 0], ![-a, -a, 0], ![a, -a, 0], ![-a, a, 0], ![0, 0, 1]]
    let R : Matrix (Fin 2) (Fin 5) ℝ :=
      Matrix.of ![![a, -a, a, a, 0], ![0, 0, 0, 0, 1]]
    (∀ (u v w : ℝ), 0 ≤ w →
      R.mulVec (fun i : Fin 5 => relu (V.mulVec ![u, v, w] i)) = ![max u v, w]) ∧
    (∀ J : Finset (Fin 5),
      ¬ ((0 : Fin 5) ∈ J ∧ (1 : Fin 5) ∈ J) →
      ¬ ((2 : Fin 5) ∈ J ∧ (3 : Fin 5) ∈ J) →
      (if J = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (V.submatrix (fun i : {i : Fin 5 // i ∈ J} => i.val) (id : Fin 3 → Fin 3)))‖) ≤ 1 ∧
      (if J = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (R.submatrix (id : Fin 2 → Fin 2) (fun j : {j : Fin 5 // j ∈ J} => j.val)))‖) ≤ 1) := by
  /- @proof-region region.target-node.session.ebe9028b4ee9860f begin -/
  dsimp only
  let a : ℝ := 1 / Real.sqrt 2
  change _ ∧ _
  have ha : 0 < a := by positivity
  have ha2 : a ^ 2 = (1 : ℝ) / 2 := by
    have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp [a, hs]
  have hdiff (x : ℝ) : relu x - relu (-x) = x := by
    by_cases hx : 0 ≤ x
    · simp [relu, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    · simp [relu, max_eq_right (le_of_not_ge hx), max_eq_left (neg_nonneg.mpr (le_of_not_ge hx))]
  have hsum (x : ℝ) : relu x + relu (-x) = |x| := by
    by_cases hx : 0 ≤ x
    · simp [relu, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]
    · have hx' : x ≤ 0 := le_of_not_ge hx
      simp [relu, max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), abs_of_nonpos hx']
  constructor
  · intro u v w hw
    change (Matrix.of ![![a, -a, a, a, 0], ![0, 0, 0, 0, 1]]).mulVec _ = _
    have hv : (Matrix.of ![![a, a, 0], ![-a, -a, 0], ![a, -a, 0], ![-a, a, 0], ![0, 0, 1]]).mulVec ![u,v,w] =
        ![a*(u+v), -(a*(u+v)), a*(u-v), -(a*(u-v)), w] := by
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
    rw [hv]
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      calc
        _ = a * ((relu (a*(u+v)) - relu (-(a*(u+v)))) +
                   (relu (a*(u-v)) + relu (-(a*(u-v))))) := by ring
        _ = a ^ 2 * (u + v + |u-v|) := by
          rw [hdiff, hsum, abs_mul, abs_of_pos ha]
          ring
        _ = max u v := by
          rw [ha2]
          by_cases h : v ≤ u
          · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
            ring
          · have h' : u ≤ v := le_of_not_ge h
            rw [max_eq_right h', abs_of_nonpos (sub_nonpos.mpr h')]
            ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, relu, max_eq_left hw]
  · intro J h01 h23
    by_cases hJ : J = ∅
    · simp [hJ]
    simp only [if_neg hJ]
    have hnorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
        (M : Matrix m n ℝ)
        (hM : ∀ x : n → ℝ, (∑ i, (M.mulVec x i)^2) ≤ ∑ j, (x j)^2) :
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact hM x.ofLp
    have hsub (f : Fin 5 → ℝ) :
        (∑ i : {i : Fin 5 // i ∈ J}, f i.val) = ∑ i : Fin 5, if i ∈ J then f i else 0 := by
      rw [← Finset.sum_subtype J (fun _ => Iff.rfl) f]
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    have hpair (i j : Fin 5) (hij : ¬ (i ∈ J ∧ j ∈ J)) (t : ℝ) :
        (if i ∈ J then t^2 else 0) + (if j ∈ J then t^2 else 0) ≤ t^2 := by
      by_cases hi : i ∈ J
      · have hj : j ∉ J := fun hj => hij ⟨hi, hj⟩
        simp [hi, hj]
      · by_cases hj : j ∈ J
        · simp [hi, hj]
        · simpa [hi, hj] using sq_nonneg t
    constructor
    · apply hnorm
      intro x
      let s := a * (x 0 + x 1)
      let d := a * (x 0 - x 1)
      let w := x 2
      have hx : (Matrix.of ![![a, a, 0], ![-a, -a, 0], ![a, -a, 0], ![-a, a, 0], ![0, 0, 1]]).mulVec x =
          ![s, -s, d, -d, w] := by
        funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, s, d, w] <;> ring
      change (∑ i : {i : Fin 5 // i ∈ J}, ((Matrix.of ![![a, a, 0], ![-a, -a, 0], ![a, -a, 0], ![-a, a, 0], ![0, 0, 1]]).mulVec x i.val)^2) ≤ _
      rw [hx, hsub (fun i => (![s, -s, d, -d, w] : Fin 5 → ℝ) i ^ 2)]
      have hw' : (if (4 : Fin 5) ∈ J then w^2 else 0) ≤ w^2 := by
        split <;> simp [sq_nonneg]
      have htotal : s^2 + d^2 + w^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
        dsimp [s, d, w]
        calc
          _ = (2 * a^2) * ((x 0)^2 + (x 1)^2) + (x 2)^2 := by ring
          _ = _ := by rw [ha2]; ring
      rw [Fin.sum_univ_succ]
      simp [Fin.sum_univ_succ]
      linarith [hpair 0 1 h01 s, hpair 2 3 h23 d, hw', htotal]
    · apply hnorm
      intro x
      let z (i : Fin 5) : ℝ := if hi : i ∈ J then x ⟨i, hi⟩ else 0
      have hz (i : {i : Fin 5 // i ∈ J}) : z i.val = x i := by simp [z, i.property]
      have hz0 (i : Fin 5) (hi : i ∉ J) : z i = 0 := by simp [z, hi]
      have hsumz (f : Fin 5 → ℝ) :
          (∑ i : {i : Fin 5 // i ∈ J}, f i.val * x i) = ∑ i : Fin 5, f i * z i := by
        calc
          _ = ∑ i : {i : Fin 5 // i ∈ J}, f i.val * z i.val := by simp only [hz]
          _ = _ := by
            rw [hsub (fun i => f i * z i)]
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : i ∈ J <;> simp [hi, hz0]
      have hsqz : (∑ i : {i : Fin 5 // i ∈ J}, (x i)^2) = ∑ i : Fin 5, (z i)^2 := by
        calc
          _ = ∑ i : {i : Fin 5 // i ∈ J}, (z i.val)^2 := by simp only [hz]
          _ = _ := by
            rw [hsub (fun i => (z i)^2)]
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : i ∈ J <;> simp [hi, hz0]
      let R : Matrix (Fin 2) (Fin 5) ℝ := Matrix.of ![![a, -a, a, a, 0], ![0, 0, 0, 0, 1]]
      have hR : (R.submatrix id (fun j : {j : Fin 5 // j ∈ J} => j.val)).mulVec x =
          ![a * ((z 0 - z 1) + (z 2 + z 3)), z 4] := by
        funext i
        change (∑ j : {j : Fin 5 // j ∈ J}, R i j.val * x j) = _
        rw [hsumz (R i)]
        fin_cases i <;> simp [R, Fin.sum_univ_succ] <;> ring
      have hzero (i j : Fin 5) (hij : ¬ (i ∈ J ∧ j ∈ J)) : z i * z j = 0 := by
        by_cases hi : i ∈ J
        · rw [hz0 j (fun hj => hij ⟨hi, hj⟩), mul_zero]
        · rw [hz0 i hi, zero_mul]
      have hxy : ((z 0 - z 1) + (z 2 + z 3))^2 ≤
          2 * ((z 0)^2 + (z 1)^2 + (z 2)^2 + (z 3)^2) := by
        nlinarith only [sq_nonneg ((z 0 - z 1) - (z 2 + z 3)),
          hzero 0 1 h01, hzero 2 3 h23]
      have hb := mul_le_mul_of_nonneg_left hxy (sq_nonneg a)
      change (∑ i : Fin 2, ((R.submatrix id (fun j : {j : Fin 5 // j ∈ J} => j.val)).mulVec x i)^2) ≤ _
      rw [hR, hsqz]
      simp [Fin.sum_univ_succ, mul_pow, ha2] at hb ⊢
      linarith only [hb]
  /- @proof-region region.target-node.session.ebe9028b4ee9860f end -/

end Statlib.Imported
end
