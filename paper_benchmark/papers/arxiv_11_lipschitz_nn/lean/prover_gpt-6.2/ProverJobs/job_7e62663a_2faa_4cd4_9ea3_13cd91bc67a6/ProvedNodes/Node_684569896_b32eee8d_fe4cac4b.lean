import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Vocabulary
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem euclidean_matrix_assembly_bounds_b32eee8d : ∀ {T C R : Type*} [Fintype T] [Fintype C] [Fintype R]
    {X Y : T → Type*} [∀ t : T, Fintype (X t)] [∀ t : T, Fintype (Y t)],
    (∀ (Av : (t : T) → Matrix (Y t) C ℝ) (rv : T → ℝ),
      (∀ t : T, 0 ≤ rv t) →
      (∀ t : T, ‖LinearMap.toContinuousLinearMap
        ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq C)) (Av t))‖ ≤ rv t) →
      ∀ (Uv Vv : Type*) [Fintype Uv] [Fintype Vv]
        (ev : Uv ≃ (Σ t : T, Y t)) (fv : Vv ≃ C),
        ‖LinearMap.toContinuousLinearMap
          ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq Vv))
            ((Matrix.of (fun (i : Σ t : T, Y t) (j : C) => Av i.1 i.2 j)).submatrix
              ev fv))‖ ≤ Real.sqrt (∑ t : T, (rv t) ^ (2 : ℕ))) ∧
    (∀ (Ab : (t : T) → Matrix (Y t) (X t) ℝ),
      (∀ t : T, ‖LinearMap.toContinuousLinearMap
        ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq (X t))) (Ab t))‖ ≤ 1) →
      ∀ (Ub Vb : Type*) [Fintype Ub] [Fintype Vb]
        (eb : Ub ≃ (Σ t : T, Y t)) (fb : Vb ≃ (Σ t : T, X t)),
        ‖LinearMap.toContinuousLinearMap
          ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq Vb))
            ((@Matrix.blockDiagonal' T Y X ℝ (Classical.decEq T) _ Ab).submatrix
              eb fb))‖ ≤ 1) ∧
    (∀ (Ah : (t : T) → Matrix R (X t) ℝ) (rh : T → ℝ),
      (∀ t : T, 0 ≤ rh t) →
      (∀ t : T, ‖LinearMap.toContinuousLinearMap
        ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq (X t))) (Ah t))‖ ≤ rh t) →
      ∀ (Uh Vh : Type*) [Fintype Uh] [Fintype Vh]
        (eh : Uh ≃ R) (fh : Vh ≃ (Σ t : T, X t)),
        ‖LinearMap.toContinuousLinearMap
          ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq Vh))
            ((Matrix.of (fun (i : R) (j : Σ t : T, X t) => Ah j.1 i j.2)).submatrix
              eh fh))‖ ≤ Real.sqrt (∑ t : T, (rh t) ^ (2 : ℕ))) := by
  /- @proof-region region.target-node.session.565cacf6aa977bf4 begin -/
  classical
  intro T C R _ _ _ X Y _ _
  refine ⟨?_, ?_, ?_⟩
  case' refine_1 =>
    intro A r hr hA U V _ _ e f
    let M : Matrix (Σ t, Y t) C ℝ := Matrix.of (fun i j => A i.1 i.2 j)
    let k : ℝ := Real.sqrt (∑ t, (r t)^2)
    change ‖LinearMap.toContinuousLinearMap
      ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq V)) (M.submatrix e f))‖ ≤ k
  case' refine_2 =>
    intro A hA U V _ _ e f
    let M := @Matrix.blockDiagonal' T Y X ℝ (Classical.decEq T) _ A
    let k : ℝ := 1
    change ‖LinearMap.toContinuousLinearMap
      ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq V)) (M.submatrix e f))‖ ≤ k
  case' refine_3 =>
    intro A r hr hA U V _ _ e f
    let M : Matrix R (Σ t, X t) ℝ := Matrix.of (fun i j => A j.1 i j.2)
    let k : ℝ := Real.sqrt (∑ t, (r t)^2)
    change ‖LinearMap.toContinuousLinearMap
      ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq V)) (M.submatrix e f))‖ ≤ k
  all_goals
    have hk : 0 ≤ k := by dsimp [k]; positivity
    suffices hM : ∀ z, ‖(Matrix.toEuclideanLin M) z‖ ≤ k * ‖z‖ by
      apply ContinuousLinearMap.opNorm_le_bound _ hk
      intro x
      let z := WithLp.toLp 2 (fun j => x.ofLp (f.symm j))
      let w := (Matrix.toEuclideanLin M) z
      let q := (LinearMap.toContinuousLinearMap
        ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq V)) (M.submatrix e f))) x
      change ‖q‖ ≤ k * ‖x‖
      have hz : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        exact f.symm.sum_comp (fun j => ‖x.ofLp j‖ ^ 2)
      have hq (i : U) : q.ofLp i = w.ofLp (e i) := by
        dsimp only [q, w]
        change ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq V))
          (M.submatrix e f) x).ofLp i = ((Matrix.toEuclideanLin M) z).ofLp (e i)
        simp only [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply]
        calc
          _ = ∑ j, M (e i) (f j) * z.ofLp (f j) := by
            apply Finset.sum_congr rfl
            intro j _
            change M (e i) (f j) * x.ofLp j = M (e i) (f j) * x.ofLp (f.symm (f j))
            rw [f.symm_apply_apply]
          _ = _ := f.sum_comp (fun j => M (e i) j * z.ofLp j)
      have hw : ‖q‖ ^ 2 = ‖w‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, hq]
        exact e.sum_comp (fun i => ‖w.ofLp i‖ ^ 2)
      have hz' : ‖z‖ = ‖x‖ := by
        simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hz
      have hw' : ‖q‖ = ‖w‖ := by
        simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hw
      rw [hw', ← hz']
      exact hM z
  rotate_left
  swap
  · intro z
    let w := Matrix.toEuclideanLin M z
    let v (t : T) := Matrix.toEuclideanLin (A t) z
    change ‖w‖ ≤ k * ‖z‖
    have hv (t : T) (i : Y t) : w.ofLp ⟨t,i⟩ = (v t).ofLp i := by
      simp only [w, v, Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec, dotProduct]
      rfl
    have hw : ‖w‖ ^ 2 = ∑ t, ‖v t‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, hv]
    have hb (t : T) : ‖v t‖ ≤ r t * ‖z‖ := by
      let L := LinearMap.toContinuousLinearMap
        ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq C)) (A t))
      exact (L.le_opNorm z).trans (mul_le_mul_of_nonneg_right (hA t) (norm_nonneg z))
    apply (sq_le_sq₀ (norm_nonneg w) (mul_nonneg hk (norm_nonneg z))).mp
    rw [hw, mul_pow, show k ^ 2 = ∑ t, (r t)^2 from Real.sq_sqrt (by positivity),
      Finset.sum_mul]
    exact Finset.sum_le_sum (fun t _ => by
      rw [← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hr t) (norm_nonneg z))).mpr (hb t))
  · intro z
    let u (t : T) : EuclideanSpace ℝ (X t) := WithLp.toLp 2 (fun j => z.ofLp ⟨t,j⟩)
    let v (t : T) := Matrix.toEuclideanLin (A t) (u t)
    let w := Matrix.toEuclideanLin M z
    change ‖w‖ ≤ 1 * ‖z‖
    rw [one_mul]
    have hu : ‖z‖ ^ 2 = ∑ t, ‖u t‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
      rfl
    have hv (t : T) (i : Y t) : w.ofLp ⟨t,i⟩ = (v t).ofLp i := by
      simp only [w, v, Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sigma]
      rw [Finset.sum_eq_single t]
      · simp only [M, Matrix.blockDiagonal'_apply, dite_true]
        rfl
      · intro b _ hb
        have htb : t ≠ b := Ne.symm hb
        simp [M, Matrix.blockDiagonal'_apply, htb]
      · simp
    have hw : ‖w‖ ^ 2 = ∑ t, ‖v t‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma, hv]
    have hb (t : T) : ‖v t‖ ≤ ‖u t‖ := by
      let L := LinearMap.toContinuousLinearMap
        ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq (X t))) (A t))
      calc
        ‖v t‖ ≤ ‖L‖ * ‖u t‖ := L.le_opNorm (u t)
        _ ≤ 1 * ‖u t‖ := mul_le_mul_of_nonneg_right (hA t) (norm_nonneg _)
        _ = ‖u t‖ := one_mul _
    apply (sq_le_sq₀ (norm_nonneg w) (norm_nonneg z)).mp
    rw [hw, hu]
    exact Finset.sum_le_sum (fun t _ =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hb t))
  · intro z
    let u (t : T) : EuclideanSpace ℝ (X t) := WithLp.toLp 2 (fun j => z.ofLp ⟨t,j⟩)
    let v (t : T) := Matrix.toEuclideanLin (A t) (u t)
    let w := Matrix.toEuclideanLin M z
    change ‖w‖ ≤ k * ‖z‖
    have hu : ‖z‖ ^ 2 = ∑ t, ‖u t‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
      rfl
    have hw : w = ∑ t, v t := by
      apply WithLp.ofLp_injective 2
      funext i
      let p : EuclideanSpace ℝ R →L[ℝ] ℝ := PiLp.proj 2 (fun _ : R => ℝ) i
      calc
        w.ofLp i = ∑ t, (v t).ofLp i := by
          simp only [w, v, Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec, dotProduct,
            Fintype.sum_sigma]
          rfl
        _ = (∑ t, v t).ofLp i := (map_sum p v Finset.univ).symm
    have hb (t : T) : ‖v t‖ ≤ r t * ‖u t‖ := by
      let L := LinearMap.toContinuousLinearMap
        ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq (X t))) (A t))
      exact (L.le_opNorm (u t)).trans (mul_le_mul_of_nonneg_right (hA t) (norm_nonneg _))
    calc
      ‖w‖ ≤ ∑ t, ‖v t‖ := by rw [hw]; exact norm_sum_le Finset.univ v
      _ ≤ ∑ t, r t * ‖u t‖ := Finset.sum_le_sum (fun t _ => hb t)
      _ ≤ k * Real.sqrt (∑ t, ‖u t‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ r (fun t => ‖u t‖)
      _ = k * ‖z‖ := by rw [← hu, Real.sqrt_sq (norm_nonneg z)]
  /- @proof-region region.target-node.session.565cacf6aa977bf4 end -/

end Statlib.Imported
