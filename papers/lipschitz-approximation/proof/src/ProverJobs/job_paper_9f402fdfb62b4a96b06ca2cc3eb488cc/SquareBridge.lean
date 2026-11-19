import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Main
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base
import ProverJobs.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Base

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SquareBridge
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 2000000

/-- Preserve the weights, biases and layer dimensions of the independent square network. -/
def convert (A : PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN) : PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net A.H := ⟨A.p, A.W, A.b⟩

theorem evalAux_eq (A : PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN) (k : ℕ) (x : Fin (A.p 0) → ℝ) :
    PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net.evalAux (convert A) k x = PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN.evalAux A k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.reluVec (PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net.affine (convert A) k (PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net.evalAux (convert A) k x)) = _
    rw [ih]
    rfl

theorem eval_eq (A : PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN) (x : Fin (A.p 0) → ℝ) :
    PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net.eval (convert A) x = PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN.eval A x := by
  change PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net.affine (convert A) A.H (PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net.evalAux (convert A) A.H x) = _
  rw [evalAux_eq]
  rfl

theorem opNorm_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.opNorm A = ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A‖ := by
  rw [PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.opNorm, ← ContinuousLinearMap.sSup_sphere_eq_norm]
  congr 1
  ext c
  simp only [Set.mem_setOf_eq, Set.mem_image, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem outIdx_eq (n : ℕ) (hn : n = 1) : PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN.outIdx n = {Finset.univ} := by
  subst n
  decide

theorem fam_eq (A : PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN) (hout : A.p (A.H + 1) = 1)
    (l : ℕ) (hl : l ≤ A.H + 1) : PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.fam (convert A) l = A.Ical l := by
  classical
  cases l with
  | zero => simp [PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.fam, PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN.Ical, convert]
  | succ k =>
    by_cases hk : k < A.H
    · have htop : k + 1 ≠ A.H + 1 := by omega
      simp only [PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.fam, convert, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ↓reduceDIte, htop, PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN.Ical, hk, ↓reduceIte]
      rfl
    · have he : k = A.H := by omega
      subst k
      simp only [PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.fam, convert, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, ↓reduceDIte, PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN.Ical, lt_self_iff_false, ↓reduceIte]
      exact (outIdx_eq _ hout).symm

theorem layerNorm_eq (A : PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN) (hout : A.p (A.H + 1) = 1)
    (l : ℕ) (hl : l < A.H + 1) : PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.layerNorm (convert A) l = A.ssnpNorm l := by
  unfold PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.layerNorm PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN.ssnpNorm
  rw [fam_eq A hout (l + 1) (by omega), fam_eq A hout l (by omega)]
  congr 1
  ext c
  simp only [Set.mem_setOf_eq]
  simp_rw [opNorm_eq]
  rfl

theorem rho_eq (A : PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN) (hout : A.p (A.H + 1) = 1) :
    PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.rho (convert A) = A.rho := by
  unfold PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.rho PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN.rho
  apply Finset.prod_congr rfl
  intro l hl
  exact layerNorm_eq A hout l (Finset.mem_range.mp hl)

/-- The two paper-local definitions specify the same interpolation on the unit interval. -/
theorem interp_eq (D : ℕ) (hD : 1 ≤ D) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.dyadicInterp D t = PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicSquareInterp D t := by
  have hpow : (2 : ℝ) ^ D ≠ 0 := by positivity
  have hfloor : (Nat.floor (t * (2 : ℝ) ^ D) : ℝ) = (⌊t * (2 : ℝ) ^ D⌋ : ℤ) :=
    natCast_floor_eq_intCast_floor (mul_nonneg ht.1 (by positivity))
  have hz : (2 : ℝ) ^ (-(D : ℤ)) = ((2 : ℝ) ^ D)⁻¹ := by simp
  have hz2 : (2 : ℝ) ^ (-(2 * D : ℤ)) = (((2 : ℝ) ^ D)⁻¹) ^ 2 := by
    calc
      (2 : ℝ) ^ (-(2 * D : ℤ)) = (2 : ℝ) ^ (-(D : ℤ) + -(D : ℤ)) := by
        congr 1
        ring
      _ = (2 : ℝ) ^ (-(D : ℤ)) * (2 : ℝ) ^ (-(D : ℤ)) := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      _ = (((2 : ℝ) ^ D)⁻¹) ^ 2 := by rw [hz]; ring
  unfold PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.dyadicInterp PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicSquareInterp PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicMesh
  rw [if_neg (by omega), hz, hz2]
  dsimp only
  simp only [div_inv_eq_mul, hfloor]
  split_ifs with hf
  · have hj : (⌊t * (2 : ℝ) ^ D⌋ : ℝ) = t * (2 : ℝ) ^ D := by
      have h := Int.floor_add_fract (t * (2 : ℝ) ^ D)
      rw [hf, add_zero] at h
      exact h
    rw [hj]
    field_simp
    <;> ring
  · ring

end
end PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SquareBridge
