import Lean
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Vocabulary
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Base

namespace PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df

open scoped BigOperators
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported.FNN

open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3028656565_84cd488f : ∀ (d : ℕ) (hd : 2 ≤ d) (R : ℝ) (hR : 0 ≤ R),
    (∀ I : Finset (Fin (2 * d - 1)),
        subOpNorm (fun (i : Fin (2 * d - 1)) (j : Fin d) =>
            (if (j : ℕ) = 0 then (if (i : ℕ) = 0 then (1 : ℝ) else 0)
             else if (i : ℕ) = (j : ℕ) then (1 : ℝ)
             else if (i : ℕ) = d + ((j : ℕ) - 1) then -R else 0))
          I (Finset.univ : Finset (Fin d)) ≤ Real.sqrt (1 + R ^ 2)) ∧
    (∀ J : Finset (Fin (2 * d - 1)),
        subOpNorm (fun (i j : Fin (2 * d - 1)) =>
            (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0))
          (Finset.univ : Finset (Fin (2 * d - 1))) J ≤ 1) := by
  /- @proof-region region.target-node.session.78d06c63bd138913 begin -/
  intro d hd R hR
  have hpt : ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      (A : Matrix m n ℝ) (x : n → ℝ),
      ∑ i, (A.mulVec x i) ^ 2 ≤ (spectralNorm A) ^ 2 * ∑ j, (x j) ^ 2 := by
    intro m n _ _ _ _ A x
    have hsp : spectralNorm A
        = ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) :
            EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)‖ := rfl
    have hcoef : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) :
        EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) (WithLp.toLp 2 x)
        = WithLp.toLp 2 (A.mulVec x) := by
      show (Matrix.toEuclideanLin A) (WithLp.toLp 2 x) = WithLp.toLp 2 (A.mulVec x)
      rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
    have hle := ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) :
        EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) (WithLp.toLp 2 x)
    rw [hcoef] at hle
    have h1 : ‖(WithLp.toLp 2 (A.mulVec x) : EuclideanSpace ℝ m)‖ ^ 2
        = ∑ i, (A.mulVec x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp]
      exact Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs])
    have h2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = ∑ j, (x j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp]
      exact Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs])
    rw [hsp]
    calc ∑ i, (A.mulVec x i) ^ 2
        = ‖(WithLp.toLp 2 (A.mulVec x) : EuclideanSpace ℝ m)‖ ^ 2 := h1.symm
      _ ≤ (‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) :
              EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)‖
            * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖) ^ 2 := by
            rw [pow_two, pow_two]
            exact mul_self_le_mul_self (norm_nonneg _) hle
      _ = ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) :
              EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)‖ ^ 2 * ∑ j, (x j) ^ 2 := by
            rw [mul_pow, h2]
  have hSN : ∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      (A : Matrix m n ℝ) {c : ℝ}, 0 ≤ c →
      (∀ x : n → ℝ, ∑ i, (A.mulVec x i) ^ 2 ≤ c ^ 2 * ∑ j, (x j) ^ 2) →
      spectralNorm A ≤ c := by
    intro m n _ _ _ _ A c hc h
    simp only [spectralNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ hc (fun v => ?_)
    show ‖(Matrix.toEuclideanLin A) v‖ ≤ c * ‖v‖
    have hv : ‖(Matrix.toEuclideanLin A) v‖ ^ 2 = ∑ i, (A.mulVec v.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
      exact Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs])
    have hle := h v.ofLp
    have hsq : ‖(Matrix.toEuclideanLin A) v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
      rw [hv, mul_pow, EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp]
      simpa only [Real.norm_eq_abs, sq_abs] using hle
    calc ‖(Matrix.toEuclideanLin A) v‖
        = Real.sqrt (‖(Matrix.toEuclideanLin A) v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((c * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = c * ‖v‖ := Real.sqrt_sq (mul_nonneg hc (norm_nonneg _))
  have hsub : ∀ (m n m' n' : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
      (A : Matrix m n ℝ) (f : m' → m) (g : n' → n), Function.Injective f →
      Function.Injective g → spectralNorm (A.submatrix f g) ≤ spectralNorm A := by
    intro m n m' n' _ _ _ _ _ _ _ _ A f g hf hg
    have h0 : (0 : ℝ) ≤ spectralNorm A := by
      have h := norm_nonneg (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) :
        EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)
      simpa only [spectralNorm] using h
    refine hSN m' n' (A.submatrix f g) h0 (fun y => ?_)
    set x : n → ℝ := fun k => if h : ∃ j : n', g j = k then y (Classical.choose h) else 0 with hx
    have hxg : ∀ j : n', x (g j) = y j := by
      intro j
      have hex : ∃ j' : n', g j' = g j := ⟨j, rfl⟩
      rw [hx]
      simp only
      rw [dif_pos hex]
      exact congrArg y (hg (Classical.choose_spec hex))
    have hoff : ∀ k : n, ¬ (∃ j : n', g j = k) → x k = 0 := by
      intro k hk
      rw [hx]
      simp only
      exact dif_neg hk
    have hrow : ∀ i : m', (A.submatrix f g).mulVec y i = A.mulVec x (f i) := by
      intro i
      have hvan : ∀ k ∈ (Finset.univ : Finset n), k ∉ Finset.univ.image g →
          A (f i) k * x k = 0 := by
        intro k _ hk
        have hk' : ¬ (∃ j : n', g j = k) := by
          rintro ⟨j, hj⟩
          exact hk (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
        simp [hoff k hk']
      have h1 : ∑ k : n, A (f i) k * x k = ∑ k ∈ (Finset.univ.image g), A (f i) k * x k :=
        (Finset.sum_subset (Finset.subset_univ _) hvan).symm
      have h2 : ∑ k ∈ (Finset.univ.image g), A (f i) k * x k
          = ∑ j : n', A (f i) (g j) * x (g j) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact hg hab
      have h3 : ∑ j : n', A (f i) (g j) * x (g j) = ∑ j : n', A (f i) (g j) * y j :=
        Finset.sum_congr rfl (fun j _ => by rw [hxg j])
      show (∑ j : n', A (f i) (g j) * y j) = ∑ k : n, A (f i) k * x k
      exact (h1.trans (h2.trans h3)).symm
    have hsum1 : ∑ i : m', ((A.submatrix f g).mulVec y i) ^ 2
        = ∑ i : m', (A.mulVec x (f i)) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [hrow i])
    have hsum2 : ∑ i : m', (A.mulVec x (f i)) ^ 2 ≤ ∑ k : m, (A.mulVec x k) ^ 2 := by
      have hstep2 : ∑ i : m', (A.mulVec x (f i)) ^ 2
          = ∑ k ∈ (Finset.univ.image f), (A.mulVec x k) ^ 2 := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact hf hab
      rw [hstep2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => sq_nonneg _)
    have hsum3 : ∑ k : n, (x k) ^ 2 = ∑ j : n', (y j) ^ 2 := by
      have hvan2 : ∀ k ∈ (Finset.univ : Finset n), k ∉ Finset.univ.image g → (x k) ^ 2 = 0 := by
        intro k _ hk
        have hk' : ¬ (∃ j : n', g j = k) := by
          rintro ⟨j, hj⟩
          exact hk (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
        simp [hoff k hk']
      have h1 : ∑ k : n, (x k) ^ 2 = ∑ k ∈ (Finset.univ.image g), (x k) ^ 2 :=
        (Finset.sum_subset (Finset.subset_univ _) hvan2).symm
      have h2 : ∑ k ∈ (Finset.univ.image g), (x k) ^ 2 = ∑ j : n', (x (g j)) ^ 2 := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact hg hab
      have h3 : ∑ j : n', (x (g j)) ^ 2 = ∑ j : n', (y j) ^ 2 :=
        Finset.sum_congr rfl (fun j _ => by rw [hxg j])
      exact h1.trans (h2.trans h3)
    calc ∑ i : m', ((A.submatrix f g).mulVec y i) ^ 2
        = ∑ i : m', (A.mulVec x (f i)) ^ 2 := hsum1
      _ ≤ ∑ k : m, (A.mulVec x k) ^ 2 := hsum2
      _ ≤ (spectralNorm A) ^ 2 * ∑ k : n, (x k) ^ 2 := hpt m n A x
      _ = (spectralNorm A) ^ 2 * ∑ j : n', (y j) ^ 2 := by rw [hsum3]
  have hV : spectralNorm (fun (i : Fin (2 * d - 1)) (j : Fin d) =>
      (if (j : ℕ) = 0 then (if (i : ℕ) = 0 then (1 : ℝ) else 0)
       else if (i : ℕ) = (j : ℕ) then (1 : ℝ)
       else if (i : ℕ) = d + ((j : ℕ) - 1) then -R else 0)) ≤ Real.sqrt (1 + R ^ 2) := by
    let M : Matrix (Fin (2 * d - 1)) (Fin d) ℝ := fun i j =>
      (if (j : ℕ) = 0 then (if (i : ℕ) = 0 then (1 : ℝ) else 0)
       else if (i : ℕ) = (j : ℕ) then (1 : ℝ)
       else if (i : ℕ) = d + ((j : ℕ) - 1) then -R else 0)
    have hnn : (0 : ℝ) ≤ 1 + R ^ 2 := by
      have := sq_nonneg R
      linarith
    have hrow1 : ∀ (x : Fin d → ℝ) (i : Fin (2 * d - 1)) (hi : (i : ℕ) < d),
        M.mulVec x i = x ⟨(i : ℕ), hi⟩ := by
      intro x i hi
      have hside : ∀ b ∈ (Finset.univ : Finset (Fin d)), b ≠ (⟨(i : ℕ), hi⟩ : Fin d) →
          M i b * x b = 0 := by
        intro b _ hb
        have hMib : M i b = (if (b : ℕ) = 0 then (if (i : ℕ) = 0 then (1 : ℝ) else 0)
             else if (i : ℕ) = (b : ℕ) then (1 : ℝ)
             else if (i : ℕ) = d + ((b : ℕ) - 1) then -R else 0) := rfl
        rw [hMib]
        have hbi : (i : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
        by_cases hb0 : (b : ℕ) = 0
        · have hi0 : (i : ℕ) ≠ 0 := by omega
          simp [hb0, hi0]
        · have hne : (i : ℕ) ≠ d + ((b : ℕ) - 1) := by
            have h1 := i.isLt
            have h2 := b.isLt
            omega
          simp [hb0, hbi, hne]
      have hmain : M i (⟨(i : ℕ), hi⟩ : Fin d) = 1 := by
        have hMib : M i (⟨(i : ℕ), hi⟩ : Fin d) =
            (if (((⟨(i : ℕ), hi⟩ : Fin d)) : ℕ) = 0 then (if (i : ℕ) = 0 then (1 : ℝ) else 0)
             else if (i : ℕ) = ((⟨(i : ℕ), hi⟩ : Fin d) : ℕ) then (1 : ℝ)
             else if (i : ℕ) = d + (((⟨(i : ℕ), hi⟩ : Fin d) : ℕ) - 1) then -R else 0) := rfl
        rw [hMib]
        have hv : ((⟨(i : ℕ), hi⟩ : Fin d) : ℕ) = (i : ℕ) := rfl
        rw [hv]
        by_cases hi0 : (i : ℕ) = 0 <;> simp [hi0]
      show (∑ j : Fin d, M i j * x j) = x ⟨(i : ℕ), hi⟩
      rw [Finset.sum_eq_single_of_mem (⟨(i : ℕ), hi⟩ : Fin d) (Finset.mem_univ _) hside,
        hmain, one_mul]
    have hrow2 : ∀ (x : Fin d → ℝ) (i : Fin (2 * d - 1)) (hi : d ≤ (i : ℕ)),
        M.mulVec x i = -R * x ⟨(i : ℕ) - d + 1, by omega⟩ := by
      intro x i hi
      have hne : (i : ℕ) - d + 1 < d := by
        have h1 := i.isLt
        omega
      have hside : ∀ b ∈ (Finset.univ : Finset (Fin d)),
          b ≠ (⟨(i : ℕ) - d + 1, hne⟩ : Fin d) → M i b * x b = 0 := by
        intro b _ hb
        have hMib : M i b = (if (b : ℕ) = 0 then (if (i : ℕ) = 0 then (1 : ℝ) else 0)
             else if (i : ℕ) = (b : ℕ) then (1 : ℝ)
             else if (i : ℕ) = d + ((b : ℕ) - 1) then -R else 0) := rfl
        rw [hMib]
        have hbne : (b : ℕ) ≠ (i : ℕ) - d + 1 := fun h => hb (Fin.ext h)
        by_cases hb0 : (b : ℕ) = 0
        · have hi0 : (i : ℕ) ≠ 0 := by omega
          simp [hb0, hi0]
        · have h1 : (i : ℕ) ≠ (b : ℕ) := by
            have h2 := b.isLt
            omega
          have h2 : (i : ℕ) ≠ d + ((b : ℕ) - 1) := by omega
          simp [hb0, h1, h2]
      have hmain : M i (⟨(i : ℕ) - d + 1, hne⟩ : Fin d) = -R := by
        have hMib : M i (⟨(i : ℕ) - d + 1, hne⟩ : Fin d) =
            (if (((⟨(i : ℕ) - d + 1, hne⟩ : Fin d)) : ℕ) = 0 then (if (i : ℕ) = 0 then (1 : ℝ) else 0)
             else if (i : ℕ) = ((⟨(i : ℕ) - d + 1, hne⟩ : Fin d) : ℕ) then (1 : ℝ)
             else if (i : ℕ) = d + (((⟨(i : ℕ) - d + 1, hne⟩ : Fin d) : ℕ) - 1) then -R else 0) := rfl
        rw [hMib]
        have hv : ((⟨(i : ℕ) - d + 1, hne⟩ : Fin d) : ℕ) = (i : ℕ) - d + 1 := rfl
        rw [hv]
        have h2 : ¬ ((i : ℕ) - d + 1 = 0) := by omega
        have h3 : ¬ ((i : ℕ) = (i : ℕ) - d + 1) := by omega
        have h4 : (i : ℕ) = d + ((i : ℕ) - d + 1 - 1) := by omega
        rw [if_neg h2, if_neg h3, if_pos h4]
      show (∑ j : Fin d, M i j * x j) = -R * x ⟨(i : ℕ) - d + 1, by omega⟩
      rw [Finset.sum_eq_single_of_mem (⟨(i : ℕ) - d + 1, hne⟩ : Fin d)
        (Finset.mem_univ _) hside, hmain]
    have hinj1 : Function.Injective (fun a : Fin d => (⟨(a : ℕ), by omega⟩ : Fin (2 * d - 1))) :=
      fun a b h => Fin.ext (congrArg (fun t : Fin (2 * d - 1) => (t : ℕ)) h)
    have hinj2 : Function.Injective (fun k : Fin (d - 1) => (⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1))) :=
      fun a b h => Fin.ext (by
        have hh : d + (a : ℕ) = d + (b : ℕ) := congrArg (fun t : Fin (2 * d - 1) => (t : ℕ)) h
        omega)
    have hcover : (Finset.univ : Finset (Fin (2 * d - 1)))
        = Finset.univ.image (fun a : Fin d => (⟨(a : ℕ), by omega⟩ : Fin (2 * d - 1)))
          ∪ Finset.univ.image (fun k : Fin (d - 1) => (⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1))) := by
      rw [eq_comm]
      refine Finset.eq_univ_of_forall (fun i => ?_)
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      by_cases hi : (i : ℕ) < d
      · exact Or.inl ⟨⟨(i : ℕ), hi⟩, Finset.mem_univ _, rfl⟩
      · refine Or.inr ⟨⟨(i : ℕ) - d, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        show d + ((i : ℕ) - d) = (i : ℕ)
        omega
    have hdisj : Disjoint (Finset.univ.image (fun a : Fin d => (⟨(a : ℕ), by omega⟩ : Fin (2 * d - 1))))
        (Finset.univ.image (fun k : Fin (d - 1) => (⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1)))) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      rw [Finset.mem_image] at hi hj
      obtain ⟨a, -, ha⟩ := hi
      obtain ⟨k, -, hk⟩ := hj
      have h1 : ((⟨(a : ℕ), by omega⟩ : Fin (2 * d - 1)) : ℕ) = (a : ℕ) := rfl
      have h2 : ((⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1)) : ℕ) = d + (k : ℕ) := rfl
      have hv : (a : ℕ) = d + (k : ℕ) := by
        rw [← h1, ← h2]
        exact congrArg (fun t : Fin (2 * d - 1) => (t : ℕ)) (ha.trans hk.symm)
      have h3 := a.isLt
      omega
    have hA : ∀ (v : Fin d → ℝ),
        ∑ i ∈ (Finset.univ.image (fun a : Fin d => (⟨(a : ℕ), by omega⟩ : Fin (2 * d - 1)))),
          (M.mulVec v i) ^ 2 = ∑ a : Fin d, (M.mulVec v ⟨(a : ℕ), by omega⟩) ^ 2 := by
      intro v
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact hinj1 hab
    have hB : ∀ (v : Fin d → ℝ),
        ∑ i ∈ (Finset.univ.image (fun k : Fin (d - 1) => (⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1)))),
          (M.mulVec v i) ^ 2 = ∑ k : Fin (d - 1), (M.mulVec v ⟨d + (k : ℕ), by omega⟩) ^ 2 := by
      intro v
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact hinj2 hab
    refine hSN (Fin (2 * d - 1)) (Fin d) M (Real.sqrt_nonneg _) (fun x => ?_)
    rw [Real.sq_sqrt hnn]
    have hstep : ∑ i : Fin (2 * d - 1), (M.mulVec x i) ^ 2
        = (∑ a : Fin d, (x a) ^ 2) + ∑ k : Fin (d - 1), R ^ 2 * (x ⟨(k : ℕ) + 1, by omega⟩) ^ 2 := by
      rw [hcover, Finset.sum_union hdisj, hA x, hB x]
      congr 1
      · refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [hrow1 x ⟨(a : ℕ), by omega⟩ a.isLt]
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hrow2 x ⟨d + (k : ℕ), by omega⟩ (by show d ≤ d + (k : ℕ); omega)]
        have hfin : ((⟨(↑(⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1))) - d + 1, by omega⟩ : Fin d))
            = ⟨(k : ℕ) + 1, by omega⟩ := by
          have h1 : ((⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1)) : ℕ) = d + (k : ℕ) := rfl
          have h2 : ((⟨(↑(⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1))) - d + 1, by omega⟩ : Fin d) : ℕ)
              = (↑(⟨d + (k : ℕ), by omega⟩ : Fin (2 * d - 1))) - d + 1 := rfl
          have h3 : ((⟨(k : ℕ) + 1, by omega⟩ : Fin d) : ℕ) = (k : ℕ) + 1 := rfl
          refine Fin.ext ?_
          rw [h2, h3, h1]
          omega
        rw [hfin]
        ring
    have hphi : ∑ k : Fin (d - 1), (x ⟨(k : ℕ) + 1, by omega⟩) ^ 2 ≤ ∑ j : Fin d, (x j) ^ 2 := by
      have h1 : ∑ k : Fin (d - 1), (x ⟨(k : ℕ) + 1, by omega⟩) ^ 2
          = ∑ j ∈ (Finset.univ.image (fun k : Fin (d - 1) => (⟨(k : ℕ) + 1, by omega⟩ : Fin d))),
              (x j) ^ 2 := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        have h7 : ((⟨(a : ℕ) + 1, by omega⟩ : Fin d) : ℕ)
            = ((⟨(b : ℕ) + 1, by omega⟩ : Fin d) : ℕ) :=
          congrArg (fun t : Fin d => (t : ℕ)) hab
        have h8 : ((⟨(a : ℕ) + 1, by omega⟩ : Fin d) : ℕ) = (a : ℕ) + 1 := rfl
        have h9 : ((⟨(b : ℕ) + 1, by omega⟩ : Fin d) : ℕ) = (b : ℕ) + 1 := rfl
        rw [h8, h9] at h7
        exact Fin.ext (by omega)
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg _)
    rw [hstep, ← Finset.mul_sum]
    have hRT : R ^ 2 * (∑ k : Fin (d - 1), (x ⟨(k : ℕ) + 1, by omega⟩) ^ 2)
        ≤ R ^ 2 * (∑ j : Fin d, (x j) ^ 2) :=
      mul_le_mul_of_nonneg_left hphi (sq_nonneg R)
    linarith [hRT]
  have hIm : spectralNorm (fun (i j : Fin (2 * d - 1)) =>
      (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)) ≤ 1 := by
    let Id : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℝ := fun i j =>
      (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)
    refine hSN (Fin (2 * d - 1)) (Fin (2 * d - 1)) Id (c := 1) zero_le_one (fun x => ?_)
    have hx' : Id.mulVec x = x := by
      funext i
      have hside : ∀ b ∈ (Finset.univ : Finset (Fin (2 * d - 1))), b ≠ i → Id i b * x b = 0 := by
        intro b _ hb
        have hIb : Id i b = (if (i : ℕ) = (b : ℕ) then (1 : ℝ) else 0) := rfl
        rw [hIb]
        have hbi : ¬ ((i : ℕ) = (b : ℕ)) := fun h => hb (Fin.ext h.symm)
        rw [if_neg hbi, zero_mul]
      have hmain : Id i i = 1 := by
        have hIi : Id i i = (if (i : ℕ) = (i : ℕ) then (1 : ℝ) else 0) := rfl
        rw [hIi, if_pos rfl]
      show (∑ j : Fin (2 * d - 1), Id i j * x j) = x i
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) hside, hmain, one_mul]
    rw [hx']
    simp
  constructor
  · intro I
    simp only [subOpNorm]
    split
    · exact le_trans (hsub (Fin (2 * d - 1)) (Fin d) ↥I
        ↥(Finset.univ : Finset (Fin d))
        (fun (i : Fin (2 * d - 1)) (j : Fin d) =>
          (if (j : ℕ) = 0 then (if (i : ℕ) = 0 then (1 : ℝ) else 0)
           else if (i : ℕ) = (j : ℕ) then (1 : ℝ)
           else if (i : ℕ) = d + ((j : ℕ) - 1) then -R else 0))
        (fun i => (i : Fin (2 * d - 1))) (fun j => (j : Fin d))
        (fun a b h => Subtype.ext h) (fun a b h => Subtype.ext h)) hV
    · exact Real.sqrt_nonneg _
  · intro J
    simp only [subOpNorm]
    split
    · exact le_trans (hsub (Fin (2 * d - 1)) (Fin (2 * d - 1))
        ↥(Finset.univ : Finset (Fin (2 * d - 1))) ↥J
        (fun (i j : Fin (2 * d - 1)) => (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0))
        (fun i => (i : Fin (2 * d - 1))) (fun j => (j : Fin (2 * d - 1)))
        (fun a b h => Subtype.ext h) (fun a b h => Subtype.ext h)) hIm
    · exact zero_le_one
  /- @proof-region region.target-node.session.78d06c63bd138913 end -/

end

end Statlib.Imported

