import Serial

set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

lemma maxMinVCore_norm_le : ‖maxMinVCore‖ ≤ Real.sqrt 2 := by
  classical
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine Matrix.norm_le_of_col_orth maxMinVCore hsqrt ?_ ?_
  · intro j k hjk
    fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;>
      simp [maxMinVCore, Fin.sum_univ_four] <;>
      norm_num [invSqrt2_sq]
  · intro j
    fin_cases j <;> simp [maxMinVCore]
    all_goals rw [invSqrt2_sq]; norm_num

lemma maxMinWCore_norm_le (rho : ℝ) (hrho : rho = 1 ∨ rho = -1) :
    ‖maxMinWCore rho‖ ≤ Real.sqrt 2 := by
  classical
  let A : Matrix (Fin 1) (Fin 4) ℝ := maxMinWCore rho
  refine Matrix.norm_le_of_row_orth A (Real.sqrt_nonneg 2) ?_ ?_
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro i
    fin_cases i
    simp [A, maxMinWCore, Fin.sum_univ_four]
    rcases hrho with rfl | rfl <;> simp [invSqrt2_sq] <;> norm_num

lemma maxMinV_fullBound (m : ℕ) : Layer.FullBound (maxMinLayer1 m).W (Real.sqrt 2) := by
  have hcore : Layer.FullBound maxMinVCore (Real.sqrt 2) :=
    Matrix.fullBound_of_norm_le maxMinVCore_norm_le
  have h := Layer.fullBound_blockDiag (A := maxMinVCore) (B := (1 : Matrix (Fin m) (Fin m) ℝ))
    (g₁ := Real.sqrt 2) (g₂ := 1) hcore (Layer.fullBound_id m)
  refine ⟨Real.sqrt_nonneg 2, ?_⟩
  intro S T
  have hle : max (Real.sqrt 2) 1 ≤ Real.sqrt 2 := by
    rw [max_eq_left]
    exact Real.one_le_sqrt.mpr (by norm_num)
  exact (h.2 S T).trans hle

lemma maxMinW_fullBound {rho : ℝ} (hrho : rho = 1 ∨ rho = -1) (m : ℕ) :
    Layer.FullBound (maxMinLayer2 rho m).W (Real.sqrt 2) := by
  have hcore : Layer.FullBound (maxMinWCore rho) (Real.sqrt 2) :=
    Matrix.fullBound_of_norm_le (maxMinWCore_norm_le rho hrho)
  have h := Layer.fullBound_blockDiag
    (A := maxMinWCore rho) (B := (1 : Matrix (Fin m) (Fin m) ℝ))
    (g₁ := Real.sqrt 2) (g₂ := 1) hcore (Layer.fullBound_id m)
  refine ⟨Real.sqrt_nonneg 2, ?_⟩
  intro S T
  have hle : max (Real.sqrt 2) 1 ≤ Real.sqrt 2 := by
    rw [max_eq_left]
    exact Real.one_le_sqrt.mpr (by norm_num)
  exact (h.2 S T).trans hle

lemma maxMinNet_strongBound {m : ℕ} {rho : ℝ} (hrho : rho = 1 ∨ rho = -1) :
    Net.StrongBound (maxMinNet rho m) (Real.sqrt 2 * Real.sqrt 2) := by
  have hV : Layer.FullBound (maxMinLayer1 m).W (Real.sqrt 2) := maxMinV_fullBound m
  have hW : Layer.FullBound (maxMinLayer2 rho m).W (Real.sqrt 2) := maxMinW_fullBound hrho m
  have hnet : Net.StrongBound (Net.relu (maxMinLayer1 m) (Net.affine (maxMinLayer2 rho m)))
      (Real.sqrt 2 * Real.sqrt 2) :=
    Net.StrongBound.relu (maxMinLayer1 m) (Net.affine (maxMinLayer2 rho m))
      (Real.sqrt 2) (Real.sqrt 2) hV
      (Net.StrongBound.affine (maxMinLayer2 rho m) (Real.sqrt 2) hW)
  simpa [maxMinNet, ActNet.finish, ActNet.start] using hnet

end LipschitzNN
