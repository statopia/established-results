import ZeroAssembly
import ParallelAct

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace LipschitzNN

/-! ## The coarse order-zero component -/

noncomputable def endpointPoint (d : ℕ) (ε : Fin d → Bool) : E d :=
  WithLp.toLp 2 (fun i => if ε i then (1 : ℝ) else 0)

lemma endpointPoint_mem_cube (d : ℕ) (ε : Fin d → Bool) :
    endpointPoint d ε ∈ cube d := by
  intro i
  simp only [endpointPoint, WithLp.ofLp_toLp]
  split_ifs <;> norm_num

lemma tent_one_eq_rhoBool {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (b : Bool) :
    tent (t - (if b then (1 : ℝ) else 0)) = rhoBool b t := by
  cases b
  · simp only [Bool.false_eq_true, if_false, sub_zero, rhoBool]
    rw [tent, abs_of_nonneg ht0]
    have h : 1 - t ≥ 0 := by linarith
    rw [max_eq_left h]
  · simp only [if_true, rhoBool]
    have hsub : t - 1 ≤ 0 := by linarith
    have habs : |t - 1| = 1 - t := by rw [abs_of_nonpos hsub]; ring
    rw [tent, habs]
    have h : 1 - (1 - t) = t := by ring
    rw [h, max_eq_left ht0]

noncomputable def boolToFinTwo (b : Bool) : Fin 2 := finTwoEquiv.symm b

lemma boolToFinTwo_val (b : Bool) : (boolToFinTwo b).val = if b then 1 else 0 := by
  cases b <;> decide

noncomputable def endpointGridNode (d : ℕ) (ε : Fin d → Bool) : GridNode d 1 :=
  fun i => boolToFinTwo (ε i)

lemma gridPoint_one_endpoint (d : ℕ) (ε : Fin d → Bool) :
    gridPoint d 1 (endpointGridNode d ε) = endpointPoint d ε := by
  ext i
  simp [gridPoint, endpointGridNode, endpointPoint, boolToFinTwo_val]

lemma Psi_one_endpoint (d : ℕ) (ε : Fin d → Bool) {x : E d} (hx : x ∈ cube d) :
    Psi d 1 (endpointGridNode d ε) x =
      ∏ i : Fin d, rhoBool (ε i) (x.ofLp i) := by
  unfold Psi
  refine Finset.prod_congr rfl ?_
  intro i _
  simp only [endpointGridNode, boolToFinTwo_val]
  simpa using tent_one_eq_rhoBool (hx i).1 (hx i).2 (ε i)

noncomputable def boolVecEquiv (d : ℕ) :
    (Fin d → Bool) ≃ Fin (Fintype.card (Fin d → Bool)) :=
  Fintype.equivFin (Fin d → Bool)

lemma card_boolVec (d : ℕ) : Fintype.card (Fin d → Bool) = 2 ^ d := by
  simp

lemma zeroInterp_one_eq_endpoint (d : ℕ) (f : E d → ℝ) {x : E d} (hx : x ∈ cube d) :
    zeroInterp d 1 f x =
      ∑ ε : Fin d → Bool, f (endpointPoint d ε) *
        ∏ i : Fin d, rhoBool (ε i) (x.ofLp i) := by
  classical
  let e : (Fin d → Fin 2) ≃ (Fin d → Bool) :=
    Equiv.arrowCongr (Equiv.refl (Fin d)) finTwoEquiv
  have hgrid : ∀ ε : Fin d → Bool,
      e.symm ε = endpointGridNode d ε := by
    intro ε
    funext i
    rfl
  let g : (Fin d → Fin 2) → ℝ := fun τ => f (gridPoint d 1 τ) * Psi d 1 τ x
  unfold zeroInterp
  calc
    (∑ τ : GridNode d 1, f (gridPoint d 1 τ) * Psi d 1 τ x)
        = ∑ ε : Fin d → Bool, g (e.symm ε) := by
          exact (Equiv.sum_comp e.symm g).symm
    _ = ∑ ε : Fin d → Bool, f (endpointPoint d ε) *
          ∏ i : Fin d, rhoBool (ε i) (x.ofLp i) := by
          refine Finset.sum_congr rfl ?_
          intro ε _
          dsimp [g]
          rw [hgrid, gridPoint_one_endpoint, Psi_one_endpoint d ε hx]

lemma zeroInterp_one_abs_le (d : ℕ) {f : E d → ℝ} (hf : ∀ x ∈ cube d, |f x| ≤ 1)
    {x : E d} (hx : x ∈ cube d) : |zeroInterp d 1 f x| ≤ 1 := by
  classical
  rw [zeroInterp_one_eq_endpoint d f hx]
  calc
    |∑ ε : Fin d → Bool, f (endpointPoint d ε) *
        ∏ i : Fin d, rhoBool (ε i) (x.ofLp i)|
        ≤ ∑ ε : Fin d → Bool,
            |f (endpointPoint d ε) *
              ∏ i : Fin d, rhoBool (ε i) (x.ofLp i)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ε : Fin d → Bool, ∏ i : Fin d, rhoBool (ε i) (x.ofLp i) := by
          refine Finset.sum_le_sum ?_
          intro ε _
          rw [abs_mul]
          have hfε : |f (endpointPoint d ε)| ≤ 1 :=
            hf _ (endpointPoint_mem_cube d ε)
          have hprod0 : 0 ≤ ∏ i : Fin d, rhoBool (ε i) (x.ofLp i) := by
            refine Finset.prod_nonneg ?_
            intro i _
            exact rhoBool_nonneg (hx i).1 (hx i).2
          calc
            |f (endpointPoint d ε)| *
                |∏ i : Fin d, rhoBool (ε i) (x.ofLp i)|
                = |f (endpointPoint d ε)| *
                    ∏ i : Fin d, rhoBool (ε i) (x.ofLp i) := by
                  rw [abs_of_nonneg hprod0]
            _ ≤ 1 * ∏ i : Fin d, rhoBool (ε i) (x.ofLp i) :=
                  mul_le_mul_of_nonneg_right hfε hprod0
            _ = ∏ i : Fin d, rhoBool (ε i) (x.ofLp i) := one_mul _
    _ = ∏ i : Fin d, (∑ b : Bool, rhoBool b (x.ofLp i)) := by
          exact (Fintype.prod_sum
            (fun (_ : Fin d) (b : Bool) => rhoBool b (x.ofLp _))).symm
    _ = 1 := by
          refine Finset.prod_eq_one ?_
          intro i _
          rw [Fintype.sum_bool, add_comm]
          exact rhoBool_zero_add

end LipschitzNN
