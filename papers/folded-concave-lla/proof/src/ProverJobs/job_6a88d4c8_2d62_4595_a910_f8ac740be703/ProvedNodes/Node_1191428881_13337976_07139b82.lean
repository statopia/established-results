import Lean
import ProverJobs.job_6a88d4c8_2d62_4595_a910_f8ac740be703.Vocabulary
import ProverJobs.job_6a88d4c8_2d62_4595_a910_f8ac740be703.Base

namespace PaperProofTasks.job_6a88d4c8_2d62_4595_a910_f8ac740be703

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6a88d4c8_2d62_4595_a910_f8ac740be703.Statlib.Imported
open Set
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Set
open scoped BigOperators

set_option autoImplicit false in
theorem lla_coordinate_supporting_bound_13337976 : ∀ {p : ℕ}
    (loss : (Fin p → ℝ) → ℝ) (b : Fin p → ℝ)
    (hLossConvex : ConvexOn ℝ univ loss)
    (hLossDifferentiable : DifferentiableAt ℝ loss b),
    ∀ x : Fin p → ℝ,
      (∑ j : Fin p, llaLossPartial loss b j * (x j - b j)) ≤ loss x - loss b := by
  /- @proof-region region.target-node.session.f72f4d7839963d44 begin -/
  intro p loss b hLossConvex hLossDifferentiable x
  let L := fderiv ℝ loss b
  have hLine (w : Fin p → ℝ) :
      HasDerivAt (fun t : ℝ => loss (b + t • w)) (L w) 0 := by
    have hAffine : HasDerivAt (fun t : ℝ => b + t • w) w 0 := by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add b)
    exact hLossDifferentiable.hasFDerivAt.comp_hasDerivAt_of_eq 0 hAffine (by simp)
  let v := x - b
  let φ := fun t : ℝ => loss (b + t • v)
  have hφ : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, ?_⟩
    intro s _ t _ r q hr hq hrq
    have hAffine : b + (r • s + q • t) • v =
        r • (b + s • v) + q • (b + t • v) := by
      funext k
      change b k + (r * s + q * t) * v k =
        r * (b k + s * v k) + q * (b k + t * v k)
      linear_combination -(b k) * hrq
    change loss (b + (r • s + q • t) • v) ≤
      r • loss (b + s • v) + q • loss (b + t • v)
    rw [hAffine]
    exact hLossConvex.2 (mem_univ _) (mem_univ _) hr hq hrq
  have hSupport : L v ≤ loss x - loss b := by
    have hDeriv : HasDerivWithinAt φ (L v) univ 0 := (hLine v).hasDerivWithinAt
    have hs := hφ.le_slope_of_hasDerivWithinAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
      (by norm_num) hDeriv
    have hEnd : b + v = x := by
      change b + (x - b) = x
      abel
    simpa [slope_def_field, φ, hEnd] using hs
  let e (j : Fin p) : Fin p → ℝ := fun k => if k = j then 1 else 0
  have hPartial (j : Fin p) : llaLossPartial loss b j = L (e j) := by
    have hCurve : (fun t : ℝ => loss (b + t • e j)) =
        (fun t : ℝ => loss (fun k : Fin p => b k + (if k = j then t else 0))) := by
      funext t
      congr 1
      funext k
      change b k + t * (if k = j then 1 else 0) = b k + (if k = j then t else 0)
      by_cases hk : k = j <;> simp [hk]
    rw [llaLossPartial, ← hCurve]
    exact (hLine (e j)).deriv
  have hExpand : v = ∑ j : Fin p, v j • e j := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · change v k = v k * (if k = k then 1 else 0)
      simp
    · intro j _ hj
      change v j * (if k = j then 1 else 0) = 0
      simp [Ne.symm hj]
    · simp
  calc
    (∑ j : Fin p, llaLossPartial loss b j * (x j - b j)) = L v := by
      calc
        (∑ j : Fin p, llaLossPartial loss b j * (x j - b j)) =
            ∑ j : Fin p, L (v j • e j) := by
          congr 1
          funext j
          rw [L.map_smul, hPartial, smul_eq_mul]
          change L (e j) * v j = v j * L (e j)
          exact mul_comm _ _
        _ = L (∑ j : Fin p, v j • e j) := (map_sum L _ _).symm
        _ = L v := congrArg L hExpand.symm
    _ ≤ loss x - loss b := hSupport
  /- @proof-region region.target-node.session.f72f4d7839963d44 end -/

end Statlib.Imported

