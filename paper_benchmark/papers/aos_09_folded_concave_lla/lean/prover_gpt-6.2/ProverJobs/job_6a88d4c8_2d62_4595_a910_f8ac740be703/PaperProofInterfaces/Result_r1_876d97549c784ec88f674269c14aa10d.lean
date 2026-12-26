import Lean
import ProverJobs.job_6a88d4c8_2d62_4595_a910_f8ac740be703.Vocabulary
import ProverJobs.job_6a88d4c8_2d62_4595_a910_f8ac740be703.ProvedNodes
import ProverJobs.job_6a88d4c8_2d62_4595_a910_f8ac740be703.Base

namespace PaperProofTasks.job_6a88d4c8_2d62_4595_a910_f8ac740be703

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Set
open scoped BigOperators

theorem Theorem_1 {p : ℕ} (loss : (Fin p → ℝ) → ℝ) (penalty : ℝ → ℝ)
    (betaStar betaInitial betaOracle : Fin p → ℝ) (lam a a1 a2 : ℝ)
    (hLam : 0 < lam) (hA1 : 0 < a1) (hA2 : 0 < a2) (hA : a2 < a)
    (hLossConvex : ConvexOn ℝ univ loss)
    (hLossDifferentiable : Differentiable ℝ loss)
    (hOracleFeasible : betaOracle ∈ llaOracleDomain betaStar)
    (hOracleMin : IsMinOn loss (llaOracleDomain betaStar) betaOracle)
    (hOracleUnique : ∀ beta : Fin p → ℝ, beta ∈ llaOracleDomain betaStar →
      IsMinOn loss (llaOracleDomain betaStar) beta → beta = betaOracle)
    (hOracleStationary : ∀ j : Fin p, betaStar j ≠ 0 →
      llaLossPartial loss betaOracle j = 0)
    (hPenaltyMonotone : MonotoneOn penalty (Ici (0 : ℝ)))
    (hPenaltyConcave : ConcaveOn ℝ (Ici (0 : ℝ)) penalty)
    (hPenaltyDifferentiable : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ penalty t)
    (hPenaltyRightDerivative :
      HasDerivWithinAt penalty (llaPenaltySlope penalty 0) (Ici (0 : ℝ)) 0)
    (hSlopeAtZero : a1 * lam ≤ llaPenaltySlope penalty 0)
    (hSlopeNearZero : ∀ t : ℝ, 0 < t → t ≤ a2 * lam →
      a1 * lam ≤ llaPenaltySlope penalty t)
    (hSlopeFlat : ∀ t : ℝ, a * lam ≤ t → llaPenaltySlope penalty t = 0)
    (hSignal : ∀ j : Fin p, betaStar j ≠ 0 → (a + 1) * lam < |betaStar j|)
    (hInitial : ‖betaInitial - betaStar‖ ≤ min (1 : ℝ) a2 * lam)
    (hOffSupport : ∀ j : Fin p, betaStar j = 0 →
      |llaLossPartial loss betaOracle j| < a1 * lam) :
    let objective := llaStepObjective loss penalty betaInitial
    IsMinOn objective univ betaOracle ∧
      ∀ beta : Fin p → ℝ, IsMinOn objective univ beta → beta = betaOracle
:= by
  /- @proof-region region.root.adeb2afcb62f begin -/
  dsimp only
  let w (j : Fin p) := llaPenaltySlope penalty |betaInitial j|
  let g (j : Fin p) := llaLossPartial loss betaOracle j
  let F := llaStepObjective loss penalty betaInitial
  change IsMinOn F univ betaOracle ∧ ∀ x, IsMinOn F univ x → x = betaOracle
  have hCoord (j : Fin p) : |betaInitial j - betaStar j| ≤ min (1 : ℝ) a2 * lam := by
    have hj := norm_le_pi_norm (betaInitial - betaStar) j
    rw [Real.norm_eq_abs] at hj
    exact hj.trans hInitial
  have hwOff (j : Fin p) (hj : betaStar j = 0) : a1 * lam ≤ w j := by
    have hc := hCoord j
    rw [hj, sub_zero] at hc
    have hb := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) a2) hLam.le
    change a1 * lam ≤ llaPenaltySlope penalty |betaInitial j|
    by_cases hz : |betaInitial j| = 0
    · rw [hz]
      exact hSlopeAtZero
    · exact hSlopeNearZero _ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)) (hc.trans hb)
  have hwOn (j : Fin p) (hj : betaStar j ≠ 0) : w j = 0 := by
    have ht := abs_add_le (betaInitial j) (betaStar j - betaInitial j)
    have he : betaInitial j + (betaStar j - betaInitial j) = betaStar j := by ring
    rw [he, abs_sub_comm (betaStar j)] at ht
    have hd : |betaInitial j - betaStar j| ≤ 1 * lam :=
      (hCoord j).trans (mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) a2) hLam.le)
    apply hSlopeFlat
    linarith [hSignal j hj]
  have hFeas (y : Fin p → ℝ) (hy : y ∈ llaOracleDomain betaStar) : F y = loss y := by
    change (∀ j, betaStar j = 0 → y j = 0) at hy
    have hs : (∑ j : Fin p, w j * |y j|) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : betaStar j = 0
      · simp [hy j hj]
      · simp [hwOn j hj]
    change loss y + (∑ j : Fin p, w j * |y j|) = loss y
    rw [hs, add_zero]
  have hStrict (x : Fin p → ℝ) (hx : x ∉ llaOracleDomain betaStar) : F betaOracle < F x := by
    let T (j : Fin p) := g j * (x j - betaOracle j) + w j * |x j|
    have hsum : (∑ j : Fin p, T j) ≤ F x - F betaOracle := by
      have hl : (∑ j : Fin p, g j * (x j - betaOracle j)) ≤ loss x - loss betaOracle :=
        lla_coordinate_supporting_bound_13337976 loss betaOracle hLossConvex
          hLossDifferentiable.differentiableAt x
      rw [hFeas betaOracle hOracleFeasible]
      change (∑ j : Fin p, (g j * (x j - betaOracle j) + w j * |x j|)) ≤
        loss x + (∑ j : Fin p, w j * |x j|) - loss betaOracle
      rw [Finset.sum_add_distrib]
      linarith
    have hTerm (j : Fin p) (hj : betaStar j = 0) :
        (a1 * lam - |g j|) * |x j| ≤ T j := by
      have hb : betaOracle j = 0 := hOracleFeasible j hj
      have hg := neg_abs_le (g j * x j)
      rw [abs_mul] at hg
      have hw := mul_le_mul_of_nonneg_right (hwOff j hj) (abs_nonneg (x j))
      change _ ≤ g j * (x j - betaOracle j) + w j * |x j|
      rw [hb, sub_zero]
      rw [sub_mul]
      linarith
    have hGap (j : Fin p) (hj : betaStar j = 0) : 0 < a1 * lam - |g j| := by
      have hg : |g j| < a1 * lam := hOffSupport j hj
      linarith
    have hNonneg (j : Fin p) : 0 ≤ T j := by
      by_cases hj : betaStar j = 0
      · exact (mul_nonneg (hGap j hj).le (abs_nonneg _)).trans (hTerm j hj)
      · have hg : g j = 0 := hOracleStationary j hj
        simp [T, hg, hwOn j hj]
    have hBad : ∃ j : Fin p, betaStar j = 0 ∧ x j ≠ 0 := by
      by_contra hn
      apply hx
      intro j hj
      by_contra hz
      exact hn ⟨j, hj, hz⟩
    obtain ⟨j, hj, hz⟩ := hBad
    have hpos : 0 < ∑ i : Fin p, T i :=
      Finset.sum_pos' (fun i _ => hNonneg i)
        ⟨j, Finset.mem_univ j, (mul_pos (hGap j hj) (abs_pos.mpr hz)).trans_le (hTerm j hj)⟩
    linarith
  constructor
  · intro x _
    by_cases hx : x ∈ llaOracleDomain betaStar
    · change F betaOracle ≤ F x
      rw [hFeas betaOracle hOracleFeasible, hFeas x hx]
      exact hOracleMin hx
    · exact (hStrict x hx).le
  · intro x hxMin
    have hx : x ∈ llaOracleDomain betaStar := by
      by_contra hn
      have hc : F x ≤ F betaOracle := hxMin (Set.mem_univ betaOracle)
      exact (not_lt_of_ge hc) (hStrict x hn)
    apply hOracleUnique x hx
    intro y hy
    have hc : F x ≤ F y := hxMin (Set.mem_univ y)
    rw [hFeas x hx, hFeas y hy] at hc
    exact hc
  /- @proof-region region.root.adeb2afcb62f end -/

end Statlib.Imported

