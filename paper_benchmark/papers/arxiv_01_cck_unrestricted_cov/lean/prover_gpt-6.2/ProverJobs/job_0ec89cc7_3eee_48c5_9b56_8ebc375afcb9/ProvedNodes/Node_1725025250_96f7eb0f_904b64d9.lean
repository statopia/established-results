import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9

open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem pos_semidef_rank_factor_96f7eb0f : ∀ (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (hS : Matrix.PosSemidef S),
    ∃ G : Matrix (Fin p) (Fin (Matrix.rank S)) ℝ,
      Function.Injective (Matrix.mulVec G) ∧ S = G * Matrix.transpose G := by
  /- @proof-region region.target-node.session.e36ece2f1f0438d0 begin -/
  intro p S hS
  classical
  let hH : S.IsHermitian := hS.1
  let d : Fin p → ℝ := hH.eigenvalues
  let U : Matrix (Fin p) (Fin p) ℝ := hH.eigenvectorUnitary
  let J := {i : Fin p // d i ≠ 0}
  have hJ : (Matrix.diagonal d).rank = Fintype.card J := Matrix.rank_diagonal d
  have hd : ∀ i, 0 ≤ d i := hS.eigenvalues_nonneg
  have hstar : star U = U.transpose :=
    (Matrix.star_eq_conjTranspose U).trans (Matrix.conjTranspose_eq_transpose_of_trivial U)
  have hleft : U.transpose * U = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hdiag : S = U * Matrix.diagonal d * U.transpose := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      ← hstar] using hH.spectral_theorem
  have hr : S.rank = Fintype.card J := by
    apply le_antisymm
    · calc
        S.rank = (U * (Matrix.diagonal d * U.transpose)).rank := by
          rw [hdiag, Matrix.mul_assoc]
        _ ≤ (Matrix.diagonal d * U.transpose).rank := Matrix.rank_mul_le_right _ _
        _ ≤ (Matrix.diagonal d).rank := Matrix.rank_mul_le_left _ _
        _ = Fintype.card J := hJ
    · have hback : U.transpose * (S * U) = Matrix.diagonal d := by
        rw [hdiag, Matrix.mul_assoc (U * Matrix.diagonal d), hleft, Matrix.mul_one,
          ← Matrix.mul_assoc, hleft, Matrix.one_mul]
      calc
        Fintype.card J = (U.transpose * (S * U)).rank := by rw [hback, hJ]
        _ ≤ (S * U).rank := Matrix.rank_mul_le_right _ _
        _ ≤ S.rank := Matrix.rank_mul_le_left _ _
  let e : Fin S.rank ≃ J := (Fintype.equivFinOfCardEq hr.symm).symm
  let G : Matrix (Fin p) (Fin S.rank) ℝ := fun i k => U i (e k).val * Real.sqrt (d (e k).val)
  have hG : S = G * G.transpose := by
    refine hdiag.trans ?_
    ext i j
    simp only [Matrix.mul_apply (M := U * Matrix.diagonal d), Matrix.mul_diagonal,
      Matrix.transpose_apply]
    rw [Matrix.mul_apply]
    let f : Fin p → ℝ := fun k => U i k * d k * U j k
    change (∑ k, f k) = ∑ k : Fin S.rank, G i k * G j k
    calc
      (∑ k, f k) = ∑ k ∈ (Finset.univ.filter (fun k => d k ≠ 0)), f k := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : d k = 0 <;> simp [f, hk]
      _ = ∑ k : J, f k.val :=
        Finset.sum_subtype _ (fun k => by simp [Finset.mem_filter]) f
      _ = ∑ k : Fin S.rank, f (e k).val :=
        (e.sum_comp (fun k : J => f k.val)).symm
      _ = ∑ k : Fin S.rank, G i k * G j k := by
        apply Finset.sum_congr rfl
        intro k _
        dsimp [f, G]
        calc
          _ = U i (e k).val * (Real.sqrt (d (e k).val) * Real.sqrt (d (e k).val)) *
              U j (e k).val := by rw [Real.mul_self_sqrt (hd (e k).val)]
          _ = _ := by ring
  refine ⟨G, ?_, hG⟩
  have hRank : G.rank = S.rank := by
    apply le_antisymm
    · simpa only [Fintype.card_fin] using Matrix.rank_le_card_width G
    · calc
        S.rank = (G * G.transpose).rank := congrArg Matrix.rank hG
        _ ≤ G.rank := Matrix.rank_mul_le_left _ _
  have hRange : Module.finrank ℝ G.mulVecLin.range = S.rank := by
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, hRank]
  have hDim := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  rw [hRange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hDim
  change Function.Injective G.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  omega
  /- @proof-region region.target-node.session.e36ece2f1f0438d0 end -/

end Statlib.Imported

