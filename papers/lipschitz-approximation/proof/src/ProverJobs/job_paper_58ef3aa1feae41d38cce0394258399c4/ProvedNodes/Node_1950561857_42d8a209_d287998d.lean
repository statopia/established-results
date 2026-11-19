import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2038186820_0ea05f49_0c0a5813

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1950561857_42d8a209 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f)
    (v : Fin d → ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_le_one : p ≤ 1)
    (hp_s : ((∑ j : Fin d, v j : ℕ) : ℝ) + p < s)
    (k : Fin d) (u : ℝ) (hu : |u| ≤ 1)
    (z z' : Fin d → ℝ) (hz : z ∈ unitCube d) (hz' : z' ∈ unitCube d)
    (hzz' : z' = fun j : Fin d => if j = k then z j + u else z j),
    |partialDeriv v f z' - partialDeriv v f z| ≤ |u| ^ p := by
  /- @proof-region region.target-node.session.72c37c0105e1ceb3 begin -/
  intro d hd s hs f hf v p hp_pos hp_le_one hp_s k u hu z z' hz hz' hzz'
  have hceille : s ≤ (Int.ceil s : ℝ) := Int.le_ceil s
  have hceilt : (Int.ceil s : ℝ) < s + 1 := Int.ceil_lt_add_one s
  have hceilpos : (0 : ℤ) < Int.ceil s := by
    have hR : (0 : ℝ) < (Int.ceil s : ℝ) := lt_of_lt_of_le hs hceille
    exact_mod_cast hR
  have hnon : (0 : ℤ) ≤ Int.ceil s - 1 := by omega
  have htoNatZ : ((Int.ceil s - 1).toNat : ℤ) = Int.ceil s - 1 := Int.toNat_of_nonneg hnon
  have htoNatR : ((Int.ceil s - 1).toNat : ℝ) = (Int.ceil s : ℝ) - 1 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) htoNatZ
    simpa using this
  have horder : (holderOrder s : ℝ) = (Int.ceil s : ℝ) - 1 := by
    unfold holderOrder; exact htoNatR
  have hγpos : 0 < holderExp s := by
    unfold holderExp; rw [horder]; linarith [hceilt]
  have hγle1 : holderExp s ≤ 1 := by
    unfold holderExp; rw [horder]; linarith [hceille]
  have hs_split : s = (holderOrder s : ℝ) + holderExp s := by
    unfold holderExp; ring
  have hm_lt : ((∑ j : Fin d, v j : ℕ) : ℝ) < (holderOrder s : ℝ) + 1 := by
    have h := hp_s
    rw [hs_split] at h
    nlinarith [hγle1, hp_pos, h]
  have hm_le : (∑ j : Fin d, v j) ≤ holderOrder s := by
    have hcast : ((holderOrder s + 1 : ℕ) : ℝ) = (holderOrder s : ℝ) + 1 := by
      push_cast; ring
    have h2 : (∑ j : Fin d, v j) < holderOrder s + 1 := by
      have h3 := hm_lt
      rw [← hcast] at h3
      exact_mod_cast h3
    exact Nat.lt_succ_iff.mp h2
  by_cases hvn : (∑ j : Fin d, v j) = holderOrder s
  · have hv3 := hf.2.2 v hvn z' hz' z hz
    have hdiff : (z' - z) = Pi.single k u := by
      funext j
      have hz'j : z' j = if j = k then z j + u else z j := by rw [hzz']
      rw [Pi.sub_apply, hz'j]
      by_cases hjk : j = k
      · rw [if_pos hjk, hjk, Pi.single_eq_same]; ring
      · rw [if_neg hjk, Pi.single_eq_of_ne hjk]; ring
    have hsum : (∑ j : Fin d, (Pi.single k u j)^2) = u^2 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb]
        simp
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have hnorm : euclidNorm (z' - z) = |u| := by
      rw [hdiff]
      unfold euclidNorm
      rw [hsum]
      exact Real.sqrt_sq_eq_abs u
    have hp_lt_γ : p < holderExp s := by
      have h := hp_s
      rw [hvn] at h
      linarith [h, hs_split]
    have hmono : (|u| : ℝ) ^ (holderExp s) ≤ (|u| : ℝ) ^ p := by
      rcases eq_or_lt_of_le (abs_nonneg u) with h0 | hpos
      · rw [← h0, Real.zero_rpow (ne_of_gt hγpos), Real.zero_rpow (ne_of_gt hp_pos)]
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hu (le_of_lt hp_lt_γ)
    rw [hnorm] at hv3
    exact le_trans hv3 hmono
  · have hvlt : (∑ j : Fin d, v j) < holderOrder s := lt_of_le_of_ne hm_le hvn
    exact statopia_math_node_2038186820_0ea05f49 d hd s hs f hf v p hp_pos hp_le_one hvlt k u hu z z' hz hz' hzz'
  /- @proof-region region.target-node.session.72c37c0105e1ceb3 end -/

end
end Statlib.Imported

