import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_1620762152_14dbea3f_ab1a6095

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288
open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem brownian_scores_near_nonnegative_891c7891 : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (Q : ProbabilityMeasure Omega)
    (B : ℝ≥0 → Omega → ℝ) (hB : T21StandardBrownian (Q : Measure Omega) B)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1),
    ∀ᵐ w : Omega ∂(Q : Measure Omega),
      ∀ eps : ℝ, 0 < eps →
        ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧
          -eps < |B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) -
            Real.sqrt (2 * Real.log (Real.exp 1 / (t - s))) := by
  /- @proof-region region.target-node.session.ac7c3fad59177ac9 begin -/
  intro Omega _ Q B hB a b ha hab hb
  let score (w : Omega) (s t : ℝ) :=
    |B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) -
      Real.sqrt (2 * Real.log (Real.exp 1 / (t - s)))
  have hfixed (eps : ℝ) (heps : 0 < eps) :
      ∀ᵐ w ∂(Q : Measure Omega), ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧
        -eps < score w s t := by
    classical
    let L : ℝ := b - a
    have hL : 0 < L := sub_pos.mpr hab
    have hLle : L ≤ 1 := by dsimp [L]; linarith
    let d (m : ℕ) : ℝ := L / (m : ℝ)
    let r (m : ℕ) (j : Fin (m + 1)) : ℝ := a + (j.val : ℝ) * d m
    let times (m : ℕ) (j : Fin (m + 1)) := (r m j).toNNReal
    let X (m : ℕ) (j : Fin m) (w : Omega) := B (times m j.succ) w - B (times m j.castSucc) w
    let Z (m : ℕ) (j : Fin m) (w : Omega) := X m j w / Real.sqrt (d m)
    let u (m : ℕ) := Real.sqrt (2 * Real.log (Real.exp 1 / d m)) - eps
    have hd (m : ℕ) (hm : 1 ≤ m) : 0 < d m := by
      have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      exact div_pos hL hm'
    have hrlo (m : ℕ) (j : Fin (m + 1)) : a ≤ r m j := by
      have hd0 : 0 ≤ d m := by dsimp [d]; positivity
      dsimp [r]
      linarith [mul_nonneg (show 0 ≤ (j.val : ℝ) by positivity) hd0]
    have hrhi (m : ℕ) (hm : 1 ≤ m) (j : Fin (m + 1)) : r m j ≤ b := by
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hj : (j.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show j.val ≤ m by have := j.isLt; omega)
      have heq : (m : ℝ) * d m = L := by dsimp [d]; field_simp
      dsimp [r]
      have := mul_le_mul_of_nonneg_right hj (hd m hm).le
      dsimp [L] at heq
      linarith
    have hcoe (m : ℕ) (j : Fin (m + 1)) : (times m j : ℝ) = r m j :=
      Real.coe_toNNReal _ (ha.trans (hrlo m j))
    have hmono (m : ℕ) (hm : 1 ≤ m) : StrictMono (times m) := by
      intro i j hij
      change (times m i : ℝ) < (times m j : ℝ)
      rw [hcoe, hcoe]
      have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
      simpa only [r, add_comm a] using add_lt_add_left (mul_lt_mul_of_pos_right hij' (hd m hm)) a
    have hgap (m : ℕ) (j : Fin m) : r m j.succ - r m j.castSucc = d m := by
      change a + ((j.val + 1 : ℕ) : ℝ) * d m - (a + (j.val : ℝ) * d m) = d m
      push_cast
      ring
    have hmeasX (m : ℕ) (j : Fin m) : Measurable (X m j) :=
      (hB.measurable_eval _).sub (hB.measurable_eval _)
    have hmeasZ (m : ℕ) (j : Fin m) : Measurable (Z m j) :=
      (hmeasX m j).div measurable_const
    have hlaw (m : ℕ) (hm : 1 ≤ m) (j : Fin m) :
        Measure.map (Z m j) (Q : Measure Omega) = gaussianReal 0 1 := by
      have hst := hmono m hm (Fin.castSucc_lt_succ (i := j))
      have hX : Measure.map (X m j) (Q : Measure Omega) =
          gaussianReal 0 (times m j.succ - times m j.castSucc) := hB.increment_law _ _ hst
      let c : ℝ := (Real.sqrt (d m))⁻¹
      have hc : Measurable (fun x : ℝ => c * x) := measurable_const.mul measurable_id
      have hZ : Z m j = (fun x : ℝ => c * x) ∘ X m j := by
        funext w
        change X m j w / Real.sqrt (d m) = c * X m j w
        simp only [c, div_eq_mul_inv, mul_comm]
      rw [hZ, ← Measure.map_map hc (hmeasX m j), hX, gaussianReal_map_const_mul, mul_zero]
      congr 1
      apply NNReal.eq
      change c ^ 2 * ((times m j.succ - times m j.castSucc : ℝ≥0) : ℝ) = 1
      rw [NNReal.coe_sub hst.le, hcoe, hcoe, hgap]
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt (hd m hm).le]
      simp [(hd m hm).ne']
    have hind (m : ℕ) (hm : 1 ≤ m) : iIndepFun (Z m) (Q : Measure Omega) :=
      (hB.independent_increments m (times m) (hmono m hm)).comp
        (fun _ (x : ℝ) => x / Real.sqrt (d m)) (fun _ => measurable_id.div measurable_const)
    have hrow (m : ℕ) (hm : 1 ≤ m) :
        (Q : Measure Omega) {w | ∀ j, Z m j w ≤ u m} = (gaussianReal 0 1 (Set.Iic (u m))) ^ m := by
      let S : Fin m → Set ℝ := fun _ => Set.Iic (u m)
      have hset : {w | ∀ j, Z m j w ≤ u m} = ⋂ j ∈ (Finset.univ : Finset (Fin m)), Z m j ⁻¹' S j := by
        ext w
        simp [S]
      rw [hset, iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hind m hm)
        Finset.univ (sets := S) (fun _ _ => measurableSet_Iic)]
      have hf (j : Fin m) : (Q : Measure Omega) (Z m j ⁻¹' S j) = gaussianReal 0 1 (S j) := by
        rw [← Measure.map_apply (hmeasZ m j) measurableSet_Iic, hlaw m hm j]
      simp [hf, S, Finset.prod_const, Fintype.card_fin]
    rw [ae_iff]
    by_contra hzero
    have hpos : 0 < (Q : Measure Omega) {w | ¬ ∃ s t : ℝ,
        a ≤ s ∧ s < t ∧ t ≤ b ∧ -eps < score w s t} := bot_lt_iff_ne_bot.mpr hzero
    obtain ⟨m, hm, hsmall⟩ := gaussian_partition_failure_arbitrarily_small_14dbea3f L eps hL hLle heps _ hpos
    have hsub : {w | ¬ ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧ -eps < score w s t} ⊆
        {w | ∀ j, Z m j w ≤ u m} := by
      intro w hw j
      apply le_of_not_gt
      intro hj
      apply hw
      refine ⟨r m j.castSucc, r m j.succ, hrlo _ _, ?_, hrhi m hm _, ?_⟩
      · linarith [hgap m j, hd m hm]
      · change -eps < |X m j w| / Real.sqrt (r m j.succ - r m j.castSucc) -
          Real.sqrt (2 * Real.log (Real.exp 1 / (r m j.succ - r m j.castSucc)))
        rw [hgap]
        change Real.sqrt (2 * Real.log (Real.exp 1 / d m)) - eps < X m j w / Real.sqrt (d m) at hj
        have hle := div_le_div_of_nonneg_right (le_abs_self (X m j w)) (Real.sqrt_nonneg (d m))
        linarith
    have hle := measure_mono (μ := (Q : Measure Omega)) hsub
    rw [hrow m hm] at hle
    exact (not_lt_of_ge hle) hsmall
  have hall : ∀ᵐ w ∂(Q : Measure Omega), ∀ n : ℕ,
      ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧ -(1 / ((n : ℝ) + 1)) < score w s t :=
    ae_all_iff.mpr (fun n => hfixed _ (by positivity))
  filter_upwards [hall] with w hw
  intro eps heps
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt heps
  obtain ⟨s, t, hs, hst, ht, hscore⟩ := hw n
  exact ⟨s, t, hs, hst, ht, lt_trans (by linarith) hscore⟩
  /- @proof-region region.target-node.session.ac7c3fad59177ac9 end -/

end Statlib.Imported

