import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem dini_mean_value_right_slope_le_8861e180 : ∀ (F : ℝ → ℝ) (a b C : ℝ) (hab : a ≤ b)
    (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_right : ∀ η : ℝ, 0 < η → ∀ y : ℝ, y ∈ Set.Ico a b →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ h : ℝ, 0 < h → h < ρ → y + h ≤ b →
        F (y + h) - F y ≤ (C + η) * h),
    F b - F a ≤ C * (b - a) := by
  /- @proof-region region.target-node.session.1eb976d511d34f8f begin -/
  intro F a b C hab hF_cont hF_right
  by_cases hab_eq : a = b
  · subst b
    simp
  · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    have hε_bound : ∀ ε : ℝ, 0 < ε → F b - F a ≤ (C + ε) * (b - a) := by
      intro ε hε
      let G : ℝ → ℝ := fun t => F t - (C + ε) * t
      have hG_cont : ContinuousOn G (Set.Icc a b) := by
        dsimp [G]
        exact hF_cont.sub (continuous_const.mul continuous_id).continuousOn
      let A : Set ℝ := Set.Icc a b ∩ G ⁻¹' Set.Iic (G a)
      have hA_closed : IsClosed A := by
        dsimp [A]
        exact hG_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hA_nonempty : A.Nonempty := by
        refine ⟨a, ?_⟩
        simp [A, hab]
      have hA_bddabove : BddAbove A := by
        refine ⟨b, ?_⟩
        rintro x ⟨⟨hax, hxb⟩, -⟩
        exact hxb
      have hGb_le_Ga : G b ≤ G a := by
        by_contra hnot
        have hGb_gt : G a < G b := lt_of_not_ge hnot
        let s : ℝ := sSup A
        have hsA : s ∈ A := hA_closed.csSup_mem hA_nonempty hA_bddabove
        have hs_mem : s ∈ Set.Icc a b := hsA.1
        have hs_le_Ga : G s ≤ G a := hsA.2
        have hs_lt_b : s < b := by
          refine lt_of_le_of_ne hs_mem.2 ?_
          intro hsb
          have : G b ≤ G a := by simpa [hsb] using hs_le_Ga
          linarith
        have hs_Ico : s ∈ Set.Ico a b := Set.mem_Ico.mpr ⟨hs_mem.1, hs_lt_b⟩
        rcases hF_right ε hε s hs_Ico with ⟨ρ, hρ_pos, hρ_bound⟩
        let h : ℝ := min (ρ / 2) ((b - s) / 2)
        have hbs_pos : 0 < b - s := sub_pos.mpr hs_lt_b
        have hh_pos : 0 < h := by
          dsimp [h]
          exact lt_min (half_pos hρ_pos) (half_pos hbs_pos)
        have hh_lt_ρ : h < ρ := by
          have hle : h ≤ ρ / 2 := by
            dsimp [h]
            exact min_le_left _ _
          linarith
        have hh_lt_bs : h < b - s := by
          have hle : h ≤ (b - s) / 2 := by
            dsimp [h]
            exact min_le_right _ _
          linarith
        have hsh_le_b : s + h ≤ b := by linarith
        have hG_right : G (s + h) - G s ≤ 0 := by
          have hFh := hρ_bound h hh_pos hh_lt_ρ hsh_le_b
          have hdiff : G (s + h) - G s = (F (s + h) - F s) - (C + ε) * h := by
            dsimp [G]
            ring
          rw [hdiff]
          linarith
        have hsh_Icc : s + h ∈ Set.Icc a b := by
          have hs_lt_sh : s < s + h := by linarith
          exact ⟨le_trans hs_mem.1 (le_of_lt hs_lt_sh), hsh_le_b⟩
        have hsh_notA : s + h ∉ A := by
          intro hmem
          have hle_s : s + h ≤ s := by
            dsimp [s]
            exact le_csSup hA_bddabove hmem
          linarith
        have hGsh_gt_Ga : G a < G (s + h) := by
          apply lt_of_not_ge
          intro hle
          exact hsh_notA ⟨hsh_Icc, hle⟩
        have hGdiff_pos : 0 < G (s + h) - G s := by linarith
        linarith
      have hdist : (C + ε) * (b - a) = (C + ε) * b - (C + ε) * a := by ring
      have hdiff : F b - F a ≤ (C + ε) * (b - a) := by
        linarith
      exact hdiff
    by_contra hgoal
    have hgt : C * (b - a) < F b - F a := lt_of_not_ge hgoal
    let δ : ℝ := (F b - F a - C * (b - a)) / (2 * (b - a))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      exact div_pos (by linarith) (by linarith)
    have hbound := hε_bound δ hδ_pos
    have hδ_mul : δ * (b - a) = (F b - F a - C * (b - a)) / 2 := by
      dsimp [δ]
      field_simp [ne_of_gt hba_pos]
    have hRHS : (C + δ) * (b - a) = C * (b - a) + δ * (b - a) := by ring
    rw [hRHS, hδ_mul] at hbound
    linarith
  /- @proof-region region.target-node.session.1eb976d511d34f8f end -/

end Statlib.Imported

