import Lean
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Vocabulary
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Base
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ProvedNodes.Node_2060660963_4b3b0d53_ccdbf0c2

namespace PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open Classical

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem admissible_rouche_radii_exist_ed90eca0 : ∀ (r : ℕ) (tau : Fin r → ℝ)
    (htau_pos : ∀ q : Fin r, 0 < tau q)
    (htau_anti : Antitone tau)
    (s : ℕ) (vartheta : Fin s → ℝ) (k : Fin s → ℕ)
    (hvartheta_gt_one : ∀ l : Fin s, 1 < vartheta l)
    (hvartheta_strict : ∀ l l' : Fin s, l < l' → vartheta l' < vartheta l)
    (hvartheta_occurs : ∀ l : Fin s, ∃ q : Fin r, tau q = vartheta l)
    (htau_occurs : ∀ q : Fin r, 1 < tau q → ∃ l : Fin s, vartheta l = tau q)
    (hk : ∀ l : Fin s,
      k l = (Finset.univ.filter (fun q : Fin r => tau q = vartheta l)).card),
    let msc : ℂ → ℂ := fun z =>
      ∫ x : ℝ, (((x : ℂ) - z)⁻¹) ∂
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    let F : ℂ → ℂ := fun z =>
      ∏ q : Fin r,
        (1 + (tau q : ℂ) * msc z) * (1 - (tau q : ℂ) * msc z)
    let rho : Fin s → ℝ := fun l => vartheta l + (vartheta l)⁻¹
    ∀ (delta0 : ℝ), 0 < delta0 →
      ∀ (L : ℝ), (∀ l : Fin s, 2 + delta0 < rho l ∧ rho l < L) →
        ∀ (delta : ℝ), 0 < delta →
          ∃ eta : Fin s → ℝ,
            (∀ l : Fin s, 0 < eta l ∧ eta l < delta) ∧
            (∀ l l' : Fin s, l ≠ l' → ∀ z : ℂ,
              ¬ (‖z - (rho l : ℂ)‖ ≤ eta l ∧
                 ‖z - (rho l' : ℂ)‖ ≤ eta l')) ∧
            (∀ l : Fin s, ∀ z : ℂ,
              ‖z - (rho l : ℂ)‖ ≤ eta l →
                2 + delta0 < z.re ∧ z.re < L) ∧
            (∀ l : Fin s, ∀ z : ℂ,
              0 < ‖z - (rho l : ℂ)‖ →
              ‖z - (rho l : ℂ)‖ ≤ eta l →
                F z ≠ 0) := by
  /- @proof-region region.target-node.session.e9cb7431a3251276 begin -/
  intro r tau htau_pos htau_anti s vartheta k hvartheta_gt_one hvartheta_strict
    hvartheta_occurs htau_occurs hk
  dsimp only
  intro delta0 hdelta0 L hL delta hdelta
  let msc : ℂ → ℂ := fun z =>
    ∫ x : ℝ, (((x : ℂ) - z)⁻¹) ∂
      Statlib.RandomMatrix.Vocabulary.semicircleMeasure
  let F : ℂ → ℂ := fun z =>
    ∏ q : Fin r,
      (1 + (tau q : ℂ) * msc z) * (1 - (tau q : ℂ) * msc z)
  let rho : Fin s → ℝ := fun l => vartheta l + (vartheta l)⁻¹
  change ∃ eta : Fin s → ℝ,
    (∀ l : Fin s, 0 < eta l ∧ eta l < delta) ∧
    (∀ l l' : Fin s, l ≠ l' → ∀ z : ℂ,
      ¬ (‖z - (rho l : ℂ)‖ ≤ eta l ∧
         ‖z - (rho l' : ℂ)‖ ≤ eta l')) ∧
    (∀ l : Fin s, ∀ z : ℂ,
      ‖z - (rho l : ℂ)‖ ≤ eta l →
        2 + delta0 < z.re ∧ z.re < L) ∧
    (∀ l : Fin s, ∀ z : ℂ,
      0 < ‖z - (rho l : ℂ)‖ →
      ‖z - (rho l : ℂ)‖ ≤ eta l →
        F z ≠ 0)
  have hdep := semicircular_det_zero_structure_4b3b0d53 r tau htau_pos htau_anti
  dsimp only at hdep
  have hrho_inj : Function.Injective rho := by
    intro l l' hll
    by_contra hne
    have hlt := lt_or_gt_of_ne hne
    have hvne : vartheta l ≠ vartheta l' := by
      rcases hlt with hlt | hlt
      · exact ne_of_gt (hvartheta_strict l l' hlt)
      · exact ne_of_lt (hvartheta_strict l' l hlt)
    let a := vartheta l
    let b := vartheta l'
    have ha1 : 1 < a := by simpa [a] using hvartheta_gt_one l
    have hb1 : 1 < b := by simpa [b] using hvartheta_gt_one l'
    have ha0 : a ≠ 0 := by linarith
    have hb0 : b ≠ 0 := by linarith
    have hsum : a + a⁻¹ = b + b⁻¹ := by simpa [a, b, rho] using hll
    have hfac : (a - b) * (1 - (a * b)⁻¹) = 0 := by
      calc
        (a - b) * (1 - (a * b)⁻¹) = (a + a⁻¹) - (b + b⁻¹) := by
          field_simp [ha0, hb0]
          ring
        _ = 0 := by rw [hsum]; ring
    have hbpos : 0 < b := by linarith
    have hab_gt : 1 < a * b := by
      have hm := mul_lt_mul_of_pos_right ha1 hbpos
      simp only [mul_one] at hm
      linarith
    have hinv_lt : (a * b)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hab_gt
    have hfac2 : 1 - (a * b)⁻¹ ≠ 0 := by linarith
    have hab_eq : a - b = 0 := by
      rcases mul_eq_zero.mp hfac with h | h
      · exact h
      · exact absurd h hfac2
    have hab : a = b := sub_eq_zero.mp hab_eq
    exact hvne (by simpa [a, b] using hab)
  have hradius : ∀ l : Fin s, ∃ reg : ℝ, 0 < reg ∧ ∀ z : ℂ,
      0 < ‖z - (rho l : ℂ)‖ → ‖z - (rho l : ℂ)‖ < reg → F z ≠ 0 := by
    intro l
    rcases hvartheta_occurs l with ⟨q, hq⟩
    have htauq_gt : 1 < tau q := by
      rw [hq]
      exact hvartheta_gt_one l
    have hord := hdep.2 q htauq_gt
    have hcenter : (((tau q + (tau q)⁻¹ : ℝ) : ℂ)) = (rho l : ℂ) := by
      rw [hq]
    rw [hcenter] at hord
    have hcard_pos :
        0 < (Finset.univ.filter (fun q' : Fin r => tau q' = tau q)).card := by
      apply Finset.card_pos.mpr
      exact ⟨q, by simp⟩
    have hcast_ne :
        ((Finset.univ.filter (fun q' : Fin r => tau q' = tau q)).card : ℕ∞) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hcard_pos)
    have hF_an : AnalyticAt ℂ F (rho l : ℂ) := by
      by_contra hnot
      have h0 := analyticOrderAt_of_not_analyticAt hnot
      rw [hord] at h0
      exact hcast_ne h0
    rcases hF_an.eventually_eq_zero_or_eventually_ne_zero with hevzero | hevne
    · exfalso
      have htop : analyticOrderAt F (rho l : ℂ) = ⊤ :=
        analyticOrderAt_eq_top.mpr hevzero
      rw [hord] at htop
      exact ENat.coe_ne_top _ htop
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hevne
      rcases hevne with ⟨eps, hepspos, heps⟩
      refine ⟨eps, hepspos, ?_⟩
      intro z hzpos hzlt
      apply heps z
      · simpa [Metric.mem_ball, dist_eq_norm] using hzlt
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hzc
        subst z
        simp at hzpos
  choose reg hreg using hradius
  let B : Fin s → Finset ℝ := fun l =>
    {delta, rho l - (2 + delta0), L - rho l, reg l} ∪
      ((Finset.univ.filter (fun l' : Fin s => l' ≠ l)).image
        (fun l' => ‖(rho l : ℂ) - (rho l' : ℂ)‖ / 3))
  have hBne : ∀ l : Fin s, (B l).Nonempty := by
    intro l
    exact ⟨delta, by simp [B]⟩
  let eta : Fin s → ℝ := fun l => ((B l).min' (hBne l)) / 2
  have hmin_pos : ∀ l : Fin s, 0 < (B l).min' (hBne l) := by
    intro l
    have hpos : ∀ x ∈ B l, 0 < x := by
      intro x hx
      dsimp only [B] at hx
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hdelta
        · exact sub_pos.mpr (hL l).1
        · exact sub_pos.mpr (hL l).2
        · exact (hreg l).1
      · rw [Finset.mem_image] at hx
        rcases hx with ⟨l', hl'mem, rfl⟩
        have hl'ne : l' ≠ l := (Finset.mem_filter.mp hl'mem).2
        have hdist_ne : (rho l : ℂ) - (rho l' : ℂ) ≠ 0 := by
          intro hsub
          have hcomplex : (rho l : ℂ) = (rho l' : ℂ) := sub_eq_zero.mp hsub
          have hreal : rho l = rho l' := by
            have := congrArg Complex.re hcomplex
            simpa using this
          exact hl'ne (hrho_inj hreal).symm
        exact div_pos (norm_pos_iff.mpr hdist_ne) (by norm_num)
    exact hpos _ (Finset.min'_mem _ _)
  have heta_pos : ∀ l : Fin s, 0 < eta l := by
    intro l
    exact div_pos (hmin_pos l) (by norm_num)
  have heta_lt_mem : ∀ (l : Fin s) (x : ℝ), x ∈ B l → eta l < x := by
    intro l x hx
    have hle : (B l).min' (hBne l) ≤ x := Finset.min'_le (B l) x hx
    have hpos := hmin_pos l
    dsimp only [eta]
    linarith
  refine ⟨eta, ?_, ?_, ?_, ?_⟩
  · intro l
    exact ⟨heta_pos l, heta_lt_mem l delta (by simp [B])⟩
  · intro l l' hne z hboth
    rcases hboth with ⟨hzl, hzl'⟩
    let d : ℝ := ‖(rho l : ℂ) - (rho l' : ℂ)‖
    have hl_lt : eta l < d / 3 := by
      apply heta_lt_mem l (d / 3)
      dsimp only [B, d]
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨l', Finset.mem_filter.mpr ⟨Finset.mem_univ l', Ne.symm hne⟩, rfl⟩
    have hl'_lt : eta l' < d / 3 := by
      apply heta_lt_mem l' (d / 3)
      dsimp only [B, d]
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩, ?_⟩
      rw [norm_sub_rev]
    have hdist_pos : 0 < d := by
      dsimp only [d]
      apply norm_pos_iff.mpr
      intro hsub
      have hcomplex : (rho l : ℂ) = (rho l' : ℂ) := sub_eq_zero.mp hsub
      have hreal : rho l = rho l' := by
        have := congrArg Complex.re hcomplex
        simpa using this
      exact hne (hrho_inj hreal)
    have hdecomp : (rho l : ℂ) - (rho l' : ℂ) =
        ((rho l : ℂ) - z) + (z - (rho l' : ℂ)) := by ring
    have htri : d ≤ eta l + eta l' := by
      dsimp only [d]
      calc
        ‖(rho l : ℂ) - (rho l' : ℂ)‖
            = ‖((rho l : ℂ) - z) + (z - (rho l' : ℂ))‖ := by rw [hdecomp]
        _ ≤ ‖(rho l : ℂ) - z‖ + ‖z - (rho l' : ℂ)‖ := norm_add_le _ _
        _ = ‖z - (rho l : ℂ)‖ + ‖z - (rho l' : ℂ)‖ := by rw [norm_sub_rev]
        _ ≤ eta l + eta l' := add_le_add hzl hzl'
    have hsum_lt : eta l + eta l' < 2 * d / 3 := by linarith
    have htwothird_lt : 2 * d / 3 < d := by linarith
    linarith
  · intro l z hzle
    have hleft : eta l < rho l - (2 + delta0) :=
      heta_lt_mem l _ (by simp [B])
    have hright : eta l < L - rho l :=
      heta_lt_mem l _ (by simp [B])
    have habs : |z.re - rho l| ≤ ‖z - (rho l : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (z - (rho l : ℂ))
      simpa using h
    have ha_abs : |z.re - rho l| < rho l - (2 + delta0) :=
      lt_of_le_of_lt (le_trans habs hzle) hleft
    have hb_abs : |z.re - rho l| < L - rho l :=
      lt_of_le_of_lt (le_trans habs hzle) hright
    constructor
    · have h := (abs_lt.mp ha_abs).1
      linarith
    · have h := (abs_lt.mp hb_abs).2
      linarith
  · intro l z hzpos hzle
    have hlt_reg : ‖z - (rho l : ℂ)‖ < reg l := by
      have hmem : reg l ∈ B l := by simp [B]
      exact lt_of_le_of_lt hzle (heta_lt_mem l (reg l) hmem)
    exact (hreg l).2 z hzpos hlt_reg
  /- @proof-region region.target-node.session.e9cb7431a3251276 end -/

end Statlib.Imported

