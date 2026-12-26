import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_3341857786_29884e70_f1898a0d

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem closed_boundary_branch_b2646f5f : ∀ (delta eps : ℝ) (hDelta : 0 < delta)
    (hEpsPos : 0 < eps) (hEpsLt : eps < 1),
    let uStar := lassoUStar delta eps
    let qStar := lassoQStar delta eps
    let P : ℝ → ℝ := fun t => 2 * lassoPhi (-t)
    let A : ℝ → ℝ := fun t => 1 + t ^ 2
    let R0 : ℝ → ℝ := fun t => A t * P t - 2 * t * lassoPhiDensity t
    let rho : ℝ → ℝ := fun t => (delta - R0 t) / (A t - R0 t)
    let G : ℝ → ℝ := fun t => P t + (1 - P t) * rho t / eps
    0 < uStar ∧ uStar ≤ 1 ∧
    ContinuousOn qStar (lassoBoundaryDomain delta eps) ∧ qStar 0 = 0 ∧
    ∃ tb : ℝ, 0 < tb ∧
      ContinuousOn G (Set.Ici tb) ∧
      StrictAntiOn G (Set.Ici tb) ∧
      Set.BijOn G (Set.Ici tb) (Set.Ioc 0 uStar) ∧
      (∀ u : ℝ, u ∈ Set.Ioc 0 uStar →
        ∀ t : ℝ, t ∈ Set.Ici tb → G t = u →
          lassoTStar delta eps u = (t : EReal) ∧
          qStar u = (1 - eps) * P t / ((1 - eps) * P t + eps * u)) ∧
      (∀ t : ℝ, tb < t →
        0 < rho t ∧ rho t < eps ∧ P t + (1 - P t) * rho t < delta ∧
        lassoRisk (rho t) t = delta ∧
        (∃ d : ℝ, 0 < d ∧ HasDerivAt (lassoRisk (rho t)) d t)) ∧
      (delta < 1 ∧ lassoEpsStar delta < eps →
        (1 - eps) * P tb + eps * uStar = delta) := by
  /- @proof-region region.target-node.session.20ae200f6b95b60b begin -/
  intro delta eps hDelta hEpsPos hEpsLt uStar qStar P A R0 rho G
  have hRisk (e t : ℝ) : lassoRisk e t = R0 t + e * (A t - R0 t) := by
    dsimp [lassoRisk, R0, A, P]
    ring
  have hDiff (t : ℝ) : A t - R0 t = A t * (1 - P t) + 2 * t * lassoPhiDensity t := by
    dsimp [R0]
    ring
  have hRoot (t u : ℝ) (ht : 0 < t) (hS : 0 < 1 - P t)
      (hD : 0 < A t - R0 t) : lassoBoundaryRoot delta eps u t ↔ G t = u := by
    change (0 < t ∧ (lassoRisk eps t - delta) /
      (eps * (A t * (1 - P t) + 2 * t * lassoPhiDensity t)) = (1 - u) / (1 - P t)) ↔ _
    rw [← hDiff, hRisk, and_iff_right ht, div_eq_div_iff (mul_ne_zero hEpsPos.ne' hD.ne') hS.ne']
    dsimp [G, rho]
    constructor <;> intro h
    · field_simp [hD.ne', hEpsPos.ne']
      linear_combination -h
    · field_simp [hD.ne', hEpsPos.ne'] at h
      linear_combination -h
  have hqZero : qStar 0 = 0 := by
    have hTop : lassoTStar delta eps 0 = ⊤ := by
      apply top_unique
      apply le_sSup
      exact Or.inl ⟨rfl, rfl⟩
    change lassoQStar delta eps 0 = 0
    simp [lassoQStar, hTop]
  let f := lassoPhiDensity
  obtain ⟨hP0, hGauss, hMills, hP2Lim, hf1Lim⟩ := lasso_gaussian_tail_calculus_29884e70
  change P 0 = 1 at hP0
  change (∀ t : ℝ, 0 < f t ∧ 0 < P t ∧ HasDerivAt P (-2 * f t) t ∧
    HasDerivAt f (-t * f t) t) at hGauss
  change (∀ t : ℝ, 0 < t → t * P t < 2 * f t) at hMills
  change Tendsto (fun t : ℝ => t ^ 2 * P t) atTop (𝓝 0) at hP2Lim
  change Tendsto (fun t : ℝ => t * f t) atTop (𝓝 0) at hf1Lim
  have hPAnti : StrictAnti P := by
    apply strictAnti_of_deriv_neg
    intro t
    rw [(hGauss t).2.2.1.deriv]
    linarith [(hGauss t).1]
  have hS (t : ℝ) (ht : 0 < t) : 0 < 1 - P t := by
    linarith [hPAnti ht]
  have hD (t : ℝ) (ht : 0 < t) : 0 < A t - R0 t := by
    rw [hDiff]
    have ha : 0 < A t := by dsimp [A]; positivity
    change 0 < A t * (1 - P t) + 2 * t * f t
    exact add_pos (mul_pos ha (hS t ht)) (mul_pos (by positivity) (hGauss t).1)
  have hAd (t : ℝ) : HasDerivAt A (2 * t) t := by
    simpa [A, id] using (((hasDerivAt_id t).pow 2).const_add (1 : ℝ))
  let B : ℝ → ℝ := fun t => 2 * t * P t - 4 * f t
  have hR0d (t : ℝ) : HasDerivAt R0 (B t) t := by
    have h := ((hAd t).fun_mul (hGauss t).2.2.1).sub
      (((hasDerivAt_id t).const_mul 2).fun_mul (hGauss t).2.2.2)
    convert h using 1
    dsimp [A, B]
    ring
  have hBd (t : ℝ) : HasDerivAt B (2 * P t) t := by
    have h := (((hasDerivAt_id t).const_mul 2).fun_mul (hGauss t).2.2.1).sub
      ((hGauss t).2.2.2.const_mul 4)
    convert h using 1
    dsimp
    ring
  have hR0anti : StrictAntiOn R0 (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · exact fun t _ => (hR0d t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hR0d t).deriv]
      dsimp [B]
      linarith [hMills t ht]
  let D : ℝ → ℝ → ℝ := fun e t => B t + e * (2 * t - B t)
  have hRd (e t : ℝ) : HasDerivAt (lassoRisk e) (D e t) t := by
    have h := (hR0d t).add (((hAd t).sub (hR0d t)).const_mul e)
    have heq : lassoRisk e = fun t => R0 t + e * (A t - R0 t) := funext (hRisk e)
    rw [heq]
    exact h
  have hDd (e t : ℝ) : HasDerivAt (D e) (2 * P t + e * (2 - 2 * P t)) t := by
    simpa only [mul_one] using
      (hBd t).add ((((hasDerivAt_id t).const_mul 2).sub (hBd t)).const_mul e)
  have hRisk0 (e : ℝ) : lassoRisk e 0 = 1 := by
    rw [hRisk]
    have hA0 : A 0 = 1 := by norm_num [A]
    have hR00 : R0 0 = 1 := by norm_num [R0, hA0, hP0]
    rw [hA0, hR00]
    ring
  have hRiskGap (e t : ℝ) : lassoRisk e t - (P t + (1 - P t) * e) = t * D e t / 2 := by
    rw [hRisk]
    dsimp [R0, A, D, B, f]
    ring
  have hCal (t : ℝ) (ht : 0 < t) : lassoRisk (rho t) t = delta := by
    rw [hRisk]
    dsimp [rho]
    field_simp [(hD t ht).ne']
    ring
  have hInv2 : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t⁻¹ * t⁻¹) atTop (𝓝 (0 * 0 : ℝ)) :=
      tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero
    simpa [pow_two, mul_inv_rev] using h
  have hPLim : Tendsto P atTop (𝓝 0) := by
    have h := hInv2.mul hP2Lim
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hn : t ≠ 0 := by linarith
    field_simp [hn]
  have hR0Lim : Tendsto R0 atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have h := (hPLim.add hP2Lim).sub (hc.mul hf1Lim)
    simp only [zero_add, mul_zero, sub_zero] at h
    apply h.congr'
    exact Filter.Eventually.of_forall (fun t => by dsimp [R0, A, f]; ring)
  have hR0nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ R0 t := by
    by_contra! hn
    obtain ⟨x, hx, hlt⟩ := ((eventually_ge_atTop t).and
      (hR0Lim.eventually_const_lt hn)).exists
    exact (not_lt_of_ge (hR0anti.antitoneOn ht (le_trans ht hx) hx)) hlt
  have hRiskLarge (e : ℝ) (he : 0 < e) (he1 : e < 1) (m : ℝ) :
      ∃ x : ℝ, m ≤ x ∧ delta < lassoRisk e x := by
    let x := max (max 1 m) (delta / e + 1)
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
    have hxm : m ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
    have hxe : delta / e + 1 ≤ x := le_max_right _ _
    have hxe' : delta < e * x := by
      have h := (div_le_iff₀ he).mp (show delta / e ≤ x - 1 by linarith)
      linarith
    refine ⟨x, hxm, ?_⟩
    rw [hRisk]
    have hn := mul_nonneg (show 0 ≤ 1 - e by linarith) (hR0nonneg x (by linarith))
    have ha : x ≤ A x := by dsimp [A]; nlinarith [sq_nonneg (x - 1)]
    have hh := mul_le_mul_of_nonneg_left ha he.le
    linarith
  let C : ℝ → ℝ := fun t => delta * t * (1 - P t) - (1 - delta) * (2 * f t)
  have hSlope (t : ℝ) (ht : 0 < t) : D (rho t) t * (A t - R0 t) = 2 * C t := by
    have he : rho t * (A t - R0 t) = delta - R0 t := by
      linarith [hRisk (rho t) t, hCal t ht]
    calc
      _ = B t * (A t - R0 t) + (2 * t - B t) * (rho t * (A t - R0 t)) := by
        dsimp [D]; ring
      _ = 2 * C t := by rw [he]; dsimp [B, R0, A, C, f]; ring
  have hRiskCont (e : ℝ) : Continuous (lassoRisk e) :=
    continuous_iff_continuousAt.mpr fun t => (hRd e t).continuousAt
  have hRiskMonoE (t : ℝ) (ht : 0 < t) : StrictMono (fun e => lassoRisk e t) := by
    intro e₁ e₂ hlt
    change lassoRisk e₁ t < lassoRisk e₂ t
    rw [hRisk, hRisk]
    exact add_lt_add_right (mul_lt_mul_of_pos_right hlt (hD t ht)) _
  have hCross (e a : ℝ) (he : 0 < e) (he1 : e < 1) (ha : lassoRisk e a ≤ delta) :
      ∃ t : ℝ, a ≤ t ∧ lassoRisk e t = delta := by
    obtain ⟨x, hx, hxl⟩ := hRiskLarge e he he1 a
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hx (hRiskCont e).continuousOn
      (show delta ∈ Set.Icc (lassoRisk e a) (lassoRisk e x) from ⟨ha, hxl.le⟩)
    exact ⟨t, ht.1, hte⟩
  have hDMono (e : ℝ) (he : 0 < e) (he1 : e < 1) : StrictMonoOn (D e) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ => (hDd e t).continuousAt.continuousWithinAt
    · intro t _
      rw [(hDd e t).deriv]
      have h := mul_pos (sub_pos.mpr he1) (hGauss t).2.1
      nlinarith
  have hCdata (t : ℝ) : HasDerivAt C
      (delta * (1 - P t) + 2 * t * f t) t := by
    have h := (((hasDerivAt_id t).const_mul delta).fun_mul
      ((hGauss t).2.2.1.const_sub 1)).sub ((hGauss t).2.2.2.const_mul ((1 - delta) * 2))
    convert h using 1
    · funext x
      dsimp [C]
      ring
    · dsimp
      ring
  have hCMono : StrictMonoOn C (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t _ => (hCdata t).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hCdata t).deriv]
      exact add_pos (mul_pos hDelta (hS t ht)) (mul_pos (mul_pos (by norm_num) ht) (hGauss t).1)
  have hCritical (hd : delta < 1) : ∃ c : ℝ, 0 < c ∧ C c = 0 := by
    have hC0 : C 0 < 0 := by
      dsimp [C]
      have hn := mul_pos (sub_pos.mpr hd) (mul_pos (by norm_num : (0 : ℝ) < 2) (hGauss 0).1)
      linarith
    have ht : ∀ᶠ t : ℝ in atTop, 0 < C t := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), hPLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
        hf1Lim.eventually_lt_const (show (0 : ℝ) < delta/4 by positivity)] with t ht hp hf
      have h1 : 1/2 ≤ t * (1 - P t) := by
        calc
          _ ≤ 1 - P t := by linarith
          _ ≤ t * (1 - P t) := by nlinarith [mul_nonneg (show 0 ≤ t - 1 by linarith) (hS t (by linarith)).le]
      have h2 : f t ≤ t * f t := by nlinarith [mul_nonneg (show 0 ≤ t - 1 by linarith) (hGauss t).1.le]
      have h3 : (1 - delta) * (2 * f t) ≤ 2 * f t := by nlinarith [mul_nonneg hDelta.le (hGauss t).1.le]
      have h4 := mul_le_mul_of_nonneg_left h1 hDelta.le
      dsimp [C]
      linarith
    obtain ⟨x, hx, hCx⟩ := ((eventually_ge_atTop (0 : ℝ)).and ht).exists
    have hcon : ContinuousOn C (Set.Icc 0 x) := fun t _ => (hCdata t).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hcE⟩ := intermediate_value_Icc hx hcon
      (show (0 : ℝ) ∈ Set.Icc (C 0) (C x) from ⟨hC0.le, hCx.le⟩)
    have hc' : 0 < c := by
      by_contra! hn
      have hh : c = 0 := le_antisymm hn hc.1
      exact hC0.ne (hh ▸ hcE)
    exact ⟨c, hc', hcE⟩
  have hPhase (hd : delta < 1) (c : ℝ) (hc : 0 < c) (hz : C c = 0) :
      0 < rho c ∧ rho c < 1 ∧ lassoEpsStar delta = rho c ∧
        P c + (1 - P c) * rho c = delta := by
    have hd0 : D (rho c) c = 0 := by
      have h := hSlope c hc
      rw [hz, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (hD c hc).ne'
    have hb : B c < 0 := by dsimp [B]; linarith [hMills c hc]
    have heq : rho c * (2 * c - B c) = -B c := by
      change B c + rho c * (2 * c - B c) = 0 at hd0
      linarith
    have hcB : 0 < 2 * c - B c := by linarith
    have he : 0 < rho c := by
      by_contra! hn
      have hh := mul_nonpos_of_nonpos_of_nonneg hn hcB.le
      linarith
    have he1 : rho c < 1 := by
      by_contra! hn
      have hh := mul_le_mul_of_nonneg_right hn hcB.le
      linarith
    have hcal := hCal c hc
    have heuler : P c + (1 - P c) * rho c = delta := by
      have h := hRiskGap (rho c) c
      rw [hd0, hcal] at h
      linarith
    have hmin (t : ℝ) (ht : 0 ≤ t) (hne : t ≠ c) : delta < lassoRisk (rho c) t := by
      have hm := hDMono (rho c) he he1
      rw [← hcal]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ha : StrictAntiOn (lassoRisk (rho c)) (Set.Icc 0 c) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc 0 c) (hRiskCont _).continuousOn
          intro y hy
          rw [interior_Icc] at hy
          rw [(hRd _ y).deriv, ← hd0]
          exact hm hy.1.le hc.le hy.2
        exact ha ⟨ht, hlt.le⟩ ⟨hc.le, le_rfl⟩ hlt
      · have hm' : StrictMonoOn (lassoRisk (rho c)) (Set.Ici c) := by
          apply strictMonoOn_of_deriv_pos (convex_Ici c) (hRiskCont _).continuousOn
          intro y hy
          rw [interior_Ici] at hy
          rw [(hRd _ y).deriv, ← hd0]
          exact hm hc.le (hc.le.trans hy.le) hy
        exact hm' (show c ≤ c from le_rfl) hgt.le hgt
    refine ⟨he, he1, ?_, heuler⟩
    have hs : {e : ℝ | 0 < e ∧ e < 1 ∧ (∃! t : ℝ, 0 < t ∧ lassoRisk e t = delta)} = {rho c} := by
      ext e
      change (0 < e ∧ e < 1 ∧ (∃! t : ℝ, 0 < t ∧ lassoRisk e t = delta)) ↔ e ∈ {rho c}
      rw [Set.mem_singleton_iff]
      constructor
      · rintro ⟨he0, heL, ⟨t, ht, hunique⟩⟩
        rcases lt_trichotomy e (rho c) with hlt | hEq | hgt
        · have hlt' : lassoRisk e c < delta := (hRiskMonoE c hc hlt).trans_eq hcal
          obtain ⟨x, hx, hxE⟩ := intermediate_value_Icc' hc.le (hRiskCont e).continuousOn
            (show delta ∈ Set.Icc (lassoRisk e c) (lassoRisk e 0) from ⟨hlt'.le, (hRisk0 e).symm ▸ hd.le⟩)
          obtain ⟨y, hy, hyE⟩ := hCross e c he0 heL hlt'.le
          have hx0 : 0 < x := by
            by_contra! hn
            have heq' : x = 0 := le_antisymm hn hx.1
            rw [heq', hRisk0] at hxE
            linarith
          have hy0 : 0 < y := hc.trans_le hy
          have hxy : x = y := (hunique x ⟨hx0, hxE⟩).trans (hunique y ⟨hy0, hyE⟩).symm
          have hcX : x = c := le_antisymm hx.2 (hxy.symm ▸ hy)
          rw [hcX] at hxE
          exact (hlt'.ne hxE).elim
        · exact hEq
        · have hx : delta ≤ lassoRisk (rho c) t := by
            by_cases htc : t = c
            · rw [htc, hcal]
            · exact (hmin t ht.1.le htc).le
          exact ((hx.trans_lt (hRiskMonoE t ht.1 hgt)).ne ht.2.symm).elim
      · intro hEq
        subst e
        exact ⟨he, he1, c, ⟨hc, hcal⟩, fun t ht => by
          by_contra! hne
          exact (hmin t ht.1.le hne).ne ht.2.symm⟩
    unfold lassoEpsStar
    rw [hs, csSup_singleton]
  have hEqRho (t : ℝ) (ht : 0 < t) (he : lassoRisk eps t = delta) : rho t = eps := by
    apply (hRiskMonoE t ht).injective
    exact (hCal t ht).trans he.symm
  have hEnd : ∃ b : ℝ, 0 < b ∧ 0 < rho b ∧ rho b ≤ eps ∧ G b = uStar ∧ uStar ≤ 1 ∧
      (∀ t : ℝ, b < t → 0 < C t) ∧
      (delta < 1 ∧ lassoEpsStar delta < eps → (1 - eps) * P b + eps * uStar = delta) := by
    by_cases hd : delta < 1
    · obtain ⟨c, hc, hz⟩ := hCritical hd
      obtain ⟨he, he1, hstar, hgap⟩ := hPhase hd c hc hz
      have hCpos (t : ℝ) (ht : c < t) : 0 < C t := hz ▸ hCMono hc.le (hc.le.trans ht.le) ht
      by_cases hlt : rho c < eps
      · have hu : uStar = 1 - (1 - delta) * (eps - rho c) / (eps * (1 - rho c)) := by
          dsimp [uStar, lassoUStar]
          rw [hstar, if_pos ⟨hd, hlt⟩]
        have hgap' : 1 - delta = (1 - P c) * (1 - rho c) := by nlinarith
        have hG : G c = uStar := by
          rw [hu, hgap']
          dsimp [G]
          field_simp [hEpsPos.ne', (sub_pos.mpr he1).ne']
          ring
        refine ⟨c, hc, he, hlt.le, hG, ?_, hCpos, fun _ => ?_⟩
        · rw [hu]
          have hh := div_nonneg (mul_nonneg (sub_pos.mpr hd).le (sub_pos.mpr hlt).le)
            (mul_nonneg hEpsPos.le (sub_pos.mpr he1).le)
          linarith
        · rw [← hG]
          change (1 - eps) * P c + eps * (P c + (1 - P c) * rho c / eps) = delta
          rw [← hgap]
          field_simp [hEpsPos.ne']
          ring
      · have hle : eps ≤ rho c := le_of_not_gt hlt
        have hRle : lassoRisk eps c ≤ delta :=
          ((hRiskMonoE c hc).monotone hle).trans_eq (hCal c hc)
        obtain ⟨b, hb, hr⟩ := hCross eps c hEpsPos hEpsLt hRle
        have hb0 := hc.trans_le hb
        have hbR := hEqRho b hb0 hr
        have hu : uStar = 1 := by
          dsimp [uStar, lassoUStar]
          rw [hstar, if_neg (fun h => hlt h.2)]
        refine ⟨b, hb0, hbR ▸ hEpsPos, hbR.le, ?_, hu.le, fun t ht => hCpos t (hb.trans_lt ht), ?_⟩
        · simp [G, hbR, hu, hEpsPos.ne']
        · intro h
          exact (hlt (hstar ▸ h.2)).elim
    · have hNeg : D eps 0 < 0 := by
        have hh := mul_pos (sub_pos.mpr hEpsLt) (hGauss 0).1
        dsimp [D, B]
        nlinarith
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
        ((hDd eps 0).continuousAt.tendsto.eventually_lt_const hNeg)
      let a := r / 2
      have ha0 : 0 < a := by dsimp [a]; linarith
      have hAnti : StrictAntiOn (lassoRisk eps) (Set.Icc 0 a) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 a) (hRiskCont _).continuousOn
        intro y hy
        rw [interior_Icc] at hy
        rw [(hRd _ y).deriv]
        apply hball
        rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
        dsimp [a] at hy
        linarith [hy.2]
      have hRa : lassoRisk eps a ≤ delta := by
        have hh := hAnti (show 0 ∈ Set.Icc 0 a from ⟨le_rfl, ha0.le⟩)
          (show a ∈ Set.Icc 0 a from ⟨ha0.le, le_rfl⟩) ha0
        rw [hRisk0] at hh
        exact hh.le.trans (le_of_not_gt hd)
      obtain ⟨b, hb, hbr⟩ := hCross eps a hEpsPos hEpsLt hRa
      have hb0 := ha0.trans_le hb
      have hbR := hEqRho b hb0 hbr
      have hu : uStar = 1 := by
        dsimp [uStar, lassoUStar]
        exact if_neg (fun h => hd h.1)
      refine ⟨b, hb0, hbR ▸ hEpsPos, hbR.le, ?_, hu.le, ?_, fun h => (hd h.1).elim⟩
      · simp [G, hbR, hu, hEpsPos.ne']
      · intro t ht
        have ht0 := hb0.trans ht
        dsimp [C]
        exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (le_of_not_gt hd)) (mul_nonneg (by norm_num) (hGauss t).1.le))
          (mul_pos (mul_pos hDelta ht0) (hS t ht0)))
  obtain ⟨b, hb, hbρ, hbρle, hbG, hu1, hCb, hSat⟩ := hEnd
  have hρD (t : ℝ) (ht : 0 < t) : HasDerivAt rho (-D (rho t) t / (A t - R0 t)) t := by
    have h := ((hR0d t).const_sub delta).fun_div ((hAd t).sub (hR0d t)) (hD t ht).ne'
    convert h using 1
    change -D (rho t) t / (A t - R0 t) =
      (-B t * (A t - R0 t) - (delta - R0 t) * (2 * t - B t)) / (A t - R0 t)^2
    dsimp only [D, rho]
    field_simp [(hD t ht).ne']
    ring
  have hDrho (t : ℝ) (ht : b < t) : 0 < D (rho t) t := by
    have ht0 := hb.trans ht
    apply pos_of_mul_pos_left _ (hD t ht0).le
    rw [hSlope t ht0]
    exact mul_pos (by norm_num) (hCb t ht)
  have hρAnti : StrictAntiOn rho (Set.Ici b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici b)
    · intro t ht
      exact (hρD t (hb.trans_le ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hρD t (hb.trans ht)).deriv]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (hDrho t ht)) (hD t (hb.trans ht))
  have hρpos (t : ℝ) (ht : b ≤ t) : 0 < rho t := by
    have h0 : R0 b < delta := by
      have h := mul_pos hbρ (hD b hb)
      linarith [hCal b hb, hRisk (rho b) b]
    have hle := hR0anti.antitoneOn hb.le (hb.le.trans ht) ht
    change 0 < (delta - R0 t) / (A t - R0 t)
    exact div_pos (by linarith) (hD t (hb.trans_le ht))
  have hρlt (t : ℝ) (ht : b < t) : rho t < eps :=
    (hρAnti (show b ≤ b from le_rfl) ht.le ht).trans_le hbρle
  have hGpos (t : ℝ) (ht : b ≤ t) : 0 < G t := by
    change 0 < P t + (1 - P t) * rho t / eps
    exact add_pos (hGauss t).2.1 (div_pos (mul_pos (hS t (hb.trans_le ht)) (hρpos t ht)) hEpsPos)
  have hGCont : ContinuousOn G (Set.Ici b) := by
    intro t ht
    have hp := (hGauss t).2.2.1.continuousAt
    have hr := (hρD t (hb.trans_le ht)).continuousAt
    exact (hp.add (((continuousAt_const.sub hp).mul hr).div_const eps)).continuousWithinAt
  have hGAnti : StrictAntiOn G (Set.Ici b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici b) hGCont
    intro t ht
    rw [interior_Ici] at ht
    have ht0 := hb.trans ht
    let d := -D (rho t) t / (A t - R0 t)
    have hd : d < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (hDrho t ht)) (hD t ht0)
    have hp := (hGauss t).2.2.1
    have h := hp.add (((hp.const_sub 1).fun_mul (hρD t ht0)).div_const eps)
    have heq : deriv G t = (-2 * f t) * (1 - rho t / eps) + (1 - P t) * d / eps := by
      change deriv G t = _
      rw [show deriv G t = _ from h.deriv]
      change -2 * f t + (-(-2 * f t) * rho t + (1 - P t) * d) / eps = _
      ring
    rw [heq]
    exact add_neg (mul_neg_of_neg_of_pos (by linarith [(hGauss t).1])
      (sub_pos.mpr ((div_lt_iff₀ hEpsPos).mpr (by simpa using hρlt t ht))))
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hS t ht0) hd) hEpsPos)
  have hInterior (t : ℝ) (ht : b < t) :
      0 < rho t ∧ rho t < eps ∧ P t + (1 - P t) * rho t < delta ∧
      lassoRisk (rho t) t = delta ∧ (∃ d : ℝ, 0 < d ∧ HasDerivAt (lassoRisk (rho t)) d t) := by
    have hcal := hCal t (hb.trans ht)
    refine ⟨hρpos t ht.le, hρlt t ht, ?_, hcal, D (rho t) t, hDrho t ht, hRd (rho t) t⟩
    have h := hRiskGap (rho t) t
    rw [hcal] at h
    linarith [mul_pos (hb.trans ht) (hDrho t ht)]
  have hu0 : 0 < uStar := hbG ▸ hGpos b le_rfl
  have hDenLim : Tendsto (fun t : ℝ => 1 + (t ^ 2)⁻¹ * (1 - R0 t)) atTop (𝓝 1) := by
    have ho : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using ho.add (hInv2.mul (ho.sub hR0Lim))
  have hρ2Lim : Tendsto (fun t : ℝ => t ^ 2 * rho t) atTop (𝓝 delta) := by
    have hd : Tendsto (fun _ : ℝ => delta) atTop (𝓝 delta) := tendsto_const_nhds
    have h := (hd.sub hR0Lim).div hDenLim (one_ne_zero : (1 : ℝ) ≠ 0)
    simp only [sub_zero, div_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have hn : t ^ 2 ≠ 0 := by positivity
    have hd0 : A t - R0 t ≠ 0 := (hD t ht0).ne'
    have heq : 1 + (t ^ 2)⁻¹ * (1 - R0 t) = (A t - R0 t) / t^2 := by
      dsimp only [A]
      field_simp [hn]
      ring
    change (delta - R0 t) / (1 + (t ^ 2)⁻¹ * (1 - R0 t)) =
      t ^ 2 * ((delta - R0 t) / (A t - R0 t))
    rw [heq]
    field_simp [hn, hd0]
  have hG2Lim : Tendsto (fun t : ℝ => t ^ 2 * G t) atTop (𝓝 (delta / eps)) := by
    have ho : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have he : Tendsto (fun _ : ℝ => eps) atTop (𝓝 eps) := tendsto_const_nhds
    have h := hP2Lim.add (((ho.sub hPLim).mul hρ2Lim).div he hEpsPos.ne')
    simp only [sub_zero, one_mul, zero_add] at h
    apply h.congr'
    exact Filter.Eventually.of_forall (fun t => by dsimp only [G, Pi.div_apply]; ring)
  have hGLim : Tendsto G atTop (𝓝 0) := by
    have h := hInv2.mul hG2Lim
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hn : t ≠ 0 := by linarith
    field_simp [hn]
  have hMaps : Set.MapsTo G (Set.Ici b) (Set.Ioc 0 uStar) := by
    intro t ht
    exact ⟨hGpos t ht, hbG ▸ hGAnti.antitoneOn (show b ≤ b from le_rfl) ht ht⟩
  have hSurj : Set.SurjOn G (Set.Ici b) (Set.Ioc 0 uStar) := by
    intro u hu
    obtain ⟨x, hx, hxlt⟩ := ((eventually_ge_atTop b).and (hGLim.eventually_lt_const hu.1)).exists
    obtain ⟨t, ht, htE⟩ := intermediate_value_Icc' hx (hGCont.mono Set.Icc_subset_Ici_self)
      (show u ∈ Set.Icc (G x) (G b) from ⟨hxlt.le, hbG.symm ▸ hu.2⟩)
    exact ⟨t, ht.1, htE⟩
  have hBij : Set.BijOn G (Set.Ici b) (Set.Ioc 0 uStar) := ⟨hMaps, hGAnti.injOn, hSurj⟩
  have hValues (u : ℝ) (hu : u ∈ Set.Ioc 0 uStar) (t : ℝ) (ht : t ∈ Set.Ici b) (htE : G t = u) :
      lassoTStar delta eps u = (t : EReal) ∧
      qStar u = (1 - eps) * P t / ((1 - eps) * P t + eps * u) := by
    have ht0 := hb.trans_le ht
    have hr := (hRoot t u ht0 (hS t ht0) (hD t ht0)).mpr htE
    have hts : lassoTStar delta eps u = (t : EReal) := by
      unfold lassoTStar
      apply le_antisymm
      · apply sSup_le
        intro s hs
        rcases hs with ⟨h0, _⟩ | ⟨a, ha, rfl⟩
        · exact (hu.1.ne' h0).elim
        · apply EReal.coe_le_coe_iff.mpr
          by_contra! hta
          have haMem : a ∈ Set.Ici b := le_trans ht hta.le
          have haE := (hRoot a u ha.1 (hS a ha.1) (hD a ha.1)).mp ha
          exact (hGAnti ht haMem hta).ne (haE.trans htE.symm)
      · apply le_sSup
        exact Or.inr ⟨t, hr, rfl⟩
    refine ⟨hts, ?_⟩
    change lassoQStar delta eps u = _
    simp only [lassoQStar, hts, EReal.coe_ne_top, if_false, EReal.toReal_coe]
    have h : 2 * (1 - eps) * lassoPhi (-t) = (1 - eps) * P t := by dsimp [P]; ring
    rw [h]
  classical
  let T : ℝ → ℝ := fun u => if hu : u ∈ Set.Ioc 0 uStar then (hSurj hu).choose else b
  have hT (u : ℝ) (hu : u ∈ Set.Ioc 0 uStar) : T u ∈ Set.Ici b ∧ G (T u) = u := by
    simpa only [T, dif_pos hu] using (hSurj hu).choose_spec
  have hInvCont : ContinuousOn T (Set.Ioc 0 uStar) := by
    intro u hu
    apply Metric.continuousWithinAt_iff.mpr
    intro η hη
    obtain ⟨htu, hGu⟩ := hT u hu
    let r := T u + η / 2
    have hr : T u < r := by dsimp [r]; linarith
    have hrM : r ∈ Set.Ici b := le_trans htu hr.le
    have hGr : G r < u := (hGAnti htu hrM hr).trans_eq hGu
    have hRight (v : ℝ) (hv : v ∈ Set.Ioc 0 uStar) (hvr : G r < v) : T v < r := by
      obtain ⟨htv, hGv⟩ := hT v hv
      by_contra! hn
      have hle := hGAnti.antitoneOn hrM htv hn
      rw [hGv] at hle
      exact (not_lt_of_ge hle) hvr
    by_cases hl : T u - η / 2 < b
    · refine ⟨u - G r, sub_pos.mpr hGr, ?_⟩
      intro v hv hvd
      rw [Real.dist_eq, abs_lt] at hvd ⊢
      have hh := hRight v hv (by linarith [hvd.1])
      have htv : b ≤ T v := (hT v hv).1
      dsimp only [r] at hh
      constructor <;> linarith
    · let l := T u - η / 2
      have hlM : l ∈ Set.Ici b := le_of_not_gt hl
      have hlt : l < T u := by dsimp [l]; linarith
      have hGl : u < G l := hGu ▸ hGAnti hlM htu hlt
      refine ⟨min (u - G r) (G l - u), lt_min (sub_pos.mpr hGr) (sub_pos.mpr hGl), ?_⟩
      intro v hv hvd
      rw [Real.dist_eq, abs_lt] at hvd ⊢
      obtain ⟨htv, hGv⟩ := hT v hv
      have hvr : G r < v := by linarith [hvd.1, min_le_left (u - G r) (G l - u)]
      have hvl : v < G l := hvd.2.trans_le (min_le_right _ _) |> fun h => by linarith
      have hh := hRight v hv hvr
      have hh' : l < T v := by
        by_contra! hn
        have := hGAnti.antitoneOn htv hlM hn
        linarith
      dsimp only [r] at hh
      dsimp only [l] at hh'
      constructor <;> linarith
  have hqContPos : ContinuousOn qStar (Set.Ioc 0 uStar) := by
    intro u hu
    have hp : ContinuousWithinAt P (Set.Ici b) (T u) :=
      (hGauss (T u)).2.2.1.continuousAt.continuousWithinAt
    have hp' : ContinuousWithinAt (fun v => P (T v)) (Set.Ioc 0 uStar) u :=
      hp.comp (hInvCont u hu) (fun v hv => (hT v hv).1)
    have hN : ContinuousWithinAt (fun v => (1 - eps) * P (T v)) (Set.Ioc 0 uStar) u :=
      continuousWithinAt_const.mul hp'
    have hU : ContinuousWithinAt (fun v : ℝ => eps * v) (Set.Ioc 0 uStar) u :=
      continuousWithinAt_const.mul continuousWithinAt_id
    have hDen : 0 < (1 - eps) * P (T u) + eps * u :=
      add_pos (mul_pos (sub_pos.mpr hEpsLt) (hGauss _).2.1) (mul_pos hEpsPos hu.1)
    have hQ := hN.div (hN.add hU) hDen.ne'
    have hEq (v : ℝ) (hv : v ∈ Set.Ioc 0 uStar) :=
      (hValues v hv (T v) (hT v hv).1 (hT v hv).2).2
    exact hQ.congr hEq (hEq u hu)
  let H : ℝ → ℝ := fun t =>
    (1 - eps) * (t ^ 2 * P t) / ((1 - eps) * (t ^ 2 * P t) + eps * (t ^ 2 * G t))
  have hHLim : Tendsto H atTop (𝓝 0) := by
    have he : Tendsto (fun _ : ℝ => eps) atTop (𝓝 eps) := tendsto_const_nhds
    have he' : Tendsto (fun _ : ℝ => 1 - eps) atTop (𝓝 (1 - eps)) := tendsto_const_nhds
    have hN : Tendsto (fun t : ℝ => (1 - eps) * (t^2 * P t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using he'.mul hP2Lim
    have hDen : Tendsto (fun t : ℝ => (1 - eps) * (t^2 * P t) + eps * (t^2 * G t))
        atTop (𝓝 delta) := by
      have heq : eps * (delta / eps) = delta := by field_simp [hEpsPos.ne']
      simpa only [zero_add, heq] using hN.add (he.mul hG2Lim)
    simpa only [zero_div] using hN.div hDen hDelta.ne'
  have hH (u : ℝ) (hu : u ∈ Set.Ioc 0 uStar) : qStar u = H (T u) := by
    obtain ⟨ht, hGu⟩ := hT u hu
    calc
      qStar u = (1 - eps) * P (T u) / ((1 - eps) * P (T u) + eps * u) :=
        (hValues u hu (T u) ht hGu).2
      _ = (1 - eps) * P (T u) / ((1 - eps) * P (T u) + eps * G (T u)) := by rw [hGu]
      _ = H (T u) := by
        have ht0 : 0 < T u := hb.trans_le ht
        have hd : 0 < (1 - eps) * P (T u) + eps * G (T u) :=
          add_pos (mul_pos (sub_pos.mpr hEpsLt) (hGauss _).2.1) (mul_pos hEpsPos (hGpos _ ht))
        have hn : (T u)^2 ≠ 0 := by positivity
        dsimp only [H]
        have hd' : (1 - eps) * ((T u)^2 * P (T u)) + eps * ((T u)^2 * G (T u)) =
            (T u)^2 * ((1 - eps) * P (T u) + eps * G (T u)) := by ring
        rw [hd']
        have hn' : (1 - eps) * ((T u)^2 * P (T u)) = (T u)^2 * ((1 - eps) * P (T u)) := by ring
        rw [hn']
        field_simp [hn, hd.ne']
  have hqContZero : ContinuousWithinAt qStar (lassoBoundaryDomain delta eps) 0 := by
    apply Metric.continuousWithinAt_iff.mpr
    intro η hη
    obtain ⟨a, ha⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hHLim η hη)
    let r := max a b
    have hr : r ∈ Set.Ici b := show b ≤ r from le_max_right a b
    refine ⟨G r, hGpos r hr, ?_⟩
    intro u hu hdist
    change u ∈ Set.Icc 0 uStar at hu
    by_cases h0 : u = 0
    · simpa [h0] using hη
    have hup : u ∈ Set.Ioc 0 uStar := ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), hu.2⟩
    have hul : u < G r := by simpa [Real.dist_eq, abs_of_nonneg hu.1] using hdist
    obtain ⟨ht, hGu⟩ := hT u hup
    have hTR : r ≤ T u := by
      by_contra! hn
      exact hul.not_gt ((hGAnti ht hr hn).trans_eq hGu)
    rw [hqZero, hH u hup]
    exact ha _ ((le_max_left a b).trans hTR)
  refine ⟨hu0, hu1, ?_, hqZero, b, hb, hGCont, hGAnti, hBij, hValues, hInterior, hSat⟩
  intro u hu
  change u ∈ Set.Icc 0 uStar at hu
  by_cases h0 : u = 0
  · simpa only [h0] using hqContZero
  have hup : u ∈ Set.Ioc 0 uStar := ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), hu.2⟩
  apply (hqContPos u hup).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hup.1)] with v hv hp
  exact ⟨hp, (show v ∈ Set.Icc 0 uStar from hv).2⟩
  /- @proof-region region.target-node.session.20ae200f6b95b60b end -/

end

end Statlib.Imported

