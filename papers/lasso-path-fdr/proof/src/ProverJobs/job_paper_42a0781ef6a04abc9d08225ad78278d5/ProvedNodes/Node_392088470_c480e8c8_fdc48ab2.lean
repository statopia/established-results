import Lean
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Vocabulary
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Base
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.ProvedNodes.Node_3708603927_a9811351_c6eda770

namespace PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5
open scoped NNReal
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported

open scoped NNReal
open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem boundary_root_branch_c480e8c8 : ∀ (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1),
    ContinuousOn (lassoQStar delta eps) (Set.Ioo 0 (lassoUStar delta eps)) ∧
      (∀ (v : ℝ), v ∈ Set.Ioo 0 (lassoUStar delta eps) →
        ∃ T : ℝ, lassoBoundaryRoot delta eps v T ∧
          (∀ s : ℝ, lassoBoundaryRoot delta eps v s → s ≤ T) ∧
          lassoQStar delta eps v = lassoFDInfinity eps T / (lassoFDInfinity eps T + eps * v)) := by
  /- @proof-region region.target-node.session.85a55b4d6acfe252 begin -/
  intro delta eps hDelta hEpsPos hEpsLt
  let I := Set.Ioo 0 (lassoUStar delta eps)
  let b : ℝ → ℝ := fun t => 2 * lassoPhi (-t)
  let R : ℝ → ℝ := fun t => 2 * lassoH t
  obtain ⟨hPhi, hPhiMono, hPhi0, hPhiBounds, hDensity0, hbLim, hRNonneg, hRAnti,
    hR0, hRLim, hRDeriv, hRDeriv2⟩ := lasso_gaussian_risk_calculus_a9811351
  have hbCont : Continuous b := continuous_const.mul (hPhi.comp continuous_neg)
  have hbNonneg (t : ℝ) : 0 ≤ b t := mul_nonneg (by norm_num) (hPhiBounds (-t)).1
  have hbLt (t : ℝ) (ht : 0 < t) : b t < 1 := by
    have h := hPhiMono (show -t < 0 by linarith)
    rw [hPhi0] at h
    dsimp [b]
    linarith
  have hbAnti : StrictAnti b := by
    intro x y hxy
    have h := hPhiMono (show -y < -x by linarith)
    dsimp [b]
    linarith
  let D : ℝ → ℝ := fun t => 1 + t ^ 2 - R t
  let E : ℝ → ℝ := fun t => (delta - R t) / D t
  let p : ℝ → ℝ := fun t => b t + (1 - b t) * (E t / eps)
  have hDpos (t : ℝ) (ht : 0 < t) : 0 < D t := by
    have h : R t < R 0 := hRAnti (by simp) ht.le ht
    change R 0 = 1 at hR0
    rw [hR0] at h
    dsimp [D]
    nlinarith [sq_nonneg t]
  have hRCont : Continuous R := continuous_iff_continuousAt.mpr fun t => (hRDeriv t).continuousAt
  have hDCont : Continuous D := (continuous_const.add (continuous_id.pow 2)).sub hRCont
  have hECont : ContinuousOn E (Set.Ioi 0) :=
    (continuous_const.sub hRCont).continuousOn.div hDCont.continuousOn
      (fun t ht => (hDpos t ht).ne')
  have hpCont : ContinuousOn p (Set.Ioi 0) :=
    hbCont.continuousOn.add ((continuous_const.sub hbCont).continuousOn.mul
      (hECont.div_const eps))
  have hRisk (e t : ℝ) : lassoRisk e t = R t + e * D t := by
    unfold lassoRisk R D
    ring
  have hRisk0 (e : ℝ) : lassoRisk e 0 = 1 := by
    change R 0 = 1 at hR0
    rw [hRisk]
    simp [D, hR0]
  have hRiskDeriv (e t : ℝ) : HasDerivAt (lassoRisk e)
      ((1 - e) * (2 * t * b t - 4 * lassoPhiDensity t) + 2 * e * t) t := by
    have hs : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).pow 2
    have h := ((hRDeriv t).const_mul (1 - e)).add ((hs.const_add 1).const_mul e)
    convert h using 1
    · funext x
      unfold lassoRisk
      change 2 * (1 - e) * lassoH x + e * (1 + x ^ 2) =
        (1 - e) * (2 * lassoH x) + e * (1 + x ^ 2)
      ring
    · ring
  have hRiskCont (e : ℝ) : Continuous (lassoRisk e) :=
    continuous_iff_continuousAt.mpr fun t => (hRiskDeriv e t).continuousAt
  have hRiskConv (e : ℝ) (he : 0 < e) (he' : e < 1) :
      StrictConvexOn ℝ Set.univ (lassoRisk e) := by
    apply strictConvexOn_univ_of_deriv2_pos (hRiskCont e)
    intro t
    have hfun : deriv (lassoRisk e) = fun s =>
        (1 - e) * (2 * s * b s - 4 * lassoPhiDensity s) + 2 * e * s :=
      funext fun s => (hRiskDeriv e s).deriv
    change 0 < deriv (deriv (lassoRisk e)) t
    rw [hfun]
    have h := ((hRDeriv2 t).const_mul (1 - e)).add ((hasDerivAt_id t).const_mul (2 * e))
    have heq : deriv (fun s => (1 - e) * (2 * s * b s - 4 * lassoPhiDensity s) + 2 * e * s) t =
        (1 - e) * (2 * b t) + 2 * e := by
      simpa only [mul_one] using h.deriv
    rw [heq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he'.le)
      (mul_nonneg (by norm_num) (hbNonneg _))) (mul_pos (by norm_num) he)
  have hEeq (t : ℝ) (ht : 0 < t) : lassoRisk (E t) t = delta := by
    rw [hRisk]
    change R t + (delta - R t) / D t * D t = delta
    rw [div_mul_cancel₀ _ (hDpos t ht).ne']
    ring
  have hRiskMono (t : ℝ) (ht : 0 < t) : StrictMono fun e => lassoRisk e t := by
    intro e f hef
    change lassoRisk e t < lassoRisk f t
    rw [hRisk, hRisk]
    exact add_lt_add_right (mul_lt_mul_of_pos_right hef (hDpos t ht)) _
  have hRiskLarge (e : ℝ) (he : 0 < e) (he' : e ≤ 1) (a : ℝ) :
      ∃ t > a, 0 < t ∧ delta < lassoRisk e t := by
    let t := max a (delta / e + 1) + 1
    have hta : a < t := by dsimp [t]; linarith [le_max_left a (delta / e + 1)]
    have hte : delta / e + 1 < t := by dsimp [t]; linarith [le_max_right a (delta / e + 1)]
    have ht1 : 1 < t := by linarith [div_pos hDelta he]
    have hs : t ≤ t ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t - 1 by linarith)]
    have hδ : delta < e * (1 + t ^ 2) := by
      have hh : delta / e < 1 + t ^ 2 := by linarith
      linarith [(div_lt_iff₀ he).mp hh]
    have hnon := mul_nonneg (sub_nonneg.mpr he') (hRNonneg t (by linarith))
    refine ⟨t, hta, by linarith, ?_⟩
    rw [hRisk]
    dsimp [D]
    linarith only [hδ, hnon]
  have hEsmall (k : ℝ) (hk : 0 < k) : ∃ B : ℝ, ∀ t ≥ B, E t < k := by
    refine ⟨delta / k + 1, ?_⟩
    intro t ht
    have hdiv := div_pos hDelta hk
    have ht1 : 1 < t := by linarith
    have ht0 : 0 < t := by linarith
    have hs : t ≤ t ^ 2 := by nlinarith [mul_nonneg ht0.le (show 0 ≤ t - 1 by linarith)]
    have hRlt : R t < 1 := by
      have h : R t < R 0 := hRAnti (by simp) ht0.le ht0
      exact h.trans_le hR0.le
    have hq : delta / k < D t := by dsimp [D]; linarith
    change (delta - R t) / D t < k
    apply (div_lt_iff₀ (hDpos t ht0)).2
    linarith [(div_lt_iff₀ hk).1 hq, hRNonneg t ht0.le]
  have hRsmall : ∃ t : ℝ, 0 < t ∧ R t < delta := by
    obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (hRLim.eventually (eventually_lt_nhds hDelta))
    exact ⟨max A 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hA _ (le_max_left _ _)⟩
  have hRiskBelowOne (e : ℝ) (he : e < 1) : ∃ x : ℝ, 0 < x ∧ lassoRisk e x < 1 := by
    by_contra! h
    have hd : HasDerivAt (lassoRisk e) (-4 * (1 - e) * lassoPhiDensity 0) 0 := by
      convert hRiskDeriv e 0 using 1
      ring
    have hn : -4 * (1 - e) * lassoPhiDensity 0 < 0 := by
      have hh := mul_pos (sub_pos.mpr he) hDensity0
      linarith only [hh]
    have hsl := hd.tendsto_slope_zero_right.eventually (eventually_lt_nhds hn)
    haveI := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
    have hevent : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        x ∈ Set.Ioi (0 : ℝ) ∧ x⁻¹ • (lassoRisk e (0 + x) - lassoRisk e 0) < 0 :=
      Filter.Eventually.and self_mem_nhdsWithin hsl
    obtain ⟨x, hx, hxsl⟩ := hevent.exists
    have hx0 : 0 < x := hx
    change x⁻¹ * (lassoRisk e (0 + x) - lassoRisk e 0) < 0 at hxsl
    rw [zero_add, hRisk0] at hxsl
    exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hx0.le) (sub_nonneg.mpr (h x hx0)))) hxsl
  have hRightRoot (e : ℝ) (he : 0 < e) (he' : e < 1) {a : ℝ}
      (ha : 0 ≤ a) (hbelow : lassoRisk e a < delta) :
      ∃ t : ℝ, 0 < t ∧ lassoRisk e t = delta ∧ ∀ s > t, delta < lassoRisk e s := by
    obtain ⟨B, hBa, _, hB⟩ := hRiskLarge e he he'.le a
    obtain ⟨t, ht, htr⟩ := intermediate_value_Icc hBa.le (hRiskCont e).continuousOn
      (show delta ∈ Set.Icc (lassoRisk e a) (lassoRisk e B) from ⟨hbelow.le, hB.le⟩)
    have hat : a < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact hbelow.ne htr)
    refine ⟨t, ha.trans_lt hat, htr, fun s hs => ?_⟩
    have hsl := (hRiskConv e he he').slope_strict_mono_adjacent (Set.mem_univ a)
      (Set.mem_univ s) hat hs
    rw [htr] at hsl
    have hp : 0 < (lassoRisk e s - delta) / (s - t) :=
      (div_pos (sub_pos.mpr hbelow) (sub_pos.mpr hat)).trans hsl
    exact sub_pos.mp ((lt_div_iff₀ (sub_pos.mpr hs)).mp hp |>.trans_le' (by simp))
  have hPhase (hd : delta < 1) : ∃ c : ℝ, 0 < c ∧
      0 < lassoEpsStar delta ∧ lassoEpsStar delta < 1 ∧
      lassoRisk (lassoEpsStar delta) c = delta ∧
      (∀ s : ℝ, 0 < s → s ≠ c → delta < lassoRisk (lassoEpsStar delta) s) ∧
      (1 - lassoEpsStar delta) * b c + lassoEpsStar delta = delta := by
    obtain ⟨A, hA0, hA⟩ := hRsmall
    have hEA : 0 < E A := div_pos (sub_pos.mpr hA) (hDpos A hA0)
    have hR0' : R 0 = 1 := hR0
    have hneigh := hRCont.continuousAt (x := 0)
    have hbound : ∀ᶠ x in nhds (0 : ℝ), delta < R x :=
      hneigh.eventually (eventually_gt_nhds (by rw [hR0']; exact hd))
    haveI := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
    have hevent : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        x ∈ Set.Ioi (0 : ℝ) ∧ delta < R x :=
      Filter.Eventually.and self_mem_nhdsWithin (hbound.filter_mono nhdsWithin_le_nhds)
    obtain ⟨a, ha0, ha⟩ := hevent.exists
    change 0 < a at ha0
    have haA : a < A := by
      by_contra! h
      have hle : R a ≤ R A := hRAnti.antitoneOn hA0.le (show 0 ≤ a from le_of_lt ha0) h
      exact (not_lt_of_ge hle) (hA.trans ha)
    obtain ⟨B, hB⟩ := hEsmall (E A) hEA
    let B' := max A B
    have hAm : A ∈ Set.Icc a B' := ⟨haA.le, le_max_left _ _⟩
    obtain ⟨c, hcm, hcmax⟩ := (ConditionallyCompleteLinearOrder.isCompact_Icc a B').exists_isMaxOn
      ⟨A, hAm⟩ (hECont.mono fun x hx => lt_of_lt_of_le ha0 hx.1)
    have hc0 : 0 < c := lt_of_lt_of_le ha0 hcm.1
    let e := E c
    have heA : E A ≤ e := hcmax hAm
    have he0 : 0 < e := hEA.trans_le heA
    have hroot : lassoRisk e c = delta := hEeq c hc0
    have he1 : e < 1 := by
      apply (hRiskMono c hc0).lt_iff_lt.mp
      rw [hroot, hRisk]
      dsimp [D]
      nlinarith [sq_nonneg c]
    have hmax (t : ℝ) (ht : 0 < t) : E t ≤ e := by
      by_cases hta : t < a
      · have hRt : delta < R t := ha.trans (hRAnti ht.le (show a ∈ Set.Ici (0 : ℝ) from ha0.le) hta)
        exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hRt.le) (hDpos t ht).le).trans he0.le
      by_cases htB : B' < t
      · exact (hB t ((le_max_right A B).trans htB.le)).le.trans heA
      exact hcmax (show t ∈ Set.Icc a B' from ⟨le_of_not_gt hta, le_of_not_gt htB⟩)
    have hmin (t : ℝ) (ht : 0 < t) : delta ≤ lassoRisk e t := by
      rw [← hEeq t ht]
      exact (hRiskMono t ht).monotone (hmax t ht)
    have hstrict (t : ℝ) (ht : 0 < t) (hne : t ≠ c) : delta < lassoRisk e t := by
      by_contra! hh
      have hcv := (hRiskConv e he0 he1).2 (Set.mem_univ t) (Set.mem_univ c) hne
        (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num)
        (by norm_num)
      simp only [smul_eq_mul, hroot] at hcv
      have hle := hmin (1 / 2 * t + 1 / 2 * c) (by positivity)
      linarith
    have hunique : {f : ℝ | 0 < f ∧ f < 1 ∧ (∃! t : ℝ, 0 < t ∧ lassoRisk f t = delta)} = {e} := by
      ext f
      constructor
      · rintro ⟨hf0, hf1, t, htr, huniq⟩
        change f = e
        rcases lt_trichotomy f e with hfe | hfe | hef
        · have hfc : lassoRisk f c < delta := by rw [← hroot]; exact hRiskMono c hc0 hfe
          have hzero : delta < lassoRisk f 0 := by rw [hRisk0]; exact hd
          obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc' hc0.le (hRiskCont f).continuousOn
            (show delta ∈ Set.Icc (lassoRisk f c) (lassoRisk f 0) from ⟨hfc.le, hzero.le⟩)
          have hx0 : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; exact hzero.ne hxr.symm)
          obtain ⟨B, hBc, _, hBl⟩ := hRiskLarge f hf0 hf1.le c
          obtain ⟨y, hy, hyr⟩ := intermediate_value_Icc hBc.le (hRiskCont f).continuousOn
            (show delta ∈ Set.Icc (lassoRisk f c) (lassoRisk f B) from ⟨hfc.le, hBl.le⟩)
          have hcy : c < y := lt_of_le_of_ne hy.1 (by rintro rfl; exact hfc.ne hyr)
          have hxy : x = y := (huniq x ⟨hx0, hxr⟩).trans (huniq y ⟨hc0.trans hcy, hyr⟩).symm
          exact (hx.2.trans_lt hcy).ne hxy |>.elim
        · exact hfe
        · exact ((hmin t htr.1).trans_lt (hRiskMono t htr.1 hef)).ne htr.2.symm |>.elim
      · intro hf
        have hf' : f = e := hf
        subst f
        exact ⟨he0, he1, c, ⟨hc0, hroot⟩, fun t ht => by
          by_contra hne
          exact (hstrict t ht.1 hne).ne ht.2.symm⟩
    have heStar : lassoEpsStar delta = e := by
      unfold lassoEpsStar
      rw [hunique]
      simp
    have hlocal : IsLocalMin (lassoRisk e) c :=
      (show IsMinOn (lassoRisk e) (Set.Ioi 0) c from fun t ht => hroot ▸ hmin t ht).isLocalMin
        (Ioi_mem_nhds hc0)
    have hder := hlocal.hasDerivAt_eq_zero (hRiskDeriv e c)
    have hRform : R c = (1 + c ^ 2) * b c - 2 * c * lassoPhiDensity c := by
      unfold R b lassoH
      ring
    rw [hRisk] at hroot
    dsimp [D] at hroot
    rw [hRform] at hroot
    have htangent : (1 - e) * b c + e = delta := by
      linear_combination hroot - c / 2 * hder
    rw [heStar]
    exact ⟨c, hc0, he0, he1, hEeq c hc0, hstrict, htangent⟩
  have hEndpoint : ∃ a : ℝ, 0 < a ∧ 0 < E a ∧ E a ≤ eps ∧
      (∀ t > a, delta < lassoRisk (E a) t) ∧ p a = lassoUStar delta eps := by
    have huntrunc (hu : lassoUStar delta eps = 1) {x : ℝ}
        (hx : 0 ≤ x) (hr : lassoRisk eps x < delta) :
        ∃ a : ℝ, 0 < a ∧ 0 < E a ∧ E a ≤ eps ∧
          (∀ t > a, delta < lassoRisk (E a) t) ∧ p a = lassoUStar delta eps := by
      obtain ⟨a, ha, hroot, hright⟩ := hRightRoot eps hEpsPos hEpsLt hx hr
      have heq : E a = eps := (hRiskMono a ha).injective ((hEeq a ha).trans hroot.symm)
      refine ⟨a, ha, heq ▸ hEpsPos, heq.le, by simpa only [heq] using hright, ?_⟩
      change b a + (1 - b a) * (E a / eps) = lassoUStar delta eps
      rw [hu, heq, div_self hEpsPos.ne']
      ring
    by_cases hd : delta < 1
    · obtain ⟨c, hc, he0, he1, hroot, hstrict, htangent⟩ := hPhase hd
      by_cases he : eps < lassoEpsStar delta
      · have hu : lassoUStar delta eps = 1 := by simp [lassoUStar, not_lt_of_gt he]
        apply huntrunc hu hc.le
        rw [← hroot]
        exact hRiskMono c hc he
      · have heq : E c = lassoEpsStar delta := (hRiskMono c hc).injective ((hEeq c hc).trans hroot.symm)
        refine ⟨c, hc, heq ▸ he0, heq.trans_le (le_of_not_gt he), ?_, ?_⟩
        · intro t ht
          rw [heq]
          exact hstrict t (hc.trans ht) ht.ne'
        change b c + (1 - b c) * (E c / eps) = lassoUStar delta eps
        rw [heq]
        by_cases hcut : lassoEpsStar delta < eps
        · simp only [lassoUStar, if_pos (And.intro hd hcut)]
          have hne : 1 - lassoEpsStar delta ≠ 0 := (sub_pos.mpr he1).ne'
          field_simp [hEpsPos.ne', hne]
          linear_combination (eps - lassoEpsStar delta) * htangent
        · have heq' : lassoEpsStar delta = eps := le_antisymm (le_of_not_gt he) (le_of_not_gt hcut)
          simp [lassoUStar, hcut, heq', hEpsPos.ne']
    · obtain ⟨x, hx, hr⟩ := hRiskBelowOne eps hEpsLt
      exact huntrunc (by simp [lassoUStar, hd]) hx.le (hr.trans_le (le_of_not_gt hd))
  have hRootIff (v t : ℝ) (ht : 0 < t) : lassoBoundaryRoot delta eps v t ↔ p t = v := by
    have hDform : D t = (1 + t ^ 2) * (1 - b t) + 2 * t * lassoPhiDensity t := by
      unfold D R b lassoH
      ring
    have hdiff : lassoRisk eps t - delta = (eps - E t) * D t := by
      rw [← hEeq t ht, hRisk, hRisk]
      ring
    have hden : 1 - b t ≠ 0 := (sub_pos.mpr (hbLt t ht)).ne'
    unfold lassoBoundaryRoot
    rw [and_iff_right ht]
    change (lassoRisk eps t - delta) / (eps * ((1 + t ^ 2) * (1 - b t) +
      2 * t * lassoPhiDensity t)) = (1 - v) / (1 - b t) ↔ p t = v
    rw [← hDform, hdiff]
    have hcancel : ((eps - E t) * D t) / (eps * D t) = (eps - E t) / eps := by
      field_simp [hEpsPos.ne', (hDpos t ht).ne']
    rw [hcancel, div_eq_div_iff hEpsPos.ne' hden]
    have hpform : p t = (b t * eps + (1 - b t) * E t) / eps := by
      dsimp [p]
      field_simp [hEpsPos.ne']
    rw [hpform, div_eq_iff hEpsPos.ne']
    constructor <;> intro h <;> linear_combination -h
  have hbranch : ∃ T : ℝ → ℝ, ContinuousOn T I ∧
      ∀ v ∈ I, lassoBoundaryRoot delta eps v (T v) ∧
        ∀ s : ℝ, lassoBoundaryRoot delta eps v s → s ≤ T v := by
    classical
    obtain ⟨a, ha, hEa, hEae, hright, hpa⟩ := hEndpoint
    have hRbelow : R a < delta := by
      have hh := hEeq a ha
      rw [hRisk] at hh
      linarith [mul_pos hEa (hDpos a ha)]
    have hEpos (t : ℝ) (ht : a ≤ t) : 0 < E t := by
      have ht0 := ha.trans_le ht
      have hle : R t ≤ R a := hRAnti.antitoneOn ha.le ht0.le ht
      exact div_pos (sub_pos.mpr (hle.trans_lt hRbelow)) (hDpos t ht0)
    have hEbound (t : ℝ) (ht : a < t) : E t < E a := by
      have ht0 := ha.trans ht
      apply (hRiskMono t ht0).lt_iff_lt.mp
      rw [hEeq t ht0]
      exact hright t ht
    have hEle (t : ℝ) (ht : a ≤ t) : E t ≤ eps := by
      rcases ht.eq_or_lt with rfl | h
      · exact hEae
      · exact (hEbound t h).le.trans hEae
    have hEanti : StrictAntiOn E (Set.Ici a) := by
      intro x hx y hy hxy
      have hax : a ≤ x := hx
      have hay : a ≤ y := hy
      have hx0 := ha.trans_le hax
      have hy0 := ha.trans_le hay
      rcases hax.eq_or_lt with rfl | hax'
      · exact hEbound y hxy
      have hbelow : lassoRisk (E x) a < delta := by
        rw [← hEeq a ha]
        exact hRiskMono a ha (hEbound x hax')
      have hsl := (hRiskConv (E x) (hEpos x hax) ((hEle x hax).trans_lt hEpsLt)).slope_strict_mono_adjacent
        (Set.mem_univ a) (Set.mem_univ y) hax' hxy
      rw [hEeq x hx0] at hsl
      have hp : 0 < (lassoRisk (E x) y - delta) / (y - x) :=
        (div_pos (sub_pos.mpr hbelow) (sub_pos.mpr hax')).trans hsl
      have hgt : delta < lassoRisk (E x) y := by
        have hh := (lt_div_iff₀ (sub_pos.mpr hxy)).mp hp
        simpa using hh
      exact (hRiskMono y hy0).lt_iff_lt.mp (by rwa [hEeq y hy0])
    have hpAnti : StrictAntiOn p (Set.Ici a) := by
      intro x hx y hy hxy
      change b y + (1 - b y) * (E y / eps) < b x + (1 - b x) * (E x / eps)
      have hx0 := ha.trans_le (show a ≤ x from hx)
      have hy0 := ha.trans_le (show a ≤ y from hy)
      have hexy := (div_lt_div_iff_of_pos_right hEpsPos).2 (hEanti hx hy hxy)
      have hh := mul_lt_mul_of_pos_left hexy (sub_pos.mpr (hbLt y hy0))
      have hbxy := hbAnti hxy
      have he1 : E x / eps ≤ 1 := (div_le_iff₀ hEpsPos).2 (by simpa using hEle x hx)
      have hmul := mul_nonneg (sub_nonneg.mpr hbxy.le) (sub_nonneg.mpr he1)
      linarith only [hh, hmul]
    have hex (v : ℝ) (hv : v ∈ I) : ∃ t : ℝ, a < t ∧ p t = v := by
      have hv0 : 0 < v := hv.1
      have hva : v < p a := hpa ▸ hv.2
      obtain ⟨B, hB⟩ := hEsmall (eps * (v / 2)) (by positivity)
      obtain ⟨C, hC⟩ := Filter.eventually_atTop.mp (hbLim.eventually
        (eventually_lt_nhds (show (0 : ℝ) < v / 2 by positivity)))
      let d := max (max B C) (a + 1)
      have hdB : B ≤ d := (le_max_left B C).trans (le_max_left _ _)
      have hdC : C ≤ d := (le_max_right B C).trans (le_max_left _ _)
      have had : a < d := (show a < a + 1 by linarith).trans_le (le_max_right _ _)
      have hbd : b d < v / 2 := hC d hdC
      have hed : E d / eps < v / 2 := (div_lt_iff₀ hEpsPos).2 (by simpa [mul_comm] using hB d hdB)
      have hdpos : 0 ≤ E d / eps := (div_pos (hEpos d had.le) hEpsPos).le
      have hpd : p d < v := by
        change b d + (1 - b d) * (E d / eps) < v
        linarith only [hbd, hed, mul_nonneg (hbNonneg d) hdpos]
      obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' had.le
        (hpCont.mono fun x hx => ha.trans_le hx.1)
        (show v ∈ Set.Icc (p d) (p a) from ⟨hpd.le, hva.le⟩)
      exact ⟨t, lt_of_le_of_ne ht.1 (by rintro rfl; exact hva.ne heq.symm), heq⟩
    let T : ℝ → ℝ := fun v => if hv : v ∈ I then (hex v hv).choose else a
    have hTprop (v : ℝ) (hv : v ∈ I) : a < T v ∧ p (T v) = v := by
      simpa only [T, dif_pos hv] using (hex v hv).choose_spec
    refine ⟨T, ?_, ?_⟩
    · intro v hv
      change Filter.Tendsto T (nhdsWithin v I) (nhds (T v))
      have hmem : ∀ᶠ w in nhdsWithin v I, w ∈ I := self_mem_nhdsWithin
      have hTa := (hTprop v hv).1
      have hTv := (hTprop v hv).2
      apply tendsto_order.2
      constructor
      · intro l hl
        by_cases hla : l ≤ a
        · exact hmem.mono fun w hw => hla.trans_lt (hTprop w hw).1
        have hal : a ≤ l := le_of_not_ge hla
        have hvl : v < p l := by rw [← hTv]; exact hpAnti hal hTa.le hl
        filter_upwards [hmem, eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hvl)] with w hw hwl
        exact (hpAnti.lt_iff_lt (hTprop w hw).1.le hal).mp (by rwa [(hTprop w hw).2])
      · intro r hr
        have har : a ≤ r := (hTa.trans hr).le
        have hrv : p r < v := by rw [← hTv]; exact hpAnti hTa.le har hr
        filter_upwards [hmem, eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hrv)] with w hw hrw
        exact (hpAnti.lt_iff_lt har (hTprop w hw).1.le).mp (by rwa [(hTprop w hw).2])
    · intro v hv
      obtain ⟨hTa, hTv⟩ := hTprop v hv
      have hT0 := ha.trans hTa
      refine ⟨(hRootIff v (T v) hT0).2 hTv, ?_⟩
      intro s hs
      by_contra! hTs
      have hps : p s = v := (hRootIff v s (hT0.trans hTs)).1 hs
      have hh := hpAnti hTa.le (hTa.trans hTs).le hTs
      rw [hTv, hps] at hh
      exact (lt_irrefl v) hh
  obtain ⟨T, hTcont, hT⟩ := hbranch
  have hratio (v : ℝ) (hv : v ∈ I) :
      lassoQStar delta eps v = lassoFDInfinity eps (T v) /
        (lassoFDInfinity eps (T v) + eps * v) := by
    have hvpos : 0 < v := hv.1
    have hgreat : IsGreatest {s : EReal | (v = 0 ∧ s = ⊤) ∨
        (∃ t : ℝ, lassoBoundaryRoot delta eps v t ∧ s = (t : EReal))} (T v : EReal) := by
      constructor
      · exact Or.inr ⟨T v, (hT v hv).1, rfl⟩
      · intro s hs
        rcases hs with ⟨hzero, _⟩ | ⟨t, ht, rfl⟩
        · exact (hvpos.ne' hzero).elim
        · exact_mod_cast (hT v hv).2 t ht
    have hstar : lassoTStar delta eps v = (T v : EReal) := hgreat.csSup_eq
    unfold lassoQStar lassoFDInfinity
    simp [hstar]
  refine ⟨?_, ?_⟩
  · have hfd : ContinuousOn (fun v => (1 - eps) * b (T v)) I :=
      continuousOn_const.mul (hbCont.comp_continuousOn hTcont)
    have hden (v : ℝ) (hv : v ∈ I) : (1 - eps) * b (T v) + eps * v ≠ 0 := by
      exact ne_of_gt (add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hEpsLt.le) (hbNonneg _)) (mul_pos hEpsPos hv.1))
    have hc := hfd.div (hfd.add (continuousOn_const.mul continuousOn_id)) hden
    apply hc.congr
    intro v hv
    rw [hratio v hv]
    change lassoFDInfinity eps (T v) / (lassoFDInfinity eps (T v) + eps * v) =
      ((1 - eps) * b (T v)) / ((1 - eps) * b (T v) + eps * v)
    have heq : lassoFDInfinity eps (T v) = (1 - eps) * b (T v) := by
      unfold lassoFDInfinity b
      ring
    rw [heq]
  · intro v hv
    exact ⟨T v, (hT v hv).1, (hT v hv).2, hratio v hv⟩
  /- @proof-region region.target-node.session.85a55b4d6acfe252 end -/

end

end Statlib.Imported

