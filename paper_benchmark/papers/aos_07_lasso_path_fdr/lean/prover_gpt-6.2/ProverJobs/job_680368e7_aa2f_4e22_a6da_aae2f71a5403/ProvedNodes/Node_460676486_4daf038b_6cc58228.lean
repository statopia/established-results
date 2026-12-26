import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_4132721878_9f500c0b_ce135a63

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
theorem closed_boundary_branch_4daf038b : ∀ (delta eps : ℝ) (hDelta : 0 < delta)
    (hEpsPos : 0 < eps) (hEpsLt : eps < 1),
    let uStar := lassoUStar delta eps
    let powerDomain := lassoBoundaryDomain delta eps
    let qStar := lassoQStar delta eps
    0 < uStar ∧ ContinuousOn qStar powerDomain ∧ qStar 0 = 0 ∧
      (delta < 1 ∧ lassoEpsStar delta < eps →
        ∃ f : ℝ, 0 ≤ f ∧ f + eps * uStar = delta ∧
          qStar uStar = f / (f + eps * uStar)) := by
  /- @proof-region region.target-node.session.e5b78da5418d8cfd begin -/
  intro delta eps hDelta hEpsPos hEpsLt
  dsimp only
  have hTzero : lassoTStar delta eps 0 = ⊤ := by
    apply top_unique
    unfold lassoTStar
    exact le_sSup (Or.inl ⟨rfl, rfl⟩)
  have hQzero : lassoQStar delta eps 0 = 0 := by
    simp [lassoQStar, hTzero]
  let P : ℝ → ℝ := fun t => 2 * lassoPhi (-t)
  let B : ℝ → ℝ := fun t => 2 * lassoPhiDensity t
  have hGauss : P 0 = 1 ∧
      (∀ t, 0 < P t ∧ 0 < B t ∧ HasDerivAt P (-(B t)) t ∧
        HasDerivAt B (-t * B t) t) ∧
      (∀ t, 0 < t → t * P t < B t) ∧
      Tendsto B atTop (𝓝 0) ∧ Tendsto (fun t => t * B t) atTop (𝓝 0) ∧
      Tendsto (fun t => t ^ 2 * P t) atTop (𝓝 0) := lasso_normal_tail_calculus_9f500c0b
  rcases hGauss with ⟨hPzero, hGaussian, hMills, hBlim, htBlim, httPlim⟩
  have hPpos (t : ℝ) : 0 < P t := (hGaussian t).1
  have hBpos (t : ℝ) : 0 < B t := (hGaussian t).2.1
  have hPd (t : ℝ) : HasDerivAt P (-B t) t := (hGaussian t).2.2.1
  have hBd (t : ℝ) : HasDerivAt B (-t * B t) t := (hGaussian t).2.2.2
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hPd t).continuousAt
  have hBc : Continuous B := continuous_iff_continuousAt.mpr fun t => (hBd t).continuousAt
  have hPanti : StrictAnti P := by
    intro x y hxy
    apply strictAntiOn_of_deriv_neg (convex_univ : Convex ℝ (Set.univ : Set ℝ)) hPc.continuousOn
      (fun t _ => by rw [(hPd t).deriv]; exact neg_neg_of_pos (hBpos t))
      (Set.mem_univ x) (Set.mem_univ y) hxy
  have hPone {t : ℝ} (ht : 0 < t) : P t < 1 := hPzero ▸ hPanti ht
  let A : ℝ → ℝ := fun t => 1 + t ^ 2
  let N : ℝ → ℝ := fun t => 1 - P t
  let R : ℝ → ℝ := fun t => A t * P t - t * B t
  let G : ℝ → ℝ := fun t => A t * N t + t * B t
  let rho : ℝ → ℝ := fun t => (delta - R t) / G t
  let w : ℝ → ℝ := fun t => P t + N t * rho t / eps
  let L : ℝ → ℝ := fun t => delta * t * N t - (1 - delta) * B t
  have hNpos {t : ℝ} (ht : 0 < t) : 0 < N t := sub_pos.mpr (hPone ht)
  have hGpos {t : ℝ} (ht : 0 < t) : 0 < G t := by
    have hN := hNpos ht
    have hB := hBpos t
    dsimp only [G, A]
    positivity
  have hRisk (e t : ℝ) : lassoRisk e t = R t + e * G t := by
    simp only [lassoRisk, R, G, A, N, P, B]
    ring
  have hRhoRisk {t : ℝ} (ht : 0 < t) : lassoRisk (rho t) t = delta := by
    rw [hRisk]
    dsimp only [rho]
    rw [div_mul_cancel₀ _ (ne_of_gt (hGpos ht))]
    ring
  have hRoot {t : ℝ} (ht : 0 < t) (u : ℝ) :
      lassoBoundaryRoot delta eps u t ↔ u = w t := by
    have hden : (1 + t ^ 2) * (1 - 2 * lassoPhi (-t)) + 2 * t * lassoPhiDensity t = G t := by
      dsimp only [G, A, N, P, B]
      ring
    unfold lassoBoundaryRoot
    rw [hden]
    change (0 < t ∧ (lassoRisk eps t - delta) / (eps * G t) = (1 - u) / N t) ↔ u = w t
    rw [and_iff_right ht, hRisk, div_eq_div_iff (ne_of_gt (mul_pos hEpsPos (hGpos ht)))
      (ne_of_gt (hNpos ht))]
    dsimp only [w, rho]
    constructor <;> intro h
    · field_simp [ne_of_gt hEpsPos, ne_of_gt (hGpos ht)]
      nlinarith only [h]
    · field_simp [ne_of_gt hEpsPos, ne_of_gt (hGpos ht)] at h
      nlinarith only [h]
  have hNd (t : ℝ) : HasDerivAt N (B t) t := by
    simpa [N] using (hPd t).const_sub (1 : ℝ)
  have hAd (t : ℝ) : HasDerivAt A (2 * t) t := by
    simpa [A] using ((hasDerivAt_id t).fun_pow 2).const_add (1 : ℝ)
  have hRd (t : ℝ) : HasDerivAt R (2 * (t * P t - B t)) t := by
    convert ((hAd t).mul (hPd t)).sub ((hasDerivAt_id t).mul (hBd t)) using 1
    dsimp only [A, id]
    ring
  have hGd (t : ℝ) : HasDerivAt G (2 * (t * N t + B t)) t := by
    convert ((hAd t).mul (hNd t)).add ((hasDerivAt_id t).mul (hBd t)) using 1
    dsimp only [A, id]
    ring
  have hRhod {t : ℝ} (ht : 0 < t) : HasDerivAt rho (-2 * L t / G t ^ 2) t := by
    convert ((hRd t).const_sub delta).div (hGd t) (ne_of_gt (hGpos ht)) using 1
    congr 1
    dsimp only [L, G, R, A, N]
    ring
  have hLd (t : ℝ) : HasDerivAt L (delta * N t + t * B t) t := by
    convert (((hasDerivAt_id t).mul (hNd t)).const_mul delta).sub
      ((hBd t).const_mul (1 - delta)) using 1
    · funext x
      change delta * x * N x - (1 - delta) * B x = delta * (x * N x) - (1 - delta) * B x
      ring
    · dsimp only [id]
      ring
  have hLc : Continuous L := continuous_iff_continuousAt.mpr fun t => (hLd t).continuousAt
  have hLmono : StrictMonoOn L (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hLc.continuousOn
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hLd t).deriv]
    exact add_pos (mul_pos hDelta (hNpos ht)) (mul_pos ht (hBpos t))
  have hLzero : L 0 = (delta - 1) * B 0 := by dsimp only [L]; ring
  have hRiskd (e t : ℝ) : HasDerivAt (lassoRisk e)
      (2 * (t * P t - B t) + e * (2 * (t * N t + B t))) t := by
    convert (hRd t).add ((hGd t).const_mul e) using 1
    funext x
    exact hRisk e x
  have hRiskc (e : ℝ) : Continuous (lassoRisk e) :=
    continuous_iff_continuousAt.mpr fun t => (hRiskd e t).continuousAt
  have hRiskzero (e : ℝ) : lassoRisk e 0 = 1 := by
    rw [hRisk]
    simp [R, A, G, N, hPzero]
  have hRiski (e t : ℝ) : HasDerivAt
      (fun t => 2 * (t * P t - B t) + e * (2 * (t * N t + B t)))
      (2 * ((1-e)*P t + e)) t := by
    have h1 := (((hasDerivAt_id t).mul (hPd t)).sub (hBd t)).const_mul (2 : ℝ)
    have h2 := (((hasDerivAt_id t).mul (hNd t)).add (hBd t)).const_mul (2 : ℝ)
    convert h1.add (h2.const_mul e) using 1
    dsimp only [id, N]
    ring
  have hRiskStrict (e : ℝ) (he : 0 < e) (he' : e < 1) :
      StrictMono fun t => 2 * (t * P t - B t) + e * (2 * (t * N t + B t)) := by
    intro s t hst
    apply strictMonoOn_of_deriv_pos (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (continuous_iff_continuousAt.mpr (fun t => (hRiski e t).continuousAt)).continuousOn
      (fun t _ => by
        rw [(hRiski e t).deriv]
        exact mul_pos (by norm_num) (add_pos (mul_pos (sub_pos.mpr he') (hPpos t)) he))
      (Set.mem_univ s) (Set.mem_univ t) hst
  have hInv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hInv2 : Tendsto (fun t : ℝ => t⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hInv.pow 2
  have hPlim : Tendsto P atTop (𝓝 0) := by
    have h := httPlim.mul hInv2
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [ne_of_gt ht]
  have hNlim : Tendsto N atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hPlim
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have h := (hPlim.add httPlim).sub htBlim
    simp only [add_zero, sub_zero] at h
    apply h.congr'
    exact Eventually.of_forall (fun t => by dsimp only [R, A]; ring)
  let Gs : ℝ → ℝ := fun t => (1 + t⁻¹ ^ 2) * N t + t⁻¹ * B t
  have hGs {t : ℝ} (ht : 0 < t) : Gs t = G t / t ^ 2 := by
    dsimp only [Gs, G, A]
    field_simp [ne_of_gt ht]
    <;> ring
  have hGslim : Tendsto Gs atTop (𝓝 1) := by
    simpa only [add_zero, mul_one, zero_mul] using
      ((tendsto_const_nhds.add hInv2).mul hNlim).add (hInv.mul hBlim)
  have hRhoslim : Tendsto (fun t => t ^ 2 * rho t) atTop (𝓝 delta) := by
    have hnum : Tendsto (fun t => delta - R t) atTop (𝓝 delta) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hRlim
    have h := hnum.div hGslim one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change (delta - R t) / Gs t = t ^ 2 * rho t
    rw [hGs ht]
    dsimp only [rho]
    field_simp [ne_of_gt ht, ne_of_gt (hGpos ht)] <;> ring
  have hRholim : Tendsto rho atTop (𝓝 0) := by
    have h := hRhoslim.mul hInv2
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [ne_of_gt ht]
  have hWslim : Tendsto (fun t => t ^ 2 * w t) atTop (𝓝 (delta / eps)) := by
    have he : Tendsto (fun _ : ℝ => eps) atTop (𝓝 eps) := tendsto_const_nhds
    have h := httPlim.add ((hNlim.mul hRhoslim).div he (ne_of_gt hEpsPos))
    simp only [one_mul, zero_add] at h
    apply h.congr'
    exact Eventually.of_forall (fun t => by
      change t ^ 2 * P t + N t * (t ^ 2 * rho t) / eps = t ^ 2 * w t
      dsimp only [w]
      ring)
  have hWlim : Tendsto w atTop (𝓝 0) := by
    have he : Tendsto (fun _ : ℝ => eps) atTop (𝓝 eps) := tendsto_const_nhds
    simpa only [w, mul_zero, zero_div, add_zero] using
      hPlim.add ((hNlim.mul hRholim).div he (ne_of_gt hEpsPos))
  have hRanti : StrictAntiOn R (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (continuous_iff_continuousAt.mpr (fun t => (hRd t).continuousAt)).continuousOn
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hRd t).deriv]
    exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (hMills t ht))
  have hRnonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ R t := by
    apply le_of_tendsto hRlim
    filter_upwards [eventually_gt_atTop t] with s hts
    exact (hRanti ht (ht.trans hts.le) hts).le
  have hRiskLarge (e : ℝ) (he : 0 < e) (he' : e < 1) (x : ℝ) :
      ∃ y, x < y ∧ delta < lassoRisk e y := by
    let y := max (x + 1) (max 1 ((delta + 1) / e))
    have hxy : x < y := (lt_add_of_pos_right x zero_lt_one).trans_le (le_max_left _ _)
    have hy1 : 1 ≤ y := (le_max_left _ _).trans (le_max_right _ _)
    have hye : (delta + 1) / e ≤ y := (le_max_right _ _).trans (le_max_right _ _)
    have hy0 : 0 ≤ y := zero_le_one.trans hy1
    have h1 : delta + 1 ≤ y * e := (div_le_iff₀ he).mp hye
    have h2 : y ≤ y ^ 2 := by nlinarith only [mul_nonneg hy0 (sub_nonneg.mpr hy1)]
    have h3 := mul_le_mul_of_nonneg_left h2 he.le
    have h4 := mul_nonneg (sub_nonneg.mpr he'.le) (hRnonneg hy0)
    refine ⟨y, hxy, ?_⟩
    have h5 : lassoRisk e y = (1 - e) * R y + e * (1 + y ^ 2) := by
      rw [hRisk]
      dsimp only [R, G, A, N]
      ring
    rw [h5]
    nlinarith only [he, h1, h3, h4]
  have hRiskCross (e : ℝ) (he : 0 < e) (he' : e < 1) {x : ℝ}
      (hx : lassoRisk e x ≤ delta) : ∃ y, x ≤ y ∧ lassoRisk e y = delta := by
    obtain ⟨y, hxy, hy⟩ := hRiskLarge e he he' x
    obtain ⟨z, hz, hzeq⟩ := intermediate_value_Icc hxy.le (hRiskc e).continuousOn ⟨hx, hy.le⟩
    exact ⟨z, hz.1, hzeq⟩
  have hLlarge : ∃ t > (0 : ℝ), 0 < L t := by
    have hc : Tendsto (fun _ : ℝ => delta) atTop (𝓝 delta) := tendsto_const_nhds
    have hd : Tendsto (fun _ : ℝ => 1 - delta) atTop (𝓝 (1 - delta)) := tendsto_const_nhds
    have h := (hc.mul hNlim).sub (hd.mul (hBlim.mul hInv))
    simp only [mul_one, mul_zero, sub_zero] at h
    have hpos : ∀ᶠ t in atTop, (0 : ℝ) < delta * N t - (1 - delta) * (B t * t⁻¹) :=
      h.eventually_const_lt hDelta
    obtain ⟨t, ht, hpt⟩ := ((eventually_gt_atTop (0 : ℝ)).and hpos).exists
    refine ⟨t, ht, ?_⟩
    have heq : L t = (delta * N t - (1 - delta) * (B t * t⁻¹)) * t := by
      dsimp only [L]
      field_simp [ne_of_gt ht] <;> ring
    rw [heq]
    exact mul_pos hpt ht
  have hAexists (hd : delta < 1) : ∃ a > (0 : ℝ), L a = 0 := by
    obtain ⟨y, hy, hLy⟩ := hLlarge
    have h0 : L 0 < 0 := by rw [hLzero]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hd) (hBpos 0)
    obtain ⟨a, ha, hae⟩ := intermediate_value_Icc hy.le hLc.continuousOn ⟨h0.le, hLy.le⟩
    exact ⟨a, lt_of_le_of_ne ha.1 (by rintro rfl; linarith only [h0, hae]), hae⟩
  have hMix {t : ℝ} (ht : 0 < t) : delta - (P t + N t * rho t) = t * L t / G t := by
    dsimp only [rho]
    field_simp [ne_of_gt (hGpos ht)]
    dsimp only [R, G, A, N, L]
    ring
  have hRiskDerivRho {t : ℝ} (ht : 0 < t) :
      2 * (t * P t - B t) + rho t * (2 * (t * N t + B t)) = 2 * L t / G t := by
    dsimp only [rho]
    field_simp [ne_of_gt (hGpos ht)]
    dsimp only [R, G, A, N, L]
    ring
  have hPhase {a : ℝ} (ha : 0 < a) (hLa : L a = 0) (hd : delta < 1) :
      lassoEpsStar delta = rho a ∧ 0 < rho a ∧ rho a < 1 ∧ P a + N a * rho a = delta := by
    have hmix : P a + N a * rho a = delta := by
      have h := hMix ha
      rw [hLa, mul_zero, zero_div, sub_eq_zero] at h
      exact h.symm
    have hPdelta : P a < delta := by
      have heq : (delta - P a) * (a * N a + B a) = N a * (B a - a * P a) := by
        have hh : delta * a * N a - (1 - delta) * B a = 0 := hLa
        linear_combination hh + B a * (by rfl : N a = 1 - P a)
      have hp := mul_pos (hNpos ha) (sub_pos.mpr (hMills a ha))
      rw [← heq] at hp
      exact sub_pos.mp (pos_of_mul_pos_left hp (by have := hNpos ha; have := hBpos a; positivity))
    have hr0 : 0 < rho a := by
      have hp : 0 < N a * rho a := by linarith only [hPdelta, hmix]
      exact pos_of_mul_pos_right hp (hNpos ha).le
    have hr1 : rho a < 1 := by
      have hp : 0 < N a * (1 - rho a) := by
        have hn : N a = 1 - P a := rfl
        nlinarith only [hd, hmix, hn]
      exact sub_pos.mp (pos_of_mul_pos_right hp (hNpos ha).le)
    have hd0 : 2 * (a * P a - B a) + rho a * (2 * (a * N a + B a)) = 0 := by
      rw [hRiskDerivRho ha, hLa, mul_zero, zero_div]
    have hmin (t : ℝ) (ht : t ≠ a) : delta < lassoRisk (rho a) t := by
      rcases lt_or_gt_of_ne ht with hta | hat
      · have hanti : StrictAntiOn (lassoRisk (rho a)) (Set.Iic a) := by
          apply strictAntiOn_of_deriv_neg (convex_Iic _) (hRiskc _).continuousOn
          intro x hx
          rw [interior_Iic, Set.mem_Iio] at hx
          rw [(hRiskd _ x).deriv]
          exact (hRiskStrict _ hr0 hr1 hx).trans_eq hd0
        exact (hRhoRisk ha) ▸ hanti hta.le (show a ∈ Set.Iic a by change a ≤ a; rfl) hta
      · have hmono : StrictMonoOn (lassoRisk (rho a)) (Set.Ici a) := by
          apply strictMonoOn_of_deriv_pos (convex_Ici _) (hRiskc _).continuousOn
          intro x hx
          rw [interior_Ici, Set.mem_Ioi] at hx
          rw [(hRiskd _ x).deriv]
          exact hd0 ▸ hRiskStrict _ hr0 hr1 hx
        exact (hRhoRisk ha) ▸ hmono (show a ∈ Set.Ici a by change a ≤ a; rfl) hat.le hat
    have hset : {e : ℝ | 0 < e ∧ e < 1 ∧ (∃! t : ℝ, 0 < t ∧ lassoRisk e t = delta)} = {rho a} := by
      ext e
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨he0, he1, t, ⟨ht, hte⟩, htUnique⟩
        rcases lt_trichotomy e (rho a) with hel | he | heg
        · have hlow : lassoRisk e a < delta := by
            rw [← hRhoRisk ha, hRisk e, hRisk (rho a)]
            exact add_lt_add_right (mul_lt_mul_of_pos_right hel (hGpos ha)) _
          have h0 : delta < lassoRisk e 0 := hRiskzero e ▸ hd
          obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc' ha.le (hRiskc e).continuousOn ⟨hlow.le, h0.le⟩
          have hxpos : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith only [h0, hxe])
          have hxa : x < a := lt_of_le_of_ne hx.2 (by rintro rfl; linarith only [hlow, hxe])
          obtain ⟨y, hay, hye⟩ := hRiskCross e he0 he1 hlow.le
          have hxt := htUnique x ⟨hxpos, hxe⟩
          have hyt := htUnique y ⟨ha.trans_le hay, hye⟩
          exact False.elim ((hxa.trans_le hay).ne (hxt.trans hyt.symm))
        · exact he
        · have hlt : lassoRisk (rho a) t < lassoRisk e t := by
            rw [hRisk (rho a), hRisk e]
            exact add_lt_add_right (mul_lt_mul_of_pos_right heg (hGpos ht)) _
          have hge : delta ≤ lassoRisk (rho a) t := by
            by_cases h : t = a
            · subst t; exact (hRhoRisk ha).ge
            · exact (hmin t h).le
          exact False.elim ((hge.trans_lt hlt).ne hte.symm)
      · rintro rfl
        exact ⟨hr0, hr1, a, ⟨ha, hRhoRisk ha⟩, fun t ht => by
          by_contra h
          exact (hmin t h).ne ht.2.symm⟩
    exact ⟨by unfold lassoEpsStar; rw [hset, csSup_singleton], hr0, hr1, hmix⟩
  let U := lassoUStar delta eps
  let Trunc := delta < 1 ∧ lassoEpsStar delta < eps
  have hStart : ∃ b : ℝ, 0 < b ∧ 0 ≤ L b ∧ rho b ≤ eps ∧ w b = U ∧
      (Trunc → P b + N b * rho b = delta) := by
    have hFull (hnot : ¬Trunc) {b : ℝ} (hb : 0 < b) (hLb : 0 ≤ L b)
        (hr : lassoRisk eps b = delta) :
        0 < b ∧ 0 ≤ L b ∧ rho b ≤ eps ∧ w b = U ∧ (Trunc → P b + N b * rho b = delta) := by
      have hre : rho b = eps := by
        dsimp only [rho]
        apply (div_eq_iff (ne_of_gt (hGpos hb))).mpr
        rw [hRisk] at hr
        linarith only [hr]
      refine ⟨hb, hLb, hre.le, ?_, fun h => (hnot h).elim⟩
      change w b = lassoUStar delta eps
      unfold lassoUStar
      rw [if_neg hnot]
      dsimp only [w]
      rw [hre, mul_div_cancel_right₀ _ (ne_of_gt hEpsPos)]
      dsimp only [N]
      ring
    by_cases hd : delta < 1
    · obtain ⟨a, ha, hLa⟩ := hAexists hd
      obtain ⟨he, hr0, hr1, hm⟩ := hPhase ha hLa hd
      by_cases h : Trunc
      · refine ⟨a, ha, hLa.ge, ?_, ?_, fun _ => hm⟩
        · exact (he ▸ h.2).le
        · change w a = lassoUStar delta eps
          unfold lassoUStar
          rw [if_pos h, he]
          have hdiff : 1 - delta = N a * (1 - rho a) := by
            have hn : N a = 1 - P a := rfl
            nlinarith only [hm, hn]
          rw [hdiff]
          dsimp only [w]
          field_simp [ne_of_gt hEpsPos, ne_of_gt (sub_pos.mpr hr1)]
          have hn : N a = 1 - P a := rfl
          linear_combination eps * (1 - rho a) * hn
      · have hle : eps ≤ rho a := le_of_not_gt (fun hh => h ⟨hd, he.symm ▸ hh⟩)
        have hlow : lassoRisk eps a ≤ delta := by
          rw [← hRhoRisk ha, hRisk eps, hRisk (rho a)]
          exact add_le_add_right (mul_le_mul_of_nonneg_right hle (hGpos ha).le) _
        obtain ⟨b, hab, hbe⟩ := hRiskCross eps hEpsPos hEpsLt hlow
        exact ⟨b, hFull h (ha.trans_le hab)
          (hLa ▸ hLmono.monotoneOn ha.le (ha.le.trans hab) hab) hbe⟩
    · have hnot : ¬ Trunc := fun h => hd h.1
      have hder : HasDerivAt (lassoRisk eps) (-2 * (1 - eps) * B 0) 0 := by
        convert hRiskd eps 0 using 1
        ring
      have hneg : -2 * (1 - eps) * B 0 < 0 := by
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hEpsLt)) (hBpos 0)
      have hs := hder.tendsto_slope_zero_right.eventually_lt_const hneg
      have hp : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] 0, t ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
      obtain ⟨x, hx, hxs⟩ := (hp.and hs).exists
      have hxpos : 0 < x := hx
      have hlow : lassoRisk eps x ≤ delta := by
        change x⁻¹ * (lassoRisk eps (0 + x) - lassoRisk eps 0) < 0 at hxs
        rw [zero_add, hRiskzero] at hxs
        exact (sub_neg.mp (neg_of_mul_neg_right hxs (inv_nonneg.mpr hxpos.le))).le.trans (le_of_not_gt hd)
      obtain ⟨b, hxb, hbe⟩ := hRiskCross eps hEpsPos hEpsLt hlow
      have hb := hxpos.trans_le hxb
      have hl : 0 ≤ L 0 := by
        rw [hLzero]
        exact mul_nonneg (sub_nonneg.mpr (le_of_not_gt hd)) (hBpos 0).le
      have hlt : L 0 < L b := hLmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hb.le hb
      exact ⟨b, hFull hnot hb (hl.trans hlt.le) hbe⟩
  obtain ⟨b, hb, hLb, hRhoB, hwB, htruncMix⟩ := hStart
  have hRhoAnti : StrictAntiOn rho (Set.Ici b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · intro t ht
      exact (hRhod (hb.trans_le ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hRhod (hb.trans ht)).deriv]
      have hlt : L b < L t := hLmono hb.le (hb.trans ht).le ht
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by norm_num) (hLb.trans_lt hlt)) (sq_pos_of_pos (hGpos (hb.trans ht)))
  have hRhoNonneg {t : ℝ} (ht : b ≤ t) : 0 ≤ rho t := by
    apply le_of_tendsto hRholim
    filter_upwards [eventually_gt_atTop t] with s hs
    exact (hRhoAnti ht (ht.trans hs.le) hs).le
  have hwPos {t : ℝ} (ht : b ≤ t) : 0 < w t := by
    dsimp only [w]
    exact add_pos_of_pos_of_nonneg (hPpos t)
      (div_nonneg (mul_nonneg (hNpos (hb.trans_le ht)).le (hRhoNonneg ht)) hEpsPos.le)
  have hwCont : ContinuousOn w (Set.Ici b) := by
    intro t ht
    exact ((hPd t).add (((hNd t).mul (hRhod (hb.trans_le ht))).div_const eps)).continuousAt.continuousWithinAt
  have hwAnti : StrictAntiOn w (Set.Ici b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) hwCont
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    have ht0 := hb.trans ht
    have hrlt : rho t < eps := (hRhoAnti (show b ∈ Set.Ici b by simp) ht.le ht).trans_le hRhoB
    have hl : 0 < L t := hLb.trans_lt (hLmono hb.le ht0.le ht)
    have hneg : -2 * L t / G t ^ 2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hl) (sq_pos_of_pos (hGpos ht0))
    have hder : HasDerivAt w _ t := (hPd t).add (((hNd t).mul (hRhod ht0)).div_const eps)
    rw [hder.deriv]
    have hn := mul_neg_of_pos_of_neg (hNpos ht0) hneg
    have hp := mul_pos (hBpos t) (sub_pos.mpr hrlt)
    change -B t + (B t * rho t + N t * (-2 * L t / G t ^ 2)) / eps < 0
    have hh : (B t * rho t + N t * (-2 * L t / G t ^ 2)) / eps < B t := by
      apply (div_lt_iff₀ hEpsPos).mpr
      nlinarith only [hn, hp]
    linarith only [hh]
  have hU : 0 < U := hwB ▸ hwPos (show b ≤ b from le_rfl)
  let J := Set.Ioc 0 U
  have hSurj (u : ℝ) (hu : u ∈ J) : ∃ t : ℝ, b ≤ t ∧ w t = u := by
    have hsmall : ∀ᶠ t in atTop, w t < u := hWlim.eventually_lt_const hu.1
    obtain ⟨y, hby, hy⟩ := ((eventually_ge_atTop b).and hsmall).exists
    have hcont : ContinuousOn w (Set.Icc b y) := hwCont.mono (fun _ hx => hx.1)
    obtain ⟨t, ht, htu⟩ := intermediate_value_Icc' hby hcont ⟨hy.le, hwB.symm ▸ hu.2⟩
    exact ⟨t, ht.1, htu⟩
  classical
  let T : ℝ → ℝ := fun u => if h : u ∈ J then (hSurj u h).choose else b
  have hT {u : ℝ} (hu : u ∈ J) : b ≤ T u ∧ w (T u) = u := by
    simpa only [T, dif_pos hu] using (hSurj u hu).choose_spec
  have hTStar {u : ℝ} (hu : u ∈ J) : lassoTStar delta eps u = (T u : EReal) := by
    have ht := hT hu
    have hroot := (hRoot (hb.trans_le ht.1) u).mpr ht.2.symm
    unfold lassoTStar
    apply le_antisymm
    · apply sSup_le
      intro z hz
      rcases hz with ⟨h0, _⟩ | ⟨t, hrt, rfl⟩
      · exact (hu.1.ne' h0).elim
      · apply EReal.coe_le_coe_iff.mpr
        by_contra! hlt
        have hsame := (hRoot hrt.1 u).mp hrt
        have hdiff := hwAnti ht.1 (ht.1.trans hlt.le) hlt
        rw [ht.2, ← hsame] at hdiff
        exact (lt_irrefl _ hdiff)
    · exact le_sSup (Or.inr ⟨T u, hroot, rfl⟩)
  let v : ℝ → ℝ := fun t => (1 - eps) * P t
  have hvpos (t : ℝ) : 0 < v t := mul_pos (sub_pos.mpr hEpsLt) (hPpos t)
  have hQ {u : ℝ} (hu : u ∈ J) : lassoQStar delta eps u = v (T u) / (v (T u) + eps * u) := by
    have hv : 2 * (1 - eps) * lassoPhi (-(T u)) = v (T u) := by
      dsimp only [v, P]
      ring
    simp only [lassoQStar, hTStar hu, EReal.coe_ne_top, if_false, EReal.toReal_coe, hv]
  have hTU : T U = b := by
    have hu : U ∈ J := ⟨hU, le_rfl⟩
    exact hwAnti.injOn (hT hu).1 (show b ∈ Set.Ici b by simp) ((hT hu).2.trans hwB.symm)
  have hTcont : ContinuousOn T J := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    have hTx := hT hx
    have hbhi : b ≤ T x + η := hTx.1.trans (le_add_of_nonneg_right hη.le)
    have hhi : w (T x + η) < x :=
      (hwAnti hTx.1 hbhi (lt_add_of_pos_right _ hη)).trans_eq hTx.2
    by_cases hlo : b ≤ T x - η
    · have hlow : x < w (T x - η) :=
        hTx.2.symm.trans_lt (hwAnti hlo hTx.1 (sub_lt_self _ hη))
      refine ⟨min (x - w (T x + η)) (w (T x - η) - x), lt_min (sub_pos.mpr hhi) (sub_pos.mpr hlow), ?_⟩
      intro y hy hyx
      rw [Real.dist_eq, abs_lt] at hyx ⊢
      have hTy := hT hy
      have hylo : w (T x + η) < w (T y) := by
        rw [hTy.2]
        linarith only [hyx.1, min_le_left (x - w (T x + η)) (w (T x - η) - x)]
      have hyhi : w (T y) < w (T x - η) := by
        rw [hTy.2]
        linarith only [hyx.2, min_le_right (x - w (T x + η)) (w (T x - η) - x)]
      have hleft : T x - η < T y := by
        by_contra! h
        exact hyhi.not_ge (hwAnti.antitoneOn hTy.1 hlo h)
      have hright : T y < T x + η := by
        by_contra! h
        exact hylo.not_ge (hwAnti.antitoneOn hbhi hTy.1 h)
      exact ⟨by linarith only [hleft], by linarith only [hright]⟩
    · refine ⟨x - w (T x + η), sub_pos.mpr hhi, ?_⟩
      intro y hy hyx
      rw [Real.dist_eq, abs_lt] at hyx ⊢
      have hTy := hT hy
      have hylo : w (T x + η) < w (T y) := by
        rw [hTy.2]
        linarith only [hyx.1]
      have hleft : T x - η < T y := (lt_of_not_ge hlo).trans_le hTy.1
      have hright : T y < T x + η := by
        by_contra! h
        exact hylo.not_ge (hwAnti.antitoneOn hbhi hTy.1 h)
      exact ⟨by linarith only [hleft], by linarith only [hright]⟩
  let F : ℝ → ℝ := fun t => v t / (v t + eps * w t)
  have hFden {t : ℝ} (ht : b ≤ t) : 0 < v t + eps * w t :=
    add_pos (hvpos t) (mul_pos hEpsPos (hwPos ht))
  have hFcont : ContinuousOn F (Set.Ici b) := by
    have hv : Continuous v := continuous_const.mul hPc
    exact hv.continuousOn.div (hv.continuousOn.add (continuous_const.continuousOn.mul hwCont))
      (fun _ ht => ne_of_gt (hFden ht))
  have hFQ {u : ℝ} (hu : u ∈ J) : lassoQStar delta eps u = F (T u) := by
    rw [hQ hu]
    dsimp only [F]
    rw [(hT hu).2]
  have hQposcont : ContinuousOn (lassoQStar delta eps) J := by
    have h := hFcont.comp hTcont (fun _ hu => (hT hu).1)
    intro x hx
    exact (h x hx).congr (fun _ hy => hFQ hy) (hFQ hx)
  have hFlim : Tendsto F atTop (𝓝 0) := by
    have hv : Tendsto (fun t => t ^ 2 * v t) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℝ => 1 - eps) atTop (𝓝 (1 - eps)) := tendsto_const_nhds
      have h := hc.mul httPlim
      rw [mul_zero] at h
      apply h.congr'
      exact Eventually.of_forall (fun t => by dsimp only [v]; ring)
    have he : Tendsto (fun _ : ℝ => eps) atTop (𝓝 eps) := tendsto_const_nhds
    have hlim : Tendsto (fun t => t ^ 2 * v t + eps * (t ^ 2 * w t)) atTop (𝓝 delta) := by
      have h := hv.add (he.mul hWslim)
      rwa [zero_add, mul_comm eps, div_mul_cancel₀ _ (ne_of_gt hEpsPos)] at h
    have h := hv.div hlim (ne_of_gt hDelta)
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop b] with t ht
    change t ^ 2 * v t / (t ^ 2 * v t + eps * (t ^ 2 * w t)) = F t
    have heq : t ^ 2 * v t + eps * (t ^ 2 * w t) = t ^ 2 * (v t + eps * w t) := by ring
    rw [heq]
    dsimp only [F]
    field_simp [ne_of_gt (hb.trans_le ht), ne_of_gt (hFden ht)]
  have hTlim : Tendsto T (𝓝[J] 0) atTop := by
    apply tendsto_atTop.mpr
    intro M
    let s := max M b
    have hs : b ≤ s := le_max_right _ _
    have hmem : Set.Iio (w s) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (hwPos hs)
    have hsmall : ∀ᶠ u in 𝓝[J] 0, u ∈ Set.Iio (w s) :=
      (show ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ Set.Iio (w s) from hmem).filter_mono nhdsWithin_le_nhds
    have hJ : ∀ᶠ u in 𝓝[J] 0, u ∈ J := self_mem_nhdsWithin
    filter_upwards [hsmall, hJ] with u hu huJ
    have htu := hT huJ
    apply (le_max_left M b).trans
    by_contra! hlt
    have h := hwAnti htu.1 hs hlt
    rw [htu.2] at h
    exact h.not_gt (show u < w s from hu)
  refine ⟨hU, ?_, hQzero, ?_⟩
  · change ContinuousOn (lassoQStar delta eps) (Set.Icc 0 U)
    intro x hx
    by_cases hx0 : x = 0
    · subst x
      apply continuousWithinAt_diff_self.mp
      have hset : Set.Icc 0 U \ {0} = J := by
        ext u
        change (0 ≤ u ∧ u ≤ U) ∧ u ∉ ({0} : Set ℝ) ↔ 0 < u ∧ u ≤ U
        simp only [Set.mem_singleton_iff]
        exact ⟨fun h => ⟨lt_of_le_of_ne h.1.1 (fun he => h.2 he.symm), h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩⟩
      rw [hset]
      change Tendsto (lassoQStar delta eps) (𝓝[J] 0) (𝓝 (lassoQStar delta eps 0))
      rw [hQzero]
      apply (hFlim.comp hTlim).congr'
      have hJ : ∀ᶠ u in 𝓝[J] 0, u ∈ J := self_mem_nhdsWithin
      filter_upwards [hJ] with u hu
      exact (hFQ hu).symm
    · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (fun he => hx0 he.symm)
      apply (hQposcont x ⟨hxpos, hx.2⟩).mono_of_mem_nhdsWithin
      have hpos : ∀ᶠ u in 𝓝 x, u ∈ Set.Ioi (0 : ℝ) := Ioi_mem_nhds hxpos
      have hpos' := hpos.filter_mono (nhdsWithin_le_nhds (s := Set.Icc 0 U))
      have hdom : ∀ᶠ u in 𝓝[Set.Icc 0 U] x, u ∈ Set.Icc 0 U := self_mem_nhdsWithin
      filter_upwards [hpos', hdom] with u hu hud
      exact ⟨hu, hud.2⟩
  · intro h
    refine ⟨v b, (hvpos b).le, ?_, ?_⟩
    · change v b + eps * U = delta
      rw [← hwB]
      have heq : v b + eps * w b = P b + N b * rho b := by
        dsimp only [v, w]
        field_simp [ne_of_gt hEpsPos] <;> ring
      exact heq.trans (htruncMix h)
    · change lassoQStar delta eps U = _
      rw [hQ (show U ∈ J from ⟨hU, le_rfl⟩), hTU]
  /- @proof-region region.target-node.session.e5b78da5418d8cfd end -/

end

end Statlib.Imported

