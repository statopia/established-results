import Lean
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Vocabulary
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.Base
import ProverJobs.job_paper_42a0781ef6a04abc9d08225ad78278d5.ProvedNodes.Node_1750318686_df8dbf48_b52a5501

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
theorem boundary_fdp_monotone_016818d1 : ∀ (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1),
    StrictMonoOn (lassoQStar delta eps) (Set.Ioo (0 : ℝ) (lassoUStar delta eps)) := by
  /- @proof-region region.target-node.session.5e732b5d6d580a89 begin -/
  intro delta eps hDelta hEpsPos hEpsLt
  obtain ⟨T, z, _, _, hT, hz, hbranch, _⟩ :=
    boundary_root_branch_df8dbf48 delta eps hDelta hEpsPos hEpsLt
  let P : ℝ → ℝ := fun t => lassoPhi (-t)
  let p : ℝ → ℝ := lassoPhiDensity
  let J : ℝ → ℝ := fun t => 1 / 2 - P t
  let K : ℝ → ℝ := fun t => 1 + t ^ 2 + t * p t / J t
  have hp (t : ℝ) : 0 < p t := by
    exact gaussianPDFReal_pos 0 1 t one_ne_zero
  have hpder (t : ℝ) : HasDerivAt p (-t * p t) t :=
    Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_standardGaussianPDFReal t
  have hpint : Integrable p := integrable_gaussianPDFReal 0 1
  have hPhiInt (x : ℝ) : lassoPhi x = ∫ s in Set.Iic x, p s := by
    unfold lassoPhi
    rw [cdf_eq_real]
    change ((gaussianReal 0 1) (Set.Iic x)).toReal = _
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
    change (ENNReal.ofReal (∫ s in Set.Iic x, p s)).toReal = _
    exact ENNReal.toReal_ofReal (integral_nonneg (f := p) (fun s => (hp s).le))
  have hpc : Continuous p := continuous_iff_continuousAt.mpr (fun t => (hpder t).continuousAt)
  have hpEven (t : ℝ) : p (-t) = p t := by
    change gaussianPDFReal 0 1 (-t) = gaussianPDFReal 0 1 t
    simp [gaussianPDFReal_def]
  have hPhiDer (x : ℝ) : HasDerivAt lassoPhi (p x) x := by
    have hi := intervalIntegral.integral_hasDerivAt_right
      (a := x) (b := x) hpint.intervalIntegrable
      hpc.stronglyMeasurable.stronglyMeasurableAtFilter hpc.continuousAt
    have hd := (hasDerivAt_const x (lassoPhi x)).add hi
    simp only [zero_add] at hd
    apply hd.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro y
    change lassoPhi y = lassoPhi x + ∫ s in x..y, p s
    rw [← intervalIntegral.integral_Iic_sub_Iic hpint.integrableOn hpint.integrableOn]
    rw [← hPhiInt y, ← hPhiInt x]
    ring
  have hPder (t : ℝ) : HasDerivAt P (-p t) t := by
    simpa [P, Function.comp_def, hpEven] using (hPhiDer (-t)).comp t (hasDerivAt_neg t)
  have hPanti : StrictAnti P := by
    apply strictAnti_of_deriv_neg
    intro t
    rw [(hPder t).deriv]
    exact neg_neg_of_pos (hp t)
  have hJder (t : ℝ) : HasDerivAt J (p t) t := by
    simpa only [J, zero_sub, neg_neg] using (hasDerivAt_const t (1 / 2 : ℝ)).sub (hPder t)
  have hP (t : ℝ) : 0 < P t :=
    lt_of_le_of_lt (cdf_nonneg (gaussianReal 0 1) (-(t + 1))) (hPanti (by linarith : t < t + 1))
  have hPlim : Filter.Tendsto P Filter.atTop (nhds 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp Filter.tendsto_neg_atTop_atBot
  have hPzero : P 0 = 1 / 2 := by
    have hd (t : ℝ) : HasDerivAt (fun x => lassoPhi x + P x) 0 t := by
      simpa using (hPhiDer t).add (hPder t)
    have he (x : ℝ) : lassoPhi x + P x = lassoPhi 0 + P 0 :=
      is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x 0
    have hl : Filter.Tendsto (fun x => lassoPhi x + P x) Filter.atTop (nhds 1) := by
      simpa only [add_zero] using (tendsto_cdf_atTop (gaussianReal 0 1)).add hPlim
    have hl' : Filter.Tendsto (fun x => lassoPhi x + P x) Filter.atTop (nhds (lassoPhi 0 + P 0)) := by
      simpa only [he] using (tendsto_const_nhds (x := lassoPhi 0 + P 0) (f := Filter.atTop (α := ℝ)))
    have hh := tendsto_nhds_unique hl' hl
    have hzero : lassoPhi 0 = P 0 := by simp [P]
    linarith
  have hJ (t : ℝ) (ht : 0 < t) : 0 < J t := by
    have h := hPanti ht
    rw [hPzero] at h
    exact sub_pos.mpr h
  have hMills (t : ℝ) (ht : 0 < t) : t * P t ≤ p t := by
    let g : ℝ → ℝ := fun x => p x - t * P x
    have hg (x : ℝ) : HasDerivAt g ((t - x) * p x) x := by
      convert (hpder x).sub ((hasDerivAt_const x t).fun_mul (hPder x)) using 1 <;> ring
    have ha : AntitoneOn g (Set.Ici t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici t)
      · exact fun x _ => (hg x).continuousAt.continuousWithinAt
      · exact fun x _ => (hg x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hg x).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) (hp x).le
    by_contra! hf
    let e : ℝ := (t * P t - p t) / t
    have he : 0 < e := div_pos (sub_pos.mpr hf) ht
    obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (hPlim.eventually (gt_mem_nhds he))
    have hge : t ≤ max t b := le_max_left _ _
    have hs : P (max t b) < e := hb _ (le_max_right _ _)
    have hs' := (lt_div_iff₀ ht).mp hs
    have hga := ha Set.left_mem_Ici (Set.mem_Ici.mpr hge) hge
    change p (max t b) - t * P (max t b) ≤ p t - t * P t at hga
    linarith [hp (max t b)]
  have hK (t : ℝ) (ht : 0 < t) : 0 < K t := by
    dsimp only [K]
    have h := div_pos (mul_pos ht (hp t)) (hJ t ht)
    linarith [sq_nonneg t]
  have hsqder (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    convert (hasDerivAt_id t).fun_pow 2 using 1 <;> simp
  have htpder (t : ℝ) : HasDerivAt (fun x => x * p x) (p t - t ^ 2 * p t) t := by
    convert (hasDerivAt_id t).fun_mul (hpder t) using 1
    simp only [id_eq]
    ring
  let W : ℝ → ℝ := fun t => (t ^ 2 - 1) * J t + t * p t
  have hWder (t : ℝ) : HasDerivAt W (2 * t * J t) t := by
    have hd := (((hsqder t).fun_sub (hasDerivAt_const t (1 : ℝ))).fun_mul (hJder t)).fun_add (htpder t)
    exact hd.congr_deriv (by ring)
  have hW (t : ℝ) (ht : 0 < t) : 0 < W t := by
    have hm : StrictMonoOn W (Set.Ici (0 : ℝ)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact fun x _ => (hWder x).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hWder x).deriv]
        exact mul_pos (mul_pos (by norm_num) hx) (hJ x hx)
    have h := hm Set.left_mem_Ici (Set.mem_Ici.mpr ht.le) ht
    have hWzero : W 0 = 0 := by simp [W, J, hPzero]
    rwa [hWzero] at h
  have hKgt (t : ℝ) (ht : 0 < t) : 2 < K t := by
    have he : K t = 2 + W t / J t := by
      dsimp only [K, W]
      field_simp [(hJ t ht).ne']
      ring
    rw [he]
    linarith [div_pos (hW t ht) (hJ t ht)]
  have hKder (t : ℝ) (ht : 0 < t) : HasDerivAt K (2 * t - W t * p t / J t ^ 2) t := by
    have hd := ((hasDerivAt_const t (1 : ℝ)).fun_add (hsqder t)).fun_add
      ((htpder t).fun_div (hJder t) (hJ t ht).ne')
    refine hd.congr_deriv ?_
    dsimp only [W]
    field_simp [(hJ t ht).ne']
    ring
  have hPK : StrictAntiOn (fun t => P t * K t) (Set.Ioi (0 : ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun t ht => ((hPder t).fun_mul (hKder t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [isOpen_Ioi.interior_eq] at ht
      rw [((hPder t).fun_mul (hKder t ht)).deriv]
      have h1 := mul_lt_mul_of_pos_left (hKgt t ht) (hp t)
      have h2 := mul_le_mul_of_nonneg_left (hMills t ht) (by norm_num : (0 : ℝ) ≤ 2)
      have h3 := mul_nonneg (hP t).le
        (div_nonneg (mul_nonneg (hW t ht).le (hp t).le) (sq_nonneg (J t)))
      linarith only [h1, h2, h3]
  have hHder (t : ℝ) : HasDerivAt lassoH (2 * (t * P t - p t)) t := by
    have hd := (((hasDerivAt_const t (1 : ℝ)).fun_add (hsqder t)).fun_mul (hPder t)).fun_sub (htpder t)
    exact hd.congr_deriv (by ring)
  have hH : AntitoneOn lassoH (Set.Ioi (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun t _ => (hHder t).continuousAt.continuousWithinAt
    · exact fun t _ => (hHder t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [isOpen_Ioi.interior_eq] at ht
      rw [(hHder t).deriv]
      linarith [hMills t ht]
  have hrisk (t : ℝ) (ht : 0 < t) : 1 + t ^ 2 - 2 * lassoH t = 2 * J t * K t := by
    change 1 + t ^ 2 - 2 * ((1 + t ^ 2) * P t - t * p t) = 2 * J t * K t
    dsimp only [K]
    field_simp [(hJ t ht).ne']
    dsimp only [J]
    ring
  have hform (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) (lassoUStar delta eps)) :
      0 < T u ∧ 0 < delta - 2 * lassoH (T u) ∧
      u / P (T u) = 2 + (delta - 2 * lassoH (T u)) / (eps * (P (T u) * K (T u))) ∧
      lassoQStar delta eps u =
        (2 * (1 - eps) * P (T u)) / (2 * (1 - eps) * P (T u) + eps * u) := by
    obtain ⟨ht, hmix, ha, _, _, _, _, hq⟩ := hbranch u hu
    have ht' : 0 < T u := lt_of_le_of_lt (le_max_left _ _) ht
    have hz' : 0 < z u := (hz hu).1
    change lassoRisk (eps * z u) (T u) = delta at ha
    have hgap : delta - 2 * lassoH (T u) = eps * z u * (2 * J (T u) * K (T u)) := by
      rw [← hrisk _ ht', ← ha, lassoRisk]
      ring
    change u = (1 - z u) * (2 * P (T u)) + z u at hmix
    refine ⟨ht', ?_, ?_, ?_⟩
    · rw [hgap]
      exact mul_pos (mul_pos hEpsPos hz') (mul_pos (mul_pos (by norm_num) (hJ _ ht')) (hK _ ht'))
    · rw [hgap]
      conv_lhs => congr; rw [hmix]
      field_simp [hEpsPos.ne', (hP (T u)).ne', (hK _ ht').ne']
      dsimp only [J]
      ring
    · change lassoQStar delta eps u =
          ((1 - eps) * (2 * P (T u))) / ((1 - eps) * (2 * P (T u)) + eps * u) at hq
      convert hq using 2 <;> ring
  intro u hu v hv huv
  obtain ⟨htu, hgu, hru, hqu⟩ := hform u hu
  obtain ⟨htv, hgv, hrv, hqv⟩ := hform v hv
  have htvu : T v < T u := hT hu hv huv
  have hden : ∀ t : ℝ, 0 < t → 0 < eps * (P t * K t) :=
    fun t ht => mul_pos hEpsPos (mul_pos (hP t) (hK t ht))
  have hdlt := mul_lt_mul_of_pos_left (hPK htv htu htvu) hEpsPos
  have hnle : delta - 2 * lassoH (T v) ≤ delta - 2 * lassoH (T u) := by
    have he := hH htv htu htvu.le
    linarith
  have hratio : v / P (T v) < u / P (T u) := by
    rw [hrv, hru]
    apply add_lt_add_right
    apply (div_lt_div_iff₀ (hden _ htv) (hden _ htu)).2
    exact (mul_le_mul_of_nonneg_right hnle (hden _ htu).le).trans_lt
      (mul_lt_mul_of_pos_left hdlt hgu)
  let c : ℝ := 2 * (1 - eps)
  have hc : 0 < c := by dsimp [c]; linarith
  have hqden (w t : ℝ) (hw : 0 < w) : 0 < c * P t + eps * w :=
    add_pos (mul_pos hc (hP t)) (mul_pos hEpsPos hw)
  rw [hqu, hqv]
  change c * P (T u) / (c * P (T u) + eps * u) <
    c * P (T v) / (c * P (T v) + eps * v)
  apply (div_lt_div_iff₀ (hqden u (T u) hu.1) (hqden v (T v) hv.1)).2
  have hcross := (div_lt_div_iff₀ (hP _) (hP _)).1 hratio
  have hscaled := mul_lt_mul_of_pos_left hcross (mul_pos hc hEpsPos)
  linarith only [hscaled]
  /- @proof-region region.target-node.session.5e732b5d6d580a89 end -/

end

end Statlib.Imported

