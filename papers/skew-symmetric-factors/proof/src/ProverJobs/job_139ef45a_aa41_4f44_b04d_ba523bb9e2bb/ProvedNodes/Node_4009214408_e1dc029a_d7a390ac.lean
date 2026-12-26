import Statlib.RandomMatrix.Wigner.Spiked
import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Vocabulary
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb

open Filter MeasureTheory ProbabilityTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem semicircle_secular_zeros_e1dc029a : ∀ (r : ℕ) (theta : Fin r → ℝ)
    (hOrder : Antitone theta) (hPositive : ∀ j : Fin r, 0 < theta j),
    let domain : Set ℂ := (Complex.ofReal '' Set.Icc (-2 : ℝ) 2)ᶜ
    let msc (z : ℂ) : ℂ :=
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    let F (z : ℂ) : ℂ := Finset.univ.prod (fun j : Fin r =>
      (1 + (theta j : ℂ) * msc z) * (1 - (theta j : ℂ) * msc z))
    let supercritical : Set ℝ := Set.range theta ∩ Set.Ioi (1 : ℝ)
    let rho (strength : ℝ) : ℝ := strength + 1 / strength
    AnalyticOnNhd ℂ F domain ∧
      (Set.Ioi (2 : ℝ) ∩ {x : ℝ | F (x : ℂ) = 0} = rho '' supercritical) ∧
      (∀ strength : ℝ, strength ∈ supercritical →
        analyticOrderAt F (rho strength : ℂ) =
          ((Finset.univ.filter (fun j : Fin r => theta j = strength)).card : ENat)) ∧
      StrictMonoOn rho supercritical := by
  /- @proof-region region.target-node.session.9e27d5a79d621d23 begin -/
  classical
  intro r theta hOrder hPositive domain msc F supercritical rho
  have hrho : StrictMonoOn rho supercritical := by
    intro a ha b hb hab
    have ha1 : 1 < a := ha.2
    have hb1 : 1 < b := hb.2
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hp : 0 < a * b - 1 := by nlinarith [mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)]
    have h : 0 < (b - a) * (a * b - 1) / (a * b) :=
      div_pos (mul_pos (sub_pos.mpr hab) hp) (mul_pos ha0 hb0)
    change a + 1 / a < b + 1 / b
    have he : (b - a) * (a * b - 1) / (a * b) = (b + 1 / b) - (a + 1 / a) := by
      field_simp [ne_of_gt ha0, ne_of_gt hb0] <;> ring
    rw [he] at h
    linarith
  have hrho2 (a : ℝ) (ha : 1 < a) : 2 < rho a := by
    have ha0 : 0 < a := by linarith
    change 2 < a + 1 / a
    have h : 2 - a < 1 / a := (lt_div_iff₀ ha0).2 (by nlinarith [sq_pos_of_pos (sub_pos.mpr ha)])
    linarith
  let μ := Statlib.RandomMatrix.Vocabulary.semicircleMeasure
  letI : IsProbabilityMeasure μ := Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure
  have hopen : IsOpen domain :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
  have hae : ∀ᵐ t : ℝ ∂μ, t ∈ Set.Icc (-2 : ℝ) 2 := by
    rw [ae_iff]
    change μ (Set.Icc (-2 : ℝ) 2)ᶜ = 0
    unfold μ Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    rw [withDensity_apply _ (measurableSet_Icc.compl)]
    calc
      _ = ∫⁻ _ : ℝ in (Set.Icc (-2 : ℝ) 2)ᶜ, (0 : ENNReal) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc.compl : MeasurableSet (Set.Icc (-2 : ℝ) 2)ᶜ)] with t ht
        have ht' : ¬ (-2 ≤ t ∧ t ≤ 2) := ht
        simp [Statlib.RandomMatrix.Vocabulary.semicircleDensity, ht']
      _ = 0 := by simp
  have hder (z : ℂ) (hz : z ∈ domain) :
      HasDerivAt msc (∫ t : ℝ, (((t : ℂ) - z) ^ 2)⁻¹ ∂μ) z := by
    let K := Set.Icc (-2 : ℝ) 2
    let f (w : ℂ) (t : ℝ) := ((t : ℂ) - w)⁻¹
    let g (w : ℂ) (t : ℝ) := (((t : ℂ) - w) ^ 2)⁻¹
    obtain ⟨u, hu, hmin⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMinOn
      (show K.Nonempty from ⟨0, by norm_num [K]⟩)
      (f := fun t : ℝ => ‖(t : ℂ) - z‖)
      ((Complex.continuous_ofReal.sub continuous_const).norm.continuousOn)
    let δ := ‖(u : ℂ) - z‖ / 2
    have hδ : 0 < δ := by
      apply div_pos _ (by norm_num)
      apply norm_pos_iff.mpr
      intro h
      exact hz ⟨u, hu, sub_eq_zero.mp h⟩
    have hl (t : ℝ) (ht : t ∈ K) (w : ℂ) (hw : w ∈ Metric.ball z δ) :
        δ ≤ ‖(t : ℂ) - w‖ := by
      have hb : ‖w - z‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
      have ht' := hmin ht
      have ht'' : ‖(t : ℂ) - z‖ ≤ ‖(t : ℂ) - w‖ + ‖w - z‖ := by
        calc
          _ = ‖((t : ℂ) - w) + (w - z)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      change ‖(u : ℂ) - z‖ ≤ ‖(t : ℂ) - z‖ at ht'
      dsimp [δ] at *
      linarith
    have hf (w : ℂ) : AEStronglyMeasurable (f w) μ := by
      exact (show Measurable (fun t : ℝ => (t : ℂ) - w) by fun_prop).inv.aestronglyMeasurable
    have hg (w : ℂ) : AEStronglyMeasurable (g w) μ := by
      exact (show Measurable (fun t : ℝ => ((t : ℂ) - w) ^ 2) by fun_prop).inv.aestronglyMeasurable
    have hfi : Integrable (f z) μ := by
      apply (integrable_const δ⁻¹).mono' (hf z)
      filter_upwards [hae] with t ht
      have h := hl t ht z (Metric.mem_ball_self hδ)
      change ‖((t : ℂ) - z)⁻¹‖ ≤ δ⁻¹
      rw [norm_inv]
      exact (inv_le_inv₀ (hδ.trans_le h) hδ).2 h
    have hgb : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball z δ, ‖g w t‖ ≤ (δ ^ 2)⁻¹ := by
      filter_upwards [hae] with t ht w hw
      have h := hl t ht w hw
      change ‖(((t : ℂ) - w) ^ 2)⁻¹‖ ≤ (δ ^ 2)⁻¹
      rw [norm_inv, norm_pow]
      exact (inv_le_inv₀ (pow_pos (hδ.trans_le h) 2) (pow_pos hδ 2)).2 (by gcongr)
    have hgd : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball z δ, HasDerivAt (fun w => f w t) (g w t) w := by
      filter_upwards [hae] with t ht w hw
      have hn : (t : ℂ) - w ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hl t ht w hw))
      simpa [f, g, one_div] using (((hasDerivAt_id w).const_sub (t : ℂ)).inv hn)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hδ)
      (Eventually.of_forall hf) hfi (hg z) hgb (integrable_const (δ ^ 2)⁻¹) hgd).2
  have hm : AnalyticOnNhd ℂ msc domain :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt) hopen
  have hform (x : ℝ) (hx : 2 < x) : msc (x : ℂ) = ((-x + Real.sqrt (x ^ 2 - 4)) / 2 : ℝ) := by
    change (∫ t : ℝ, ((t : ℂ) - (x : ℂ))⁻¹ ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure) = _
    simp only [← Complex.ofReal_sub, ← Complex.ofReal_inv]
    refine (integral_ofReal (𝕜 := ℂ) (f := fun t : ℝ => (t - x)⁻¹)).trans ?_
    apply congrArg Complex.ofReal
    have he : (fun t : ℝ => (t - x)⁻¹) = fun t => -((x - t)⁻¹) := by
      funext t
      rw [show t - x = -(x - t) by ring, inv_neg]
    rw [he, MeasureTheory.integral_neg, Statlib.RandomMatrix.Wigner.Spiked.integral_inv_sub_semicircleMeasure x hx]
    change -((x - Real.sqrt (x ^ 2 - 4)) / 2) = _
    ring
  let q (x : ℝ) := (-x + Real.sqrt (x ^ 2 - 4)) / 2
  have hq (x : ℝ) (hx : 2 < x) : -1 < q x ∧ q x < 0 ∧ (q x)^2 + x * q x + 1 = 0 := by
    let s := Real.sqrt (x ^ 2 - 4)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have hslt : s < x := by
      by_contra! hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ s + x by linarith)]
    have hsgt : x - 2 < s := by
      by_contra! hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (x - 2) + s by linarith)]
    change -1 < (-x + s) / 2 ∧ (-x + s) / 2 < 0 ∧ ((-x + s) / 2)^2 + x * ((-x + s) / 2) + 1 = 0
    exact ⟨by linarith, by linarith, by nlinarith⟩
  let P (j : Fin r) (z : ℂ) := 1 + (theta j : ℂ) * msc z
  let N (j : Fin r) (z : ℂ) := 1 - (theta j : ℂ) * msc z
  let A (j : Fin r) (z : ℂ) := P j z * N j z
  have hP (j : Fin r) (x : ℝ) (hx : 2 < x) :
      P j (x : ℂ) = 0 ↔ 1 < theta j ∧ x = rho (theta j) := by
    have ha := hPositive j
    have hn := ne_of_gt ha
    have he : P j (x : ℂ) = 0 ↔ 1 + theta j * q x = 0 := by
      change 1 + (theta j : ℂ) * msc (x : ℂ) = 0 ↔ _
      rw [hform x hx, ← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_zero]
      exact Complex.ofReal_injective.eq_iff
    rw [he]
    constructor
    · intro h
      have h1 : 1 < theta j := by
        nlinarith [mul_lt_mul_of_pos_left (hq x hx).1 ha]
      have hval : q x = -(1 / theta j) := by
        apply (mul_right_cancel₀ hn)
        field_simp [hn]
        nlinarith
      have hpoly := (hq x hx).2.2
      rw [hval] at hpoly
      have hp : 1 - x * theta j + (theta j)^2 = 0 := by
        field_simp [hn] at hpoly
        nlinarith
      refine ⟨h1, ?_⟩
      change x = theta j + 1 / theta j
      field_simp [hn]
      nlinarith
    · rintro ⟨h1, rfl⟩
      have hinv : 1 / theta j < 1 := (div_lt_iff₀ ha).2 (by simpa using h1)
      have hs : (theta j + 1 / theta j)^2 - 4 = (theta j - 1 / theta j)^2 := by
        field_simp [hn] <;> ring
      have hv : q (rho (theta j)) = -(1 / theta j) := by
        change (-(theta j + 1 / theta j) + Real.sqrt ((theta j + 1 / theta j)^2 - 4)) / 2 = _
        rw [hs, Real.sqrt_sq (by linarith : 0 ≤ theta j - 1 / theta j)]
        ring
      rw [hv]
      field_simp [hn] <;> ring
  have hN (j : Fin r) (x : ℝ) (hx : 2 < x) : N j (x : ℂ) ≠ 0 := by
    intro hn
    change 1 - (theta j : ℂ) * msc (x : ℂ) = 0 at hn
    rw [hform x hx, ← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_zero] at hn
    have he : 1 - theta j * q x = 0 := Complex.ofReal_injective hn
    linarith [mul_neg_of_pos_of_neg (hPositive j) (hq x hx).2.1]
  have hD (x : ℝ) (hx : 2 < x) : (x : ℂ) ∈ domain := by
    rintro ⟨t, ht, he⟩
    have e := Complex.ofReal_injective he
    linarith [ht.2]
  have hPa (z : ℂ) (hz : z ∈ domain) (j : Fin r) : AnalyticAt ℂ (P j) z :=
    analyticAt_const.add (analyticAt_const.mul (hm z hz))
  have hNa (z : ℂ) (hz : z ∈ domain) (j : Fin r) : AnalyticAt ℂ (N j) z :=
    analyticAt_const.sub (analyticAt_const.mul (hm z hz))
  have hAa (z : ℂ) (hz : z ∈ domain) (j : Fin r) : AnalyticAt ℂ (A j) z :=
    (hPa z hz j).mul (hNa z hz j)
  have hprod (z : ℂ) (hz : z ∈ domain) (s : Finset (Fin r)) :
      AnalyticAt ℂ (fun w => s.prod (fun j => A j w)) z ∧
      analyticOrderAt (fun w => s.prod (fun j => A j w)) z = s.sum (fun j => analyticOrderAt (A j) z) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact ⟨analyticAt_const, analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero⟩
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj, Finset.sum_insert hj]
      refine ⟨(hAa z hz j).mul ih.1, ?_⟩
      rw [← ih.2]
      exact analyticOrderAt_mul (hAa z hz j) ih.1
  refine ⟨fun z hz => (hprod z hz Finset.univ).1, ?_, ?_, hrho⟩
  · ext x
    constructor
    · rintro ⟨hx, hF⟩
      change 2 < x at hx
      change Finset.univ.prod (fun j : Fin r => A j (x : ℂ)) = 0 at hF
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hF
      have hp : P j (x : ℂ) = 0 := (mul_eq_zero.mp hj).resolve_right (hN j x hx)
      obtain ⟨hs, he⟩ := (hP j x hx).mp hp
      exact ⟨theta j, ⟨⟨j, rfl⟩, hs⟩, he.symm⟩
    · rintro ⟨a, ⟨⟨j, rfl⟩, ha⟩, rfl⟩
      have hx := hrho2 (theta j) ha
      refine ⟨hx, ?_⟩
      change Finset.univ.prod (fun k : Fin r => A k (rho (theta j) : ℂ)) = 0
      apply Finset.prod_eq_zero_iff.mpr
      exact ⟨j, Finset.mem_univ j, mul_eq_zero.mpr (Or.inl ((hP j _ hx).mpr ⟨ha, rfl⟩))⟩
  · intro a ha
    let x := rho a
    have hx : 2 < x := hrho2 a ha.2
    have hz := hD x hx
    let G (t : ℝ) := ((t - x) ^ 2)⁻¹
    have hGband (t : ℝ) (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
        ((x + 2)^2)⁻¹ ≤ G t ∧ G t ≤ ((x - 2)^2)⁻¹ := by
      have h1 : 0 < x - 2 := sub_pos.mpr hx
      have h2 : x - 2 ≤ x - t := by linarith [ht.2]
      have h3 : x - t ≤ x + 2 := by linarith [ht.1]
      have h4 : 0 < x - t := h1.trans_le h2
      have h5 : 0 < x + 2 := h4.trans_le h3
      have he : (t - x)^2 = (x - t)^2 := by ring
      dsimp [G]
      rw [he]
      exact ⟨(inv_le_inv₀ (pow_pos h5 2) (pow_pos h4 2)).2 (by gcongr),
        (inv_le_inv₀ (pow_pos h4 2) (pow_pos h1 2)).2 (by gcongr)⟩
    have hGi : Integrable G μ := by
      apply (integrable_const (((x - 2)^2)⁻¹)).mono'
      · exact (show Measurable (fun t : ℝ => (t - x)^2) by fun_prop).inv.aestronglyMeasurable
      · filter_upwards [hae] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G t by dsimp [G]; positivity)]
        exact (hGband t ht).2
    have hGp : 0 < ∫ t, G t ∂μ := by
      have h := integral_mono_ae (integrable_const (((x + 2)^2)⁻¹)) hGi
        (show (fun _ : ℝ => ((x + 2)^2)⁻¹) ≤ᶠ[ae μ] G by
          filter_upwards [hae] with t ht using (hGband t ht).1)
      have hp : 0 < ((x + 2)^2)⁻¹ := by
        have : 0 < x + 2 := by linarith
        positivity
      exact hp.trans_le (by simpa using h)
    have hderx : HasDerivAt msc ((∫ t, G t ∂μ : ℝ) : ℂ) (x : ℂ) := by
      have he : (∫ t : ℝ, (((t : ℂ) - (x : ℂ)) ^ 2)⁻¹ ∂μ) = ((∫ t, G t ∂μ : ℝ) : ℂ) := by
        simp only [← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
        exact integral_ofReal (𝕜 := ℂ) (f := G)
      rw [← he]
      exact hder _ hz
    have hj (j : Fin r) : analyticOrderAt (A j) (x : ℂ) = if theta j = a then 1 else 0 := by
      change analyticOrderAt (P j * N j) (x : ℂ) = _
      rw [analyticOrderAt_mul (hPa _ hz j) (hNa _ hz j),
        (hNa _ hz j).analyticOrderAt_eq_zero.mpr (hN j x hx), add_zero]
      by_cases he : theta j = a
      · rw [if_pos he]
        have hp : P j (x : ℂ) = 0 := (hP j x hx).2 (by rw [he]; exact ⟨ha.2, rfl⟩)
        have hd : deriv (P j) (x : ℂ) = (theta j : ℂ) * ((∫ t, G t ∂μ : ℝ) : ℂ) :=
          (((hderx.const_mul (theta j : ℂ)).const_add (1 : ℂ)) : HasDerivAt (P j) _ _).deriv
        have hn : deriv (P j) (x : ℂ) ≠ 0 := by
          rw [hd]
          exact mul_ne_zero (by exact_mod_cast (ne_of_gt (hPositive j))) (by exact_mod_cast (ne_of_gt hGp))
        simpa only [hp, sub_zero] using (hPa _ hz j).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hn
      · rw [if_neg he]
        apply (hPa _ hz j).analyticOrderAt_eq_zero.mpr
        intro hp
        obtain ⟨hb, hr⟩ := (hP j x hx).1 hp
        exact he (hrho.injOn ⟨⟨j, rfl⟩, hb⟩ ha hr.symm)
    change analyticOrderAt (fun w => Finset.univ.prod (fun j => A j w)) (x : ℂ) = _
    rw [(hprod _ hz Finset.univ).2]
    simp_rw [hj]
    exact Finset.sum_boole (fun j : Fin r => theta j = a) Finset.univ
  /- @proof-region region.target-node.session.9e27d5a79d621d23 end -/

end Statlib.Imported

