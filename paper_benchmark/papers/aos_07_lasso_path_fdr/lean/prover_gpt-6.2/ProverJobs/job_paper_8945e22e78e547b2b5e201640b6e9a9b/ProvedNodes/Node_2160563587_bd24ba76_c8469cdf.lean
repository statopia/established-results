import Lean
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Vocabulary
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Base
import ProverJobs.job_paper_8945e22e78e547b2b5e201640b6e9a9b.ProvedNodes.Node_1429743153_2b7e6cf7_554ed42c

namespace PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

set_option autoImplicit false in
theorem alpha_zero_threshold_bd24ba76 : (∀ t : ℝ, 0 ≤ lassoH t) ∧
    StrictAnti lassoH ∧
    lassoH 0 = (1 : ℝ) / 2 ∧
    (∀ t : ℝ,
      HasDerivAt lassoH (2 * t * lassoPhi (-t) - 2 * lassoPhiDensity t) t ∧
      HasDerivAt (fun s : ℝ => 2 * s * lassoPhi (-s) - 2 * lassoPhiDensity s)
        (2 * lassoPhi (-t)) t) ∧
    (∀ delta : ℝ, 0 < delta →
      lassoH (lassoAlphaZero delta) = delta / 2 ∧
      (delta < 1 → 0 < lassoAlphaZero delta) ∧
      (1 ≤ delta → lassoAlphaZero delta ≤ 0)) := by
  /- @proof-region region.target-node.session.b9f166a7459b657b begin -/
  let γ : Measure ℝ := gaussianReal 0 1
  obtain ⟨hγ, _, _, hmass, hi0, hi1, hi2, _, _, htail, _⟩ :=
    gaussian_tail_calculus_2b7e6cf7
  have hφpos (t : ℝ) : 0 < lassoPhiDensity t :=
    gaussianPDFReal_pos 0 1 t one_ne_zero
  have hφ (t : ℝ) : lassoPhiDensity t =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    simp [lassoPhiDensity, gaussianPDFReal_def, neg_div]
  have heven (t : ℝ) : lassoPhiDensity (-t) = lassoPhiDensity t := by
    rw [hφ, hφ]
    congr 2 <;> ring
  have hderiv (t : ℝ) :
      HasDerivAt lassoH (2 * t * lassoPhi (-t) - 2 * lassoPhiDensity t) t ∧
      HasDerivAt (fun s : ℝ => 2 * s * lassoPhi (-s) - 2 * lassoPhiDensity s)
        (2 * lassoPhi (-t)) t := by
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hid.fun_pow 2
    have harg : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t := by
      convert hsq.neg.div_const 2 using 1 <;> ring
    have hd : HasDerivAt lassoPhiDensity (-t * lassoPhiDensity t) t := by
      have hf : lassoPhiDensity = fun s : ℝ =>
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2) / 2) := funext hφ
      rw [hf]
      convert harg.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹) using 1 <;> ring
    have hp : HasDerivAt (fun s : ℝ => lassoPhi (-s)) (-lassoPhiDensity t) t := by
      simpa [Function.comp_def, heven] using (htail (-t)).1.comp t hid.neg
    constructor
    · unfold lassoH
      convert ((hsq.const_add 1).fun_mul hp).sub (hid.fun_mul hd) using 1 <;> ring
    · convert ((hid.const_mul 2).fun_mul hp).sub (hd.const_mul 2) using 1 <;> ring
  have hzero : lassoH 0 = 1 / 2 := by
    have hz := (htail 0).2.1
    rw [neg_zero] at hz
    simp only [lassoH, neg_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
      one_mul, zero_mul, sub_zero]
    linarith
  have hmeas : Measurable (fun w : ℝ => ENNReal.ofReal (lassoPhiDensity w)) := by
    have hc : Continuous lassoPhiDensity := by
      rw [show lassoPhiDensity = (fun s : ℝ =>
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2) / 2)) from funext hφ]
      fun_prop
    exact hc.measurable.ennreal_ofReal
  have htranslate (t : ℝ) (g : ℝ → ℝ) :
      (∫ w in Set.Ioi t, g w ∂γ) = ∫ w in Set.Ioi t, g w * lassoPhiDensity w := by
    change (∫ w in Set.Ioi t, g w ∂gaussianReal 0 1) = _
    rw [hγ, setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g measurableSet_Ioi]
    simp only [ENNReal.toReal_ofReal (hφpos _).le, smul_eq_mul, mul_comm]
  have hmom (t : ℝ) :
      (∫ w in Set.Ioi t, (1 : ℝ) ∂γ) = lassoPhi (-t) ∧
      (∫ w in Set.Ioi t, w ∂γ) = lassoPhiDensity t ∧
      (∫ w in Set.Ioi t, w ^ 2 ∂γ) = t * lassoPhiDensity t + lassoPhi (-t) := by
    obtain ⟨_, _, h0, h1, h2⟩ := htail t
    refine ⟨?_, ?_, ?_⟩
    · simpa only [htranslate, one_mul] using h0
    · rw [htranslate]; exact h1
    · rw [htranslate]; exact h2
  have hint (t : ℝ) : (∫ w in Set.Ioi t, (w - t) ^ 2 ∂γ) = lassoH t := by
    obtain ⟨h0, h1, h2⟩ := hmom t
    have i0 : Integrable (fun _ : ℝ => (1 : ℝ)) (γ.restrict (Set.Ioi t)) := hi0.restrict
    have i1 : Integrable (fun w : ℝ => w) (γ.restrict (Set.Ioi t)) := hi1.restrict
    have i2 : Integrable (fun w : ℝ => w ^ 2) (γ.restrict (Set.Ioi t)) := hi2.restrict
    calc
      _ = ∫ w in Set.Ioi t, (w ^ 2 - (2 * t) * w) + t ^ 2 * 1 ∂γ := by
        congr 1
        funext w
        ring
      _ = _ := by
        have hsub : (∫ w in Set.Ioi t, w ^ 2 - (2 * t) * w ∂γ) =
            (∫ w in Set.Ioi t, w ^ 2 ∂γ) - ∫ w in Set.Ioi t, (2 * t) * w ∂γ :=
          integral_sub i2 (i1.const_mul (2 * t))
        have hadd : (∫ w in Set.Ioi t, (w ^ 2 - (2 * t) * w) + t ^ 2 * 1 ∂γ) =
            (∫ w in Set.Ioi t, w ^ 2 - (2 * t) * w ∂γ) +
              ∫ w in Set.Ioi t, t ^ 2 * (1 : ℝ) ∂γ :=
          integral_add (i2.sub (i1.const_mul (2 * t))) (i0.const_mul (t ^ 2))
        rw [hadd, hsub, integral_const_mul, integral_const_mul, h0, h1, h2, lassoH]
        ring
  have hnonneg (t : ℝ) : 0 ≤ lassoH t := by
    rw [← hint]
    exact integral_nonneg fun w => sq_nonneg (w - t)
  have hgap (t : ℝ) : t * lassoPhi (-t) < lassoPhiDensity t := by
    obtain ⟨h0, h1, _⟩ := hmom t
    have i0 : Integrable (fun _ : ℝ => (1 : ℝ)) (γ.restrict (Set.Ioi t)) := hi0.restrict
    have i1 : Integrable (fun w : ℝ => w) (γ.restrict (Set.Ioi t)) := hi1.restrict
    have hg : Integrable (fun w : ℝ => w - t * 1) (γ.restrict (Set.Ioi t)) :=
      i1.sub (i0.const_mul t)
    have hn : ∀ᵐ w ∂(γ.restrict (Set.Ioi t)), 0 ≤ w - t * 1 := by
      filter_upwards [ae_restrict_mem (μ := γ) (measurableSet_Ioi (a := t))] with w hw
      have ht : t < w := hw
      change 0 ≤ w - t * 1
      linarith
    have hsupp : Function.support (fun w : ℝ => w - t * 1) = {t}ᶜ := by
      ext w
      simp [Function.support, sub_eq_zero]
    have hm : 0 < (γ.restrict (Set.Ioi t)) (Set.Ioo t (t + 1)) := by
      rw [Measure.restrict_apply measurableSet_Ioo]
      have hsub : Set.Ioo t (t + 1) ⊆ Set.Ioi t := fun w hw => hw.1
      rw [Set.inter_eq_left.mpr hsub]
      exact hmass t (t + 1) (by linarith)
    have hp : 0 < ∫ w in Set.Ioi t, w - t * 1 ∂γ := by
      apply (integral_pos_iff_support_of_nonneg_ae hn hg).2
      rw [hsupp]
      exact hm.trans_le (measure_mono (fun w hw => ne_of_gt hw.1))
    have hsub : (∫ w in Set.Ioi t, w - t * 1 ∂γ) =
        (∫ w in Set.Ioi t, w ∂γ) - ∫ w in Set.Ioi t, t * (1 : ℝ) ∂γ :=
      integral_sub i1 (i0.const_mul t)
    rw [hsub, integral_const_mul, h0, h1] at hp
    linarith
  have hanti : StrictAnti lassoH := by
    apply strictAnti_of_deriv_neg
    intro t
    rw [(hderiv t).1.deriv]
    linarith [hgap t]
  refine ⟨hnonneg, hanti, hzero, hderiv, ?_⟩
  intro δ hδ
  have hcont : Continuous lassoH :=
    continuous_iff_continuousAt.mpr fun t => (hderiv t).1.continuousAt
  have hlo : ∃ a : ℝ, δ / 2 < lassoH a := by
    let a : ℝ := -(δ + 1)
    have ha : a < 0 := by dsimp [a]; linarith
    have hhalf : lassoPhi 0 = 1 / 2 := by
      have hz := (htail 0).2.1
      rw [neg_zero] at hz
      linarith
    have hm : 1 / 2 ≤ lassoPhi (-a) := by
      rw [← hhalf]
      exact monotone_cdf (gaussianReal 0 1) (show 0 ≤ -a by linarith)
    have hlow : (1 + a ^ 2) * (1 / 2) ≤ lassoH a := by
      unfold lassoH
      have h₁ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1 + a ^ 2)
      have h₂ := mul_nonpos_of_nonpos_of_nonneg ha.le (hφpos a).le
      linarith
    refine ⟨a, lt_of_lt_of_le ?_ hlow⟩
    dsimp [a]
    nlinarith [sq_nonneg δ]
  have hhi : ∃ b : ℝ, lassoH b < δ / 2 := by
    have hlt : ∀ᶠ x : ℝ in Filter.atBot, lassoPhi x < δ / 2 :=
      (tendsto_cdf_atBot (gaussianReal 0 1)).eventually_lt_const (by linarith : 0 < δ / 2)
    obtain ⟨x, hx, hx'⟩ := (hlt.and (Filter.eventually_le_atBot (0 : ℝ))).exists
    have hn : 0 ≤ -x := by linarith
    have hg := mul_le_mul_of_nonneg_left (hgap (-x)).le hn
    refine ⟨-x, ?_⟩
    rw [lassoH, neg_neg] at *
    nlinarith only [hg, hx]
  obtain ⟨a, ha⟩ := hlo
  obtain ⟨b, hb⟩ := hhi
  have hab : a ≤ b := le_of_not_gt fun h => (hanti h).not_gt (hb.trans ha)
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc' hab hcont.continuousOn
    (show δ / 2 ∈ Set.Icc (lassoH b) (lassoH a) from ⟨hb.le, ha.le⟩)
  have hs : {t : ℝ | lassoH t = δ / 2} = {r} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact ⟨fun ht => hanti.injective (ht.trans hr.symm), fun ht => ht ▸ hr⟩
  have hroot : lassoH (lassoAlphaZero δ) = δ / 2 := by
    rwa [lassoAlphaZero, hs, csSup_singleton]
  refine ⟨hroot, ?_, ?_⟩
  · intro hlt
    by_contra! hn
    have hm := hanti.antitone hn
    rw [hroot, hzero] at hm
    linarith
  · intro hge
    by_contra! hn
    have hm := hanti hn
    rw [hroot, hzero] at hm
    linarith
  /- @proof-region region.target-node.session.b9f166a7459b657b end -/

end

end Statlib.Imported

