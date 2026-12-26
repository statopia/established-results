import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem weighted_energy_cauchy_schwarz_4a1356de : ∀ (d : ℕ) (lam : ℝ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (μ : Measure (DataSpace d)) (hμ : IsProbabilityMeasure μ)
    (hac : μ ≪ (volume : Measure (DataSpace d)))
    (g v : DataSpace d → ℝ)
    (hg_lip : LocallyLipschitz g) (hv_lip : LocallyLipschitz v)
    (hg_energy : Integrable
      (fun x : DataSpace d => lam * (g x) ^ 2 + (1 - lam) * gradSq g x) μ)
    (hv_energy : Integrable
      (fun x : DataSpace d => lam * (v x) ^ 2 + (1 - lam) * gradSq v x) μ),
    let E : ℝ := ∫ x : DataSpace d,
      lam * (g x) ^ 2 + (1 - lam) * gradSq g x ∂μ
    let H : ℝ := ∫ x : DataSpace d,
      lam * (v x) ^ 2 + (1 - lam) * gradSq v x ∂μ
    let L : ℝ :=
      if lam = 1 then (∫ x : DataSpace d, v x * g x ∂μ)
      else lam * (∫ x : DataSpace d, v x * g x ∂μ) +
        (1 - lam) * (∫ x : DataSpace d, gradInner v g x ∂μ)
    0 ≤ E ∧ 0 ≤ H ∧
    Integrable (fun x : DataSpace d => (v x) ^ 2) μ ∧
    Integrable (fun x : DataSpace d => (g x) ^ 2) μ ∧
    Integrable (fun x : DataSpace d => v x * g x) μ ∧
    (lam < 1 →
      Integrable (fun x : DataSpace d => gradSq v x) μ ∧
      Integrable (fun x : DataSpace d => gradSq g x) μ ∧
      Integrable (fun x : DataSpace d => gradInner v g x) μ) ∧
    L ^ 2 ≤ H * E := by
  /- @proof-region region.target-node.session.f36ccbd432c04b5f begin -/
  intro d lam hlam_pos hlam_le μ hμ hac g v hg_lip hv_lip hg_energy hv_energy
  dsimp only
  set E : ℝ := ∫ x : DataSpace d,
    lam * (g x) ^ 2 + (1 - lam) * gradSq g x ∂μ with hEdef
  set H : ℝ := ∫ x : DataSpace d,
    lam * (v x) ^ 2 + (1 - lam) * gradSq v x ∂μ with hHdef
  set L : ℝ :=
    if lam = 1 then (∫ x : DataSpace d, v x * g x ∂μ)
    else lam * (∫ x : DataSpace d, v x * g x ∂μ) +
      (1 - lam) * (∫ x : DataSpace d, gradInner v g x ∂μ) with hLdef
  have hgradSq_nonneg : ∀ (f : DataSpace d → ℝ) (x : DataSpace d), 0 ≤ gradSq f x := by
    intro f x
    unfold gradSq
    exact Finset.sum_nonneg fun a _ => sq_nonneg (pderiv f x a)
  have hv_cont : Continuous v := hv_lip.continuous
  have hg_cont : Continuous g := hg_lip.continuous
  have h_lam_v2_int : Integrable (fun x : DataSpace d => lam * (v x) ^ 2) μ := by
    refine hv_energy.mono' ((continuous_const.mul (hv_cont.pow 2)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam_pos.le (sq_nonneg (v x)))]
      exact le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hlam_le) (hgradSq_nonneg v x))
  have hv2_int : Integrable (fun x : DataSpace d => (v x) ^ 2) μ := by
    have h := h_lam_v2_int.const_mul lam⁻¹
    convert h using 1
    ext x
    field_simp [hlam_pos.ne']
  have h_lam_g2_int : Integrable (fun x : DataSpace d => lam * (g x) ^ 2) μ := by
    refine hg_energy.mono' ((continuous_const.mul (hg_cont.pow 2)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam_pos.le (sq_nonneg (g x)))]
      exact le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hlam_le) (hgradSq_nonneg g x))
  have hg2_int : Integrable (fun x : DataSpace d => (g x) ^ 2) μ := by
    have h := h_lam_g2_int.const_mul lam⁻¹
    convert h using 1
    ext x
    field_simp [hlam_pos.ne']
  have hv2_add_g2_int : Integrable
      (fun x : DataSpace d => ((v x) ^ 2 + (g x) ^ 2) / 2) μ := by
    have h := (hv2_int.add hg2_int).const_mul (1 / 2 : ℝ)
    convert h using 1
    ext x
    simp only [Pi.add_apply]
    ring_nf
  have hvg_int : Integrable (fun x : DataSpace d => v x * g x) μ := by
    refine hv2_add_g2_int.mono' ((hv_cont.mul hg_cont).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_abs (v x), sq_abs (g x), sq_nonneg (|v x| - |g x|)]
  have hpderiv_meas : ∀ (f : DataSpace d → ℝ) (a : Fin d),
      Measurable (fun x : DataSpace d => pderiv f x a) := by
    intro f a
    unfold pderiv
    have hcont : Continuous (fun L : DataSpace d →L[ℝ] ℝ =>
        L (Pi.single a (1 : ℝ))) := continuous_eval_const _
    exact hcont.measurable.comp (measurable_fderiv ℝ f)
  have hgradInner_meas : Measurable (fun x : DataSpace d => gradInner v g x) := by
    unfold gradInner
    exact Finset.measurable_sum Finset.univ fun a _ =>
      (hpderiv_meas v a).mul (hpderiv_meas g a)
  have h_inner_abs_bound : ∀ x : DataSpace d,
      |gradInner v g x| ≤ (gradSq v x + gradSq g x) / 2 := by
    intro x
    unfold gradInner gradSq
    calc
      |∑ a : Fin d, pderiv v x a * pderiv g x a|
          ≤ ∑ a : Fin d, |pderiv v x a * pderiv g x a| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin d,
          ((pderiv v x a) ^ 2 + (pderiv g x a) ^ 2) / 2 := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [abs_mul]
            nlinarith [sq_abs (pderiv v x a), sq_abs (pderiv g x a),
              sq_nonneg (|pderiv v x a| - |pderiv g x a|)]
      _ = (∑ a : Fin d, (pderiv v x a) ^ 2 +
            ∑ a : Fin d, (pderiv g x a) ^ 2) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hgradSq_v_int_of_lt : lam < 1 → Integrable (fun x : DataSpace d => gradSq v x) μ := by
    intro hlam_lt
    have hsub := hv_energy.sub h_lam_v2_int
    have hscaled : Integrable (fun x : DataSpace d => (1 - lam) * gradSq v x) μ := by
      convert hsub using 1
      ext x
      simp only [Pi.sub_apply]
      ring_nf
    have h := hscaled.const_mul (1 - lam)⁻¹
    convert h using 1
    ext x
    have hne : 1 - lam ≠ 0 := by linarith
    field_simp [hne]
  have hgradSq_g_int_of_lt : lam < 1 → Integrable (fun x : DataSpace d => gradSq g x) μ := by
    intro hlam_lt
    have hsub := hg_energy.sub h_lam_g2_int
    have hscaled : Integrable (fun x : DataSpace d => (1 - lam) * gradSq g x) μ := by
      convert hsub using 1
      ext x
      simp only [Pi.sub_apply]
      ring_nf
    have h := hscaled.const_mul (1 - lam)⁻¹
    convert h using 1
    ext x
    have hne : 1 - lam ≠ 0 := by linarith
    field_simp [hne]
  have hgradInner_int_of_lt : lam < 1 → Integrable (fun x : DataSpace d => gradInner v g x) μ := by
    intro hlam_lt
    have hv := hgradSq_v_int_of_lt hlam_lt
    have hg := hgradSq_g_int_of_lt hlam_lt
    have hb : Integrable (fun x : DataSpace d => (gradSq v x + gradSq g x) / 2) μ := by
      have h := (hv.add hg).const_mul (1 / 2 : ℝ)
      convert h using 1
      ext x
      simp only [Pi.add_apply]
      ring_nf
    refine hb.mono' hgradInner_meas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact h_inner_abs_bound x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hEdef]
    exact integral_nonneg fun x =>
      add_nonneg (mul_nonneg hlam_pos.le (sq_nonneg (g x)))
        (mul_nonneg (sub_nonneg.mpr hlam_le) (hgradSq_nonneg g x))
  · rw [hHdef]
    exact integral_nonneg fun x =>
      add_nonneg (mul_nonneg hlam_pos.le (sq_nonneg (v x)))
        (mul_nonneg (sub_nonneg.mpr hlam_le) (hgradSq_nonneg v x))
  · exact hv2_int
  · exact hg2_int
  · exact hvg_int
  · intro hlam_lt
    exact ⟨hgradSq_v_int_of_lt hlam_lt, hgradSq_g_int_of_lt hlam_lt,
      hgradInner_int_of_lt hlam_lt⟩
  · let Av : DataSpace d → ℝ := fun x =>
      lam * (v x) ^ 2 + (1 - lam) * gradSq v x
    let Ag : DataSpace d → ℝ := fun x =>
      lam * (g x) ^ 2 + (1 - lam) * gradSq g x
    let W : DataSpace d → ℝ := fun x =>
      lam * (v x * g x) + (1 - lam) * gradInner v g x
    let I : ℝ := ∫ x : DataSpace d, W x ∂μ
    have hAv_eq : ∫ x : DataSpace d, Av x ∂μ = H := hHdef.symm
    have hAg_eq : ∫ x : DataSpace d, Ag x ∂μ = E := hEdef.symm
    have hW_int : Integrable W μ := by
      by_cases hlam_one : lam = 1
      · have hWfun : W = fun x : DataSpace d => v x * g x := by
          funext x
          simp [W, hlam_one]
        rw [hWfun]
        exact hvg_int
      · have hlam_lt' : lam < 1 := lt_of_le_of_ne hlam_le hlam_one
        have hInner := hgradInner_int_of_lt hlam_lt'
        have hsum := (hvg_int.const_mul lam).add (hInner.const_mul (1 - lam))
        simpa [W] using hsum
    have hsum_quad : ∀ (t : ℝ) (x : DataSpace d),
        ∑ a : Fin d, (pderiv v x a * t - pderiv g x a) ^ 2
          = t ^ 2 * gradSq v x - 2 * t * gradInner v g x + gradSq g x := by
      intro t x
      unfold gradSq gradInner
      calc
        ∑ a : Fin d, (pderiv v x a * t - pderiv g x a) ^ 2
            = ∑ a : Fin d,
                ((pderiv v x a) ^ 2 * t ^ 2 -
                  2 * t * (pderiv v x a * pderiv g x a) +
                  (pderiv g x a) ^ 2) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                ring
        _ = t ^ 2 * (∑ a : Fin d, (pderiv v x a) ^ 2) -
              2 * t * (∑ a : Fin d, pderiv v x a * pderiv g x a) +
              ∑ a : Fin d, (pderiv g x a) ^ 2 := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.sum_mul, Finset.mul_sum]
              rw [show (∑ a : Fin d, (pderiv v x a) ^ 2 * t ^ 2)
                  = ∑ a : Fin d, t ^ 2 * (pderiv v x a) ^ 2 from
                Finset.sum_congr rfl fun a _ => by ring]
    have hquad_point : ∀ (t : ℝ) (x : DataSpace d),
        0 ≤ Av x * t ^ 2 - (2 * t) * W x + Ag x := by
      intro t x
      have hscalar : 0 ≤ lam * (v x * t - g x) ^ 2 :=
        mul_nonneg hlam_pos.le (sq_nonneg _)
      have hgrad : 0 ≤ (1 - lam) *
          ∑ a : Fin d, (pderiv v x a * t - pderiv g x a) ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hlam_le)
          (Finset.sum_nonneg fun a _ => sq_nonneg _)
      have htot := add_nonneg hscalar hgrad
      have hid : Av x * t ^ 2 - (2 * t) * W x + Ag x =
          lam * (v x * t - g x) ^ 2 +
            (1 - lam) * ∑ a : Fin d,
              (pderiv v x a * t - pderiv g x a) ^ 2 := by
        dsimp only [Av, Ag, W]
        rw [hsum_quad t x]
        ring
      rw [hid]
      exact htot
    have hQuadInt : ∀ t : ℝ, 0 ≤ H * t ^ 2 - (2 * t) * I + E := by
      intro t
      have hAv_t : Integrable (fun x : DataSpace d => Av x * t ^ 2) μ :=
        hv_energy.mul_const (t ^ 2)
      have hW_t : Integrable (fun x : DataSpace d => (2 * t) * W x) μ :=
        hW_int.const_mul (2 * t)
      have hAg_int : Integrable Ag μ := hg_energy
      have hQ_int : Integrable
          (fun x : DataSpace d => Av x * t ^ 2 - (2 * t) * W x + Ag x) μ :=
        (hAv_t.sub hW_t).add hAg_int
      have hnonneg : 0 ≤
          ∫ x : DataSpace d, Av x * t ^ 2 - (2 * t) * W x + Ag x ∂μ :=
        integral_nonneg fun x => hquad_point t x
      have hint_eq :
          ∫ x : DataSpace d, Av x * t ^ 2 - (2 * t) * W x + Ag x ∂μ
            = H * t ^ 2 - (2 * t) * I + E := by
        calc
          ∫ x : DataSpace d, Av x * t ^ 2 - (2 * t) * W x + Ag x ∂μ
              = (∫ x : DataSpace d, Av x * t ^ 2 ∂μ) -
                  (∫ x : DataSpace d, (2 * t) * W x ∂μ) +
                  (∫ x : DataSpace d, Ag x ∂μ) := by
                  have hInt1 :
                      ∫ x : DataSpace d, Av x * t ^ 2 - (2 * t) * W x + Ag x ∂μ
                        = (∫ x : DataSpace d, Av x * t ^ 2 - (2 * t) * W x ∂μ) +
                          (∫ x : DataSpace d, Ag x ∂μ) := by
                    have hadd := integral_add (hAv_t.sub hW_t) hAg_int
                    simpa only [Pi.add_apply, Pi.sub_apply] using hadd
                  have hInt2 :
                      ∫ x : DataSpace d, Av x * t ^ 2 - (2 * t) * W x ∂μ
                        = (∫ x : DataSpace d, Av x * t ^ 2 ∂μ) -
                          (∫ x : DataSpace d, (2 * t) * W x ∂μ) := by
                    have hsub := integral_sub hAv_t hW_t
                    simpa only [Pi.sub_apply] using hsub
                  rw [hInt1, hInt2]
          _ = (∫ x : DataSpace d, Av x ∂μ) * t ^ 2 -
                (2 * t) * (∫ x : DataSpace d, W x ∂μ) +
                (∫ x : DataSpace d, Ag x ∂μ) := by
                rw [integral_mul_const, integral_const_mul]
          _ = H * t ^ 2 - (2 * t) * I + E := by
                rw [hAv_eq, hAg_eq]
      rwa [hint_eq] at hnonneg
    have hH_nonneg : 0 ≤ H := by
      rw [hHdef]
      exact integral_nonneg fun x =>
        add_nonneg (mul_nonneg hlam_pos.le (sq_nonneg (v x)))
          (mul_nonneg (sub_nonneg.mpr hlam_le) (hgradSq_nonneg v x))
    have hI_sq : I ^ 2 ≤ H * E := by
      by_cases hHpos : 0 < H
      · have hq := hQuadInt (I / H)
        have hmul : 0 ≤
            H * (H * (I / H) ^ 2 - (2 * (I / H)) * I + E) :=
          mul_nonneg hHpos.le hq
        have hEq : H * (H * (I / H) ^ 2 - (2 * (I / H)) * I + E)
            = H * E - I ^ 2 := by
          field_simp [hHpos.ne']
          ring
        rw [hEq] at hmul
        linarith
      · have hHzero : H = 0 := le_antisymm (le_of_not_gt hHpos) hH_nonneg
        have hIzero : I = 0 := by
          by_contra hIne
          have hq := hQuadInt ((E + 1) / (2 * I))
          rw [hHzero, zero_mul, zero_sub] at hq
          have ht : (2 * ((E + 1) / (2 * I))) * I = E + 1 := by
            field_simp [hIne]
          rw [ht] at hq
          linarith
        rw [hIzero, hHzero]
        simp
    have hL_eq_I : L = I := by
      by_cases hlam_one : lam = 1
      · rw [hLdef, if_pos hlam_one]
        dsimp only [I, W]
        congr 1
        funext x
        simp [hlam_one]
      · have hlam_lt' : lam < 1 := lt_of_le_of_ne hlam_le hlam_one
        have hInner := hgradInner_int_of_lt hlam_lt'
        rw [hLdef, if_neg hlam_one]
        dsimp only [I, W]
        have h1 : Integrable (fun x : DataSpace d => lam * (v x * g x)) μ :=
          hvg_int.const_mul lam
        have h2 : Integrable (fun x : DataSpace d => (1 - lam) * gradInner v g x) μ :=
          hInner.const_mul (1 - lam)
        rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
    rw [hL_eq_I]
    exact hI_sq
  /- @proof-region region.target-node.session.f36ccbd432c04b5f end -/

end Statlib.Imported

