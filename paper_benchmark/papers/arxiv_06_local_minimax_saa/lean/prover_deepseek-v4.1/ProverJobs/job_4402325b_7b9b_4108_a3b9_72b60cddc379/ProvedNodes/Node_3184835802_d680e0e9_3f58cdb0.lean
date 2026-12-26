import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_213567025_0039809e_9211c83a
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4094185586_bf0e19b8_e48645dd
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_454590184_c672a638_94fdd4b4
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_515227079_f9f85de6_d48a58ec

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem fiberwise_compact_minimax_d680e0e9 : ∀ {T : Type*} [MetricSpace T] [CompactSpace T] [Nonempty T]
      [MeasurableSpace T] [BorelSpace T]
    (d N : ℕ) (Omega : Set (Vec d))
    (hOmega_nonempty : Omega.Nonempty)
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (theta : T → Vec d) (htheta : Continuous theta)
    (nu : T → Measure (Vec N))
    (hnu_prob : ∀ t : T, IsProbabilityMeasure (nu t))
    (hnu_tv : ∀ t : T,
      Tendsto
        (fun s : T =>
          sSup { r : ℝ | ∃ A : Set (Vec N), MeasurableSet A ∧
            r = |((nu s) A).toReal - ((nu t) A).toReal| })
        (𝓝 t) (𝓝 (0 : ℝ))),
    sInf { r : ℝ | ∃ pi : Vec N → Vec d,
      Measurable pi ∧ (∀ x : Vec N, pi x ∈ Omega) ∧
      r = sSup { y : ℝ | ∃ t : T,
        y = supportFunction Omega (theta t) -
          ∫ x : Vec N, eucDot (pi x) (theta t) ∂(nu t) } }
    =
    sSup { r : ℝ | ∃ tau : Measure T, IsProbabilityMeasure tau ∧
      r = sInf { s : ℝ | ∃ pi : Vec N → Vec d,
        Measurable pi ∧ (∀ x : Vec N, pi x ∈ Omega) ∧
        s = ∫ t : T,
          (supportFunction Omega (theta t) -
            ∫ x : Vec N, eucDot (pi x) (theta t) ∂(nu t)) ∂tau } } := by
  /- @proof-region region.target-node.session.d3234470a094b264 begin -/
  intro T _ _ _ _ _ d N Omega hOmega_nonempty hOmega_compact hOmega_convex theta htheta nu hnu_prob hnu_tv
  let P : Set (Vec N → Vec d) :=
    { pi | Measurable pi ∧ ∀ x : Vec N, pi x ∈ Omega }
  let q : (Vec N → Vec d) → T → ℝ := fun pi t =>
    supportFunction Omega (theta t) -
      ∫ x : Vec N, eucDot (pi x) (theta t) ∂(nu t)
  have hP_nonempty : P.Nonempty := by
    rcases hOmega_nonempty with ⟨w0, hw0⟩
    refine ⟨fun _ => w0, measurable_const, ?_⟩
    intro x
    exact hw0
  have hUniform := uniform_policy_net_approximation_bf0e19b8
    d N Omega hOmega_nonempty hOmega_compact hOmega_convex theta htheta nu hnu_prob hnu_tv
  rcases hUniform with ⟨hBounds, hEqui, hNet⟩
  let normSum : Vec d → ℝ := fun w => ∑ i : Fin d, |w i|
  have hNormSum_cont : Continuous normSum := by
    dsimp [normSum]
    exact continuous_finset_sum Finset.univ
      (fun i _ => continuous_abs.comp (continuous_apply i))
  have hΩ_img_compact : IsCompact (normSum '' Omega) :=
    hOmega_compact.image hNormSum_cont
  have hΩ_bddAbove : BddAbove (normSum '' Omega) := hΩ_img_compact.bddAbove
  let AΩ : ℝ := sSup (normSum '' Omega)
  have hAΩ_bound : ∀ w : Vec d, w ∈ Omega → normSum w ≤ AΩ := by
    intro w hw
    exact le_csSup hΩ_bddAbove ⟨w, hw, rfl⟩
  have hAΩ_nonneg : 0 ≤ AΩ := by
    rcases hOmega_nonempty with ⟨w, hw⟩
    exact le_trans (Finset.sum_nonneg (fun i _ => abs_nonneg (w i))) (hAΩ_bound w hw)
  let normTheta : T → ℝ := fun t => ∑ i : Fin d, |theta t i|
  have hNormTheta_cont : Continuous normTheta := by
    dsimp [normTheta]
    exact continuous_finset_sum Finset.univ
      (fun i _ => continuous_abs.comp ((continuous_apply i).comp htheta))
  have hTheta_img_compact : IsCompact (normTheta '' (Set.univ : Set T)) :=
    isCompact_univ.image hNormTheta_cont
  have hTheta_bddAbove : BddAbove (normTheta '' (Set.univ : Set T)) :=
    hTheta_img_compact.bddAbove
  let Aθ : ℝ := sSup (normTheta '' (Set.univ : Set T))
  have hAθ_bound : ∀ t : T, normTheta t ≤ Aθ := by
    intro t
    exact le_csSup hTheta_bddAbove ⟨t, Set.mem_univ t, rfl⟩
  have hAθ_nonneg : 0 ≤ Aθ := by
    let t0 : T := Classical.choice (inferInstance : Nonempty T)
    exact le_trans (Finset.sum_nonneg (fun i _ => abs_nonneg (theta t0 i))) (hAθ_bound t0)
  have hdot_bound : ∀ (w : Vec d) (t : T), w ∈ Omega →
      |eucDot w (theta t)| ≤ AΩ * Aθ := by
    intro w t hw
    have hz_abs : ∀ i : Fin d, |theta t i| ≤ Aθ := by
      intro i
      have hle : |theta t i| ≤ normTheta t :=
        Finset.single_le_sum (f := fun j => |theta t j|) (s := Finset.univ)
          (fun j _ => abs_nonneg (theta t j)) (Finset.mem_univ i)
      exact le_trans hle (hAθ_bound t)
    calc
      |eucDot w (theta t)| = |∑ i : Fin d, w i * theta t i| := rfl
      _ ≤ ∑ i : Fin d, |w i * theta t i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |w i| * |theta t i| := by simp [abs_mul]
      _ ≤ ∑ i : Fin d, |w i| * Aθ := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact mul_le_mul_of_nonneg_left (hz_abs i) (abs_nonneg (w i))
      _ = normSum w * Aθ := by simp [normSum, Finset.sum_mul]
      _ ≤ AΩ * Aθ := mul_le_mul_of_nonneg_right (hAΩ_bound w hw) hAθ_nonneg
  have hsupport_bound : ∀ t : T,
      |supportFunction Omega (theta t)| ≤ AΩ * Aθ := by
    intro t
    have hupper : supportFunction Omega (theta t) ≤ AΩ * Aθ := by
      dsimp [supportFunction]
      refine Real.iSup_le ?_ (mul_nonneg hAΩ_nonneg hAθ_nonneg)
      intro w
      exact (abs_le.mp (hdot_bound (w : Vec d) t w.2)).2
    rcases hOmega_nonempty with ⟨w0, hw0⟩
    have hlower0 : -(AΩ * Aθ) ≤ eucDot w0 (theta t) :=
      (abs_le.mp (hdot_bound w0 t hw0)).1
    have hle_sup : eucDot w0 (theta t) ≤ supportFunction Omega (theta t) := by
      dsimp [supportFunction]
      apply le_csSup
      · refine ⟨AΩ * Aθ, ?_⟩
        rintro y ⟨w, rfl⟩
        exact (abs_le.mp (hdot_bound (w : Vec d) t w.2)).2
      · exact ⟨⟨w0, hw0⟩, rfl⟩
    exact abs_le.mpr ⟨le_trans hlower0 hle_sup, hupper⟩
  have hint_bound : ∀ (pi : Vec N → Vec d), Measurable pi →
      (∀ x : Vec N, pi x ∈ Omega) → ∀ t : T,
      |∫ x : Vec N, eucDot (pi x) (theta t) ∂(nu t)| ≤ AΩ * Aθ := by
    intro pi hpi hmem t
    have hint : Integrable (fun x : Vec N => eucDot (pi x) (theta t)) (nu t) :=
      (hBounds pi hpi hmem).1 t
    calc
      |∫ x : Vec N, eucDot (pi x) (theta t) ∂(nu t)|
          = ‖∫ x : Vec N, eucDot (pi x) (theta t) ∂(nu t)‖ := by
              rw [Real.norm_eq_abs]
      _ ≤ ∫ x : Vec N, ‖eucDot (pi x) (theta t)‖ ∂(nu t) :=
            MeasureTheory.norm_integral_le_integral_norm (f := fun x : Vec N =>
              eucDot (pi x) (theta t)) (μ := nu t)
      _ = ∫ x : Vec N, |eucDot (pi x) (theta t)| ∂(nu t) := by
            simp [Real.norm_eq_abs]
      _ ≤ ∫ _x : Vec N, AΩ * Aθ ∂(nu t) := by
            have hint_abs : Integrable (fun x : Vec N => |eucDot (pi x) (theta t)|) (nu t) := by
              simpa [Real.norm_eq_abs] using hint.norm
            refine MeasureTheory.integral_mono hint_abs (integrable_const _) ?_
            intro x
            exact hdot_bound (pi x) t (hmem x)
      _ = AΩ * Aθ := by simp
  have hq_bound : ∀ (pi : Vec N → Vec d), Measurable pi →
      (∀ x : Vec N, pi x ∈ Omega) → ∀ t : T,
      |q pi t| ≤ 2 * (AΩ * Aθ) := by
    intro pi hpi hmem t
    have hs := hsupport_bound t
    have hi := hint_bound pi hpi hmem t
    have htri : |q pi t| ≤ |supportFunction Omega (theta t)| +
        |∫ x : Vec N, eucDot (pi x) (theta t) ∂(nu t)| := by
      dsimp [q]
      have h := norm_sub_le (supportFunction Omega (theta t))
        (∫ x : Vec N, eucDot (pi x) (theta t) ∂(nu t))
      simpa [Real.norm_eq_abs] using h
    linarith
  let Cbound : ℝ := 2 * (AΩ * Aθ)
  have hCbound_nonneg : 0 ≤ Cbound :=
    mul_nonneg (by norm_num) (mul_nonneg hAΩ_nonneg hAθ_nonneg)
  have hq_continuous : ∀ (pi : Vec N → Vec d), Measurable pi →
      (∀ x : Vec N, pi x ∈ Omega) → Continuous (q pi) := by
    intro pi hpi hmem
    rw [Metric.continuous_iff]
    intro t ε hε
    rcases hEqui (ε / 2) (half_pos hε) with ⟨ρ, hρ, hmod⟩
    refine ⟨ρ, hρ, ?_⟩
    intro s hs
    have hle := hmod s t hs pi hpi hmem
    rw [dist_eq_norm, Real.norm_eq_abs]
    linarith
  have hq_integrable : ∀ (pi : Vec N → Vec d), Measurable pi →
      (∀ x : Vec N, pi x ∈ Omega) → ∀ (tau : Measure T),
      IsProbabilityMeasure tau → Integrable (q pi) tau := by
    intro pi hpi hmem tau htau
    haveI : IsProbabilityMeasure tau := htau
    refine MeasureTheory.Integrable.of_bound
      (hq_continuous pi hpi hmem).aestronglyMeasurable Cbound ?_
    refine Filter.Eventually.of_forall ?_
    intro t
    simpa [Cbound, Real.norm_eq_abs] using hq_bound pi hpi hmem t
  have hq_integral_abs_bound : ∀ (pi : Vec N → Vec d), Measurable pi →
      (∀ x : Vec N, pi x ∈ Omega) → ∀ (tau : Measure T),
      IsProbabilityMeasure tau → |∫ t : T, q pi t ∂tau| ≤ Cbound := by
    intro pi hpi hmem tau htau
    haveI : IsProbabilityMeasure tau := htau
    have hq_int := hq_integrable pi hpi hmem tau htau
    calc
      |∫ t : T, q pi t ∂tau| = ‖∫ t : T, q pi t ∂tau‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ∫ t : T, ‖q pi t‖ ∂tau :=
        MeasureTheory.norm_integral_le_integral_norm (f := q pi) (μ := tau)
      _ = ∫ t : T, |q pi t| ∂tau := by
        simp [Real.norm_eq_abs]
      _ ≤ ∫ _t : T, Cbound ∂tau := by
        have hq_abs_int : Integrable (fun t : T => |q pi t|) tau := by
          simpa [Real.norm_eq_abs] using hq_int.norm
        refine MeasureTheory.integral_mono hq_abs_int (integrable_const _) ?_
        intro t
        simpa [Cbound] using hq_bound pi hpi hmem t
      _ = Cbound := by simp
  let Qval : (Vec N → Vec d) → ℝ := fun pi =>
    sSup { y : ℝ | ∃ t : T, y = q pi t }
  let Bval : Measure T → ℝ := fun tau =>
    sInf { s : ℝ | ∃ pi : Vec N → Vec d,
      Measurable pi ∧ (∀ x : Vec N, pi x ∈ Omega) ∧
      s = ∫ t : T, q pi t ∂tau }
  let S1 : Set ℝ := { r : ℝ | ∃ pi : Vec N → Vec d,
    Measurable pi ∧ (∀ x : Vec N, pi x ∈ Omega) ∧ r = Qval pi }
  let S2 : Set ℝ := { r : ℝ | ∃ tau : Measure T,
    IsProbabilityMeasure tau ∧ r = Bval tau }
  have hQ_bddAbove : ∀ (pi : Vec N → Vec d), Measurable pi →
      (∀ x : Vec N, pi x ∈ Omega) →
      BddAbove { y : ℝ | ∃ t : T, y = q pi t } := by
    intro pi hpi hmem
    refine ⟨Cbound, ?_⟩
    rintro y ⟨t, rfl⟩
    exact (abs_le.mp (by simpa [Cbound] using hq_bound pi hpi hmem t)).2
  have hQ_abs_bound : ∀ (pi : Vec N → Vec d), Measurable pi →
      (∀ x : Vec N, pi x ∈ Omega) → |Qval pi| ≤ Cbound := by
    intro pi hpi hmem
    have hbdd := hQ_bddAbove pi hpi hmem
    have hle : Qval pi ≤ Cbound := by
      refine csSup_le ?_ ?_
      · let t0 : T := Classical.choice (inferInstance : Nonempty T)
        exact ⟨q pi t0, t0, rfl⟩
      · intro y hy
        rcases hy with ⟨t, rfl⟩
        exact (abs_le.mp (by simpa [Cbound] using hq_bound pi hpi hmem t)).2
    have hge : -Cbound ≤ Qval pi := by
      let t0 : T := Classical.choice (inferInstance : Nonempty T)
      have hlow : -Cbound ≤ q pi t0 :=
        (abs_le.mp (by simpa [Cbound] using hq_bound pi hpi hmem t0)).1
      exact le_trans hlow (le_csSup hbdd ⟨t0, rfl⟩)
    exact abs_le.mpr ⟨hge, hle⟩
  have hBset_nonempty : ∀ (tau : Measure T),
      ({ s : ℝ | ∃ pi : Vec N → Vec d,
        Measurable pi ∧ (∀ x : Vec N, pi x ∈ Omega) ∧
        s = ∫ t : T, q pi t ∂tau } : Set ℝ).Nonempty := by
    intro tau
    rcases hP_nonempty with ⟨pi, hpi_meas, hpi_mem⟩
    exact ⟨∫ t : T, q pi t ∂tau, pi, hpi_meas, hpi_mem, rfl⟩
  have hBset_bddBelow : ∀ (tau : Measure T), IsProbabilityMeasure tau →
      BddBelow { s : ℝ | ∃ pi : Vec N → Vec d,
        Measurable pi ∧ (∀ x : Vec N, pi x ∈ Omega) ∧
        s = ∫ t : T, q pi t ∂tau } := by
    intro tau htau
    refine ⟨-Cbound, ?_⟩
    rintro s ⟨pi, hpi, hmem, rfl⟩
    exact (abs_le.mp (hq_integral_abs_bound pi hpi hmem tau htau)).1
  have hB_abs_bound : ∀ (tau : Measure T), IsProbabilityMeasure tau →
      |Bval tau| ≤ Cbound := by
    intro tau htau
    have hne := hBset_nonempty tau
    have hbdd := hBset_bddBelow tau htau
    have hle : Bval tau ≤ Cbound := by
      rcases hne with ⟨s, hs⟩
      have hsle := csInf_le hbdd hs
      rcases hs with ⟨pi, hpi, hmem, rfl⟩
      exact le_trans hsle
        (le_of_abs_le (hq_integral_abs_bound pi hpi hmem tau htau))
    have hge : -Cbound ≤ Bval tau := by
      refine le_csInf hne ?_
      intro s hs
      rcases hs with ⟨pi, hpi, hmem, rfl⟩
      exact (abs_le.mp (hq_integral_abs_bound pi hpi hmem tau htau)).1
    exact abs_le.mpr ⟨hge, hle⟩
  have hIntegral_le_Q : ∀ (tau : Measure T), IsProbabilityMeasure tau →
      ∀ (pi : Vec N → Vec d), Measurable pi →
      (∀ x : Vec N, pi x ∈ Omega) →
      ∫ t : T, q pi t ∂tau ≤ Qval pi := by
    intro tau htau pi hpi hmem
    haveI : IsProbabilityMeasure tau := htau
    have hq_int := hq_integrable pi hpi hmem tau htau
    have hconst_int : Integrable (fun _ : T => Qval pi) tau := integrable_const _
    have hmono := MeasureTheory.integral_mono hq_int hconst_int ?_
    · simpa using hmono
    · intro t
      exact le_csSup (hQ_bddAbove pi hpi hmem) ⟨t, rfl⟩
  have hB_le_Q : ∀ (tau : Measure T), IsProbabilityMeasure tau →
      ∀ (pi : Vec N → Vec d), Measurable pi →
      (∀ x : Vec N, pi x ∈ Omega) → Bval tau ≤ Qval pi := by
    intro tau htau pi hpi hmem
    have hbdd := hBset_bddBelow tau htau
    exact le_trans (csInf_le hbdd ⟨pi, hpi, hmem, rfl⟩)
      (hIntegral_le_Q tau htau pi hpi hmem)
  have hS1_nonempty : S1.Nonempty := by
    rcases hP_nonempty with ⟨pi, hpi_meas, hpi_mem⟩
    exact ⟨Qval pi, pi, hpi_meas, hpi_mem, rfl⟩
  have hS1_bddBelow : BddBelow S1 := by
    refine ⟨-Cbound, ?_⟩
    rintro r ⟨pi, hpi_meas, hpi_mem, rfl⟩
    exact (abs_le.mp (hQ_abs_bound pi hpi_meas hpi_mem)).1
  have hS2_nonempty : S2.Nonempty := by
    let t0 : T := Classical.choice (inferInstance : Nonempty T)
    refine ⟨Bval (Measure.dirac t0), Measure.dirac t0, ?_, rfl⟩
    infer_instance
  have hweak : sSup S2 ≤ sInf S1 := by
    refine csSup_le hS2_nonempty ?_
    intro r hr
    rcases hr with ⟨tau, htau, rfl⟩
    refine le_csInf hS1_nonempty ?_
    intro a ha
    rcases ha with ⟨pi, hpi_meas, hpi_mem, rfl⟩
    exact hB_le_Q tau htau pi hpi_meas hpi_mem
  have hUpperStep : ∀ ε : ℝ, 0 < ε → sInf S1 ≤ sSup S2 + ε := by
    intro ε hε
    rcases hNet ε hε with ⟨F, hF, hFnet⟩
    let SF : Set ℝ := { r : ℝ | ∃ pi : Vec N → Vec d,
      Measurable pi ∧ (∀ x : Vec N, pi x ∈ Omega) ∧
      r = F.sup' hF (fun s => q pi s) }
    have hQ_le_supF : ∀ (pi : Vec N → Vec d), Measurable pi →
        (∀ x : Vec N, pi x ∈ Omega) →
        Qval pi ≤ F.sup' hF (fun s => q pi s) + ε := by
      intro pi hpi hmem
      refine csSup_le ?_ ?_
      · let t0 : T := Classical.choice (inferInstance : Nonempty T)
        exact ⟨q pi t0, t0, rfl⟩
      · intro y hy
        rcases hy with ⟨t, rfl⟩
        rcases hFnet pi hpi hmem t with ⟨s, hsF, hdist⟩
        have h1 : q pi t ≤ q pi s + ε := by
          have hs := (abs_le.mp hdist).2
          linarith
        have h2 : q pi s ≤ F.sup' hF (fun s => q pi s) :=
          Finset.le_sup' (f := fun s => q pi s) hsF
        linarith
    have hSF_nonempty : SF.Nonempty := by
      rcases hS1_nonempty with ⟨qval, pi, hpi_meas, hpi_mem, _⟩
      refine ⟨F.sup' hF (fun s => q pi s), pi, hpi_meas, hpi_mem, rfl⟩
    have hInf_le_SF : sInf S1 ≤ sInf SF + ε := by
      have hlow : sInf S1 - ε ≤ sInf SF := by
        refine le_csInf hSF_nonempty ?_
        intro r hr
        rcases hr with ⟨pi, hpi, hmem, rfl⟩
        have hSinfl_le_Q := csInf_le hS1_bddBelow
          (show Qval pi ∈ S1 from ⟨pi, hpi, hmem, rfl⟩)
        have hQle := hQ_le_supF pi hpi hmem
        linarith
      linarith
    have hfinite := finite_net_policy_bound_by_prior_sup_f9f85de6
      d N Omega hOmega_nonempty hOmega_compact hOmega_convex theta htheta nu hnu_prob hnu_tv F hF
    have hfinite' : sInf SF ≤ sSup S2 := by
      simpa [SF, S2, Bval, q] using hfinite
    linarith
  have hupper : sInf S1 ≤ sSup S2 := le_of_forall_pos_le_add hUpperStep
  have hEq : sInf S1 = sSup S2 := le_antisymm hupper hweak
  simpa [S1, S2, Qval, Bval, q] using hEq
  /- @proof-region region.target-node.session.d3234470a094b264 end -/

end Statlib.Imported

