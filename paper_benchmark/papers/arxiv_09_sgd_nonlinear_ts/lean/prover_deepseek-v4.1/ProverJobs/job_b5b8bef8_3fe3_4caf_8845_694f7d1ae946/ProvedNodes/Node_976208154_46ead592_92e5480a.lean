import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_1235189610_1c750baa_d3333001

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem coupling_bound_46ead592 : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (T : 𝒳 → Vec d → Vec d)
    (hT_meas : Measurable (fun q : 𝒳 × Vec d => T q.1 q.2))
    (Y : ℕ → Ω → 𝒳)
    (hY_indep : iIndepFun Y μΩ)
    (hY_meas : ∀ k, AEMeasurable (Y k) μΩ)
    (hY_law : ∀ k, Measure.map (Y k) μΩ = ν)
    (p : ℝ) (hp : 1 < p)
    (r : ℝ) (hr_nonneg : 0 ≤ r) (hr_lt_one : r < 1)
    (h_contract : ∀ θ θ' : Vec d,
      eLpNorm (fun x : 𝒳 => T x θ - T x θ') (ENNReal.ofReal p) ν
        ≤ ENNReal.ofReal (r * ‖θ - θ'‖))
    (π : Measure (Vec d)) [IsProbabilityMeasure π]
    (hπ_moment : pMoment π p < ⊤)
    (θ0 : Vec d),
    ∀ k : ℕ,
      eLpNorm
        (fun q : Ω × Vec d =>
          Nat.rec (motive := fun _ => Vec d) θ0
            (fun j ih => T (liftX (d := d) Y j q) ih) k
          - Nat.rec (motive := fun _ => Vec d) q.2
            (fun j ih => T (liftX (d := d) Y j q) ih) k)
        (ENNReal.ofReal p) (μΩ.prod π)
        ≤ ENNReal.ofReal
            (r ^ k * (∫ y : Vec d, ‖θ0 - y‖ ^ p ∂π) ^ (1 / p)) := by
  /- @proof-region region.target-node.session.4c5274bfb175d66b begin -/
  intro d hd 𝒳 _ Ω _ ν _ μΩ _ T hT_meas Y hY_indep hY_meas hY_law p hp r hr_nonneg
    hr_lt_one h_contract π _ hπ_moment θ0 k
  let A : ℕ → Ω × Vec d → Vec d := fun n q =>
    Nat.rec (motive := fun _ => Vec d) θ0
      (fun j ih => T (liftX (d := d) Y j q) ih) n
  let B : ℕ → Ω × Vec d → Vec d := fun n q =>
    Nat.rec (motive := fun _ => Vec d) q.2
      (fun j ih => T (liftX (d := d) Y j q) ih) n
  have hYlift (j : ℕ) :
      AEMeasurable (fun q : Ω × Vec d => Y j q.1) (μΩ.prod π) := by
    have hmap : Measure.map Prod.fst (μΩ.prod π) = μΩ := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hme : AEMeasurable (Y j) (Measure.map Prod.fst (μΩ.prod π)) := by
      simpa [hmap] using hY_meas j
    simpa [Function.comp] using hme.comp_measurable measurable_fst
  have hA_meas : ∀ n, AEMeasurable (A n) (μΩ.prod π) := by
    intro n
    induction n with
    | zero =>
        simpa [A] using
          (aemeasurable_const :
            AEMeasurable (fun _ : Ω × Vec d => θ0) (μΩ.prod π))
    | succ j ih =>
        have hp1 : AEMeasurable
            (fun q : Ω × Vec d => (liftX (d := d) Y j q, A j q)) (μΩ.prod π) := by
          simpa [liftX] using (hYlift j).prodMk ih
        have hcomp := hT_meas.comp_aemeasurable hp1
        simpa [A, Function.comp] using hcomp
  have hB_meas : ∀ n, AEMeasurable (B n) (μΩ.prod π) := by
    intro n
    induction n with
    | zero =>
        simpa [B] using (measurable_snd.aemeasurable :
          AEMeasurable (fun q : Ω × Vec d => q.2) (μΩ.prod π))
    | succ j ih =>
        have hp1 : AEMeasurable
            (fun q : Ω × Vec d => (liftX (d := d) Y j q, B j q)) (μΩ.prod π) := by
          simpa [liftX] using (hYlift j).prodMk ih
        have hcomp := hT_meas.comp_aemeasurable hp1
        simpa [B, Function.comp] using hcomp
  have hdiff_meas :
      AEMeasurable (fun q : Ω × Vec d => A k q - B k q) (μΩ.prod π) := by
    have hpairs := (hA_meas k).prodMk (hB_meas k)
    have hcomp := measurable_sub.comp_aemeasurable hpairs
    simpa [Function.comp] using hcomp
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hp_nonneg : 0 ≤ p := hp_pos.le
  have hq0 : ENNReal.ofReal p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hp_pos)
  have hqtop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_nonneg
  have hdep (y : Vec d) :
      eLpNorm (fun ω : Ω => A k (ω, y) - B k (ω, y))
        (ENNReal.ofReal p) μΩ
        ≤ ENNReal.ofReal (r ^ k * ‖θ0 - y‖) := by
    simpa [A, B, liftX] using
      (iterated_contraction_1c750baa (d := d) hd ν μΩ T hT_meas Y hY_indep hY_meas
        hY_law p hp r hr_nonneg h_contract k θ0 y)
  have hinner (y : Vec d) :
      ∫⁻ ω : Ω, ‖A k (ω, y) - B k (ω, y)‖ₑ ^ p ∂μΩ
        ≤ ENNReal.ofReal ((r ^ k * ‖θ0 - y‖) ^ p) := by
    let E := eLpNorm (fun ω : Ω => A k (ω, y) - B k (ω, y))
      (ENNReal.ofReal p) μΩ
    have hEpow : E ^ p ≤ (ENNReal.ofReal (r ^ k * ‖θ0 - y‖)) ^ p :=
      ENNReal.rpow_le_rpow (hdep y) hp_nonneg
    have hEeq : E =
        (∫⁻ ω : Ω, ‖A k (ω, y) - B k (ω, y)‖ₑ ^ p ∂μΩ) ^ (1 / p) := by
      simpa [E, hqto] using
        (eLpNorm_eq_lintegral_rpow_enorm (p := ENNReal.ofReal p) hq0 hqtop
          (f := fun ω : Ω => A k (ω, y) - B k (ω, y)))
    have hLpow :
        (∫⁻ ω : Ω, ‖A k (ω, y) - B k (ω, y)‖ₑ ^ p ∂μΩ) ^ ((1 / p) * p)
          ≤ (ENNReal.ofReal (r ^ k * ‖θ0 - y‖)) ^ p := by
      calc
        (∫⁻ ω : Ω, ‖A k (ω, y) - B k (ω, y)‖ₑ ^ p ∂μΩ) ^ ((1 / p) * p)
            = ((∫⁻ ω : Ω, ‖A k (ω, y) - B k (ω, y)‖ₑ ^ p ∂μΩ) ^
                (1 / p)) ^ p := ENNReal.rpow_mul _ _ _
        _ = E ^ p := by rw [← hEeq]
        _ ≤ (ENNReal.ofReal (r ^ k * ‖θ0 - y‖)) ^ p := hEpow
    have hmul : (1 / p) * p = 1 := by field_simp [hp_pos.ne']
    have hbase_nonneg : 0 ≤ r ^ k * ‖θ0 - y‖ :=
      mul_nonneg (pow_nonneg hr_nonneg k) (norm_nonneg _)
    have hright : (ENNReal.ofReal (r ^ k * ‖θ0 - y‖)) ^ p =
        ENNReal.ofReal ((r ^ k * ‖θ0 - y‖) ^ p) :=
      ENNReal.ofReal_rpow_of_nonneg hbase_nonneg hp_nonneg
    rw [hmul, ENNReal.rpow_one, hright] at hLpow
    exact hLpow
  have hΦ_meas :
      AEMeasurable
        (fun q : Ω × Vec d => ‖A k q - B k q‖ₑ ^ p) (μΩ.prod π) := by
    have h1 := hdiff_meas.enorm
    have h2 := (ENNReal.continuous_rpow_const (y := p)).measurable.comp_aemeasurable h1
    simpa [Function.comp] using h2
  have hton :
      ∫⁻ q : Ω × Vec d, ‖A k q - B k q‖ₑ ^ p ∂(μΩ.prod π)
        = ∫⁻ y : Vec d,
            ∫⁻ ω : Ω, ‖A k (ω, y) - B k (ω, y)‖ₑ ^ p ∂μΩ ∂π := by
    simpa using
      (lintegral_prod_symm
        (μ := μΩ) (ν := π)
        (fun q : Ω × Vec d => ‖A k q - B k q‖ₑ ^ p) hΦ_meas)
  have hL_bound :
      ∫⁻ q : Ω × Vec d, ‖A k q - B k q‖ₑ ^ p ∂(μΩ.prod π)
        ≤ ∫⁻ y : Vec d, ENNReal.ofReal ((r ^ k * ‖θ0 - y‖) ^ p) ∂π := by
    rw [hton]
    exact lintegral_mono hinner
  have hc_nonneg : 0 ≤ r ^ k := pow_nonneg hr_nonneg k
  have hnorm_meas :
      AEMeasurable (fun y : Vec d => ‖θ0 - y‖ₑ ^ p) π := by
    have hsub : AEMeasurable (fun y : Vec d => θ0 - y) π :=
      (measurable_const.sub measurable_id).aemeasurable
    have h1 := hsub.enorm
    have h2 := (ENNReal.continuous_rpow_const (y := p)).measurable.comp_aemeasurable h1
    simpa [Function.comp] using h2
  have hg_lt_top : ∫⁻ y : Vec d, ‖y‖ₑ ^ p ∂π < ⊤ := by
    have hfun : (fun y : Vec d => ‖y‖ₑ ^ p)
        = (fun y : Vec d => ENNReal.ofReal (‖y‖ ^ p)) := by
      funext y
      rw [← ofReal_norm_eq_enorm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg y) hp_nonneg]
    have h := hπ_moment
    rw [pMoment, ← hfun] at h
    exact h
  have hf_meas :
      AEMeasurable (fun _ : Vec d => ‖θ0‖ₑ) π := aemeasurable_const
  have hf_lt_top : ∫⁻ _ : Vec d, ‖θ0‖ₑ ^ p ∂π < ⊤ := by
    rw [lintegral_const, measure_univ, mul_one]
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.rpow_lt_top_of_nonneg hp_nonneg ENNReal.ofReal_ne_top
  have hadd_lt_top :
      ∫⁻ y : Vec d, (‖θ0‖ₑ + ‖y‖ₑ) ^ p ∂π < ⊤ :=
    ENNReal.lintegral_rpow_add_lt_top_of_lintegral_rpow_lt_top
      hf_meas hf_lt_top hg_lt_top hp.le
  have hI_lt_top : ∫⁻ y : Vec d, ‖θ0 - y‖ₑ ^ p ∂π < ⊤ := by
    have hle :
        ∫⁻ y : Vec d, ‖θ0 - y‖ₑ ^ p ∂π
          ≤ ∫⁻ y : Vec d, (‖θ0‖ₑ + ‖y‖ₑ) ^ p ∂π := by
      refine lintegral_mono ?_
      intro y
      exact ENNReal.rpow_le_rpow enorm_sub_le hp_nonneg
    exact lt_of_le_of_lt hle hadd_lt_top
  have hI_integrable : Integrable (fun y : Vec d => ‖θ0 - y‖ ^ p) π := by
    have h := integrable_toReal_of_lintegral_ne_top hnorm_meas (ne_of_lt hI_lt_top)
    convert h using 1
    funext y
    rw [← ofReal_norm_eq_enorm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (θ0 - y)) hp_nonneg,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg (θ0 - y)) p)]
  have hmeasure_eq :
      ENNReal.ofReal (∫ y : Vec d, ‖θ0 - y‖ ^ p ∂π)
        = ∫⁻ y : Vec d, ENNReal.ofReal (‖θ0 - y‖ ^ p) ∂π :=
    ofReal_integral_eq_lintegral_ofReal hI_integrable
      (Filter.Eventually.of_forall
        (fun y => Real.rpow_nonneg (norm_nonneg (θ0 - y)) p))
  have hI_nonneg : 0 ≤ ∫ y : Vec d, ‖θ0 - y‖ ^ p ∂π :=
    integral_nonneg (fun y => Real.rpow_nonneg (norm_nonneg (θ0 - y)) p)
  have hsum_rewrite :
      ∫⁻ y : Vec d, ENNReal.ofReal ((r ^ k * ‖θ0 - y‖) ^ p) ∂π
        = ENNReal.ofReal ((r ^ k) ^ p) *
            ∫⁻ y : Vec d, ENNReal.ofReal (‖θ0 - y‖ ^ p) ∂π := by
    calc
      ∫⁻ y : Vec d, ENNReal.ofReal ((r ^ k * ‖θ0 - y‖) ^ p) ∂π
          = ∫⁻ y : Vec d,
              ENNReal.ofReal ((r ^ k) ^ p) *
                ENNReal.ofReal (‖θ0 - y‖ ^ p) ∂π := by
            apply lintegral_congr
            intro y
            rw [Real.mul_rpow hc_nonneg (norm_nonneg (θ0 - y)),
              ENNReal.ofReal_mul (Real.rpow_nonneg hc_nonneg p)]
      _ = ENNReal.ofReal ((r ^ k) ^ p) *
            ∫⁻ y : Vec d, ENNReal.ofReal (‖θ0 - y‖ ^ p) ∂π :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hL_bound' :
      ∫⁻ q : Ω × Vec d, ‖A k q - B k q‖ₑ ^ p ∂(μΩ.prod π)
        ≤ ENNReal.ofReal ((r ^ k) ^ p) *
            ∫⁻ y : Vec d, ENNReal.ofReal (‖θ0 - y‖ ^ p) ∂π := by
    rw [← hsum_rewrite]
    exact hL_bound
  have hI_eq :
      ENNReal.ofReal ((r ^ k) ^ p) *
          ∫⁻ y : Vec d, ENNReal.ofReal (‖θ0 - y‖ ^ p) ∂π
        = ENNReal.ofReal ((r ^ k) ^ p) *
            ENNReal.ofReal (∫ y : Vec d, ‖θ0 - y‖ ^ p ∂π) := by
    rw [hmeasure_eq]
  have hroot :
      (ENNReal.ofReal ((r ^ k) ^ p) *
          ENNReal.ofReal (∫ y : Vec d, ‖θ0 - y‖ ^ p ∂π)) ^ (1 / p)
        = ENNReal.ofReal
            (r ^ k * (∫ y : Vec d, ‖θ0 - y‖ ^ p ∂π) ^ (1 / p)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc_nonneg p)]
    rw [ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hc_nonneg p) hI_nonneg)
      (one_div_nonneg.mpr hp_nonneg)]
    congr 1
    rw [Real.mul_rpow (Real.rpow_nonneg hc_nonneg p) hI_nonneg]
    congr 1
    have hpmul : p * (1 / p) = 1 := by field_simp [hp_pos.ne']
    rw [← Real.rpow_mul hc_nonneg, hpmul, Real.rpow_one]
  change eLpNorm (fun q : Ω × Vec d => A k q - B k q)
      (ENNReal.ofReal p) (μΩ.prod π)
    ≤ ENNReal.ofReal
      (r ^ k * (∫ y : Vec d, ‖θ0 - y‖ ^ p ∂π) ^ (1 / p))
  have hnorm_eq :
      eLpNorm (fun q : Ω × Vec d => A k q - B k q)
        (ENNReal.ofReal p) (μΩ.prod π)
        = (∫⁻ q : Ω × Vec d, ‖A k q - B k q‖ₑ ^ p ∂(μΩ.prod π)) ^
            (1 / p) := by
    simpa [hqto] using
      (eLpNorm_eq_lintegral_rpow_enorm (μ := μΩ.prod π) hq0 hqtop
        (f := fun q : Ω × Vec d => A k q - B k q))
  rw [hnorm_eq]
  calc
    (∫⁻ q : Ω × Vec d, ‖A k q - B k q‖ₑ ^ p ∂(μΩ.prod π)) ^ (1 / p)
        ≤ (ENNReal.ofReal ((r ^ k) ^ p) *
            ENNReal.ofReal (∫ y : Vec d, ‖θ0 - y‖ ^ p ∂π)) ^ (1 / p) := by
          apply ENNReal.rpow_le_rpow
          · simpa [hI_eq] using hL_bound'
          · exact one_div_nonneg.mpr hp_nonneg
    _ = ENNReal.ofReal
          (r ^ k * (∫ y : Vec d, ‖θ0 - y‖ ^ p ∂π) ^ (1 / p)) := hroot
  /- @proof-region region.target-node.session.4c5274bfb175d66b end -/

end Statlib.Imported

