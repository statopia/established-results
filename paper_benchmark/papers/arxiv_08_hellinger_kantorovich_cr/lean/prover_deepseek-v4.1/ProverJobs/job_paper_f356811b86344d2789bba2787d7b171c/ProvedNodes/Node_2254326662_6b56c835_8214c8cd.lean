import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_1141456735_acf5544e_1e587386
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_2752670608_ef5eb573_2407cc7d
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_2769247127_1f45f8c8_2fca6e9b
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ExternalNodes.Node_09d644dca8f0a8aeedfc

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem weighted_cutoff_value_gradient_tendsto_6b56c835 : ∀ {m : ℕ}
    (μ : ℝ → Measure (DataSpace m))
    (hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hmu_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      μ r ≪ (volume : Measure (DataSpace m)))
    (hμ_meas : ∀ (φ : DataSpace m → ℝ), Measurable φ →
      (∃ M : ℝ, ∀ x : DataSpace m, |φ x| ≤ M) →
      Measurable (fun r : {r : ℝ // r ∈ Set.Icc (0 : ℝ) 1} =>
        ∫ x, φ x ∂(μ (r : ℝ))))
    (f : DataSpace m → ℝ)
    (hf_lip : LocallyLipschitz f)
    (hf_sq : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ r) ∂volume < ⊤)
    (hf_grad : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal (gradSq f x) ∂(μ r) ∂volume < ⊤)
    (C : ℝ) (hC : 0 ≤ C)
    (χ : ℝ → DataSpace m → ℝ)
    (hχ_smooth : ∀ R : ℝ, 1 ≤ R → SmoothCompactSupport (χ R))
    (hχ_range : ∀ R : ℝ, 1 ≤ R → ∀ x : DataSpace m,
      0 ≤ χ R x ∧ χ R x ≤ 1)
    (hχ_one : ∀ R : ℝ, 1 ≤ R → ∀ x : DataSpace m,
      euclidNormSq x ≤ R ^ 2 → χ R x = 1)
    (hχ_supp : ∀ R : ℝ, 1 ≤ R →
      Function.support (χ R) ⊆ {x : DataSpace m | euclidNormSq x ≤ (2 * R) ^ 2})
    (hχ_grad : ∀ R : ℝ, 1 ≤ R → ∀ x : DataSpace m,
      Real.sqrt (euclidNormSq (gradVec (χ R) x)) ≤ C / R),
    Tendsto
      (fun R : ℝ =>
        ∫⁻ r in Set.Icc (0 : ℝ) 1,
          ∫⁻ x, ENNReal.ofReal ((f x * χ R x - f x) ^ 2) ∂(μ r) ∂volume)
      (Filter.atTop ⊓ Filter.principal {R : ℝ | 1 ≤ R})
      (𝓝 (0 : ENNReal)) ∧
    Tendsto
      (fun R : ℝ =>
        ∫⁻ r in Set.Icc (0 : ℝ) 1,
          ∫⁻ x,
            ENNReal.ofReal
              (euclidNormSq (gradVec (fun y => f y * χ R y) x - gradVec f x))
            ∂(μ r) ∂volume)
      (Filter.atTop ⊓ Filter.principal {R : ℝ | 1 ≤ R})
      (𝓝 (0 : ENNReal)) := by
  /- @proof-region region.target-node.session.8b6556f73dc07e8d begin -/
  intro m μ hprob hmu_ac hμ_meas f hf_lip hf_sq hf_grad C hC χ hχ_smooth hχ_range hχ_one hχ_supp hχ_grad
  have hle_pr_goal : Filter.atTop ≤ Filter.principal {R : ℝ | 1 ≤ R} :=
    Filter.le_principal_iff.mpr (eventually_ge_atTop 1)
  have hinf_goal : Filter.atTop ⊓ Filter.principal {R : ℝ | 1 ≤ R} = Filter.atTop :=
    inf_eq_left.mpr hle_pr_goal
  rw [hinf_goal]
  have tail_tendsto :
      ∀ (g : DataSpace m → ℝ),
        (∫⁻ t in Set.Icc (0 : ℝ) 1,
          ∫⁻ (x : DataSpace m), ENNReal.ofReal (g x) ∂(μ t) ∂volume) < ⊤ →
        Tendsto
          (fun R : ℝ =>
            ∫⁻ t in Set.Icc (0 : ℝ) 1,
              ∫⁻ (x : DataSpace m),
                ({x : DataSpace m | R ^ 2 < euclidNormSq x}.indicator
                  (fun x : DataSpace m => ENNReal.ofReal (g x))) x ∂(μ t) ∂volume)
          atTop (𝓝 (0 : ENNReal)) := by
    intro g hg
    let Gg : DataSpace m → ENNReal := fun x => ENNReal.ofReal (g x)
    let uR : ℝ → DataSpace m → ENNReal := fun R =>
      {x : DataSpace m | R ^ 2 < euclidNormSq x}.indicator Gg
    let v : ℝ → ENNReal := fun t => ∫⁻ (x : DataSpace m), Gg x ∂(μ t)
    let u : ℝ → ℝ → ENNReal := fun R t => ∫⁻ (x : DataSpace m), uR R x ∂(μ t)
    have hv : ∫⁻ (t : ℝ), v t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) < ⊤ := by
      simpa [v, Gg] using hg
    have hout := antitone_lower_lintegral_tendsto_zero_1f45f8c8
      (volume.restrict (Set.Icc (0 : ℝ) 1)) v hv u
      (by
        intro R hR t
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ {x : DataSpace m | R ^ 2 < euclidNormSq x}
        · simp [u, uR, Gg, hx]
        · simp [u, uR, Gg, hx])
      (by
        intro R S hR hRS t
        apply lintegral_mono
        intro x
        have hRsq : R ^ 2 ≤ S ^ 2 := by nlinarith
        by_cases hxS : x ∈ {x : DataSpace m | S ^ 2 < euclidNormSq x}
        · have hxR : x ∈ {x : DataSpace m | R ^ 2 < euclidNormSq x} := by
            simp only [Set.mem_setOf_eq] at hxS ⊢
            linarith
          simp [uR, Gg, hxS, hxR]
        · simp [uR, Gg, hxS])
      (by
        intro t ht
        have hin := antitone_lower_lintegral_tendsto_zero_1f45f8c8
          (μ t) Gg (by simpa [Gg] using ht) uR
          (by
            intro R hR x
            by_cases hx : x ∈ {x : DataSpace m | R ^ 2 < euclidNormSq x}
            · simp [uR, Gg, hx]
            · simp [uR, Gg, hx])
          (by
            intro R S hR hRS x
            have hRsq : R ^ 2 ≤ S ^ 2 := by nlinarith
            by_cases hxS : x ∈ {x : DataSpace m | S ^ 2 < euclidNormSq x}
            · have hxR : x ∈ {x : DataSpace m | R ^ 2 < euclidNormSq x} := by
                simp only [Set.mem_setOf_eq] at hxS ⊢
                linarith
              simp [uR, Gg, hxS, hxR]
            · simp [uR, Gg, hxS])
          (by
            intro x hxfin
            have hxev : ∀ᶠ R : ℝ in
                Filter.atTop ⊓ Filter.principal {R : ℝ | 1 ≤ R},
                R ^ 2 > euclidNormSq x := by
              have hev1 : ∀ᶠ R : ℝ in Filter.atTop, 1 ≤ R := eventually_ge_atTop 1
              have hev2 : ∀ᶠ R : ℝ in Filter.atTop,
                  Real.sqrt (euclidNormSq x) < R :=
                eventually_gt_atTop (Real.sqrt (euclidNormSq x))
              let l : Filter ℝ :=
                Filter.atTop ⊓ Filter.principal {R : ℝ | 1 ≤ R}
              have hconv : l ≤ Filter.atTop := inf_le_left
              have hev : ∀ᶠ R : ℝ in l, 1 ≤ R ∧ Real.sqrt (euclidNormSq x) < R :=
                (hev1.and hev2).filter_mono hconv
              filter_upwards [hev] with R hR
              have hnonneg : 0 ≤ euclidNormSq x := by
                dsimp [euclidNormSq]
                exact Finset.sum_nonneg (fun a _ => sq_nonneg (x a))
              have hsquare := Real.sq_sqrt hnonneg
              have hRpos : 0 < R := by linarith [hR.1]
              have hsnonneg : 0 ≤ Real.sqrt (euclidNormSq x) :=
                Real.sqrt_nonneg (euclidNormSq x)
              have hsumpos : 0 < R + Real.sqrt (euclidNormSq x) := by linarith
              have hprod := mul_pos (sub_pos.mpr hR.2) hsumpos
              nlinarith [hprod, hsquare]
            have hEq : (fun R : ℝ => uR R x) =ᶠ[
                Filter.atTop ⊓ Filter.principal {R : ℝ | 1 ≤ R}] (fun _ => (0 : ENNReal)) := by
              filter_upwards [hxev] with R hR
              simp [uR, Gg, Set.mem_setOf_eq, not_lt.mpr (le_of_lt hR)]
            exact tendsto_const_nhds.congr' hEq.symm)
        simpa [u, uR, Gg] using hin)
    have hle_pr : Filter.atTop ≤ Filter.principal {R : ℝ | 1 ≤ R} :=
      Filter.le_principal_iff.mpr (eventually_ge_atTop 1)
    have hinf : Filter.atTop ⊓ Filter.principal {R : ℝ | 1 ≤ R} = Filter.atTop :=
      inf_eq_left.mpr hle_pr
    simpa [u, uR, Gg, v, hinf] using hout
  constructor
  · have htail := tail_tendsto (fun x : DataSpace m => (f x) ^ 2) hf_sq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ENNReal)) atTop (𝓝 0))
      htail ?_ ?_
    · filter_upwards with R
      exact zero_le _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      apply lintegral_mono
      intro t
      apply lintegral_mono
      intro x
      have hc := hχ_range R hR x
      have hcx : 0 ≤ χ R x ∧ χ R x ≤ 1 := hc
      by_cases hx : x ∈ {x : DataSpace m | R ^ 2 < euclidNormSq x}
      · simp only [Set.indicator_of_mem hx]
        have hcsq : (χ R x) ^ 2 ≤ χ R x := by
          have h := mul_nonneg hcx.1 (sub_nonneg.mpr hcx.2)
          nlinarith
        have hcm1 : (χ R x - 1) ^ 2 ≤ 1 := by nlinarith
        have hsqle : (f x) ^ 2 * (χ R x - 1) ^ 2 ≤ (f x) ^ 2 := by
          simpa using mul_le_mul_of_nonneg_left hcm1 (sq_nonneg (f x))
        have hreal : (f x * χ R x - f x) ^ 2 ≤ (f x) ^ 2 := by
          calc
            (f x * χ R x - f x) ^ 2 = (f x) ^ 2 * (χ R x - 1) ^ 2 := by ring
            _ ≤ (f x) ^ 2 := hsqle
        exact ENNReal.ofReal_le_ofReal hreal
      · have hmem : x ∉ {x : DataSpace m | R ^ 2 < euclidNormSq x} := hx
        have hnorm : euclidNormSq x ≤ R ^ 2 :=
          le_of_not_gt (by simpa only [Set.mem_setOf_eq] using hx)
        have hχ1 : χ R x = 1 := hχ_one R hR x hnorm
        simp [hmem, hχ1]
  · by_cases hm : 1 ≤ m
    · have hnorm_nonneg : ∀ v : DataSpace m, 0 ≤ euclidNormSq v := by
        intro v
        dsimp [euclidNormSq]
        exact Finset.sum_nonneg (fun a _ => sq_nonneg (v a))
      have hgrad_nonneg : ∀ x : DataSpace m, 0 ≤ gradSq f x := by
        intro x
        dsimp [gradSq]
        exact Finset.sum_nonneg (fun a _ => sq_nonneg (pderiv f x a))
      have hg2 :
          (∫⁻ t in Set.Icc (0 : ℝ) 1,
            ∫⁻ (x : DataSpace m), ENNReal.ofReal (2 * gradSq f x) ∂(μ t) ∂volume) < ⊤ := by
        have hinner : ∀ t : ℝ,
            ∫⁻ (x : DataSpace m), ENNReal.ofReal (2 * gradSq f x) ∂(μ t)
              = (2 : ENNReal) *
                ∫⁻ (x : DataSpace m), ENNReal.ofReal (gradSq f x) ∂(μ t) := by
          intro t
          calc
            ∫⁻ (x : DataSpace m), ENNReal.ofReal (2 * gradSq f x) ∂(μ t)
                = ∫⁻ (x : DataSpace m),
                    (2 : ENNReal) * ENNReal.ofReal (gradSq f x) ∂(μ t) := by
                  apply lintegral_congr
                  intro x
                  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
                  norm_num
            _ = (2 : ENNReal) *
                ∫⁻ (x : DataSpace m), ENNReal.ofReal (gradSq f x) ∂(μ t) :=
                  lintegral_const_mul' 2 _ (by norm_num)
        have houter :
            (∫⁻ t in Set.Icc (0 : ℝ) 1,
              ∫⁻ (x : DataSpace m), ENNReal.ofReal (2 * gradSq f x) ∂(μ t) ∂volume)
              = (2 : ENNReal) *
                ∫⁻ t in Set.Icc (0 : ℝ) 1,
                  ∫⁻ (x : DataSpace m), ENNReal.ofReal (gradSq f x) ∂(μ t) ∂volume := by
          calc
            ∫⁻ t in Set.Icc (0 : ℝ) 1,
              ∫⁻ (x : DataSpace m), ENNReal.ofReal (2 * gradSq f x) ∂(μ t) ∂volume
                = ∫⁻ t in Set.Icc (0 : ℝ) 1,
                    (2 : ENNReal) *
                      ∫⁻ (x : DataSpace m), ENNReal.ofReal (gradSq f x) ∂(μ t) ∂volume := by
                  apply lintegral_congr
                  intro t
                  exact hinner t
            _ = (2 : ENNReal) *
                  ∫⁻ t in Set.Icc (0 : ℝ) 1,
                    ∫⁻ (x : DataSpace m), ENNReal.ofReal (gradSq f x) ∂(μ t) ∂volume :=
                  lintegral_const_mul' 2 _ (by norm_num)
        rw [houter]
        exact ENNReal.mul_lt_top (by norm_num) hf_grad
      have htail2 := tail_tendsto (fun x : DataSpace m => 2 * gradSq f x) hg2
      let F2tot : ENNReal :=
        ∫⁻ t in Set.Icc (0 : ℝ) 1,
          ∫⁻ (x : DataSpace m), ENNReal.ofReal (f x ^ 2) ∂(μ t) ∂volume
      have hF2eq : ENNReal.ofReal F2tot.toReal = F2tot :=
        ENNReal.ofReal_toReal (ne_of_lt (by simpa [F2tot] using hf_sq))
      have hCdiv : Tendsto (fun R : ℝ => C / R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsq : Tendsto (fun R : ℝ => (C / R) ^ 2) atTop (𝓝 0) := by
        simpa [pow_two] using hCdiv.mul hCdiv
      have h2sq : Tendsto (fun R : ℝ => 2 * (C / R) ^ 2) atTop (𝓝 0) := by
        simpa using
          ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (𝓝 2)).mul hsq)
      have hscalar_real :
          Tendsto (fun R : ℝ => (2 * (C / R) ^ 2) * F2tot.toReal) atTop (𝓝 0) := by
        simpa using h2sq.mul_const F2tot.toReal
      have hscalar_comp :
          Tendsto (fun R : ℝ => ENNReal.ofReal ((2 * (C / R) ^ 2) * F2tot.toReal))
            atTop (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp hscalar_real
      have hscalar_lim :
          Tendsto
            (fun R : ℝ => ENNReal.ofReal (2 * (C / R) ^ 2) * F2tot)
            atTop (𝓝 0) := by
        have hEqFun :
            (fun R : ℝ => ENNReal.ofReal (2 * (C / R) ^ 2) * F2tot)
              = fun R : ℝ =>
                  ENNReal.ofReal ((2 * (C / R) ^ 2) * F2tot.toReal) := by
          funext R
          calc
            ENNReal.ofReal (2 * (C / R) ^ 2) * F2tot
                = ENNReal.ofReal (2 * (C / R) ^ 2) *
                    ENNReal.ofReal F2tot.toReal :=
                  congrArg (fun y => ENNReal.ofReal (2 * (C / R) ^ 2) * y) hF2eq.symm
            _ = ENNReal.ofReal ((2 * (C / R) ^ 2) * F2tot.toReal) :=
                  (ENNReal.ofReal_mul
                    (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
                      (sq_nonneg (C / R)))).symm
        rw [hEqFun]
        simpa using hscalar_comp
      have hsum_lim :
          Tendsto
            (fun R : ℝ =>
              (∫⁻ t in Set.Icc (0 : ℝ) 1,
                ∫⁻ (x : DataSpace m),
                  ({x : DataSpace m | R ^ 2 < euclidNormSq x}.indicator
                    (fun x : DataSpace m => ENNReal.ofReal (2 * gradSq f x))) x
                  ∂(μ t) ∂volume)
              + ENNReal.ofReal (2 * (C / R) ^ 2) * F2tot)
            atTop (𝓝 0) := by
        simpa using htail2.add hscalar_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ENNReal)) atTop (𝓝 0))
        hsum_lim ?_ ?_
      · filter_upwards with R
        exact zero_le _
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        have hVmeas :
            AEMeasurable
              (fun t : ℝ =>
                ∫⁻ (x : DataSpace m), ENNReal.ofReal (f x ^ 2) ∂(μ t))
              (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
          measurable_weighted_f_sq_lintegral_acf5544e μ hprob hμ_meas f hf_lip.continuous
        have hf_cont : Continuous f := hf_lip.continuous
        have hf2_meas :
            Measurable (fun x : DataSpace m => ENNReal.ofReal (f x ^ 2)) :=
          ENNReal.continuous_ofReal.measurable.comp ((hf_cont.pow 2).measurable)
        have hrule_vol :
            ∀ᵐ x ∂(volume : Measure (DataSpace m)),
              ∀ a : Fin m,
                pderiv (fun y : DataSpace m => f y * χ R y) x a =
                  χ R x * pderiv f x a + f x * pderiv (χ R) x a :=
          (ae_pderiv_mul_locally_lipschitz_ef5eb573 hm f hf_lip (χ R)
            (hχ_smooth R hR).1).mono (fun x hx => hx.2)
        let sR : ℝ := 2 * (C / R) ^ 2
        let cR : ENNReal := ENNReal.ofReal sR
        have hsR_nonneg : 0 ≤ sR :=
          mul_nonneg (by norm_num) (sq_nonneg (C / R))
        have hpoint :
            ∀ (x : DataSpace m),
              (∀ a : Fin m,
                pderiv (fun y : DataSpace m => f y * χ R y) x a =
                  χ R x * pderiv f x a + f x * pderiv (χ R) x a) →
              ENNReal.ofReal
                (euclidNormSq
                  (gradVec (fun y : DataSpace m => f y * χ R y) x - gradVec f x))
              ≤
                ({x : DataSpace m | R ^ 2 < euclidNormSq x}.indicator
                  (fun x : DataSpace m => ENNReal.ofReal (2 * gradSq f x))) x
                + cR * ENNReal.ofReal (f x ^ 2) := by
          intro x hrule
          have hcoord : ∀ a : Fin m,
              ((gradVec (fun y : DataSpace m => f y * χ R y) x -
                  gradVec f x) a) ^ 2
                ≤ 2 * ((χ R x - 1) * pderiv f x a) ^ 2
                  + 2 * (f x * pderiv (χ R) x a) ^ 2 := by
            intro a
            have hdiff :
                (gradVec (fun y : DataSpace m => f y * χ R y) x -
                    gradVec f x) a =
                  (χ R x - 1) * pderiv f x a +
                    f x * pderiv (χ R) x a := by
              change pderiv (fun y : DataSpace m => f y * χ R y) x a -
                  pderiv f x a = _
              rw [hrule a]
              ring
            rw [hdiff]
            nlinarith [sq_nonneg
              ((χ R x - 1) * pderiv f x a -
                f x * pderiv (χ R) x a)]
          have hsumle :
              euclidNormSq
                (gradVec (fun y : DataSpace m => f y * χ R y) x - gradVec f x)
                ≤ ∑ a : Fin m,
                    (2 * ((χ R x - 1) * pderiv f x a) ^ 2
                      + 2 * (f x * pderiv (χ R) x a) ^ 2) := by
            simpa [euclidNormSq] using
              Finset.sum_le_sum (fun a _ => hcoord a)
          have hsum_eq :
              (∑ a : Fin m,
                  (2 * ((χ R x - 1) * pderiv f x a) ^ 2
                    + 2 * (f x * pderiv (χ R) x a) ^ 2)) =
                2 * (χ R x - 1) ^ 2 * gradSq f x
                  + 2 * (f x) ^ 2 *
                    euclidNormSq (gradVec (χ R) x) := by
            simp [gradSq, euclidNormSq, gradVec,
              Finset.mul_sum, Finset.sum_add_distrib]
            ring
          have hbasic :
              euclidNormSq
                (gradVec (fun y : DataSpace m => f y * χ R y) x - gradVec f x)
                ≤ 2 * (χ R x - 1) ^ 2 * gradSq f x
                  + 2 * (f x) ^ 2 *
                    euclidNormSq (gradVec (χ R) x) :=
            hsumle.trans_eq hsum_eq
          have hA_le :
              2 * (χ R x - 1) ^ 2 * gradSq f x
                ≤ ({x : DataSpace m | R ^ 2 < euclidNormSq x}.indicator
                    (fun x : DataSpace m => 2 * gradSq f x)) x := by
            by_cases hx : R ^ 2 < euclidNormSq x
            · have hc := hχ_range R hR x
              have hcsq : (χ R x) ^ 2 ≤ χ R x := by
                have h := mul_nonneg hc.1 (sub_nonneg.mpr hc.2)
                nlinarith
              have hcm1 : (χ R x - 1) ^ 2 ≤ 1 := by nlinarith
              have hcoeff : 2 * (χ R x - 1) ^ 2 ≤ 2 := by
                simpa using mul_le_mul_of_nonneg_left hcm1
                  (by norm_num : (0 : ℝ) ≤ 2)
              have hgn := hgrad_nonneg x
              calc
                2 * (χ R x - 1) ^ 2 * gradSq f x
                    ≤ 2 * gradSq f x :=
                      mul_le_mul_of_nonneg_right hcoeff hgn
                _ = ({x : DataSpace m | R ^ 2 < euclidNormSq x}.indicator
                      (fun x : DataSpace m => 2 * gradSq f x)) x := by
                      simp [Set.indicator_of_mem, hx]
            · have hnorm : euclidNormSq x ≤ R ^ 2 :=
                le_of_not_gt (by simpa only [Set.mem_setOf_eq] using hx)
              have hχ1 : χ R x = 1 := hχ_one R hR x hnorm
              simp [Set.indicator, hx, hχ1]
          have hNchi_nonneg := hnorm_nonneg (gradVec (χ R) x)
          have hcut := hχ_grad R hR x
          have hCdiv_nonneg : 0 ≤ C / R :=
            div_nonneg hC (by linarith)
          have hsqrt_nonneg : 0 ≤ Real.sqrt (euclidNormSq (gradVec (χ R) x)) :=
            Real.sqrt_nonneg _
          have hprod := mul_nonneg (sub_nonneg.mpr hcut)
            (add_nonneg hCdiv_nonneg hsqrt_nonneg)
          have hcut_sq :
              euclidNormSq (gradVec (χ R) x) ≤ (C / R) ^ 2 := by
            have hsq := Real.sq_sqrt hNchi_nonneg
            nlinarith [hprod, hsq]
          have hB_le :
              2 * (f x) ^ 2 * euclidNormSq (gradVec (χ R) x)
                ≤ sR * (f x) ^ 2 := by
            have hf2_nonneg := sq_nonneg (f x)
            have hmul := mul_le_mul_of_nonneg_left hcut_sq
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hf2_nonneg)
            dsimp [sR]
            nlinarith [hmul]
          let Aind : ℝ :=
            ({x : DataSpace m | R ^ 2 < euclidNormSq x}.indicator
              (fun x : DataSpace m => 2 * gradSq f x)) x
          have hAind_nonneg : 0 ≤ Aind := by
            by_cases hx : R ^ 2 < euclidNormSq x
            · dsimp [Aind]
              simp [Set.indicator_of_mem, hx, hgrad_nonneg x]
            · dsimp [Aind]
              simp [Set.indicator, hx]
          have hBreal_nonneg : 0 ≤ sR * (f x) ^ 2 :=
            mul_nonneg hsR_nonneg (sq_nonneg (f x))
          have hreal :
              euclidNormSq
                (gradVec (fun y : DataSpace m => f y * χ R y) x - gradVec f x)
                ≤ Aind + sR * (f x) ^ 2 := by
            dsimp [Aind]
            linarith [hbasic, hA_le, hB_le]
          calc
            ENNReal.ofReal
                (euclidNormSq
                  (gradVec (fun y : DataSpace m => f y * χ R y) x - gradVec f x))
                ≤ ENNReal.ofReal (Aind + sR * (f x) ^ 2) :=
                  ENNReal.ofReal_le_ofReal hreal
            _ = ENNReal.ofReal Aind + ENNReal.ofReal (sR * (f x) ^ 2) :=
                  ENNReal.ofReal_add hAind_nonneg hBreal_nonneg
            _ = ({x : DataSpace m | R ^ 2 < euclidNormSq x}.indicator
                    (fun x : DataSpace m => ENNReal.ofReal (2 * gradSq f x))) x
                  + cR * ENNReal.ofReal (f x ^ 2) := by
                congr 1
                · dsimp [Aind]
                  by_cases hx : R ^ 2 < euclidNormSq x
                  · simp [Set.indicator_of_mem, hx]
                  · simp [Set.indicator, hx]
                · dsimp [cR]
                  rw [ENNReal.ofReal_mul hsR_nonneg]
        have hinner_bound :
            ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
              (∫⁻ (x : DataSpace m),
                ENNReal.ofReal
                  (euclidNormSq
                    (gradVec (fun y : DataSpace m => f y * χ R y) x - gradVec f x))
                ∂(μ t))
                ≤
                (∫⁻ (x : DataSpace m),
                  ({x : DataSpace m | R ^ 2 < euclidNormSq x}.indicator
                    (fun x : DataSpace m => ENNReal.ofReal (2 * gradSq f x))) x
                  ∂(μ t))
                  + cR *
                    (∫⁻ (x : DataSpace m), ENNReal.ofReal (f x ^ 2) ∂(μ t)) := by
          intro t ht
          have hμ_ae :
              MeasureTheory.ae (μ t) ≤
                MeasureTheory.ae (volume : Measure (DataSpace m)) :=
            MeasureTheory.Measure.ae_le_iff_absolutelyContinuous.mpr (hmu_ac t ht)
          have hrule_mu := hμ_ae hrule_vol
          have hraw := lintegral_mono_ae (μ := μ t)
            (f := fun x : DataSpace m =>
              ENNReal.ofReal
                (euclidNormSq
                  (gradVec (fun y : DataSpace m => f y * χ R y) x - gradVec f x)))
            (g := fun x : DataSpace m =>
              ({x : DataSpace m | R ^ 2 < euclidNormSq x}.indicator
                (fun x : DataSpace m => ENNReal.ofReal (2 * gradSq f x))) x
                + cR * ENNReal.ofReal (f x ^ 2))
            (by
              filter_upwards [hrule_mu] with x hx
              exact hpoint x hx)
          have hGmeas_x :
              Measurable
                (fun x : DataSpace m =>
                  cR * ENNReal.ofReal (f x ^ 2)) :=
            Measurable.mul (measurable_const) hf2_meas
          have hGae_x :
              AEMeasurable
                (fun x : DataSpace m => cR * ENNReal.ofReal (f x ^ 2)) (μ t) :=
            hGmeas_x.aemeasurable
          rw [MeasureTheory.lintegral_add_right' _ hGae_x] at hraw
          have hconst_inner :
              (∫⁻ (x : DataSpace m),
                cR * ENNReal.ofReal (f x ^ 2) ∂(μ t)) =
                cR *
                  (∫⁻ (x : DataSpace m), ENNReal.ofReal (f x ^ 2) ∂(μ t)) :=
            lintegral_const_mul' cR _ (by simp [cR])
          simpa [hconst_inner] using hraw
        have houter_le_sum :
            (∫⁻ t in Set.Icc (0 : ℝ) 1,
              ∫⁻ (x : DataSpace m),
                ENNReal.ofReal
                  (euclidNormSq
                    (gradVec (fun y : DataSpace m => f y * χ R y) x - gradVec f x))
                ∂(μ t) ∂volume)
              ≤
              ∫⁻ t in Set.Icc (0 : ℝ) 1,
                ((∫⁻ (x : DataSpace m),
                    ({x : DataSpace m | R ^ 2 < euclidNormSq x}.indicator
                      (fun x : DataSpace m => ENNReal.ofReal (2 * gradSq f x))) x
                    ∂(μ t))
                  + cR *
                    (∫⁻ (x : DataSpace m), ENNReal.ofReal (f x ^ 2) ∂(μ t)))
                ∂volume := by
          apply lintegral_mono_ae
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
          exact hinner_bound t ht
        have hmul_aemeas :
            AEMeasurable
              (fun t : ℝ =>
                cR * ∫⁻ (x : DataSpace m), ENNReal.ofReal (f x ^ 2) ∂(μ t))
              (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
          have hmeas_mulT :
              Measurable (fun y : ENNReal => cR * y) :=
            measurable_const.mul measurable_id
          exact hmeas_mulT.comp_aemeasurable hVmeas
        have hsplit_outer :
            (∫⁻ t in Set.Icc (0 : ℝ) 1,
              ((∫⁻ (x : DataSpace m),
                  ({x : DataSpace m | R ^ 2 < euclidNormSq x}.indicator
                    (fun x : DataSpace m => ENNReal.ofReal (2 * gradSq f x))) x
                  ∂(μ t))
                + cR *
                  (∫⁻ (x : DataSpace m), ENNReal.ofReal (f x ^ 2) ∂(μ t)))
              ∂volume)
              =
              (∫⁻ t in Set.Icc (0 : ℝ) 1,
                ∫⁻ (x : DataSpace m),
                  ({x : DataSpace m | R ^ 2 < euclidNormSq x}.indicator
                    (fun x : DataSpace m => ENNReal.ofReal (2 * gradSq f x))) x
                  ∂(μ t) ∂volume)
                + cR * F2tot := by
          rw [MeasureTheory.lintegral_add_right' _ hmul_aemeas]
          congr 1
          dsimp [F2tot]
          rw [lintegral_const_mul' cR _ (by simp [cR])]
        exact houter_le_sum.trans_eq hsplit_outer
    · have hm0 : m = 0 := by omega
      subst m
      have hzero :
          (fun R : ℝ =>
            ∫⁻ t in Set.Icc (0 : ℝ) 1,
              ∫⁻ (x : DataSpace 0),
                ENNReal.ofReal
                  (euclidNormSq
                    (gradVec (fun y : DataSpace 0 => f y * χ R y) x - gradVec f x))
                ∂(μ t) ∂volume) = fun _ : ℝ => (0 : ENNReal) := by
        funext R
        simp [euclidNormSq]
      rw [hzero]
      exact tendsto_const_nhds
  /- @proof-region region.target-node.session.8b6556f73dc07e8d end -/

end Statlib.Imported

