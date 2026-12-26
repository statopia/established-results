import Lean
import ProverJobs.job_paper_b12eb923834d421f94004dd8d5ed4298.Vocabulary
import ProverJobs.job_paper_b12eb923834d421f94004dd8d5ed4298.ProvedNodes
import ProverJobs.job_paper_b12eb923834d421f94004dd8d5ed4298.Base

namespace PaperProofTasks.job_paper_b12eb923834d421f94004dd8d5ed4298

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_b12eb923834d421f94004dd8d5ed4298
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) (hd : 1 ≤ d)
    (p : ℝ≥0∞) (hp : (1 : ℝ≥0∞) ≤ p)
    (Sigma : Matrix (Fin d) (Fin d) ℝ) (hSigma : Sigma.PosSemidef)
    (X : Ω → Fin d → ℝ)
    (hX : Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
      μ X Sigma) :
    ∫ ω, lpNorm p (X ω) ∂μ ≤
      phiLpNormBound d p * (⨆ j : Fin d, Real.sqrt (Sigma j j))
:= by
  /- @proof-region region.root.e53529cde889 begin -/
  classical
  let s : ℝ := ⨆ j : Fin d, Real.sqrt (Sigma j j)
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩⟩
  have hdiag_nonneg : ∀ j : Fin d, 0 ≤ Sigma j j :=
    fun j => hSigma.diag_nonneg (i := j)
  have hbdd_s : BddAbove (Set.range fun j : Fin d => Real.sqrt (Sigma j j)) :=
    Finite.bddAbove_range _
  have hs_le : ∀ j : Fin d, Real.sqrt (Sigma j j) ≤ s :=
    fun j => le_ciSup hbdd_s j
  have hs_nonneg : 0 ≤ s := by
    let j0 : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩
    exact le_trans (Real.sqrt_nonneg (Sigma j0 j0)) (hs_le j0)
  have hXmeas : ∀ j : Fin d, Measurable (fun ω => X ω j) :=
    fun j => (measurable_pi_apply j).comp hX.measurable
  have hXlaw : ∀ j : Fin d,
      Measure.map (fun ω => X ω j) μ =
        ProbabilityTheory.gaussianReal 0 ⟨Sigma j j, hdiag_nonneg j⟩ := by
    intro j
    let u : Fin d → ℝ := Pi.single j 1
    have hmap := Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector.map_linearCombination
      μ X Sigma hX hSigma u
    simpa [u, Pi.single_apply] using hmap
  by_cases hs0 : s = 0
  · have hrhs : phiLpNormBound d p * s = 0 := by simp [hs0]
    have hint : ∫ ω, lpNorm p (X ω) ∂μ = 0 := by
      have hcoord_zero : ∀ j : Fin d, ∀ᵐ ω ∂μ, X ω j = 0 := by
        intro j
        have hsqrtzero : Real.sqrt (Sigma j j) = 0 := by
          apply le_antisymm _ (Real.sqrt_nonneg _)
          simpa [hs0] using hs_le j
        have hdiagzero : Sigma j j = 0 := by
          calc
            Sigma j j = (Real.sqrt (Sigma j j)) ^ 2 :=
              (Real.sq_sqrt (hdiag_nonneg j)).symm
            _ = 0 := by simp [hsqrtzero]
        have hvzero : (⟨Sigma j j, hdiag_nonneg j⟩ : NNReal) = 0 := by
          apply NNReal.eq
          simp [hdiagzero]
        have hmap : Measure.map (fun ω => X ω j) μ = Measure.dirac 0 := by
          rw [hXlaw j, hvzero]
          exact ProbabilityTheory.gaussianReal_zero_var 0
        let A : Set Ω := {ω | X ω j = 0}
        have hAmeas : MeasurableSet A :=
          hXmeas j (measurableSet_singleton 0)
        have hμA : μ A = 1 := by
          have hm : (Measure.map (fun ω => X ω j) μ) ({0} : Set ℝ) =
              (Measure.dirac (0 : ℝ)) ({0} : Set ℝ) := by
            rw [hmap]
          rw [Measure.map_apply (hXmeas j) (measurableSet_singleton 0)] at hm
          simpa [A] using hm
        have hAc : μ Aᶜ = 0 := by
          rw [MeasureTheory.measure_compl hAmeas (MeasureTheory.measure_ne_top μ A)]
          simp [hμA]
        rw [MeasureTheory.ae_iff]
        simpa [A] using hAc
      have hvec_coord : ∀ᵐ ω ∂μ, ∀ j : Fin d, X ω j = 0 := by
        rw [Filter.eventually_all]
        exact hcoord_zero
      have hvec_zero : ∀ᵐ ω ∂μ, X ω = 0 := by
        filter_upwards [hvec_coord] with ω hω
        funext j
        exact hω j
      have hnorm_zero : (fun ω => lpNorm p (X ω)) =ᵐ[μ] 0 := by
        filter_upwards [hvec_zero] with ω hω
        rw [hω]
        by_cases hptop : p = ⊤
        · simp [lpNorm, hptop]
        · have hp_zero : p ≠ 0 := by
            intro hp0
            subst hp0
            simp at hp
          have hpt_pos : 0 < p.toReal := ENNReal.toReal_pos hp_zero hptop
          simp [lpNorm, hptop, Real.zero_rpow hpt_pos.ne',
            Real.zero_rpow (inv_ne_zero hpt_pos.ne')]
      exact MeasureTheory.integral_eq_zero_of_ae hnorm_zero
    rw [hint, hrhs]
  · have hspos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
    let Y : Ω → Fin d → ℝ := fun ω j => s⁻¹ * X ω j
    let v : Fin d → NNReal := fun j =>
      ⟨(s⁻¹) ^ 2 * Sigma j j, mul_nonneg (sq_nonneg _) (hdiag_nonneg j)⟩
    have hv_le : ∀ j : Fin d, (v j : ℝ) ≤ 1 := by
      intro j
      have hdiag_le_s2 : Sigma j j ≤ s ^ 2 := by
        calc
          Sigma j j = (Real.sqrt (Sigma j j)) ^ 2 := (Real.sq_sqrt (hdiag_nonneg j)).symm
          _ ≤ s ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hs_le j) 2
      change (s⁻¹) ^ 2 * Sigma j j ≤ (1 : ℝ)
      calc
        (s⁻¹) ^ 2 * Sigma j j ≤ (s⁻¹) ^ 2 * s ^ 2 :=
          mul_le_mul_of_nonneg_left hdiag_le_s2 (sq_nonneg _)
        _ = 1 := by field_simp [hspos.ne']
    have hYmeas : ∀ j : Fin d, Measurable (fun ω => Y ω j) := by
      intro j
      exact measurable_const.mul (hXmeas j)
    have hYlaw : ∀ j : Fin d,
        Measure.map (fun ω => Y ω j) μ = ProbabilityTheory.gaussianReal 0 (v j) := by
      intro j
      let g : ℝ → ℝ := fun x => s⁻¹ * x
      have hg : Measurable g := measurable_const.mul measurable_id
      have hcomp : (fun ω => Y ω j) = g ∘ (fun ω => X ω j) := rfl
      rw [hcomp, ← Measure.map_map hg (hXmeas j), hXlaw j,
        ProbabilityTheory.gaussianReal_map_const_mul]
      simp only [mul_zero]
      apply congrArg (ProbabilityTheory.gaussianReal 0)
      apply NNReal.eq
      simp [v]
    have hY_result :
        Integrable (fun ω => lpNorm p (Y ω)) μ ∧
          ∫ ω, lpNorm p (Y ω) ∂μ ≤ phiLpNormBound d p := by
      by_cases hptop : p = ⊤
      · simpa [lpNorm, hptop, phiLpNormBound] using
          gaussian_max_abs_bound_variance_le_one_05db57fc μ d hd Y hYmeas v hv_le hYlaw
      · let q : ℝ := p.toReal
        have hq : 1 ≤ q := by
          dsimp [q]
          simpa using ENNReal.toReal_mono hptop hp
        have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
        have hg_cont : Continuous (fun x : ℝ => |x| ^ q) :=
          (Real.continuous_rpow_const (le_of_lt hqpos)).comp continuous_abs
        have hstd := std_gaussian_sharp_real_moment_54e75b92 q hq
        have hcoord : ∀ j : Fin d,
            Integrable (fun ω => |Y ω j| ^ q) μ ∧
              ∫ ω, |Y ω j| ^ q ∂μ ≤ q ^ (q / 2) := by
          intro j
          let c : ℝ := Real.sqrt (v j : ℝ)
          have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
          have hc_sq : c ^ 2 = (v j : ℝ) :=
            Real.sq_sqrt (NNReal.coe_nonneg (v j))
          have hc_le_one : c ≤ 1 := by
            nlinarith [hc_nonneg, hc_sq, hv_le j]
          have hscale_law :
              ProbabilityTheory.gaussianReal 0 (v j) =
                Measure.map (fun x : ℝ => c * x) (ProbabilityTheory.gaussianReal 0 1) := by
            rw [ProbabilityTheory.gaussianReal_map_const_mul]
            simp only [mul_zero]
            apply congrArg (ProbabilityTheory.gaussianReal 0)
            apply NNReal.eq
            simp [hc_sq]
          have hcomp_int :
              Integrable (fun y : ℝ => |c * y| ^ q) (ProbabilityTheory.gaussianReal 0 1) := by
            have h1 : Integrable (fun y : ℝ => c ^ q * |y| ^ q)
                (ProbabilityTheory.gaussianReal 0 1) :=
              hstd.1.const_mul (c ^ q)
            refine h1.congr (Filter.Eventually.of_forall (fun y => ?_))
            change c ^ q * |y| ^ q = |c * y| ^ q
            rw [abs_mul, abs_of_nonneg hc_nonneg,
              Real.mul_rpow hc_nonneg (abs_nonneg y)]
          have hmap_v_int :
              Integrable (fun x : ℝ => |x| ^ q) (ProbabilityTheory.gaussianReal 0 (v j)) := by
            rw [hscale_law]
            exact (MeasureTheory.integrable_map_measure
              (f := fun y : ℝ => c * y) (g := fun x : ℝ => |x| ^ q)
              hg_cont.measurable.aestronglyMeasurable
              (continuous_const.mul continuous_id).measurable.aemeasurable).2 hcomp_int
          have hmapY_int :
              Integrable (fun x : ℝ => |x| ^ q)
                (Measure.map (fun ω => Y ω j) μ) := by
            rw [hYlaw j]
            exact hmap_v_int
          have hcoord_int : Integrable (fun ω => |Y ω j| ^ q) μ := by
            exact (MeasureTheory.integrable_map_measure
              (f := fun ω => Y ω j) (g := fun x : ℝ => |x| ^ q)
              hg_cont.measurable.aestronglyMeasurable
              (hYmeas j).aemeasurable).1 hmapY_int
          have hcoord_integral_eq :
              ∫ ω, |Y ω j| ^ q ∂μ =
                c ^ q * ∫ x : ℝ, |x| ^ q
                  ∂ProbabilityTheory.gaussianReal 0 1 := by
            calc
              ∫ ω, |Y ω j| ^ q ∂μ
                  = ∫ x : ℝ, |x| ^ q
                      ∂Measure.map (fun ω => Y ω j) μ := by
                    symm
                    exact MeasureTheory.integral_map (hYmeas j).aemeasurable
                      hg_cont.measurable.aestronglyMeasurable
              _ = ∫ x : ℝ, |x| ^ q
                    ∂ProbabilityTheory.gaussianReal 0 (v j) := by rw [hYlaw j]
              _ = ∫ x : ℝ, |x| ^ q
                    ∂Measure.map (fun y : ℝ => c * y)
                      (ProbabilityTheory.gaussianReal 0 1) := by rw [hscale_law]
              _ = ∫ y : ℝ, |c * y| ^ q
                    ∂ProbabilityTheory.gaussianReal 0 1 := by
                    exact MeasureTheory.integral_map
                      (continuous_const.mul continuous_id).measurable.aemeasurable
                      hg_cont.measurable.aestronglyMeasurable
              _ = ∫ y : ℝ, c ^ q * |y| ^ q
                    ∂ProbabilityTheory.gaussianReal 0 1 := by
                    apply MeasureTheory.integral_congr_ae
                    exact Filter.Eventually.of_forall (fun y => by
                      change |c * y| ^ q = c ^ q * |y| ^ q
                      rw [abs_mul, abs_of_nonneg hc_nonneg,
                        Real.mul_rpow hc_nonneg (abs_nonneg y)])
              _ = c ^ q * ∫ y : ℝ, |y| ^ q
                    ∂ProbabilityTheory.gaussianReal 0 1 :=
                    MeasureTheory.integral_const_mul (c ^ q) _
          refine ⟨hcoord_int, ?_⟩
          rw [hcoord_integral_eq]
          have hI_nonneg : 0 ≤ ∫ y : ℝ, |y| ^ q
              ∂ProbabilityTheory.gaussianReal 0 1 :=
            MeasureTheory.integral_nonneg (fun y => Real.rpow_nonneg (abs_nonneg y) q)
          have hcq_le_one : c ^ q ≤ 1 := by
            calc
              c ^ q ≤ 1 ^ q := Real.rpow_le_rpow hc_nonneg hc_le_one (le_of_lt hqpos)
              _ = 1 := by simp
          calc
            c ^ q * (∫ y : ℝ, |y| ^ q
                ∂ProbabilityTheory.gaussianReal 0 1)
                ≤ 1 * (∫ y : ℝ, |y| ^ q
                    ∂ProbabilityTheory.gaussianReal 0 1) :=
                  mul_le_mul_of_nonneg_right hcq_le_one hI_nonneg
            _ = ∫ y : ℝ, |y| ^ q
                  ∂ProbabilityTheory.gaussianReal 0 1 := one_mul _
            _ ≤ q ^ (q / 2) := hstd.2
        have hsum_int :
            Integrable (fun ω => ∑ j : Fin d, |Y ω j| ^ q) μ := by
          exact MeasureTheory.integrable_finset_sum Finset.univ
            (fun j _ => (hcoord j).1)
        have hsum_bound :
            ∫ ω, (∑ j : Fin d, |Y ω j| ^ q) ∂μ ≤
              (d : ℝ) * q ^ (q / 2) := by
          rw [MeasureTheory.integral_finset_sum Finset.univ
            (fun j _ => (hcoord j).1)]
          calc
            (∑ j : Fin d, ∫ ω, |Y ω j| ^ q ∂μ)
                ≤ ∑ _j : Fin d, q ^ (q / 2) :=
                  Finset.sum_le_sum (fun j _ => (hcoord j).2)
            _ = (d : ℝ) * q ^ (q / 2) := by
                  simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
        have hpow_lp : ∀ ω : Ω,
            lpNorm p (Y ω) ^ q = ∑ j : Fin d, |Y ω j| ^ q := by
          intro ω
          rw [lpNorm, if_neg hptop, one_div]
          change ((∑ j : Fin d, |Y ω j| ^ q) ^ q⁻¹) ^ q =
            ∑ j : Fin d, |Y ω j| ^ q
          exact Real.rpow_inv_rpow
            (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _))
            hqpos.ne'
        have hYpow_int : Integrable (fun ω => lpNorm p (Y ω) ^ q) μ :=
          hsum_int.congr (Filter.Eventually.of_forall (fun ω => (hpow_lp ω).symm))
        have hlp_nonneg : ∀ ω : Ω, 0 ≤ lpNorm p (Y ω) := by
          intro ω
          rw [lpNorm, if_neg hptop]
          exact Real.rpow_nonneg
            (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)) _
        have hterm_meas : ∀ j ∈ (Finset.univ : Finset (Fin d)),
            Measurable (fun ω => |Y ω j| ^ q) := by
          intro j _
          exact hg_cont.measurable.comp (hYmeas j)
        have hsum_meas :
            Measurable (fun ω => ∑ j : Fin d, |Y ω j| ^ q) :=
          Finset.measurable_sum Finset.univ hterm_meas
        have hlp_eq : (fun ω => lpNorm p (Y ω)) =
            fun ω => (∑ j : Fin d, |Y ω j| ^ q) ^ (1 / q) := by
          funext ω
          rw [lpNorm, if_neg hptop]
        have hinv_nonneg : 0 ≤ 1 / q := by
          rw [one_div]
          exact inv_nonneg.mpr hqpos.le
        have hYnorm_meas : Measurable (fun ω => lpNorm p (Y ω)) := by
          rw [hlp_eq]
          exact (Real.continuous_rpow_const hinv_nonneg).measurable.comp hsum_meas
        have hYnorm_int : Integrable (fun ω => lpNorm p (Y ω)) μ := by
          have hmajor_int :
              Integrable (fun ω => (1 : ℝ) + lpNorm p (Y ω) ^ q) μ :=
            (MeasureTheory.integrable_const (1 : ℝ)).add hYpow_int
          refine hmajor_int.mono hYnorm_meas.aestronglyMeasurable ?_
          refine Filter.Eventually.of_forall (fun ω => ?_)
          have ha0 : 0 ≤ lpNorm p (Y ω) := hlp_nonneg ω
          have haq0 : 0 ≤ lpNorm p (Y ω) ^ q := Real.rpow_nonneg ha0 q
          have hle_major : lpNorm p (Y ω) ≤ 1 + lpNorm p (Y ω) ^ q := by
            by_cases hsmall : lpNorm p (Y ω) ≤ 1
            · linarith
            · have hlarge : 1 ≤ lpNorm p (Y ω) := le_of_lt (lt_of_not_ge hsmall)
              have hpow_ge : lpNorm p (Y ω) ≤ lpNorm p (Y ω) ^ q := by
                simpa using Real.rpow_le_rpow_of_exponent_le hlarge hq
              linarith
          have hmajor_nonneg : 0 ≤ 1 + lpNorm p (Y ω) ^ q := by linarith
          simpa [Real.norm_eq_abs, abs_of_nonneg ha0,
            abs_of_nonneg hmajor_nonneg] using hle_major
        have hjensen :
            (∫ ω, lpNorm p (Y ω) ∂μ) ^ q ≤
              ∫ ω, lpNorm p (Y ω) ^ q ∂μ := by
          exact ConvexOn.map_integral_le (μ := μ) (s := Set.Ici (0 : ℝ))
            (f := fun ω => lpNorm p (Y ω)) (g := fun x : ℝ => x ^ q)
            (convexOn_rpow hq)
            (Real.continuous_rpow_const (le_of_lt hqpos)).continuousOn
            isClosed_Ici
            (Filter.Eventually.of_forall hlp_nonneg)
            hYnorm_int
            (by simpa [Function.comp_def] using hYpow_int)
        have hpow_integral_le :
            ∫ ω, lpNorm p (Y ω) ^ q ∂μ ≤ (d : ℝ) * q ^ (q / 2) := by
          calc
            ∫ ω, lpNorm p (Y ω) ^ q ∂μ
                = ∫ ω, (∑ j : Fin d, |Y ω j| ^ q) ∂μ := by
                  apply MeasureTheory.integral_congr_ae
                  exact Filter.Eventually.of_forall hpow_lp
            _ ≤ (d : ℝ) * q ^ (q / 2) := hsum_bound
        have hAq_le :
            (∫ ω, lpNorm p (Y ω) ∂μ) ^ q ≤ (d : ℝ) * q ^ (q / 2) :=
          le_trans hjensen hpow_integral_le
        have hA_nonneg : 0 ≤ ∫ ω, lpNorm p (Y ω) ∂μ :=
          MeasureTheory.integral_nonneg hlp_nonneg
        have hroot_pow_nonneg : 0 ≤ (1 : ℝ) / q := hinv_nonneg
        have hA_le_root :
            ∫ ω, lpNorm p (Y ω) ∂μ ≤
              ((d : ℝ) * q ^ (q / 2)) ^ (1 / q) := by
          calc
            ∫ ω, lpNorm p (Y ω) ∂μ
                = ((∫ ω, lpNorm p (Y ω) ∂μ) ^ q) ^ (1 / q) := by
                  rw [one_div]
                  calc
                    ∫ ω, lpNorm p (Y ω) ∂μ =
                        (∫ ω, lpNorm p (Y ω) ∂μ) ^ (1 : ℝ) :=
                      (Real.rpow_one _).symm
                    _ = (∫ ω, lpNorm p (Y ω) ∂μ) ^ (q * q⁻¹) := by
                      rw [mul_inv_cancel₀ hqpos.ne']
                    _ = ((∫ ω, lpNorm p (Y ω) ∂μ) ^ q) ^ q⁻¹ :=
                      Real.rpow_mul hA_nonneg q q⁻¹
            _ ≤ ((d : ℝ) * q ^ (q / 2)) ^ (1 / q) :=
                  Real.rpow_le_rpow
                    (Real.rpow_nonneg hA_nonneg q) hAq_le hroot_pow_nonneg
        have hdR_pos : 0 < (d : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
        have hroot_eq :
            ((d : ℝ) * q ^ (q / 2)) ^ (1 / q) =
              Real.sqrt (q * (d : ℝ) ^ (2 / q)) := by
          calc
            ((d : ℝ) * q ^ (q / 2)) ^ (1 / q)
                = (d : ℝ) ^ (1 / q) * (q ^ (q / 2)) ^ (1 / q) :=
                  Real.mul_rpow hdR_pos.le (Real.rpow_nonneg hqpos.le _)
            _ = (d : ℝ) ^ (1 / q) * q ^ ((1 : ℝ) / 2) := by
                  congr 1
                  have h_exp : (q / 2) * (1 / q) = (1 : ℝ) / 2 := by
                    field_simp [hqpos.ne']
                  rw [← Real.rpow_mul hqpos.le, h_exp]
            _ = (d : ℝ) ^ (1 / q) * Real.sqrt q := by
                  rw [Real.sqrt_eq_rpow]
            _ = Real.sqrt q * (d : ℝ) ^ (1 / q) := mul_comm _ _
            _ = Real.sqrt (q * (d : ℝ) ^ (2 / q)) := by
                  rw [Real.sqrt_mul hqpos.le]
                  congr 1
                  have h_exp2 : (2 / q) * (1 / 2) = 1 / q := by
                    field_simp [hqpos.ne']
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hdR_pos.le, h_exp2]
        refine ⟨hYnorm_int, ?_⟩
        have hfinal := hA_le_root.trans_eq hroot_eq
        simpa [phiLpNormBound, hptop, q] using hfinal
    obtain ⟨hYint, hYbd⟩ := hY_result
    have hhom : ∀ z : Fin d → ℝ, lpNorm p (s • z) = s * lpNorm p z := by
      intro z
      by_cases hptop : p = ⊤
      · rw [lpNorm, if_pos hptop, lpNorm, if_pos hptop]
        change (⨆ j : Fin d, |s * z j|) = s * (⨆ j : Fin d, |z j|)
        have hbdd_z : BddAbove (Set.range fun j : Fin d => |z j|) :=
          Finite.bddAbove_range _
        have hbdd_sz : BddAbove (Set.range fun j : Fin d => |s * z j|) :=
          Finite.bddAbove_range _
        have hle1 : (⨆ j : Fin d, |s * z j|) ≤
            s * (⨆ j : Fin d, |z j|) := by
          apply ciSup_le
          intro j
          have hzj : |z j| ≤ (⨆ j : Fin d, |z j|) := le_ciSup hbdd_z j
          calc
            |s * z j| = s * |z j| := by rw [abs_mul, abs_of_pos hspos]
            _ ≤ s * (⨆ j : Fin d, |z j|) :=
              mul_le_mul_of_nonneg_left hzj (le_of_lt hspos)
        have hle2 : s * (⨆ j : Fin d, |z j|) ≤
            (⨆ j : Fin d, |s * z j|) := by
          have hdiv : (⨆ j : Fin d, |z j|) ≤
              (⨆ j : Fin d, |s * z j|) / s := by
            apply ciSup_le
            intro j
            have hsz_le : |s * z j| ≤ (⨆ j : Fin d, |s * z j|) :=
              le_ciSup hbdd_sz j
            rw [le_div_iff₀ hspos]
            calc
              |z j| * s = s * |z j| := mul_comm _ _
              _ = |s * z j| := by rw [abs_mul, abs_of_pos hspos]
              _ ≤ (⨆ j : Fin d, |s * z j|) := hsz_le
          calc
            s * (⨆ j : Fin d, |z j|)
                ≤ s * ((⨆ j : Fin d, |s * z j|) / s) :=
                  mul_le_mul_of_nonneg_left hdiv (le_of_lt hspos)
            _ = (⨆ j : Fin d, |s * z j|) := by field_simp [hspos.ne']
        exact le_antisymm hle1 hle2
      · let q : ℝ := p.toReal
        have hq : 1 ≤ q := by
          dsimp [q]
          simpa using ENNReal.toReal_mono hptop hp
        have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
        rw [lpNorm, if_neg hptop, lpNorm, if_neg hptop, one_div]
        have hS_nonneg : 0 ≤ ∑ j : Fin d, |z j| ^ q :=
          Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
        have hsum_scaled :
            (∑ j : Fin d, |(s • z) j| ^ q) =
              s ^ q * (∑ j : Fin d, |z j| ^ q) := by
          calc
            (∑ j : Fin d, |(s • z) j| ^ q)
                = (∑ j : Fin d, (s * |z j|) ^ q) := by
                  refine Finset.sum_congr rfl ?_
                  intro j _
                  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hspos]
            _ = ∑ j : Fin d, s ^ q * |z j| ^ q := by
                  refine Finset.sum_congr rfl ?_
                  intro j _
                  rw [Real.mul_rpow (le_of_lt hspos) (abs_nonneg _)]
            _ = s ^ q * (∑ j : Fin d, |z j| ^ q) :=
                  (Finset.mul_sum _ _ _).symm
        have hs_pow_inv : (s ^ q) ^ q⁻¹ = s := by
          rw [← Real.rpow_mul (le_of_lt hspos)]
          have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hqpos.ne'
          rw [hqq, Real.rpow_one]
        rw [hsum_scaled,
          Real.mul_rpow (Real.rpow_nonneg (le_of_lt hspos) q) hS_nonneg,
          hs_pow_inv]
    have hX_decomp : ∀ ω : Ω, X ω = s • Y ω := by
      intro ω
      funext j
      change X ω j = s * (s⁻¹ * X ω j)
      rw [← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul]
    have hpoint : ∀ ω : Ω,
        lpNorm p (X ω) = s * lpNorm p (Y ω) := by
      intro ω
      rw [hX_decomp ω, hhom (Y ω)]
    have hpoint_ae :
        (fun ω => lpNorm p (X ω)) =ᵐ[μ]
          fun ω => s * lpNorm p (Y ω) :=
      Filter.Eventually.of_forall hpoint
    calc
      ∫ ω, lpNorm p (X ω) ∂μ
          = ∫ ω, s * lpNorm p (Y ω) ∂μ :=
            MeasureTheory.integral_congr_ae hpoint_ae
      _ = s * ∫ ω, lpNorm p (Y ω) ∂μ :=
            MeasureTheory.integral_const_mul s _
      _ ≤ s * phiLpNormBound d p :=
            mul_le_mul_of_nonneg_left hYbd hs_nonneg
      _ = phiLpNormBound d p * s := mul_comm _ _
  /- @proof-region region.root.e53529cde889 end -/

end Statlib.Imported

