import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base

namespace PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix
open LogisticMatrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix

set_option autoImplicit false in
theorem standard_support_gaussian_trace_kernel_7f3cf4cb : ∀ (d : ℕ) (hd : 0 < d),
    ∃ rho : Support d → ℝ,
      let H : Support d → ℝ := fun x => ‖x‖ ^ 2 - (d : ℝ)
      let W : Support d → ℝ := fun x => H x * rho x
      Continuous rho ∧
      (∀ x : Support d, 0 ≤ rho x) ∧
      standardLaw d = (volume : Measure (Support d)).withDensity
        (fun x => ENNReal.ofReal (rho x)) ∧
      Integrable H (standardLaw d) ∧
      ContDiff ℝ 1 W ∧
      ∀ R : ℝ, 0 ≤ R →
        ∃ M : Support d → ℝ,
          (∀ y : Support d, 0 ≤ M y) ∧
          Integrable M (volume : Measure (Support d)) ∧
          ∀ y q : Support d, ‖q‖ ≤ R →
            |W (y + q)| ≤ M y ∧ ‖fderiv ℝ W (y + q)‖ ≤ M y := by
  /- @proof-region region.target-node.session.0d0e25d1e67f2a35 begin -/
  intro d hd
  let E := Support d
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ d
  let S : E → ℝ := fun x => ‖x‖ ^ 2
  let rho : E → ℝ := fun x => c * Real.exp (-(1 / 2 : ℝ) * S x)
  let H : E → ℝ := fun x => S x - (d : ℝ)
  let W : E → ℝ := fun x => H x * rho x
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hS : ContDiff ℝ 1 S := contDiff_norm_sq ℝ
  have hr : ContDiff ℝ 1 rho := contDiff_const.mul ((contDiff_const.mul hS).exp)
  have hHc : ContDiff ℝ 1 H := hS.sub contDiff_const
  have hW : ContDiff ℝ 1 W := hHc.mul hr
  have hrp (x : E) : 0 ≤ rho x := mul_nonneg hc (Real.exp_pos _).le
  let e : (Fin d → ℝ) ≃ᵐ E := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he : MeasurePreserving e (volume : Measure (Fin d → ℝ)) (volume : Measure E) :=
    by
      have h := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
      exact ⟨e.measurable, by
        rw [← h.map_eq]
        rw [Measure.map_map e.measurable e.symm.measurable]
        simp⟩
  have hSsum (z : Fin d → ℝ) : S (e z) = ∑ i, z i ^ 2 := by
    rw [show S (e z) = ‖e z‖ ^ 2 from rfl, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hexpprod (b : ℝ) (z : Fin d → ℝ) :
      Real.exp (-b * S (e z)) = ∏ i, Real.exp (-b * z i ^ 2) := by
    rw [hSsum, Finset.mul_sum, Real.exp_sum]
  have hvol : standardLaw d = (volume : Measure E).withDensity
      (fun x => ENNReal.ofReal (rho x)) := by
    have heq : standardLaw d = Measure.map e
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := rfl
    have hp : Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d =
        (volume : Measure (Fin d → ℝ)).withDensity (fun z => ENNReal.ofReal (rho (e z))) := by
      let g : ℝ → ℝ := fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
      have hg (t : ℝ) : 0 ≤ g t := by dsimp [g]; positivity
      have hgi : Integrable g (volume : Measure ℝ) :=
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
      have hgLaw : Statlib.StatFoundation.RandomVariable.Gaussian.standardReal =
          (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (g t)) := by
        change gaussianReal 0 1 = _
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def, gaussianPDFReal_def]
        congr 1
        funext t
        dsimp [g]
        congr 2 <;> push_cast <;> ring
      have hprod (z : Fin d → ℝ) : rho (e z) = ∏ i, g (z i) := by
        dsimp only [rho, g]
        rw [hexpprod, Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, c]
      change Measure.pi (fun _ : Fin d =>
        Statlib.StatFoundation.RandomVariable.Gaussian.standardReal) = _
      apply Measure.pi_eq
      intro s hs
      let f : Fin d → ℝ → ℝ := fun i => (s i).indicator g
      have hfi (i : Fin d) : Integrable (f i) (volume : Measure ℝ) := hgi.indicator (hs i)
      have hfn (i : Fin d) (a : ℝ) : 0 ≤ f i a := by
        by_cases ha : a ∈ s i <;> simp [f, ha, hg]
      have hfprod (z : Fin d → ℝ) : (Set.univ.pi s).indicator (fun z => rho (e z)) z =
          ∏ i, f i (z i) := by
        by_cases hz : z ∈ Set.univ.pi s
        · have hz' := Set.mem_univ_pi.mp hz
          simpa [f, hz, hz'] using hprod z
        · obtain ⟨i, hi⟩ : ∃ i, z i ∉ s i := by
            simpa only [Set.mem_univ_pi, not_forall] using hz
          simpa [hz] using (Finset.prod_eq_zero (Finset.mem_univ i)
            (show f i (z i) = 0 by simp [f, hi])).symm
      have hrect := MeasurableSet.univ_pi hs
      rw [withDensity_apply _ hrect, ← lintegral_indicator hrect]
      have hInd (z : Fin d → ℝ) : (Set.univ.pi s).indicator (fun z => ENNReal.ofReal (rho (e z))) z =
          ENNReal.ofReal (∏ i, f i (z i)) := by
        rw [← hfprod]
        by_cases hz : z ∈ Set.univ.pi s <;> simp [hz]
      simp_rw [hInd]
      have hfi' : Integrable (fun z : Fin d → ℝ => ∏ i, f i (z i))
          (volume : Measure (Fin d → ℝ)) := Integrable.fintype_prod hfi
      rw [← ofReal_integral_eq_lintegral_ofReal hfi'
        (Filter.Eventually.of_forall (fun z => Finset.prod_nonneg (fun i _ => hfn i (z i)))),
        integral_fintype_prod_volume_eq_prod]
      have hcoord (i : Fin d) : Statlib.StatFoundation.RandomVariable.Gaussian.standardReal (s i) =
          ENNReal.ofReal (∫ a, f i a) := by
        rw [hgLaw, withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
          ofReal_integral_eq_lintegral_ofReal (hfi i) (Filter.Eventually.of_forall (hfn i))]
        congr 1
        funext a
        by_cases ha : a ∈ s i <;> simp [f, ha]
      simp_rw [hcoord]
      have hn (i : Fin d) : 0 ≤ ∫ a, f i a := integral_nonneg (hfn i)
      let A : Fin d → ℝ := fun i => ∫ a, f i a
      change ENNReal.ofReal (∏ i, A i) = ∏ i, ENNReal.ofReal (A i)
      have hh (u : Finset (Fin d)) : ENNReal.ofReal (∏ i ∈ u, A i) =
          ∏ i ∈ u, ENNReal.ofReal (A i) := by
        classical
        induction u using Finset.induction_on with
        | empty => simp
        | insert i u hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi,
            ENNReal.ofReal_mul (show 0 ≤ A i from hn i), ih]
      exact hh Finset.univ
    rw [heq, hp]
    ext s hs
    rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
      withDensity_apply _ hs, ← he.map_eq, Measure.restrict_map e.measurable hs,
      lintegral_map (hr.continuous.measurable.ennreal_ofReal) e.measurable]
  have hder (x : E) : HasFDerivAt W
      (H x • (c • (Real.exp (-(1 / 2 : ℝ) * S x) •
        (-(1 / 2 : ℝ) • (2 • innerSL ℝ x)))) + rho x • (2 • innerSL ℝ x)) x := by
    have hs : HasFDerivAt S (2 • innerSL ℝ x) x := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
    have h₁ : HasFDerivAt H (2 • innerSL ℝ x) x := hs.sub_const _
    have h₂ := ((hs.const_mul (-(1 / 2 : ℝ))).exp).const_mul c
    exact h₁.mul h₂
  have hder' (x : E) : fderiv ℝ W x = ((2 - H x) * rho x) • innerSL ℝ x := by
    rw [(hder x).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, rho]
    ring
  have hexpi (b : ℝ) (hb : 0 < b) :
      Integrable (fun x : E => Real.exp (-b * S x)) (volume : Measure E) := by
    apply (he.integrable_comp_emb e.measurableEmbedding).mp
    change Integrable (fun z => Real.exp (-b * S (e z))) (volume : Measure (Fin d → ℝ))
    simp only [hexpprod]
    exact Integrable.fintype_prod (fun _ : Fin d => integrable_exp_neg_mul_sq hb)
  have hmaj : ∀ R : ℝ, 0 ≤ R → ∃ M : E → ℝ,
      (∀ y, 0 ≤ M y) ∧ Integrable M (volume : Measure E) ∧
      ∀ y q : E, ‖q‖ ≤ R → |W (y + q)| ≤ M y ∧ ‖fderiv ℝ W (y + q)‖ ≤ M y := by
    have hi (x : E) : ‖innerSL ℝ x‖ ≤ ‖x‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
      intro v
      rw [innerSL_apply_apply]
      exact norm_inner_le_norm x v
    let D : ℝ := 9 * (10 + (d : ℝ))
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hb (x : E) : |W x| ≤ (D * c) * Real.exp (-(1 / 4 : ℝ) * S x) ∧
        ‖fderiv ℝ W x‖ ≤ (D * c) * Real.exp (-(1 / 4 : ℝ) * S x) := by
      let a := Real.exp ((1 / 8 : ℝ) * S x)
      let b := Real.exp (-(1 / 2 : ℝ) * S x)
      have hsn : 0 ≤ S x := sq_nonneg _
      have ha : 1 + S x / 8 ≤ a := by
        dsimp only [a]
        rw [show (1 / 8 : ℝ) * S x = S x / 8 by ring, add_comm]
        exact Real.add_one_le_exp _
      have ha₁ : 1 ≤ a := by linarith
      have ht : ‖x‖ ≤ 9 * a := by
        have ht' : ‖x‖ ≤ 1 + S x := by
          dsimp [S]
          nlinarith [sq_nonneg (‖x‖ - 1)]
        linarith
      have hbd : |H x| ≤ (10 + (d : ℝ)) * a := by
        calc
          |H x| ≤ S x + (d : ℝ) := by
            simpa only [H, abs_of_nonneg hsn, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] using
              abs_sub (S x) (d : ℝ)
          _ ≤ (10 + (d : ℝ)) * a := by
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr ha₁)]
      have hbd' : |2 - H x| ≤ (10 + (d : ℝ)) * a := by
        rw [show 2 - H x = (2 + (d : ℝ)) - S x by dsimp [H]; ring]
        calc
          |2 + (d : ℝ) - S x| ≤ 2 + (d : ℝ) + S x := by
            simpa only [abs_of_nonneg hsn, abs_of_nonneg (show 0 ≤ 2 + (d : ℝ) by positivity)] using
              abs_sub (2 + (d : ℝ)) (S x)
          _ ≤ (10 + (d : ℝ)) * a := by
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr ha₁)]
      have hab : a * a * b = Real.exp (-(1 / 4 : ℝ) * S x) := by
        dsimp [a, b]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hbase : 0 ≤ (10 + (d : ℝ)) * a * (c * b) := by dsimp [a, b]; positivity
      have hcalc : (10 + (d : ℝ)) * a * (c * b) * (9 * a) =
          (D * c) * Real.exp (-(1 / 4 : ℝ) * S x) := by rw [← hab]; dsimp [D]; ring
      constructor
      · rw [show W x = H x * rho x from rfl, abs_mul, abs_of_nonneg (hrp x)]
        calc
          |H x| * rho x ≤ (10 + (d : ℝ)) * a * (c * b) :=
            mul_le_mul_of_nonneg_right hbd (hrp x)
          _ ≤ (10 + (d : ℝ)) * a * (c * b) * (9 * a) := by
            nlinarith [mul_nonneg hbase (show 0 ≤ 9 * a - 1 by linarith)]
          _ = _ := hcalc
      · rw [hder', norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hrp x)]
        calc
          |2 - H x| * rho x * ‖innerSL ℝ x‖ ≤ (10 + (d : ℝ)) * a * (c * b) * (9 * a) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hbd' (hrp x)) ((hi x).trans ht)
              (norm_nonneg _) hbase
          _ = _ := hcalc
    intro R hR
    let K := (D * c) * Real.exp (R ^ 2 / 4)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    refine ⟨fun y => K * Real.exp (-(1 / 8 : ℝ) * S y),
      fun y => mul_nonneg hK (Real.exp_nonneg _), (hexpi (1 / 8) (by norm_num)).const_mul K, ?_⟩
    intro y q hq
    have htri : ‖y‖ ≤ ‖y + q‖ + R := by
      calc
        ‖y‖ = ‖y + q - q‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖y + q‖ + ‖q‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have ht : S y ≤ 2 * S (y + q) + 2 * R ^ 2 := by
      have hsquare : ‖y‖ ^ 2 ≤ (‖y + q‖ + R) ^ 2 := by gcongr
      dsimp [S]
      nlinarith [sq_nonneg (‖y + q‖ - R)]
    have hshift : (D * c) * Real.exp (-(1 / 4 : ℝ) * S (y + q)) ≤
        K * Real.exp (-(1 / 8 : ℝ) * S y) := by
      dsimp only [K]
      rw [mul_assoc (D * c), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hD hc)
      exact Real.exp_le_exp.mpr (by linarith)
    exact ⟨(hb (y + q)).1.trans hshift, (hb (y + q)).2.trans hshift⟩
  have hHi : Integrable H (standardLaw d) := by
    rw [hvol, integrable_withDensity_iff hr.continuous.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
    obtain ⟨M, _, hM, hb⟩ := hmaj 0 le_rfl
    apply hM.mono' ((hHc.continuous.mul hr.continuous).aestronglyMeasurable.congr ?_)
    · exact Filter.Eventually.of_forall (fun x => by
        rw [ENNReal.toReal_ofReal (hrp x), Real.norm_eq_abs]
        simpa [add_zero, W] using (hb x 0 (by simp)).1)
    · exact Filter.Eventually.of_forall (fun x => by simp [ENNReal.toReal_ofReal (hrp x)])
  exact ⟨rho, hr.continuous, hrp, hvol, hHi, hW, hmaj⟩
  /- @proof-region region.target-node.session.0d0e25d1e67f2a35 end -/

end

end Statlib.Imported

