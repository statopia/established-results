import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.Vocabulary
import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.Base

open Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] theorem1RegressionMeasurableSpace
universe u

set_option autoImplicit false in
theorem threshold_posterior_comparison_c50f9602 : ∀ {d n m : ℕ} (hn : 1 ≤ n)
    {F : Set (Theorem1Regression d)}
    (prior : letI : MeasurableSpace (Theorem1Regression d) := borel (Theorem1Regression d)
             ProbabilityMeasure F)
    (f0 : F) (F0 sigma lam tau eps : ℝ)
    (hF0 : 0 < F0) (hf0 : ∀ x : Theorem1Design d, |f0.1 x| ≤ F0)
    (hsigma : 0 < sigma) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (htau : 0 < tau) (heps : 0 < eps) (heps_le : eps ≤ F0)
    (hprior : letI : MeasurableSpace (Theorem1Regression d) := borel (Theorem1Regression d)
              0 < (prior : Measure F) {f : F | ∀ x : Theorem1Design d, |f.1 x - f0.1 x| ≤ eps})
    (mu : ProbabilityMeasure (Theorem1Sample d n))
    (adversary : Theorem1Contamination d n m)
    (S : Set F)
    (hS : letI : MeasurableSpace (Theorem1Regression d) := borel (Theorem1Regression d)
          MeasurableSet S)
    (A : Set (Theorem1Sample d n)) (hA : MeasurableSet A),
    letI : MeasurableSpace (Theorem1Regression d) := borel (Theorem1Regression d)
    let B : Set F := {f : F | ∀ x : Theorem1Design d, |f.1 x - f0.1 x| ≤ eps}
    let deletions := {J : Finset (Fin n) // J.card ≤ m}
    let loss (z : Theorem1Sample d n) (H : Finset (Fin n)) (f : F) : ℝ :=
      (1 / (2 * sigma ^ 2)) * ∑ i ∈ H,
        theorem1ThresholdWeight lam tau (z i).2 * (f.1 (z i).1 - (z i).2) ^ 2
    let retained (z : Theorem1Sample d n) (J : deletions) (D : Set F) : ℝ≥0∞ :=
      let H : Finset (Fin n) := Finset.univ \ J.1
      ∫⁻ f in D, ENNReal.ofReal (Real.exp (loss z H f0 - loss z H f)) ∂(prior : Measure F)
    let K : ℝ := (m : ℝ) * lam * (tau ^ 2 + 4 * F0 ^ 2) / sigma ^ 2
    (∫⁻ z', theorem1Posterior (prior : Measure F) sigma lam tau z' S
      ∂(theorem1CorruptedLaw (mu : Measure (Theorem1Sample d n)) adversary)) ≤
      ENNReal.ofReal (Real.exp K) *
        (∫⁻ z in A, (⨆ J : deletions, retained z J S) / (⨅ J : deletions, retained z J B)
          ∂(mu : Measure (Theorem1Sample d n))) +
        (mu : Measure (Theorem1Sample d n)) Aᶜ := by
  /- @proof-region region.target-node.session.599ad8dc50cc2298 begin -/
  classical
  intro d n m hn F prior f0 F0 sigma lam tau eps hF0 hf0 hsigma hlam htau heps heps_le hprior mu adversary S hS A hA
  intro B deletions loss retained K
  letI : BorelSpace (Theorem1Regression d) := ⟨rfl⟩
  letI := adversary.measurableSpaceU
  have hcoef : 0 ≤ 1 / (2 * sigma ^ 2) := by positivity
  have hwcont : Continuous (theorem1ThresholdWeight lam tau) := by
    unfold theorem1ThresholdWeight
    apply Continuous.div₀ continuous_const
    · fun_prop (disch := exact ne_of_gt htau)
    · intro y
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ((y / tau) ^ 2)))
  have hw0 (y : ℝ) : 0 ≤ theorem1ThresholdWeight lam tau y := by
    have hl := hlam.1
    have hd : 0 < max (1 : ℝ) ((y / tau) ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    unfold theorem1ThresholdWeight
    positivity
  have hloss (z : Theorem1Sample d n) (H : Finset (Fin n)) (f : F) : 0 ≤ loss z H f := by
    exact mul_nonneg hcoef (Finset.sum_nonneg fun i _ => mul_nonneg (hw0 _) (sq_nonneg _))
  have hcont (H : Finset (Fin n)) : Continuous (fun p : Theorem1Sample d n × F => loss p.1 H p.2) := by
    have he (i : Fin n) : Continuous (fun p : Theorem1Sample d n × F => p.1 i) := by fun_prop
    have hf (i : Fin n) : Continuous (fun p : Theorem1Sample d n × F => p.2.1 (p.1 i).1) :=
      (by fun_prop : Continuous (fun p : Theorem1Sample d n × F => p.2.1)).eval (he i).fst
    change Continuous (fun p : Theorem1Sample d n × F => (1 / (2 * sigma ^ 2)) *
      ∑ i ∈ H, theorem1ThresholdWeight lam tau (p.1 i).2 * (p.2.1 (p.1 i).1 - (p.1 i).2) ^ 2)
    fun_prop
  have hB : MeasurableSet B := by
    have hclosed (x : Theorem1Design d) : IsClosed {f : F | |f.1 x - f0.1 x| ≤ eps} := by
      have hc : Continuous (fun f : F => f.1 x) :=
        (by fun_prop : Continuous (fun f : F => f.1)).eval continuous_const
      exact isClosed_le (by fun_prop) continuous_const
    have heq : B = ⋂ x : Theorem1Design d, {f : F | |f.1 x - f0.1 x| ≤ eps} := by
      ext f
      simp [B]
    rw [heq]
    exact (isClosed_iInter hclosed).measurableSet
  have hterm (a y : ℝ) (ha : |a| ≤ 2 * F0) :
      theorem1ThresholdWeight lam tau y * (a - y) ^ 2 ≤ 2 * lam * (tau ^ 2 + 4 * F0 ^ 2) := by
    let D := max (1 : ℝ) ((y / tau) ^ 2)
    have hD1 : 1 ≤ D := le_max_left _ _
    have hD : 0 < D := by linarith
    have hly := hlam.1
    have hwy : theorem1ThresholdWeight lam tau y ≤ lam := by
      change lam / D ≤ lam
      apply (div_le_iff₀ hD).2
      nlinarith
    have hy : y ^ 2 ≤ D * tau ^ 2 := by
      have hy' : (y / tau) ^ 2 ≤ D := le_max_right _ _
      have hp : 0 < tau ^ 2 := by positivity
      apply (div_le_iff₀ hp).1
      simpa only [div_pow] using hy'
    have hwy2 : theorem1ThresholdWeight lam tau y * y ^ 2 ≤ lam * tau ^ 2 := by
      change lam / D * y ^ 2 ≤ lam * tau ^ 2
      calc
        lam / D * y ^ 2 ≤ lam / D * (D * tau ^ 2) := mul_le_mul_of_nonneg_left hy (by positivity)
        _ = lam * tau ^ 2 := by field_simp
    have ha2 : a ^ 2 ≤ 4 * F0 ^ 2 := by
      have h := abs_le.mp ha
      nlinarith [mul_nonneg (show 0 ≤ 2 * F0 - a by linarith) (show 0 ≤ 2 * F0 + a by linarith)]
    have hwa := mul_le_mul_of_nonneg_right hwy (sq_nonneg a)
    have hla := mul_le_mul_of_nonneg_left ha2 (le_of_lt hly)
    have hsq : (a - y) ^ 2 ≤ 2 * (a ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (a + y)]
    have h := mul_le_mul_of_nonneg_left hsq (hw0 y)
    linarith only [h, hwa, hwy2, hla]
  have hbad (w : Theorem1Sample d n) (J : deletions) (f : F) (hf : f ∈ B) : loss w J.1 f ≤ K := by
    have hbound (x : Theorem1Design d) : |f.1 x| ≤ 2 * F0 := by
      have hh := abs_add_le (f.1 x - f0.1 x) (f0.1 x)
      rw [sub_add_cancel] at hh
      exact hh.trans (by linarith [hf x, hf0 x])
    have hc : (J.1.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast J.2
    have hc' := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2 * lam * (tau ^ 2 + 4 * F0 ^ 2) by
      have := hlam.1
      positivity)
    change (1 / (2 * sigma ^ 2)) * (∑ i ∈ J.1, _) ≤ K
    calc
      _ ≤ (1 / (2 * sigma ^ 2)) * (∑ _i ∈ J.1, 2 * lam * (tau ^ 2 + 4 * F0 ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm _ _ (hbound (w i).1)) hcoef
      _ ≤ (1 / (2 * sigma ^ 2)) * ((m : ℝ) * (2 * lam * (tau ^ 2 + 4 * F0 ^ 2))) := by
        simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hc' hcoef
      _ = K := by unfold K; ring
  have hsplit (z : Theorem1Sample d n) (v : adversary.U) : ∃ J : deletions,
      ∀ f : F, loss (adversary.T (z, v)) Finset.univ f =
        loss z (Finset.univ \ J.1) f + loss (adversary.T (z, v)) J.1 f := by
    let w := adversary.T (z, v)
    let O := Finset.univ.filter (fun i : Fin n => z i ≠ w i)
    have hO : O.card ≤ m := adversary.changes_le z v
    refine ⟨⟨O, hO⟩, fun f => ?_⟩
    change loss w Finset.univ f = loss z (Finset.univ \ O) f + loss w O f
    have heq : loss z (Finset.univ \ O) f = loss w (Finset.univ \ O) f := by
      unfold loss
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := (Finset.mem_sdiff.mp hi).2
      have h : z i = w i := by simpa [O] using hi'
      rw [h]
    rw [heq]
    unfold loss
    rw [← mul_add, Finset.sum_sdiff (Finset.subset_univ O)]
  let P : Measure F := prior
  let U (z : Theorem1Sample d n) (H : Finset (Fin n)) (D : Set F) : ℝ≥0∞ :=
    ∫⁻ f in D, ENNReal.ofReal (Real.exp (-loss z H f)) ∂P
  have hmU (H : Finset (Fin n)) (D : Set F) : Measurable (fun z => U z H D) := by
    exact ((Real.continuous_exp.comp (hcont H).neg).measurable.ennreal_ofReal).lintegral_prod_right
  have hpost (w : Theorem1Sample d n) :
      theorem1Posterior P sigma lam tau w S = U w Finset.univ S / U w Finset.univ Set.univ := by
    have hweight (f : F) : theorem1PosteriorWeight sigma lam tau w f.1 =
        ENNReal.ofReal (Real.exp (-loss w Finset.univ f)) := by
      unfold theorem1PosteriorWeight loss
      rw [neg_mul]
    simp only [theorem1Posterior, Measure.smul_apply, withDensity_apply _ hS, hweight,
      U, Measure.restrict_univ, ENNReal.div_eq_inv_mul]
    rfl
  have hpost1 (w : Theorem1Sample d n) : theorem1Posterior P sigma lam tau w S ≤ 1 := by
    rw [hpost]
    apply le_trans (ENNReal.div_le_div _ le_rfl) ENNReal.div_self_le_one
    simpa only [U, Measure.restrict_univ] using
      lintegral_mono' (μ := P.restrict S) (ν := P) Measure.restrict_le_self
        (f := fun f => ENNReal.ofReal (Real.exp (-loss w Finset.univ f))) le_rfl
  let E (r : ℝ) := ENNReal.ofReal (Real.exp r)
  have hE0 (r : ℝ) : E r ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos r))
  have hEt (r : ℝ) : E r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hEadd (r s : ℝ) : E (r + s) = E r * E s := by
    simp only [E, Real.exp_add, ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
  have hscale (r : ℝ) (z : Theorem1Sample d n) (H : Finset (Fin n)) (D : Set F) :
      (∫⁻ f in D, E (r + -loss z H f) ∂P) = E r * U z H D := by
    simp only [hEadd, U]
    apply lintegral_const_mul
    have hc : Continuous (fun f : F => (z, f)) := by fun_prop
    exact (Real.continuous_exp.comp ((hcont H).comp hc).neg).measurable.ennreal_ofReal
  have hret (z : Theorem1Sample d n) (J : deletions) (D : Set F) :
      retained z J D = E (loss z (Finset.univ \ J.1) f0) * U z (Finset.univ \ J.1) D := by
    simpa only [retained, sub_eq_add_neg] using
      hscale (loss z (Finset.univ \ J.1) f0) z (Finset.univ \ J.1) D
  let Q (z : Theorem1Sample d n) := (⨆ J : deletions, retained z J S) / (⨅ J : deletions, retained z J B)
  have hpoint (z : Theorem1Sample d n) (v : adversary.U) :
      theorem1Posterior P sigma lam tau (adversary.T (z, v)) S ≤ E K * Q z := by
    obtain ⟨J, hJ⟩ := hsplit z v
    let w := adversary.T (z, v)
    let H := Finset.univ \ J.1
    change ∀ f : F, loss w Finset.univ f = loss z H f + loss w J.1 f at hJ
    have hnume : U w Finset.univ S ≤ U z H S := by
      apply lintegral_mono
      intro f
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      change -loss w Finset.univ f ≤ -loss z H f
      rw [hJ f]
      linarith [hloss w J.1 f]
    have hden : E (-K) * U z H B ≤ U w Finset.univ Set.univ := calc
      _ = ∫⁻ f in B, E (-K + -loss z H f) ∂P := (hscale (-K) z H B).symm
      _ ≤ U w Finset.univ B := by
        apply setLIntegral_mono_ae' hB
        apply Filter.Eventually.of_forall
        intro f hf
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        change -K + -loss z H f ≤ -loss w Finset.univ f
        rw [hJ f]
        linarith [hbad w J f hf]
      _ ≤ _ := by
        simpa only [U, Measure.restrict_univ] using
          lintegral_mono' (μ := P.restrict B) (ν := P) Measure.restrict_le_self
            (f := fun f => ENNReal.ofReal (Real.exp (-loss w Finset.univ f))) le_rfl
    have hEK : E (-K) * E K = 1 := by rw [← hEadd]; simp [E]
    calc
      _ ≤ U z H S / (E (-K) * U z H B) := by
        rw [hpost]
        exact ENNReal.div_le_div hnume hden
      _ = (E K * U z H S) / U z H B := by
        rw [← ENNReal.mul_div_mul_left (U z H S) (E (-K) * U z H B) (hE0 K) (hEt K),
          ← mul_assoc, mul_comm (E K) (E (-K)), hEK, one_mul]
      _ = E K * (U z H S / U z H B) := by
        simp only [ENNReal.div_eq_inv_mul]
        ac_rfl
      _ = E K * (retained z J S / retained z J B) := by
        rw [hret z J S, hret z J B, ENNReal.mul_div_mul_left _ _ (hE0 _) (hEt _)]
      _ ≤ _ := mul_le_mul_right (ENNReal.div_le_div (le_iSup (fun J => retained z J S) J)
        (iInf_le (fun J => retained z J B) J)) _
  have hmPost : Measurable (fun w : Theorem1Sample d n => theorem1Posterior P sigma lam tau w S) := by
    simp only [hpost, ENNReal.div_eq_inv_mul]
    exact (hmU Finset.univ Set.univ).inv.mul (hmU Finset.univ S)
  have hmRet (J : deletions) (D : Set F) : Measurable (fun z => retained z J D) := by
    let H := Finset.univ \ J.1
    have hc : Continuous (fun z : Theorem1Sample d n => (z, f0)) := by fun_prop
    simp only [hret]
    exact (Real.continuous_exp.comp ((hcont H).comp hc)).measurable.ennreal_ofReal.mul (hmU H D)
  have hmQ : Measurable Q := by
    simp only [Q, ENNReal.div_eq_inv_mul]
    exact (Measurable.iInf (fun J => hmRet J B)).inv.mul (Measurable.iSup (fun J => hmRet J S))
  let M : Measure (Theorem1Sample d n × adversary.U) :=
    (mu : Measure (Theorem1Sample d n)).prod (adversary.nu : Measure adversary.U)
  let C : Set (Theorem1Sample d n × adversary.U) := Prod.fst ⁻¹' A
  let g (p : Theorem1Sample d n × adversary.U) := theorem1Posterior P sigma lam tau (adversary.T p) S
  have hfst : MeasurePreserving Prod.fst M (mu : Measure (Theorem1Sample d n)) := measurePreserving_fst
  have hC : MeasurableSet C := hA.preimage measurable_fst
  have ht : Measurable adversary.T := adversary.measurable_T
  have hmain : (∫⁻ p in C, g p ∂M) ≤ E K * (∫⁻ z in A, Q z ∂(mu : Measure (Theorem1Sample d n))) := calc
    _ ≤ ∫⁻ p in C, E K * Q p.1 ∂M := by
      apply lintegral_mono
      intro p
      exact hpoint p.1 p.2
    _ = E K * (∫⁻ z in A, Q z ∂(mu : Measure (Theorem1Sample d n))) := by
      have hmFst : Measurable (fun p : Theorem1Sample d n × adversary.U => Q p.1) :=
        hmQ.comp measurable_fst
      rw [lintegral_const_mul (E K) hmFst]
      exact congrArg (E K * ·) ((hfst.restrict_preimage hA).lintegral_comp hmQ)
  have hexc : (∫⁻ p in Cᶜ, g p ∂M) ≤ (mu : Measure (Theorem1Sample d n)) Aᶜ := calc
    _ ≤ ∫⁻ _p in Cᶜ, (1 : ℝ≥0∞) ∂M := lintegral_mono fun p => hpost1 (adversary.T p)
    _ = M Cᶜ := by rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
    _ = (mu : Measure (Theorem1Sample d n)) Aᶜ := hfst.measure_preimage hA.compl.nullMeasurableSet
  change (∫⁻ w, theorem1Posterior P sigma lam tau w S ∂M.map adversary.T) ≤
    E K * (∫⁻ z in A, Q z ∂(mu : Measure (Theorem1Sample d n))) + (mu : Measure (Theorem1Sample d n)) Aᶜ
  rw [lintegral_map hmPost ht]
  change (∫⁻ p, g p ∂M) ≤ _
  rw [← lintegral_add_compl g hC]
  exact add_le_add hmain hexc
  /- @proof-region region.target-node.session.599ad8dc50cc2298 end -/

end

end Statlib.Imported
