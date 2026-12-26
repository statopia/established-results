import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.Vocabulary
import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.Base
import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.ProvedNodes.Node_2153170053_0c7f4d52_17adac5c
import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.ProvedNodes.Node_3486412668_48f48e74_7c4eda77


open Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
set_option maxHeartbeats 2000000

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] theorem1RegressionMeasurableSpace
universe u

set_option autoImplicit false in
theorem clean_renyi_numerator_2a2bdc90 : ∀ (d : ℕ) (PX : ProbabilityMeasure (Theorem1Design d))
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set (Theorem1Regression d)) (f0 : F)
    (prior : letI := theorem1RegressionMeasurableSpace d; ProbabilityMeasure F)
    (n m : ℕ) (hn : 2 ≤ n) (hm : m < n)
    (eta : ℝ) (heta : eta ∈ Set.Ico (0 : ℝ) 1)
    (hfrac : (m : ℝ) / (n : ℝ) ≤ eta)
    (lam : ℝ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (b : ℝ) (hb : 0 ≤ b)
    (hcard : ((Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m)).card : ℝ) ≤
      Real.exp (2 * (m : ℝ) * Real.log (n : ℝ))),
    letI := theorem1RegressionMeasurableSpace d
    let deletions : Finset (Finset (Fin n)) := Finset.univ.filter (fun J => J.card ≤ m)
    let P : Theorem1Regression d → Measure (Theorem1Observation d) :=
      theorem1ObservationLaw (PX : Measure (Theorem1Design d)) sigma
    let tail : Set F := {f : F | b ≤ (1 - eta) * (1 - lam) * theorem1Renyi lam (P f.val) (P f0.val)}
    let loss : Finset (Fin n) → Theorem1Sample d n → F → ℝ := fun H z f =>
      (lam / (2 * sigma ^ 2)) * ∑ i ∈ H, (f.val (z i).1 - (z i).2) ^ 2
    let integral : Finset (Fin n) → Theorem1Sample d n → ℝ≥0∞ := fun H z =>
      ∫⁻ f in tail, ENNReal.ofReal (Real.exp (loss H z f0 - loss H z f)) ∂(prior : Measure F)
    MeasurableSet tail ∧
      (∫⁻ z : Theorem1Sample d n, (⨆ J : ↥deletions, integral (J.val)ᶜ z)
        ∂(theorem1SampleLaw (PX : Measure (Theorem1Design d)) sigma f0.val n)) ≤
        ENNReal.ofReal (Real.exp (2 * (m : ℝ) * Real.log (n : ℝ) - (n : ℝ) * b)) := by
  /- @proof-region region.target-node.session.3acfa004d07ca348 begin -/
  classical
  intro d PX sigma hsigma F f0 prior n m hn hm eta heta hfrac lam hlam b hb hcard
  dsimp only
  let P := theorem1ObservationLaw (PX : Measure (Theorem1Design d)) sigma
  let Q := P f0.val
  let S := theorem1SampleLaw (PX : Measure (Theorem1Design d)) sigma f0.val n
  haveI hP (h : Theorem1Regression d) : IsProbabilityMeasure (P h) := by
    unfold P theorem1ObservationLaw
    apply Measure.isProbabilityMeasure_map
    exact (show Measurable (fun z : Theorem1Observation d => (z.1, h z.1 + sigma * z.2)) by
      fun_prop).aemeasurable
  haveI : IsProbabilityMeasure Q := hP f0.val
  haveI : IsProbabilityMeasure S := Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => Q)
  let A (f : F) (z : Theorem1Observation d) : ℝ :=
    (1 / (2 * sigma ^ 2)) * ((z.2 - f0.val z.1)^2 - (z.2 - f.val z.1)^2)
  let R (f : F) (z : Theorem1Observation d) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (A f z))
  let W (f : F) (z : Theorem1Observation d) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * A f z))
  haveI : BorelSpace (Theorem1Regression d) := ⟨rfl⟩
  have hA : Measurable (Function.uncurry A) := by
    have hev : Measurable (fun z : Theorem1Regression d × Theorem1Design d => z.1 z.2) := by
      apply Continuous.measurable
      fun_prop
    have hev' : Measurable (fun z : F × Theorem1Observation d => z.1.val z.2.1) :=
      hev.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd.fst)
    unfold A Function.uncurry
    fun_prop
  have hR (f : F) : Measurable (R f) := by
    exact (hA.comp (measurable_const.prodMk measurable_id)).exp.ennreal_ofReal
  have hW : Measurable (Function.uncurry W) := by
    exact (measurable_const.mul hA).exp.ennreal_ofReal
  have hdens (f : F) : P f.val = Q.withDensity (R f) := by
    let H : Finset (Fin 1) := {0}
    let i : H := ⟨0, by simp [H]⟩
    have hd := (retained_gaussian_likelihood_ratio_48f48e74 d 1 PX sigma hsigma H f.val f0.val).1
    change Measure.pi (fun _ : H => P f.val) = (Measure.pi (fun _ : H => Q)).withDensity _ at hd
    have hsum (z : H → Theorem1Observation d) :
        (∑ j : H, (((z j).2 - f0.val (z j).1)^2 - ((z j).2 - f.val (z j).1)^2)) =
        ((z i).2 - f0.val (z i).1)^2 - ((z i).2 - f.val (z i).1)^2 := by
      haveI : Subsingleton H := ⟨fun a c => Subtype.ext (Subsingleton.elim a.val c.val)⟩
      exact Finset.sum_eq_single i (fun j _ hj => (hj (Subsingleton.elim j i)).elim)
        (fun hi => (hi (Finset.mem_univ i)).elim)
    simp only [hsum] at hd
    change Measure.pi (fun _ : H => P f.val) =
      (Measure.pi (fun _ : H => Q)).withDensity (fun z => R f (z i)) at hd
    apply Measure.ext
    intro s hs
    have hsf := (measurePreserving_eval (fun _ : H => P f.val) i)
    have hsq := (measurePreserving_eval (fun _ : H => Q) i)
    calc
      P f.val s = Measure.pi (fun _ : H => P f.val) ((Function.eval i) ⁻¹' s) := by
        calc
          P f.val s = (Measure.pi (fun _ : H => P f.val)).map (Function.eval i) s :=
            congrArg (fun μ => μ s) hsf.map_eq.symm
          _ = _ := Measure.map_apply hsf.measurable hs
      _ = ∫⁻ z, s.indicator (R f) (z i) ∂Measure.pi (fun _ : H => Q) := by
        rw [hd, withDensity_apply _ (hsf.measurable hs), ← lintegral_indicator (hsf.measurable hs)]
        apply lintegral_congr
        intro z
        by_cases hz : z i ∈ s
        · rw [Set.indicator_of_mem hz]
          exact Set.indicator_of_mem (show z ∈ (Function.eval i) ⁻¹' s from hz) _
        · rw [Set.indicator_of_notMem hz]
          exact Set.indicator_of_notMem (show z ∉ (Function.eval i) ⁻¹' s from hz) _
      _ = ∫⁻ z, s.indicator (R f) z ∂Q := hsq.lintegral_comp ((hR f).indicator hs)
      _ = Q.withDensity (R f) s := by rw [withDensity_apply _ hs, lintegral_indicator hs]
  let M (f : F) := ∫⁻ z, W f z ∂Q
  have hMf : Measurable M := hW.lintegral_prod_right
  have hWf (f : F) : Measurable (W f) := hW.comp (measurable_const.prodMk measurable_id)
  have hpw (f : F) (z : Theorem1Observation d) : (R f z).rpow lam = W f z := by
    change ENNReal.ofReal (Real.exp (A f z)) ^ lam = ENNReal.ofReal (Real.exp (lam * A f z))
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hlam.1.le, mul_comm lam,
      Real.exp_mul (A f z) lam]
  have hRenyi (f : F) : theorem1Renyi lam (P f.val) Q =
      (1 / (lam - 1)) * Real.log (M f).toReal := by
    have hrn : (P f.val).rnDeriv Q =ᶠ[ae Q] R f := by
      rw [hdens f]
      exact Q.rnDeriv_withDensity (hR f)
    have hi : (∫⁻ z, ((P f.val).rnDeriv Q z).rpow lam ∂Q) = M f := by
      apply lintegral_congr_ae
      filter_upwards [hrn] with z hz
      rw [hz, hpw]
    unfold theorem1Renyi
    rw [hi]
  have hMne (f : F) : M f ≠ 0 := by
    intro h
    have he := (lintegral_eq_zero_iff (hWf f)).mp h
    haveI : (ae Q).NeBot := ⟨fun hq => by
      have hzero := ae_eq_bot.mp hq
      have hu : Q Set.univ = 1 := by simp
      simp [hzero] at hu⟩
    obtain ⟨z, hz⟩ := he.exists
    exact (not_le_of_gt (Real.exp_pos _)) (ENNReal.ofReal_eq_zero.mp hz)
  have hMtop (f : F) : M f ≠ ⊤ := by
    have hnorm : (∫⁻ z, R f z ∂Q) = 1 := by
      have hu : P f.val Set.univ = 1 := by simp
      rw [hdens f, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
      exact hu
    have hle : M f ≤ 1 + 1 := by
      calc
        M f ≤ ∫⁻ z, 1 + R f z ∂Q := by
          apply lintegral_mono
          intro z
          rw [← hpw]
          change R f z ^ lam ≤ 1 + R f z
          by_cases h : R f z ≤ 1
          · exact (ENNReal.rpow_le_one h hlam.1.le).trans (by simp)
          · have hz := ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hlam.2.le
            rw [ENNReal.rpow_one] at hz
            exact hz.trans (by simp)
        _ = 1 + 1 := by
          rw [lintegral_add_left measurable_const, hnorm, lintegral_const]
          simp
    have htwo : (1 : ℝ≥0∞) + 1 < ⊤ := by simp
    exact ne_of_lt (hle.trans_lt htwo)
  let T : Set F := {f | b ≤ (1 - eta) * (1 - lam) * theorem1Renyi lam (P f.val) Q}
  have hT : MeasurableSet T := by
    have hmeas : Measurable (fun f : F => theorem1Renyi lam (P f.val) Q) := by
      simp only [hRenyi]
      exact measurable_const.mul (Real.measurable_log.comp hMf.ennreal_toReal)
    exact measurableSet_le measurable_const (measurable_const.mul hmeas)
  let K (H : Finset (Fin n)) (z : Theorem1Sample d n) (f : F) := ∏ i ∈ H, W f (z i)
  have hK (H : Finset (Fin n)) : Measurable (Function.uncurry (K H)) := by
    unfold K Function.uncurry
    apply Finset.measurable_prod
    intro i hi
    have heval : Measurable (fun z : Theorem1Sample d n => z i) := measurable_pi_apply i
    have hpair : Measurable (fun p : Theorem1Sample d n × F => (p.2, p.1 i)) :=
      measurable_snd.prodMk (heval.comp measurable_fst)
    change Measurable ((Function.uncurry W) ∘ (fun p : Theorem1Sample d n × F => (p.2, p.1 i)))
    exact hW.comp hpair
  have hKeq (H : Finset (Fin n)) (z : Theorem1Sample d n) (f : F) :
      ENNReal.ofReal (Real.exp ((lam / (2 * sigma ^ 2)) *
        (∑ i ∈ H, (f0.val (z i).1 - (z i).2)^2) - (lam / (2 * sigma ^ 2)) *
        (∑ i ∈ H, (f.val (z i).1 - (z i).2)^2))) = K H z f := by
    have he : (lam / (2 * sigma ^ 2)) * (∑ i ∈ H, (f0.val (z i).1 - (z i).2)^2) -
        (lam / (2 * sigma ^ 2)) * (∑ i ∈ H, (f.val (z i).1 - (z i).2)^2) =
        ∑ i ∈ H, lam * A f (z i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [A]
      ring
    rw [he, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  have hmoment (H : Finset (Fin n)) (f : F) : (∫⁻ z, K H z f ∂S) = M f ^ H.card := by
    change (∫⁻ z, ∏ i ∈ H, W f (z i) ∂Measure.pi (fun _ : Fin n => Q)) = _
    have hi : iIndepFun (fun (i : Fin n) (z : Theorem1Sample d n) => W f (z i))
        (Measure.pi (fun _ : Fin n => Q)) :=
      iIndepFun_pi (μ := fun _ : Fin n => Q) (fun _ => (hWf f).aemeasurable)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi
      (fun i => (hWf f).comp (measurable_pi_apply i))]
    calc
      _ = ∏ _i ∈ H, M f := Finset.prod_congr rfl (fun i _ =>
        (measurePreserving_eval (fun _ : Fin n => Q) i).lintegral_comp (hWf f))
      _ = _ := by simp
  let D : Finset (Finset (Fin n)) := Finset.univ.filter (fun J => J.card ≤ m)
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(n : ℝ) * b))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmn : (m : ℝ) ≤ eta * (n : ℝ) := (div_le_iff₀ hnpos).mp hfrac
  have hMbound (J : D) (f : F) (hf : f ∈ T) : M f ^ (J.valᶜ).card ≤ c := by
    have hjm : J.val.card ≤ m := (Finset.mem_filter.mp J.property).2
    have hjn : J.val.card ≤ n := hjm.trans hm.le
    have hk : (n : ℝ) * (1 - eta) ≤ ((J.valᶜ).card : ℝ) := by
      rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hjn]
      have hjm' : (J.val.card : ℝ) ≤ m := by exact_mod_cast hjm
      nlinarith only [hmn, hjm']
    let u := -Real.log (M f).toReal
    have hcoef : (1 - lam) * (1 / (lam - 1)) = -1 := by
      have hne : lam - 1 ≠ 0 := by linarith [hlam.2]
      field_simp
      <;> ring
    have htu : b ≤ (1 - eta) * u := by
      change b ≤ (1 - eta) * (1 - lam) * theorem1Renyi lam (P f.val) Q at hf
      rw [hRenyi, ← mul_assoc ((1 - eta) * (1 - lam)),
        mul_assoc (1 - eta) (1 - lam), hcoef, mul_assoc (1 - eta) (-1), neg_one_mul] at hf
      exact hf
    have hEta : 0 < 1 - eta := sub_pos.mpr heta.2
    have hu : 0 ≤ u := by
      have hp : 0 ≤ (1 - eta) * u := hb.trans htu
      exact nonneg_of_mul_nonneg_right hp hEta
    have hbound : (n : ℝ) * b ≤ ((J.valᶜ).card : ℝ) * u := calc
      _ ≤ (n : ℝ) * ((1 - eta) * u) := mul_le_mul_of_nonneg_left htu hnpos.le
      _ = ((n : ℝ) * (1 - eta)) * u := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hk hu
    have he : M f ^ (J.valᶜ).card = ENNReal.ofReal
        (Real.exp (((J.valᶜ).card : ℝ) * Real.log (M f).toReal)) := by
      rw [Real.exp_nat_mul, Real.exp_log (ENNReal.toReal_pos (hMne f) (hMtop f)),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hMtop f)]
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hneg := neg_le_neg hbound
    simpa only [u, mul_neg, neg_neg, neg_mul] using hneg
  let μ := (prior : Measure F).restrict T
  let I (H : Finset (Fin n)) (z : Theorem1Sample d n) := ∫⁻ f, K H z f ∂μ
  have hI (H : Finset (Fin n)) : Measurable (I H) := (hK H).lintegral_prod_right
  have hfixed (J : D) : (∫⁻ z, I (J.valᶜ) z ∂S) ≤ c := by
    change (∫⁻ z, ∫⁻ f, K (J.valᶜ) z f ∂μ ∂S) ≤ c
    rw [lintegral_lintegral_swap (hK (J.valᶜ)).aemeasurable]
    simp only [hmoment]
    have hmass : μ Set.univ ≤ 1 := by
      rw [show μ Set.univ = (prior : Measure F) T by
        simp only [μ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]]
      exact (measure_mono (Set.subset_univ T)).trans (by simp)
    calc
      _ ≤ ∫⁻ _f, c ∂μ := by
        rw [← lintegral_indicator hT, ← lintegral_indicator hT]
        apply lintegral_mono
        intro f
        by_cases hf : f ∈ T
        · simpa only [Set.indicator_of_mem hf] using hMbound J f hf
        · simp only [Set.indicator_of_notMem hf, le_refl]
      _ = c * μ Set.univ := lintegral_const c
      _ ≤ c * 1 := mul_le_mul_right hmass c
      _ = c := mul_one c
  have htotal : (∫⁻ z, (⨆ J : D, I (J.valᶜ) z) ∂S) ≤
      ENNReal.ofReal (Real.exp (2 * (m : ℝ) * Real.log (n : ℝ) - (n : ℝ) * b)) := by
    calc
      _ ≤ ∫⁻ z, ∑ J : D, I (J.valᶜ) z ∂S := by
        apply lintegral_mono
        intro z
        apply iSup_le
        intro J
        exact Finset.single_le_sum (f := fun j : D => I (j.valᶜ) z)
          (fun j _ => zero_le _) (Finset.mem_univ J)
      _ = ∑ J : D, ∫⁻ z, I (J.valᶜ) z ∂S :=
        lintegral_finset_sum Finset.univ (fun J _ => hI (J.valᶜ))
      _ ≤ ∑ _J : D, c := Finset.sum_le_sum (fun J _ => hfixed J)
      _ = (D.card : ℝ≥0∞) * c := by simp [Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (Real.exp (2 * (m : ℝ) * Real.log (n : ℝ))) * c := by
        apply mul_le_mul_left
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcard
      _ = _ := by
        dsimp only [c]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul, ← sub_eq_add_neg]
  refine ⟨hT, ?_⟩
  refine le_trans (le_of_eq ?_) htotal
  apply lintegral_congr
  intro z
  apply iSup_congr
  intro J
  apply lintegral_congr
  intro f
  exact hKeq _ z f
  /- @proof-region region.target-node.session.3acfa004d07ca348 end -/

end

end Statlib.Imported
