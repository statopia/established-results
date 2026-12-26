import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.Vocabulary
import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.Base
import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.ProvedNodes.Node_2153170053_0c7f4d52_17adac5c
import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.ProvedNodes.Node_3486412668_48f48e74_7c4eda77
import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.ExternalNodes.Node_4e38c0b212aeaf238af1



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
theorem clean_denominator_floor_1e3e227f : ∀ (d : ℕ) (PX : ProbabilityMeasure (Theorem1Design d))
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set (Theorem1Regression d))
    (hF : ∀ f : F, MemLp (f.1 : Theorem1Design d → ℝ) 2
      (PX : Measure (Theorem1Design d)))
    (f0 : F) (F0 : ℝ) (hF0 : 0 < F0)
    (hf0 : ∀ x : Theorem1Design d, |f0.1 x| ≤ F0)
    (prior : letI := theorem1RegressionMeasurableSpace d; ProbabilityMeasure F)
    (n m : ℕ) (hn : 2 ≤ n) (hm : m < n)
    (lam eps : ℝ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (heps : 0 < eps),
    letI := theorem1RegressionMeasurableSpace d
    let B : Set F := {f : F | ∀ x : Theorem1Design d, |f.1 x - f0.1 x| ≤ eps}
    let r : ℝ := (n : ℝ) * eps ^ 2
    let c : ℝ := lam * (1 + lam) / (2 * sigma ^ 2)
    let logCount : ℝ := 2 * (m : ℝ) * Real.log (n : ℝ)
    let gamma : ℝ := logCount + (1 + 2 * c) * r
    let deletionSets : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun J : Finset (Fin n) => J.card ≤ m)
    let L : Finset (Fin n) → Theorem1Sample d n → F → ℝ := fun H z f =>
      (lam / (2 * sigma ^ 2)) * ∑ i ∈ H, (f.1 (z i).1 - (z i).2) ^ 2
    let I : Finset (Fin n) → Theorem1Sample d n → ℝ≥0∞ := fun H z =>
      ∫⁻ f in B, ENNReal.ofReal (Real.exp (L H z f0 - L H z f)) ∂(prior : Measure F)
    let mu := theorem1SampleLaw (d := d) (PX : Measure (Theorem1Design d)) sigma f0.1 n
    ENNReal.ofReal (Real.exp (-r)) ≤ (prior : Measure F) B →
    (deletionSets.card : ℝ) ≤ Real.exp logCount →
    mu {z : Theorem1Sample d n | ∃ J : Finset (Fin n), J ∈ deletionSets ∧
      I Jᶜ z ≤ ENNReal.ofReal (Real.exp (-gamma))} ≤ ENNReal.ofReal (Real.exp (-(c * r))) := by
  /- @proof-region region.target-node.session.98ef96c6135fb44a begin -/
  classical
  intro d PX sigma hsigma F hF f0 F0 hF0 hf0 prior n m hn hm lam eps hlam heps
  intro B r c logCount gamma deletionSets L I mu hmass hcount
  let ν : Measure F := (prior : Measure F).restrict B
  let E : Finset (Fin n) → Set (Theorem1Sample d n) := fun H =>
    {z | I H z ≤ ENNReal.ofReal (Real.exp (-gamma))}
  let K : Finset (Fin n) → Theorem1Sample d n → ℝ≥0∞ := fun H z =>
    ∫⁻ f, ENNReal.ofReal (Real.exp (L H z f - L H z f0)) ∂ν
  letI : BorelSpace (Theorem1Regression d) := ⟨rfl⟩
  have hL (H : Finset (Fin n)) : Continuous (Function.uncurry (L H)) := by
    dsimp [Function.uncurry, L]
    fun_prop
  have hL0 (H : Finset (Fin n)) : Continuous (fun z => L H z f0) := by
    exact (hL H).comp (by fun_prop : Continuous (fun z : Theorem1Sample d n => (z, f0)))
  have hjoint (H : Finset (Fin n)) (b : Bool) : Measurable (Function.uncurry
      (fun z f => ENNReal.ofReal (Real.exp
        (if b then L H z f - L H z f0 else L H z f0 - L H z f)))) := by
    have h0 : Continuous (fun p : Theorem1Sample d n × F => L H p.1 f0) :=
      (hL0 H).comp continuous_fst
    cases b
    · exact (h0.sub (hL H)).rexp.measurable.ennreal_ofReal
    · exact ((hL H).sub h0).rexp.measurable.ennreal_ofReal
  have hmK (H : Finset (Fin n)) : Measurable (K H) :=
    (hjoint H true).lintegral_prod_right
  have hball : MeasurableSet B := by
    have hEq : B = ⋂ x : Theorem1Design d, {f : F | |f.1 x - f0.1 x| ≤ eps} := by
      ext f
      simp [B]
    rw [hEq]
    apply IsClosed.measurableSet
    apply isClosed_iInter
    intro x
    apply isClosed_le
    · fun_prop
    · fun_prop
  have hν : ν Set.univ = (prior : Measure F) B := Measure.restrict_apply_univ B
  let P := theorem1ObservationLaw (PX : Measure (Theorem1Design d)) sigma f0.1
  let T : Theorem1Observation d → Theorem1Observation d :=
    fun z => (z.1, f0.1 z.1 + sigma * z.2)
  have hT : Measurable T := by dsimp [T]; fun_prop
  letI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map hT.aemeasurable
  let D : F → Theorem1Observation d → ℝ := fun f z =>
    (lam / (2 * sigma ^ 2)) * ((f.1 z.1 - z.2)^2 - (f0.1 z.1 - z.2)^2)
  let W : F → Theorem1Observation d → ℝ≥0∞ := fun f z => ENNReal.ofReal (Real.exp (D f z))
  have hD (f : F) : Continuous (D f) := by dsimp [D]; fun_prop
  have hW (f : F) : Measurable (W f) := (hD f).rexp.measurable.ennreal_ofReal
  have hc : 0 ≤ c := by
    have := hlam.1
    dsimp [c]
    positivity
  have hG (t : ℝ) : (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
      (Filter.Eventually.of_forall (fun y => Real.exp_nonneg (t * y)))]
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
    simpa [mgf] using congrArg ENNReal.ofReal h
  have hsingle (f : F) (hf : f ∈ B) :
      (∫⁻ z, W f z ∂P) ≤ ENNReal.ofReal (Real.exp (c * eps ^ 2)) := by
    change (∫⁻ z, W f z ∂( (PX : Measure (Theorem1Design d)).prod (gaussianReal 0 1)).map T) ≤ _
    rw [lintegral_map (hW f) hT]
    rw [lintegral_prod (fun z => W f (T z)) ((hW f).comp hT).aemeasurable]
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Real.exp (c * eps ^ 2))) ?_).trans_eq ?_
    · intro x
      let a : ℝ := f.1 x - f0.1 x
      let t : ℝ := -(lam * a / sigma)
      let b : ℝ := lam * a ^ 2 / (2 * sigma ^ 2)
      have hquad (y : ℝ) : D f (T (x, y)) = b + t * y := by
        dsimp [D, T, a, b, t]
        field_simp [hsigma.ne']
        <;> ring
      simp only [W, hquad, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg b)]
      rw [lintegral_const_mul _ (by fun_prop), hG, ← ENNReal.ofReal_mul (Real.exp_nonneg b),
        ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have ha : |a| ≤ eps := hf x
      have ha2 : a ^ 2 ≤ eps ^ 2 := by
        have h := abs_le.mp ha
        nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr (show -eps ≤ a from h.1))]
      have hb : b + t ^ 2 / 2 = c * a ^ 2 := by
        dsimp [b, t, c]
        field_simp [hsigma.ne']
        <;> ring
      rw [hb]
      exact mul_le_mul_of_nonneg_left ha2 hc
    · simp
  have hexpsum (H : Finset (Fin n)) (a : Fin n → ℝ) :
      ENNReal.ofReal (Real.exp (∑ i ∈ H, a i)) =
        ∏ i ∈ H, ENNReal.ofReal (Real.exp (a i)) := by
    induction H using Finset.induction_on with
    | empty => simp
    | @insert i H hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_nonneg _), ih]
  have hmoment (H : Finset (Fin n)) (f : F) (hf : f ∈ B) :
      (∫⁻ z, ENNReal.ofReal (Real.exp (L H z f - L H z f0)) ∂mu) ≤
        ENNReal.ofReal (Real.exp (c * r)) := by
    have hind : iIndepFun (fun (i : Fin n) (z : Theorem1Sample d n) => W f (z i)) mu :=
      iIndepFun_pi (μ := fun _ : Fin n => P) (fun _ => (hW f).aemeasurable)
    have hcoord (i : Fin n) :
        (∫⁻ z : Theorem1Sample d n, W f (z i) ∂mu) = ∫⁻ z, W f z ∂P := by
      rw [← lintegral_map (hW f) (measurable_pi_apply i)]
      change (∫⁻ z, W f z ∂Measure.map (Function.eval i) (Measure.pi (fun _ : Fin n => P))) = _
      rw [Measure.pi_map_eval]
      simp
    calc
      (∫⁻ z, ENNReal.ofReal (Real.exp (L H z f - L H z f0)) ∂mu) =
          ∫⁻ z : Theorem1Sample d n, ∏ i ∈ H, W f (z i) ∂mu := by
        apply lintegral_congr
        intro z
        have hd : L H z f - L H z f0 = ∑ i ∈ H, D f (z i) := by
          simp only [D, L, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
        rw [hd, hexpsum]
      _ = ∏ i ∈ H, ∫⁻ z : Theorem1Sample d n, W f (z i) ∂mu :=
        lintegral_prod_eq_prod_lintegral_of_indepFun H _ hind
          (fun i => (hW f).comp (measurable_pi_apply i))
      _ ≤ ∏ _i ∈ H, ENNReal.ofReal (Real.exp (c * eps ^ 2)) :=
        Finset.prod_le_prod' (fun i _ => (hcoord i).le.trans (hsingle f hf))
      _ = ENNReal.ofReal (Real.exp ((H.card : ℝ) * (c * eps ^ 2))) := by
        rw [← hexpsum H (fun _ => c * eps ^ 2)]
        simp
      _ ≤ ENNReal.ofReal (Real.exp (c * r)) := by
        have hh : (H.card : ℝ) ≤ n := by
          exact_mod_cast (show H.card ≤ n by simpa using Finset.card_le_univ H)
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        dsimp [r]
        calc
          (H.card : ℝ) * (c * eps ^ 2) ≤ (n : ℝ) * (c * eps ^ 2) :=
            mul_le_mul_of_nonneg_right hh (mul_nonneg hc (sq_nonneg eps))
          _ = c * ((n : ℝ) * eps ^ 2) := by ring
  have hKint (H : Finset (Fin n)) : (∫⁻ z, K H z ∂mu) ≤
      ENNReal.ofReal (Real.exp (c * r)) * ν Set.univ := by
    change (∫⁻ z, ∫⁻ f, ENNReal.ofReal (Real.exp (L H z f - L H z f0)) ∂ν ∂mu) ≤ _
    letI : IsProbabilityMeasure mu := by
      change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => P))
      infer_instance
    have hm : Measurable (Function.uncurry
        (fun z f => ENNReal.ofReal (Real.exp (L H z f - L H z f0)))) := hjoint H true
    rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const]
    exact lintegral_mono_ae ((ae_restrict_mem hball).mono fun f hf => hmoment H f hf)
  have hCauchy (H : Finset (Fin n)) (z : Theorem1Sample d n) :
      (ν Set.univ) ^ (2 : ℝ) ≤ I H z * K H z := by
    let s : F → ℝ := fun f => L H z f0 - L H z f
    let U : F → ℝ≥0∞ := fun f => ENNReal.ofReal (Real.exp (s f / 2))
    let V : F → ℝ≥0∞ := fun f => ENNReal.ofReal (Real.exp (-(s f / 2)))
    have hs : Continuous s := by
      have hz : Continuous (fun f : F => L H z f) :=
        (hL H).comp (by fun_prop : Continuous (fun f : F => (z, f)))
      exact continuous_const.sub hz
    have hU : Measurable U := by dsimp [U]; exact (hs.div_const 2).rexp.measurable.ennreal_ofReal
    have hV : Measurable V := by dsimp [V]; exact (hs.div_const 2).neg.rexp.measurable.ennreal_ofReal
    have hUV (f : F) : U f * V f = 1 := by
      dsimp [U, V]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel]
      simp
    have hU2 (f : F) : U f ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (L H z f0 - L H z f)) := by
      rw [ENNReal.rpow_two, pow_two]
      dsimp [U]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      dsimp [s]
      ring
    have hV2 (f : F) : V f ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (L H z f - L H z f0)) := by
      rw [ENNReal.rpow_two, pow_two]
      dsimp [V]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      dsimp [s]
      ring
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
      hU.aemeasurable hV.aemeasurable
    simp only [Pi.mul_apply, hUV, lintegral_const, one_mul, hU2, hV2] at h
    change ν Set.univ ≤ (I H z) ^ (1 / (2 : ℝ)) * (K H z) ^ (1 / (2 : ℝ)) at h
    have hp := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 2 by norm_num)
    have hroot (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = a := by
      rw [← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hroot, hroot] at hp
    exact hp
  have hfixed (H : Finset (Fin n)) :
      mu (E H) ≤ ENNReal.ofReal (Real.exp (-logCount - c * r)) := by
    let A : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-gamma))
    let Q : ℝ≥0∞ := ENNReal.ofReal (Real.exp (gamma - r))
    let C : ℝ≥0∞ := ν Set.univ
    have hC : ENNReal.ofReal (Real.exp (-r)) ≤ C := by simpa only [C, hν] using hmass
    have hC0 : C ≠ 0 := ne_of_gt ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hC)
    have hCt : C ≠ ⊤ := measure_ne_top ν _
    have hAQ : A * Q = ENNReal.ofReal (Real.exp (-r)) := by
      dsimp [A, Q]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    have hsub : E H ⊆ {z | Q * C ≤ K H z} := by
      intro z hz
      have hz' : I H z ≤ A := hz
      change Q * C ≤ K H z
      apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos (-gamma)))
        ENNReal.ofReal_ne_top).mp
      change A * (Q * C) ≤ A * K H z
      calc
        A * (Q * C) = ENNReal.ofReal (Real.exp (-r)) * C := by rw [← mul_assoc, hAQ]
        _ ≤ C * C := mul_le_mul_right' hC _
        _ ≤ I H z * K H z := by simpa only [ENNReal.rpow_two, pow_two, C] using hCauchy H z
        _ ≤ A * K H z := mul_le_mul_right' hz' _
    have hMark : (Q * C) * mu (E H) ≤ ENNReal.ofReal (Real.exp (c * r)) * C :=
      (mul_le_mul_left' (measure_mono hsub) _).trans
        ((mul_meas_ge_le_lintegral₀ (hmK H).aemeasurable (Q * C)).trans (hKint H))
    have hMark' : Q * mu (E H) ≤ ENNReal.ofReal (Real.exp (c * r)) :=
      (ENNReal.mul_le_mul_right hC0 hCt).mp (by simpa only [mul_right_comm Q C] using hMark)
    apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos (gamma - r)))
      ENNReal.ofReal_ne_top).mp
    change Q * mu (E H) ≤ Q * ENNReal.ofReal (Real.exp (-logCount - c * r))
    convert hMark' using 1
    dsimp [Q]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    dsimp [gamma]
    ring
  have hEvent : {z : Theorem1Sample d n | ∃ J : Finset (Fin n), J ∈ deletionSets ∧
      I Jᶜ z ≤ ENNReal.ofReal (Real.exp (-gamma))} = ⋃ J ∈ deletionSets, E Jᶜ := by
    ext z
    simp [E]
  rw [hEvent]
  calc
    mu (⋃ J ∈ deletionSets, E Jᶜ) ≤ ∑ J ∈ deletionSets, mu (E Jᶜ) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _J ∈ deletionSets, ENNReal.ofReal (Real.exp (-logCount - c * r)) :=
      Finset.sum_le_sum (fun J _ => hfixed Jᶜ)
    _ = ENNReal.ofReal (deletionSets.card : ℝ) *
        ENNReal.ofReal (Real.exp (-logCount - c * r)) := by simp
    _ ≤ ENNReal.ofReal (Real.exp logCount) *
        ENNReal.ofReal (Real.exp (-logCount - c * r)) :=
      mul_le_mul_right' (ENNReal.ofReal_le_ofReal hcount) _
    _ = ENNReal.ofReal (Real.exp (-(c * r))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
  /- @proof-region region.target-node.session.98ef96c6135fb44a end -/

end

end Statlib.Imported
