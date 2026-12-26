import Lean
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Vocabulary
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Base
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.ExternalNodes.Node_d7613c4983579c33b2c2

namespace PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem rio_sgd_moment_step_b186fbdd : ∀ {d : ℕ} (hd : 0 < d)
    (p : ℝ) (hp : 2 ≤ p)
    (Pi : Measure ℝ) [IsProbabilityMeasure Pi]
    (H : SGDState d × ℝ → SGDState d) (hH : Measurable H)
    (a : SGDState d)
    (hAtRef : MemLp (fun v : ℝ => H (a, v)) (ENNReal.ofReal p) Pi)
    (hZero : (∫ v, H (a, v) ∂Pi) = 0)
    (L mu : ℝ) (hL : 0 < L) (hmu : 0 < mu)
    (hLip : ∀ y y' : SGDState d,
      MemLp (fun v : ℝ => H (y, v) - H (y', v)) (ENNReal.ofReal p) Pi ∧
        sgdMomentNorm p Pi (fun v : ℝ => H (y, v) - H (y', v)) ≤ L * ‖y - y'‖)
    (hStrong :
      let m : SGDState d → SGDState d := fun y => ∫ v, H (y, v) ∂Pi
      ∀ y y' : SGDState d,
        mu * ‖y - y'‖ ^ (2 : ℕ) ≤ Inner.inner ℝ (m y - m y') (y - y'))
    (nu : Measure (SGDState d)) [IsProbabilityMeasure nu]
    (hNu : Integrable (fun y : SGDState d => ‖y - a‖ ^ p) nu)
    (gamma : ℝ) (hGamma : 0 < gamma),
    let err : SGDState d × ℝ → SGDState d := fun z => z.1 - gamma • H z - a
    let D := (sgdMomentNorm p nu (fun y : SGDState d => y - a)) ^ (2 : ℕ)
    let sigma := sgdMomentNorm p Pi (fun v : ℝ => H (a, v))
    MemLp err (ENNReal.ofReal p) (nu.prod Pi) ∧
      (sgdMomentNorm p (nu.prod Pi) err) ^ (2 : ℕ) ≤
        (1 - 2 * mu * gamma + (6 * p - 5) * gamma ^ (2 : ℕ) * L ^ (2 : ℕ)) * D +
          3 * (p - 1) * gamma ^ (2 : ℕ) * sigma ^ (2 : ℕ) := by
  /- @proof-region region.target-node.session.6f15f801b5a27c9d begin -/
  intro d hd p hp Pi _ H hH a hAtRef hZero L mu hL hmu hLip hStrong nu _ hNu gamma hGamma
  dsimp only
  have hp0 : 0 < p := by linarith
  have hpE : (ENNReal.ofReal p) ≠ 0 := by positivity
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have norm_nonneg' {X : Type} [MeasurableSpace X] (Q : Measure X)
      (f : X → SGDState d) : 0 ≤ sgdMomentNorm p Q f := by
    unfold sgdMomentNorm
    exact Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
  have norm_eq {X : Type} [MeasurableSpace X] {Q : Measure X}
      {f : X → SGDState d} (hf : MemLp f (ENNReal.ofReal p) Q) :
      eLpNorm f (ENNReal.ofReal p) Q = ENNReal.ofReal (sgdMomentNorm p Q f) := by
    simpa only [ENNReal.toReal_ofReal hp0.le, one_div, sgdMomentNorm] using
      hf.eLpNorm_eq_integral_rpow_norm hpE ENNReal.ofReal_ne_top
  let m : SGDState d → SGDState d := fun y => ∫ v, H (y, v) ∂Pi
  have hm0 : m a = 0 := hZero
  have hSlices (y : SGDState d) : MemLp (fun v => H (y, v)) (ENNReal.ofReal p) Pi := by
    have h := (hLip y a).1.add hAtRef
    have hf : (fun v => H (y, v) - H (a, v)) + (fun v => H (a, v)) =
        (fun v => H (y, v)) := by
      funext v
      change H (y, v) - H (a, v) + H (a, v) = H (y, v)
      exact sub_add_cancel _ _
    rwa [hf] at h
  have hmLip (y y' : SGDState d) : ‖m y - m y'‖ ≤ L * ‖y - y'‖ := by
    let f : ℝ → SGDState d := fun v => H (y, v) - H (y', v)
    have hf : MemLp f (ENNReal.ofReal p) Pi := (hLip y y').1
    have h1 : MemLp f 1 Pi := hf.mono_exponent hp1
    have he := eLpNorm_le_eLpNorm_of_exponent_le hp1 hf.aestronglyMeasurable
    rw [norm_eq hf] at he
    have he1 : eLpNorm f 1 Pi = ENNReal.ofReal (∫ v, ‖f v‖ ∂Pi) := by
      simpa using h1.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top
    rw [he1, ENNReal.ofReal_le_ofReal_iff (norm_nonneg' Pi f)] at he
    calc
      ‖m y - m y'‖ = ‖∫ v, f v ∂Pi‖ := by
        change ‖m y - m y'‖ = ‖∫ v, H (y, v) - H (y', v) ∂Pi‖
        rw [integral_sub ((hSlices y).integrable hp1) ((hSlices y').integrable hp1)]
      _ ≤ ∫ v, ‖f v‖ ∂Pi := norm_integral_le_integral_norm f
      _ ≤ sgdMomentNorm p Pi f := he
      _ ≤ _ := (hLip y y').2
  have hmCont : Continuous m := by
    let K : NNReal := ⟨L, hL.le⟩
    have hK : LipschitzWith K m := LipschitzWith.of_dist_le_mul (by
      intro y y'
      simpa only [dist_eq_norm] using hmLip y y')
    exact hK.continuous
  have hmBound (y : SGDState d) : ‖m y‖ ≤ L * ‖y - a‖ := by
    simpa only [hm0, sub_zero] using hmLip y a
  let P := nu.prod Pi
  let A : SGDState d × ℝ → SGDState d := fun z => z.1 - a
  let M : SGDState d × ℝ → SGDState d := fun z => m z.1
  let U : SGDState d × ℝ → SGDState d := fun z => A z - gamma • M z
  let C : ℝ := 1 - 2 * mu * gamma + gamma ^ 2 * L ^ 2
  have hDrift (y : SGDState d) : ‖y - a - gamma • m y‖ ^ 2 ≤ C * ‖y - a‖ ^ 2 := by
    have hs : mu * ‖y - a‖ ^ 2 ≤ inner ℝ (m y) (y - a) := by
      have hs' : mu * ‖y - a‖ ^ 2 ≤ inner ℝ (m y - m a) (y - a) := hStrong y a
      simpa only [hm0, sub_zero] using hs'
    have hs2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg (y - a)))).2 (hmBound y)
    rw [norm_sub_sq_real, real_inner_comm (gamma • m y) (y - a), real_inner_smul_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos hGamma]
    have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * gamma by positivity)
    have h2 := mul_le_mul_of_nonneg_left hs2 (sq_nonneg gamma)
    dsimp [C]
    nlinarith only [h1, h2]
  have hC : 0 ≤ C := by
    let e : SGDState d := (WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ)))
    have he : e ≠ 0 := by
      intro heq
      have h := congrArg (fun x : SGDState d => x ⟨0, hd⟩) heq
      change (1 : ℝ) = 0 at h
      norm_num at h
    have h := hDrift (a + e)
    rw [add_sub_cancel_left] at h
    exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h) (by positivity)
  have norm_scale {X : Type} [MeasurableSpace X] {Q : Measure X}
      {f : X → SGDState d} (hf : MemLp f (ENNReal.ofReal p) Q) (c : ℝ) (hc : 0 ≤ c) :
      sgdMomentNorm p Q (c • f) = c * sgdMomentNorm p Q f := by
    have h := eLpNorm_const_smul c f (ENNReal.ofReal p) Q
    rw [norm_eq (hf.const_smul c), norm_eq hf, Real.enorm_eq_ofReal hc, ← ENNReal.ofReal_mul hc] at h
    have h' := congrArg ENNReal.toReal h
    simpa only [ENNReal.toReal_ofReal (norm_nonneg' _ _),
      ENNReal.toReal_ofReal (mul_nonneg hc (norm_nonneg' _ _))] using h'
  have norm_dom {X : Type} [MeasurableSpace X] {Q : Measure X}
      {f g : X → SGDState d} (hg : MemLp g (ENNReal.ofReal p) Q)
      (hf : AEStronglyMeasurable f Q) (hfg : ∀ᵐ x ∂Q, ‖f x‖ ≤ ‖g x‖) :
      MemLp f (ENNReal.ofReal p) Q ∧ sgdMomentNorm p Q f ≤ sgdMomentNorm p Q g := by
    have hf' := hg.of_le hf hfg
    have h : eLpNorm f (ENNReal.ofReal p) Q ≤ eLpNorm g (ENNReal.ofReal p) Q := eLpNorm_mono_ae hfg
    rw [norm_eq hf', norm_eq hg, ENNReal.ofReal_le_ofReal_iff (norm_nonneg' _ _)] at h
    exact ⟨hf', h⟩
  have hA0 : MemLp (fun y : SGDState d => y - a) (ENNReal.ofReal p) nu := by
    have hh : Continuous (fun y : SGDState d => y - a) := continuous_id.sub continuous_const
    apply (integrable_norm_rpow_iff hh.measurable.aestronglyMeasurable hpE ENNReal.ofReal_ne_top).1
    rwa [ENNReal.toReal_ofReal hp0.le]
  have norm_comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      {Q : Measure X} {R : Measure Y} {f : Y → SGDState d} {g : X → Y}
      (hf : MemLp f (ENNReal.ofReal p) R) (hg : MeasurePreserving g Q R) :
      sgdMomentNorm p Q (f ∘ g) = sgdMomentNorm p R f := by
    have he : eLpNorm (f ∘ g) (ENNReal.ofReal p) Q = eLpNorm f (ENNReal.ofReal p) R :=
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hg
    rw [norm_eq (hf.comp_measurePreserving hg), norm_eq hf] at he
    simpa only [ENNReal.toReal_ofReal (norm_nonneg' _ _)] using congrArg ENNReal.toReal he
  have hA : MemLp A (ENNReal.ofReal p) P := hA0.comp_measurePreserving measurePreserving_fst
  have hnA : sgdMomentNorm p P A = sgdMomentNorm p nu (fun y => y - a) :=
    norm_comp hA0 measurePreserving_fst
  have hM' : MemLp M (ENNReal.ofReal p) P ∧ sgdMomentNorm p P M ≤
      sgdMomentNorm p P (L • A) := by
    apply norm_dom (hA.const_smul L) (hmCont.measurable.comp measurable_fst).aestronglyMeasurable
    filter_upwards with z
    change ‖m z.1‖ ≤ ‖L • (z.1 - a)‖
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hL] using hmBound z.1
  have hnM : sgdMomentNorm p P M ≤ L * sgdMomentNorm p P A := by
    simpa only [norm_scale hA L hL.le] using hM'.2
  have hU' : MemLp U (ENNReal.ofReal p) P ∧ sgdMomentNorm p P U ≤
      sgdMomentNorm p P (Real.sqrt C • A) := by
    have hu : Continuous U := (continuous_fst.sub continuous_const).sub
      ((hmCont.comp continuous_fst).const_smul gamma)
    apply norm_dom (hA.const_smul (Real.sqrt C)) hu.measurable.aestronglyMeasurable
    filter_upwards with z
    change ‖z.1 - a - gamma • m z.1‖ ≤ ‖Real.sqrt C • (z.1 - a)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg C)]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt hC]
    exact hDrift z.1
  have hnU : sgdMomentNorm p P U ^ 2 ≤ C * sgdMomentNorm p P A ^ 2 := by
    have h := hU'.2
    rw [norm_scale hA _ (Real.sqrt_nonneg C)] at h
    have hs := (sq_le_sq₀ (norm_nonneg' P U)
      (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg' P A))).2 h
    rwa [mul_pow, Real.sq_sqrt hC] at hs
  let B : SGDState d × ℝ → SGDState d := fun z => H z - H (a, z.2)
  let J : SGDState d × ℝ → SGDState d := fun z => H (a, z.2)
  have hJ : MemLp J (ENNReal.ofReal p) P := hAtRef.comp_measurePreserving measurePreserving_snd
  have hnJ : sgdMomentNorm p P J = sgdMomentNorm p Pi (fun v => H (a, v)) :=
    norm_comp hAtRef measurePreserving_snd
  have hBmeas : Measurable B := hH.sub (hH.comp (measurable_const.prodMk measurable_snd))
  let K : SGDState d × ℝ → ℝ := fun z => ‖B z‖ ^ p
  have hKnon (z : SGDState d × ℝ) : 0 ≤ K z := Real.rpow_nonneg (norm_nonneg _) _
  have hKs (y : SGDState d) : Integrable (fun v => K (y, v)) Pi := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      ((hLip y a).1.integrable_norm_rpow hpE ENNReal.ofReal_ne_top)
  have hpCancel (t : ℝ) (ht : 0 ≤ t) : (t ^ (1 / p : ℝ)) ^ p = t := by
    rw [← Real.rpow_mul ht, show (1 / p : ℝ) * p = 1 by field_simp, Real.rpow_one]
  have hKbound (y : SGDState d) : (∫ v, K (y, v) ∂Pi) ≤ L ^ p * ‖y - a‖ ^ p := by
    have h := Real.rpow_le_rpow (norm_nonneg' Pi (fun v => B (y, v))) (hLip y a).2 hp0.le
    change ((∫ v, K (y, v) ∂Pi) ^ (1 / p : ℝ)) ^ p ≤ (L * ‖y - a‖) ^ p at h
    rw [hpCancel _ (integral_nonneg fun v => hKnon (y, v)), Real.mul_rpow hL.le (norm_nonneg _)] at h
    exact h
  have hKmeas : Measurable K := by
    unfold K
    fun_prop
  have hKinner : Integrable (fun y => ∫ v, ‖K (y, v)‖ ∂Pi) nu := by
    have hEq (y : SGDState d) : (∫ v, ‖K (y, v)‖ ∂Pi) = ∫ v, K (y, v) ∂Pi := by
      congr 1
      funext v
      exact Real.norm_of_nonneg (hKnon (y, v))
    simp only [hEq]
    have hs : StronglyMeasurable (fun y => ∫ v, K (y, v) ∂Pi) :=
      StronglyMeasurable.integral_prod_right (f := fun y v => K (y, v)) hKmeas.stronglyMeasurable
    apply (hNu.const_mul (L ^ p)).mono hs.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg fun v => hKnon (y, v)),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact hKbound y
  have hKint : Integrable K P :=
    (integrable_prod_iff hKmeas.aestronglyMeasurable).2 ⟨Eventually.of_forall hKs, hKinner⟩
  have hB : MemLp B (ENNReal.ofReal p) P := by
    apply (integrable_norm_rpow_iff hBmeas.aestronglyMeasurable hpE ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal hp0.le] using hKint
  have hnB : sgdMomentNorm p P B ≤ L * sgdMomentNorm p P A := by
    rw [hnA]
    have hb : (∫ z, K z ∂P) ≤ L ^ p * ∫ y, ‖y - a‖ ^ p ∂nu := by
      rw [integral_prod K hKint, ← integral_const_mul]
      exact integral_mono_of_nonneg (Eventually.of_forall fun y => integral_nonneg fun v => hKnon (y, v))
        (hNu.const_mul (L ^ p)) (Eventually.of_forall hKbound)
    unfold sgdMomentNorm
    change (∫ z, K z ∂P) ^ (1 / p : ℝ) ≤ _
    calc
      _ ≤ (L ^ p * ∫ y, ‖y - a‖ ^ p ∂nu) ^ (1 / p : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg hKnon) hb (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hL.le _) (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul hL.le, show p * (1 / p : ℝ) = 1 by field_simp, Real.rpow_one]
  have norm_add {f g : SGDState d × ℝ → SGDState d}
      (hf : MemLp f (ENNReal.ofReal p) P) (hg : MemLp g (ENNReal.ofReal p) P) :
      sgdMomentNorm p P (f + g) ≤ sgdMomentNorm p P f + sgdMomentNorm p P g := by
    have he := eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable hp1
    rw [norm_eq (hf.add hg), norm_eq hf, norm_eq hg,
      ← ENNReal.ofReal_add (norm_nonneg' _ _) (norm_nonneg' _ _),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (norm_nonneg' _ _) (norm_nonneg' _ _))] at he
    exact he
  let N : SGDState d × ℝ → SGDState d := H - M
  let V : SGDState d × ℝ → SGDState d := (-gamma) • N
  have hHsum : H = B + J := by
    funext z
    change H z = H z - H (a, z.2) + H (a, z.2)
    abel
  have hHlp : MemLp H (ENNReal.ofReal p) P := hHsum ▸ hB.add hJ
  have hN : MemLp N (ENNReal.ofReal p) P := hHlp.sub hM'.1
  have hV : MemLp V (ENNReal.ofReal p) P := hN.const_smul (-gamma)
  have hNsum : N = (B + J) + (-1 : ℝ) • M := by
    funext z
    change H z - M z = (H z - H (a, z.2) + H (a, z.2)) + (-1 : ℝ) • M z
    rw [neg_one_smul]
    abel
  have hnNegM : sgdMomentNorm p P ((-1 : ℝ) • M) = sgdMomentNorm p P M := by
    have h : eLpNorm ((-1 : ℝ) • M) (ENNReal.ofReal p) P = eLpNorm M (ENNReal.ofReal p) P := by
      rw [eLpNorm_const_smul]
      simp
    rw [norm_eq (hM'.1.const_smul (-1 : ℝ)), norm_eq hM'.1] at h
    simpa only [ENNReal.toReal_ofReal (norm_nonneg' _ _)] using congrArg ENNReal.toReal h
  have hnN : sgdMomentNorm p P N ^ 2 ≤
      6 * L ^ 2 * sgdMomentNorm p P A ^ 2 + 3 * sgdMomentNorm p P J ^ 2 := by
    have h1 := norm_add hB hJ
    have h2 := norm_add (hB.add hJ) (hM'.1.const_smul (-1 : ℝ))
    rw [← hNsum, hnNegM] at h2
    have h3 : sgdMomentNorm p P N ≤
        L * sgdMomentNorm p P A + sgdMomentNorm p P J + L * sgdMomentNorm p P A := by
      linarith only [h1, h2, hnB, hnM]
    have h4 := (sq_le_sq₀ (norm_nonneg' P N)
      (add_nonneg (add_nonneg (mul_nonneg hL.le (norm_nonneg' P A)) (norm_nonneg' P J))
        (mul_nonneg hL.le (norm_nonneg' P A)))).2 h3
    exact h4.trans (by nlinarith only [sq_nonneg (L * sgdMomentNorm p P A - sgdMomentNorm p P J)])
  have hnV : sgdMomentNorm p P V ^ 2 ≤ gamma ^ 2 *
      (6 * L ^ 2 * sgdMomentNorm p P A ^ 2 + 3 * sgdMomentNorm p P J ^ 2) := by
    have h : eLpNorm V (ENNReal.ofReal p) P =
        ENNReal.ofReal (gamma * sgdMomentNorm p P N) := by
      change eLpNorm ((-gamma) • N) (ENNReal.ofReal p) P = _
      rw [eLpNorm_const_smul, norm_eq hN, ENNReal.ofReal_mul hGamma.le]
      have he : ‖-gamma‖ₑ = ENNReal.ofReal gamma := by
        rw [← Real.enorm_eq_ofReal hGamma.le]
        simp
      rw [he]
    rw [norm_eq hV] at h
    have he : sgdMomentNorm p P V = gamma * sgdMomentNorm p P N := by
      simpa only [ENNReal.toReal_ofReal (norm_nonneg' _ _),
        ENNReal.toReal_ofReal (mul_nonneg hGamma.le (norm_nonneg' _ _))] using congrArg ENNReal.toReal h
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_left hnN (sq_nonneg gamma)
  have hfst : Measurable (Prod.fst : SGDState d × ℝ → SGDState d) := measurable_fst
  let G : MeasurableSpace (SGDState d × ℝ) := MeasurableSpace.comap Prod.fst inferInstance
  have hGF : G ≤ (Prod.instMeasurableSpace : MeasurableSpace (SGDState d × ℝ)) :=
    measurable_iff_comap_le.1 hfst
  have hUG : @Measurable (SGDState d × ℝ) (SGDState d) G _ U := by
    have hf : @Measurable (SGDState d × ℝ) (SGDState d) G _ Prod.fst :=
      measurable_iff_comap_le.mpr le_rfl
    have hu : Continuous (fun y : SGDState d => y - a - gamma • m y) :=
      (continuous_id.sub continuous_const).sub (hmCont.const_smul gamma)
    exact hu.measurable.comp hf
  have hVs (y : SGDState d) : (∫ v, V (y, v) ∂Pi) = 0 := by
    change (∫ v, (-gamma) • (H (y, v) - m y) ∂Pi) = 0
    rw [integral_smul, integral_sub ((hSlices y).integrable hp1) (integrable_const (m y)),
      integral_const, probReal_univ, one_smul]
    change (-gamma) • (m y - m y) = 0
    simp
  have hSet (s : Set (SGDState d × ℝ)) (hs : @MeasurableSet _ G s) :
      (∫ z in s, V z ∂P) = 0 := by
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    have ht' := hfst ht
    have hi := (hV.integrable hp1).indicator ht'
    rw [← integral_indicator ht', integral_prod _ hi]
    have hz (y : SGDState d) : (∫ v, (Prod.fst ⁻¹' t).indicator V (y, v) ∂Pi) = 0 := by
      by_cases hy : y ∈ t
      · simpa [Set.indicator, hy] using hVs y
      · simp [Set.indicator, hy]
    simp only [hz, integral_zero]
  have hVG : P[V | G] =ᵐ[P] (0 : SGDState d × ℝ → SGDState d) := by
    letI : IsFiniteMeasure (P.trim hGF) := isFiniteMeasure_trim (μ := P) hGF
    have hz := integrable_zero (SGDState d × ℝ) (SGDState d) P
    apply (ae_eq_condExp_of_forall_setIntegral_eq hGF (hV.integrable hp1)
      (g := (0 : SGDState d × ℝ → SGDState d))
      (fun _ _ _ => hz.integrableOn) (fun s hs _ => by rw [hSet s hs]; simp)
      (StronglyMeasurable.aestronglyMeasurable
        (@stronglyMeasurable_const (SGDState d × ℝ) (SGDState d) G _ 0))).symm
  have hRio := ext_rio_s_inequality_rio_2009_euclidean_martingale_d7613c49
    P G hGF d hd p hp U V hU'.1 hV hUG hVG
  have hErr : U + V = fun z : SGDState d × ℝ => z.1 - gamma • H z - a := by
    funext z
    change z.1 - a - gamma • M z + (-gamma) • (H z - M z) = z.1 - gamma • H z - a
    rw [neg_smul, smul_sub]
    abel
  constructor
  · rw [← hErr]
    exact hU'.1.add hV
  · rw [← hErr]
    have hbound := add_le_add hnU (mul_le_mul_of_nonneg_left hnV (show 0 ≤ p - 1 by linarith))
    apply hRio.trans
    convert hbound using 1
    rw [hnA, hnJ]
    dsimp only [C]
    ring
  /- @proof-region region.target-node.session.6f15f801b5a27c9d end -/

end Statlib.Imported

