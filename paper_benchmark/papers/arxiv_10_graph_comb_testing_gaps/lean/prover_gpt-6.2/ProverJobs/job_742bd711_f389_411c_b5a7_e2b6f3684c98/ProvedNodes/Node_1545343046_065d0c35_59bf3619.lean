import Lean
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Vocabulary
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Base

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Statlib.StatFoundation.RandomVariable.Gaussian.Hermite

namespace PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1545343046_065d0c35 : ∀ (m : ℕ) {C : Type*} [Fintype C] (support : C → Set (CliqueEdge m))
    (nu : PMF C) (mu : ℝ) (hmu : 0 < mu),
    let Q := cliqueNull m
    let P : Measure (CliqueObs m) :=
      ∑ s : C, nu s • Measure.pi (fun e : CliqueEdge m =>
        gaussianReal (@ite ℝ (e ∈ support s) (Classical.propDecidable _) mu 0) 1)
    ∀ (_hAC : P ≪ Q),
      let L : CliqueObs m → ℝ := fun y => (P.rnDeriv Q y).toReal
      let overlap : C → C → ℝ := fun s t => ((support s ∩ support t).ncard : ℝ)
      let overlapMean : (ℝ → ℝ) → ℝ := fun f =>
        ∑ s : C, ∑ t : C, (nu s).toReal * (nu t).toReal * f (overlap s t)
      ((∫⁻ y, ENNReal.ofReal (L y ^ (2 : ℕ)) ∂Q) =
        ENNReal.ofReal (overlapMean (fun r => Real.exp (mu ^ (2 : ℕ) * r)))) ∧
      (∀ D : ℕ,
        let IsProjection : (CliqueObs m → ℝ) → Prop := fun g =>
          MemLp L 2 Q ∧ MemLp g 2 Q ∧
          (∃ p : MvPolynomial (CliqueEdge m) ℝ, p.totalDegree ≤ D ∧
            g =ᵐ[Q] (fun y => MvPolynomial.eval y p)) ∧
          (∀ p : MvPolynomial (CliqueEdge m) ℝ, p.totalDegree ≤ D →
            MemLp (fun y : CliqueObs m => MvPolynomial.eval y p) 2 Q →
            (∫ y, (L y - g y) * MvPolynomial.eval y p ∂Q) = 0)
        (∃ g : CliqueObs m → ℝ, IsProjection g) ∧
        (∀ g : CliqueObs m → ℝ, IsProjection g →
          (∫⁻ y, ENNReal.ofReal (g y ^ (2 : ℕ)) ∂Q) =
            ENNReal.ofReal (overlapMean (fun r =>
              1 + ∑ d ∈ Finset.Icc 1 D, mu ^ (2 * d) * r ^ d / (Nat.factorial d : ℝ))))) := by
  /- @proof-region region.external.73c18941338ea12d233116dd9b1c4db9 begin -/
  classical
  intro m C _ support nu mu hmu Q P hAC L overlap overlapMean
  let a : C → CliqueEdge m → ℝ := fun s e => if e ∈ support s then mu else 0
  let r : ℝ → ℝ → ℝ := fun b x => Real.exp (b * x - b ^ 2 / 2)
  let R : C → CliqueObs m → ℝ := fun s y => ∏ e, r (a s e) (y e)
  let F : CliqueObs m → ℝ := fun y => ∑ s : C, (nu s).toReal * R s y
  have hrpos (b x : ℝ) : 0 < r b x := Real.exp_pos _
  have hRnonneg (s : C) (y : CliqueObs m) : 0 ≤ R s y := by
    exact Finset.prod_nonneg fun e _ => (hrpos _ _).le
  have hFnonneg (y : CliqueObs m) : 0 ≤ F y := by
    exact Finset.sum_nonneg fun s _ => mul_nonneg ENNReal.toReal_nonneg (hRnonneg s y)
  have hrcont (b : ℝ) : Continuous (r b) := by
    dsimp [r]
    fun_prop
  have hRcont (s : C) : Continuous (R s) := by
    dsimp only [R]
    exact continuous_finset_prod _ fun e _ => (hrcont (a s e)).comp (continuous_apply e)
  have hFcont : Continuous F := by
    dsimp only [F]
    exact continuous_finset_sum _ fun s _ => continuous_const.mul (hRcont s)
  have hr_mul (b c x : ℝ) : r b x * r c x = Real.exp (b * c) * r (b + c) x := by
    simp only [r, ← Real.exp_add]
    congr 1
    ring
  have hoverlap (s t : C) : (∑ e, a s e * a t e) = mu ^ 2 * overlap s t := by
    let u := (Finset.univ : Finset (CliqueEdge m)).filter (fun e => e ∈ support s ∩ support t)
    have hu : (↑u : Set (CliqueEdge m)) = support s ∩ support t := by
      ext e
      simp [u]
    have hc : (support s ∩ support t).ncard = u.card := by
      rw [← hu]
      simp
    change _ = mu ^ 2 * ((support s ∩ support t).ncard : ℝ)
    rw [hc]
    calc
      (∑ e, a s e * a t e) = ∑ e ∈ u, mu ^ 2 := by
        dsimp only [u]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        by_cases hs : e ∈ support s <;> by_cases ht : e ∈ support t <;>
          simp [a, hs, ht, pow_two]
      _ = mu ^ 2 * ↑u.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hshift (b : ℝ) : gaussianReal b 1 =
      (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (r b x)) := by
    rw [gaussianReal_of_var_ne_zero b one_ne_zero,
      gaussianReal_of_var_ne_zero 0 one_ne_zero,
      ← withDensity_mul _ (measurable_gaussianPDF 0 1) (hrcont b).measurable.ennreal_ofReal]
    congr 1
    ext x
    simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def, r, NNReal.coe_one,
      mul_one, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [mul_assoc, ← Real.exp_add]
    congr 3
    ring
  have hprod (f : CliqueEdge m → ℝ → ℝ≥0∞) (hf : ∀ e, Measurable (f e)) :
      (∫⁻ y, ∏ e, f e (y e) ∂Q) = ∏ e, ∫⁻ x, f e x ∂(gaussianReal 0 1) := by
    have hi : iIndepFun (fun e (y : CliqueObs m) => f e (y e)) Q := by
      change iIndepFun _ (Measure.pi (fun _ : CliqueEdge m => gaussianReal 0 1))
      exact iIndepFun_pi (fun e => (hf e).aemeasurable)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi
      (fun e => (hf e).comp (measurable_pi_apply e))]
    apply Finset.prod_congr rfl
    intro e _
    exact (measurePreserving_eval (fun _ : CliqueEdge m => gaussianReal 0 1) e).lintegral_comp (hf e)
  have hofprod (u : Finset (CliqueEdge m)) (f : CliqueEdge m → ℝ)
      (hf : ∀ e ∈ u, 0 ≤ f e) :
      ENNReal.ofReal (∏ e ∈ u, f e) = ∏ e ∈ u, ENNReal.ofReal (f e) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert e u he ih =>
      have he' : 0 ≤ f e := hf e (Finset.mem_insert_self _ _)
      have hu : ∀ j ∈ u, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert he, Finset.prod_insert he, ENNReal.ofReal_mul he', ih hu]
  have hofsum (u : Finset C) (f : C → ℝ) (hf : ∀ s ∈ u, 0 ≤ f s) :
      ENNReal.ofReal (∑ s ∈ u, f s) = ∑ s ∈ u, ENNReal.ofReal (f s) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert s u hs ih =>
      have hs' : 0 ≤ f s := hf s (Finset.mem_insert_self _ _)
      have hu : ∀ t ∈ u, 0 ≤ f t := fun t ht => hf t (Finset.mem_insert_of_mem ht)
      rw [Finset.sum_insert hs, Finset.sum_insert hs,
        ENNReal.ofReal_add hs' (Finset.sum_nonneg hu), ih hu]
  have hRmeasure (s : C) : Measure.pi (fun e => gaussianReal (a s e) 1) =
      Q.withDensity (fun y => ENNReal.ofReal (R s y)) := by
    apply Measure.pi_eq
    intro B hB
    rw [withDensity_apply _ (MeasurableSet.univ_pi hB), ← lintegral_indicator (MeasurableSet.univ_pi hB)]
    let f : CliqueEdge m → ℝ → ℝ≥0∞ := fun e =>
      (B e).indicator (fun x => ENNReal.ofReal (r (a s e) x))
    have hf (e : CliqueEdge m) : Measurable (f e) :=
      ((hrcont (a s e)).measurable.ennreal_ofReal).indicator (hB e)
    have heq (y : CliqueObs m) : (Set.univ.pi B).indicator (fun z => ENNReal.ofReal (R s z)) y =
        ∏ e, f e (y e) := by
      by_cases hy : y ∈ Set.univ.pi B
      · rw [Set.indicator_of_mem hy]
        unfold R
        rw [hofprod _ _ (fun e _ => (hrpos _ _).le)]
        apply Finset.prod_congr rfl
        intro e _
        change _ = (B e).indicator (fun x => ENNReal.ofReal (r (a s e) x)) (y e)
        rw [Set.indicator_of_mem (hy e (Set.mem_univ e))]
      · rw [Set.indicator_of_notMem hy]
        have hb : ∃ e, y e ∉ B e := by
          simpa [Set.mem_pi] using hy
        obtain ⟨e, he⟩ := hb
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ e)
        exact Set.indicator_of_notMem he (fun x => ENNReal.ofReal (r (a s e) x))
    simp_rw [heq]
    rw [hprod f hf]
    apply Finset.prod_congr rfl
    intro e _
    rw [hshift (a s e), withDensity_apply _ (hB e)]
    exact lintegral_indicator (hB e) _
  have hPmeasure : P = Q.withDensity (fun y => ENNReal.ofReal (F y)) := by
    ext B hB
    change (∑ s : C, nu s • Measure.pi (fun e => gaussianReal (a s e) 1)) B = _
    rw [Measure.finset_sum_apply, withDensity_apply _ hB]
    have hpoint (y : CliqueObs m) : ENNReal.ofReal (F y) =
        ∑ s : C, nu s * ENNReal.ofReal (R s y) := by
      unfold F
      rw [hofsum _ _ (fun s _ => mul_nonneg ENNReal.toReal_nonneg (hRnonneg s y))]
      apply Finset.sum_congr rfl
      intro s _
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (nu.apply_ne_top s)]
    simp_rw [hpoint]
    rw [lintegral_finset_sum _ (fun s _ => measurable_const.mul (hRcont s).measurable.ennreal_ofReal)]
    apply Finset.sum_congr rfl
    intro s _
    rw [Measure.smul_apply, hRmeasure s, withDensity_apply _ hB,
      lintegral_const_mul _ (hRcont s).measurable.ennreal_ofReal]
    rfl
  have hLF : L =ᵐ[Q] F := by
    letI : IsProbabilityMeasure Q := by
      change IsProbabilityMeasure (Measure.pi (fun _ : CliqueEdge m => gaussianReal 0 1))
      infer_instance
    have h := Q.rnDeriv_withDensity hFcont.measurable.ennreal_ofReal
    rw [← hPmeasure] at h
    filter_upwards [h] with y hy
    change ((P.rnDeriv Q) y).toReal = F y
    rw [hy, ENNReal.toReal_ofReal (hFnonneg y)]
  have hrnorm (b : ℝ) : (∫⁻ x, ENNReal.ofReal (r b x) ∂(gaussianReal 0 1)) = 1 := by
    have h := withDensity_apply (μ := gaussianReal 0 1)
      (fun x => ENNReal.ofReal (r b x)) MeasurableSet.univ
    rw [← hshift b, Measure.restrict_univ] at h
    simpa using h.symm
  have hRR (s t : C) : (∫⁻ y, ENNReal.ofReal (R s y * R t y) ∂Q) =
      ENNReal.ofReal (Real.exp (mu ^ 2 * overlap s t)) := by
    have hp (y : CliqueObs m) : ENNReal.ofReal (R s y * R t y) =
        ENNReal.ofReal (Real.exp (mu ^ 2 * overlap s t)) *
          ∏ e, ENNReal.ofReal (r (a s e + a t e) (y e)) := by
      unfold R
      rw [← Finset.prod_mul_distrib]
      simp_rw [hr_mul]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, hoverlap,
        ENNReal.ofReal_mul (Real.exp_nonneg _), hofprod _ _ (fun e _ => (hrpos _ _).le)]
    simp_rw [hp]
    rw [lintegral_const_mul, hprod _ (fun e => (hrcont (a s e + a t e)).measurable.ennreal_ofReal)]
    · simp [hrnorm]
    · have hc : Continuous (fun y : CliqueObs m => ∏ e, r (a s e + a t e) (y e)) :=
        continuous_finset_prod _ fun e _ => (hrcont _).comp (continuous_apply e)
      have heq (y : CliqueObs m) : ENNReal.ofReal (∏ e, r (a s e + a t e) (y e)) =
          ∏ e, ENNReal.ofReal (r (a s e + a t e) (y e)) :=
        hofprod _ _ (fun e _ => (hrpos _ _).le)
      simpa only [heq] using hc.measurable.ennreal_ofReal
  have hfull : (∫⁻ y, ENNReal.ofReal (L y ^ 2) ∂Q) =
      ENNReal.ofReal (overlapMean (fun z => Real.exp (mu ^ 2 * z))) := by
    have hf (y : CliqueObs m) : F y ^ 2 =
        ∑ s : C, ∑ t : C, (nu s).toReal * (nu t).toReal * (R s y * R t y) := by
      unfold F
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    have hn (s t : C) (y : CliqueObs m) :
        0 ≤ (nu s).toReal * (nu t).toReal * (R s y * R t y) :=
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (mul_nonneg (hRnonneg s y) (hRnonneg t y))
    let K : C → C → CliqueObs m → ℝ≥0∞ := fun s t y =>
      ENNReal.ofReal ((nu s).toReal * (nu t).toReal * (R s y * R t y))
    have hK (s t : C) : Measurable (K s t) :=
      (continuous_const.mul ((hRcont s).mul (hRcont t))).measurable.ennreal_ofReal
    have hk (y : CliqueObs m) : ENNReal.ofReal (F y ^ 2) = ∑ s : C, ∑ t : C, K s t y := by
      rw [hf, hofsum _ _ (fun s _ => Finset.sum_nonneg (fun t _ => hn s t y))]
      apply Finset.sum_congr rfl
      intro s _
      exact hofsum _ _ (fun t _ => hn s t y)
    calc
      (∫⁻ y, ENNReal.ofReal (L y ^ 2) ∂Q) = ∫⁻ y, ENNReal.ofReal (F y ^ 2) ∂Q :=
        lintegral_congr_ae (hLF.mono fun y hy => congrArg (fun x : ℝ => ENNReal.ofReal (x ^ 2)) hy)
      _ = ∑ s : C, ∑ t : C, ∫⁻ y, K s t y ∂Q := by
        simp_rw [hk]
        rw [lintegral_finset_sum _ (fun s _ => Finset.measurable_sum _ (fun t _ => hK s t))]
        apply Finset.sum_congr rfl
        intro s _
        exact lintegral_finset_sum _ (fun t _ => hK s t)
      _ = _ := by
        unfold overlapMean
        rw [hofsum _ _ (fun s _ => Finset.sum_nonneg (fun t _ => by positivity))]
        apply Finset.sum_congr rfl
        intro s _
        rw [hofsum _ _ (fun t _ => by positivity)]
        apply Finset.sum_congr rfl
        intro t _
        have hw : 0 ≤ (nu s).toReal * (nu t).toReal := by positivity
        simp only [K, ENNReal.ofReal_mul hw]
        rw [lintegral_const_mul _ ((hRcont s).mul (hRcont t)).measurable.ennreal_ofReal, hRR]
  have hLmem : MemLp L 2 Q := by
    have hFmem : MemLp F 2 Q := by
      rw [memLp_two_iff_integrable_sq hFcont.aestronglyMeasurable]
      refine ⟨(hFcont.pow 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => sq_nonneg (F y))]
      rw [← lintegral_congr_ae (hLF.mono fun y hy =>
        congrArg (fun x : ℝ => ENNReal.ofReal (x ^ 2)) hy), hfull]
      exact ENNReal.ofReal_lt_top
    exact hFmem.ae_eq hLF.symm
  refine ⟨hfull, ?_⟩
  intro D
  let IsProjection : (CliqueObs m → ℝ) → Prop := fun g =>
    MemLp L 2 Q ∧ MemLp g 2 Q ∧
    (∃ p : MvPolynomial (CliqueEdge m) ℝ, p.totalDegree ≤ D ∧
      g =ᵐ[Q] (fun y => MvPolynomial.eval y p)) ∧
    (∀ p : MvPolynomial (CliqueEdge m) ℝ, p.totalDegree ≤ D →
      MemLp (fun y : CliqueObs m => MvPolynomial.eval y p) 2 Q →
      (∫ y, (L y - g y) * MvPolynomial.eval y p ∂Q) = 0)
  change (∃ g, IsProjection g) ∧ _
  let H : ℕ → ℝ → ℝ := Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval
  have hH0 (x : ℝ) : H 0 x = 1 := by
    simp [H, Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval, Polynomial.hermite_zero]
  have hH1 (x : ℝ) : H 1 x = x := by
    simp [H, Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval, Polynomial.hermite_one]
  have hHrec (n : ℕ) (x : ℝ) : H (n + 1) x = x * H n x - (n : ℝ) * H (n - 1) x := by
    cases n with
    | zero => simp [hH0, hH1]
    | succ n =>
      change (Polynomial.aeval x) (Polynomial.hermite (n + 1 + 1)) = _
      rw [Polynomial.hermite_succ (n + 1),
        Statlib.StatFoundation.RandomVariable.Gaussian.hermite_derivative n]
      simp [H, Statlib.StatFoundation.RandomVariable.Gaussian.hermite_eval]
  have hHcont (n : ℕ) : Continuous (H n) :=
    continuous_iff_continuousAt.mpr fun x =>
      (Statlib.StatFoundation.RandomVariable.Gaussian.hasDerivAt_hermite_eval n x).continuousAt
  have hHorth (j k : ℕ) : (∫ x, H j x * H k x ∂(gaussianReal 0 1)) =
      if j = k then (k.factorial : ℝ) else 0 :=
    Statlib.StatFoundation.RandomVariable.Gaussian.integral_hermite_eval_mul_eq j k
  have hHmem (n : ℕ) : MemLp (H n) 2 (gaussianReal 0 1) := by
    have h := Statlib.StatFoundation.RandomVariable.Gaussian.memLp_hermite_eval_mul n 0
    change MemLp (fun x => H n x * H 0 x) 2 (gaussianReal 0 1) at h
    simpa only [hH0, mul_one] using h
  let HP : ℕ → Polynomial ℝ := fun n => (Polynomial.hermite n).map (Int.castRingHom ℝ)
  have hPev (n : ℕ) (x : ℝ) : (HP n).eval x = H n x := by
    exact Polynomial.eval_map (Int.castRingHom ℝ) x
  have hPmem (p : Polynomial ℝ) : MemLp (fun x => p.eval x) 2 (gaussianReal 0 1) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
    | monomial n c =>
      simpa only [Polynomial.eval_monomial] using
        (Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal
          (μ₀ := 0) (v := 1) n 2 (by norm_num)).const_mul c
  have hPint (p : Polynomial ℝ) : Integrable (fun x => p.eval x) (gaussianReal 0 1) :=
    (hPmem p).integrable (by norm_num)
  let J : Polynomial ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p => ∫ x, p.eval x ∂(gaussianReal 0 1)
      map_add' := fun p q => by
        simp only [Polynomial.eval_add]
        exact integral_add (hPint p) (hPint q)
      map_smul' := fun c p => by
        simp [Polynomial.eval_smul, smul_eq_mul, integral_const_mul] }
  have hJH (n : ℕ) : J (HP n) = if n = 0 then 1 else 0 := by
    change (∫ x, (HP n).eval x ∂(gaussianReal 0 1)) = _
    simpa only [hPev, hH0, mul_one, Nat.factorial_zero, Nat.cast_one] using hHorth n 0
  have hHP0 : HP 0 = 1 := by simp [HP, Polynomial.hermite_zero]
  have hHPdeg (n : ℕ) : (HP n).natDegree = n := by
    exact (Polynomial.natDegree_map_eq_of_injective (by
      intro i j hij
      change (i : ℝ) = (j : ℝ) at hij
      exact_mod_cast hij) _).trans Polynomial.natDegree_hermite
  have hHPmon (n : ℕ) : (HP n).Monic := (Polynomial.hermite_monic n).map _
  have hHPderiv (n : ℕ) : (HP (n + 1)).derivative = (n + 1 : ℕ) • HP n := by
    unfold HP
    rw [Polynomial.derivative_map,
      Statlib.StatFoundation.RandomVariable.Gaussian.hermite_derivative, Polynomial.map_mul,
      Polynomial.map_natCast, nsmul_eq_mul]
  have hHPspan (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ n) :
      p ∈ Submodule.span ℝ (HP '' {j : ℕ | j ≤ n}) := by
    induction n generalizing p with
    | zero =>
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hp)
      have h0 : HP 0 ∈ Submodule.span ℝ (HP '' {j : ℕ | j ≤ 0}) :=
        Submodule.subset_span ⟨0, by simp, rfl⟩
      simpa [hHP0, Algebra.smul_def] using
        (Submodule.span ℝ (HP '' {j : ℕ | j ≤ 0})).smul_mem c h0
    | succ n ih =>
      let V := Submodule.span ℝ (HP '' {j : ℕ | j ≤ n + 1})
      have hmono : Submodule.span ℝ (HP '' {j : ℕ | j ≤ n}) ≤ V := by
        apply Submodule.span_mono
        rintro _ ⟨j, hj, rfl⟩
        exact ⟨j, Nat.le.step hj, rfl⟩
      by_cases hl : p.natDegree ≤ n
      · exact hmono (ih p hl)
      have hd : p.natDegree = n + 1 := by omega
      let q := p - p.leadingCoeff • HP (n + 1)
      have hqdeg : q.natDegree ≤ n + 1 := by
        have hdeg : (p.leadingCoeff • HP (n + 1)).natDegree ≤ n + 1 := by
          by_cases hc : p.leadingCoeff = 0
          · simp [hc]
          simpa [Algebra.smul_def, Polynomial.natDegree_C_mul hc, hHPdeg]
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le hp hdeg)
      have hqcoeff : q.coeff (n + 1) = 0 := by
        have hc : (HP (n + 1)).coeff (n + 1) = 1 := by
          simpa only [hHPdeg] using
            (Polynomial.coeff_natDegree (p := HP (n + 1))).trans (hHPmon _).leadingCoeff
        have hp' : p.coeff (n + 1) = p.leadingCoeff := by
          simpa only [hd] using (Polynomial.coeff_natDegree (p := p))
        simp [q, hp', hc]
      have hqsmall : q.natDegree ≤ n := by
        by_contra! h
        have hh : q.natDegree = n + 1 := by omega
        have hqzero : q = 0 := by
          rw [← hh, Polynomial.coeff_natDegree] at hqcoeff
          simpa using hqcoeff
        simp [hqzero] at hh
      have htail : q ∈ V := hmono (ih q hqsmall)
      have hhead : HP (n + 1) ∈ V := Submodule.subset_span ⟨n + 1, by simp, rfl⟩
      have hadd := V.add_mem htail (V.smul_mem p.leadingCoeff hhead)
      simpa [q] using hadd
  have hstein (p : Polynomial ℝ) : J (Polynomial.X * p) = J p.derivative := by
    have hp : p ∈ Submodule.span ℝ (Set.range HP) :=
      Submodule.span_mono (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩) (hHPspan _ p le_rfl)
    induction hp using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨n, rfl⟩ := hq
      have hx : J (Polynomial.X * HP n) = if 1 = n then (n.factorial : ℝ) else 0 := by
        change (∫ x, (Polynomial.X * HP n).eval x ∂(gaussianReal 0 1)) = _
        simpa only [Polynomial.eval_mul, Polynomial.eval_X, hPev, hH1] using hHorth 1 n
      rw [hx]
      cases n with
      | zero => simp [hHP0]
      | succ n =>
        rw [hHPderiv, map_nsmul, hJH]
        cases n <;> simp
    | zero => simp
    | add x y _ _ hx hy => simpa only [mul_add, Polynomial.derivative_add, map_add, hx, hy]
    | smul c x _ hx =>
      rw [mul_smul_comm, Polynomial.derivative_smul, map_smul, map_smul, hx]
  have hHshift (b : ℝ) (n : ℕ) : (∫ x, H n x ∂(gaussianReal b 1)) = b ^ n := by
    let T : Polynomial ℝ → Polynomial ℝ := fun p => p.comp (Polynomial.X + Polynomial.C b)
    have hTeval (p : Polynomial ℝ) (x : ℝ) : (T p).eval x = p.eval (x + b) := by
      simp [T, Polynomial.eval_comp]
    have hTderiv (p : Polynomial ℝ) : (T p).derivative = T p.derivative := by
      simp [T, Polynomial.derivative_comp]
    have hTm (n : ℕ) : J (T (HP n)) = b ^ n := by
      induction n with
      | zero => simpa [T, hHP0] using hJH 0
      | succ n ih =>
        have hp : T (HP (n + 1)) = Polynomial.X * T (HP n) - (T (HP n)).derivative + b • T (HP n) := by
          have hrec : HP (n + 1) = Polynomial.X * HP n - (HP n).derivative := by
            unfold HP
            rw [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul,
              Polynomial.map_X, Polynomial.derivative_map]
          apply Polynomial.funext
          intro x
          simp only [hTeval, hrec, hTderiv, Polynomial.eval_mul, Polynomial.eval_X,
            Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul]
          ring
        rw [hp, map_add, map_sub, hstein, sub_self, zero_add, map_smul, ih, pow_succ]
        exact mul_comm _ _
    have hm : Measure.map (fun x : ℝ => x + b) (gaussianReal 0 1) = gaussianReal b 1 := by
      simpa only [zero_add] using (gaussianReal_map_add_const (μ := 0) (v := 1) b)
    have hmeas : Measurable (fun x : ℝ => x + b) := (continuous_id.add continuous_const).measurable
    rw [← hm, integral_map hmeas.aemeasurable (hHcont n).aestronglyMeasurable]
    change (∫ x, H n (x + b) ∂(gaussianReal 0 1)) = _
    simpa only [J, LinearMap.coe_mk, AddHom.coe_mk, hTeval, hPev] using hTm n
  let W : (CliqueEdge m → ℕ) → CliqueObs m → ℝ := fun k y => ∏ e, H (k e) (y e)
  let fac : (CliqueEdge m → ℕ) → ℝ := fun k => ∏ e, ((k e).factorial : ℝ)
  let moment : C → (CliqueEdge m → ℕ) → ℝ := fun s k => ∏ e, (a s e) ^ k e
  have hfac (k : CliqueEdge m → ℕ) : 0 < fac k := by
    exact Finset.prod_pos fun e _ => by positivity
  have hWcont (k : CliqueEdge m → ℕ) : Continuous (W k) :=
    continuous_finset_prod _ fun e _ => (hHcont (k e)).comp (continuous_apply e)
  have hprodR (b : CliqueEdge m → ℝ) (f : CliqueEdge m → ℝ → ℝ)
      (hf : ∀ e, Measurable (f e)) :
      (∫ y : CliqueObs m, ∏ e, f e (y e) ∂(Measure.pi fun e => gaussianReal (b e) 1)) =
        ∏ e, ∫ x, f e x ∂(gaussianReal (b e) 1) := by
    let M := Measure.pi (fun e => gaussianReal (b e) 1)
    have hi : iIndepFun (fun e (y : CliqueObs m) => f e (y e)) M :=
      iIndepFun_pi (fun e => (hf e).aemeasurable)
    change (∫ y : CliqueObs m, ∏ e, f e (y e) ∂M) = _
    calc
      _ = ∏ e, ∫ y : CliqueObs m, f e (y e) ∂M := by
        simpa only [Finset.prod_apply] using hi.integral_prod_eq_prod_integral
          (fun e => ((hf e).comp (measurable_pi_apply e)).aestronglyMeasurable)
      _ = _ := by
        apply Finset.prod_congr rfl
        intro e _
        have h := measurePreserving_eval (fun j => gaussianReal (b j) 1) e
        have hm : Measure.map (Function.eval e) M = gaussianReal (b e) 1 := h.map_eq
        rw [← hm, integral_map h.measurable.aemeasurable (hf e).aestronglyMeasurable]
  have hWorth (j k : CliqueEdge m → ℕ) : (∫ y, W j y * W k y ∂Q) =
      if j = k then fac k else 0 := by
    change (∫ y, W j y * W k y ∂(Measure.pi fun _ : CliqueEdge m => gaussianReal 0 1)) = _
    unfold W
    simp_rw [← Finset.prod_mul_distrib]
    rw [hprodR (fun _ => 0) (fun e x => H (j e) x * H (k e) x)
      (fun e => ((hHcont (j e)).mul (hHcont (k e))).measurable)]
    simp_rw [hHorth]
    by_cases h : j = k
    · subst j
      simp [fac]
    · rw [if_neg h]
      have he : ∃ e, j e ≠ k e := by
        by_contra! hn
        exact h (funext hn)
      obtain ⟨e, he⟩ := he
      exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)
  have hRW (s : C) (k : CliqueEdge m → ℕ) : (∫ y, R s y * W k y ∂Q) = moment s k := by
    have hmeas : Measurable (fun y => (R s y).toNNReal) := (hRcont s).measurable.real_toNNReal
    have heq (y : CliqueObs m) : ENNReal.ofReal (R s y) = ↑((R s y).toNNReal) := by
      rfl
    have h := hRmeasure s
    simp_rw [heq] at h
    have hi := integral_withDensity_eq_integral_smul (μ := Q) hmeas (W k)
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (hRnonneg s _), smul_eq_mul] at hi
    rw [← hi, ← h]
    unfold W moment
    rw [hprodR (a s) (fun e => H (k e)) (fun e => (hHcont (k e)).measurable)]
    simp_rw [hHshift]
  have hWmem (k : CliqueEdge m → ℕ) : MemLp (W k) 2 Q := by
    rw [memLp_two_iff_integrable_sq (hWcont k).aestronglyMeasurable]
    refine ⟨((hWcont k).pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => sq_nonneg (W k y))]
    have hpoint (y : CliqueObs m) : ENNReal.ofReal (W k y ^ 2) =
        ∏ e, ENNReal.ofReal (H (k e) (y e) ^ 2) := by
      unfold W
      rw [← Finset.prod_pow]
      exact hofprod _ _ (fun e _ => sq_nonneg _)
    simp_rw [hpoint]
    rw [hprod _ (fun e => ((hHcont (k e)).pow 2).measurable.ennreal_ofReal)]
    apply lt_top_iff_ne_top.mpr
    apply ENNReal.prod_ne_top
    intro e _
    exact ne_of_lt ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg (H (k e) x))).mp
      (hHmem (k e)).integrable_sq.hasFiniteIntegral)
  have hRmem (s : C) : MemLp (R s) 2 Q := by
    rw [memLp_two_iff_integrable_sq (hRcont s).aestronglyMeasurable]
    refine ⟨((hRcont s).pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => sq_nonneg (R s y))]
    simpa only [pow_two, hRR] using (ENNReal.ofReal_lt_top :
      ENNReal.ofReal (Real.exp (mu ^ 2 * overlap s s)) < ⊤)
  let B : (CliqueEdge m → ℕ) → MvPolynomial (CliqueEdge m) ℝ := fun k =>
    ∏ e, (Polynomial.aeval (MvPolynomial.X e)) (HP (k e))
  let deg : (CliqueEdge m → ℕ) → ℕ := fun k => ∑ e, k e
  let A : Finset (CliqueEdge m → ℕ) := (Finset.range (D + 1)).biUnion
    (fun d => (Finset.univ : Finset (CliqueEdge m)).piAntidiag d)
  have hA (k : CliqueEdge m → ℕ) : k ∈ A ↔ deg k ≤ D := by
    simp [A, deg, Finset.mem_piAntidiag, Nat.lt_succ_iff]
  have hBeval (k : CliqueEdge m → ℕ) (y : CliqueObs m) : MvPolynomial.eval y (B k) = W k y := by
    unfold B W
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro e _
    change MvPolynomial.aeval y ((Polynomial.aeval (MvPolynomial.X e)) (HP (k e))) = _
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    exact hPev (k e) (y e)
  have hBdeg (k : CliqueEdge m → ℕ) : (B k).totalDegree ≤ deg k := by
    apply (MvPolynomial.totalDegree_finset_prod _ _).trans
    apply Finset.sum_le_sum
    intro e _
    rw [Polynomial.aeval_eq_sum_range, hHPdeg]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    have h := MvPolynomial.totalDegree_mul (MvPolynomial.C ((HP (k e)).coeff j))
      ((MvPolynomial.X e : MvPolynomial (CliqueEdge m) ℝ) ^ j)
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq] at ⊢
    refine h.trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using (Finset.mem_range.mp hj))
  let coeff : (CliqueEdge m → ℕ) → ℝ := fun k => ∑ s : C, (nu s).toReal * moment s k
  have hLW (k : CliqueEdge m → ℕ) : (∫ y, L y * W k y ∂Q) = coeff k := by
    calc
      _ = ∫ y, F y * W k y ∂Q := integral_congr_ae
        (hLF.mono fun y hy => congrArg (fun x => x * W k y) hy)
      _ = _ := by
        have he (y : CliqueObs m) : F y * W k y =
            ∑ s : C, (nu s).toReal * (R s y * W k y) := by
          simp only [F, Finset.sum_mul, mul_assoc]
        simp_rw [he]
        rw [integral_finset_sum _ (f := fun s y => (nu s).toReal * (R s y * W k y)) (fun s _ =>
          ((hRmem s).integrable_mul (hWmem k)).const_mul (nu s).toReal)]
        unfold coeff
        simp_rw [integral_const_mul, hRW]
  let G : CliqueObs m → ℝ := fun y => ∑ k ∈ A, (coeff k / fac k) * W k y
  let GP : MvPolynomial (CliqueEdge m) ℝ := ∑ k ∈ A, MvPolynomial.C (coeff k / fac k) * B k
  have hGmem : MemLp G 2 Q :=
    memLp_finset_sum _ (fun k _ => (hWmem k).const_mul _)
  have hGdeg : GP.totalDegree ≤ D := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro k hk
    have hd := MvPolynomial.totalDegree_mul (MvPolynomial.C (coeff k / fac k)) (B k)
    rw [MvPolynomial.totalDegree_C, zero_add] at hd
    exact hd.trans ((hBdeg k).trans ((hA k).mp hk))
  have hGeval (y : CliqueObs m) : MvPolynomial.eval y GP = G y := by
    simp [GP, G, hBeval]
  have hGW (k : CliqueEdge m → ℕ) (hk : k ∈ A) :
      (∫ y, G y * W k y ∂Q) = coeff k := by
    have he (y : CliqueObs m) : G y * W k y =
        ∑ j ∈ A, (coeff j / fac j) * (W j y * W k y) := by
      simp only [G, Finset.sum_mul, mul_assoc]
    simp_rw [he]
    rw [integral_finset_sum _ (f := fun j y => (coeff j / fac j) * (W j y * W k y)) (fun j _ =>
      ((hWmem j).integrable_mul (hWmem k)).const_mul (coeff j / fac j))]
    simp_rw [integral_const_mul, hWorth]
    rw [Finset.sum_eq_single_of_mem k hk (fun j _ hj => by simp [hj]), if_pos rfl]
    exact div_mul_cancel₀ _ (hfac k).ne'
  let V : Submodule ℝ (CliqueObs m → ℝ) := Submodule.span ℝ (W '' (↑A : Set (CliqueEdge m → ℕ)))
  have hpower (n : ℕ) : ∃ c : Fin (n + 1) → ℝ, ∀ x : ℝ,
      x ^ n = ∑ j : Fin (n + 1), c j * H j x := by
    have hp := hHPspan n ((Polynomial.X : Polynomial ℝ) ^ n) (by simp [Polynomial.natDegree_X_pow])
    have he : HP '' {j : ℕ | j ≤ n} = Set.range (fun j : Fin (n + 1) => HP j) := by
      ext p
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j, Nat.le_of_lt_succ j.isLt, rfl⟩
    rw [he] at hp
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
    refine ⟨c, fun x => ?_⟩
    have h := congrArg (Polynomial.eval x) hc.symm
    change Polynomial.eval x ((Polynomial.X : Polynomial ℝ) ^ n) =
      Polynomial.eval x (∑ j : Fin (n + 1), c j • HP j) at h
    simpa [Polynomial.eval_finset_sum, Polynomial.eval_smul, hPev, smul_eq_mul] using h
  have hmonSpan (v : CliqueEdge m → ℕ) (hv : deg v ≤ D) :
      (fun y : CliqueObs m => ∏ e, (y e) ^ v e) ∈ V := by
    choose c hc using hpower
    have he : (fun y : CliqueObs m => ∏ e, (y e) ^ v e) =
        ∑ j : (e : CliqueEdge m) → Fin (v e + 1),
          (∏ e, c (v e) (j e)) • W (fun e => (j e : ℕ)) := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hc]
      rw [Fintype.prod_sum]
      simp only [W, Finset.prod_mul_distrib]
    rw [he]
    apply V.sum_mem
    intro j _
    apply V.smul_mem
    apply Submodule.subset_span
    refine ⟨fun e => (j e : ℕ), (hA _).mpr ?_, rfl⟩
    exact (Finset.sum_le_sum (fun e _ => Nat.le_of_lt_succ (j e).isLt)).trans hv
  have hspan (p : MvPolynomial (CliqueEdge m) ℝ) (hp : p.totalDegree ≤ D) :
      (fun y : CliqueObs m => MvPolynomial.eval y p) ∈ V := by
    have hsum : (fun y : CliqueObs m => MvPolynomial.eval y p) =
        ∑ v ∈ p.support, MvPolynomial.coeff v p • (fun y : CliqueObs m => ∏ e, y e ^ v e) := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [MvPolynomial.as_sum p]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun e => pow_zero (y e))]
    rw [hsum]
    apply V.sum_mem
    intro v hv
    apply V.smul_mem
    apply hmonSpan
    have hd := MvPolynomial.le_totalDegree hv
    rw [Finsupp.sum_fintype v (fun (_ : CliqueEdge m) (j : ℕ) => j) (fun _ => rfl)] at hd
    exact hd.trans hp
  have hVorth (f : CliqueObs m → ℝ) (hf : f ∈ V) :
      MemLp f 2 Q ∧ (∫ y, (L y - G y) * f y ∂Q) = 0 := by
    have hLG := hLmem.sub hGmem
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, hk, rfl⟩ := hf
      refine ⟨hWmem k, ?_⟩
      simp only [sub_mul]
      have hLi : Integrable (fun y => L y * W k y) Q := hLmem.integrable_mul (hWmem k)
      have hGi : Integrable (fun y => G y * W k y) Q := hGmem.integrable_mul (hWmem k)
      rw [integral_sub hLi hGi, hLW, hGW k hk, sub_self]
    | zero => simp
    | add f g _ _ hf hg =>
      refine ⟨hf.1.add hg.1, ?_⟩
      simp only [Pi.add_apply, mul_add]
      have hi (u : CliqueObs m → ℝ) (hu : MemLp u 2 Q) :
          Integrable (fun y => (L y - G y) * u y) Q := hLG.integrable_mul hu
      rw [integral_add (hi f hf.1) (hi g hg.1), hf.2, hg.2, add_zero]
    | smul c f _ hf =>
      refine ⟨hf.1.const_mul c, ?_⟩
      have he (y : CliqueObs m) : (L y - G y) * (c • f) y = c * ((L y - G y) * f y) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [he, integral_const_mul, hf.2, mul_zero]
  have hGproj : IsProjection G := by
    refine ⟨hLmem, hGmem, ⟨GP, hGdeg, Eventually.of_forall fun y => (hGeval y).symm⟩, ?_⟩
    intro p hp _
    exact (hVorth _ (hspan p hp)).2
  have hGsq : (∫ y, G y ^ 2 ∂Q) = ∑ k ∈ A, coeff k ^ 2 / fac k := by
    have he (y : CliqueObs m) : G y ^ 2 =
        ∑ k ∈ A, (coeff k / fac k) * (G y * W k y) := by
      calc
        G y ^ 2 = (∑ k ∈ A, (coeff k / fac k) * W k y) * G y := pow_two _
        _ = _ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
    simp_rw [he]
    rw [integral_finset_sum A (f := fun k y => (coeff k / fac k) * (G y * W k y))
      (fun k _ => (hGmem.integrable_mul (hWmem k)).const_mul _)]
    simp_rw [integral_const_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hGW k hk]
    ring
  have hGunique (g : CliqueObs m → ℝ) (hg : IsProjection g) : g =ᵐ[Q] G := by
    obtain ⟨_, hgm, ⟨p, hp, hgp⟩, hgo⟩ := hg
    let p' := p - GP
    have hp' : p'.totalDegree ≤ D := (MvPolynomial.totalDegree_sub _ _).trans (max_le hp hGdeg)
    have he : (g - G) =ᵐ[Q] (fun y => MvPolynomial.eval y p') := by
      filter_upwards [hgp] with y hy
      simpa only [p', map_sub, hGeval, Pi.sub_apply, hy]
    have hpmem := (hgm.sub hGmem).ae_eq he
    have h1 := hgo p' hp' hpmem
    have h2 := hGproj.2.2.2 p' hp' hpmem
    have hi (f : CliqueObs m → ℝ) (hf : MemLp f 2 Q) :
        Integrable (fun y => (L y - f y) * MvPolynomial.eval y p') Q :=
      (hLmem.sub hf).integrable_mul hpmem
    have hz : (∫ y, (g y - G y) ^ 2 ∂Q) = 0 := by
      calc
        _ = ∫ y, ((L y - G y) * MvPolynomial.eval y p') -
            ((L y - g y) * MvPolynomial.eval y p') ∂Q := by
          apply integral_congr_ae
          filter_upwards [he] with y hy
          change g y - G y = MvPolynomial.eval y p' at hy
          rw [← hy]
          ring
        _ = 0 := by rw [integral_sub (hi G hGmem) (hi g hgm), h2, h1, sub_zero]
    have hz' := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun y => sq_nonneg (g y - G y)) (hgm.sub hGmem).integrable_sq).mp hz
    filter_upwards [hz'] with y hy
    change (g y - G y) ^ 2 = 0 at hy
    exact sub_eq_zero.mp (pow_eq_zero hy)
  refine ⟨⟨G, hGproj⟩, ?_⟩
  intro g hg
  calc
    (∫⁻ y, ENNReal.ofReal (g y ^ 2) ∂Q) = ∫⁻ y, ENNReal.ofReal (G y ^ 2) ∂Q :=
      lintegral_congr_ae ((hGunique g hg).mono fun y hy => congrArg (fun x : ℝ => ENNReal.ofReal (x ^ 2)) hy)
    _ = ENNReal.ofReal (∑ k ∈ A, coeff k ^ 2 / fac k) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hGmem.integrable_sq
        (Eventually.of_forall fun y => sq_nonneg (G y)), hGsq]
    _ = _ := by
      congr 1
      have hmulti (s t : C) (d : ℕ) :
          (∑ k ∈ (Finset.univ : Finset (CliqueEdge m)).piAntidiag d,
            moment s k * moment t k / fac k) =
            (mu ^ 2 * overlap s t) ^ d / (d.factorial : ℝ) := by
        rw [← hoverlap s t, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k hk
        have hd : (∑ e, k e) = d := (Finset.mem_piAntidiag.mp hk).1
        have hnat := Nat.multinomial_spec (Finset.univ : Finset (CliqueEdge m)) k
        rw [hd] at hnat
        have hspec : fac k * (Nat.multinomial (Finset.univ : Finset (CliqueEdge m)) k : ℝ) =
            (d.factorial : ℝ) := by
          unfold fac
          exact_mod_cast hnat
        have hn : (d.factorial : ℝ) ≠ 0 := by positivity
        have he : moment s k * moment t k = ∏ e, (a s e * a t e) ^ k e := by
          simp only [moment, mul_pow, Finset.prod_mul_distrib]
        rw [he]
        field_simp [(hfac k).ne', hn]
        rw [← hspec]
        ring
      have hpair (s t : C) : (∑ k ∈ A, moment s k * moment t k / fac k) =
          1 + ∑ d ∈ Finset.Icc 1 D, mu ^ (2 * d) * (overlap s t) ^ d / (d.factorial : ℝ) := by
        have hdisj : (↑(Finset.range (D + 1)) : Set ℕ).PairwiseDisjoint
            (fun d => (Finset.univ : Finset (CliqueEdge m)).piAntidiag d) := by
          intro i _ j _ hij
          apply Finset.disjoint_left.mpr
          intro k hi hj
          exact hij ((Finset.mem_piAntidiag.mp hi).1.symm.trans (Finset.mem_piAntidiag.mp hj).1)
        unfold A
        rw [Finset.sum_biUnion hdisj]
        simp_rw [hmulti, mul_pow, ← pow_mul]
        have hr : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
          ext d
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hr, Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 D)]
        simp
      have hce (k : CliqueEdge m → ℕ) : coeff k ^ 2 / fac k =
          ∑ s : C, ∑ t : C, (nu s).toReal * (nu t).toReal *
            (moment s k * moment t k / fac k) := by
        unfold coeff
        rw [pow_two, Finset.sum_mul, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro t _
        ring
      simp_rw [hce]
      rw [Finset.sum_comm]
      unfold overlapMean
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.mul_sum, hpair s t]
  /- @proof-region region.external.73c18941338ea12d233116dd9b1c4db9 end -/

end

end Statlib.Imported

