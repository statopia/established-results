import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_243228173_e4735142_da3e4bd0
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_3409693198_327fd5d7_f8fb4e60

namespace PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem gaussian_derivative_kernels_9bc0cd2a : ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (r : ℕ) (_hr : 0 < r) (G : Ω → g2Space r) (_hG : Measurable G)
        (_hLaw : Measure.map (fun (ω : Ω) (i : Fin r) => G ω i) P =
          Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r)
        (sigma : ℝ) (_hSigma : 0 < sigma) (a Z u : g2Space r) (_hu : ‖u‖ = 1)
        (W : g2Space r → ℝ) (_hW : ContDiff ℝ 3 W)
        (_hBound : ∃ B : ℝ, ∀ (k : ℕ), k ≤ 3 → ∀ x : g2Space r,
          ‖iteratedFDeriv ℝ k W x‖ ≤ B),
        let H2 : g2Space r → Matrix (Fin r) (Fin r) ℝ := fun g =>
          Matrix.vecMulVec (fun i => g i) (fun i => g i) - 1
        let H3 : g2Space r → Matrix (Fin r) (Fin r) ℝ := fun g =>
          g2Dot u g • H2 g - Matrix.vecMulVec (fun i => u i) (fun i => g i) -
            Matrix.vecMulVec (fun i => g i) (fun i => u i)
        let q : Matrix (Fin r) (Fin r) ℝ → ℝ := fun H =>
          dotProduct (fun i => Z i) (H.mulVec (fun i => Z i))
        let x : Ω → g2Space r := fun ω => a + sigma • G ω
        (∫ ω, g2Directional Z (g2Directional Z W) (x ω) ∂P) =
          (sigma ^ (2 : ℕ))⁻¹ * (∫ ω, W (x ω) * q (H2 (G ω)) ∂P) ∧
        (∫ ω, g2Directional Z (g2Directional Z (g2Directional u W)) (x ω) ∂P) =
          (sigma ^ (3 : ℕ))⁻¹ * (∫ ω, W (x ω) * q (H3 (G ω)) ∂P) ∧
        (∫ ω, Statlib.HighDim.Vocabulary.nuclearNorm (H2 (G ω)) ∂P) ≤ 2 * (r : ℝ) ∧
        (∫ ω, Statlib.HighDim.Vocabulary.nuclearNorm (H3 (G ω)) ∂P) ≤ K * (r : ℝ) := by
  /- @proof-region region.target-node.session.8ffff98e63201f5a begin -/
  refine ⟨6, by norm_num, ?_⟩
  intro Ω mΩ P hP r hr G hG hLaw sigma hSigma a Z u hu W hW hBound
  dsimp only
  have hdot : ∀ v w : g2Space r, g2Dot v w = g2Dot w v := by
    intro v w
    unfold g2Dot
    exact Finset.sum_congr rfl (fun i _ => mul_comm (v i) (w i))
  have hq2 (g : g2Space r) :
      dotProduct (fun i => Z i)
        ((Matrix.vecMulVec (fun i => g i) (fun i => g i) - 1).mulVec (fun i => Z i)) =
      g2Dot Z g ^ 2 - g2Dot Z Z := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.vecMulVec_mulVec, dotProduct_smul]
    simp
    change g2Dot Z g * g2Dot g Z - g2Dot Z Z = _
    rw [hdot g Z, pow_two]
  have hq3 (g : g2Space r) :
      dotProduct (fun i => Z i)
        ((g2Dot u g • (Matrix.vecMulVec (fun i => g i) (fun i => g i) - 1) -
          Matrix.vecMulVec (fun i => u i) (fun i => g i) -
          Matrix.vecMulVec (fun i => g i) (fun i => u i)).mulVec (fun i => Z i)) =
      g2Dot u g * (g2Dot Z g ^ 2 - g2Dot Z Z) - 2 * g2Dot Z g * g2Dot Z u := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sub_mulVec, dotProduct_sub,
      Matrix.smul_mulVec, dotProduct_smul, hq2]
    simp only [Matrix.vecMulVec_mulVec, dotProduct_smul]
    simp
    change g2Dot u g * (g2Dot Z g ^ 2 - g2Dot Z Z) -
      g2Dot Z u * g2Dot g Z - g2Dot Z g * g2Dot u Z = _
    rw [hdot g Z, hdot u Z]
    ring
  let A : g2Space r → g2Space r := fun g => a + sigma • g
  have hA : ∀ n : WithTop ℕ∞, ContDiff ℝ n A := by
    intro n
    exact contDiff_const.add (contDiff_id.const_smul sigma)
  have hds {f : g2Space r → ℝ} {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
      (hm : m + 1 ≤ n) (d : g2Space r) : ContDiff ℝ m (g2Directional d f) := by
    unfold g2Directional
    exact (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp (hf.fderiv_right hm)
  have hscale (f : g2Space r → ℝ) (hf : Differentiable ℝ f) (c : ℝ) (d g : g2Space r) :
      g2Directional d (fun y => c * f (A y)) g = (c * sigma) * g2Directional d f (A g) := by
    let L : g2Space r →L[ℝ] g2Space r := sigma • ContinuousLinearMap.id ℝ (g2Space r)
    have hAD : HasFDerivAt A L g := L.hasFDerivAt.const_add a
    have hfD := (((hf (A g)).hasFDerivAt.comp g hAD).const_mul c).fderiv
    unfold g2Directional
    change (fderiv ℝ (fun y => c * (f ∘ A) y) g) d = _
    rw [hfD]
    change c * fderiv ℝ f (A g) (sigma • d) = _
    rw [map_smul]
    exact (mul_assoc c sigma _).symm
  obtain ⟨B, hB⟩ := hBound
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by decide) 0)
  have hBstep {f : g2Space r → ℝ} {n : ℕ} {C : ℝ}
      (hf : ContDiff ℝ (↑(n + 1) : WithTop ℕ∞) f)
      (hb : ∀ k : ℕ, k ≤ n + 1 → ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C)
      (d : g2Space r) : ∀ k : ℕ, k ≤ n → ∀ x,
        ‖iteratedFDeriv ℝ k (g2Directional d f) x‖ ≤ C * ‖d‖ := by
    intro k hk x
    let L := ContinuousLinearMap.apply ℝ ℝ d
    change ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ f) x‖ ≤ _
    have hc : ContDiff ℝ (n : WithTop ℕ∞) (fderiv ℝ f) :=
      hf.fderiv_right (by norm_cast)
    rw [L.iteratedFDeriv_comp_left hc.contDiffAt (by exact_mod_cast hk)]
    refine ContinuousMultilinearMap.opNorm_le_bound ?_ ?_
    · exact mul_nonneg ((norm_nonneg _).trans (hb 0 (Nat.zero_le _) x)) (norm_nonneg _)
    intro m
    change ‖(iteratedFDeriv ℝ k (fderiv ℝ f) x m) d‖ ≤ _
    let v : Fin (k + 1) → g2Space r := Fin.snoc m d
    have he : iteratedFDeriv ℝ (k + 1) f x v = (iteratedFDeriv ℝ k (fderiv ℝ f) x m) d := by
      rw [iteratedFDeriv_succ_apply_right]
      simp [v]
    have hp : (∏ i : Fin (k + 1), ‖v i‖) = (∏ i : Fin k, ‖m i‖) * ‖d‖ := by
      rw [Fin.prod_univ_castSucc]
      simp only [v, Fin.snoc_last, Fin.snoc_castSucc]
    have hp0 : 0 ≤ ∏ i : Fin (k + 1), ‖v i‖ := Finset.prod_nonneg (fun i hi => norm_nonneg _)
    calc
      _ = ‖iteratedFDeriv ℝ (k + 1) f x v‖ := congrArg norm he.symm
      _ ≤ ‖iteratedFDeriv ℝ (k + 1) f x‖ * ∏ i : Fin (k + 1), ‖v i‖ :=
        ContinuousMultilinearMap.le_opNorm _ v
      _ ≤ C * ∏ i : Fin (k + 1), ‖v i‖ :=
        mul_le_mul_of_nonneg_right (hb (k + 1) (Nat.succ_le_succ hk) x) hp0
      _ = _ := by rw [hp, ← mul_assoc, mul_comm C (∏ i : Fin k, ‖m i‖), mul_assoc,
        mul_comm (∏ i : Fin k, ‖m i‖)]
  have hinner (v g : g2Space r) : inner ℝ v g = g2Dot v g := by
    rw [PiLp.inner_apply, g2Dot]
    apply Finset.sum_congr rfl
    intro i hi
    rw [RCLike.inner_apply]
    change g i * v i = v i * g i
    exact mul_comm _ _
  have hℓ (v : g2Space r) (n : WithTop ℕ∞) : ContDiff ℝ n (g2Dot v) := by
    change ContDiff ℝ n (g2Dot v)
    have he : (⇑(innerSL ℝ v) : g2Space r → ℝ) = g2Dot v := funext (hinner v)
    rw [← he]
    exact (innerSL ℝ v).contDiff
  have hℓd (v d g : g2Space r) : g2Directional d (g2Dot v) g = g2Dot v d := by
    have he : (⇑(innerSL ℝ v) : g2Space r → ℝ) = g2Dot v := funext (hinner v)
    rw [← he, g2Directional, (innerSL ℝ v).hasFDerivAt.fderiv]
  have hℓb (v g : g2Space r) : ‖g2Dot v g‖ ≤ ‖v‖ * ‖g‖ := by
    rw [← hinner, Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  have hmul {f k : g2Space r → ℝ} (hf : ContDiff ℝ 1 f) (hk : ContDiff ℝ 1 k)
      (d g : g2Space r) :
      g2Directional d (fun y => f y * k y) g =
        f g * g2Directional d k g + k g * g2Directional d f g := by
    have hf' := (hf.differentiable (by decide) g).hasFDerivAt
    have hk' := (hk.differentiable (by decide) g).hasFDerivAt
    have he := (hf'.mul hk').fderiv
    unfold g2Directional
    change fderiv ℝ (f * k) g d = _
    rw [he]
    rfl
  let Q : g2Space r → ℝ := fun g => g2Dot Z g ^ 2 - g2Dot Z Z
  have hQ : ContDiff ℝ 1 Q := ((hℓ Z 1).pow 2).sub contDiff_const
  have hQd (d g : g2Space r) :
      g2Directional d Q g = 2 * g2Dot Z g * g2Dot Z d := by
    let L := innerSL ℝ Z
    have he : (⇑L : g2Space r → ℝ) = g2Dot Z := funext (hinner Z)
    have hp := (L.hasFDerivAt (x := g)).mul (L.hasFDerivAt (x := g))
    have hd := (hp.sub_const (g2Dot Z Z)).fderiv
    unfold Q g2Directional
    simp only [← he, pow_two]
    change fderiv ℝ (fun y => ((⇑L * ⇑L) y) - L Z) g d = _
    rw [show L Z = g2Dot Z Z from hinner Z Z, hd]
    change L g * L d + L g * L d = 2 * L g * L d
    ring
  have hGaussExp : Integrable (fun ω => Real.exp ‖G ω‖) P := by
    let J : Ω → Fin r → ℝ := fun ω i => G ω i
    have hJ : Measurable J := (PiLp.continuous_ofLp 2 (fun _ : Fin r => ℝ)).measurable.comp hG
    have hi := Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_norm_standardPi_of_nonneg
      r ((r : ℝ) + 1) (by positivity)
    have hJL : Measure.map J P = Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r := hLaw
    rw [← hJL] at hi
    have hI := hi.comp_measurable hJ
    apply hI.mono' ((Real.continuous_exp.comp continuous_norm).measurable.comp hG).aestronglyMeasurable
    filter_upwards with ω
    have hsum : (∑ i : Fin r, ‖G ω i‖ ^ 2) ≤ (r : ℝ) * ‖J ω‖ ^ 2 := by
      calc
        _ ≤ ∑ i : Fin r, ‖J ω‖ ^ 2 := Finset.sum_le_sum (fun i _ => by
          have hk := norm_le_pi_norm (J ω) i
          change ‖G ω i‖ ≤ ‖J ω‖ at hk
          exact pow_le_pow_left₀ (norm_nonneg _) hk 2)
        _ = _ := by simp
    have hh : ‖G ω‖ ≤ ((r : ℝ) + 1) * ‖J ω‖ := by
      rw [EuclideanSpace.norm_eq]
      have hh0 := Real.sqrt_nonneg (∑ i : Fin r, ‖G ω i‖ ^ 2)
      have hh1 := Real.sq_sqrt (show 0 ≤ ∑ i : Fin r, ‖G ω i‖ ^ 2 by positivity)
      have hh2 : 0 ≤ ((r : ℝ) + 1) * ‖J ω‖ := by positivity
      have hh3 : (r : ℝ) * ‖J ω‖ ^ 2 ≤ (((r : ℝ) + 1) * ‖J ω‖) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ (r : ℝ) by positivity]) (sq_nonneg _)
      nlinarith [hsum.trans hh3]
    change ‖Real.exp ‖G ω‖‖ ≤ Real.exp (((r : ℝ) + 1) * ‖J ω‖)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hh
  let T : g2Space r → ℝ := fun g => 1 + ‖g‖
  have hT1 (g : g2Space r) : 1 ≤ T g := by dsimp [T]; linarith [norm_nonneg g]
  have hT0 (g : g2Space r) : 0 ≤ T g := zero_le_one.trans (hT1 g)
  have hTg (g : g2Space r) : ‖g‖ ≤ T g := by dsimp [T]; linarith
  have hInt {f : g2Space r → ℝ} (hf : Continuous f) (C : ℝ) (k : ℕ)
      (hb : ∀ g, ‖f g‖ ≤ C * T g ^ k) : Integrable (fun ω => f (G ω)) P := by
    have hC : 0 ≤ C := by
      have hc := (norm_nonneg _).trans (hb 0)
      simpa [T] using hc
    apply (hGaussExp.const_mul (C * (k.factorial : ℝ) * Real.exp 1)).mono'
      (hf.measurable.comp hG).aestronglyMeasurable
    filter_upwards with ω
    have hp : T (G ω) ^ k ≤ (k.factorial : ℝ) * Real.exp (T (G ω)) := by
      have h := Real.pow_div_factorial_le_exp _ (hT0 (G ω)) k
      have hp0 : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      simpa only [mul_comm] using (div_le_iff₀ hp0).mp h
    calc
      _ ≤ C * T (G ω) ^ k := hb _
      _ ≤ C * ((k.factorial : ℝ) * Real.exp (T (G ω))) := mul_le_mul_of_nonneg_left hp hC
      _ = _ := by dsimp [T]; rw [Real.exp_add]; ring
  let bdd (k : ℕ) (f : g2Space r → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖f g‖ ≤ C * T g ^ k
  have bconst (c : ℝ) : bdd 0 (fun _ => c) := ⟨‖c‖, norm_nonneg _, by simp⟩
  have badd {k : ℕ} {f h : g2Space r → ℝ} (hf : bdd k f) (hh : bdd k h) :
      bdd k (fun g => f g + h g) := by
    obtain ⟨C, hC, hf⟩ := hf
    obtain ⟨D, hD, hh⟩ := hh
    refine ⟨C + D, add_nonneg hC hD, fun g => (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add (hf g) (hh g)
  have bneg {k : ℕ} {f : g2Space r → ℝ} (hf : bdd k f) : bdd k (fun g => -f g) := by
    obtain ⟨C, hC, hf⟩ := hf
    exact ⟨C, hC, fun g => by simpa only [norm_neg] using hf g⟩
  have bmul {k l : ℕ} {f h : g2Space r → ℝ} (hf : bdd k f) (hh : bdd l h) :
      bdd (k + l) (fun g => f g * h g) := by
    obtain ⟨C, hC, hf⟩ := hf
    obtain ⟨D, hD, hh⟩ := hh
    refine ⟨C * D, mul_nonneg hC hD, fun g => ?_⟩
    rw [norm_mul, pow_add]
    calc
      _ ≤ (C * T g ^ k) * (D * T g ^ l) :=
        mul_le_mul (hf g) (hh g) (norm_nonneg _) (mul_nonneg hC (pow_nonneg (hT0 g) _))
      _ = _ := mul_mul_mul_comm _ _ _ _
  have braise {k l : ℕ} {f : g2Space r → ℝ} (hk : k ≤ l) (hf : bdd k f) : bdd l f := by
    obtain ⟨C, hC, hf⟩ := hf
    exact ⟨C, hC, fun g => (hf g).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hT1 g) hk) hC)⟩
  have bℓ (v : g2Space r) : bdd 1 (g2Dot v) := by
    refine ⟨‖v‖, norm_nonneg _, fun g => (hℓb v g).trans ?_⟩
    simpa only [pow_one] using mul_le_mul_of_nonneg_left (hTg g) (norm_nonneg v)
  have bQ : bdd 2 Q := by
    simpa only [Q, pow_two, sub_eq_add_neg] using
      badd (bmul (bℓ Z) (bℓ Z)) (braise (show 0 ≤ 2 by decide) (bneg (bconst (g2Dot Z Z))))
  have bi {k : ℕ} {f : g2Space r → ℝ} (hf : Continuous f) (hb : bdd k f) :
      Integrable (fun ω => f (G ω)) P := by
    obtain ⟨C, _, hb⟩ := hb
    exact hInt hf C k hb
  have hStein {f : g2Space r → ℝ} {k : ℕ} (hf : ContDiff ℝ 1 f) (hb : bdd k f)
      (hd : ∀ d, ∃ l, bdd l (g2Directional d f)) (e : g2Space r) := by
    apply g2_gaussian_directional_stein_e4735142 P r hr G hG hLaw f hf _ _ e
    · intro i
      have hcoord : Continuous (fun g : g2Space r => g i) := by
        exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin r => ℝ))
      have hbcoord : bdd 1 (fun g => g i) := by
        refine ⟨1, zero_le_one, fun g => ?_⟩
        simpa only [one_mul, pow_one] using (PiLp.norm_apply_le g i).trans (hTg g)
      exact bi (hcoord.mul hf.continuous) (bmul hbcoord hb)
    · intro d
      obtain ⟨l, hl⟩ := hd d
      exact bi (hds (m := 0) hf (by decide) d).continuous hl
  have bAff {f : g2Space r → ℝ} (c C : ℝ) (hC : 0 ≤ C)
      (hb : ∀ k : ℕ, k ≤ 0 → ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C) :
      bdd 0 (fun g => c * f (A g)) := by
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun g => ?_⟩
    rw [pow_zero, mul_one, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
    simpa only [iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 0 f (A g)) (fun _ => (0 : g2Space r))).trans
        (by simpa using hb 0 (Nat.le_refl 0) (A g))
  have hTwo {f : g2Space r → ℝ} (hf : ContDiff ℝ 2 f)
      (bf : bdd 0 f) (bd : ∀ d, bdd 0 (g2Directional d f))
      (bdd' : ∀ d, bdd 0 (g2Directional d (g2Directional Z f))) :
      (∫ ω, g2Directional Z (g2Directional Z f) (G ω) ∂P) =
        ∫ ω, Q (G ω) * f (G ω) ∂P := by
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by decide)
    have hz : ContDiff ℝ 1 (g2Directional Z f) := hds hf (by decide) Z
    have h1 := hStein hz (bd Z) (fun d => ⟨0, bdd' d⟩) Z
    have h2 : ContDiff ℝ 1 (fun g => g2Dot Z g * f g) := (hℓ Z 1).mul hf1
    have h2b (d : g2Space r) : bdd 1 (g2Directional d (fun g => g2Dot Z g * f g)) := by
      have hex : g2Directional d (fun g => g2Dot Z g * f g) =
          (fun g => g2Dot Z g * g2Directional d f g + f g * g2Dot Z d) := by
        funext g
        rw [hmul (hℓ Z 1) hf1, hℓd]
      rw [hex]
      exact badd (bmul (bℓ Z) (bd d)) (braise (by decide) (bmul bf (bconst _)))
    have h3 := hStein h2 (bmul (bℓ Z) bf) (fun d => ⟨1, h2b d⟩) Z
    have hb : Integrable (fun ω => f (G ω) * g2Dot Z Z) P :=
      (bi hf1.continuous bf).mul_const _
    have hleft : (∫ ω, g2Directional Z (fun g => g2Dot Z g * f g) (G ω) ∂P) =
        (∫ ω, g2Dot Z (G ω) * g2Directional Z f (G ω) ∂P) +
          ∫ ω, f (G ω) * g2Dot Z Z ∂P := by
      calc
        _ = ∫ ω, (g2Dot Z (G ω) * g2Directional Z f (G ω) + f (G ω) * g2Dot Z Z) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall (fun ω => by rw [hmul (hℓ Z 1) hf1, hℓd]))
        _ = _ := integral_add h1.2.2 hb
    have hright : (∫ ω, Q (G ω) * f (G ω) ∂P) =
        (∫ ω, g2Dot Z (G ω) * (g2Dot Z (G ω) * f (G ω)) ∂P) -
          ∫ ω, f (G ω) * g2Dot Z Z ∂P := by
      calc
        _ = ∫ ω, (g2Dot Z (G ω) * (g2Dot Z (G ω) * f (G ω)) - f (G ω) * g2Dot Z Z) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall (fun ω => by dsimp [Q]; ring))
        _ = _ := integral_sub h3.2.2 hb
    rw [h1.1, hright, ← h3.1, hleft]
    ring
  have bTwo {f : g2Space r → ℝ} (hf : ContDiff ℝ 2 f) (c C : ℝ) (hC : 0 ≤ C)
      (hb : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C) :
      let F : g2Space r → ℝ := fun g => c * f (A g)
      (∫ ω, g2Directional Z (g2Directional Z F) (G ω) ∂P) =
        ∫ ω, Q (G ω) * F (G ω) ∂P := by
    dsimp only
    have h1 (d : g2Space r) : ContDiff ℝ 1 (g2Directional d f) := hds hf (by decide) d
    have b1 (d : g2Space r) := hBstep (n := 1) hf hb d
    have hd (d : g2Space r) :
        g2Directional d (fun g => c * f (A g)) = fun g => (c * sigma) * g2Directional d f (A g) :=
      funext (hscale f (hf.differentiable (by decide)) c d)
    refine hTwo (contDiff_const.mul (hf.comp (hA 2))) (bAff c C hC (fun k hk => hb k (by omega))) ?_ ?_
    · intro d
      rw [hd]
      exact bAff _ _ (mul_nonneg hC (norm_nonneg d)) (fun k hk => b1 d k (by omega))
    · intro d
      rw [hd Z, show g2Directional d (fun g => (c * sigma) * g2Directional Z f (A g)) =
        (fun g => (c * sigma * sigma) * g2Directional d (g2Directional Z f) (A g)) from
        funext (hscale _ ((h1 Z).differentiable (by decide)) (c * sigma) d)]
      exact bAff _ _ (mul_nonneg (mul_nonneg hC (norm_nonneg Z)) (norm_nonneg d))
        (hBstep (n := 0) (h1 Z) (b1 Z) d)
  have hWA : ContDiff ℝ 2 (g2Directional u W) := hds hW (by decide) u
  have hWB := hBstep (n := 2) hW hB u
  have hW2 : ContDiff ℝ 2 W := hW.of_le (by decide)
  have hZA : ContDiff ℝ 1 (g2Directional Z W) := hds hW2 (by decide) Z
  have hZUA : ContDiff ℝ 1 (g2Directional Z (g2Directional u W)) := hds hWA (by decide) Z
  have hDouble (f : g2Space r → ℝ) (hf : ContDiff ℝ 2 f) (c : ℝ) :
      g2Directional Z (g2Directional Z (fun g => c * f (A g))) =
        fun g => c * sigma * sigma * g2Directional Z (g2Directional Z f) (A g) := by
    rw [show g2Directional Z (fun g => c * f (A g)) =
      (fun g => (c * sigma) * g2Directional Z f (A g)) from
      funext (hscale f (hf.differentiable (by decide)) c Z)]
    exact funext (hscale _ ((hds (m := 1) hf (by decide) Z).differentiable (by decide)) (c * sigma) Z)
  have hL2 := bTwo hW2 1 B hB0 (fun k hk => hB k (by omega))
  dsimp only at hL2
  rw [hDouble W hW2 1, integral_const_mul] at hL2
  simp only [one_mul, ← pow_two] at hL2
  have hL3 := bTwo hWA sigma (B * ‖u‖) (mul_nonneg hB0 (norm_nonneg u)) hWB
  dsimp only at hL3
  rw [hDouble _ hWA sigma, integral_const_mul] at hL3
  have hThird : (∫ ω, Q (G ω) * (sigma * g2Directional u W (A (G ω))) ∂P) =
      ∫ ω, W (A (G ω)) * (g2Dot u (G ω) * Q (G ω) - 2 * g2Dot Z (G ω) * g2Dot Z u) ∂P := by
    let F : g2Space r → ℝ := fun g => W (A g)
    have hF : ContDiff ℝ 1 F := (hW.of_le (show (1 : WithTop ℕ∞) ≤ 3 by decide)).comp (hA 1)
    have bF : bdd 0 F := by
      simpa only [one_mul] using bAff (f := W) 1 B hB0 (fun k hk => hB k (by omega))
    have hs (d : g2Space r) : g2Directional d F = fun g => sigma * g2Directional d W (A g) := by
      simpa only [one_mul] using funext (hscale W (hW.differentiable (by decide)) 1 d)
    have bd (d : g2Space r) : bdd 0 (g2Directional d F) := by
      rw [hs d]
      exact bAff sigma _ (mul_nonneg hB0 (norm_nonneg d))
        (fun k hk => hBstep (n := 2) hW hB d k (by omega))
    have hQdb (d : g2Space r) : bdd 1 (g2Directional d Q) := by
      simp_rw [show g2Directional d Q = (fun g => 2 * g2Dot Z g * g2Dot Z d) from funext (hQd d)]
      exact bmul (bmul (bconst 2) (bℓ Z)) (bconst _)
    have hp (d : g2Space r) : bdd 2 (g2Directional d (fun g => Q g * F g)) := by
      rw [show g2Directional d (fun g => Q g * F g) =
          (fun g => Q g * g2Directional d F g + F g * g2Directional d Q g) from funext (hmul hQ hF d)]
      exact badd (bmul bQ (bd d)) (braise (by decide) (bmul bF (hQdb d)))
    have hibp := hStein (hQ.mul hF) (bmul bQ bF) (fun d => ⟨2, hp d⟩) u
    have hAint := bi (hQ.continuous.mul (hds (m := 0) hF (by decide) u).continuous) (bmul bQ (bd u))
    have hBint := bi (hF.continuous.mul (hds (m := 0) hQ (by decide) u).continuous) (bmul bF (hQdb u))
    have hleft : (∫ ω, g2Directional u (fun g => Q g * F g) (G ω) ∂P) =
        (∫ ω, Q (G ω) * g2Directional u F (G ω) ∂P) + ∫ ω, F (G ω) * g2Directional u Q (G ω) ∂P :=
      (integral_congr_ae (Filter.Eventually.of_forall (fun ω => hmul hQ hF u (G ω)))).trans
        (integral_add hAint hBint)
    have hright : (∫ ω, W (A (G ω)) * (g2Dot u (G ω) * Q (G ω) - 2 * g2Dot Z (G ω) * g2Dot Z u) ∂P) =
        (∫ ω, g2Dot u (G ω) * (Q (G ω) * F (G ω)) ∂P) - ∫ ω, F (G ω) * g2Directional u Q (G ω) ∂P := by
      calc
        _ = ∫ ω, (g2Dot u (G ω) * (Q (G ω) * F (G ω)) - F (G ω) * g2Directional u Q (G ω)) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall (fun ω => by dsimp only; rw [hQd]; dsimp [F]; ring))
        _ = _ := integral_sub hibp.2.2 hBint
    rw [hright, ← hibp.1, hleft, hs]
    ring
  rw [hThird] at hL3
  have hself (v : g2Space r) : g2Dot v v = ‖v‖ ^ 2 := by
    rw [← hinner, real_inner_self_eq_norm_sq]
  have bpow (v : g2Space r) (k : ℕ) : bdd k (fun g => g2Dot v g ^ k) := by
    refine ⟨‖v‖ ^ k, pow_nonneg (norm_nonneg _) _, fun g => ?_⟩
    rw [norm_pow, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (hℓb v g).trans (mul_le_mul_of_nonneg_left (hTg g) (norm_nonneg _))
  have hdPow (v d : g2Space r) (k : ℕ) (g : g2Space r) :
      g2Directional d (fun x => g2Dot v x ^ k) g =
        ((k : ℝ) * g2Dot v g ^ (k - 1)) * g2Dot v d := by
    let L := innerSL ℝ v
    have he : (⇑L : g2Space r → ℝ) = g2Dot v := funext (hinner v)
    rw [← he, g2Directional, ((L.hasFDerivAt (x := g)).pow k).fderiv]
    simp [nsmul_eq_mul]
  have hMom (v : g2Space r) (k : ℕ) :
      (∫ ω, g2Dot v (G ω) ^ (k + 1) ∂P) =
        ((k : ℝ) * ‖v‖ ^ 2) * (∫ ω, g2Dot v (G ω) ^ (k - 1) ∂P) := by
    have hd (d : g2Space r) : bdd (k - 1) (g2Directional d (fun g => g2Dot v g ^ k)) := by
      rw [show g2Directional d (fun g => g2Dot v g ^ k) = (fun g => _ * _) from funext (hdPow v d k)]
      simpa only [Nat.zero_add, Nat.add_zero] using
        bmul (bmul (bconst (k : ℝ)) (bpow v (k - 1))) (bconst (g2Dot v d))
    have hh := (hStein ((hℓ v 1).pow k) (bpow v k) (fun d => ⟨k - 1, hd d⟩) v).1
    calc
      _ = ∫ ω, g2Dot v (G ω) * g2Dot v (G ω) ^ k ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall (fun ω => by rw [pow_succ, mul_comm]))
      _ = ∫ ω, g2Directional v (fun g => g2Dot v g ^ k) (G ω) ∂P := hh.symm
      _ = ∫ ω, ((k : ℝ) * ‖v‖ ^ 2) * g2Dot v (G ω) ^ (k - 1) ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall (fun ω => by dsimp only; rw [hdPow, hself]; ring))
      _ = _ := integral_const_mul _ _
  have hMom2 (v : g2Space r) (hv : ‖v‖ = 1) : (∫ ω, g2Dot v (G ω) ^ 2 ∂P) = 1 := by
    simpa [hv] using hMom v 1
  have hMom4 (v : g2Space r) (hv : ‖v‖ = 1) : (∫ ω, g2Dot v (G ω) ^ 4 ∂P) = 3 := by
    simpa [hv, hMom2 v hv] using hMom v 3
  let e : Fin r → g2Space r := fun i => EuclideanSpace.single i 1
  have he1 (i : Fin r) : ‖e i‖ = 1 := by simp [e, EuclideanSpace.norm_single]
  have heC (i : Fin r) (g : g2Space r) : g2Dot (e i) g = g i := by
    rw [← hinner]
    dsimp only [e]
    rw [EuclideanSpace.inner_single_left]
    simp
  have hCoordInt (i : Fin r) (k : ℕ) : Integrable (fun ω => (G ω i) ^ k) P := by
    simpa only [heC] using bi ((hℓ (e i) 1).continuous.pow k) (bpow (e i) k)
  have hS2 (g : g2Space r) : ‖g‖ ^ 2 = ∑ i : Fin r, g i ^ 2 := by
    rw [← hself, g2Dot]
    simp only [pow_two]
  have hNorm2 : (∫ ω, ‖G ω‖ ^ 2 ∂P) = (r : ℝ) := by
    simp_rw [hS2]
    rw [integral_finset_sum _ (fun i _ => hCoordInt i 2)]
    have he2 (i : Fin r) : (∫ ω, G ω i ^ 2 ∂P) = 1 := by simpa only [heC] using hMom2 (e i) (he1 i)
    simp [he2]
  have hSum4 : (∫ ω, ∑ i : Fin r, G ω i ^ 4 ∂P) = (r : ℝ) * 3 := by
    rw [integral_finset_sum _ (fun i _ => hCoordInt i 4)]
    have he4 (i : Fin r) : (∫ ω, G ω i ^ 4 ∂P) = 3 := by simpa only [heC] using hMom4 (e i) (he1 i)
    simp [he4]
  have hI2 : Integrable (fun ω => ‖G ω‖ ^ 2) P := by
    simp_rw [hS2]
    exact integrable_finset_sum _ (fun i _ => hCoordInt i 2)
  have hI4 : Integrable (fun ω => ∑ i : Fin r, G ω i ^ 4) P :=
    integrable_finset_sum _ (fun i _ => hCoordInt i 4)
  have hIu : Integrable (fun ω => g2Dot u (G ω) ^ 2) P := bi ((hℓ u 1).continuous.pow 2) (bpow u 2)
  have hU2 := hMom2 u hu
  have hR0 : 0 ≤ (r : ℝ) := by positivity
  have hR1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  let M2 : g2Space r → ℝ := fun g => ‖g‖ ^ 2 + (r : ℝ)
  let L3 : g2Space r → ℝ := fun g => (r : ℝ) * g2Dot u g ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin r, g i ^ 4
  let C3 : ℝ := (r : ℝ) / 2 + 1
  let M3 : g2Space r → ℝ := fun g => (L3 g + C3) + ‖g‖ ^ 2
  have hM2I : Integrable (fun ω => M2 (G ω)) P := hI2.add (integrable_const _)
  have hM2E : (∫ ω, M2 (G ω) ∂P) = 2 * (r : ℝ) := by
    dsimp only [M2]
    rw [integral_add hI2 (integrable_const _), hNorm2, integral_const, measureReal_univ_eq_one, one_smul]
    ring
  have hL3I : Integrable (fun ω => L3 (G ω)) P := (hIu.const_mul _).add (hI4.const_mul _)
  have hM3I : Integrable (fun ω => M3 (G ω)) P := (hL3I.add (integrable_const _)).add hI2
  have hM3E : (∫ ω, M3 (G ω) ∂P) ≤ 6 * (r : ℝ) := by
    dsimp only [M3]
    have hLC : Integrable (fun ω => L3 (G ω) + C3) P := hL3I.add (integrable_const C3)
    rw [integral_add hLC hI2, integral_add hL3I (integrable_const C3),
      hNorm2, integral_const, measureReal_univ_eq_one, one_smul]
    dsimp only [L3, C3]
    rw [integral_add (hIu.const_mul _) (hI4.const_mul _), integral_const_mul, integral_const_mul, hU2, hSum4]
    linarith
  have hM3major (g : g2Space r) :
      |g2Dot u g| * M2 g + 2 * ‖g‖ ≤ M3 g := by
    let l : ℝ := g2Dot u g
    have ha (i : Fin r) : |l| * (g i ^ 2) ≤ (1 / 2 : ℝ) * l ^ 2 + (1 / 2 : ℝ) * (g i ^ 4) := by
      have hh := sq_nonneg (|l| - g i ^ 2)
      nlinarith only [hh, sq_abs l]
    have hb : |l| * ‖g‖ ^ 2 ≤ (r : ℝ) * ((1 / 2 : ℝ) * l ^ 2) + (1 / 2 : ℝ) * (∑ i : Fin r, g i ^ 4) := by
      rw [hS2, Finset.mul_sum]
      calc
        _ ≤ ∑ i : Fin r, ((1 / 2 : ℝ) * l ^ 2 + (1 / 2 : ℝ) * (g i ^ 4)) :=
          Finset.sum_le_sum (fun i _ => ha i)
        _ = _ := by
          rw [Finset.sum_add_distrib]
          congr 1
          · simp
          · exact (Finset.mul_sum _ _ _).symm
    have hc : |l| * (r : ℝ) ≤ (r : ℝ) * ((1 / 2 : ℝ) * (1 + l ^ 2)) := by
      rw [mul_comm |l|]
      apply mul_le_mul_of_nonneg_left _ hR0
      nlinarith only [sq_nonneg (|l| - 1), sq_abs l]
    have hd : 2 * ‖g‖ ≤ 1 + ‖g‖ ^ 2 := by nlinarith only [sq_nonneg (‖g‖ - 1)]
    change |l| * (‖g‖ ^ 2 + (r : ℝ)) + 2 * ‖g‖ ≤
      ((r : ℝ) * l ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin r, g i ^ 4) + ((r : ℝ) / 2 + 1) + ‖g‖ ^ 2
    rw [mul_add]
    calc
      _ ≤ _ := add_le_add (add_le_add hb hc) hd
      _ = _ := by ring
  have hCompare {F M : g2Space r → ℝ} (hF : Continuous F) (hM : Integrable (fun ω => M (G ω)) P)
      (hle : ∀ g, 0 ≤ F g ∧ F g ≤ M g) :
      (∫ ω, F (G ω) ∂P) ≤ ∫ ω, M (G ω) ∂P := by
    have hFI : Integrable (fun ω => F (G ω)) P := by
      apply hM.mono' (hF.measurable.comp hG).aestronglyMeasurable
      filter_upwards with ω
      change ‖F (G ω)‖ ≤ M (G ω)
      rw [Real.norm_eq_abs, abs_of_nonneg (hle (G ω)).1]
      exact (hle _).2
    exact integral_mono hFI hM (fun ω => (hle _).2)
  obtain ⟨hN2, hN3, hNm⟩ := g2_kernel_nuclear_majorants_327fd5d7 r hr u
  dsimp only at hN2 hN3 hNm
  simp_rw [hq2, hq3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h2' : (sigma ^ 2) * (∫ ω, g2Directional Z (g2Directional Z W) (A (G ω)) ∂P) =
        ∫ ω, W (A (G ω)) * Q (G ω) ∂P := hL2.trans (integral_congr_ae
          (Filter.Eventually.of_forall (fun _ => mul_comm _ _)))
    change _ = (sigma ^ 2)⁻¹ * (∫ ω, W (A (G ω)) * Q (G ω) ∂P)
    rw [← h2', ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hSigma.ne'), one_mul]
  · change _ = (sigma ^ 3)⁻¹ * (∫ ω, W (A (G ω)) * _ ∂P)
    have he : sigma * sigma * sigma = sigma ^ (3 : ℕ) := by ring
    rw [he] at hL3
    rw [← hL3, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hSigma.ne'), one_mul]
  · exact (hCompare hN2 hM2I (fun g => (hNm g).1)).trans_eq hM2E
  · refine (hCompare hN3 hM3I (fun g => ⟨(hNm g).2.1, ?_⟩)).trans hM3E
    exact ((hNm g).2.2.trans_eq (by rw [hu, mul_one])).trans (hM3major g)
  /- @proof-region region.target-node.session.8ffff98e63201f5a end -/

end Statlib.Imported

