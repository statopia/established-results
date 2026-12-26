import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology Classical
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace RobustGP

abbrev Obs (X : Type*) := X × ℝ
abbrev Sample (X : Type*) (n : ℕ) := Fin n → Obs X

def E (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

@[simp] theorem E_zero : E 0 = 1 := by simp [E]
theorem E_add (x y : ℝ) : E (x+y) = E x * E y := by
  rw [E, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rfl
theorem E_pos (x : ℝ) : 0 < E x := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
theorem E_ne_zero (x : ℝ) : E x ≠ 0 := (E_pos x).ne'
theorem E_ne_top (x : ℝ) : E x ≠ ⊤ := ENNReal.ofReal_ne_top
theorem E_mono : Monotone E := fun _ _ h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)
theorem E_neg (x : ℝ) : E (-x) = (E x)⁻¹ := by
  rw [E, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  rfl
theorem E_nat_mul (n : ℕ) (x : ℝ) : E (n*x) = E x ^ n := by
  rw [E, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
  rfl
@[fun_prop] theorem measurable_E : Measurable E := by unfold E; fun_prop

section Model
variable {X : Type*} [MeasurableSpace X]
variable (PX : Measure X) [IsProbabilityMeasure PX]
variable (σ : ℝ)

def variance : ℝ≥0 := ⟨σ^2, sq_nonneg _⟩

def density (f : X → ℝ) (z : Obs X) : ℝ≥0∞ :=
  gaussianPDF (f z.1) (variance σ) z.2

@[fun_prop] theorem measurable_density {f : X → ℝ} (hf : Measurable f) :
    Measurable (density σ f) := by
  unfold density gaussianPDF gaussianPDFReal
  fun_prop

def law (f : X → ℝ) : Measure (Obs X) :=
  (PX.prod (volume : Measure ℝ)).withDensity (density σ f)

theorem variance_ne_zero (hσ : 0 < σ) : variance σ ≠ 0 := by
  intro h
  have := congrArg NNReal.toReal h
  change σ ^ 2 = 0 at this
  exact (pow_ne_zero 2 hσ.ne') this

theorem law_prob {f : X → ℝ} (hf : Measurable f) (hσ : 0 < σ) :
    IsProbabilityMeasure (law PX σ f) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ (measurable_density σ hf).aemeasurable]
  simp only [density]
  simp_rw [lintegral_gaussianPDF_eq_one _ (variance_ne_zero σ hσ)]
  simp

def logRatio (f0 f : X → ℝ) (z : Obs X) : ℝ :=
  ((z.2 - f0 z.1)^2 - (z.2 - f z.1)^2) / (2*σ^2)

@[fun_prop] theorem measurable_logRatio {f0 f : X → ℝ}
    (hf0 : Measurable f0) (hf : Measurable f) : Measurable (logRatio σ f0 f) := by
  unfold logRatio
  fun_prop

/-- Completion of the square for a powered likelihood ratio. -/
theorem density_power (hσ : 0 < σ) (f0 f : X → ℝ) (t : ℝ) (z : Obs X) :
    density σ f0 z * E (t * logRatio σ f0 f z) =
      E (t*(t-1)*(f z.1-f0 z.1)^2/(2*σ^2)) *
        density σ (fun x => f0 x + t*(f x-f0 x)) z := by
  unfold density gaussianPDF gaussianPDFReal E logRatio variance
  simp only [NNReal.coe_mk]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [mul_assoc]
  rw [mul_left_comm (Real.exp _) _, ← Real.exp_add, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- The Gaussian model likelihood ratio is the Radon–Nikodym derivative. -/
theorem law_withDensity_ratio {f0 f : X → ℝ} (hf0 : Measurable f0)
    (hf : Measurable f) (hσ : 0 < σ) :
    law PX σ f = (law PX σ f0).withDensity (fun z => E (logRatio σ f0 f z)) := by
  unfold law
  rw [← withDensity_mul _ (measurable_density σ hf0) (by fun_prop)]
  congr 1
  funext z
  have h := density_power σ hσ f0 f 1 z
  simpa [Pi.mul_def] using h.symm

def affinity (f0 f : X → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, E (t * logRatio σ f0 f z) ∂law PX σ f0

theorem affinity_formula {f0 f : X → ℝ} (hf0 : Measurable f0) (hf : Measurable f)
    (hσ : 0 < σ) (t : ℝ) :
    affinity PX σ f0 f t =
      ∫⁻ x, E (t*(t-1)*(f x-f0 x)^2/(2*σ^2)) ∂PX := by
  rw [affinity, law, lintegral_withDensity_eq_lintegral_mul _ (measurable_density σ hf0)
    (by fun_prop)]
  simp_rw [Pi.mul_apply, density_power σ hσ f0 f t]
  rw [lintegral_prod _ (by
    have hm : Measurable (density σ (fun x => f0 x + t*(f x-f0 x))) :=
      measurable_density σ (by fun_prop)
    exact (Measurable.mul (by fun_prop) hm).aemeasurable)]
  apply lintegral_congr
  intro x
  change (∫⁻ y : ℝ, E (t*(t-1)*(f x-f0 x)^2/(2*σ^2)) * density σ (fun x => f0 x + t*(f x-f0 x)) (x,y)) = _
  rw [lintegral_const_mul' _ _ (E_ne_top _)]
  simp [density, lintegral_gaussianPDF_eq_one _ (variance_ne_zero σ hσ)]

/-- Standard Rényi divergence, using the explicitly calculated likelihood ratio. -/
def renyi (f0 f : X → ℝ) (t : ℝ) : ℝ :=
  Real.log (affinity PX σ f0 f t).toReal / (t-1)

theorem renyi_standard {f0 f : X → ℝ} (hf0 : Measurable f0) (hf : Measurable f)
    (hσ : 0 < σ) (t : ℝ) :
    renyi PX σ f0 f t =
      Real.log (∫⁻ z, ((law PX σ f).rnDeriv (law PX σ f0) z)^t
        ∂law PX σ f0).toReal / (t-1) := by
  letI := law_prob PX σ hf0 hσ
  rw [renyi, affinity]
  congr 3
  apply lintegral_congr_ae
  have h : (law PX σ f).rnDeriv (law PX σ f0) =ᵐ[law PX σ f0]
      (fun z => E (logRatio σ f0 f z)) := by
    rw [law_withDensity_ratio PX σ hf0 hf hσ]
    exact Measure.rnDeriv_withDensity _ (by fun_prop)
  filter_upwards [h] with z hz
  rw [hz]
  unfold E
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm t]

theorem affinity_pos {f0 f : X → ℝ} (hf0 : Measurable f0)
    (hf : Measurable f) (hσ : 0 < σ) (t : ℝ) :
    0 < affinity PX σ f0 f t := by
  letI := law_prob PX σ hf0 hσ
  rw [affinity, lintegral_pos_iff_support (by fun_prop)]
  have h : Function.support (fun z => E (t * logRatio σ f0 f z)) = Set.univ := by
    ext z
    simp [Function.mem_support, E_ne_zero]
  rw [h, measure_univ]
  norm_num

theorem affinity_le_one {f0 f : X → ℝ} (hf0 : Measurable f0)
    (hf : Measurable f) (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    affinity PX σ f0 f t ≤ 1 := by
  rw [affinity_formula PX σ hf0 hf hσ]
  calc
    _ ≤ ∫⁻ x : X, (1 : ℝ≥0∞) ∂PX := by
      apply lintegral_mono
      intro x
      rw [← E_zero]
      apply E_mono
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht (by linarith))
          (sq_nonneg _)) (by positivity)
    _ = 1 := by simp

theorem affinity_exp_renyi {f0 f : X → ℝ} (hf0 : Measurable f0)
    (hf : Measurable f) (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    affinity PX σ f0 f t = E ((t-1)*renyi PX σ f0 f t) := by
  have hp := affinity_pos PX σ hf0 hf hσ t
  have hfin : affinity PX σ f0 f t ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (affinity_le_one PX σ hf0 hf hσ ht.le ht'.le)
  unfold renyi
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr ht'.ne)]
  unfold E
  rw [Real.exp_log (ENNReal.toReal_pos hp.ne' hfin), ENNReal.ofReal_toReal hfin]

/-- The part of Lemma 20 used in the denominator proof, in exponential form. -/
theorem inverse_affinity_bound {f0 f : X → ℝ} (hf0 : Measurable f0) (hf : Measurable f)
    (hσ : 0 < σ) {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hball : ∀ x, |f x-f0 x| ≤ ε) :
    affinity PX σ f0 f (-lam) ≤ E (lam*(1+lam)/(2*σ^2)*ε^2) := by
  rw [affinity_formula PX σ hf0 hf hσ]
  calc
    _ ≤ ∫⁻ x : X, E (lam*(1+lam)/(2*σ^2)*ε^2) ∂PX := by
      apply lintegral_mono
      intro x
      apply E_mono
      have hsq : (f x-f0 x)^2 ≤ ε^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hball x) 2
      have hcoef : 0 ≤ lam*(1+lam)/(2*σ^2) := by positivity
      calc
        _ = (lam*(1+lam)/(2*σ^2))*(f x-f0 x)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq hcoef
    _ = _ := by simp

def sampleLaw (f0 : X → ℝ) (n : ℕ) : Measure (Sample X n) :=
  Measure.pi (fun _ : Fin n => law PX σ f0)

theorem sampleLaw_prob {f0 : X → ℝ} (hf0 : Measurable f0) (hσ : 0 < σ) (n : ℕ) :
    IsProbabilityMeasure (sampleLaw PX σ f0 n) := by
  letI := law_prob PX σ hf0 hσ
  unfold sampleLaw
  infer_instance

def score {n : ℕ} (f0 f : X → ℝ) (t : ℝ) (I : Finset (Fin n)) (d : Sample X n) : ℝ :=
  ∑ i ∈ I, t * logRatio σ f0 f (d i)

@[fun_prop] theorem measurable_score {n : ℕ} {f0 f : X → ℝ}
    (hf0 : Measurable f0) (hf : Measurable f) (t : ℝ) (I : Finset (Fin n)) :
    Measurable (score σ f0 f t I) := by
  unfold score
  fun_prop

/-- Tensorization, including arbitrary fixed retained index sets. -/
theorem score_moment {n : ℕ} {f0 f : X → ℝ} (hf0 : Measurable f0) (hf : Measurable f)
    (hσ : 0 < σ) (t : ℝ) (I : Finset (Fin n)) :
    ∫⁻ d, E (score σ f0 f t I d) ∂sampleLaw PX σ f0 n =
      affinity PX σ f0 f t ^ I.card := by
  letI := law_prob PX σ hf0 hσ
  have hm : Measurable (fun z : Obs X => E (t * logRatio σ f0 f z)) := by fun_prop
  have hi := iIndepFun_pi (μ := fun _ : Fin n => law PX σ f0)
    (X := fun _ z => E (t * logRatio σ f0 f z)) (fun _ => hm.aemeasurable)
  unfold score sampleLaw
  simp_rw [E, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  change (∫⁻ d, ∏ i ∈ I, E (t * logRatio σ f0 f (d i))
    ∂Measure.pi (fun _ : Fin n => law PX σ f0)) = _
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun I _ hi (fun _ => hm.comp (measurable_pi_apply _))]
  have hmarg (i : Fin n) : (∫⁻ d, E (t * logRatio σ f0 f (d i))
      ∂Measure.pi (fun _ : Fin n => law PX σ f0)) = affinity PX σ f0 f t := by
    rw [← lintegral_map hm (measurable_pi_apply i), Measure.pi_map_eval]
    simp [affinity]
  simp_rw [hmarg]
  simp

end Model

section Posterior
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
variable (g : Θ → X → ℝ) (f0 : X → ℝ) (σ lam τ : ℝ)
variable (prior : Measure Θ) [IsProbabilityMeasure prior]

def ball (ε : ℝ) : Set Θ := {f | ∀ x, |g f x - f0 x| ≤ ε}

def weight (y : ℝ) : ℝ := lam / max 1 ((y/τ)^2)

@[fun_prop] theorem measurable_weight : Measurable (weight lam τ) := by
  unfold weight
  fun_prop

theorem weight_nonneg (hlam : 0 ≤ lam) (y : ℝ) : 0 ≤ weight lam τ y := by
  unfold weight
  positivity

theorem weight_le (hlam : 0 ≤ lam) (y : ℝ) : weight lam τ y ≤ lam := by
  unfold weight
  have hp : 0 < max 1 ((y/τ)^2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply (div_le_iff₀ hp).2
  exact le_mul_of_one_le_right hlam (le_max_left _ _)

theorem weight_tail (hlam : 0 ≤ lam) (hτ : 0 < τ) (y : ℝ) :
    y^2 * weight lam τ y ≤ lam*τ^2 := by
  unfold weight
  have hp : 0 < max 1 ((y/τ)^2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [← mul_div_assoc, div_le_iff₀ hp]
  calc
    y^2 * lam = lam*τ^2 * (y/τ)^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

theorem weight_eq (hτ : 0 < τ) {y : ℝ} (hy : |y| ≤ τ) : weight lam τ y = lam := by
  have h : (y/τ)^2 ≤ 1 := by
    rw [div_pow, div_le_iff₀ (by positivity : 0 < τ^2)]
    rw [one_mul, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  simp [weight, max_eq_left h]

def loss {n : ℕ} (w : ℝ → ℝ) (I : Finset (Fin n))
    (d : Sample X n) (f : X → ℝ) : ℝ :=
  ∑ i ∈ I, w (d i).2 * ((d i).2-f (d i).1)^2/(2*σ^2)

def raw {n : ℕ} (w : ℝ → ℝ) (I : Finset (Fin n)) (d : Sample X n) (S : Set Θ) : ℝ≥0∞ :=
  ∫⁻ f in S, E (-loss σ w I d (g f)) ∂prior

def posterior {n : ℕ} (d : Sample X n) (S : Set Θ) : ℝ≥0∞ :=
  raw g σ prior (weight lam τ) Finset.univ d S /
    raw g σ prior (weight lam τ) Finset.univ d Set.univ

def priorInt {n : ℕ} (I : Finset (Fin n)) (d : Sample X n) (S : Set Θ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ f in S, E (score σ f0 (g f) t I d) ∂prior

variable (hg : Measurable (Function.uncurry g)) (hf0 : Measurable f0)
include hg in
theorem measurable_eval (f : Θ) : Measurable (g f) := hg.comp measurable_prodMk_left

include hg in
@[fun_prop] theorem measurable_loss {n : ℕ} (w : ℝ → ℝ) (hw : Measurable w)
    (I : Finset (Fin n)) :
    Measurable (fun p : Sample X n × Θ => loss σ w I p.1 (g p.2)) := by
  unfold loss
  have h (i : Fin n) : Measurable (fun p : Sample X n × Θ => g p.2 (p.1 i).1) :=
    hg.comp (measurable_snd.prodMk (((measurable_pi_apply i).comp measurable_fst).fst))
  fun_prop

include hg hf0 in
@[fun_prop] theorem measurable_score_joint {n : ℕ} (I : Finset (Fin n)) (t : ℝ) :
    Measurable (fun p : Sample X n × Θ => score σ f0 (g p.2) t I p.1) := by
  unfold score logRatio
  have h (i : Fin n) : Measurable (fun p : Sample X n × Θ => g p.2 (p.1 i).1) :=
    hg.comp (measurable_snd.prodMk (((measurable_pi_apply i).comp measurable_fst).fst))
  fun_prop

include hg in
theorem measurable_raw {n : ℕ} (w : ℝ → ℝ) (hw : Measurable w)
    (I : Finset (Fin n)) (S : Set Θ) :
    Measurable (fun d : Sample X n => raw g σ prior w I d S) := by
  unfold raw
  apply Measurable.lintegral_prod_right
  exact measurable_E.comp (measurable_loss g σ hg w hw I).neg

include hg hf0 in
theorem measurable_priorInt {n : ℕ} (I : Finset (Fin n)) (S : Set Θ) (t : ℝ) :
    Measurable (fun d : Sample X n => priorInt g f0 σ prior I d S t) := by
  unfold priorInt
  apply Measurable.lintegral_prod_right
  exact measurable_E.comp (measurable_score_joint g f0 σ hg hf0 I t)

include hg in
theorem measurable_posterior {n : ℕ} (S : Set Θ) :
    Measurable (fun d : Sample X n => posterior g σ lam τ prior d S) := by
  unfold posterior
  exact (measurable_raw g σ prior hg _ (measurable_weight lam τ) _ _).div
    (measurable_raw g σ prior hg _ (measurable_weight lam τ) _ _)

theorem loss_nonneg {n : ℕ} {w : ℝ → ℝ} (hw : ∀ y, 0 ≤ w y)
    (I : Finset (Fin n)) (d : Sample X n) (f : X → ℝ) :
    0 ≤ loss σ w I d f := by
  unfold loss
  exact Finset.sum_nonneg (fun i _ => by have := hw (d i).2; positivity)

theorem raw_le_one {n : ℕ} {w : ℝ → ℝ} (hw : ∀ y, 0 ≤ w y)
    (I : Finset (Fin n)) (d : Sample X n) (S : Set Θ) :
    raw g σ prior w I d S ≤ 1 := by
  unfold raw
  calc
    _ ≤ ∫⁻ _ : Θ, (1 : ℝ≥0∞) ∂prior.restrict S := by
      apply lintegral_mono
      intro f
      rw [← E_zero]
      exact E_mono (neg_nonpos.mpr (loss_nonneg σ hw I d (g f)))
    _ ≤ 1 := by simpa using (measure_mono (μ := prior) (Set.subset_univ S))

include hg in
theorem raw_pos {n : ℕ} (w : ℝ → ℝ) (hw : Measurable w)
    (I : Finset (Fin n)) (d : Sample X n) (S : Set Θ) (hS : 0 < prior S) :
    0 < raw g σ prior w I d S := by
  unfold raw
  have hm0 : Measurable (fun f : Θ => (d, f)) := measurable_const.prodMk measurable_id
  have hm : Measurable (fun f : Θ => E (-loss σ w I d (g f))) :=
    measurable_E.comp ((measurable_loss g σ hg w hw I).comp hm0).neg
  rw [lintegral_pos_iff_support hm]
  have hh : Function.support (fun f => E (-loss σ w I d (g f))) = Set.univ := by
    ext f
    simp [Function.mem_support, E_ne_zero]
  simpa [hh] using hS

include hg in
theorem posterior_le_one {n : ℕ} (hlam : 0 ≤ lam) (d : Sample X n) (S : Set Θ) :
    posterior g σ lam τ prior d S ≤ 1 := by
  unfold posterior
  have hp := raw_pos g σ prior hg _ (measurable_weight lam τ) Finset.univ d Set.univ (by simp)
  have ht := ne_top_of_le_ne_top (by simp) (raw_le_one g σ prior (weight_nonneg lam τ hlam) Finset.univ d Set.univ)
  rw [ENNReal.div_le_iff hp.ne' ht, one_mul]
  exact lintegral_mono_set (Set.subset_univ _)

theorem score_eq_loss {n : ℕ} (I : Finset (Fin n)) (d : Sample X n) (f : Θ) (t : ℝ) :
    score σ f0 (g f) t I d = loss σ (fun _ => t) I d f0 - loss σ (fun _ => t) I d (g f) := by
  unfold score loss logRatio
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem priorInt_eq_raw {n : ℕ} (I : Finset (Fin n)) (d : Sample X n) (S : Set Θ) (t : ℝ) :
    priorInt g f0 σ prior I d S t = E (loss σ (fun _ => t) I d f0) *
      raw g σ prior (fun _ => t) I d S := by
  unfold priorInt raw
  simp_rw [score_eq_loss g f0 σ I d, sub_eq_add_neg, E_add]
  rw [lintegral_const_mul' _ _ (E_ne_top _)]

/-- The sets of removed indices (47). -/
def removed (n m : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powerset.filter (fun J => J.card ≤ m)

@[simp] theorem mem_removed {n m : ℕ} (J : Finset (Fin n)) :
    J ∈ removed n m ↔ J.card ≤ m := by simp [removed]

/-- Actual changed coordinates (48). -/
def changed {n : ℕ} (d d' : Sample X n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => d i ≠ d' i)

theorem loss_split {n : ℕ} (d d' : Sample X n) (w : ℝ → ℝ) (f : X → ℝ)
    (J : Finset (Fin n)) (h : ∀ i ∉ J, d i = d' i) :
    loss σ w Finset.univ d' f = loss σ w Jᶜ d f + loss σ w J d' f := by
  unfold loss
  rw [← Finset.sum_compl_add_sum J]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_compl.mp hi)]

theorem weighted_square_bound (hlam : 0 ≤ lam) (hτ : 0 < τ) (y a : ℝ) :
    weight lam τ y * (y-a)^2 ≤ 2*lam*(τ^2+a^2) := by
  have hsq : (y-a)^2 ≤ 2*y^2+2*a^2 := by nlinarith [sq_nonneg (y+a)]
  have hw := weight_nonneg lam τ hlam y
  have h₁ := weight_tail lam τ hlam hτ y
  have h₂ := mul_le_mul_of_nonneg_right (weight_le lam τ hlam y) (sq_nonneg a)
  calc
    _ ≤ weight lam τ y * (2*y^2+2*a^2) := mul_le_mul_of_nonneg_left hsq hw
    _ ≤ _ := by nlinarith

include hg in
/-- Lemma 2: contamination enters only through the bounded loss of the removed coordinates.
    This pointwise form is used on the clean-data threshold event. -/
theorem lemma2_pointwise {n m : ℕ} (hlam : 0 < lam) (hτ : 0 < τ)
    {F0 ε : ℝ} (hF0 : 0 ≤ F0) (hε : ε ≤ F0) (htruth : ∀ x, |f0 x| ≤ F0)
    (hσ : 0 < σ) (d d' : Sample X n) (J : Finset (Fin n))
    (hJ : J.card ≤ m) (heq : ∀ i ∉ J, d i = d' i)
    (hclean : ∀ i, |(d i).2| ≤ τ) (S : Set Θ)
    (hBallMeas : MeasurableSet (ball g f0 ε)) (hball : 0 < prior (ball g f0 ε)) :
    posterior g σ lam τ prior d' S ≤
      E (lam/σ^2 * m * (τ^2+4*F0^2)) *
        (priorInt g f0 σ prior Jᶜ d S lam / priorInt g f0 σ prior Jᶜ d (ball g f0 ε) lam) := by
  let K := lam/σ^2 * (m : ℝ) * (τ^2+4*F0^2)
  have hc (f : X → ℝ) : loss σ (weight lam τ) Jᶜ d f =
      loss σ (fun _ => lam) Jᶜ d f := by
    unfold loss
    apply Finset.sum_congr rfl
    intro i hi
    rw [weight_eq lam τ hτ (hclean i)]
  have split (f : X → ℝ) := loss_split σ d d' (weight lam τ) f J heq
  have hn : raw g σ prior (weight lam τ) Finset.univ d' S ≤
      raw g σ prior (fun _ => lam) Jᶜ d S := by
    apply lintegral_mono
    intro f
    apply E_mono
    rw [split, hc]
    have := loss_nonneg σ (weight_nonneg lam τ hlam.le) J d' (g f)
    linarith
  have hd : E (-K) * raw g σ prior (fun _ => lam) Jᶜ d (ball g f0 ε) ≤
      raw g σ prior (weight lam τ) Finset.univ d' Set.univ := by
    unfold raw
    rw [← lintegral_const_mul' _ _ (E_ne_top _)]
    refine le_trans ?_ (lintegral_mono_set (Set.subset_univ (ball g f0 ε)))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := prior) hBallMeas] with f hf
    · rw [← E_add]
      apply E_mono
      rw [split, hc]
      have hbound (x : X) : |g f x| ≤ 2*F0 := by
        calc
          _ = |g f x - f0 x + f0 x| := by congr 1; ring
          _ ≤ |g f x-f0 x| + |f0 x| := abs_add_le _ _
          _ ≤ _ := by have := hf x; have := htruth x; linarith
      have ho : loss σ (weight lam τ) J d' (g f) ≤ K := by
        unfold loss
        calc
          _ ≤ ∑ _i ∈ J, lam/σ^2 * (τ^2+4*F0^2) := by
            apply Finset.sum_le_sum
            intro i hi
            have hw := weighted_square_bound lam τ hlam.le hτ (d' i).2 (g f (d' i).1)
            have hs : (g f (d' i).1)^2 ≤ 4*F0^2 := by
              rw [← sq_abs]
              nlinarith [pow_le_pow_left₀ (abs_nonneg _) (hbound (d' i).1) 2]
            apply (div_le_iff₀ (by positivity : 0 < 2*σ^2)).2
            calc
              _ ≤ 2*lam*(τ^2+(g f (d' i).1)^2) := hw
              _ ≤ 2*lam*(τ^2+4*F0^2) := by gcongr
              _ = _ := by field_simp
          _ = J.card * (lam/σ^2 * (τ^2+4*F0^2)) := by simp
          _ ≤ K := by
            unfold K
            calc
              _ ≤ (m:ℝ) * (lam/σ^2 * (τ^2+4*F0^2)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by positivity)
              _ = _ := by ring
      linarith
  rw [priorInt_eq_raw, priorInt_eq_raw, ENNReal.mul_div_mul_left _ _
    (E_ne_zero _) (E_ne_top _)]
  unfold posterior
  have hpos := raw_pos g σ prior hg _ (measurable_weight lam τ) Finset.univ d' Set.univ (by simp)
  have hfin := ne_top_of_le_ne_top (by simp)
    (raw_le_one g σ prior (weight_nonneg lam τ hlam.le) Finset.univ d' Set.univ)
  have hbpos := raw_pos g σ prior hg (fun _ => lam) measurable_const Jᶜ d
    (ball g f0 ε) hball
  have hbfin := ne_top_of_le_ne_top (by simp)
    (raw_le_one g σ prior (fun _ => hlam.le) Jᶜ d (ball g f0 ε))
  change _ ≤ E K * _
  rw [ENNReal.div_le_iff hpos.ne' hfin]
  refine hn.trans ?_
  calc
    _ = E K * (raw g σ prior (fun _ => lam) Jᶜ d S /
        raw g σ prior (fun _ => lam) Jᶜ d (ball g f0 ε)) *
        (E (-K) * raw g σ prior (fun _ => lam) Jᶜ d (ball g f0 ε)) := by
      rw [mul_mul_mul_comm, ← E_add, add_neg_cancel, E_zero, one_mul,
        ENNReal.div_mul_cancel hbpos.ne' hbfin]
    _ ≤ _ := mul_le_mul_right hd _


end Posterior

theorem E_rpow (x t : ℝ) : E x ^ t = E (x*t) := by
  unfold E
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]

/-- Jensen for the reciprocal, expressed without division by a possibly zero integral.
    The Cauchy–Schwarz inequality proves the reciprocal Jensen inequality. -/
theorem reciprocal_jensen {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (u : Θ → ℝ) (hu : Measurable u) :
    μ Set.univ ^ 2 ≤ (∫⁻ f, E (u f) ∂μ) * (∫⁻ f, E (-u f) ∂μ) := by
  have hp := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun f => E (u f/2)) (g := fun f => E (-u f/2))
    (by fun_prop) (by fun_prop)
  have hl : (fun f => E (u f/2)*E (-u f/2)) = (fun _ => (1 : ℝ≥0∞)) := by
    funext f
    rw [← E_add, show u f/2 + -u f/2 = 0 by ring, E_zero]
  have hr : (fun f => E (u f/2) ^ (2:ℝ)) = (fun f => E (u f)) := by
    funext f
    rw [E_rpow, div_mul_cancel₀ _ (by norm_num)]
  have hr' : (fun f => E (-u f/2) ^ (2:ℝ)) = (fun f => E (-u f)) := by
    funext f
    rw [E_rpow, div_mul_cancel₀ _ (by norm_num)]
  change (∫⁻ f, E (u f/2)*E (-u f/2) ∂μ) ≤ _ at hp
  rw [hl, lintegral_const, one_mul] at hp
  simp_rw [hr, hr'] at hp
  have hs := ENNReal.rpow_le_rpow hp (show (0:ℝ) ≤ 2 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hs
  norm_num [ENNReal.rpow_two] at hs
  exact hs

theorem removed_card_le (n m : ℕ) (hn : 2 ≤ n) :
    (removed n m).card ≤ n^(2*m) := by
  have hu : removed n m = (Finset.range (m+1)).biUnion
      (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
    ext J
    simp [Finset.mem_biUnion, Finset.mem_powersetCard]
  rw [hu]
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1), ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (m+1), n^m := by
      apply Finset.sum_le_sum
      intro k hk
      simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact (Nat.choose_le_pow n k).trans (Nat.pow_le_pow_right (by omega)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    _ = (m+1)*n^m := by simp
    _ ≤ n^m*n^m := by
      apply Nat.mul_le_mul_right
      have h : ∀ k : ℕ, k+1 ≤ 2^k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ]
          have hp : 0 < 2^k := by positivity
          omega
      exact (h m).trans (Nat.pow_le_pow_left hn m)
    _ = n^(2*m) := by rw [← pow_add]; congr 1; omega

theorem removed_card_exp (n m : ℕ) (hn : 2 ≤ n) :
    ((removed n m).card : ℝ≥0∞) ≤ E (2*m*Real.log n) := by
  have hc : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : E (Real.log n) = n := by simp [E, Real.exp_log hc]
  rw [show 2*(m:ℝ)*Real.log n = ((2*m:ℕ):ℝ)*Real.log n by push_cast; ring,
    E_nat_mul, he]
  exact_mod_cast removed_card_le n m hn

/-- The density model is precisely the pushforward of independent design and
standard Gaussian noise under the regression observation map. -/
theorem law_eq_regression_map {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (σ : ℝ) (f : X → ℝ)
    (hf : Measurable f) (hσ : 0 < σ) :
    law PX σ f = (PX.prod (gaussianReal 0 1)).map (fun p => (p.1, f p.1+σ*p.2)) := by
  have hm : Measurable (fun p : X × ℝ => (p.1, f p.1+σ*p.2)) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm), law,
    withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ ((measurable_density σ hf).indicator hs).aemeasurable]
  apply lintegral_congr
  intro x
  have hmap : (gaussianReal 0 1).map (fun r => f x+σ*r) =
      gaussianReal (f x) (variance σ) := by
    rw [show (fun r : ℝ => f x+σ*r) = (fun y => f x+y) ∘ (fun r => σ*r) by rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    simp [variance]
  have hS : MeasurableSet ((Prod.mk x) ⁻¹' s) := hs.preimage measurable_prodMk_left
  change (∫⁻ y, s.indicator (density σ f) (x,y)) =
    gaussianReal 0 1 ((fun r => f x+σ*r) ⁻¹' ((Prod.mk x) ⁻¹' s))
  rw [← Measure.map_apply (by fun_prop) hS, hmap,
    gaussianReal_apply _ (variance_ne_zero σ hσ) _, ← lintegral_indicator hS]
  apply lintegral_congr
  intro y
  by_cases h : (x,y) ∈ s
  · simp [Set.indicator_of_mem h, Set.indicator_of_mem (show y ∈ (Prod.mk x) ⁻¹' s from h), density]
  · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (show y ∉ (Prod.mk x) ⁻¹' s from h)]

theorem normal_tail_right {t : ℝ} (ht : 0 < t) :
    gaussianReal 0 1 (Ioi t) ≤ ENNReal.ofReal ((Real.exp (-(t^2)/2)) / (Real.sqrt (2*Real.pi)*t)) := by
  rw [gaussianReal_apply _ (by norm_num) (Ioi t)]
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  let C := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (t^2/2)
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∫⁻ x in Ioi t, ENNReal.ofReal C * E ((-t)*x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
      rw [E, ← ENNReal.ofReal_mul hC]
      apply ENNReal.ofReal_le_ofReal
      unfold C
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (x-t)]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      unfold E
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) t)
        (ae_of_all _ (fun _ => Real.exp_nonneg _)), integral_exp_mul_Ioi (neg_neg_of_pos ht),
        ← ENNReal.ofReal_mul hC]
      congr 1
      unfold C
      have hs : Real.sqrt (2*Real.pi) ≠ 0 := by positivity
      field_simp
      rw [← Real.exp_add]
      congr 1
      ring

theorem normal_tail_abs {t : ℝ} (ht : 0 < t) :
    gaussianReal 0 1 {x | t < |x|} ≤
      ENNReal.ofReal (Real.sqrt (2/Real.pi) / t * Real.exp (-(t^2)/2)) := by
  have hs : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    rw [show (fun x : ℝ => -x) = (fun x => (-1:ℝ)*x) by funext x; ring,
      gaussianReal_map_const_mul]
    norm_num
  have hleft : gaussianReal 0 1 {x | t < -x} = gaussianReal 0 1 (Ioi t) := by
    calc
      _ = ((gaussianReal 0 1).map (fun x : ℝ => -x)) (Ioi t) :=
        (Measure.map_apply (by fun_prop) measurableSet_Ioi).symm
      _ = _ := by rw [hs]
  have hset : {x : ℝ | t < |x|} = Ioi t ∪ {x | t < -x} := by
    ext x
    change t < |x| ↔ t < x ∨ t < -x
    exact lt_abs
  rw [hset]
  refine (measure_union_le _ _).trans ?_
  rw [hleft]
  refine (add_le_add (normal_tail_right ht) (normal_tail_right ht)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (2/Real.pi) * Real.sqrt (2*Real.pi) = 2 := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2/Real.pi)]
    have he : (2/Real.pi)*(2*Real.pi) = 4 := by field_simp; norm_num
    rw [he]
    norm_num
  have hsp : 0 < Real.sqrt (2*Real.pi) := by positivity
  apply le_of_eq
  field_simp
  nlinarith

theorem score_neg {X : Type*} (σ : ℝ) (f0 f : X → ℝ) (lam : ℝ)
    {n : ℕ} (I : Finset (Fin n)) (d : Sample X n) :
    score σ f0 f (-lam) I d = -score σ f0 f lam I d := by
  unfold score
  simp only [neg_mul, Finset.sum_neg_distrib]

theorem reciprocal_jensen_set {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (F : Set Θ)
    (u v : Θ → ℝ) (hu : Measurable u) (hv : ∀ f, v f = -u f) :
    μ F ^ 2 ≤ (∫⁻ f in F, E (u f) ∂μ) * (∫⁻ f in F, E (v f) ∂μ) := by
  have he : (∫⁻ f in F, E (v f) ∂μ) = (∫⁻ f in F, E (-u f) ∂μ) :=
    lintegral_congr (fun f => congrArg E (hv f))
  rw [he, ← Measure.restrict_apply_univ (s := F)]
  exact reciprocal_jensen _ _ hu

theorem measurable_score_section {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (g : Θ → X → ℝ) (f0 : X → ℝ) (σ lam : ℝ)
    (hg : Measurable (Function.uncurry g)) (hf0 : Measurable f0)
    {n : ℕ} (I : Finset (Fin n)) (d : Sample X n) :
    Measurable (fun f : Θ => score σ f0 (g f) lam I d) := by
  unfold score logRatio
  apply Finset.measurable_sum
  intro i hi
  have he : Measurable (fun f : Θ => g f (d i).1) :=
    hg.comp (measurable_id.prodMk measurable_const)
  fun_prop

theorem reciprocal_priorInt {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (g : Θ → X → ℝ) (f0 : X → ℝ) (σ lam : ℝ) (prior : Measure Θ)
    (hg : Measurable (Function.uncurry g)) (hf0 : Measurable f0)
    {n : ℕ} (I : Finset (Fin n)) (d : Sample X n) (F : Set Θ) :
    prior F ^ 2 ≤ priorInt g f0 σ prior I d F lam *
      priorInt g f0 σ prior I d F (-lam) := by
  unfold priorInt
  exact reciprocal_jensen_set prior F
    (fun f : Θ => score σ f0 (g f) lam I d)
    (fun f : Θ => score σ f0 (g f) (-lam) I d)
    (measurable_score_section g f0 σ lam hg hf0 I d)
    (fun f => score_neg σ f0 (g f) lam I d)

theorem inverse_affinity_reverse {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (σ : ℝ) (f0 f : X → ℝ)
    (hf0 : Measurable f0) (hf : Measurable f) (hσ : 0 < σ) (lam : ℝ) :
    affinity PX σ f0 f (-lam) = affinity PX σ f f0 (1+lam) := by
  rw [affinity_formula PX σ hf0 hf hσ, affinity_formula PX σ hf hf0 hσ]
  apply lintegral_congr
  intro x
  congr 1
  ring

/-- Lemma 20, the upper bound on the reverse Rényi divergence used in Lemma 3. -/
theorem lemma20_reverse {X : Type*} [MeasurableSpace X]
    (PX : Measure X) [IsProbabilityMeasure PX] (σ : ℝ) (f0 f : X → ℝ)
    (hf0 : Measurable f0) (hf : Measurable f) (hσ : 0 < σ)
    {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε)
    (hball : ∀ x, |f x-f0 x| ≤ ε) :
    renyi PX σ f f0 (1+lam) ≤ (1+lam)/(2*σ^2)*ε^2 := by
  have ha : affinity PX σ f f0 (1+lam) ≤ E (lam*(1+lam)/(2*σ^2)*ε^2) := by
    rw [← inverse_affinity_reverse PX σ f0 f hf0 hf hσ lam]
    exact inverse_affinity_bound PX σ hf0 hf hσ hlam hε hball
  have hp := affinity_pos PX σ hf hf0 hσ (1+lam)
  have hfin := ne_top_of_le_ne_top (E_ne_top _) ha
  have hx := ENNReal.toReal_mono (E_ne_top _) ha
  rw [E, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hx
  have hlog := Real.log_le_log (ENNReal.toReal_pos hp.ne' hfin) hx
  rw [Real.log_exp] at hlog
  unfold renyi
  rw [show 1+lam-1 = lam by ring]
  apply (div_le_iff₀ hlam).2
  calc
    _ ≤ _ := hlog
    _ = _ := by ring

section Bounds
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
variable (PX : Measure X) [IsProbabilityMeasure PX]
variable (g : Θ → X → ℝ) (f0 : X → ℝ) (σ lam : ℝ)
variable (prior : Measure Θ) [IsProbabilityMeasure prior]
variable (hg : Measurable (Function.uncurry g)) (hf0 : Measurable f0)

include hg hf0 in
theorem priorInt_expectation {n : ℕ} (hσ : 0 < σ) (I : Finset (Fin n))
    (S : Set Θ) (t : ℝ) :
    ∫⁻ d, priorInt g f0 σ prior I d S t ∂sampleLaw PX σ f0 n =
      ∫⁻ f in S, affinity PX σ f0 (g f) t ^ I.card ∂prior := by
  letI := sampleLaw_prob PX σ hf0 hσ n
  unfold priorInt
  rw [lintegral_lintegral_swap (f := fun d f => E (score σ f0 (g f) t I d))
    (measurable_E.comp (measurable_score_joint g f0 σ hg hf0 I t)).aemeasurable]
  apply lintegral_congr
  intro f
  exact score_moment PX σ hf0 (measurable_eval g hg f) hσ t I

def c (σ lam : ℝ) : ℝ := lam*(1+lam)/(2*σ^2)
def b (n : ℕ) (ε : ℝ) : ℝ := n*ε^2
def gamma (n m : ℕ) (ε : ℝ) : ℝ :=
  2*m*Real.log n + (1+2*c σ lam)*b n ε

def denomBad {n : ℕ} (m : ℕ) (ε : ℝ) : Set (Sample X n) :=
  ⋃ J ∈ removed n m, {d | priorInt g f0 σ prior Jᶜ d (ball g f0 ε) lam ≤
    E (-gamma σ lam n m ε)}

include hg hf0 in
theorem measurable_denomBad {n : ℕ} (m : ℕ) (ε : ℝ) :
    MeasurableSet (denomBad g f0 σ lam prior (n := n) m ε) := by
  unfold denomBad
  apply MeasurableSet.iUnion
  intro J
  apply MeasurableSet.iUnion
  intro hJ
  exact measurableSet_le (measurable_priorInt g f0 σ prior hg hf0 Jᶜ (ball g f0 ε) lam) measurable_const

include hg hf0 in
/-- Lemma 3, individual retained subset: Jensen followed by Markov's inequality. -/
theorem lemma3_one {n m : ℕ} (hσ : 0 < σ) (hlam : 0 < lam) {ε : ℝ}
    (hε : 0 ≤ ε) (hF : MeasurableSet (ball g f0 ε))
    (hmass : E (-b n ε) ≤ prior (ball g f0 ε)) (I : Finset (Fin n)) :
    sampleLaw PX σ f0 n {d | priorInt g f0 σ prior I d (ball g f0 ε) lam ≤
      E (-gamma σ lam n m ε)} ≤ E (-2*m*Real.log n - c σ lam*b n ε) := by
  let F := ball g f0 ε
  let B : Set (Sample X n) := {d | priorInt g f0 σ prior I d F lam ≤ E (-gamma σ lam n m ε)}
  let μ := sampleLaw PX σ f0 n
  let K := gamma σ lam n m ε
  let a := b n ε
  let C := c σ lam
  letI : IsProbabilityMeasure μ := sampleLaw_prob PX σ hf0 hσ n
  have hm0 : prior F ≠ 0 := ne_of_gt ((E_pos _).trans_le hmass)
  have hmfin : prior F ≠ ⊤ := measure_ne_top prior F
  have hB : MeasurableSet B :=
    measurableSet_le (measurable_priorInt g f0 σ prior hg hf0 I F lam) measurable_const
  have hpoint (d : Sample X n) (hd : d ∈ B) :
      prior F ≤ E (-K+a) * priorInt g f0 σ prior I d F (-lam) := by
    have hj := reciprocal_priorInt g f0 σ lam prior hg hf0 I d F
    have h1 : prior F * E (-a) ≤ E (-K)*priorInt g f0 σ prior I d F (-lam) := by
      calc
        _ ≤ prior F ^ 2 := by rw [pow_two]; exact mul_le_mul_right hmass _
        _ ≤ _ := hj
        _ ≤ _ := mul_le_mul_left hd _
    have h2 := mul_le_mul_left h1 (E a)
    calc
      prior F = (prior F * E (-a)) * E a := by rw [mul_assoc, ← E_add, neg_add_cancel, E_zero, mul_one]
      _ ≤ _ := h2
      _ = _ := by rw [E_add]; ac_rfl
  have hExp : (∫⁻ d, priorInt g f0 σ prior I d F (-lam) ∂μ) ≤ E (C*a)*prior F := by
    rw [priorInt_expectation PX g f0 σ prior hg hf0 hσ I F (-lam)]
    rw [← Measure.restrict_apply_univ (s := F), ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := prior) hF] with f hf
    have h := inverse_affinity_bound PX σ hf0 (measurable_eval g hg f) hσ hlam hε hf
    calc
      _ ≤ E (C*ε^2)^I.card := pow_le_pow_left' h _
      _ = E (I.card*(C*ε^2)) := (E_nat_mul _ _).symm
      _ ≤ E (C*a) := by
        apply E_mono
        have hcardNat : I.card ≤ n := by simpa using Finset.card_le_univ I
        have hcard : (I.card:ℝ) ≤ n := by exact_mod_cast hcardNat
        have hC : 0 ≤ C := by unfold C c; positivity
        dsimp [a, b]
        calc
          _ ≤ (n:ℝ)*(C*ε^2) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
  have hbnd : prior F * μ B ≤ E (-K+a) * (∫⁻ d, priorInt g f0 σ prior I d F (-lam) ∂μ) := by
    rw [← lintegral_indicator_const hB, ← lintegral_const_mul' _ _ (E_ne_top _)]
    apply lintegral_mono
    intro d
    by_cases hd : d ∈ B
    · simpa [Set.indicator_of_mem hd] using hpoint d hd
    · simp [Set.indicator_of_notMem hd]
  apply (ENNReal.mul_le_mul_iff_right hm0 hmfin).mp
  change prior F * μ B ≤ _
  calc
    _ ≤ _ := hbnd
    _ ≤ E (-K+a)*(E (C*a)*prior F) := mul_le_mul_right hExp _
    _ = _ := by
      rw [← mul_assoc, ← E_add, mul_comm]
      congr 2
      dsimp [K, a, C, gamma]
      ring

include hg hf0 in
/-- Lemma 3: simultaneous lower bound over all possible deletion sets. -/
theorem lemma3 {n m : ℕ} (hn : 2 ≤ n) (hσ : 0 < σ) (hlam : 0 < lam) {ε : ℝ}
    (hε : 0 ≤ ε) (hF : MeasurableSet (ball g f0 ε))
    (hmass : E (-b n ε) ≤ prior (ball g f0 ε)) :
    sampleLaw PX σ f0 n (denomBad g f0 σ lam prior m ε) ≤
      E (-c σ lam*b n ε) := by
  unfold denomBad
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _J ∈ removed n m, E (-2*m*Real.log n-c σ lam*b n ε) :=
      Finset.sum_le_sum fun J _ => lemma3_one PX g f0 σ lam prior hg hf0 hσ hlam hε hF hmass Jᶜ
    _ = ((removed n m).card:ℝ≥0∞) * E (-2*m*Real.log n-c σ lam*b n ε) := by simp
    _ ≤ E (2*m*Real.log n)*E (-2*m*Real.log n-c σ lam*b n ε) :=
      mul_le_mul_left (removed_card_exp n m hn) _
    _ = _ := by rw [← E_add]; congr 1; ring

end Bounds

section Noise
variable {X : Type*} [MeasurableSpace X]
variable (PX : Measure X) [IsProbabilityMeasure PX]
variable (σ : ℝ) (f0 : X → ℝ) (hf0 : Measurable f0)

def noise (z : Obs X) : ℝ := (z.2-f0 z.1)/σ

include hf0 in
@[fun_prop] theorem measurable_noise : Measurable (noise σ f0) := by
  unfold noise
  fun_prop

include hf0 in
theorem noise_law (hσ : 0 < σ) :
    (law PX σ f0).map (noise σ f0) = gaussianReal 0 1 := by
  rw [law_eq_regression_map PX σ f0 hf0 hσ,
    Measure.map_map (measurable_noise σ f0 hf0) (by fun_prop)]
  have he : noise σ f0 ∘ (fun p : X × ℝ => (p.1, f0 p.1+σ*p.2)) = Prod.snd := by
    funext p
    change (f0 p.1 + σ*p.2 - f0 p.1)/σ = p.2
    field_simp; ring
  rw [he, Measure.map_snd_prod, measure_univ, one_smul]

include hf0 in
theorem noise_tail (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    law PX σ f0 {z | t < |noise σ f0 z|} ≤
      ENNReal.ofReal (Real.sqrt (2/Real.pi)/t * Real.exp (-(t^2)/2)) := by
  have hS : MeasurableSet {x : ℝ | t < |x|} := measurableSet_lt measurable_const measurable_id.abs
  change law PX σ f0 (noise σ f0 ⁻¹' {x | t < |x|}) ≤ _
  rw [← Measure.map_apply (measurable_noise σ f0 hf0) hS, noise_law PX σ f0 hf0 hσ]
  exact normal_tail_abs ht

def noiseBad {n : ℕ} (t : ℝ) : Set (Sample X n) :=
  ⋃ i : Fin n, {d | t < |noise σ f0 (d i)|}

include hf0 in
theorem measurable_noiseBad {n : ℕ} (t : ℝ) :
    MeasurableSet (noiseBad σ f0 (n := n) t) := by
  unfold noiseBad
  exact MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const ((measurable_noise σ f0 hf0).comp (measurable_pi_apply i)).abs

include hf0 in
/-- Lemma 15: a union bound and the standard Gaussian Mills inequality. -/
theorem lemma15 {n : ℕ} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    sampleLaw PX σ f0 n (noiseBad σ f0 t) ≤ (n:ℝ≥0∞) *
      ENNReal.ofReal (Real.sqrt (2/Real.pi)/t * Real.exp (-(t^2)/2)) := by
  letI := law_prob PX σ hf0 hσ
  unfold noiseBad
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (Real.sqrt (2/Real.pi)/t * Real.exp (-(t^2)/2)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hS : MeasurableSet {z : Obs X | t < |noise σ f0 z|} :=
        measurableSet_lt measurable_const (measurable_noise σ f0 hf0).abs
      change sampleLaw PX σ f0 n ((Function.eval i) ⁻¹' {z | t < |noise σ f0 z|}) ≤ _
      rw [← Measure.map_apply (measurable_pi_apply i) hS, sampleLaw, Measure.pi_map_eval]
      simp only [measure_univ, Finset.prod_const_one, one_smul]
      exact noise_tail PX σ f0 hf0 hσ ht
    _ = _ := by simp

include hf0 in
theorem lemma15_coarse {n : ℕ} (hσ : 0 < σ) {t : ℝ} (ht : 1 ≤ t) :
    sampleLaw PX σ f0 n (noiseBad σ f0 t) ≤ (n:ℝ≥0∞) * (2 * E (-(t^2)/2)) := by
  have hpos : 0 < t := by linarith
  refine (lemma15 PX σ f0 hf0 hσ hpos).trans (mul_le_mul_right ?_ _)
  rw [E, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  apply (div_le_iff₀ hpos).2
  have hs : Real.sqrt (2/Real.pi) ≤ 2 := by
    calc
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by
        apply (div_le_iff₀ Real.pi_pos).2
        linarith [Real.pi_gt_three])
      _ = 2 := by norm_num
  linarith

theorem clean_threshold {n : ℕ} (hσ : 0 < σ) {F0 t τ : ℝ}
    (htruth : ∀ x, |f0 x| ≤ F0) (hτ : F0+σ*t ≤ τ)
    {d : Sample X n} (hd : d ∉ noiseBad σ f0 t) :
    ∀ i, |(d i).2| ≤ τ := by
  intro i
  have hh : |noise σ f0 (d i)| ≤ t := by
    by_contra! h
    apply hd
    exact Set.mem_iUnion.mpr ⟨i,h⟩
  have hy : (d i).2 = f0 (d i).1 + σ * noise σ f0 (d i) := by
    unfold noise
    field_simp
    ring
  rw [hy]
  calc
    _ ≤ |f0 (d i).1| + |σ * noise σ f0 (d i)| := abs_add_le _ _
    _ ≤ F0+σ*t := by rw [abs_mul, abs_of_pos hσ]; gcongr; exact htruth _
    _ ≤ _ := hτ

end Noise

section Contraction
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
variable (PX : Measure X) [IsProbabilityMeasure PX]
variable (g : Θ → X → ℝ) (f0 : X → ℝ) (σ lam : ℝ)
variable (prior : Measure Θ) [IsProbabilityMeasure prior]
variable (hg : Measurable (Function.uncurry g)) (hf0 : Measurable f0)

def radius (n m : ℕ) (τ ε : ℝ) : ℝ :=
  (m:ℝ)/n * τ^2 + ε^2

def totalRate (n m : ℕ) (τ ε : ℝ) : ℝ := (m:ℝ)*τ^2 + b n ε

def contractionSet (n m : ℕ) (τ ε M η : ℝ) : Set Θ :=
  {f | M * radius n m τ ε ≤ (1-η)*(1-lam)*renyi PX σ f0 (g f) lam}

include hg hf0 in
theorem measurable_renyi (hσ : 0 < σ) : Measurable (fun f : Θ => renyi PX σ f0 (g f) lam) := by
  letI := law_prob PX σ hf0 hσ
  unfold renyi affinity
  have hm : Measurable (fun p : Θ × Obs X => E (lam*logRatio σ f0 (g p.1) p.2)) := by
    unfold logRatio
    have h : Measurable (fun p : Θ × Obs X => g p.1 p.2.1) :=
      hg.comp (measurable_fst.prodMk measurable_snd.fst)
    fun_prop
  have hm' : Measurable (fun f => ∫⁻ z, E (lam*logRatio σ f0 (g f) z) ∂law PX σ f0) :=
    Measurable.lintegral_prod_right hm
  exact (Real.measurable_log.comp hm'.ennreal_toReal).div_const _

include hg hf0 in
theorem measurable_contractionSet (hσ : 0 < σ) (n m : ℕ) (τ ε M η : ℝ) :
    MeasurableSet (contractionSet PX g f0 σ lam n m τ ε M η) :=
  measurableSet_le measurable_const (measurable_const.mul (measurable_renyi PX g f0 σ lam hg hf0 hσ))

include hg hf0 in
/-- Numerator bound on a fixed retained subset, by Rényi tensorization and Tonelli. -/
theorem numerator_bound {n m : ℕ} (hn : 0 < n) (hσ : 0 < σ)
    (hlam : 0 < lam) (hlam' : lam < 1) {η M τ ε : ℝ} (hη : η < 1)
    (hm : (m:ℝ) ≤ η*n) (hM : 0 ≤ M)
    (J : Finset (Fin n)) (hJ : J.card ≤ m) :
    ∫⁻ d, priorInt g f0 σ prior Jᶜ d (contractionSet PX g f0 σ lam n m τ ε M η) lam
      ∂sampleLaw PX σ f0 n ≤ E (-M * totalRate n m τ ε) := by
  let S := contractionSet PX g f0 σ lam n m τ ε M η
  have hS := measurable_contractionSet PX g f0 σ lam hg hf0 hσ n m τ ε M η
  rw [priorInt_expectation PX g f0 σ prior hg hf0 hσ]
  calc
    _ ≤ ∫⁻ _f in S, E (-M * totalRate n m τ ε) ∂prior := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := prior) hS] with f hf
      rw [affinity_exp_renyi PX σ hf0 (measurable_eval g hg f) hσ hlam hlam', ← E_nat_mul]
      apply E_mono
      have hN : (n:ℝ) * (1-η) ≤ (Jᶜ.card:ℝ) := by
        have hjN : J.card ≤ n := by simpa using Finset.card_le_univ J
        rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hjN]
        have hj : (J.card:ℝ) ≤ m := by exact_mod_cast hJ
        nlinarith
      have hr : 0 ≤ radius n m τ ε := by unfold radius; positivity
      have hd : 0 ≤ (1-lam)*renyi PX σ f0 (g f) lam := by
        have hh : 0 ≤ M * radius n m τ ε := mul_nonneg hM hr
        have he : 0 ≤ (1-η) * ((1-lam)*renyi PX σ f0 (g f) lam) := by
          change M * radius n m τ ε ≤ (1-η)*(1-lam)*renyi PX σ f0 (g f) lam at hf
          linarith
        exact nonneg_of_mul_nonneg_right he (by linarith)
      have hmul := mul_le_mul_of_nonneg_right hN hd
      have hmul2 := mul_le_mul_of_nonneg_left (show M * radius n m τ ε ≤
        (1-η)*(1-lam)*renyi PX σ f0 (g f) lam from hf)
        (show 0 ≤ (n:ℝ) by positivity)
      have he : (n:ℝ)*radius n m τ ε = totalRate n m τ ε := by
        unfold radius totalRate b
        have hn' : (n:ℝ) ≠ 0 := by positivity
        field_simp
      rw [← he]
      nlinarith
    _ ≤ _ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      have h := measure_mono (μ := prior) (Set.subset_univ S)
      rw [measure_univ] at h
      simpa using mul_le_mul_right h (E (-M * totalRate n m τ ε))

/-- Joint law of the clean sample and the adversary's auxiliary randomization. -/
def risk {n : ℕ} {U : Type*} [MeasurableSpace U] (ν : Measure U)
    (T : Sample X n × U → Sample X n) (τ : ℝ) (S : Set Θ) : ℝ≥0∞ :=
  ∫⁻ p, posterior g σ lam τ prior (T p) S ∂(sampleLaw PX σ f0 n).prod ν

def penalty (σ lam : ℝ) (m : ℕ) (τ F0 : ℝ) : ℝ :=
  lam/σ^2 * m * (τ^2+4*F0^2)

include hg hf0 in
/-- Finite-sample version of the proof in C.2.1, uniform over all admissible corruptions. -/
theorem contraction_finite {n m : ℕ} (hn : 2 ≤ n) (hσ : 0 < σ)
    (hlam : 0 < lam) (hlam' : lam < 1)
    {F0 η M τ ε t : ℝ} (hF0 : 0 < F0) (htruth : ∀ x, |f0 x| ≤ F0)
    (hη : η < 1) (hm : (m:ℝ) ≤ η*n) (hM : 0 ≤ M)
    (hε : 0 ≤ ε) (hεF : ε ≤ F0) (hτ : 0 < τ) (ht : 1 ≤ t)
    (hτt : F0+σ*t ≤ τ)
    (hF : MeasurableSet (ball g f0 ε))
    (hmass : E (-b n ε) ≤ prior (ball g f0 ε))
    {U : Type*} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
    (T : Sample X n × U → Sample X n)
    (hT : ∀ p, (changed p.1 (T p)).card ≤ m) :
    risk PX g f0 σ lam prior ν T τ (contractionSet PX g f0 σ lam n m τ ε M η) ≤
      E (penalty σ lam m τ F0 + gamma σ lam n m ε + 2*m*Real.log n - M*totalRate n m τ ε) +
      E (-c σ lam*b n ε) + (n:ℝ≥0∞)*(2*E (-(t^2)/2)) := by
  let μ := sampleLaw PX σ f0 n
  letI : IsProbabilityMeasure μ := sampleLaw_prob PX σ hf0 hσ n
  let F := ball g f0 ε
  let S := contractionSet PX g f0 σ lam n m τ ε M η
  let A := denomBad g f0 σ lam prior (n := n) m ε ∪ noiseBad σ f0 t
  let K := penalty σ lam m τ F0
  let G := gamma σ lam n m ε
  let R := totalRate n m τ ε
  let N := fun d : Sample X n => ∑ J ∈ removed n m, priorInt g f0 σ prior Jᶜ d S lam
  have hA : MeasurableSet A := (measurable_denomBad g f0 σ lam prior hg hf0 m ε).union
    (measurable_noiseBad σ f0 hf0 t)
  have hN : Measurable N := Finset.measurable_sum _ fun J _ =>
    measurable_priorInt g f0 σ prior hg hf0 Jᶜ S lam
  have hbound (p : Sample X n × U) :
      posterior g σ lam τ prior (T p) S ≤ E (K+G)*N p.1 + A.indicator (fun _ => (1:ℝ≥0∞)) p.1 := by
    by_cases hp : p.1 ∈ A
    · rw [Set.indicator_of_mem hp]
      exact (posterior_le_one g σ lam τ prior hg hlam.le (T p) S).trans (le_add_self)
    · let J := changed p.1 (T p)
      have hj : J ∈ removed n m := (mem_removed J).mpr (hT p)
      have heq : ∀ i ∉ J, p.1 i = T p i := by
        intro i hi
        simpa [J, changed] using hi
      have hclean := clean_threshold σ f0 hσ htruth hτt
        (show p.1 ∉ noiseBad σ f0 t from fun h => hp (Or.inr h))
      have hpos := (E_pos _).trans_le hmass
      have h2 := lemma2_pointwise g f0 σ lam τ prior hg hlam hτ hF0.le hεF htruth hσ
        p.1 (T p) J (hT p) heq hclean S hF hpos
      have hden : E (-G) ≤ priorInt g f0 σ prior Jᶜ p.1 F lam := by
        by_contra! h
        apply hp
        exact Or.inl (Set.mem_iUnion.mpr ⟨J, Set.mem_iUnion.mpr ⟨hj, h.le⟩⟩)
      have hratio : priorInt g f0 σ prior Jᶜ p.1 S lam /
          priorInt g f0 σ prior Jᶜ p.1 F lam ≤ E G * priorInt g f0 σ prior Jᶜ p.1 S lam := by
        have hi := ENNReal.inv_le_inv.mpr hden
        rw [← E_neg, neg_neg] at hi
        rw [ENNReal.div_eq_inv_mul]
        exact mul_le_mul_left hi _
      rw [Set.indicator_of_notMem hp, add_zero]
      calc
        _ ≤ E K * _ := h2
        _ ≤ E K * (E G * priorInt g f0 σ prior Jᶜ p.1 S lam) :=
          mul_le_mul_right hratio _
        _ = E (K+G)*priorInt g f0 σ prior Jᶜ p.1 S lam := by rw [E_add, mul_assoc]
        _ ≤ _ := by
          unfold N
          exact mul_le_mul_right (Finset.single_le_sum (f := fun J => priorInt g f0 σ prior Jᶜ p.1 S lam)
            (fun _ _ => zero_le _) hj) _
  have hNum : ∫⁻ d, N d ∂μ ≤ E (2*m*Real.log n) * E (-M*R) := by
    unfold N
    rw [lintegral_finset_sum _ (fun J _ => measurable_priorInt g f0 σ prior hg hf0 Jᶜ S lam)]
    calc
      _ ≤ ∑ _J ∈ removed n m, E (-M*R) := Finset.sum_le_sum fun J hj =>
        numerator_bound PX g f0 σ lam prior hg hf0 (by omega) hσ hlam hlam' hη hm hM
          J ((mem_removed J).mp hj)
      _ = ((removed n m).card:ℝ≥0∞)*E (-M*R) := by simp
      _ ≤ _ := mul_le_mul_left (removed_card_exp n m hn) _
  have hBad : μ A ≤ E (-c σ lam*b n ε) + (n:ℝ≥0∞)*(2*E (-(t^2)/2)) :=
    (measure_union_le _ _).trans (add_le_add
      (lemma3 PX g f0 σ lam prior hg hf0 hn hσ hlam hε hF hmass)
      (lemma15_coarse PX σ f0 hf0 hσ ht))
  unfold risk
  refine (lintegral_mono hbound).trans ?_
  have hmj : Measurable (fun p : Sample X n × U =>
      E (K+G)*N p.1 + A.indicator (fun _ => (1:ℝ≥0∞)) p.1) :=
    ((measurable_const.mul hN).add (measurable_const.indicator hA)).comp measurable_fst
  rw [lintegral_prod _ hmj.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [lintegral_add_left (measurable_const.mul hN), lintegral_const_mul' _ _ (E_ne_top _),
    lintegral_indicator_const hA, one_mul]
  calc
    _ ≤ E (K+G)*(E (2*m*Real.log n)*E (-M*R)) +
        (E (-c σ lam*b n ε) + (n:ℝ≥0∞)*(2*E (-(t^2)/2))) :=
      add_le_add (mul_le_mul_right hNum _) hBad
    _ = _ := by
      rw [← mul_assoc, ← E_add, ← E_add, ← add_assoc]
      simp only [K, G, R, sub_eq_add_neg, neg_mul]

end Contraction

section Asymptotic
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
variable (PX : Measure X) [IsProbabilityMeasure PX]
variable (g : Θ → X → ℝ) (f0 : X → ℝ) (σ lam : ℝ)
variable (prior : Measure Θ) [IsProbabilityMeasure prior]
variable (hg : Measurable (Function.uncurry g)) (hf0 : Measurable f0)

def critical (σ lam : ℝ) : ℝ :=
  max ((1+2*lam)/σ^2) (1+2*c σ lam) + 1

theorem exponent_bound {n m : ℕ} (hσ : 0 < σ) (hlam : 0 < lam) {τ F0 ε M : ℝ}
    (hM : critical σ lam ≤ M) (hτ : 4*σ^2*Real.log n ≤ τ^2)
    (hF : 4*F0^2 ≤ τ^2) :
    penalty σ lam m τ F0 + gamma σ lam n m ε + 2*m*Real.log n -
        M*totalRate n m τ ε ≤ -b n ε := by
  have hm : (0:ℝ) ≤ m := by positivity
  have hb : 0 ≤ b n ε := by unfold b; positivity
  unfold critical at hM
  have ha : (1+2*lam)/σ^2 + 1 ≤ M := by
    linarith [le_max_left ((1+2*lam)/σ^2) (1+2*c σ lam)]
  have hB : 1+2*c σ lam+1 ≤ M := by
    linarith [le_max_right ((1+2*lam)/σ^2) (1+2*c σ lam)]
  have hk : penalty σ lam m τ F0 ≤ (2*lam/σ^2)*(m*τ^2) := by
    unfold penalty
    have hcoef : 0 ≤ lam/σ^2 * (m:ℝ) := by positivity
    calc
      _ ≤ lam/σ^2 * m * (τ^2+τ^2) := mul_le_mul_of_nonneg_left (by linarith) hcoef
      _ = _ := by ring
  have hlog : 4*(m:ℝ)*Real.log n ≤ (1/σ^2)*(m*τ^2) := by
    have hs : 4*Real.log n ≤ τ^2/σ^2 := by
      apply (le_div_iff₀ (by positivity : 0 < σ^2)).2
      linarith
    calc
      _ = (m:ℝ)*(4*Real.log n) := by ring
      _ ≤ (m:ℝ)*(τ^2/σ^2) := mul_le_mul_of_nonneg_left hs hm
      _ = _ := by ring
  have hA := mul_le_mul_of_nonneg_right ha (show 0 ≤ (m:ℝ)*τ^2 by positivity)
  have hB' := mul_le_mul_of_nonneg_right hB hb
  have hsum : penalty σ lam m τ F0 + 4*(m:ℝ)*Real.log n ≤
      ((1+2*lam)/σ^2)*(m*τ^2) := calc
    _ ≤ (2*lam/σ^2)*(m*τ^2) + (1/σ^2)*(m*τ^2) := add_le_add hk hlog
    _ = _ := by ring
  have hR : 0 ≤ (m:ℝ)*τ^2 := by positivity
  have hA' : ((1+2*lam)/σ^2)*(m*τ^2) ≤ M*(m*τ^2) := by
    have h := mul_le_mul_of_nonneg_right (show (1+2*lam)/σ^2 ≤ M by linarith) hR
    exact h
  have hB'' : (1+2*c σ lam)*b n ε ≤ M*b n ε-b n ε := by
    rw [add_mul, one_mul] at hB'
    linarith
  unfold gamma totalRate
  calc
    _ = (penalty σ lam m τ F0+4*(m:ℝ)*Real.log n-M*(m*τ^2)) +
        ((1+2*c σ lam)*b n ε-M*b n ε) := by ring
    _ ≤ 0 + (-b n ε) := add_le_add (by linarith [hsum.trans hA']) (by linarith)
    _ = _ := zero_add _

theorem log_tendsto : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem threshold_eventually (hσ : 0 < σ) (F0 : ℝ) (τ : ℕ → ℝ)
    (hτ : ∀ n : ℕ, 0 < n → 2*σ*Real.sqrt (Real.log n) ≤ τ n) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 0 < τ n ∧
      F0+σ*Real.sqrt (3*Real.log n) ≤ τ n ∧
      4*σ^2*Real.log n ≤ (τ n)^2 ∧ 4*F0^2 ≤ (τ n)^2 := by
  have hsqrt := Real.tendsto_sqrt_atTop.comp log_tendsto
  have hp : 0 < (2-Real.sqrt 3)*σ := by
    have hs : Real.sqrt 3 < 2 := by
      calc
        Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := by norm_num
    exact mul_pos (sub_pos.mpr hs) hσ
  have hcomp := hsqrt.const_mul_atTop hp
  have hcomp2 := hsqrt.const_mul_atTop (show 0 < 2*σ by positivity)
  filter_upwards [eventually_ge_atTop (2:ℕ), (tendsto_atTop.mp hcomp) F0,
    (tendsto_atTop.mp hcomp2) (2*|F0|+1)] with n hn h₁ h₂
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have h₃ := hτ n (by omega)
  change F0 ≤ (2-Real.sqrt 3)*σ*Real.sqrt (Real.log n) at h₁
  change 2*|F0|+1 ≤ 2*σ*Real.sqrt (Real.log n) at h₂
  have hpos : 0 < τ n := by nlinarith [abs_nonneg F0]
  refine ⟨hn,hpos,?_,?_,?_⟩
  · rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith
  · have hh := pow_le_pow_left₀ (show 0 ≤ 2*σ*Real.sqrt (Real.log n) by positivity) h₃ 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hlog] at hh
    norm_num at hh
    nlinarith
  · have hh := pow_le_pow_left₀ (show 0 ≤ 2*|F0| by positivity)
      (show 2*|F0| ≤ τ n by linarith) 2
    rw [mul_pow, sq_abs] at hh
    norm_num at hh
    exact hh

theorem noise_rate (n : ℕ) (hn : 2 ≤ n) :
    (n:ℝ≥0∞)* (2 * E (-(Real.sqrt (3*Real.log n))^2/2)) =
      2*E (-Real.log n/2) := by
  have hp : (0:ℝ) < n := by positivity
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  rw [Real.sq_sqrt (by positivity : 0 ≤ 3*Real.log n)]
  rw [show (n:ℝ≥0∞) = E (Real.log n) by simp [E, Real.exp_log hp]]
  rw [mul_left_comm, ← E_add]
  congr 2
  ring

theorem critical_pos (hσ : 0 < σ) (hlam : 0 < lam) : 0 < critical σ lam := by
  unfold critical
  have h : 0 < (1+2*lam)/σ^2 := by positivity
  linarith [le_max_left ((1+2*lam)/σ^2) (1+2*c σ lam)]

include hg hf0 in
/-- Theorem 1 (arXiv:2611.11582v1, p.7). Uniform expectation convergence is
    expressed by eventual bounds valid for every randomized contamination map. -/
theorem theorem1 (hσ : 0 < σ) (hlam : 0 < lam) (hlam' : lam < 1)
    {F0 η : ℝ} (hF0 : 0 < F0) (htruth : ∀ x, |f0 x| ≤ F0)
    (hη : η < 1)
    (m : ℕ → ℕ) (hm : ∀ n : ℕ, 0 < n → (m n:ℝ) ≤ η*n)
    (τ ε : ℕ → ℝ) (hτ : ∀ n : ℕ, 0 < n → 2*σ*Real.sqrt (Real.log n) ≤ τ n)
    (hε : ∀ n : ℕ, 0 < n → 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hεInf : Tendsto (fun n => b n (ε n)) atTop atTop)
    (hF : ∀ n, MeasurableSet (ball g f0 (ε n)))
    (hmass : ∀ n : ℕ, 0 < n → E (-b n (ε n)) ≤ prior (ball g f0 (ε n))) :
    ∃ M0 : ℝ, 0 < M0 ∧ ∀ M : ℝ, M0 ≤ M → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, ∀ (U : Type*) [MeasurableSpace U] (ν : Measure U)
        [IsProbabilityMeasure ν] (T : Sample X n × U → Sample X n),
      Measurable T → (∀ p, (changed p.1 (T p)).card ≤ m n) →
      (risk PX g f0 σ lam prior ν T (τ n)
        {f | M * radius n (m n) (τ n) (ε n) ≤ renyi PX σ f0 (g f) lam}).toReal ≤ δ := by
  let q := (1-η)*(1-lam)
  have hq : 0 < q := mul_pos (sub_pos.mpr hη) (sub_pos.mpr hlam')
  refine ⟨critical σ lam/q, div_pos (critical_pos σ lam hσ hlam) hq, ?_⟩
  intro M hM δ hδ
  let M' := q*M
  have hM' : critical σ lam ≤ M' := by
    have h := (div_le_iff₀ hq).mp hM
    simpa [M', mul_comm] using h
  have hMpos : 0 ≤ M' := (critical_pos σ lam hσ hlam).le.trans hM'
  have hC : 0 < c σ lam := by unfold c; positivity
  have h1 : Tendsto (fun n : ℕ => Real.exp (-b n (ε n))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hεInf)
  have h2 : Tendsto (fun n : ℕ => Real.exp (-c σ lam*b n (ε n))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp (hεInf.const_mul_atTop hC)).congr (fun n => by
      change -(c σ lam*b n (ε n)) = -c σ lam*b n (ε n)
      ring))
  have h3 : Tendsto (fun n : ℕ => 2*Real.exp (-Real.log n/2)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => Real.exp (-Real.log n/2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (log_tendsto.const_mul_atTop (show 0 < (1/2:ℝ) by norm_num))).congr (fun n => by
          change -((1/2:ℝ)*Real.log n) = -Real.log n/2
          ring))
    simpa using h.const_mul 2
  have hlim : Tendsto (fun n : ℕ => Real.exp (-b n (ε n)) +
      Real.exp (-c σ lam*b n (ε n)) + 2*Real.exp (-Real.log n/2)) atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  have hh : ∀ᶠ n : ℕ in atTop, ε n ≤ F0 :=
    (hε0.eventually (gt_mem_nhds hF0)).mono fun _ h => h.le
  filter_upwards [threshold_eventually σ hσ F0 τ hτ, hh,
    hlim.eventually (gt_mem_nhds hδ), (tendsto_atTop.mp log_tendsto) 1] with n hn hεF hlimn hlogn
  rcases hn with ⟨hn,hτpos,hτt,hτsq,hτF⟩
  intro U instU ν instν T hTmeas hT
  letI := instU
  letI := instν
  have hset : {f | M * radius n (m n) (τ n) (ε n) ≤ renyi PX σ f0 (g f) lam} =
      contractionSet PX g f0 σ lam n (m n) (τ n) (ε n) M' η := by
    ext f
    simp only [Set.mem_setOf_eq, contractionSet]
    change M * radius n (m n) (τ n) (ε n) ≤ renyi PX σ f0 (g f) lam ↔
      M'*radius n (m n) (τ n) (ε n) ≤ q*renyi PX σ f0 (g f) lam
    rw [show M'*radius n (m n) (τ n) (ε n) = q*(M*radius n (m n) (τ n) (ε n)) by
      unfold M'; ring, mul_le_mul_iff_of_pos_left hq]
  rw [hset]
  have ht : 1 ≤ Real.sqrt (3*Real.log n) := by
    calc
      1 = Real.sqrt 1 := by norm_num
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have hfin := contraction_finite PX g f0 σ lam prior hg hf0 hn hσ hlam hlam' hF0 htruth
    hη (hm n (by omega)) hMpos (hε n (by omega)).le hεF hτpos ht hτt (hF n) (hmass n (by omega)) ν T hT
  have hex := exponent_bound σ lam (n := n) (m := m n) hσ hlam (ε := ε n) hM' hτsq hτF
  have hbound := hfin.trans (add_le_add (add_le_add (E_mono hex) le_rfl) le_rfl)
  rw [noise_rate n hn] at hbound
  have hf : E (-b n (ε n)) + E (-c σ lam*b n (ε n)) + 2*E (-Real.log n/2) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨E_ne_top _, E_ne_top _⟩,
      ENNReal.mul_ne_top (by norm_num) (E_ne_top _)⟩
  refine (ENNReal.toReal_mono hf hbound).trans ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨E_ne_top _, E_ne_top _⟩)
    (ENNReal.mul_ne_top (by norm_num) (E_ne_top _)), ENNReal.toReal_add (E_ne_top _) (E_ne_top _),
    ENNReal.toReal_mul]
  simpa [E, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hlimn.le

end Asymptotic

theorem ball_measurable_of_continuous {X Θ : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [MeasurableSpace Θ]
    (g : Θ → X → ℝ) (f0 : X → ℝ) (hg : Measurable (Function.uncurry g))
    (hcont : ∀ f, Continuous (g f)) (h0 : Continuous f0) (ε : ℝ) :
    MeasurableSet (ball g f0 ε) := by
  obtain ⟨D,hD,hdense⟩ := TopologicalSpace.exists_countable_dense X
  letI : Countable D := hD.to_subtype
  have he : ball g f0 ε = ⋂ x : D, {f | |g f x.1 - f0 x.1| ≤ ε} := by
    ext f
    constructor
    · intro hf
      exact Set.mem_iInter.mpr fun x => hf x
    · intro hf x
      let C : Set X := {x | |g f x-f0 x| ≤ ε}
      have hc : IsClosed C := isClosed_le ((hcont f).sub h0).abs continuous_const
      have hDC : D ⊆ C := fun y hy => Set.mem_iInter.mp hf ⟨y,hy⟩
      have hh := (closure_mono hDC).trans hc.closure_subset
      rw [hdense.closure_eq] at hh
      exact hh (Set.mem_univ x)
  rw [he]
  apply MeasurableSet.iInter
  intro x
  have hm : Measurable (fun f : Θ => g f x.1) :=
    hg.comp (measurable_id.prodMk measurable_const)
  exact measurableSet_le (hm.sub_const _).abs measurable_const


/-- The posterior expectation under the pushforward law of the corrupted data. -/
theorem risk_eq_corrupt_expectation {X Θ U : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace U]
    (PX : Measure X) [IsProbabilityMeasure PX]
    (g : Θ → X → ℝ) (f0 : X → ℝ) (σ lam τ : ℝ)
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (hg : Measurable (Function.uncurry g)) (hlam : 0 ≤ lam)
    {n : ℕ} (ν : Measure U) (T : Sample X n × U → Sample X n)
    (hT : Measurable T) (S : Set Θ) :
    (risk PX g f0 σ lam prior ν T τ S).toReal =
      ∫ d', (posterior g σ lam τ prior d' S).toReal
        ∂((sampleLaw PX σ f0 n).prod ν).map T := by
  have hm := measurable_posterior g σ lam τ prior hg S (n := n)
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fun _ => ENNReal.toReal_nonneg)) hm.ennreal_toReal.aestronglyMeasurable]
  unfold risk
  congr 1
  rw [lintegral_map hm.ennreal_toReal.ennreal_ofReal hT]
  apply lintegral_congr
  intro p
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp)
    (posterior_le_one g σ lam τ prior hg hlam (T p) S))]

abbrev Design (d : ℕ) := Fin d → ℝ
abbrev PaperFunction (d : ℕ) := C(Design d, ℝ)

instance (d : ℕ) : MeasurableSpace (PaperFunction d) := borel _
instance (d : ℕ) : BorelSpace (PaperFunction d) := ⟨rfl⟩

def evalClass {d : ℕ} {F : Set (PaperFunction d)} (f : F) (x : Design d) : ℝ :=
  f.val x

theorem evalClass_measurable {d : ℕ} (F : Set (PaperFunction d)) :
    Measurable (Function.uncurry (evalClass (F := F))) := by
  have hc : Continuous (fun p : F × Design d => p.1.val p.2) :=
    (continuous_subtype_val.comp continuous_fst).eval continuous_snd
  exact hc.measurable

/-- Theorem 1 exactly in the paper's Gaussian random-design regression setting.
    The prior is a probability measure on an arbitrary class of continuous
    square-integrable functions and the truth is a member of that class.
    Convergence of the supremum over randomized adversaries is expressed
    by eventual bounds uniform in the auxiliary law and measurable map. -/
theorem theorem1_paper (d : ℕ) (PX : Measure (Design d)) [IsProbabilityMeasure PX]
    (F : Set (PaperFunction d)) (prior : Measure F) [IsProbabilityMeasure prior]
    (hL2 : ∀ f : F, MemLp (f.val : Design d → ℝ) 2 PX)
    (f0 : F) (σ lam F0 η : ℝ) (hσ : 0 < σ)
    (hlam : 0 < lam) (hlam' : lam < 1)
    (hF0 : 0 < F0) (htruth : ∀ x, |f0.val x| ≤ F0) (hη : η < 1)
    (m : ℕ → ℕ) (hm : ∀ n : ℕ, 0 < n → (m n : ℝ) ≤ η*n)
    (τ ε : ℕ → ℝ) (hτ : ∀ n : ℕ, 0 < n → 2*σ*Real.sqrt (Real.log n) ≤ τ n)
    (hε : ∀ n : ℕ, 0 < n → 0 < ε n)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hεInf : Tendsto (fun n : ℕ => (n:ℝ)*(ε n)^2) atTop atTop)
    (hmass : ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (Real.exp (-(n:ℝ)*(ε n)^2)) ≤
        prior {f | ∀ x, |f.val x-f0.val x| ≤ ε n}) :
    ∃ M0 : ℝ, 0 < M0 ∧ ∀ M : ℝ, M0 ≤ M → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n : ℕ in atTop, ∀ (U : Type*) [MeasurableSpace U] (ν : Measure U)
        [IsProbabilityMeasure ν] (T : Sample (Design d) n × U → Sample (Design d) n),
        Measurable T → (∀ p, (changed p.1 (T p)).card ≤ m n) →
        (∫ d', (posterior (evalClass (F:=F)) σ lam (τ n) prior d'
          {f | M * ((m n:ℝ)/n*(τ n)^2+(ε n)^2) ≤
            renyi PX σ f0.val (f.val : Design d → ℝ) lam}).toReal
          ∂((sampleLaw PX σ f0.val n).prod ν).map T) ≤ δ := by
  have hg := evalClass_measurable F
  have hf0 : Measurable (f0.val : Design d → ℝ) := f0.val.continuous.measurable
  have hF : ∀ n, MeasurableSet (ball (evalClass (F:=F)) (f0.val : Design d → ℝ) (ε n)) :=
    fun n => ball_measurable_of_continuous _ _ hg (fun f => f.val.continuous)
      f0.val.continuous _
  have hm' : ∀ n : ℕ, 0 < n → E (-b n (ε n)) ≤
    prior (ball (evalClass (F:=F)) (f0.val : Design d → ℝ) (ε n)) := by
    intro n hn
    unfold E b
    rw [← neg_mul]
    exact hmass n hn
  obtain ⟨M0,hM0,h⟩ := theorem1 PX (evalClass (F:=F)) (f0.val : Design d → ℝ)
    σ lam prior hg hf0 hσ hlam hlam' hF0 htruth hη m hm τ ε hτ hε hε0 hεInf hF hm'
  refine ⟨M0,hM0,?_⟩
  intro M hM δ hδ
  filter_upwards [h M hM δ hδ] with n hn
  intro U instU ν instν T hT hchanged
  letI := instU
  letI := instν
  rw [← risk_eq_corrupt_expectation PX (evalClass (F:=F)) (f0.val : Design d → ℝ)
    σ lam (τ n) prior hg hlam.le ν T hT]
  exact hn U ν T hT hchanged


end RobustGP

#print axioms RobustGP.theorem1
#print axioms RobustGP.theorem1_paper
