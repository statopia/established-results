import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open MeasureTheory Measure ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

abbrev SampleSpace : Type := Option ℕ → ℝ

def sampleFactor (μ₀ : Measure ℝ) : Option ℕ → Measure ℝ
  | none => (gaussianReal 0 1 : Measure ℝ)
  | some _ => μ₀

instance sampleFactor_instIsProbabilityMeasure (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (o : Option ℕ) : IsProbabilityMeasure (sampleFactor μ₀ o) := by
  cases o with
  | none =>
      change IsProbabilityMeasure (gaussianReal 0 1)
      infer_instance
  | some _ =>
      change IsProbabilityMeasure μ₀
      infer_instance

def sampleMeasure (μ₀ : Measure ℝ) : Measure SampleSpace :=
  Measure.infinitePi (sampleFactor μ₀)

lemma sampleMeasure_isProbability (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (sampleMeasure μ₀) := by
  unfold sampleMeasure
  infer_instance

def obs (i : ℕ) (ω : SampleSpace) : ℝ := ω (some i)

def standardNormal (ω : SampleSpace) : ℝ := ω none

lemma obs_hasLaw (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (i : ℕ) :
    HasLaw (obs i) μ₀ (sampleMeasure μ₀) := by
  have hmeas : Measurable (obs i) := measurable_pi_apply (some i)
  refine ⟨hmeas.aemeasurable, ?_⟩
  change (Measure.infinitePi (sampleFactor μ₀)).map (Function.eval (some i)) = μ₀
  rw [Measure.infinitePi_map_eval]
  rfl

lemma standardNormal_hasLaw (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    HasLaw standardNormal (gaussianReal 0 1) (sampleMeasure μ₀) := by
  have hmeas : Measurable standardNormal := measurable_pi_apply none
  refine ⟨hmeas.aemeasurable, ?_⟩
  change (Measure.infinitePi (sampleFactor μ₀)).map (Function.eval none) = gaussianReal 0 1
  rw [Measure.infinitePi_map_eval]
  rfl

lemma obs_iIndepFun (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    iIndepFun (fun i : ℕ => obs i) (sampleMeasure μ₀) := by
  haveI := sampleMeasure_isProbability μ₀
  unfold sampleMeasure obs
  let h := iIndepFun_infinitePi (P := sampleFactor μ₀)
    (X := fun (_ : Option ℕ) => (id : ℝ → ℝ)) (by intro _; exact measurable_id)
  exact h.precomp (g := fun i : ℕ => some i) (by intro a b h; exact Option.some.inj h)

lemma obs_measurePreserving (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (i : ℕ) :
    MeasurePreserving (obs i) (sampleMeasure μ₀) μ₀ :=
  (obs_hasLaw μ₀ i).measurePreserving (measurable_pi_apply (some i))

@[fun_prop]
lemma measurable_obs (i : ℕ) : Measurable (obs i) := measurable_pi_apply (some i)

def sampleMean (n : ℕ) (g : ℝ → ℝ) (ω : SampleSpace) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, g (obs (i : ℕ) ω)

lemma integral_comp_obs (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (g : ℝ → ℝ) (hg : Measurable g) (i : ℕ) :
    ∫ ω, g (obs i ω) ∂(sampleMeasure μ₀) = ∫ t, g t ∂μ₀ := by
  calc
    ∫ ω, g (obs i ω) ∂(sampleMeasure μ₀)
        = ∫ y, g y ∂((sampleMeasure μ₀).map (obs i)) := by
          exact (integral_map (measurable_obs i).aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ y, g y ∂μ₀ := by rw [(obs_hasLaw μ₀ i).map_eq]

lemma integrable_comp_obs (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℝ → ℝ} (hg : Integrable g μ₀) (i : ℕ) :
    Integrable (fun ω => g (obs i ω)) (sampleMeasure μ₀) :=
  (obs_measurePreserving μ₀ i).integrable_comp_of_integrable hg

lemma variance_comp_obs (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℝ → ℝ} (hg : AEMeasurable g μ₀) (i : ℕ) :
    variance (fun ω => g (obs i ω)) (sampleMeasure μ₀) = variance g μ₀ := by
  exact (obs_measurePreserving μ₀ i).variance_fun_comp hg

lemma variance_sampleMean (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg : MemLp g 2 μ₀) (n : ℕ) :
    variance (sampleMean n g) (sampleMeasure μ₀) = variance g μ₀ / (n : ℝ) := by
  letI := sampleMeasure_isProbability μ₀
  classical
  by_cases hn : n = 0
  · subst hn
    have hzero : sampleMean 0 g = fun _ => (0 : ℝ) := by
      funext ω
      simp [sampleMean]
    have hv : variance (fun _ : SampleSpace => (0 : ℝ)) (sampleMeasure μ₀) = 0 :=
      variance_zero (sampleMeasure μ₀)
    rw [hzero, hv]
    simp
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  let X : Fin n → SampleSpace → ℝ := fun i ω => g (obs (i : ℕ) ω)
  have hX_Lp : ∀ i : Fin n, MemLp (X i) 2 (sampleMeasure μ₀) := by
    intro i
    exact hg.comp_measurePreserving (obs_measurePreserving μ₀ (i : ℕ))
  have hX_indep : Set.Pairwise (↑(Finset.univ : Finset (Fin n)))
      (fun i j => X i ⟂ᵢ[sampleMeasure μ₀] X j) := by
    intro i _ j _ hij
    have hij' : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    exact (iIndepFun.comp (obs_iIndepFun μ₀) (fun _ : ℕ => g)
      (fun _ => hg_meas)).indepFun hij'
  have hsum : (∑ i : Fin n, X i) = fun ω => ∑ i : Fin n, g (obs (i : ℕ) ω) := by
    ext ω
    simp [X, Finset.sum_apply]
  have hvar_sum : variance (∑ i : Fin n, X i) (sampleMeasure μ₀) = ∑ i : Fin n, variance (X i) (sampleMeasure μ₀) :=
    IndepFun.variance_sum (fun i _ => hX_Lp i) hX_indep
  have hvar_each : ∀ i : Fin n, variance (X i) (sampleMeasure μ₀) = variance g μ₀ := by
    intro i
    exact (obs_measurePreserving μ₀ (i : ℕ)).variance_fun_comp hg_meas.aemeasurable
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  calc
    variance (sampleMean n g) (sampleMeasure μ₀)
        = variance (fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, g (obs (i : ℕ) ω))
            (sampleMeasure μ₀) := by
          rfl
    _ = ((n : ℝ)⁻¹) ^ 2 * variance (∑ i : Fin n, X i) (sampleMeasure μ₀) := by
          rw [variance_const_mul]
          rw [hsum]
    _ = ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, variance (X i) (sampleMeasure μ₀) := by
          rw [hvar_sum]
    _ = ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * variance g μ₀) := by
          congr 1
          rw [Finset.sum_congr rfl (fun i _ => hvar_each i), Finset.sum_const, hcard]
          simp
    _ = variance g μ₀ / (n : ℝ) := by
          field_simp [hnR]

lemma tendstoInMeasure_zero_of_sq_integral_tendsto_zero (μ₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] {X : ℕ → SampleSpace → ℝ}
    (hX2 : ∀ n, Integrable (fun ω => (X n ω) ^ 2) (sampleMeasure μ₀))
    (hint : Tendsto (fun n => ∫ ω, (X n ω) ^ 2 ∂(sampleMeasure μ₀)) atTop (𝓝 0)) :
    TendstoInMeasure (sampleMeasure μ₀) X atTop (fun _ => 0) := by
  letI := sampleMeasure_isProbability μ₀
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hbound : ∀ n,
      (sampleMeasure μ₀).real {ω | ε ≤ ‖X n ω‖} ≤
        (∫ ω, (X n ω) ^ 2 ∂(sampleMeasure μ₀)) / ε ^ 2 := by
    intro n
    have hnn : 0 ≤ᵐ[sampleMeasure μ₀] fun ω => (X n ω) ^ 2 :=
      ae_of_all _ fun _ => sq_nonneg _
    have hm := mul_meas_ge_le_integral_of_nonneg hnn (hX2 n) (ε ^ 2)
    have hset : {ω | ε ≤ ‖X n ω‖} = {ω | ε ^ 2 ≤ (X n ω) ^ 2} := by
      ext ω
      simp [Real.norm_eq_abs, sq_le_sq, abs_of_pos hε]
    rw [← hset] at hm
    exact (le_div_iff₀ hε2).2 (by rwa [mul_comm] at hm)
  have hbound' : ∀ n,
      (sampleMeasure μ₀).real {ω | ε ≤ ‖X n ω - (0 : ℝ)‖} ≤
        (∫ ω, (X n ω) ^ 2 ∂(sampleMeasure μ₀)) / ε ^ 2 := by
    intro n
    simpa using hbound n
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => measureReal_nonneg) hbound'
  simpa [div_eq_mul_inv] using hint.mul tendsto_const_nhds

lemma integral_sq_sampleMean_sub_mean (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_Lp : MemLp g 2 μ₀) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, (sampleMean n g ω - ∫ t, g t ∂μ₀) ^ 2 ∂(sampleMeasure μ₀) =
      variance g μ₀ / (n : ℝ) := by
  letI := sampleMeasure_isProbability μ₀
  have hX_Lp : MemLp (sampleMean n g) 2 (sampleMeasure μ₀) := by
    have hsum_Lp : ∀ i : Fin n, MemLp (fun ω => g (obs (i : ℕ) ω)) 2 (sampleMeasure μ₀) :=
      fun i => hg_Lp.comp_measurePreserving (obs_measurePreserving μ₀ (i : ℕ))
    have hsum : MemLp (fun ω => ∑ i : Fin n, g (obs (i : ℕ) ω)) 2 (sampleMeasure μ₀) := by
      simpa using memLp_finset_sum (Finset.univ : Finset (Fin n))
        (fun i _ => hsum_Lp i)
    exact hsum.const_mul (n : ℝ)⁻¹
  have hmean_eq : ∫ ω, sampleMean n g ω ∂(sampleMeasure μ₀) = ∫ t, g t ∂μ₀ := by
    simp only [sampleMean, integral_const_mul]
    have hsum : ∫ ω, (∑ i : Fin n, g (obs (i : ℕ) ω)) ∂(sampleMeasure μ₀) =
        ∑ i : Fin n, ∫ ω, g (obs (i : ℕ) ω) ∂(sampleMeasure μ₀) := by
      rw [integral_finset_sum]
      intro i _
      exact MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2)
        (hg_Lp.comp_measurePreserving (obs_measurePreserving μ₀ (i : ℕ)))
    rw [hsum]
    simp_rw [integral_comp_obs μ₀ g hg_meas]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp [hnR]
  rw [← hmean_eq]
  have hmeas_sample : Measurable (sampleMean n g) := by
    unfold sampleMean
    fun_prop
  rw [← variance_eq_integral hmeas_sample.aemeasurable]
  exact variance_sampleMean μ₀ hg_meas hg_Lp n

lemma integral_sampleMean (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_Lp : MemLp g 2 μ₀) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, sampleMean n g ω ∂(sampleMeasure μ₀) = ∫ t, g t ∂μ₀ := by
  letI := sampleMeasure_isProbability μ₀
  simp only [sampleMean, integral_const_mul]
  have hsum : ∫ ω, (∑ i : Fin n, g (obs (i : ℕ) ω)) ∂(sampleMeasure μ₀) =
      ∑ i : Fin n, ∫ ω, g (obs (i : ℕ) ω) ∂(sampleMeasure μ₀) := by
    rw [integral_finset_sum]
    intro i _
    exact MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2)
      (hg_Lp.comp_measurePreserving (obs_measurePreserving μ₀ (i : ℕ)))
  rw [hsum]
  simp_rw [integral_comp_obs μ₀ g hg_meas]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp [hnR]

lemma integral_sq_sampleMean_sub_const (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_Lp : MemLp g 2 μ₀) {n : ℕ} (hn : n ≠ 0)
    (m : ℝ) :
    ∫ ω, (sampleMean n g ω - m) ^ 2 ∂(sampleMeasure μ₀) =
      variance g μ₀ / (n : ℝ) + (∫ t, g t ∂μ₀ - m) ^ 2 := by
  letI := sampleMeasure_isProbability μ₀
  let μ₀' := ∫ t, g t ∂μ₀
  let X : SampleSpace → ℝ := sampleMean n g
  have hX_Lp : MemLp X 2 (sampleMeasure μ₀) := by
    have hsum_Lp : ∀ i : Fin n, MemLp (fun ω => g (obs (i : ℕ) ω)) 2 (sampleMeasure μ₀) :=
      fun i => hg_Lp.comp_measurePreserving (obs_measurePreserving μ₀ (i : ℕ))
    have hsum : MemLp (fun ω => ∑ i : Fin n, g (obs (i : ℕ) ω)) 2 (sampleMeasure μ₀) := by
      simpa using memLp_finset_sum (Finset.univ : Finset (Fin n))
        (fun i _ => hsum_Lp i)
    exact hsum.const_mul (n : ℝ)⁻¹
  have hX_ex : Integrable X (sampleMeasure μ₀) := hX_Lp.integrable (by norm_num)
  have hdiff_all : Integrable (fun ω => X ω - μ₀') (sampleMeasure μ₀) :=
    hX_ex.sub (integrable_const μ₀')
  have hdiff_sq : Integrable (fun ω => (X ω - μ₀') ^ 2) (sampleMeasure μ₀) :=
    (memLp_two_iff_integrable_sq (hX_Lp.sub (memLp_const μ₀')).1).mp
      (hX_Lp.sub (memLp_const μ₀'))
  have hdiff_mean : ∫ ω, (X ω - μ₀') ∂(sampleMeasure μ₀) = 0 := by
    rw [integral_sub hX_ex (integrable_const μ₀'), integral_const]
    have hmean := integral_sampleMean μ₀ hg_meas hg_Lp hn
    rw [hmean]
    simp [μ₀']
  have hcross : Integrable (fun ω => 2 * (μ₀' - m) * (X ω - μ₀')) (sampleMeasure μ₀) :=
    hdiff_all.const_mul _
  have hconst : Integrable (fun _ : SampleSpace => (μ₀' - m) ^ 2) (sampleMeasure μ₀) :=
    integrable_const _
  have hsum_int : Integrable (fun ω =>
      (X ω - μ₀') ^ 2 + 2 * (μ₀' - m) * (X ω - μ₀') + (μ₀' - m) ^ 2)
      (sampleMeasure μ₀) :=
    (hdiff_sq.add hcross).add hconst
  have hpt : (fun ω => (X ω - m) ^ 2) = fun ω =>
      (X ω - μ₀') ^ 2 + 2 * (μ₀' - m) * (X ω - μ₀') + (μ₀' - m) ^ 2 := by
    funext ω
    ring
  rw [hpt]
  rw [integral_add
    (f := fun ω => (X ω - μ₀') ^ 2 + 2 * (μ₀' - m) * (X ω - μ₀'))
    (g := fun _ => (μ₀' - m) ^ 2) (hdiff_sq.add hcross) hconst]
  rw [integral_add (f := fun ω => (X ω - μ₀') ^ 2)
    (g := fun ω => 2 * (μ₀' - m) * (X ω - μ₀')) hdiff_sq hcross,
    integral_const_mul, hdiff_mean]
  have hconst_int : ∫ _ : SampleSpace, (μ₀' - m) ^ 2 ∂(sampleMeasure μ₀) = (μ₀' - m) ^ 2 := by
    simp
  rw [hconst_int]
  have hsquare := integral_sq_sampleMean_sub_mean μ₀ hg_meas hg_Lp hn
  have hsquare' : ∫ ω, (X ω - μ₀') ^ 2 ∂(sampleMeasure μ₀) = variance g μ₀ / (n : ℝ) := hsquare
  rw [hsquare']
  ring

lemma tendstoInMeasure_sampleMean_sub_mean (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    {g : ℕ → ℝ → ℝ} (hg_meas : ∀ n, Measurable (g n))
    (hg_Lp : ∀ n, MemLp (g n) 2 μ₀)
    {ns : ℕ → ℕ} (hns_pos : ∀ n, 0 < ns n)
    (hvar : Tendsto (fun n => variance (g n) μ₀ / (ns n : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure (sampleMeasure μ₀)
      (fun n ω => sampleMean (ns n) (g n) ω - ∫ t, g n t ∂μ₀) atTop (fun _ => 0) := by
  letI := sampleMeasure_isProbability μ₀
  apply tendstoInMeasure_zero_of_sq_integral_tendsto_zero μ₀
  · intro n
    have hmean_Lp : MemLp (fun ω => sampleMean (ns n) (g n) ω) 2 (sampleMeasure μ₀) := by
      have hsum_Lp : ∀ i : Fin (ns n), MemLp (fun ω => g n (obs (i : ℕ) ω)) 2 (sampleMeasure μ₀) :=
        fun i => (hg_Lp n).comp_measurePreserving (obs_measurePreserving μ₀ (i : ℕ))
      have hsum : MemLp (fun ω => ∑ i : Fin (ns n), g n (obs (i : ℕ) ω)) 2 (sampleMeasure μ₀) := by
        simpa using memLp_finset_sum (Finset.univ : Finset (Fin (ns n)))
          (fun i _ => hsum_Lp i)
      exact hsum.const_mul (ns n : ℝ)⁻¹
    have hX_Lp : MemLp (fun ω => sampleMean (ns n) (g n) ω - ∫ t, g n t ∂μ₀) 2 (sampleMeasure μ₀) :=
      hmean_Lp.sub (memLp_const _)
    have hX2 := (memLp_two_iff_integrable_sq hX_Lp.1).mp hX_Lp
    exact hX2
  · have heq : (fun n => ∫ ω,
        (sampleMean (ns n) (g n) ω - ∫ t, g n t ∂μ₀) ^ 2 ∂(sampleMeasure μ₀)) =
        fun n => variance (g n) μ₀ / (ns n : ℝ) := by
      funext n
      exact integral_sq_sampleMean_sub_mean μ₀ (hg_meas n) (hg_Lp n)
        (Nat.ne_of_gt (hns_pos n))
    rw [heq]
    exact hvar

def polyVec (p : ℕ) (u : ℝ) : Fin (p + 1) → ℝ :=
  fun j ↦ u ^ (j : ℕ)

def unitVec (p v : ℕ) : Fin (p + 1) → ℝ :=
  fun j ↦ if (j : ℕ) = v then 1 else 0

def polyOfVec (p : ℕ) (v : Fin (p + 1) → ℝ) : Polynomial ℝ :=
  ∑ i : Fin (p + 1), Polynomial.monomial (i : ℕ) (v i)

lemma eval_polyOfVec (p : ℕ) (v : Fin (p + 1) → ℝ) (u : ℝ) :
    (polyOfVec p v).eval u = ∑ i : Fin (p + 1), v i * u ^ (i : ℕ) := by
  simp [polyOfVec, Polynomial.eval_finset_sum, Polynomial.eval_monomial]

lemma polyOfVec_ne_zero {p : ℕ} {v : Fin (p + 1) → ℝ} (hv : v ≠ 0) :
    polyOfVec p v ≠ 0 := by
  intro h
  apply hv
  funext i
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff (i : ℕ)) h
  simp only [polyOfVec, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro j _ hji
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h' => hji (Fin.ext h')
    simp [hne]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

lemma unitVec_dotProduct {p v : ℕ} (w : Fin (p + 1) → ℝ) (hv : v < p + 1) :
    unitVec p v ⬝ᵥ w = w ⟨v, hv⟩ := by
  rw [dotProduct, Finset.sum_eq_single ⟨v, hv⟩]
  · simp [unitVec]
  · intro b _ hb
    have hbv : (b : ℕ) ≠ v := fun h => hb (Fin.ext h)
    simp [unitVec, hbv]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma dotProduct_unitVec {p v : ℕ} (w : Fin (p + 1) → ℝ) (hv : v < p + 1) :
    w ⬝ᵥ unitVec p v = w ⟨v, hv⟩ := by
  rw [dotProduct, Finset.sum_eq_single ⟨v, hv⟩]
  · simp [unitVec]
  · intro b _ hb
    have hbv : (b : ℕ) ≠ v := fun h => hb (Fin.ext h)
    simp [unitVec, hbv]
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma dotProduct_polyVec {p : ℕ} (v : Fin (p + 1) → ℝ) (u : ℝ) :
    v ⬝ᵥ polyVec p u = (polyOfVec p v).eval u := by
  simp [dotProduct, polyVec, eval_polyOfVec]

lemma polyVec_dotProduct {p : ℕ} (v : Fin (p + 1) → ℝ) (u : ℝ) :
    polyVec p u ⬝ᵥ v = (polyOfVec p v).eval u := by
  simp [dotProduct, polyVec, eval_polyOfVec, mul_comm]

inductive PointType where
  | interior
  | lower
  | upper
  deriving DecidableEq

def kernelRegion (pt : PointType) (c : ℝ) : ℝ × ℝ :=
  match pt with
  | .interior => (-1, 1)
  | .lower => (-c, 1)
  | .upper => (-1, c)

def intervalBounds (pt : PointType) (c : ℝ) : ℝ × ℝ := kernelRegion pt c

def densityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (f t))

structure DGP (p : ℕ) where
  xL : ℝ
  xU : ℝ
  hxLxU : xL < xU
  f : ℝ → ℝ
  F : ℝ → ℝ
  hf_meas : Measurable f
  hf_nonneg : ∀ t, 0 ≤ f t
  hf_support : ∀ t, (t < xL ∨ xU < t) → f t = 0
  hf_integrable : Integrable f volume
  hprob : IsProbabilityMeasure (densityMeasure f)
  hF_eq : ∀ t, F t = (densityMeasure f).real (Set.Iic t)
  hF_smooth : ContDiffOn ℝ (p + 1) F (Set.Icc xL xU)
  hf_deriv : ∀ t ∈ Set.Icc xL xU, f t = derivWithin F (Set.Icc xL xU) t
  hf_pos : ∀ t ∈ Set.Icc xL xU, 0 < f t

def EvaluationSequence {p : ℕ} (d : DGP p) (pt : PointType) (c : ℝ)
    (h x : ℕ → ℝ) : Prop :=
  match pt with
  | .interior =>
      ∀ᶠ n in Filter.atTop, x n ∈ Set.Icc (d.xL + h n) (d.xU - h n)
  | .lower =>
      ∀ᶠ n in Filter.atTop, x n = d.xL + c * h n ∧ x n + h n ≤ d.xU
  | .upper =>
      ∀ᶠ n in Filter.atTop, x n = d.xU - c * h n ∧ d.xL ≤ x n - h n

namespace DGP
variable {p : ℕ} (d : DGP p)

lemma measurable_F : Measurable d.F := by
  letI := d.hprob
  have hcdf : d.F = fun t => ProbabilityTheory.cdf (densityMeasure d.f) t := by
    funext t
    rw [d.hF_eq, ProbabilityTheory.cdf_eq_real]
  rw [hcdf]
  exact (ProbabilityTheory.cdf (densityMeasure d.f)).mono.measurable

lemma F_nonneg (t : ℝ) : 0 ≤ d.F t := by
  rw [d.hF_eq]
  exact measureReal_nonneg

lemma F_le_one (t : ℝ) : d.F t ≤ 1 := by
  letI := d.hprob
  rw [d.hF_eq]
  simpa using measureReal_mono (μ := densityMeasure d.f) (Set.subset_univ (Set.Iic t))

lemma F_mono : Monotone d.F := by
  letI := d.hprob
  intro s t hst
  rw [d.hF_eq, d.hF_eq]
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hst)

lemma continuousOn_F : ContinuousOn d.F (Set.Icc d.xL d.xU) :=
  d.hF_smooth.continuousOn

lemma uniqueDiffOn_support : UniqueDiffOn ℝ (Set.Icc d.xL d.xU) :=
  uniqueDiffOn_Icc d.hxLxU

lemma continuousOn_f : ContinuousOn d.f (Set.Icc d.xL d.xU) := by
  have hcont : ContinuousOn (derivWithin d.F (Set.Icc d.xL d.xU))
      (Set.Icc d.xL d.xU) := by
    apply d.hF_smooth.continuousOn_derivWithin d.uniqueDiffOn_support
    exact_mod_cast Nat.succ_pos p
  exact hcont.congr (fun t ht => d.hf_deriv t ht)

lemma densityIntegral (g : ℝ → ℝ) :
    ∫ t, g t ∂(densityMeasure d.f) = ∫ t, d.f t * g t ∂volume := by
  have h_meas : Measurable (fun t : ℝ => ENNReal.ofReal (d.f t)) :=
    d.hf_meas.ennreal_ofReal
  have h_fin : ∀ᵐ t ∂(volume : Measure ℝ), ENNReal.ofReal (d.f t) < ∞ :=
    Eventually.of_forall (fun t => ENNReal.ofReal_lt_top)
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul h_meas h_fin g]
  simp_rw [ENNReal.toReal_ofReal (d.hf_nonneg _), smul_eq_mul]

lemma integral_f_eq_one : ∫ t, d.f t ∂volume = 1 := by
  letI := d.hprob
  have h := d.densityIntegral (fun _ => (1 : ℝ))
  simpa using h.symm

lemma F_eq_integral_Iic (s : ℝ) :
    d.F s = ∫ t, (if t ≤ s then (1 : ℝ) else 0) * d.f t ∂volume := by
  have h := d.densityIntegral (fun t => if t ≤ s then (1 : ℝ) else 0)
  have hind : (∫ t, (if t ≤ s then (1 : ℝ) else 0) ∂(densityMeasure d.f)) =
      (densityMeasure d.f).real (Set.Iic s) := by
    have hfun : (fun t : ℝ => if t ≤ s then (1 : ℝ) else 0) =
        (Set.Iic s).indicator (fun _ => (1 : ℝ)) := by
      funext t
      simp [Set.indicator]
    rw [hfun]
    simpa using (integral_indicator_one (μ := densityMeasure d.f) measurableSet_Iic).symm
  calc
    d.F s = (densityMeasure d.f).real (Set.Iic s) := d.hF_eq s
    _ = ∫ t, (if t ≤ s then (1 : ℝ) else 0) ∂(densityMeasure d.f) := hind.symm
    _ = ∫ t, d.f t * (if t ≤ s then (1 : ℝ) else 0) ∂volume := h
    _ = ∫ t, (if t ≤ s then (1 : ℝ) else 0) * d.f t ∂volume := by
          apply integral_congr_ae
          filter_upwards with t
          ring

lemma F_eq_zero_of_lt {s : ℝ} (hs : s < d.xL) : d.F s = 0 := by
  rw [d.F_eq_integral_Iic]
  have hzero : (fun t => (if t ≤ s then (1 : ℝ) else 0) * d.f t) = fun _ => 0 := by
    funext t
    by_cases hts : t ≤ s
    · have htxL : t < d.xL := lt_of_le_of_lt hts hs
      simp [hts, d.hf_support t (Or.inl htxL)]
    · simp [hts]
  rw [hzero, integral_zero]

lemma F_eq_one_of_ge {s : ℝ} (hs : d.xU ≤ s) : d.F s = 1 := by
  rw [d.F_eq_integral_Iic]
  have hfun : (fun t => (if t ≤ s then (1 : ℝ) else 0) * d.f t) = d.f := by
    funext t
    by_cases hts : t ≤ s
    · simp [hts]
    · have hxUt : d.xU < t := lt_of_le_of_lt hs (lt_of_not_ge hts)
      simp [hts, d.hf_support t (Or.inr hxUt)]
  rw [hfun, d.integral_f_eq_one]

lemma integrable_indicator_mul_f (s : ℝ) :
    Integrable (fun t => (if t ≤ s then (1 : ℝ) else 0) * d.f t) volume := by
  have hind_meas : AEStronglyMeasurable (fun t : ℝ => if t ≤ s then (1 : ℝ) else 0) volume :=
    (measurable_const.ite measurableSet_Iic measurable_const).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ),
      ‖(if t ≤ s then (1 : ℝ) else 0)‖ ≤ 1 :=
    Eventually.of_forall (fun t => by
      by_cases hts : t ≤ s <;> simp [hts])
  exact d.hf_integrable.bdd_mul hind_meas hbound

lemma integral_indicator_sub_F_zero (s : ℝ) :
    ∫ t, ((if t ≤ s then (1 : ℝ) else 0) - d.F s) * d.f t ∂volume = 0 := by
  have hsplit : (fun t => ((if t ≤ s then (1 : ℝ) else 0) - d.F s) * d.f t) =
      fun t => (if t ≤ s then (1 : ℝ) else 0) * d.f t - d.F s * d.f t := by
    funext t
    ring
  rw [hsplit]
  have hint1 : Integrable (fun t => (if t ≤ s then (1 : ℝ) else 0) * d.f t) volume :=
    d.integrable_indicator_mul_f s
  have hint2 : Integrable (fun t => d.F s * d.f t) volume := d.hf_integrable.const_mul (d.F s)
  rw [integral_sub hint1 hint2, integral_const_mul, d.integral_f_eq_one, d.F_eq_integral_Iic]
  ring

def derivAt (x : ℝ) (k : ℕ) : ℝ :=
  iteratedDerivWithin k d.F (Set.Icc d.xL d.xU) x

lemma derivAt_zero (x : ℝ) : d.derivAt x 0 = d.F x := by
  simp [derivAt]

lemma derivAt_one {x : ℝ} (hx : x ∈ Set.Icc d.xL d.xU) : d.derivAt x 1 = d.f x := by
  have h := d.hf_deriv x hx
  simpa [derivAt, iteratedDerivWithin_one, h]

lemma continuousOn_derivAt (m : ℕ) (hm : m ≤ p + 1) :
    ContinuousOn (iteratedDerivWithin m d.F (Set.Icc d.xL d.xU)) (Set.Icc d.xL d.xU) :=
  d.hF_smooth.continuousOn_iteratedDerivWithin (by exact_mod_cast hm) d.uniqueDiffOn_support

lemma iteratedDerivWithin_eq_moving {k : ℕ} (hk : k ≤ p + 1)
    {x t : ℝ} (hx : x ∈ Set.Icc d.xL d.xU) (ht : t ∈ Set.Icc d.xL d.xU) (hxt : x ≠ t) :
    iteratedDerivWithin k d.F (Set.Icc d.xL d.xU) x =
      iteratedDerivWithin k d.F (Set.Icc (min x t) (max x t)) x := by
  have hminmax : min x t < max x t := by
    rcases lt_or_gt_of_ne hxt with hlt | hgt
    · simp [min_eq_left hlt.le, max_eq_right hlt.le, hlt]
    · simp [min_eq_right hgt.le, max_eq_left hgt.le, hgt]
  have hsupport_unique : UniqueDiffOn ℝ (Set.Icc d.xL d.xU) := d.uniqueDiffOn_support
  have hmoving_unique : UniqueDiffOn ℝ (Set.Icc (min x t) (max x t)) := uniqueDiffOn_Icc hminmax
  rcases lt_trichotomy x d.xL with hxlt | hxeqL | hxgtL
  · exact False.elim (not_lt_of_ge hx.1 hxlt)
  · -- lower boundary
    have hxL : x = d.xL := hxeqL
    have ht_gt : d.xL < t := by
      have hle : d.xL ≤ t := ht.1
      exact lt_of_le_of_ne hle (fun h => hxt (by rw [hxL, h]))
    let u : Set ℝ := Set.Icc (d.xL - 1) t
    have hmem_u : u ∈ 𝓝[Set.Icc d.xL d.xU] x := by
      let ε : ℝ := min 1 ((t - d.xL) / 2)
      have hε : 0 < ε := lt_min zero_lt_one (half_pos (sub_pos.mpr ht_gt))
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hε2 : ε ≤ (t - d.xL) / 2 := min_le_right _ _
      have hball : Metric.ball x ε ∈ 𝓝[Set.Icc d.xL d.xU] x :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)
      refine mem_of_superset hball ?_
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hy_abs : |y - x| < ε := hy
      have hy_lower : d.xL - 1 ≤ y := by
        have : -(ε) < y - x := (abs_lt.mp hy_abs).1
        dsimp [ε] at this
        nlinarith
      have hy_upper : y ≤ t := by
        have : y - x < ε := (abs_lt.mp hy_abs).2
        dsimp [ε] at this
        nlinarith
      exact ⟨hy_lower, hy_upper⟩
    have hinter : Set.Icc d.xL d.xU ∩ u = Set.Icc (min x t) (max x t) := by
      ext y
      simp only [Set.mem_inter_iff, u, Set.mem_Icc]
      constructor
      · rintro ⟨⟨hyL, hyU⟩, hyl, hyt⟩
        have hyLx : d.xL ≤ y := hyL
        have hyt' : y ≤ t := hyt
        rw [← hxL] at hyLx
        have hmin : min x t = x := min_eq_left (by linarith [hyLx, hyt', hxL])
        have hmax : max x t = t := max_eq_right (by linarith [hyLx, hyt', hxL])
        simp [hmin, hmax, hyLx, hyt']
      · rintro ⟨hymin, hymax⟩
        have ht_le : t ≤ d.xU := ht.2
        have hmin : min x t = x := min_eq_left (by rw [hxL]; exact ht_gt.le)
        have hmax : max x t = t := max_eq_right (by rw [hxL]; exact ht_gt.le)
        simp only [hmin] at hymin
        simp only [hmax] at hymax
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hxL] at hymin; exact hymin
        · exact le_trans hymax ht_le
        · rw [hxL] at hymin; linarith
        · exact hymax
    have hcongrF := iteratedFDerivWithin_inter' (𝕜 := ℝ) (E := ℝ) (x := x)
      (s := Set.Icc d.xL d.xU) (u := u) (n := k) (f := d.F) hmem_u
    have hcongrF' : iteratedFDerivWithin ℝ k d.F (Set.Icc (min x t) (max x t)) x =
        iteratedFDerivWithin ℝ k d.F (Set.Icc d.xL d.xU) x := by
      rw [← hinter]
      exact hcongrF
    rw [iteratedDerivWithin, iteratedDerivWithin, hcongrF']
  · by_cases hxU : x = d.xU
    · -- upper boundary
      have ht_lt : t < d.xU := by
        have hle : t ≤ d.xU := ht.2
        exact lt_of_le_of_ne hle (fun h => hxt (by rw [hxU, h]))
      let u : Set ℝ := Set.Icc t (d.xU + 1)
      have hmem_u : u ∈ 𝓝[Set.Icc d.xL d.xU] x := by
        let ε : ℝ := min 1 ((d.xU - t) / 2)
        have hε : 0 < ε := lt_min zero_lt_one (half_pos (sub_pos.mpr ht_lt))
        have hε1 : ε ≤ 1 := min_le_left _ _
        have hε2 : ε ≤ (d.xU - t) / 2 := min_le_right _ _
        have hball : Metric.ball x ε ∈ 𝓝[Set.Icc d.xL d.xU] x :=
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)
        refine mem_of_superset hball ?_
        intro y hy
        rw [Metric.mem_ball, Real.dist_eq] at hy
        have hy_abs : |y - x| < ε := hy
        have hy_lower : t ≤ y := by
          have : -(ε) < y - x := (abs_lt.mp hy_abs).1
          dsimp [ε] at this
          nlinarith
        have hy_upper : y ≤ d.xU + 1 := by
          have : y - x < ε := (abs_lt.mp hy_abs).2
          dsimp [ε] at this
          nlinarith
        exact ⟨hy_lower, hy_upper⟩
      have hinter : Set.Icc d.xL d.xU ∩ u = Set.Icc (min x t) (max x t) := by
        ext y
        simp only [Set.mem_inter_iff, u, Set.mem_Icc]
        have hxt_lt : t < x := by rwa [hxU]
        have hmin : min x t = t := min_eq_right hxt_lt.le
        have hmax : max x t = x := max_eq_left hxt_lt.le
        constructor
        · rintro ⟨⟨hyL, hyU⟩, hyt, hyu⟩
          rw [hmin, hmax]
          exact ⟨hyt, by rw [hxU]; exact hyU⟩
        · rintro ⟨hyt, hymax⟩
          simp only [hmax] at hymax
          have hyt' : t ≤ y := by simpa [hmin] using hyt
          have hyxU : y ≤ d.xU := by rw [← hxU]; exact hymax
          refine ⟨⟨?_, hyxU⟩, hyt', ?_⟩
          · exact le_trans ht.1 hyt'
          · linarith
      have hcongrF := iteratedFDerivWithin_inter' (𝕜 := ℝ) (E := ℝ) (x := x)
        (s := Set.Icc d.xL d.xU) (u := u) (n := k) (f := d.F) hmem_u
      have hcongrF' : iteratedFDerivWithin ℝ k d.F (Set.Icc (min x t) (max x t)) x =
          iteratedFDerivWithin ℝ k d.F (Set.Icc d.xL d.xU) x := by
        rw [← hinter]
        exact hcongrF
      rw [iteratedDerivWithin, iteratedDerivWithin, hcongrF']
    · -- interior point
      have hxint : x ∈ Set.Ioo d.xL d.xU := ⟨hxgtL, lt_of_le_of_ne hx.2 hxU⟩
      have hnhds : Set.Icc d.xL d.xU ∈ 𝓝 x :=
        mem_of_superset (isOpen_Ioo.mem_nhds hxint) Set.Ioo_subset_Icc_self
      have hf : ContDiffAt ℝ k d.F x :=
        (d.hF_smooth.contDiffAt hnhds).of_le (by exact_mod_cast hk)
      calc
        iteratedDerivWithin k d.F (Set.Icc d.xL d.xU) x
            = iteratedDeriv k d.F x :=
              iteratedDerivWithin_eq_iteratedDeriv hsupport_unique hf hx
        _ = iteratedDerivWithin k d.F (Set.Icc (min x t) (max x t)) x :=
              (iteratedDerivWithin_eq_iteratedDeriv hmoving_unique hf (by
                rcases lt_or_gt_of_ne hxt with hlt | hgt
                · simp [hlt.le]
                · simp [hgt.le])).symm

lemma taylorWithinEval_support_eq_moving (p : ℕ) (d : DGP p)
    {x t : ℝ} (hx : x ∈ Set.Icc d.xL d.xU) (ht : t ∈ Set.Icc d.xL d.xU) (hxt : x ≠ t) :
    taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t =
      taylorWithinEval d.F p (Set.Icc (min x t) (max x t)) x t := by
  rw [taylor_within_apply, taylor_within_apply]
  apply Finset.sum_congr rfl
  intro k hk
  have hkp : k ≤ p + 1 := by
    rw [Finset.mem_range] at hk
    omega
  rw [d.iteratedDerivWithin_eq_moving hkp hx ht hxt]

lemma support_nonempty : (Set.Icc d.xL d.xU).Nonempty :=
  ⟨d.xL, le_rfl, d.hxLxU.le⟩

lemma support_compact : IsCompact (Set.Icc d.xL d.xU) := isCompact_Icc

lemma exists_f_pos_lower :
    ∃ m > 0, ∀ t ∈ Set.Icc d.xL d.xU, m ≤ d.f t := by
  obtain ⟨x₀, hx₀, hmin⟩ :=
    d.support_compact.exists_isMinOn d.support_nonempty d.continuousOn_f
  refine ⟨d.f x₀, d.hf_pos x₀ hx₀, ?_⟩
  intro t ht
  exact hmin ht

lemma exists_f_upper_bound :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc d.xL d.xU, d.f t ≤ M := by
  obtain ⟨x₀, hx₀, hmax⟩ :=
    d.support_compact.exists_isMaxOn d.support_nonempty d.continuousOn_f
  refine ⟨d.f x₀, d.hf_nonneg x₀, ?_⟩
  intro t ht
  exact hmax ht

lemma exists_f_abs_bound :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc d.xL d.xU, |d.f t| ≤ M := by
  obtain ⟨M, hM, hbound⟩ := d.exists_f_upper_bound
  refine ⟨M, hM, ?_⟩
  intro t ht
  rw [abs_of_nonneg (d.hf_nonneg t)]
  exact hbound t ht

lemma exists_derivAt_abs_bound (m : ℕ) (hm : m ≤ p + 1) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc d.xL d.xU, |d.derivAt t m| ≤ M := by
  have hcont : ContinuousOn (fun t => |d.derivAt t m|) (Set.Icc d.xL d.xU) :=
    (d.continuousOn_derivAt m hm).abs
  obtain ⟨x₀, hx₀, hmax⟩ :=
    d.support_compact.exists_isMaxOn d.support_nonempty hcont
  refine ⟨|d.derivAt x₀ m|, abs_nonneg _, ?_⟩
  intro t ht
  exact hmax ht

lemma lipschitz_derivAt (m : ℕ) (hm : m ≤ p) :
    ∃ L ≥ 0, ∀ x ∈ Set.Icc d.xL d.xU, ∀ y ∈ Set.Icc d.xL d.xU,
      |d.derivAt y m - d.derivAt x m| ≤ L * |y - x| := by
  obtain ⟨C, hC0, hC⟩ := d.exists_derivAt_abs_bound (m + 1) (by omega)
  have hdiff : DifferentiableOn ℝ (fun t => d.derivAt t m) (Set.Icc d.xL d.xU) := by
    simpa [DGP.derivAt] using
      (d.hF_smooth.differentiableOn_iteratedDerivWithin
        (n := ((p + 1 : ℕ) : WithTop ℕ∞))
        (by exact_mod_cast Nat.lt_succ_of_le hm) d.uniqueDiffOn_support)
  have hbound : ∀ t ∈ Set.Icc d.xL d.xU,
      ‖derivWithin (fun y => d.derivAt y m) (Set.Icc d.xL d.xU) t‖ ≤ C := by
    intro t ht
    have hder : derivWithin (fun y => d.derivAt y m) (Set.Icc d.xL d.xU) t =
        d.derivAt t (m + 1) := by
      simp [DGP.derivAt, iteratedDerivWithin_succ]
    rw [hder, Real.norm_eq_abs]
    exact hC t ht
  have hconv : Convex ℝ (Set.Icc d.xL d.xU) := convex_Icc d.xL d.xU
  refine ⟨C, hC0, ?_⟩
  intro x hx y hy
  have h := Convex.norm_image_sub_le_of_norm_derivWithin_le (𝕜 := ℝ)
    (f := fun t => d.derivAt t m) hdiff hbound hconv hx hy
  simpa [Real.norm_eq_abs] using h

lemma lipschitz_f (hp : 1 ≤ p) :
    ∃ L ≥ 0, ∀ x ∈ Set.Icc d.xL d.xU, ∀ y ∈ Set.Icc d.xL d.xU,
      |d.f y - d.f x| ≤ L * |y - x| := by
  obtain ⟨L, hL0, hL⟩ := d.lipschitz_derivAt 1 (by omega)
  refine ⟨L, hL0, ?_⟩
  intro x hx y hy
  have hx1 : d.derivAt x 1 = d.f x := d.derivAt_one hx
  have hy1 : d.derivAt y 1 = d.f y := d.derivAt_one hy
  simpa [hx1, hy1] using hL x hx y hy

end DGP

lemma iteratedDerivWithin_comp_neg (k : ℕ) (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) :
    iteratedDerivWithin k (fun y => f (-y)) s x =
      (-1 : ℝ) ^ k * iteratedDerivWithin k f (-s) (-x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
      have hfun : iteratedDerivWithin k (fun y => f (-y)) s =
          fun y => (-1 : ℝ) ^ k * iteratedDerivWithin k f (-s) (-y) := by
        funext y
        exact ih y
      have hder : derivWithin
          (fun y => (-1 : ℝ) ^ k * (fun z => iteratedDerivWithin k f (-s) z) (-y)) s x =
          (-1 : ℝ) ^ k * derivWithin
            (fun y => (fun z => iteratedDerivWithin k f (-s) z) (-y)) s x := by
        simpa [smul_eq_mul] using derivWithin_fun_const_smul' (𝕜 := ℝ) (s := s) (x := x)
          (f := fun y => (fun z => iteratedDerivWithin k f (-s) z) (-y)) ((-1 : ℝ) ^ k)
      rw [hfun, hder, derivWithin_comp_neg, pow_succ]
      ring

lemma taylorWithinEval_comp_neg (k : ℕ) (f : ℝ → ℝ) (s : Set ℝ) (x t : ℝ) :
    taylorWithinEval f k s x t =
      taylorWithinEval (fun y => f (-y)) k (-s) (-x) (-t) := by
  rw [taylor_within_apply, taylor_within_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDerivWithin_comp_neg]
  have hpow : (-t - (-x)) ^ i = (-1 : ℝ) ^ i * (t - x) ^ i := by
    have hbase : -t - (-x) = (-1 : ℝ) * (t - x) := by ring
    rw [hbase, mul_pow]
  rw [hpow]
  simp only [smul_eq_mul, neg_neg]
  have hsign : ((-1 : ℝ) ^ i) * ((-1 : ℝ) ^ i) = 1 := by
    rw [← pow_add]
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).2 ⟨i, by ring⟩
  calc
    (↑i.factorial)⁻¹ * (t - x) ^ i * iteratedDerivWithin i f s x
        = ((↑i.factorial)⁻¹ * (t - x) ^ i * iteratedDerivWithin i f s x) *
            (((-1 : ℝ) ^ i) * ((-1 : ℝ) ^ i)) := by rw [hsign, mul_one]
    _ = (↑i.factorial)⁻¹ * ((-1 : ℝ) ^ i * (t - x) ^ i) *
          ((-1 : ℝ) ^ i * iteratedDerivWithin i f s x) := by ring

def outerMat (p : ℕ) (u : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ polyVec p u i * polyVec p u j

lemma outerMat_mulVec (p : ℕ) (u : ℝ) (v : Fin (p + 1) → ℝ) :
    outerMat p u *ᵥ v = (polyVec p u ⬝ᵥ v) • polyVec p u := by
  ext i
  simp only [outerMat, Matrix.of_apply, Matrix.mulVec, Pi.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma dotProduct_outerMat (p : ℕ) (u : ℝ) (v w : Fin (p + 1) → ℝ) :
    v ⬝ᵥ (outerMat p u *ᵥ w) = (v ⬝ᵥ polyVec p u) * (polyVec p u ⬝ᵥ w) := by
  rw [outerMat_mulVec, dotProduct_smul, smul_eq_mul]
  ring

def kernelMomentMatrix (K : ℝ → ℝ) (p : ℕ) (pt : PointType) (c : ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦
    ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
      polyVec p u i * polyVec p u j * K u

def kernelBiasVec (K : ℝ → ℝ) (p : ℕ) (pt : PointType) (c : ℝ) : Fin (p + 1) → ℝ :=
  fun i ↦
    ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
      u ^ (p + 1) * polyVec p u i * K u

def kernelCovMatrix (K : ℝ → ℝ) (p : ℕ) (pt : PointType) (c : ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦
    ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
      ∫ v in (intervalBounds pt c).1..(intervalBounds pt c).2,
        min u v * polyVec p u i * polyVec p v j * K u * K v

def kernelSqMatrix (K : ℝ → ℝ) (p : ℕ) (pt : PointType) (c : ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦
    ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
      polyVec p u i * polyVec p u j * (K u) ^ 2

namespace DGP
variable {p : ℕ} (d : DGP p) (K : ℝ → ℝ)

def Amat (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  d.f x • kernelMomentMatrix K p pt c

def avec (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ) : Fin (p + 1) → ℝ :=
  (d.f x * d.derivAt x (p + 1) / ((p + 1).factorial : ℝ)) • kernelBiasVec K p pt c

def Bmat (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (d.f x) ^ 3 • kernelCovMatrix K p pt c

def biasScalar (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ) : ℝ :=
  unitVec p 1 ⬝ᵥ ((d.Amat K x pt c)⁻¹ *ᵥ (d.avec K x pt c))

def varianceScalar (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ) : ℝ :=
  let v := (d.Amat K x pt c)⁻¹ *ᵥ (unitVec p 1)
  v ⬝ᵥ ((d.Bmat K x pt c) *ᵥ v)

end DGP

def empiricalCDF (n : ℕ) (t : ℝ) (ω : SampleSpace) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, if obs (i : ℕ) ω ≤ t then (1 : ℝ) else 0

def gramSample (p : ℕ) (K : ℝ → ℝ) (n : ℕ) (h x : ℝ) (ω : SampleSpace) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n,
    let u := (obs (i : ℕ) ω - x) / h
    ((1 / h) * K u) • outerMat p u

def rhsSample (p : ℕ) (K : ℝ → ℝ) (n : ℕ) (h x : ℝ) (ω : SampleSpace) :
    Fin (p + 1) → ℝ :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n,
    let ti := obs (i : ℕ) ω
    let u := (ti - x) / h
    (((1 / h) * K u) * empiricalCDF n ti ω) • polyVec p u

def gammaHat (p : ℕ) (K : ℝ → ℝ) (n : ℕ) (h x : ℝ) (ω : SampleSpace) :
    Fin (p + 1) → ℝ :=
  (gramSample p K n h x ω)⁻¹ *ᵥ rhsSample p K n h x ω

def densityEstimator (p : ℕ) (K : ℝ → ℝ) (n : ℕ) (h x : ℝ) (ω : SampleSpace) : ℝ :=
  (unitVec p 1 ⬝ᵥ gammaHat p K n h x ω) / h

structure Kernel where
  K : ℝ → ℝ
  h_nonneg : ∀ u, 0 ≤ K u
  h_symm : ∀ u, K (-u) = K u
  h_support : ∀ u, u < -1 ∨ 1 < u → K u = 0
  h_cont : ContinuousOn K (Set.Icc (-1) 1)
  h_integral : ∫ u in (-1)..1, K u = 1

namespace Kernel
variable (hk : Kernel)

lemma measurable : Measurable hk.K := by
  classical
  have hpiece : hk.K = (Set.Icc (-1) 1).piecewise hk.K (fun _ => 0) := by
    funext u
    by_cases hu : u ∈ Set.Icc (-1) 1
    · simp [hu]
    · have hz : hk.K u = 0 := by
        apply hk.h_support
        have hu' : u < -1 ∨ 1 < u := by
          have hu_not : ¬ (-1 ≤ u ∧ u ≤ 1) := by simpa [Set.mem_Icc] using hu
          have := not_and_or.mp hu_not
          simpa [not_le] using this
        exact hu'
      simp [hu, hz]
  rw [hpiece]
  apply ContinuousOn.measurable_piecewise
  · exact hk.h_cont
  · simpa using continuousOn_const
  · exact measurableSet_Icc

lemma integral_neg_one_zero : ∫ u in (-1)..0, hk.K u = ∫ u in (0)..1, hk.K u := by
  calc
    ∫ u in (-1)..0, hk.K u = ∫ u in (-1)..0, hk.K (-u) := by
      apply intervalIntegral.integral_congr
      intro u _
      exact (hk.h_symm u).symm
    _ = ∫ u in (-(0 : ℝ))..(-(-1 : ℝ)), hk.K u := by
      simpa using (intervalIntegral.integral_comp_neg (f := hk.K) (a := (-1 : ℝ)) (b := 0))
    _ = ∫ u in (0)..1, hk.K u := by norm_num

lemma integral_zero_one : ∫ u in (0)..1, hk.K u = 1 / 2 := by
  have hcont : ContinuousOn hk.K (Set.Icc (-1 : ℝ) 1) := hk.h_cont
  have hneg : IntervalIntegrable hk.K volume (-1) 0 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine hcont.mono ?_
    intro u hu
    exact ⟨hu.1, by linarith [hu.2]⟩
  have hpos : IntervalIntegrable hk.K volume 0 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine hcont.mono ?_
    intro u hu
    exact ⟨by linarith [hu.1], hu.2⟩
  have hsplit : (∫ u in (-1)..1, hk.K u) = (∫ u in (-1)..(0 : ℝ), hk.K u) + ∫ u in (0)..1, hk.K u :=
    (intervalIntegral.integral_add_adjacent_intervals hneg hpos).symm
  have htwo : (2 : ℝ) * ∫ u in (0)..1, hk.K u = 1 := by
    calc
      (2 : ℝ) * ∫ u in (0)..1, hk.K u
          = (∫ u in (-1)..(0 : ℝ), hk.K u) + ∫ u in (0)..1, hk.K u := by
              rw [hk.integral_neg_one_zero]
              ring
      _ = ∫ u in (-1)..1, hk.K u := hsplit.symm
      _ = 1 := hk.h_integral
  linarith

lemma exists_pos_on_zero_one : ∃ u ∈ Set.Ioc (0 : ℝ) 1, 0 < hk.K u := by
  by_contra h
  push_neg at h
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ)] hk.K := Eventually.of_forall hk.h_nonneg
  have hint : IntervalIntegrable hk.K volume (0 : ℝ) 1 := by
    have hcont : ContinuousOn hk.K (Set.Icc (-1 : ℝ) 1) := hk.h_cont
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine hcont.mono ?_
    intro u hu
    exact ⟨by linarith [hu.1], hu.2⟩
  have hposint : 0 < ∫ u in (0)..1, hk.K u := by rw [hk.integral_zero_one]; norm_num
  have hsupp := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae hnonneg hint).mp hposint
  have hzero : volume (Function.support hk.K ∩ Set.Ioc (0 : ℝ) 1) = 0 := by
    have hempty : Function.support hk.K ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
      ext u
      constructor
      · intro hu
        have hkne : hk.K u ≠ 0 := Function.mem_support.mp hu.1
        have hkpos : 0 < hk.K u := lt_of_le_of_ne (hk.h_nonneg u) (Ne.symm hkne)
        have hle : hk.K u ≤ 0 := h u hu.2
        linarith
      · simp
    rw [hempty, measure_empty]
  exact hsupp.2.ne' hzero

lemma exists_pos_on_Ioo_zero_one : ∃ u ∈ Set.Ioo (0 : ℝ) 1, 0 < hk.K u := by
  obtain ⟨u₀, hu₀, hpos₀⟩ := hk.exists_pos_on_zero_one
  by_cases hu₀lt : u₀ < 1
  · exact ⟨u₀, ⟨hu₀.1, hu₀lt⟩, hpos₀⟩
  · have hu₀eq : u₀ = 1 := le_antisymm hu₀.2 (le_of_not_gt hu₀lt)
    have hpos₁ : 0 < hk.K 1 := by simpa [hu₀eq] using hpos₀
    have hcontAt : ContinuousWithinAt hk.K (Set.Icc (-1 : ℝ) 1) 1 :=
      hk.h_cont 1 ⟨by norm_num, le_rfl⟩
    obtain ⟨δ, hδpos, hδball⟩ :=
      (Metric.continuousWithinAt_iff.mp hcontAt) (hk.K 1 / 2) (half_pos hpos₁)
    let δ' : ℝ := min δ 1
    have hδ'pos : 0 < δ' := lt_min hδpos zero_lt_one
    have hδ'le : δ' ≤ δ := min_le_left δ 1
    have hδ'le1 : δ' ≤ 1 := min_le_right δ 1
    let u : ℝ := 1 - δ' / 2
    have huIoo : u ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor <;> dsimp [u] <;> nlinarith
    have huIcc : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [huIoo.1], huIoo.2.le⟩
    have hudist : dist u 1 < δ := by
      rw [Real.dist_eq]
      have habs : |u - 1| = δ' / 2 := by
        have : u - 1 = -(δ' / 2) := by dsimp [u]; ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      rw [habs]
      nlinarith
    have hclose := hδball huIcc hudist
    rw [Real.dist_eq] at hclose
    have hKposu : 0 < hk.K u := by
      have := (abs_lt.mp hclose).1
      linarith
    exact ⟨u, huIoo, hKposu⟩

end Kernel



lemma intervalBounds_lt (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) :
    (intervalBounds pt c).1 < (intervalBounds pt c).2 := by
  cases pt <;> simp [intervalBounds, kernelRegion] <;> linarith

namespace Kernel
variable (hk : Kernel)

lemma continuousOn_region (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ContinuousOn hk.K (Set.Icc (intervalBounds pt c).1 (intervalBounds pt c).2) := by
  have hcont : ContinuousOn hk.K (Set.Icc (-1 : ℝ) 1) := hk.h_cont
  cases pt with
  | interior => simpa [intervalBounds, kernelRegion] using hcont
  | lower =>
      refine hcont.mono ?_
      intro u hu
      simp only [intervalBounds, kernelRegion] at hu
      exact ⟨by linarith [hc1, hu.1], hu.2⟩
  | upper =>
      refine hcont.mono ?_
      intro u hu
      simp only [intervalBounds, kernelRegion] at hu
      exact ⟨hu.1, by linarith [hc1, hu.2]⟩

lemma integral_region_pos (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 < ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2, hk.K u := by
  cases pt with
  | interior =>
      simp [intervalBounds, kernelRegion, hk.h_integral]
  | lower =>
      have hcont := hk.continuousOn_region .lower c hc0 hc1
      simp only [intervalBounds, kernelRegion] at hcont
      have hneg : IntervalIntegrable hk.K volume (-c) 0 := by
        refine (hcont.mono ?_).intervalIntegrable_of_Icc (by linarith)
        intro u hu
        exact ⟨hu.1, by linarith [hu.2]⟩
      have hpos : IntervalIntegrable hk.K volume 0 1 := by
        refine (hcont.mono ?_).intervalIntegrable_of_Icc (by norm_num)
        intro u hu
        exact ⟨by linarith [hc0, hu.1], hu.2⟩
      have hsplit : (∫ u in (-c)..(1 : ℝ), hk.K u) =
          (∫ u in (-c)..(0 : ℝ), hk.K u) + ∫ u in (0)..1, hk.K u :=
        (intervalIntegral.integral_add_adjacent_intervals hneg hpos).symm
      have hnonneg : 0 ≤ ∫ u in (-c)..(0 : ℝ), hk.K u :=
        intervalIntegral.integral_nonneg (by linarith) (fun u _ => hk.h_nonneg u)
      simp only [intervalBounds, kernelRegion]
      rw [hsplit, hk.integral_zero_one]
      linarith
  | upper =>
      have hcont := hk.continuousOn_region .upper c hc0 hc1
      simp only [intervalBounds, kernelRegion] at hcont
      have hneg : IntervalIntegrable hk.K volume (-1) 0 := by
        refine (hcont.mono ?_).intervalIntegrable_of_Icc (by norm_num)
        intro u hu
        exact ⟨hu.1, by linarith [hu.2, hc0]⟩
      have hpos : IntervalIntegrable hk.K volume 0 c := by
        refine (hcont.mono ?_).intervalIntegrable_of_Icc hc0
        intro u hu
        exact ⟨by linarith [hu.1], hu.2⟩
      have hsplit : (∫ u in (-1)..c, hk.K u) =
          (∫ u in (-1)..(0 : ℝ), hk.K u) + ∫ u in (0)..c, hk.K u :=
        (intervalIntegral.integral_add_adjacent_intervals hneg hpos).symm
      have hnegval : ∫ u in (-1)..(0 : ℝ), hk.K u = 1 / 2 := by
        rw [hk.integral_neg_one_zero, hk.integral_zero_one]
      have hnonneg : 0 ≤ ∫ u in (0)..c, hk.K u :=
        intervalIntegral.integral_nonneg hc0 (fun u _ => hk.h_nonneg u)
      simp only [intervalBounds, kernelRegion]
      rw [hsplit, hnegval]
      linarith

lemma integral_poly_sq_mul_pos (p : ℕ) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {v : Fin (p + 1) → ℝ} (hv : v ≠ 0) :
    0 < ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
      ((polyOfVec p v).eval u) ^ 2 * hk.K u := by
  classical
  set a := (intervalBounds pt c).1
  set b := (intervalBounds pt c).2
  have hab : a < b := intervalBounds_lt pt c hc0
  have hKint : 0 < ∫ u in a..b, hk.K u := by
    simpa [a, b] using hk.integral_region_pos pt c hc0 hc1
  have hKcont : ContinuousOn hk.K (Set.Icc a b) := by
    simpa [a, b] using hk.continuousOn_region pt c hc0 hc1
  have hintK : IntervalIntegrable hk.K volume a b := hKcont.intervalIntegrable_of_Icc hab.le
  have hKsupp_pos : 0 < volume (Function.support hk.K ∩ Set.Ioc a b) :=
    ((intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall hk.h_nonneg) hintK).mp hKint).2
  have hPne : polyOfVec p v ≠ 0 := polyOfVec_ne_zero hv
  have hGcont : ContinuousOn (fun u => ((polyOfVec p v).eval u) ^ 2 * hk.K u) (Set.Icc a b) := by
    exact (Polynomial.continuous (polyOfVec p v)).pow 2 |>.continuousOn.mul hKcont
  have hGnonneg : ∀ u ∈ Set.Ioc a b, 0 ≤ ((polyOfVec p v).eval u) ^ 2 * hk.K u := by
    intro u _
    exact mul_nonneg (sq_nonneg _) (hk.h_nonneg u)
  have hlt : ∃ c ∈ Set.Icc a b, 0 < ((polyOfVec p v).eval c) ^ 2 * hk.K c := by
    by_contra hnone
    push_neg at hnone
    have hsub : Function.support hk.K ∩ Set.Ioc a b ⊆ (polyOfVec p v).rootSet ℝ := by
      intro u hu
      have hKpos : 0 < hk.K u :=
        lt_of_le_of_ne (hk.h_nonneg u) (Ne.symm (Function.mem_support.mp hu.1))
      have hle : ((polyOfVec p v).eval u) ^ 2 * hk.K u ≤ 0 :=
        hnone u ⟨le_of_lt hu.2.1, hu.2.2⟩
      have hge : 0 ≤ ((polyOfVec p v).eval u) ^ 2 * hk.K u := mul_nonneg (sq_nonneg _) (hk.h_nonneg u)
      have hzero : ((polyOfVec p v).eval u) ^ 2 * hk.K u = 0 := le_antisymm hle hge
      have hP2 : ((polyOfVec p v).eval u) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_right hKpos.ne'
      have hPeval : (polyOfVec p v).eval u = 0 := sq_eq_zero_iff.mp hP2
      simpa [Polynomial.aeval_def] using
        ((Polynomial.mem_rootSet_of_ne hPne).mpr (by simpa using hPeval))
    have hnull : volume (Function.support hk.K ∩ Set.Ioc a b) = 0 :=
      measure_mono_null hsub (((polyOfVec p v).rootSet_finite ℝ).measure_zero volume)
    exact hKsupp_pos.ne' hnull
  obtain ⟨c, hc, hcpos⟩ := hlt
  exact intervalIntegral.integral_pos hab hGcont hGnonneg ⟨c, hc, hcpos⟩

lemma intervalIntegrable_poly_mul (p : ℕ) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (i j : Fin (p + 1)) :
    IntervalIntegrable
      (fun u => polyVec p u i * polyVec p u j * hk.K u) volume
      (intervalBounds pt c).1 (intervalBounds pt c).2 := by
  have hpoly : Continuous (fun u : ℝ => polyVec p u i * polyVec p u j) := by
    unfold polyVec
    continuity
  exact (hpoly.continuousOn.mul (hk.continuousOn_region pt c hc0 hc1)).intervalIntegrable_of_Icc
    (intervalBounds_lt pt c hc0).le

lemma kernelMomentMatrix_isHermitian (p : ℕ) (pt : PointType) (c : ℝ) :
    (kernelMomentMatrix hk.K p pt c).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial, kernelMomentMatrix, Matrix.of_apply]
  apply intervalIntegral.integral_congr
  intro u _
  ring

lemma kernelMomentMatrix_quadratic (p : ℕ) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (v : Fin (p + 1) → ℝ) :
    v ⬝ᵥ (kernelMomentMatrix hk.K p pt c *ᵥ v) =
      ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
        ((polyOfVec p v).eval u) ^ 2 * hk.K u := by
  classical
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hint (i j : Fin (p + 1)) :
      IntervalIntegrable (fun u => polyVec p u i * polyVec p u j * hk.K u) volume a b := by
    simpa [a, b] using hk.intervalIntegrable_poly_mul p pt c hc0 hc1 i j
  have hint_scaled (i j : Fin (p + 1)) :
      IntervalIntegrable (fun u => v i * (v j * (polyVec p u i * polyVec p u j * hk.K u)))
        volume a b :=
    (hint i j).const_mul (v j) |>.const_mul (v i)
  have hrow (i j : Fin (p + 1)) :
      v i * ((∫ u in a..b, polyVec p u i * polyVec p u j * hk.K u) * v j) =
        ∫ u in a..b, v i * (v j * (polyVec p u i * polyVec p u j * hk.K u)) := by
    calc
      v i * ((∫ u in a..b, polyVec p u i * polyVec p u j * hk.K u) * v j)
          = (v i * v j) * ∫ u in a..b, polyVec p u i * polyVec p u j * hk.K u := by ring
      _ = ∫ u in a..b, (v i * v j) * (polyVec p u i * polyVec p u j * hk.K u) := by
            rw [intervalIntegral.integral_const_mul]
      _ = ∫ u in a..b, v i * (v j * (polyVec p u i * polyVec p u j * hk.K u)) := by
            apply intervalIntegral.integral_congr
            intro u _
            ring
  have hleft :
      v ⬝ᵥ (kernelMomentMatrix hk.K p pt c *ᵥ v) =
        ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          v i * ((∫ u in a..b, polyVec p u i * polyVec p u j * hk.K u) * v j) := by
    simp [dotProduct, Matrix.mulVec, kernelMomentMatrix, Matrix.of_apply, a, b, Finset.mul_sum]
  have htarget :
      (∫ u in a..b, ((polyOfVec p v).eval u) ^ 2 * hk.K u) =
        ∫ u in a..b, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          v i * (v j * (polyVec p u i * polyVec p u j * hk.K u)) := by
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [eval_polyOfVec, sq, Finset.sum_mul_sum]
    have hK : ∀ i j : Fin (p + 1),
        v i * u ^ (i : ℕ) * (v j * u ^ (j : ℕ)) * hk.K u =
          v i * (v j * (polyVec p u i * polyVec p u j * hk.K u)) := by
      intro i j
      unfold polyVec
      ring
    calc
      (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          v i * u ^ (i : ℕ) * (v j * u ^ (j : ℕ))) * hk.K u
          = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
              v i * u ^ (i : ℕ) * (v j * u ^ (j : ℕ)) * hk.K u := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_mul]
      _ = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
              v i * (v j * (polyVec p u i * polyVec p u j * hk.K u)) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact hK i j
  have hsum (i : Fin (p + 1)) : IntervalIntegrable
      (fun u => ∑ j : Fin (p + 1),
        v i * (v j * (polyVec p u i * polyVec p u j * hk.K u))) volume a b := by
    convert IntervalIntegrable.sum Finset.univ (fun j _ => hint_scaled i j) using 1
    ext u
    simp [Finset.sum_apply]
  have hsumAll : IntervalIntegrable
      (fun u => ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        v i * (v j * (polyVec p u i * polyVec p u j * hk.K u))) volume a b := by
    convert IntervalIntegrable.sum Finset.univ (fun i _ => hsum i) using 1
    ext u
    simp [Finset.sum_apply]
  rw [hleft]
  simp_rw [hrow]
  rw [htarget]
  symm
  rw [intervalIntegral.integral_finset_sum (s := Finset.univ) (h := fun i _ => hsum i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finset_sum (s := Finset.univ) (h := fun j _ => hint_scaled i j)]

lemma kernelMomentMatrix_posDef (p : ℕ) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (kernelMomentMatrix hk.K p pt c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hk.kernelMomentMatrix_isHermitian p pt c) ?_
  intro v hv
  rw [star_trivial, hk.kernelMomentMatrix_quadratic p pt c hc0 hc1 v]
  exact hk.integral_poly_sq_mul_pos p pt c hc0 hc1 hv

end Kernel

namespace DGP
variable {p : ℕ} (d : DGP p) (hk : Kernel)

lemma Amat_posDef (x : ℝ) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx : x ∈ Set.Icc d.xL d.xU) : (d.Amat hk.K x pt c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Amat, conjTranspose_smul, star_trivial,
      hk.kernelMomentMatrix_isHermitian p pt c]
  · intro v hv
    rw [star_trivial]
    simp only [Amat, smul_mulVec, dotProduct_smul, smul_eq_mul,
      hk.kernelMomentMatrix_quadratic p pt c hc0 hc1 v]
    exact mul_pos (d.hf_pos x hx) (hk.integral_poly_sq_mul_pos p pt c hc0 hc1 hv)

lemma Amat_isUnit (x : ℝ) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx : x ∈ Set.Icc d.xL d.xU) : IsUnit (d.Amat hk.K x pt c) :=
  (d.Amat_posDef hk x pt c hc0 hc1 hx).isUnit

end DGP

def betaVec {p : ℕ} (d : DGP p) (x h : ℝ) :
    Fin (p + 1) → ℝ :=
  fun k ↦ h ^ (k : ℕ) * d.derivAt x (k : ℕ) / ((k : ℕ).factorial : ℝ)

def bsVec {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (n : ℕ) (h : ℝ) (ω : SampleSpace) (k : Fin (p + 1)) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n,
    let ti := obs (i : ℕ) ω
    let u := (ti - x) / h
    (1 / h) * K u *
      (d.F ti - taylorWithinEval d.F p (Set.Icc d.xL d.xU) x ti) *
      polyVec p u k

def epsVec {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (n : ℕ) (h : ℝ) (ω : SampleSpace) (k : Fin (p + 1)) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n,
    let ti := obs (i : ℕ) ω
    let u := (ti - x) / h
    (1 / h) * K u * (empiricalCDF n ti ω - d.F ti) * polyVec p u k

def liVec {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (n : ℕ) (h : ℝ) (ω : SampleSpace) (k : Fin (p + 1)) : ℝ :=
  ((n : ℝ)⁻¹) * ((n : ℝ)⁻¹) * ∑ i : Fin n,
    let ti := obs (i : ℕ) ω
    let u := (ti - x) / h
    (1 / h) * K u * (1 - d.F ti) * polyVec p u k

def linInfluence {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (pt : PointType) (c : ℝ) (h : ℝ) (k : Fin (p + 1)) (t : ℝ) : ℝ :=
  ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
    ((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u)) *
      (K u * d.f (x + h * u)) * polyVec p u k

def linVec {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (pt : PointType) (c : ℝ)
    (n : ℕ) (h : ℝ) (ω : SampleSpace) (k : Fin (p + 1)) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ j : Fin n, linInfluence d K x pt c h k (obs (j : ℕ) ω)

def offPair {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (n : ℕ) (h : ℝ) (ω : SampleSpace) (i j : Fin n) (k : Fin (p + 1)) : ℝ :=
  let ti := obs (i : ℕ) ω
  let tj := obs (j : ℕ) ω
  let u := (ti - x) / h
  (1 / h) * K u * ((if tj ≤ ti then (1 : ℝ) else 0) - d.F ti) * polyVec p u k

def uStatResidual {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (pt : PointType) (c : ℝ)
    (n : ℕ) (h : ℝ) (ω : SampleSpace) (k : Fin (p + 1)) : ℝ :=
  ((n : ℝ)⁻¹) * ((n : ℝ)⁻¹) * ∑ i : Fin n, ∑ j : Fin n,
    if i = j then 0 else
      offPair d K x n h ω i j k
      - linInfluence d K x pt c h k (obs (j : ℕ) ω)

lemma polyVec_dotProduct_betaVec {p : ℕ} (d : DGP p) (x h u : ℝ) :
    polyVec p u ⬝ᵥ betaVec d x h =
      taylorWithinEval d.F p (Set.Icc d.xL d.xU) x (x + h * u) := by
  rw [polyVec_dotProduct, eval_polyOfVec, taylor_within_apply]
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => ((k.factorial : ℝ)⁻¹ * (x + h * u - x) ^ k) •
      iteratedDerivWithin k d.F (Set.Icc d.xL d.xU) x) (p + 1)]
  apply Finset.sum_congr rfl
  intro k _
  have hsub : x + h * u - x = h * u := by ring
  simp only [betaVec, DGP.derivAt, hsub, smul_eq_mul, mul_pow, div_eq_mul_inv]
  ring

lemma sum_smul_mulVec_apply {p : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c u : ι → ℝ) (v : Fin (p + 1) → ℝ) (k : Fin (p + 1)) :
    ((∑ i ∈ s, c i • outerMat p (u i)) *ᵥ v) k =
      ∑ i ∈ s, c i * (polyVec p (u i) ⬝ᵥ v) * polyVec p (u i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_mulVec, Pi.add_apply, ih, Finset.sum_insert ha,
        smul_mulVec, Pi.smul_apply, smul_eq_mul, outerMat_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

lemma rhsSample_apply {p : ℕ} (K : ℝ → ℝ) (n : ℕ) (h x : ℝ) (ω : SampleSpace)
    (k : Fin (p + 1)) :
    rhsSample p K n h x ω k =
      ((n : ℝ)⁻¹) * ∑ i : Fin n,
        let ti := obs (i : ℕ) ω
        let u := (ti - x) / h
        (1 / h) * K u * empiricalCDF n ti ω * polyVec p u k := by
  simp [rhsSample, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma gramSample_mulVec_beta_apply {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (n : ℕ) (h : ℝ) (ω : SampleSpace) (k : Fin (p + 1)) :
    (gramSample p K n h x ω *ᵥ betaVec d x h) k =
      ((n : ℝ)⁻¹) * ∑ i : Fin n,
        let ti := obs (i : ℕ) ω
        let u := (ti - x) / h
        ((1 / h) * K u * (polyVec p u ⬝ᵥ betaVec d x h)) * polyVec p u k := by
  have hsum : gramSample p K n h x ω =
      ((n : ℝ)⁻¹) • ∑ i : Fin n,
        ((1 / h) * K ((obs (i : ℕ) ω - x) / h)) • outerMat p ((obs (i : ℕ) ω - x) / h) := by
    rfl
  rw [hsum, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [sum_smul_mulVec_apply (s := (Finset.univ : Finset (Fin n)))]

lemma rhs_sub_gram_mulVec_beta_apply {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (n : ℕ) (h : ℝ) (hh : h ≠ 0) (ω : SampleSpace) (k : Fin (p + 1)) :
    (rhsSample p K n h x ω - gramSample p K n h x ω *ᵥ betaVec d x h) k =
      bsVec d K x n h ω k + epsVec d K x n h ω k := by
  rw [Pi.sub_apply, rhsSample_apply, gramSample_mulVec_beta_apply]
  simp only [bsVec, epsVec]
  have hmain :
      (∑ i : Fin n,
          (1 / h) * K ((obs (i : ℕ) ω - x) / h) * empiricalCDF n (obs (i : ℕ) ω) ω *
            polyVec p ((obs (i : ℕ) ω - x) / h) k)
        - (∑ i : Fin n,
          ((1 / h) * K ((obs (i : ℕ) ω - x) / h) *
            (polyVec p ((obs (i : ℕ) ω - x) / h) ⬝ᵥ betaVec d x h)) *
            polyVec p ((obs (i : ℕ) ω - x) / h) k)
        = (∑ i : Fin n,
            (1 / h) * K ((obs (i : ℕ) ω - x) / h) *
              (d.F (obs (i : ℕ) ω) -
                taylorWithinEval d.F p (Set.Icc d.xL d.xU) x (obs (i : ℕ) ω)) *
              polyVec p ((obs (i : ℕ) ω - x) / h) k)
          + (∑ i : Fin n,
            (1 / h) * K ((obs (i : ℕ) ω - x) / h) *
              (empiricalCDF n (obs (i : ℕ) ω) ω - d.F (obs (i : ℕ) ω)) *
              polyVec p ((obs (i : ℕ) ω - x) / h) k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    let ti := obs (i : ℕ) ω
    let u := (ti - x) / h
    have hpoly : polyVec p u ⬝ᵥ betaVec d x h =
        taylorWithinEval d.F p (Set.Icc d.xL d.xU) x ti := by
      have hx : x + h * u = ti := by
        simp only [u]
        field_simp [hh]
        ring
      rw [polyVec_dotProduct_betaVec, hx]
    simp only [ti, u, hpoly]
    ring
  calc
    (((n : ℝ)⁻¹) * (∑ i : Fin n,
        (1 / h) * K ((obs (i : ℕ) ω - x) / h) * empiricalCDF n (obs (i : ℕ) ω) ω *
          polyVec p ((obs (i : ℕ) ω - x) / h) k) -
      ((n : ℝ)⁻¹) * (∑ i : Fin n,
        ((1 / h) * K ((obs (i : ℕ) ω - x) / h) *
          (polyVec p ((obs (i : ℕ) ω - x) / h) ⬝ᵥ betaVec d x h)) *
          polyVec p ((obs (i : ℕ) ω - x) / h) k))
        = ((n : ℝ)⁻¹) * ((∑ i : Fin n,
            (1 / h) * K ((obs (i : ℕ) ω - x) / h) * empiricalCDF n (obs (i : ℕ) ω) ω *
              polyVec p ((obs (i : ℕ) ω - x) / h) k)
          - (∑ i : Fin n,
            ((1 / h) * K ((obs (i : ℕ) ω - x) / h) *
              (polyVec p ((obs (i : ℕ) ω - x) / h) ⬝ᵥ betaVec d x h)) *
              polyVec p ((obs (i : ℕ) ω - x) / h) k)) := by ring
    _ = ((n : ℝ)⁻¹) * ((∑ i : Fin n,
            (1 / h) * K ((obs (i : ℕ) ω - x) / h) *
              (d.F (obs (i : ℕ) ω) -
                taylorWithinEval d.F p (Set.Icc d.xL d.xU) x (obs (i : ℕ) ω)) *
              polyVec p ((obs (i : ℕ) ω - x) / h) k)
          + (∑ i : Fin n,
            (1 / h) * K ((obs (i : ℕ) ω - x) / h) *
              (empiricalCDF n (obs (i : ℕ) ω) ω - d.F (obs (i : ℕ) ω)) *
              polyVec p ((obs (i : ℕ) ω - x) / h) k)) := by rw [hmain]
    _ = ((n : ℝ)⁻¹) * (∑ i : Fin n,
            (1 / h) * K ((obs (i : ℕ) ω - x) / h) *
              (d.F (obs (i : ℕ) ω) -
                taylorWithinEval d.F p (Set.Icc d.xL d.xU) x (obs (i : ℕ) ω)) *
              polyVec p ((obs (i : ℕ) ω - x) / h) k)
          + ((n : ℝ)⁻¹) * (∑ i : Fin n,
            (1 / h) * K ((obs (i : ℕ) ω - x) / h) *
              (empiricalCDF n (obs (i : ℕ) ω) ω - d.F (obs (i : ℕ) ω)) *
              polyVec p ((obs (i : ℕ) ω - x) / h) k) := by ring

lemma empiricalCDF_sub {p : ℕ} (d : DGP p)
    {n : ℕ} (hn : 0 < n) (t : ℝ) (ω : SampleSpace) :
    empiricalCDF n t ω - d.F t =
      (n : ℝ)⁻¹ * ∑ j : Fin n,
        ((if obs (j : ℕ) ω ≤ t then (1 : ℝ) else 0) - d.F t) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hsum : (∑ j : Fin n, d.F t) = (n : ℝ) * d.F t := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hsplit : (∑ j : Fin n,
      ((if obs (j : ℕ) ω ≤ t then (1 : ℝ) else 0) - d.F t)) =
        (∑ j : Fin n, if obs (j : ℕ) ω ≤ t then (1 : ℝ) else 0) -
          (n : ℝ) * d.F t := by
    rw [Finset.sum_sub_distrib, hsum]
  simp only [empiricalCDF]
  rw [hsplit]
  field_simp [hnR]

lemma sum_ite_ne_zero {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, (if j = i then (0 : ℝ) else f j)) = (∑ j : Fin n, f j) - f i := by
  have hite : (∑ j : Fin n, (if j = i then f j else (0 : ℝ))) = f i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [← hite, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j = i <;> simp [hji]

lemma eps_decomp {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ)
    {n : ℕ} (hn : 0 < n) (h : ℝ) (ω : SampleSpace) (k : Fin (p + 1)) :
    epsVec d K x n h ω k =
      liVec d K x n h ω k + uStatResidual d K x pt c n h ω k +
        (1 - (n : ℝ)⁻¹) * linVec d K x pt c n h ω k := by
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let A : Fin n → ℝ := fun i =>
    (1 / h) * K ((obs (i : ℕ) ω - x) / h) * polyVec p ((obs (i : ℕ) ω - x) / h) k
  let Fv : Fin n → ℝ := fun i => d.F (obs (i : ℕ) ω)
  let I : Fin n → Fin n → ℝ := fun i j =>
    if obs (j : ℕ) ω ≤ obs (i : ℕ) ω then (1 : ℝ) else 0
  let L : Fin n → ℝ := fun j => linInfluence d K x pt c h k (obs (j : ℕ) ω)
  have hsub_i : ∀ i : Fin n,
      empiricalCDF n (obs (i : ℕ) ω) ω - d.F (obs (i : ℕ) ω) =
        (n : ℝ)⁻¹ * ∑ j : Fin n, (I i j - Fv i) := by
    intro i
    simpa [I, Fv] using empiricalCDF_sub d hn (obs (i : ℕ) ω) ω
  have heps : epsVec d K x n h ω k =
      ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) *
        ∑ i : Fin n, ∑ j : Fin n, A i * (I i j - Fv i) := by
    have h1 : epsVec d K x n h ω k =
        (n : ℝ)⁻¹ * ∑ i : Fin n, A i *
          ((n : ℝ)⁻¹ * ∑ j : Fin n, (I i j - Fv i)) := by
      simp only [epsVec, A]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hsub_i i]
      ring
    rw [h1]
    have hfactor : (∑ i : Fin n, A i * ((n : ℝ)⁻¹ * ∑ j : Fin n, (I i j - Fv i))) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, A i * (I i j - Fv i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      calc
        A i * ((n : ℝ)⁻¹ * ∑ j : Fin n, (I i j - Fv i))
            = A i * ∑ j : Fin n, (n : ℝ)⁻¹ * (I i j - Fv i) := by rw [Finset.mul_sum]
        _ = ∑ j : Fin n, A i * ((n : ℝ)⁻¹ * (I i j - Fv i)) := by rw [Finset.mul_sum]
        _ = (n : ℝ)⁻¹ * ∑ j : Fin n, A i * (I i j - Fv i) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
    rw [hfactor]
    ring
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n, A i * (I i j - Fv i)) =
        A i * (1 - Fv i) +
          ∑ j : Fin n, (if j = i then (0 : ℝ) else A i * (I i j - Fv i)) := by
    intro i
    have hii : I i i = 1 := by simp [I]
    have hcomp := sum_ite_ne_zero (fun j => A i * (I i j - Fv i)) i
    rw [hcomp]
    have hiiA : A i * (I i i - Fv i) = A i * (1 - Fv i) := by rw [hii]
    rw [hiiA]
    ring
  have hoffdiag : epsVec d K x n h ω k =
      liVec d K x n h ω k +
        ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ∑ i : Fin n, ∑ j : Fin n,
          (if j = i then (0 : ℝ) else
            (1 / h) * K ((obs (i : ℕ) ω - x) / h) *
              ((if obs (j : ℕ) ω ≤ obs (i : ℕ) ω then (1 : ℝ) else 0) -
                d.F (obs (i : ℕ) ω)) *
              polyVec p ((obs (i : ℕ) ω - x) / h) k) := by
    rw [heps]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    · simp only [liVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · simp [hji]
      · simp [hji, A]
        ring
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hsumL : ∀ j : Fin n, (∑ i : Fin n, L j) = (n : ℝ) * L j := by
    intro j
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hcorr_sum :
      (∑ i : Fin n, ∑ j : Fin n,
          (if j = i then (0 : ℝ) else L j)) =
        ((n : ℝ) - 1) * ∑ j : Fin n, L j := by
    rw [Finset.sum_comm]
    have hnotzero : ∀ j : Fin n,
        (∑ i : Fin n, (if j = i then (0 : ℝ) else L j)) =
          ((n : ℝ) - 1) * L j := by
      intro j
      have h := sum_ite_ne_zero (fun i => L j) j
      have h' : (∑ i : Fin n, (if j = i then (0 : ℝ) else L j)) =
          (∑ i : Fin n, L j) - L j := by
        simpa [eq_comm] using h
      rw [h', hsumL]
      ring
    calc
      (∑ j : Fin n, ∑ i : Fin n, (if j = i then (0 : ℝ) else L j))
          = ∑ j : Fin n, ((n : ℝ) - 1) * L j := by
              apply Finset.sum_congr rfl
              intro j _
              exact hnotzero j
      _ = ((n : ℝ) - 1) * ∑ j : Fin n, L j := by rw [Finset.mul_sum]
  have hcorr : ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) *
      (∑ i : Fin n, ∑ j : Fin n, (if j = i then (0 : ℝ) else L j)) =
        (1 - (n : ℝ)⁻¹) * linVec d K x pt c n h ω k := by
    rw [hcorr_sum]
    simp only [linVec]
    field_simp [hnR]
    ring
  have hu : uStatResidual d K x pt c n h ω k =
      ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ∑ i : Fin n, ∑ j : Fin n,
        (if j = i then (0 : ℝ) else
          ((1 / h) * K ((obs (i : ℕ) ω - x) / h) *
              ((if obs (j : ℕ) ω ≤ obs (i : ℕ) ω then (1 : ℝ) else 0) -
                d.F (obs (i : ℕ) ω)) *
              polyVec p ((obs (i : ℕ) ω - x) / h) k - L j)) := by
    simp only [uStatResidual, offPair, L]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : i = j
    · simp [hji]
    · have hji' : j ≠ i := fun h => hji h.symm
      simp [hji, hji']
  rw [hoffdiag, hu]
  have hterm : (∑ i : Fin n, ∑ j : Fin n,
      (if j = i then (0 : ℝ) else
        (1 / h) * K ((obs (i : ℕ) ω - x) / h) *
          ((if obs (j : ℕ) ω ≤ obs (i : ℕ) ω then (1 : ℝ) else 0) -
            d.F (obs (i : ℕ) ω)) *
          polyVec p ((obs (i : ℕ) ω - x) / h) k))
      = (∑ i : Fin n, ∑ j : Fin n,
          (if j = i then (0 : ℝ) else
            ((1 / h) * K ((obs (i : ℕ) ω - x) / h) *
                ((if obs (j : ℕ) ω ≤ obs (i : ℕ) ω then (1 : ℝ) else 0) -
                  d.F (obs (i : ℕ) ω)) *
                polyVec p ((obs (i : ℕ) ω - x) / h) k - L j)))
        + ∑ i : Fin n, ∑ j : Fin n, (if j = i then (0 : ℝ) else L j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]
  rw [hterm, mul_add, hcorr]
  ring

lemma rhs_decomp {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ)
    {n : ℕ} (hn : 0 < n) (h : ℝ) (hh : h ≠ 0) (ω : SampleSpace) :
    rhsSample p K n h x ω - gramSample p K n h x ω *ᵥ betaVec d x h =
      bsVec d K x n h ω + (1 - (n : ℝ)⁻¹) • linVec d K x pt c n h ω +
        liVec d K x n h ω + uStatResidual d K x pt c n h ω := by
  funext k
  calc
    rhsSample p K n h x ω k - (gramSample p K n h x ω *ᵥ betaVec d x h) k
        = bsVec d K x n h ω k + epsVec d K x n h ω k :=
          rhs_sub_gram_mulVec_beta_apply d K x n h hh ω k
    _ = (bsVec d K x n h ω + (1 - (n : ℝ)⁻¹) • linVec d K x pt c n h ω +
          liVec d K x n h ω + uStatResidual d K x pt c n h ω) k := by
      rw [eps_decomp d K x pt c hn h ω k]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

namespace Kernel
variable (hk : Kernel)

lemma exists_abs_bound : ∃ M ≥ 0, ∀ u : ℝ, |hk.K u| ≤ M := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hcont : ContinuousOn (fun u : ℝ => |hk.K u|) (Set.Icc (-1 : ℝ) 1) :=
    hk.h_cont.abs
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨|hk.K u₀|, abs_nonneg _, ?_⟩
  intro u
  by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
  · exact hmax hu
  · have hz : hk.K u = 0 := by
      apply hk.h_support
      have hnot : ¬ (-1 ≤ u ∧ u ≤ 1) := by simpa [Set.mem_Icc] using hu
      rcases not_and_or.mp hnot with hlt | hgt
      · exact Or.inl (not_le.mp hlt)
      · exact Or.inr (not_le.mp hgt)
    simp [hz]

lemma abs_le_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) : |u| ≤ 1 := by
  rw [abs_le]
  exact hu

end Kernel

namespace DGP
variable {p : ℕ} (d : DGP p)

lemma hasDerivAt_F {t : ℝ} (ht : t ∈ Set.Ioo d.xL d.xU) :
    HasDerivAt d.F (d.f t) t := by
  have hnhds : Set.Icc d.xL d.xU ∈ 𝓝 t :=
    mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Icc_self
  have hdiff : DifferentiableAt ℝ d.F t :=
    (d.hF_smooth.contDiffAt hnhds).differentiableAt (by exact_mod_cast Nat.succ_ne_zero p)
  have hderiv : deriv d.F t = d.f t := by
    rw [← derivWithin_of_mem_nhds hnhds]
    exact (d.hf_deriv t (mem_of_mem_nhds hnhds)).symm
  simpa [hderiv] using hdiff.hasDerivAt

lemma F_sub_eq_intervalIntegral {a b : ℝ} (ha : a ∈ Set.Icc d.xL d.xU)
    (hb : b ∈ Set.Icc d.xL d.xU) :
    d.F b - d.F a = ∫ t in a..b, d.f t := by
  rcases le_total a b with hab | hba
  · have hcont : ContinuousOn d.F (Set.Icc a b) :=
      d.continuousOn_F.mono (fun t ht => ⟨le_trans ha.1 ht.1, le_trans ht.2 hb.2⟩)
    have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt d.F (d.f t) t := by
      intro t ht
      exact d.hasDerivAt_F ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩
    have hint : IntervalIntegrable d.f volume a b := by
      refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
      exact d.continuousOn_f.mono (fun t ht => ⟨le_trans ha.1 ht.1, le_trans ht.2 hb.2⟩)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint).symm
  · have hcont : ContinuousOn d.F (Set.Icc b a) :=
      d.continuousOn_F.mono (fun t ht => ⟨le_trans hb.1 ht.1, le_trans ht.2 ha.2⟩)
    have hderiv : ∀ t ∈ Set.Ioo b a, HasDerivAt d.F (d.f t) t := by
      intro t ht
      exact d.hasDerivAt_F ⟨lt_of_le_of_lt hb.1 ht.1, lt_of_lt_of_le ht.2 ha.2⟩
    have hint : IntervalIntegrable d.f volume b a := by
      refine ContinuousOn.intervalIntegrable_of_Icc hba ?_
      exact d.continuousOn_f.mono (fun t ht => ⟨le_trans hb.1 ht.1, le_trans ht.2 ha.2⟩)
    have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hba hcont hderiv hint).symm
    rw [show d.F b - d.F a = -(d.F a - d.F b) by ring, h,
      intervalIntegral.integral_symm a b]
    ring

lemma lipschitz_F : ∃ L ≥ 0, ∀ x ∈ Set.Icc d.xL d.xU, ∀ y ∈ Set.Icc d.xL d.xU,
    |d.F y - d.F x| ≤ L * |y - x| := by
  obtain ⟨M, hM0, hM⟩ := d.exists_f_upper_bound
  refine ⟨M, hM0, ?_⟩
  have hmono : ∀ x ∈ Set.Icc d.xL d.xU, ∀ y ∈ Set.Icc d.xL d.xU, x ≤ y →
      |∫ t in x..y, d.f t| ≤ M * (y - x) := by
    intro x hx y hy hxy
    have hcont : ContinuousOn d.f (Set.Icc x y) :=
      d.continuousOn_f.mono (fun t ht => ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩)
    have hint : IntervalIntegrable d.f volume x y :=
      ContinuousOn.intervalIntegrable_of_Icc hxy hcont
    have h1 : |∫ t in x..y, d.f t| ≤ ∫ t in x..y, |d.f t| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := d.f) (a := x) (b := y) hxy
    have h2 : ∫ t in x..y, |d.f t| ≤ ∫ t in x..y, M := by
      apply intervalIntegral.integral_mono_on hxy hint.abs (intervalIntegrable_const (c := M))
      intro t ht
      exact abs_of_nonneg (d.hf_nonneg t) |>.trans_le
        (hM t ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩)
    calc
      |∫ t in x..y, d.f t| ≤ ∫ t in x..y, |d.f t| := h1
      _ ≤ ∫ t in x..y, M := h2
      _ = M * (y - x) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            ring
  intro x hx y hy
  have hsub := d.F_sub_eq_intervalIntegral hx hy
  rw [hsub]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hmono x hx y hy hxy
  · have h := hmono y hy x hx hyx
    have hsym : (∫ t in x..y, d.f t) = -(∫ t in y..x, d.f t) :=
      intervalIntegral.integral_symm y x
    have habs : |y - x| = x - y := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [hsym, abs_neg, habs]
    exact h

end DGP

namespace DGP
variable {p : ℕ} (d : DGP p)

lemma EvaluationSequence.eventually_mem_support {pt : PointType} {c : ℝ}
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x) (hh : ∀ᶠ n in atTop, 0 < h n)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ᶠ n in atTop, x n ∈ Set.Icc d.xL d.xU := by
  cases pt with
  | interior =>
      filter_upwards [heval, hh] with n hn hhn
      exact ⟨le_trans (by linarith [hn.1]) hn.1, le_trans hn.2 (by linarith [hhn])⟩
  | lower =>
      filter_upwards [heval, hh] with n hn hhn
      refine ⟨?_, ?_⟩
      · rw [hn.1]
        nlinarith
      · have := hn.2
        linarith
  | upper =>
      filter_upwards [heval, hh] with n hn hhn
      refine ⟨?_, ?_⟩
      · have := hn.2
        linarith
      · rw [hn.1]
        nlinarith

lemma EvaluationSequence.eventually_region_bounds {pt : PointType} {c : ℝ}
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x) (hh : ∀ᶠ n in atTop, 0 < h n)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ᶠ n in atTop,
      (d.xL - x n) / h n ≤ (intervalBounds pt c).1 ∧
      (intervalBounds pt c).2 ≤ (d.xU - x n) / h n := by
  cases pt with
  | interior =>
      filter_upwards [heval, hh] with n hn hhn
      have hxL : d.xL + h n ≤ x n := hn.1
      have hxU : x n ≤ d.xU - h n := hn.2
      constructor
      · rw [div_le_iff₀ hhn]
        simp only [intervalBounds, kernelRegion]
        nlinarith
      · rw [le_div_iff₀ hhn]
        simp only [intervalBounds, kernelRegion]
        nlinarith
  | lower =>
      filter_upwards [heval, hh] with n hn hhn
      constructor
      · simp only [intervalBounds, kernelRegion]
        have hcalc : (d.xL - x n) / h n = -c := by
          rw [hn.1]
          field_simp [hhn.ne']
          ring
        rw [hcalc]
      · simp only [intervalBounds, kernelRegion]
        rw [le_div_iff₀ hhn]
        have := hn.2
        nlinarith
  | upper =>
      filter_upwards [heval, hh] with n hn hhn
      constructor
      · simp only [intervalBounds, kernelRegion]
        rw [div_le_iff₀ hhn]
        have := hn.2
        nlinarith
      · simp only [intervalBounds, kernelRegion]
        have hcalc : (d.xU - x n) / h n = c := by
          rw [hn.1]
          field_simp [hhn.ne']
          ring
        rw [hcalc]

lemma EvaluationSequence.eventually_region_mem_support {pt : PointType} {c : ℝ}
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x) (hh : ∀ᶠ n in atTop, 0 < h n)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ᶠ n in atTop, ∀ u ∈ Set.Icc (intervalBounds pt c).1 (intervalBounds pt c).2,
      x n + h n * u ∈ Set.Icc d.xL d.xU := by
  cases pt with
  | interior =>
      filter_upwards [heval, hh] with n hn hhn u hu
      simp only [intervalBounds, kernelRegion] at hu
      refine ⟨?_, ?_⟩
      · have := hn.1
        nlinarith [hu.1]
      · have := hn.2
        nlinarith [hu.2]
  | lower =>
      filter_upwards [heval, hh] with n hn hhn u hu
      simp only [intervalBounds, kernelRegion] at hu
      refine ⟨?_, ?_⟩
      · rw [hn.1]
        nlinarith [hu.1]
      · have hxu := hn.2
        rw [hn.1] at hxu
        nlinarith [hu.2]
  | upper =>
      filter_upwards [heval, hh] with n hn hhn u hu
      simp only [intervalBounds, kernelRegion] at hu
      refine ⟨?_, ?_⟩
      · have hxl := hn.2
        rw [hn.1] at hxl
        nlinarith [hu.1]
      · rw [hn.1]
        nlinarith [hu.2]

end DGP

namespace DGP
variable {p : ℕ} (d : DGP p)

lemma intervalIntegral_eq_of_ae_zero_diff {G : ℝ → ℝ} {lo hi a b : ℝ}
    (hlo_hi : lo ≤ hi) (hab : a ≤ b) (hsub : Set.Ioc a b ⊆ Set.Ioc lo hi)
    (hzero : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.Ioc lo hi → u ∉ Set.Ioc a b → G u = 0) :
    (∫ u in lo..hi, G u) = ∫ u in a..b, G u := by
  rw [intervalIntegral.integral_of_le hlo_hi, intervalIntegral.integral_of_le hab]
  refine setIntegral_eq_of_subset_of_ae_diff_eq_zero measurableSet_Ioc.nullMeasurableSet hsub ?_
  filter_upwards [hzero] with u hu hut
  exact hu hut.1 hut.2

lemma ae_ne_neg_one : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ (-1 : ℝ) := by
  rw [ae_iff]
  simpa using (measure_singleton (-1 : ℝ))

end DGP

namespace DGP
variable {p : ℕ} (d : DGP p) (hk : Kernel)

lemma kernel_interval_region_interior {lo hi : ℝ} (hlo : lo ≤ (-1 : ℝ)) (hhi : (1 : ℝ) ≤ hi)
    (G : ℝ → ℝ) :
    (∫ u in lo..hi, hk.K u * G u) = ∫ u in (-1)..1, hk.K u * G u := by
  have hlo_hi : lo ≤ hi := le_trans hlo (le_trans (by norm_num) hhi)
  have hsub : Set.Ioc (-1 : ℝ) 1 ⊆ Set.Ioc lo hi := by
    intro u hu
    exact ⟨lt_of_le_of_lt hlo hu.1, le_trans hu.2 hhi⟩
  apply intervalIntegral_eq_of_ae_zero_diff hlo_hi (by norm_num : (-1 : ℝ) ≤ 1) hsub
  filter_upwards [ae_ne_neg_one] with u hne huI hi_not
  have hK : hk.K u = 0 := by
    apply hk.h_support
    have hnot : ¬ (-1 < u ∧ u ≤ (1 : ℝ)) := by simpa [Set.mem_Ioc] using hi_not
    rcases not_and_or.mp hnot with hle | hgt
    · exact Or.inl (lt_of_le_of_ne (not_lt.mp hle) hne)
    · exact Or.inr (not_le.mp hgt)
  simp [hK]

lemma kernel_interval_region_lower (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {hi : ℝ}
    (hhi : (1 : ℝ) ≤ hi) (G : ℝ → ℝ) :
    (∫ u in (-c)..hi, hk.K u * G u) = ∫ u in (-c)..1, hk.K u * G u := by
  have hlo_hi : -c ≤ hi := le_trans (by linarith) hhi
  have hsub : Set.Ioc (-c : ℝ) 1 ⊆ Set.Ioc (-c) hi := by
    intro u hu
    exact ⟨hu.1, le_trans hu.2 hhi⟩
  apply intervalIntegral_eq_of_ae_zero_diff hlo_hi (by linarith : (-c : ℝ) ≤ 1) hsub
  filter_upwards with u huI hi_not
  have hgt : (1 : ℝ) < u := by
    have hnot : ¬ (u ≤ (1 : ℝ)) := by
      intro hle
      exact hi_not ⟨huI.1, hle⟩
    exact not_le.mp hnot
  have hK : hk.K u = 0 := hk.h_support u (Or.inr hgt)
  simp [hK]

lemma kernel_interval_region_upper (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {lo : ℝ}
    (hlo : lo ≤ (-1 : ℝ)) (G : ℝ → ℝ) :
    (∫ u in lo..c, hk.K u * G u) = ∫ u in (-1)..c, hk.K u * G u := by
  have hlo_hi : lo ≤ c := le_trans hlo (by linarith)
  have hsub : Set.Ioc (-1 : ℝ) c ⊆ Set.Ioc lo c := by
    intro u hu
    exact ⟨lt_of_le_of_lt hlo hu.1, hu.2⟩
  apply intervalIntegral_eq_of_ae_zero_diff hlo_hi (by linarith : (-1 : ℝ) ≤ c) hsub
  filter_upwards [ae_ne_neg_one] with u hne huI hi_not
  have hK : hk.K u = 0 := by
    apply hk.h_support
    have hle : u ≤ (-1 : ℝ) := by
      by_contra hgt
      exact hi_not ⟨lt_of_not_ge hgt, huI.2⟩
    exact Or.inl (lt_of_le_of_ne hle hne)
  simp [hK]

lemma kernel_subst {h x : ℝ} (hh : 0 < h) (Φ : ℝ → ℝ) :
    (∫ t, (1 / h) * hk.K ((t - x) / h) * Φ t * d.f t) =
      ∫ u in (d.xL - x) / h..(d.xU - x) / h,
        hk.K u * Φ (x + h * u) * d.f (x + h * u) := by
  let G : ℝ → ℝ := fun u => hk.K u * Φ (x + h * u) * d.f (x + h * u)
  let H : ℝ → ℝ := fun t => (1 / h) * hk.K ((t - x) / h) * Φ t * d.f t
  have hsupp : ∀ t, t ∉ Set.Icc d.xL d.xU → H t = 0 := by
    intro t ht
    have ht' : t < d.xL ∨ d.xU < t := by
      have hnot : ¬ (d.xL ≤ t ∧ t ≤ d.xU) := by simpa [Set.mem_Icc] using ht
      rcases not_and_or.mp hnot with hlt | hgt
      · exact Or.inl (not_le.mp hlt)
      · exact Or.inr (not_le.mp hgt)
    simp [H, d.hf_support t ht']
  have h1 : (∫ t, H t) = ∫ t in Set.Icc d.xL d.xU, H t :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  have h2 : (∫ t in Set.Icc d.xL d.xU, H t) = ∫ t in d.xL..d.xU, H t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le d.hxLxU.le]
  have hfun : (fun t => G (t / h + -x / h)) =
      fun t => hk.K ((t - x) / h) * Φ t * d.f t := by
    funext t
    dsimp [G]
    have harg : t / h + -x / h = (t - x) / h := by
      field_simp [hh.ne']
      ring
    have hxarg : x + h * (t / h + -x / h) = t := by
      field_simp [hh.ne']
      ring
    change hk.K (t / h + -x / h) * Φ (x + h * (t / h + -x / h)) *
        d.f (x + h * (t / h + -x / h)) =
      hk.K ((t - x) / h) * Φ t * d.f t
    rw [hxarg, harg]
  have hcomp := intervalIntegral.integral_comp_div_add (f := G) (a := d.xL) (b := d.xU)
    (hc := hh.ne') (d := -x / h)
  have hcomp' : (∫ t in d.xL..d.xU, hk.K ((t - x) / h) * Φ t * d.f t) =
      h * ∫ u in (d.xL - x) / h..(d.xU - x) / h, G u := by
    have hlo : d.xL / h + -x / h = (d.xL - x) / h := by
      field_simp [hh.ne']
      ring
    have hhi : d.xU / h + -x / h = (d.xU - x) / h := by
      field_simp [hh.ne']
      ring
    rw [← hfun]
    simpa [hlo, hhi, smul_eq_mul] using hcomp
  calc
    (∫ t, H t) = ∫ t in d.xL..d.xU, H t := by rw [h1, h2]
    _ = (1 / h) * ∫ t in d.xL..d.xU, hk.K ((t - x) / h) * Φ t * d.f t := by
          dsimp [H]
          calc
            (∫ t in d.xL..d.xU,
                (1 / h) * hk.K ((t - x) / h) * Φ t * d.f t)
                = ∫ t in d.xL..d.xU,
                    (1 / h) * (hk.K ((t - x) / h) * Φ t * d.f t) := by
                      apply intervalIntegral.integral_congr
                      intro t _
                      ring
            _ = (1 / h) * ∫ t in d.xL..d.xU,
                    hk.K ((t - x) / h) * Φ t * d.f t := by
                      rw [intervalIntegral.integral_const_mul]
    _ = (1 / h) * (h * ∫ u in (d.xL - x) / h..(d.xU - x) / h, G u) := by rw [hcomp']
    _ = ∫ u in (d.xL - x) / h..(d.xU - x) / h, G u := by
          field_simp [hh.ne']

lemma kernel_expectation_eq_region {pt : PointType} {c : ℝ} {h x : ℕ → ℝ}
    (Φ : ℕ → ℝ → ℝ) (heval : EvaluationSequence d pt c h x)
    (hh : ∀ᶠ n in atTop, 0 < h n) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ᶠ n in atTop,
      (∫ t, (1 / h n) * hk.K ((t - x n) / h n) * Φ n t * d.f t) =
        ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
          hk.K u * Φ n (x n + h n * u) * d.f (x n + h n * u) := by
  have hbounds := DGP.EvaluationSequence.eventually_region_bounds d heval hh hc0 hc1
  cases pt with
  | interior =>
      filter_upwards [hh, hbounds] with n hhn hb
      rw [kernel_subst d hk hhn (Φ n)]
      simp only [intervalBounds, kernelRegion] at hb ⊢
      simpa [mul_assoc] using kernel_interval_region_interior hk hb.1 hb.2
        (fun u => Φ n (x n + h n * u) * d.f (x n + h n * u))
  | lower =>
      filter_upwards [heval, hh, hbounds] with n hn hhn hb
      have hxlo : (d.xL - x n) / h n = -c := by
        rw [hn.1]
        field_simp [hhn.ne']
        ring
      rw [kernel_subst d hk hhn (Φ n), hxlo]
      simp only [intervalBounds, kernelRegion] at hb ⊢
      simpa [mul_assoc] using kernel_interval_region_lower hk c hc0 hc1 hb.2
        (fun u => Φ n (x n + h n * u) * d.f (x n + h n * u))
  | upper =>
      filter_upwards [heval, hh, hbounds] with n hn hhn hb
      have hxhi : (d.xU - x n) / h n = c := by
        rw [hn.1]
        field_simp [hhn.ne']
        ring
      rw [kernel_subst d hk hhn (Φ n), hxhi]
      simp only [intervalBounds, kernelRegion] at hb ⊢
      simpa [mul_assoc] using kernel_interval_region_upper hk c hc0 hc1 hb.1
        (fun u => Φ n (x n + h n * u) * d.f (x n + h n * u))

end DGP

/-! ### Gram matrix entries and Lemma 1 -/

lemma polyVec_abs_le_one (p : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (i : Fin (p + 1)) : |polyVec p u i| ≤ 1 := by
  simp only [polyVec]
  rw [abs_pow]
  rw [Set.mem_Icc] at hu
  exact pow_le_one₀ (abs_nonneg u) (abs_le.mpr hu)

lemma mem_Icc_neg_one_one_of_mem_region {pt : PointType} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {u : ℝ} (hu : u ∈ Set.Icc (intervalBounds pt c).1 (intervalBounds pt c).2) :
    u ∈ Set.Icc (-1 : ℝ) 1 := by
  cases pt <;> simp only [intervalBounds, kernelRegion] at hu <;>
    exact ⟨by linarith [hu.1, hc0, hc1], by linarith [hu.2, hc0, hc1]⟩

lemma intervalIntegral_abs_le_const {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hGcont : ContinuousOn G (Set.Icc a b)) (hG : ∀ u ∈ Set.Icc a b, |G u| ≤ C) :
    |∫ u in a..b, G u| ≤ C * (b - a) := by
  have h1 : |∫ u in a..b, G u| ≤ ∫ u in a..b, |G u| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := G) hab
  have hint_abs : IntervalIntegrable (fun u => |G u|) volume a b :=
    (hGcont.abs).intervalIntegrable_of_Icc hab
  have hint_const : IntervalIntegrable (fun _ : ℝ => C) volume a b :=
    intervalIntegrable_const
  have h2 : ∫ u in a..b, |G u| ≤ ∫ u in a..b, C := by
    apply intervalIntegral.integral_mono_on hab hint_abs hint_const
    intro u hu
    exact hG u hu
  have h3 : (∫ u in a..b, C) = C * (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

def gramEntry (p : ℕ) (K : ℝ → ℝ) (x h : ℝ) (i j : Fin (p + 1)) (t : ℝ) : ℝ :=
  (1 / h) * K ((t - x) / h) * polyVec p ((t - x) / h) i * polyVec p ((t - x) / h) j

lemma gramSample_entry (p : ℕ) (K : ℝ → ℝ) (n : ℕ) (h x : ℝ) (ω : SampleSpace)
    (i j : Fin (p + 1)) :
    gramSample p K n h x ω i j = sampleMean n (gramEntry p K x h i j) ω := by
  simp only [gramSample, sampleMean, gramEntry, outerMat, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro r _
  ring

lemma measurable_gramEntry {p : ℕ} (hk : Kernel) (x h : ℝ) (i j : Fin (p + 1)) :
    Measurable (gramEntry p hk.K x h i j) := by
  unfold gramEntry
  have harg : Measurable (fun t : ℝ => (t - x) / h) := by fun_prop
  have hK : Measurable (fun t : ℝ => hk.K ((t - x) / h)) := hk.measurable.comp harg
  have hi : Measurable (fun t : ℝ => polyVec p ((t - x) / h) i) := by
    simpa [polyVec] using harg.pow_const (i : ℕ)
  have hj : Measurable (fun t : ℝ => polyVec p ((t - x) / h) j) := by
    simpa [polyVec] using harg.pow_const (j : ℕ)
  exact ((measurable_const.mul hK).mul hi).mul hj

lemma gramEntry_abs_le {p : ℕ} (hk : Kernel) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u, |hk.K u| ≤ M) {x h : ℝ} (hh : 0 < h) (i j : Fin (p + 1)) (t : ℝ) :
    |gramEntry p hk.K x h i j t| ≤ M / h := by
  unfold gramEntry
  by_cases hu : |(t - x) / h| ≤ 1
  · have humem : (t - x) / h ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le]
      exact hu
    have h1 : |polyVec p ((t - x) / h) i| ≤ 1 := polyVec_abs_le_one p humem i
    have h2 : |polyVec p ((t - x) / h) j| ≤ 1 := polyVec_abs_le_one p humem j
    have hKb : |hk.K ((t - x) / h)| ≤ M := hM _
    calc
      |(1 / h) * hk.K ((t - x) / h) * polyVec p ((t - x) / h) i *
          polyVec p ((t - x) / h) j|
          = |1 / h| * |hk.K ((t - x) / h)| * |polyVec p ((t - x) / h) i| *
              |polyVec p ((t - x) / h) j| := by rw [abs_mul, abs_mul, abs_mul]
      _ = (1 / h) * |hk.K ((t - x) / h)| * |polyVec p ((t - x) / h) i| *
              |polyVec p ((t - x) / h) j| := by
            rw [abs_of_pos (one_div_pos.mpr hh)]
      _ ≤ (1 / h) * M * 1 * 1 := by gcongr
      _ = M / h := by field_simp [hh.ne']
  · have hgt : (1 : ℝ) < |(t - x) / h| := lt_of_not_ge hu
    have hKzero : hk.K ((t - x) / h) = 0 := by
      apply hk.h_support
      rcases lt_abs.mp hgt with hpos | hneg
      · exact Or.inr hpos
      · exact Or.inl (by linarith)
    rw [hKzero]
    simp only [mul_zero, zero_mul, abs_zero]
    exact div_nonneg hM0 hh.le

lemma gramEntry_bound (hk : Kernel) :
    ∃ M ≥ 0, ∀ (p : ℕ) (x h : ℝ), 0 < h → ∀ (i j : Fin (p + 1)) (t : ℝ),
      |gramEntry p hk.K x h i j t| ≤ M / h := by
  obtain ⟨M, hM0, hM⟩ := hk.exists_abs_bound
  exact ⟨M, hM0, fun p x h hh i j t => gramEntry_abs_le hk hM0 hM hh i j t⟩

lemma memLp_gramEntry {p : ℕ} (d : DGP p) (hk : Kernel) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u, |hk.K u| ≤ M) {x h : ℝ} (hh : 0 < h) (i j : Fin (p + 1)) :
    MemLp (gramEntry p hk.K x h i j) 2 (densityMeasure d.f) := by
  letI := d.hprob
  have hmeas : Measurable (gramEntry p hk.K x h i j) := measurable_gramEntry hk x h i j
  refine MemLp.of_bound hmeas.aestronglyMeasurable (M / h) (Eventually.of_forall ?_)
  intro t
  rw [Real.norm_eq_abs]
  exact gramEntry_abs_le hk hM0 hM hh i j t

namespace DGP
variable {p : ℕ} (d : DGP p) (hk : Kernel)

lemma integral_gramEntry_eq_region {pt : PointType} {c : ℝ} {h x : ℕ → ℝ}
    (heval : EvaluationSequence d pt c h x) (hh : ∀ᶠ n in atTop, 0 < h n)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (i j : Fin (p + 1)) :
    ∀ᶠ n in atTop,
      (∫ t, gramEntry p hk.K (x n) (h n) i j t ∂(densityMeasure d.f)) =
        ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
          hk.K u * (polyVec p u i * polyVec p u j) * d.f (x n + h n * u) := by
  have hΦ := kernel_expectation_eq_region d hk
    (fun n t => polyVec p ((t - x n) / h n) i * polyVec p ((t - x n) / h n) j)
    heval hh hc0 hc1
  filter_upwards [hh, hΦ] with n hhn hΦn
  have hsub : (∫ t, gramEntry p hk.K (x n) (h n) i j t ∂(densityMeasure d.f)) =
      ∫ t, (1 / h n) * hk.K ((t - x n) / h n) *
        (polyVec p ((t - x n) / h n) i * polyVec p ((t - x n) / h n) j) * d.f t := by
    rw [d.densityIntegral]
    apply integral_congr_ae
    filter_upwards with t
    unfold gramEntry
    ring
  rw [hsub, hΦn]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  have harg : (x n + h n * u - x n) / h n = u := by
    field_simp [hhn.ne']
    ring
  rw [harg]

lemma abs_regionIntegral_gramEntry_sub_Amat_entry
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {M L : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u, |hk.K u| ≤ M) (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ Set.Icc d.xL d.xU, ∀ y ∈ Set.Icc d.xL d.xU,
      |d.f y - d.f x| ≤ L * |y - x|)
    {h x : ℝ} (hh : 0 < h) (hx : x ∈ Set.Icc d.xL d.xU)
    (hreg : ∀ u ∈ Set.Icc (intervalBounds pt c).1 (intervalBounds pt c).2,
      x + h * u ∈ Set.Icc d.xL d.xU)
    (i j : Fin (p + 1)) :
    |(∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
        hk.K u * (polyVec p u i * polyVec p u j) * d.f (x + h * u)) -
      (d.Amat hk.K x pt c) i j| ≤
      M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h := by
  set a := (intervalBounds pt c).1
  set b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  have hMnonneg : 0 ≤ M * L * h := mul_nonneg (mul_nonneg hM0 hL0) hh.le
  have hKcont : ContinuousOn hk.K (Set.Icc a b) := by
    simpa [a, b] using hk.continuousOn_region pt c hc0 hc1
  have hpolycont : ∀ i : Fin (p + 1), ContinuousOn (fun u : ℝ => polyVec p u i) (Set.Icc a b) := by
    intro i
    have : (fun u : ℝ => polyVec p u i) = fun u => u ^ (i : ℕ) := rfl
    rw [this]
    exact (continuous_id.pow (i : ℕ)).continuousOn
  have hfcomp : ContinuousOn (fun u : ℝ => d.f (x + h * u)) (Set.Icc a b) := by
    refine d.continuousOn_f.comp ?_ ?_
    · exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    · intro u hu
      exact hreg u hu
  let G1 : ℝ → ℝ := fun u => hk.K u * (polyVec p u i * polyVec p u j) * d.f (x + h * u)
  let G2 : ℝ → ℝ := fun u => hk.K u * (polyVec p u i * polyVec p u j) * d.f x
  have hG1_cont : ContinuousOn G1 (Set.Icc a b) :=
    (hKcont.mul ((hpolycont i).mul (hpolycont j))).mul hfcomp
  have hG2_cont : ContinuousOn G2 (Set.Icc a b) :=
    (hKcont.mul ((hpolycont i).mul (hpolycont j))).mul continuousOn_const
  have hG1_int : IntervalIntegrable G1 volume a b :=
    hG1_cont.intervalIntegrable_of_Icc hab
  have hG2_int : IntervalIntegrable G2 volume a b :=
    hG2_cont.intervalIntegrable_of_Icc hab
  have hAmat : (d.Amat hk.K x pt c) i j =
      d.f x * ∫ u in a..b, polyVec p u i * polyVec p u j * hk.K u := by
    simp [DGP.Amat, kernelMomentMatrix, a, b]
  have hG2_eq : (∫ u in a..b, G2 u) =
      d.f x * ∫ u in a..b, polyVec p u i * polyVec p u j * hk.K u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [G2]
    ring
  have hsub : (∫ u in a..b, G1 u) - (∫ u in a..b, G2 u) =
      ∫ u in a..b, (G1 u - G2 u) :=
    (intervalIntegral.integral_sub hG1_int hG2_int).symm
  calc
    |(∫ u in a..b, G1 u) - (d.Amat hk.K x pt c) i j|
        = |∫ u in a..b, (G1 u - G2 u)| := by rw [hAmat, ← hG2_eq, hsub]
    _ ≤ (M * L * h) * (b - a) := by
          apply intervalIntegral_abs_le_const hab hMnonneg (hG1_cont.sub hG2_cont)
          intro u hu
          have huIcc : u ∈ Set.Icc (intervalBounds pt c).1 (intervalBounds pt c).2 := by
            simpa [a, b] using hu
          have humem : u ∈ Set.Icc (-1 : ℝ) 1 :=
            mem_Icc_neg_one_one_of_mem_region hc0 hc1 huIcc
          have h1 : |polyVec p u i| ≤ 1 := polyVec_abs_le_one p humem i
          have h2 : |polyVec p u j| ≤ 1 := polyVec_abs_le_one p humem j
          have hKb : |hk.K u| ≤ M := hM u
          have hfu : |d.f (x + h * u) - d.f x| ≤ L * h := by
            have hd := hL (x + h * u) (hreg u huIcc) x hx
            have harg2 : x - (x + h * u) = -(h * u) := by ring
            rw [abs_sub_comm, harg2, abs_neg] at hd
            have huabs : |u| ≤ 1 := by
              rw [Set.mem_Icc] at humem
              exact abs_le.mpr humem
            have hhu : |h * u| ≤ h := by
              rw [abs_mul, abs_of_pos hh]
              nlinarith [abs_nonneg u, huabs]
            exact hd.trans (mul_le_mul_of_nonneg_left hhu hL0)
          have hG : |G1 u - G2 u| ≤ M * L * h := by
            have hdiff : G1 u - G2 u =
                hk.K u * (polyVec p u i * polyVec p u j) * (d.f (x + h * u) - d.f x) := by
              dsimp only [G1, G2]
              ring
            rw [hdiff, abs_mul, abs_mul]
            calc
              |hk.K u| * |polyVec p u i * polyVec p u j| * |d.f (x + h * u) - d.f x|
                  ≤ M * (1 * 1) * (L * h) := by
                    gcongr
                    · rw [abs_mul]
                      exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = M * L * h := by ring
          simpa [a, b] using hG
    _ = M * L * (b - a) * h := by ring

lemma indicator_abs_le_mul_f_eq (f : ℝ → ℝ) (x h : ℝ) :
    (fun t : ℝ => (if |t - x| ≤ h then (1 : ℝ) else 0) * f t) =
      (Set.Icc (x - h) (x + h)).indicator f := by
  funext t
  by_cases ht : |t - x| ≤ h
  · have hmem : t ∈ Set.Icc (x - h) (x + h) := by
      rw [Set.mem_Icc, abs_le] at *
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [ht, Set.indicator, hmem]
  · have hmem : t ∉ Set.Icc (x - h) (x + h) := by
      intro h'
      exact ht (abs_le.mpr ⟨by linarith [h'.1], by linarith [h'.2]⟩)
    simp [ht, Set.indicator, hmem]

lemma integral_indicator_abs_le_mul_f {p : ℕ} (d : DGP p) {x h : ℝ} (hh : 0 ≤ h)
    {Mf : ℝ} (hMf0 : 0 ≤ Mf) (hMf : ∀ t ∈ Set.Icc d.xL d.xU, d.f t ≤ Mf) :
    (∫ t, (if |t - x| ≤ h then (1 : ℝ) else 0) * d.f t ∂volume) ≤ 2 * Mf * h := by
  have hMf_all : ∀ t, d.f t ≤ Mf := by
    intro t
    by_cases ht : t ∈ Set.Icc d.xL d.xU
    · exact hMf t ht
    · have hz : d.f t = 0 := by
        apply d.hf_support
        have hnot : ¬ (d.xL ≤ t ∧ t ≤ d.xU) := by simpa [Set.mem_Icc] using ht
        rcases not_and_or.mp hnot with hlt | hgt
        · exact Or.inl (not_le.mp hlt)
        · exact Or.inr (not_le.mp hgt)
      rw [hz]
      exact hMf0
  have hfun : (fun t : ℝ => (if |t - x| ≤ h then (1 : ℝ) else 0) * d.f t) =
      (Set.Icc (x - h) (x + h)).indicator d.f := by
    funext t
    by_cases ht : |t - x| ≤ h
    · have hmem : t ∈ Set.Icc (x - h) (x + h) := by
        rw [Set.mem_Icc, abs_le] at *
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [ht, Set.indicator, hmem]
    · have hmem : t ∉ Set.Icc (x - h) (x + h) := by
        intro h'
        exact ht (abs_le.mpr ⟨by linarith [h'.1], by linarith [h'.2]⟩)
      simp [ht, Set.indicator, hmem]
  rw [hfun, integral_indicator measurableSet_Icc]
  have h1 : (∫ t in Set.Icc (x - h) (x + h), d.f t) = ∫ t in x - h..x + h, d.f t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : x - h ≤ x + h)]
  rw [h1]
  have hhab : x - h ≤ x + h := by linarith
  have hfint : IntervalIntegrable d.f volume (x - h) (x + h) := d.hf_integrable.intervalIntegrable
  have hconst : IntervalIntegrable (fun _ : ℝ => Mf) volume (x - h) (x + h) :=
    intervalIntegrable_const
  have hle : (∫ t in x - h..x + h, d.f t) ≤ ∫ t in x - h..x + h, Mf := by
    apply intervalIntegral.integral_mono_on hhab hfint hconst
    intro t _
    exact hMf_all t
  have hval : (∫ t in x - h..x + h, Mf) = Mf * ((x + h) - (x - h)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

lemma variance_gramEntry_le {p : ℕ} (d : DGP p) (hk : Kernel) {M Mf : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ u, |hk.K u| ≤ M) (hMf0 : 0 ≤ Mf)
    (hMf : ∀ t ∈ Set.Icc d.xL d.xU, d.f t ≤ Mf)
    {x h : ℝ} (hh : 0 < h) (i j : Fin (p + 1)) :
    variance (gramEntry p hk.K x h i j) (densityMeasure d.f) ≤ (2 * M ^ 2 * Mf) / h := by
  letI := d.hprob
  have hmeas := measurable_gramEntry hk x h i j
  have hvar : variance (gramEntry p hk.K x h i j) (densityMeasure d.f) ≤
      ∫ t, gramEntry p hk.K x h i j t ^ 2 ∂(densityMeasure d.f) :=
    variance_le_expectation_sq (μ := densityMeasure d.f) hmeas.aestronglyMeasurable
  have hg_sq_le : ∀ t, (gramEntry p hk.K x h i j t) ^ 2 ≤ (M / h) ^ 2 := by
    intro t
    by_cases ht : |t - x| ≤ h
    · have hbound : |gramEntry p hk.K x h i j t| ≤ M / h :=
        gramEntry_abs_le hk hM0 hM hh i j t
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
    · have hgt_abs : h < |t - x| := lt_of_not_ge ht
      have hgt : (1 : ℝ) < |(t - x) / h| := by
        rw [abs_div, abs_of_pos hh, lt_div_iff₀ hh]
        simpa using hgt_abs
      have hKzero : hk.K ((t - x) / h) = 0 := by
        apply hk.h_support
        rcases lt_abs.mp hgt with hpos | hneg
        · exact Or.inr hpos
        · exact Or.inl (by linarith)
      have hg0 : gramEntry p hk.K x h i j t = 0 := by
        simp [gramEntry, hKzero]
      rw [hg0]
      simp [sq_nonneg]
  have hpt : ∀ t, d.f t * (gramEntry p hk.K x h i j t) ^ 2 ≤
      (M ^ 2 / h ^ 2) * ((if |t - x| ≤ h then (1 : ℝ) else 0) * d.f t) := by
    intro t
    by_cases ht : |t - x| ≤ h
    · simp only [ht, if_true, one_mul]
      calc
        d.f t * (gramEntry p hk.K x h i j t) ^ 2
            ≤ d.f t * (M / h) ^ 2 :=
              mul_le_mul_of_nonneg_left (hg_sq_le t) (d.hf_nonneg t)
        _ = (M ^ 2 / h ^ 2) * d.f t := by rw [div_pow]; ring
    · have hgt_abs : h < |t - x| := lt_of_not_ge ht
      have hgt : (1 : ℝ) < |(t - x) / h| := by
        rw [abs_div, abs_of_pos hh, lt_div_iff₀ hh]
        simpa using hgt_abs
      have hKzero : hk.K ((t - x) / h) = 0 := by
        apply hk.h_support
        rcases lt_abs.mp hgt with hpos | hneg
        · exact Or.inr hpos
        · exact Or.inl (by linarith)
      have hg0 : gramEntry p hk.K x h i j t = 0 := by
        simp [gramEntry, hKzero]
      simp [ht, hg0]
  have hdom_int : Integrable (fun t : ℝ => (M ^ 2 / h ^ 2) * d.f t) volume :=
    d.hf_integrable.const_mul (M ^ 2 / h ^ 2)
  have hLHS_int : Integrable (fun t : ℝ => d.f t * (gramEntry p hk.K x h i j t) ^ 2) volume := by
    refine hdom_int.mono' ?_ ?_
    · simpa [sq] using (d.hf_meas.mul (hmeas.mul hmeas)).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (d.hf_nonneg t) (sq_nonneg _))]
      calc
        d.f t * (gramEntry p hk.K x h i j t) ^ 2
            ≤ d.f t * (M / h) ^ 2 :=
              mul_le_mul_of_nonneg_left (hg_sq_le t) (d.hf_nonneg t)
        _ = (M ^ 2 / h ^ 2) * d.f t := by rw [div_pow]; ring
  have hind_int : Integrable (fun t : ℝ => (if |t - x| ≤ h then (1 : ℝ) else 0) * d.f t) volume := by
    rw [indicator_abs_le_mul_f_eq]
    exact d.hf_integrable.indicator measurableSet_Icc
  have hRHS_int : Integrable (fun t : ℝ =>
      (M ^ 2 / h ^ 2) * ((if |t - x| ≤ h then (1 : ℝ) else 0) * d.f t)) volume :=
    hind_int.const_mul (M ^ 2 / h ^ 2)
  have hmono := integral_mono hLHS_int hRHS_int hpt
  have hfactor : (∫ t : ℝ, (M ^ 2 / h ^ 2) *
        ((if |t - x| ≤ h then (1 : ℝ) else 0) * d.f t) ∂volume) =
      (M ^ 2 / h ^ 2) * (∫ t : ℝ, (if |t - x| ≤ h then (1 : ℝ) else 0) * d.f t ∂volume) :=
    integral_const_mul _ _
  have hbound_ind := integral_indicator_abs_le_mul_f (d := d) (x := x) hh.le hMf0 hMf
  have hfinal : (∫ t : ℝ, (M ^ 2 / h ^ 2) *
        ((if |t - x| ≤ h then (1 : ℝ) else 0) * d.f t) ∂volume) ≤ (2 * M ^ 2 * Mf) / h := by
    rw [hfactor]
    calc
      (M ^ 2 / h ^ 2) * (∫ t : ℝ, (if |t - x| ≤ h then (1 : ℝ) else 0) * d.f t ∂volume)
          ≤ (M ^ 2 / h ^ 2) * (2 * Mf * h) := by
            exact mul_le_mul_of_nonneg_left hbound_ind (by positivity)
      _ = (2 * M ^ 2 * Mf) / h := by field_simp [hh.ne']
  have h_integral : (∫ t, gramEntry p hk.K x h i j t ^ 2 ∂(densityMeasure d.f)) ≤
      (2 * M ^ 2 * Mf) / h := by
    rw [d.densityIntegral]
    exact hmono.trans hfinal
  exact hvar.trans h_integral

end DGP

/-! ### Convergence-in-measure helpers -/

lemma tendstoInMeasure_add_of_prob {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : ℕ → Ω → E} {f0 g0 : Ω → E}
    (hf : TendstoInMeasure μ f atTop f0) (hg : TendstoInMeasure μ g atTop g0) :
    TendstoInMeasure μ (fun n ω => f n ω + g n ω) atTop (fun ω => f0 ω + g0 ω) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf hg ⊢
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hsub : ∀ n, {ω | ε ≤ ‖f n ω + g n ω - (f0 ω + g0 ω)‖} ⊆
      {ω | ε / 2 ≤ ‖f n ω - f0 ω‖} ∪ {ω | ε / 2 ≤ ‖g n ω - g0 ω‖} := by
    intro n ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : ‖f n ω - f0 ω‖ < ε / 2 := lt_of_not_ge hnot.1
    have h2 : ‖g n ω - g0 ω‖ < ε / 2 := lt_of_not_ge hnot.2
    have htri : ‖(f n ω + g n ω) - (f0 ω + g0 ω)‖ ≤
        ‖f n ω - f0 ω‖ + ‖g n ω - g0 ω‖ := by
      simpa [add_sub_add_comm] using norm_add_le (f n ω - f0 ω) (g n ω - g0 ω)
    have hω' : ε ≤ ‖(f n ω + g n ω) - (f0 ω + g0 ω)‖ := hω
    linarith
  have hsum : Tendsto (fun n => μ.real {ω | ε / 2 ≤ ‖f n ω - f0 ω‖} +
      μ.real {ω | ε / 2 ≤ ‖g n ω - g0 ω‖}) atTop (𝓝 0) :=
    by simpa using (hf (ε / 2) hhalf).add (hg (ε / 2) hhalf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · exact Filter.Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards with n
    calc
      μ.real {ω | ε ≤ ‖f n ω + g n ω - (f0 ω + g0 ω)‖}
          ≤ μ.real ({ω | ε / 2 ≤ ‖f n ω - f0 ω‖} ∪
              {ω | ε / 2 ≤ ‖g n ω - g0 ω‖}) := measureReal_mono (hsub n)
      _ ≤ μ.real {ω | ε / 2 ≤ ‖f n ω - f0 ω‖} +
            μ.real {ω | ε / 2 ≤ ‖g n ω - g0 ω‖} := measureReal_union_le _ _

lemma tendstoInMeasure_sub_of_prob {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : ℕ → Ω → E} {f0 g0 : Ω → E}
    (hf : TendstoInMeasure μ f atTop f0) (hg : TendstoInMeasure μ g atTop g0) :
    TendstoInMeasure μ (fun n ω => f n ω - g n ω) atTop (fun ω => f0 ω - g0 ω) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf hg ⊢
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hsub : ∀ n, {ω | ε ≤ ‖f n ω - g n ω - (f0 ω - g0 ω)‖} ⊆
      {ω | ε / 2 ≤ ‖f n ω - f0 ω‖} ∪ {ω | ε / 2 ≤ ‖g n ω - g0 ω‖} := by
    intro n ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : ‖f n ω - f0 ω‖ < ε / 2 := lt_of_not_ge hnot.1
    have h2 : ‖g n ω - g0 ω‖ < ε / 2 := lt_of_not_ge hnot.2
    have htri : ‖(f n ω - g n ω) - (f0 ω - g0 ω)‖ ≤
        ‖f n ω - f0 ω‖ + ‖g n ω - g0 ω‖ := by
      simpa [sub_sub_sub_comm] using norm_sub_le (f n ω - f0 ω) (g n ω - g0 ω)
    have hω' : ε ≤ ‖(f n ω - g n ω) - (f0 ω - g0 ω)‖ := hω
    linarith
  have hsum : Tendsto (fun n => μ.real {ω | ε / 2 ≤ ‖f n ω - f0 ω‖} +
      μ.real {ω | ε / 2 ≤ ‖g n ω - g0 ω‖}) atTop (𝓝 0) :=
    by simpa using (hf (ε / 2) hhalf).add (hg (ε / 2) hhalf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · exact Filter.Eventually.of_forall fun _ => measureReal_nonneg
  · filter_upwards with n
    calc
      μ.real {ω | ε ≤ ‖f n ω - g n ω - (f0 ω - g0 ω)‖}
          ≤ μ.real ({ω | ε / 2 ≤ ‖f n ω - f0 ω‖} ∪
              {ω | ε / 2 ≤ ‖g n ω - g0 ω‖}) := measureReal_mono (hsub n)
      _ ≤ μ.real {ω | ε / 2 ≤ ‖f n ω - f0 ω‖} +
            μ.real {ω | ε / 2 ≤ ‖g n ω - g0 ω‖} := measureReal_union_le _ _

lemma tendstoInMeasure_zero_of_norm_le_prob {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hY : TendstoInMeasure μ Y atTop (fun _ => 0))
    (hle : ∀ n ω, ‖X n ω‖ ≤ ‖Y n ω‖) :
    TendstoInMeasure μ X atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hY ⊢
  intro ε hε
  have hY' : Tendsto (fun n => μ.real {ω | ε ≤ ‖Y n ω‖}) atTop (𝓝 0) := by
    simpa using hY ε hε
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_ hY'
  filter_upwards with n
  refine measureReal_mono ?_
  intro ω hω
  have hω' : ε ≤ ‖X n ω‖ := by simpa using hω
  have hle' : ‖X n ω‖ ≤ ‖Y n ω‖ := hle n ω
  exact le_trans hω' hle'

lemma tendstoInMeasure_const_of_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n _ => x n) atTop (fun _ => (0 : ℝ)) := by
  refine tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) ?_
  filter_upwards with ω
  simpa using hx

lemma tendstoInMeasure_const_zero {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ] :
    TendstoInMeasure μ (fun (_ : ℕ) (_ : Ω) => (0 : E)) atTop (fun _ => 0) := by
  exact tendstoInMeasure_of_tendsto_ae (f := fun (_ : ℕ) (_ : Ω) => (0 : E))
    (fun _ => aestronglyMeasurable_const)
    (Filter.Eventually.of_forall fun _ => tendsto_const_nhds)

lemma tendstoInMeasure_const_mul_prob {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ℕ → Ω → E} {f0 : Ω → E} (c : ℝ)
    (hf : TendstoInMeasure μ f atTop f0) :
    TendstoInMeasure μ (fun n ω => c • f n ω) atTop (fun ω => c • f0 ω) := by
  by_cases hc : c = 0
  · subst hc
    simpa using (tendstoInMeasure_const_zero (Ω := Ω) (E := E) (μ := μ))
  have hcabs : 0 < |c| := abs_pos.mpr hc
  rw [tendstoInMeasure_iff_measureReal_norm] at hf ⊢
  intro ε hε
  have hε' : 0 < ε / |c| := div_pos hε hcabs
  have hset : ∀ n, {ω | ε ≤ ‖c • f n ω - c • f0 ω‖} =
      {ω | ε / |c| ≤ ‖f n ω - f0 ω‖} := by
    intro n
    ext ω
    simp only [Set.mem_setOf_eq]
    have hrewrite : c • f n ω - c • f0 ω = c • (f n ω - f0 ω) := by
      rw [smul_sub]
    rw [hrewrite, norm_smul, Real.norm_eq_abs]
    rw [div_le_iff₀ hcabs, mul_comm]
  simpa [hset] using hf (ε / |c|) hε'

lemma tendstoInMeasure_zero_of_finset_sum {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) {f : ι → ℕ → Ω → E}
    (hf : ∀ i ∈ s, TendstoInMeasure μ (f i) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ s, f i n ω) atTop (fun _ => 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (tendstoInMeasure_const_zero (Ω := Ω) (E := E) (μ := μ))
  | insert a s ha ih =>
      have ha' : TendstoInMeasure μ (f a) atTop (fun _ => 0) :=
        hf a (Finset.mem_insert_self a s)
      have hih : TendstoInMeasure μ (fun n ω => ∑ i ∈ s, f i n ω) atTop (fun _ => 0) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hsum := tendstoInMeasure_add_of_prob ha' hih
      simpa [Finset.sum_insert ha] using hsum

lemma tendsto_nh_top_of_nh2_top {ns : ℕ → ℕ} {h : ℕ → ℝ}
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2 : Tendsto (fun n => (ns n : ℝ) * (h n) ^ 2) atTop atTop) :
    Tendsto (fun n => (ns n : ℝ) * h n) atTop atTop := by
  refine Filter.tendsto_atTop_mono' atTop ?_ hnh2
  filter_upwards [hh_pos, hh_zero.eventually (Iio_mem_nhds zero_lt_one)] with n hpos hlt
  have hle : h n ≤ 1 := le_of_lt hlt
  have hsq_le : (h n) ^ 2 ≤ h n := by nlinarith
  exact mul_le_mul_of_nonneg_left hsq_le (by positivity)

/-! ### Matrix norm and inverse perturbation -/

section MatrixNorm
variable {p : ℕ}

noncomputable local instance : NormedRing (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :=
  Matrix.linftyOpNormedRing (n := Fin (p + 1)) (α := ℝ)

noncomputable local instance : NormedAlgebra ℝ (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :=
  Matrix.linftyOpNormedAlgebra (n := Fin (p + 1)) (R := ℝ) (α := ℝ)

noncomputable def gramSampleInv (p : ℕ) (K : ℝ → ℝ) (n : ℕ) (h x : ℝ)
    (ω : SampleSpace) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (gramSample p K n h x ω)⁻¹

noncomputable def gramSampleSubAmat {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (n : ℕ) (h x : ℝ)
    (pt : PointType) (c : ℝ) (ω : SampleSpace) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  gramSample p K n h x ω - d.Amat K x pt c

noncomputable def amatInv {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (pt : PointType) (c : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (d.Amat K x pt c)⁻¹

noncomputable def gramSampleInvDiff {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (n : ℕ) (h x : ℝ)
    (pt : PointType) (c : ℝ) (ω : SampleSpace) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  gramSampleInv p K n h x ω - amatInv d K x pt c

noncomputable def GramInvGood {p : ℕ} (d : DGP p) (K : ℝ → ℝ)
    (G : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (x : ℝ)
    (pt : PointType) (c : ℝ) (C0 : ℝ) : Prop :=
  IsUnit G ∧
    ‖G⁻¹ - amatInv d K x pt c‖ ≤ 2 * C0 ^ 2 * ‖G - d.Amat K x pt c‖ ∧
    ‖G⁻¹‖ ≤ 2 * C0

lemma inverse_one_sub_norm_le_two {t : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (ht : ‖t‖ ≤ 1 / 2) :
    ‖Ring.inverse (1 - t)‖ ≤ 2 := by
  have ht_lt : ‖t‖ < 1 := by linarith
  have hsum : Summable (fun k : ℕ => t ^ k) := summable_geometric_of_norm_lt_one ht_lt
  have hgeom : ‖Ring.inverse (1 - t)‖ ≤ ∑' k : ℕ, ‖t ^ k‖ := by
    rw [← geom_series_eq_inverse t ht_lt]
    exact norm_tsum_le_tsum_norm hsum.norm
  have hnorm_le : (∑' k : ℕ, ‖t ^ k‖) ≤ ∑' k : ℕ, ‖t‖ ^ k := by
    exact hsum.norm.tsum_le_tsum (fun k => norm_pow_le t k)
      (by simpa using summable_geometric_of_lt_one (norm_nonneg t) ht_lt)
  have hreal : (∑' k : ℕ, ‖t‖ ^ k) = (1 - ‖t‖)⁻¹ := by
    simpa using tsum_geometric_of_lt_one (norm_nonneg t) ht_lt
  have hinv_le : (1 - ‖t‖)⁻¹ ≤ 2 := by
    have h1 : 1 - ‖t‖ ≥ 1 / 2 := by linarith
    have hpos : 0 < 1 - ‖t‖ := by linarith
    rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]
    norm_num
    linarith
  calc
    ‖Ring.inverse (1 - t)‖ ≤ ∑' k : ℕ, ‖t ^ k‖ := hgeom
    _ ≤ ∑' k : ℕ, ‖t‖ ^ k := hnorm_le
    _ = (1 - ‖t‖)⁻¹ := hreal
    _ ≤ 2 := hinv_le

lemma matrix_inv_perturb_bound
    (A G : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (hA : IsUnit A)
    (ht : ‖A⁻¹ * (G - A)‖ ≤ 1 / 2) :
    IsUnit G ∧ ‖G⁻¹ - A⁻¹‖ ≤ 2 * ‖A⁻¹‖ ^ 2 * ‖G - A‖ ∧
      ‖G⁻¹‖ ≤ 2 * ‖A⁻¹‖ := by
  let B := A⁻¹
  let t := B * (G - A)
  have hAB : A * B = 1 := by
    simpa [B, Matrix.nonsing_inv_eq_ringInverse] using Ring.mul_inverse_cancel A hA
  have hBA : B * A = 1 := by
    simpa [B, Matrix.nonsing_inv_eq_ringInverse] using Ring.inverse_mul_cancel A hA
  have ht_lt : ‖t‖ < 1 := by linarith
  have hG_eq : G = A * (1 - (-t)) := by
    dsimp [t]
    rw [sub_neg_eq_add, mul_add, mul_one]
    change G = A + A * (B * (G - A))
    rw [← mul_assoc, hAB, one_mul]
    abel
  have ht_neg : ‖-t‖ < 1 := by simpa using ht_lt
  let U : (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)ˣ := Units.oneSub (-t) ht_neg
  let aUnit : (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)ˣ := hA.unit
  have haUnit : (aUnit : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) = A := hA.unit_spec
  have hG_unit_spec : ((aUnit * U : (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)ˣ) :
      Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) = G := by
    rw [Units.val_mul, haUnit, hG_eq]
    rfl
  have hG_unit : IsUnit G := by
    rw [← hG_unit_spec]
    exact (aUnit * U).isUnit
  have hU_norm : ‖Ring.inverse (1 - (-t))‖ ≤ 2 :=
    inverse_one_sub_norm_le_two (t := -t) (by simpa using ht)
  have hGinv_eq : G⁻¹ = Ring.inverse (1 - (-t)) * B := by
    calc
      G⁻¹ = Ring.inverse G := Matrix.nonsing_inv_eq_ringInverse G
      _ = Ring.inverse ↑(aUnit * U) := by rw [← hG_unit_spec]
      _ = ↑((aUnit * U)⁻¹) := Ring.inverse_unit _
      _ = ↑(U⁻¹ * aUnit⁻¹) := by rw [_root_.mul_inv_rev]
      _ = ↑U⁻¹ * ↑aUnit⁻¹ := rfl
      _ = Ring.inverse (1 - (-t)) * B := by
        have hUinv : (↑U⁻¹ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) =
            Ring.inverse (1 - (-t)) := by
          simpa [U] using (Ring.inverse_unit U).symm
        have hAinv : (↑aUnit⁻¹ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) = B := by
          rw [← Ring.inverse_unit aUnit]
          simpa [B, haUnit] using (Matrix.nonsing_inv_eq_ringInverse A).symm
        rw [hUinv, hAinv]
  have hGinv_norm : ‖G⁻¹‖ ≤ 2 * ‖A⁻¹‖ := by
    rw [hGinv_eq]
    calc
      ‖Ring.inverse (1 - (-t)) * B‖ ≤ ‖Ring.inverse (1 - (-t))‖ * ‖B‖ :=
        norm_mul_le _ _
      _ ≤ 2 * ‖B‖ :=
        mul_le_mul_of_nonneg_right hU_norm (norm_nonneg B)
      _ = 2 * ‖A⁻¹‖ := by rfl
  have hdiff : G⁻¹ - A⁻¹ = G⁻¹ * (A - G) * A⁻¹ := by
    simpa [B] using (Matrix.inv_sub_inv (A := G) (B := A) (by simp [hG_unit, hA]))
  have hdiff_norm : ‖G⁻¹ - A⁻¹‖ ≤ 2 * ‖A⁻¹‖ ^ 2 * ‖G - A‖ := by
    calc
      ‖G⁻¹ - A⁻¹‖ = ‖G⁻¹ * (A - G) * A⁻¹‖ := by rw [hdiff]
      _ ≤ (‖G⁻¹‖ * ‖A - G‖) * ‖A⁻¹‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = (‖G⁻¹‖ * ‖G - A‖) * ‖A⁻¹‖ := by rw [norm_sub_rev A G]
      _ ≤ (2 * ‖A⁻¹‖ * ‖G - A‖) * ‖A⁻¹‖ := by gcongr
      _ = 2 * ‖A⁻¹‖ ^ 2 * ‖G - A‖ := by ring
  exact ⟨hG_unit, hdiff_norm, hGinv_norm⟩

lemma norm_matrix_le_sum_entries (M : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    ‖M‖ ≤ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), |M i j| := by
  let q : ℝ≥0 := (Finset.univ : Finset (Fin (p + 1))).sup
    fun i : Fin (p + 1) => ∑ j : Fin (p + 1), ‖M i j‖₊
  have hsup : q ≤ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), ‖M i j‖₊ := by
    rw [Finset.sup_le_iff]
    intro i _
    exact Finset.single_le_sum (f := fun i' : Fin (p + 1) => ∑ j : Fin (p + 1), ‖M i' j‖₊)
      (fun _ _ => zero_le _) (Finset.mem_univ i)
  have hsupR : (q : ℝ) ≤ ((∑ i : Fin (p + 1), ∑ j : Fin (p + 1), ‖M i j‖₊ : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr hsup
  rw [Matrix.linfty_opNorm_def]
  simpa [q, NNReal.coe_sum, Real.norm_eq_abs] using hsupR

namespace DGP
variable {p : ℕ} (d : DGP p) (hk : Kernel)

lemma Amat_norm_le {Mf : ℝ} (hMf0 : 0 ≤ Mf)
    (hMf : ∀ t ∈ Set.Icc d.xL d.xU, d.f t ≤ Mf) {x : ℝ} (hx : x ∈ Set.Icc d.xL d.xU)
    (pt : PointType) (c : ℝ) :
    ‖d.Amat hk.K x pt c‖ ≤ Mf * ‖kernelMomentMatrix hk.K p pt c‖ := by
  rw [DGP.Amat, norm_smul]
  have hfx_nonneg : 0 ≤ d.f x := d.hf_nonneg x
  rw [Real.norm_eq_abs, abs_of_nonneg hfx_nonneg]
  exact mul_le_mul_of_nonneg_right (hMf x hx) (norm_nonneg _)

lemma Amat_inv_eq (x : ℝ) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx : x ∈ Set.Icc d.xL d.xU) :
    (d.Amat hk.K x pt c)⁻¹ = (d.f x)⁻¹ • (kernelMomentMatrix hk.K p pt c)⁻¹ := by
  let u : ℝˣ := Units.mk0 (d.f x) (ne_of_gt (d.hf_pos x hx))
  have hSunit : IsUnit (kernelMomentMatrix hk.K p pt c) :=
    (hk.kernelMomentMatrix_posDef p pt c hc0 hc1).isUnit
  have hSdet : IsUnit (kernelMomentMatrix hk.K p pt c).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSunit
  have h := Matrix.inv_smul' (A := kernelMomentMatrix hk.K p pt c) u hSdet
  simpa [DGP.Amat, u] using h

lemma Amat_inv_norm_le {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ t ∈ Set.Icc d.xL d.xU, m ≤ d.f t) {x : ℝ} (hx : x ∈ Set.Icc d.xL d.xU)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ‖(d.Amat hk.K x pt c)⁻¹‖ ≤ m⁻¹ * ‖(kernelMomentMatrix hk.K p pt c)⁻¹‖ := by
  rw [d.Amat_inv_eq hk x pt c hc0 hc1 hx, norm_smul]
  have hfx_pos : 0 < d.f x := d.hf_pos x hx
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfx_pos)]
  have hinv : (d.f x)⁻¹ ≤ m⁻¹ := inv_anti₀ hm0 (hm x hx)
  exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)

end DGP

end MatrixNorm

section Lemma1
variable {p : ℕ}

noncomputable local instance : NormedRing (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :=
  Matrix.linftyOpNormedRing (n := Fin (p + 1)) (α := ℝ)

noncomputable local instance : NormedAlgebra ℝ (Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :=
  Matrix.linftyOpNormedAlgebra (n := Fin (p + 1)) (R := ℝ) (α := ℝ)

lemma measurable_gramSample_entry (p : ℕ) (hk : Kernel) (n : ℕ) (h x : ℝ)
    (i j : Fin (p + 1)) :
    Measurable (fun ω => gramSample p hk.K n h x ω i j) := by
  have heq : (fun ω => gramSample p hk.K n h x ω i j) =
      sampleMean n (gramEntry p hk.K x h i j) := by
    funext ω
    exact gramSample_entry p hk.K n h x ω i j
  rw [heq]
  unfold sampleMean
  have hg : Measurable (gramEntry p hk.K x h i j) := measurable_gramEntry hk x h i j
  exact measurable_const.mul (Finset.measurable_sum _ fun i' _ =>
    hg.comp (measurable_obs (i' : ℕ)))

lemma DGP.integral_sq_gramSample_entry_sub_Amat_le
    (d : DGP p) (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {ns : ℕ → ℕ} {h x : ℕ → ℝ}
    (heval : EvaluationSequence d pt c h x) (hns_pos : ∀ n, 0 < ns n)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    {M Mf L : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u, |hk.K u| ≤ M)
    (hMf0 : 0 ≤ Mf) (hMf : ∀ t ∈ Set.Icc d.xL d.xU, d.f t ≤ Mf)
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ Set.Icc d.xL d.xU, ∀ y ∈ Set.Icc d.xL d.xU,
      |d.f y - d.f x| ≤ L * |y - x|)
    (i j : Fin (p + 1)) :
    ∀ᶠ n in atTop,
      ∫ ω, (gramSample p hk.K (ns n) (h n) (x n) ω i j -
          (d.Amat hk.K (x n) pt c) i j) ^ 2
          ∂(sampleMeasure (densityMeasure d.f)) ≤
        2 * M ^ 2 * Mf / ((ns n : ℝ) * h n) +
          (M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h n) ^ 2 := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  have hx_event := DGP.EvaluationSequence.eventually_mem_support d (pt := pt) (c := c)
    heval hh_pos hc0 hc1
  have hreg_event := DGP.EvaluationSequence.eventually_region_mem_support d (pt := pt) (c := c)
    heval hh_pos hc0 hc1
  have hregion_event := d.integral_gramEntry_eq_region (hk := hk) (pt := pt) (c := c)
    heval hh_pos hc0 hc1 i j
  filter_upwards [hh_pos, hx_event, hreg_event, hregion_event] with n hhn hx hreg hregion
  let g : ℝ → ℝ := gramEntry p hk.K (x n) (h n) i j
  have hg_meas : Measurable g := measurable_gramEntry hk (x n) (h n) i j
  have hg_Lp : MemLp g 2 μ := memLp_gramEntry d hk hM0 hM hhn i j
  have hnne : ns n ≠ 0 := Nat.ne_of_gt (hns_pos n)
  have hnR : (ns n : ℝ) ≠ 0 := by exact_mod_cast hnne
  have hhR : h n ≠ 0 := hhn.ne'
  have hgs : ∀ ω, gramSample p hk.K (ns n) (h n) (x n) ω i j =
      sampleMean (ns n) g ω := fun ω =>
    gramSample_entry p hk.K (ns n) (h n) (x n) ω i j
  simp_rw [hgs]
  have hsq := integral_sq_sampleMean_sub_const μ hg_meas hg_Lp hnne
    ((d.Amat hk.K (x n) pt c) i j)
  rw [hsq]
  have hvar : variance g μ ≤ (2 * M ^ 2 * Mf) / h n :=
    d.variance_gramEntry_le hk hM0 hM hMf0 hMf hhn i j
  have hvar_div : variance g μ / (ns n : ℝ) ≤
      2 * M ^ 2 * Mf / ((ns n : ℝ) * h n) := by
    calc
      variance g μ / (ns n : ℝ) ≤ ((2 * M ^ 2 * Mf) / h n) / (ns n : ℝ) :=
        div_le_div_of_nonneg_right hvar (by positivity)
      _ = 2 * M ^ 2 * Mf / ((ns n : ℝ) * h n) := by
        field_simp [hnR, hhR]
  have hmean_abs : |(∫ t, g t ∂μ) - (d.Amat hk.K (x n) pt c) i j| ≤
      M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h n := by
    rw [hregion]
    exact d.abs_regionIntegral_gramEntry_sub_Amat_entry hk hc0 hc1 hM0 hM hL0 hL
      hhn hx hreg i j
  have hCnonneg : 0 ≤ M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h n := by
    have hb := (intervalBounds_lt pt c hc0).le
    exact mul_nonneg (mul_nonneg (mul_nonneg hM0 hL0) (sub_nonneg.mpr hb)) hhn.le
  have hmean_sq : ((∫ t, g t ∂μ) - (d.Amat hk.K (x n) pt c) i j) ^ 2 ≤
      (M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h n) ^ 2 := by
    calc
      ((∫ t, g t ∂μ) - (d.Amat hk.K (x n) pt c) i j) ^ 2
          = |(∫ t, g t ∂μ) - (d.Amat hk.K (x n) pt c) i j| ^ 2 := by rw [sq_abs]
      _ ≤ (M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h n) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hmean_abs 2
  exact add_le_add hvar_div hmean_sq

lemma gramSample_entry_abs_le (p : ℕ) (hk : Kernel) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u, |hk.K u| ≤ M) {n : ℕ} (hn : 0 < n) {h x : ℝ} (hh : 0 < h)
    (ω : SampleSpace) (i j : Fin (p + 1)) :
    |gramSample p hk.K n h x ω i j| ≤ M / h := by
  rw [gramSample_entry]
  unfold sampleMean
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hhR : h ≠ 0 := hh.ne'
  have hsum : |∑ r : Fin n, gramEntry p hk.K x h i j (obs (r : ℕ) ω)| ≤
      ∑ r : Fin n, |gramEntry p hk.K x h i j (obs (r : ℕ) ω)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ r : Fin n, |gramEntry p hk.K x h i j (obs (r : ℕ) ω)| ≤ M / h :=
    fun r => gramEntry_abs_le hk hM0 hM hh i j _
  calc
    |(n : ℝ)⁻¹ * ∑ r : Fin n, gramEntry p hk.K x h i j (obs (r : ℕ) ω)|
        = (n : ℝ)⁻¹ * |∑ r : Fin n, gramEntry p hk.K x h i j (obs (r : ℕ) ω)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))]
    _ ≤ (n : ℝ)⁻¹ * ∑ r : Fin n, |gramEntry p hk.K x h i j (obs (r : ℕ) ω)| :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _r : Fin n, (M / h) := by
          gcongr with r
          exact hterm r
    _ = M / h := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnR, hhR]

lemma DGP.integrable_gramSample_sub_Amat_entry_sq
    (d : DGP p) (hk : Kernel) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u, |hk.K u| ≤ M)
    {ns : ℕ → ℕ} (hns_pos : ∀ n, 0 < ns n)
    {h x : ℕ → ℝ} (pt : PointType) (c : ℝ)
    (n : ℕ) (hhn : 0 < h n) (i j : Fin (p + 1)) :
    Integrable (fun ω => (gramSample p hk.K (ns n) (h n) (x n) ω i j -
      (d.Amat hk.K (x n) pt c) i j) ^ 2) (sampleMeasure (densityMeasure d.f)) := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  let z : SampleSpace → ℝ := fun ω =>
    gramSample p hk.K (ns n) (h n) (x n) ω i j - (d.Amat hk.K (x n) pt c) i j
  have hz_meas : Measurable z :=
    (measurable_gramSample_entry p hk (ns n) (h n) (x n) i j).sub measurable_const
  have hz_bound : ∀ ω, |z ω| ≤ M / h n + |(d.Amat hk.K (x n) pt c) i j| := by
    intro ω
    have hg := gramSample_entry_abs_le p hk hM0 hM (hns_pos n) (h := h n) (x := x n) hhn ω i j
    have hsub : |gramSample p hk.K (ns n) (h n) (x n) ω i j -
        (d.Amat hk.K (x n) pt c) i j| ≤
        |gramSample p hk.K (ns n) (h n) (x n) ω i j| +
          |(d.Amat hk.K (x n) pt c) i j| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (gramSample p hk.K (ns n) (h n) (x n) ω i j),
        neg_abs_le (gramSample p hk.K (ns n) (h n) (x n) ω i j),
        le_abs_self ((d.Amat hk.K (x n) pt c) i j),
        neg_abs_le ((d.Amat hk.K (x n) pt c) i j)]
    linarith [hsub, hg]
  have hCnonneg : 0 ≤ M / h n + |(d.Amat hk.K (x n) pt c) i j| :=
    add_nonneg (div_nonneg hM0 hhn.le) (abs_nonneg _)
  refine Integrable.of_bound ((hz_meas.pow_const 2)).aestronglyMeasurable
    ((M / h n + |(d.Amat hk.K (x n) pt c) i j|) ^ 2) ?_
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    (z ω) ^ 2 = |z ω| ^ 2 := (sq_abs _).symm
    _ ≤ (M / h n + |(d.Amat hk.K (x n) pt c) i j|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hz_bound ω) 2

lemma DGP.integrable_sum_sq_gramSample_sub_Amat
    (d : DGP p) (hk : Kernel) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u, |hk.K u| ≤ M)
    {ns : ℕ → ℕ} (hns_pos : ∀ n, 0 < ns n)
    {h x : ℕ → ℝ} (pt : PointType) (c : ℝ)
    (n : ℕ) (hhn : 0 < h n) :
    Integrable (fun ω => ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      (gramSample p hk.K (ns n) (h n) (x n) ω i j -
        (d.Amat hk.K (x n) pt c) i j) ^ 2) (sampleMeasure (densityMeasure d.f)) := by
  classical
  have hrow : ∀ i : Fin (p + 1), Integrable (fun ω => ∑ j : Fin (p + 1),
      (gramSample p hk.K (ns n) (h n) (x n) ω i j -
        (d.Amat hk.K (x n) pt c) i j) ^ 2) (sampleMeasure (densityMeasure d.f)) := by
    intro i
    exact integrable_finset_sum _ fun j _ =>
      d.integrable_gramSample_sub_Amat_entry_sq hk hM0 hM hns_pos pt c n hhn i j
  exact integrable_finset_sum _ fun i _ => hrow i

lemma DGP.integral_sum_sq_gramSample_sub_Amat_le
    (d : DGP p) (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {ns : ℕ → ℕ} {h x : ℕ → ℝ}
    (heval : EvaluationSequence d pt c h x) (hns_pos : ∀ n, 0 < ns n)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    {M Mf L : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u, |hk.K u| ≤ M)
    (hMf0 : 0 ≤ Mf) (hMf : ∀ t ∈ Set.Icc d.xL d.xU, d.f t ≤ Mf)
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ Set.Icc d.xL d.xU, ∀ y ∈ Set.Icc d.xL d.xU,
      |d.f y - d.f x| ≤ L * |y - x|) :
    ∀ᶠ n in atTop,
      ∫ ω, (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          (gramSample p hk.K (ns n) (h n) (x n) ω i j -
            (d.Amat hk.K (x n) pt c) i j) ^ 2)
          ∂(sampleMeasure (densityMeasure d.f)) ≤
        (((p + 1 : ℕ) : ℝ) ^ 2) *
          (2 * M ^ 2 * Mf / ((ns n : ℝ) * h n) +
            (M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h n) ^ 2) := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  have hentry := fun i j => d.integral_sq_gramSample_entry_sub_Amat_le hk hp pt c hc0 hc1
    heval hns_pos hh_pos hM0 hM hMf0 hMf hL0 hL i j
  have hentry_all : ∀ᶠ n in atTop, ∀ i j : Fin (p + 1),
      ∫ ω, (gramSample p hk.K (ns n) (h n) (x n) ω i j -
          (d.Amat hk.K (x n) pt c) i j) ^ 2 ∂(sampleMeasure μ) ≤
        2 * M ^ 2 * Mf / ((ns n : ℝ) * h n) +
          (M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h n) ^ 2 := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact hentry i j
  filter_upwards [hentry_all, hh_pos] with n hbound hhn
  let B : ℝ := 2 * M ^ 2 * Mf / ((ns n : ℝ) * h n) +
    (M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h n) ^ 2
  let z : Fin (p + 1) → Fin (p + 1) → SampleSpace → ℝ := fun i j ω =>
    gramSample p hk.K (ns n) (h n) (x n) ω i j - (d.Amat hk.K (x n) pt c) i j
  have hrow_int : ∀ i : Fin (p + 1),
      Integrable (fun ω => ∑ j : Fin (p + 1), (z i j ω) ^ 2) (sampleMeasure μ) := by
    intro i
    exact integrable_finset_sum _ fun j _ =>
      d.integrable_gramSample_sub_Amat_entry_sq hk hM0 hM hns_pos pt c n hhn i j
  have hall_int : Integrable (fun ω => ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2)
      (sampleMeasure μ) :=
    integrable_finset_sum _ fun i _ => hrow_int i
  have hint_row : ∀ i : Fin (p + 1),
      ∫ ω, (∑ j : Fin (p + 1), (z i j ω) ^ 2) ∂(sampleMeasure μ) =
        ∑ j : Fin (p + 1), ∫ ω, (z i j ω) ^ 2 ∂(sampleMeasure μ) := by
    intro i
    exact integral_finset_sum _ (fun j _ => d.integrable_gramSample_sub_Amat_entry_sq
      hk hM0 hM hns_pos pt c n hhn i j)
  have hint_all : ∫ ω, (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2)
        ∂(sampleMeasure μ) =
      ∑ i : Fin (p + 1), ∫ ω, (∑ j : Fin (p + 1), (z i j ω) ^ 2) ∂(sampleMeasure μ) :=
    integral_finset_sum _ fun i _ => hrow_int i
  have hcalc : ∫ ω, (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2)
        ∂(sampleMeasure μ) =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), ∫ ω, (z i j ω) ^ 2 ∂(sampleMeasure μ) := by
    rw [hint_all]
    apply Finset.sum_congr rfl
    intro i _
    exact hint_row i
  rw [show (fun ω => ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      (gramSample p hk.K (ns n) (h n) (x n) ω i j -
        (d.Amat hk.K (x n) pt c) i j) ^ 2) =
      (fun ω => ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2) from rfl, hcalc]
  calc
    (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      ∫ ω, (z i j ω) ^ 2 ∂(sampleMeasure μ))
        ≤ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), B := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          exact hbound i j
    _ = (((p + 1 : ℕ) : ℝ) ^ 2) * B := by
          simp [B, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

lemma DGP.integral_norm_gramSample_sub_Amat_sq_le
    (d : DGP p) (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {ns : ℕ → ℕ} {h x : ℕ → ℝ}
    (heval : EvaluationSequence d pt c h x) (hns_pos : ∀ n, 0 < ns n)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    {M Mf L : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u, |hk.K u| ≤ M)
    (hMf0 : 0 ≤ Mf) (hMf : ∀ t ∈ Set.Icc d.xL d.xU, d.f t ≤ Mf)
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ Set.Icc d.xL d.xU, ∀ y ∈ Set.Icc d.xL d.xU,
      |d.f y - d.f x| ≤ L * |y - x|) :
    ∀ᶠ n in atTop,
      ∫ ω, ‖gramSample p hk.K (ns n) (h n) (x n) ω -
          d.Amat hk.K (x n) pt c‖ ^ 2 ∂(sampleMeasure (densityMeasure d.f)) ≤
        (((p + 1 : ℕ) : ℝ) ^ 4) *
          (2 * M ^ 2 * Mf / ((ns n : ℝ) * h n) +
            (M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h n) ^ 2) := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  have hsum_event := d.integral_sum_sq_gramSample_sub_Amat_le hk hp pt c hc0 hc1
    heval hns_pos hh_pos hM0 hM hMf0 hMf hL0 hL
  filter_upwards [hsum_event, hh_pos] with n hsum hhn
  let B : ℝ := 2 * M ^ 2 * Mf / ((ns n : ℝ) * h n) +
    (M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h n) ^ 2
  let z : Fin (p + 1) → Fin (p + 1) → SampleSpace → ℝ := fun i j ω =>
    gramSample p hk.K (ns n) (h n) (x n) ω i j - (d.Amat hk.K (x n) pt c) i j
  have hnorm_pt : ∀ ω, ‖gramSample p hk.K (ns n) (h n) (x n) ω -
      d.Amat hk.K (x n) pt c‖ ^ 2 ≤
      (((p + 1 : ℕ) : ℝ) ^ 2) * ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2 := by
    intro ω
    have hnorm : ‖gramSample p hk.K (ns n) (h n) (x n) ω -
        d.Amat hk.K (x n) pt c‖ ≤
        ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), |z i j ω| := by
      simpa [z] using norm_matrix_le_sum_entries
        (gramSample p hk.K (ns n) (h n) (x n) ω - d.Amat hk.K (x n) pt c)
    have h1 : ‖gramSample p hk.K (ns n) (h n) (x n) ω -
        d.Amat hk.K (x n) pt c‖ ^ 2 ≤
        (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), |z i j ω|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hrow : ∀ i : Fin (p + 1),
        (∑ j : Fin (p + 1), |z i j ω|) ^ 2 ≤
          (((p + 1 : ℕ) : ℝ) * ∑ j : Fin (p + 1), |z i j ω| ^ 2) := by
      intro i
      simpa using sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin (p + 1)))) (f := fun j => |z i j ω|)
    have htot : (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), |z i j ω|) ^ 2 ≤
        (((p + 1 : ℕ) : ℝ) *
          ∑ i : Fin (p + 1), (∑ j : Fin (p + 1), |z i j ω|) ^ 2) := by
      simpa using sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin (p + 1))))
        (f := fun i => ∑ j : Fin (p + 1), |z i j ω|)
    calc
      ‖gramSample p hk.K (ns n) (h n) (x n) ω -
          d.Amat hk.K (x n) pt c‖ ^ 2
          ≤ (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), |z i j ω|) ^ 2 := h1
      _ ≤ (((p + 1 : ℕ) : ℝ) *
            ∑ i : Fin (p + 1), (∑ j : Fin (p + 1), |z i j ω|) ^ 2) := htot
      _ ≤ (((p + 1 : ℕ) : ℝ) *
            ∑ i : Fin (p + 1), (((p + 1 : ℕ) : ℝ) *
              ∑ j : Fin (p + 1), |z i j ω| ^ 2)) := by
              gcongr with i _
              exact hrow i
      _ = (((p + 1 : ℕ) : ℝ) ^ 2) *
            ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), |z i j ω| ^ 2 := by
              rw [← Finset.mul_sum]
              ring
      _ = (((p + 1 : ℕ) : ℝ) ^ 2) *
            ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2 := by
              simp_rw [sq_abs]
  have hall_int : Integrable (fun ω => ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      (z i j ω) ^ 2) (sampleMeasure μ) :=
    d.integrable_sum_sq_gramSample_sub_Amat hk hM0 hM hns_pos pt c n hhn
  have hmono : ∫ ω, ‖gramSample p hk.K (ns n) (h n) (x n) ω -
        d.Amat hk.K (x n) pt c‖ ^ 2 ∂(sampleMeasure μ) ≤
      ∫ ω, (((p + 1 : ℕ) : ℝ) ^ 2) *
        ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2 ∂(sampleMeasure μ) :=
    integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
      (hall_int.const_mul _) (Eventually.of_forall hnorm_pt)
  calc
    ∫ ω, ‖gramSample p hk.K (ns n) (h n) (x n) ω -
        d.Amat hk.K (x n) pt c‖ ^ 2 ∂(sampleMeasure μ)
        ≤ ∫ ω, (((p + 1 : ℕ) : ℝ) ^ 2) *
            ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2
              ∂(sampleMeasure μ) := hmono
    _ = (((p + 1 : ℕ) : ℝ) ^ 2) *
          ∫ ω, (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2)
            ∂(sampleMeasure μ) := by rw [integral_const_mul]
    _ ≤ (((p + 1 : ℕ) : ℝ) ^ 2) * ((((p + 1 : ℕ) : ℝ) ^ 2) * B) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (((p + 1 : ℕ) : ℝ) ^ 4) * B := by ring

lemma DGP.integral_sum_abs_gramSample_sub_Amat_sq_le
    (d : DGP p) (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {ns : ℕ → ℕ} {h x : ℕ → ℝ}
    (heval : EvaluationSequence d pt c h x) (hns_pos : ∀ n, 0 < ns n)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    {M Mf L : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u, |hk.K u| ≤ M)
    (hMf0 : 0 ≤ Mf) (hMf : ∀ t ∈ Set.Icc d.xL d.xU, d.f t ≤ Mf)
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ Set.Icc d.xL d.xU, ∀ y ∈ Set.Icc d.xL d.xU,
      |d.f y - d.f x| ≤ L * |y - x|) :
    ∀ᶠ n in atTop,
      ∫ ω, (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          |gramSample p hk.K (ns n) (h n) (x n) ω i j -
            (d.Amat hk.K (x n) pt c) i j|) ^ 2
          ∂(sampleMeasure (densityMeasure d.f)) ≤
        (((p + 1 : ℕ) : ℝ) ^ 4) *
          (2 * M ^ 2 * Mf / ((ns n : ℝ) * h n) +
            (M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h n) ^ 2) := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  have hsum_event := d.integral_sum_sq_gramSample_sub_Amat_le hk hp pt c hc0 hc1
    heval hns_pos hh_pos hM0 hM hMf0 hMf hL0 hL
  filter_upwards [hsum_event, hh_pos] with n hsum hhn
  let B : ℝ := 2 * M ^ 2 * Mf / ((ns n : ℝ) * h n) +
    (M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h n) ^ 2
  let z : Fin (p + 1) → Fin (p + 1) → SampleSpace → ℝ := fun i j ω =>
    gramSample p hk.K (ns n) (h n) (x n) ω i j - (d.Amat hk.K (x n) pt c) i j
  let S : SampleSpace → ℝ := fun ω =>
    ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), |z i j ω|
  have hS_pt : ∀ ω, (S ω) ^ 2 ≤
      (((p + 1 : ℕ) : ℝ) ^ 2) * ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2 := by
    intro ω
    have hrow : ∀ i : Fin (p + 1),
        (∑ j : Fin (p + 1), |z i j ω|) ^ 2 ≤
          (((p + 1 : ℕ) : ℝ) * ∑ j : Fin (p + 1), |z i j ω| ^ 2) := by
      intro i
      simpa using sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin (p + 1)))) (f := fun j => |z i j ω|)
    have htot : (S ω) ^ 2 ≤
        (((p + 1 : ℕ) : ℝ) *
          ∑ i : Fin (p + 1), (∑ j : Fin (p + 1), |z i j ω|) ^ 2) := by
      simpa [S] using sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin (p + 1))))
        (f := fun i => ∑ j : Fin (p + 1), |z i j ω|)
    calc
      (S ω) ^ 2 ≤ (((p + 1 : ℕ) : ℝ) *
            ∑ i : Fin (p + 1), (∑ j : Fin (p + 1), |z i j ω|) ^ 2) := htot
      _ ≤ (((p + 1 : ℕ) : ℝ) *
            ∑ i : Fin (p + 1), (((p + 1 : ℕ) : ℝ) *
              ∑ j : Fin (p + 1), |z i j ω| ^ 2)) := by
              gcongr with i _
              exact hrow i
      _ = (((p + 1 : ℕ) : ℝ) ^ 2) *
            ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), |z i j ω| ^ 2 := by
              rw [← Finset.mul_sum]
              ring
      _ = (((p + 1 : ℕ) : ℝ) ^ 2) *
            ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2 := by
              simp_rw [sq_abs]
  have hall_int : Integrable (fun ω => ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      (z i j ω) ^ 2) (sampleMeasure μ) :=
    d.integrable_sum_sq_gramSample_sub_Amat hk hM0 hM hns_pos pt c n hhn
  have hS_int : Integrable (fun ω => (S ω) ^ 2) (sampleMeasure μ) := by
    have hmeas : Measurable S := by
      apply Finset.measurable_sum
      intro i _
      apply Finset.measurable_sum
      intro j _
      exact ((measurable_gramSample_entry p hk (ns n) (h n) (x n) i j).sub measurable_const).abs
    have hbound : ∀ ω, ‖(S ω) ^ 2‖ ≤
        (((p + 1 : ℕ) : ℝ) ^ 2) * ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          (M / h n + |(d.Amat hk.K (x n) pt c) i j|) ^ 2 := by
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine (hS_pt ω).trans ?_
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hzb : |z i j ω| ≤ M / h n + |(d.Amat hk.K (x n) pt c) i j| := by
        have hg := gramSample_entry_abs_le p hk hM0 hM (hns_pos n) (h := h n) (x := x n) hhn ω i j
        have hsub : |gramSample p hk.K (ns n) (h n) (x n) ω i j -
            (d.Amat hk.K (x n) pt c) i j| ≤
            |gramSample p hk.K (ns n) (h n) (x n) ω i j| +
              |(d.Amat hk.K (x n) pt c) i j| := by
          rw [abs_le]
          constructor <;> linarith [le_abs_self (gramSample p hk.K (ns n) (h n) (x n) ω i j),
            neg_abs_le (gramSample p hk.K (ns n) (h n) (x n) ω i j),
            le_abs_self ((d.Amat hk.K (x n) pt c) i j),
            neg_abs_le ((d.Amat hk.K (x n) pt c) i j)]
        linarith [hsub, hg]
      calc
        (z i j ω) ^ 2 = |z i j ω| ^ 2 := (sq_abs _).symm
        _ ≤ (M / h n + |(d.Amat hk.K (x n) pt c) i j|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hzb 2
    refine Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable
      ((((p + 1 : ℕ) : ℝ) ^ 2) * ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        (M / h n + |(d.Amat hk.K (x n) pt c) i j|) ^ 2) ?_
    refine Eventually.of_forall fun ω => ?_
    exact hbound ω
  have hmono : ∫ ω, (S ω) ^ 2 ∂(sampleMeasure μ) ≤
      ∫ ω, (((p + 1 : ℕ) : ℝ) ^ 2) *
        ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2 ∂(sampleMeasure μ) :=
    integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
      (hall_int.const_mul _) (Eventually.of_forall hS_pt)
  calc
    ∫ ω, (S ω) ^ 2 ∂(sampleMeasure μ)
        ≤ ∫ ω, (((p + 1 : ℕ) : ℝ) ^ 2) *
            ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2
              ∂(sampleMeasure μ) := hmono
    _ = (((p + 1 : ℕ) : ℝ) ^ 2) *
          ∫ ω, (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (z i j ω) ^ 2)
            ∂(sampleMeasure μ) := by rw [integral_const_mul]
    _ ≤ (((p + 1 : ℕ) : ℝ) ^ 2) * ((((p + 1 : ℕ) : ℝ) ^ 2) * B) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (((p + 1 : ℕ) : ℝ) ^ 4) * B := by ring

lemma gramEntry_abs_le_abs (p : ℕ) (hk : Kernel) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u, |hk.K u| ≤ M) {x h : ℝ} (i j : Fin (p + 1)) (t : ℝ) :
    |gramEntry p hk.K x h i j t| ≤ M / |h| := by
  by_cases hh : h = 0
  · subst hh
    simp [gramEntry]
  · have hpos : 0 < |h| := abs_pos.mpr hh
    unfold gramEntry
    by_cases hu : |(t - x) / h| ≤ 1
    · have humem : (t - x) / h ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, ← abs_le]
        exact hu
      have h1 : |polyVec p ((t - x) / h) i| ≤ 1 := polyVec_abs_le_one p humem i
      have h2 : |polyVec p ((t - x) / h) j| ≤ 1 := polyVec_abs_le_one p humem j
      have hKb : |hk.K ((t - x) / h)| ≤ M := hM _
      calc
        |(1 / h) * hk.K ((t - x) / h) * polyVec p ((t - x) / h) i *
            polyVec p ((t - x) / h) j|
            = |1 / h| * |hk.K ((t - x) / h)| * |polyVec p ((t - x) / h) i| *
                |polyVec p ((t - x) / h) j| := by rw [abs_mul, abs_mul, abs_mul]
        _ = (1 / |h|) * |hk.K ((t - x) / h)| * |polyVec p ((t - x) / h) i| *
                |polyVec p ((t - x) / h) j| := by
              simp [one_div, abs_inv]
        _ ≤ (1 / |h|) * M * 1 * 1 := by gcongr
        _ = M / |h| := by ring
    · have hgt : (1 : ℝ) < |(t - x) / h| := lt_of_not_ge hu
      have hKzero : hk.K ((t - x) / h) = 0 := by
        apply hk.h_support
        rcases lt_abs.mp hgt with hpos' | hneg'
        · exact Or.inr hpos'
        · exact Or.inl (by linarith)
      rw [hKzero]
      simp only [mul_zero, zero_mul, abs_zero]
      exact div_nonneg hM0 hpos.le

lemma gramSample_entry_abs_le_abs (p : ℕ) (hk : Kernel) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u, |hk.K u| ≤ M) {n : ℕ} (hn : 0 < n) {h x : ℝ}
    (ω : SampleSpace) (i j : Fin (p + 1)) :
    |gramSample p hk.K n h x ω i j| ≤ M / |h| := by
  rw [gramSample_entry]
  unfold sampleMean
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum : |∑ r : Fin n, gramEntry p hk.K x h i j (obs (r : ℕ) ω)| ≤
      ∑ r : Fin n, |gramEntry p hk.K x h i j (obs (r : ℕ) ω)| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ r : Fin n, |gramEntry p hk.K x h i j (obs (r : ℕ) ω)| ≤ M / |h| :=
    fun r => gramEntry_abs_le_abs p hk hM0 hM i j _
  calc
    |(n : ℝ)⁻¹ * ∑ r : Fin n, gramEntry p hk.K x h i j (obs (r : ℕ) ω)|
        = (n : ℝ)⁻¹ * |∑ r : Fin n, gramEntry p hk.K x h i j (obs (r : ℕ) ω)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))]
    _ ≤ (n : ℝ)⁻¹ * ∑ r : Fin n, |gramEntry p hk.K x h i j (obs (r : ℕ) ω)| :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _r : Fin n, (M / |h|) := by
          gcongr with r
          exact hterm r
    _ = M / |h| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnR]

lemma DGP.integrable_sum_abs_gramSample_sub_Amat_sq
    (d : DGP p) (hk : Kernel) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u, |hk.K u| ≤ M)
    {ns : ℕ → ℕ} (hns_pos : ∀ n, 0 < ns n)
    {h x : ℕ → ℝ} (pt : PointType) (c : ℝ) (n : ℕ) :
    Integrable (fun ω => (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      |gramSample p hk.K (ns n) (h n) (x n) ω i j -
        (d.Amat hk.K (x n) pt c) i j|) ^ 2) (sampleMeasure (densityMeasure d.f)) := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  let S : SampleSpace → ℝ := fun ω =>
    ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      |gramSample p hk.K (ns n) (h n) (x n) ω i j -
        (d.Amat hk.K (x n) pt c) i j|
  have hmeas : Measurable S := by
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    exact ((measurable_gramSample_entry p hk (ns n) (h n) (x n) i j).sub measurable_const).abs
  let C : ℝ := ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
    (M / |h n| + |(d.Amat hk.K (x n) pt c) i j|)
  have hCnonneg : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact add_nonneg (div_nonneg hM0 (abs_nonneg _)) (abs_nonneg _)
  refine Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable (C ^ 2) ?_
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hS_nonneg : 0 ≤ S ω := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact abs_nonneg _
  have hSb : S ω ≤ C := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have hg := gramSample_entry_abs_le_abs p hk hM0 hM (hns_pos n) (h := h n) (x := x n) ω i j
    have hsub : |gramSample p hk.K (ns n) (h n) (x n) ω i j -
        (d.Amat hk.K (x n) pt c) i j| ≤
        |gramSample p hk.K (ns n) (h n) (x n) ω i j| +
          |(d.Amat hk.K (x n) pt c) i j| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (gramSample p hk.K (ns n) (h n) (x n) ω i j),
        neg_abs_le (gramSample p hk.K (ns n) (h n) (x n) ω i j),
        le_abs_self ((d.Amat hk.K (x n) pt c) i j),
        neg_abs_le ((d.Amat hk.K (x n) pt c) i j)]
    linarith [hsub, hg]
  exact pow_le_pow_left₀ hS_nonneg hSb 2

lemma DGP.scale_bound_tendsto_zero
    {ns : ℕ → ℕ} {h : ℕ → ℝ}
    (hh_pos : ∀ᶠ n in atTop, 0 < h n)
    (hh_zero : Tendsto h atTop (𝓝 0))
    (h_nh2 : Tendsto (fun n => (ns n : ℝ) * (h n) ^ 2) atTop atTop)
    (M Mf L a b : ℝ) :
    Tendsto (fun n => 2 * M ^ 2 * Mf / ((ns n : ℝ) * h n) +
      (M * L * (b - a) * h n) ^ 2) atTop (𝓝 0) := by
  have hnh_top : Tendsto (fun n => (ns n : ℝ) * h n) atTop atTop :=
    tendsto_nh_top_of_nh2_top hh_pos hh_zero h_nh2
  have h1 : Tendsto (fun n => 2 * M ^ 2 * Mf * ((ns n : ℝ) * h n)⁻¹) atTop (𝓝 0) :=
    by simpa using hnh_top.inv_tendsto_atTop.const_mul (2 * M ^ 2 * Mf)
  have hp : Tendsto (fun n => (h n) ^ 2) atTop (𝓝 0) := by
    simpa using hh_zero.pow 2
  have h2 : Tendsto (fun n => (M * L * (b - a)) ^ 2 * (h n) ^ 2) atTop (𝓝 0) :=
    by simpa using hp.const_mul ((M * L * (b - a)) ^ 2)
  have hsum : Tendsto (fun n => 2 * M ^ 2 * Mf * ((ns n : ℝ) * h n)⁻¹ +
      (M * L * (b - a)) ^ 2 * (h n) ^ 2) atTop (𝓝 0) := by
    simpa using h1.add h2
  convert hsum using 1
  ext n
  rw [div_eq_mul_inv]
  ring

lemma DGP.sum_abs_gramSample_sub_Amat_tendstoInMeasure_zero
    (d : DGP p) (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {ns : ℕ → ℕ} {h x : ℕ → ℝ}
    (heval : EvaluationSequence d pt c h x) (hns_pos : ∀ n, 0 < ns n)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (h_nh2 : Tendsto (fun n => (ns n : ℝ) * (h n) ^ 2) atTop atTop) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun n ω => ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        |gramSample p hk.K (ns n) (h n) (x n) ω i j -
          (d.Amat hk.K (x n) pt c) i j|) atTop (fun _ => 0) := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  obtain ⟨M, hM0, hM⟩ := hk.exists_abs_bound
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_upper_bound
  obtain ⟨L, hL0, hL⟩ := d.lipschitz_f hp
  have hS2_event := d.integral_sum_abs_gramSample_sub_Amat_sq_le hk hp pt c hc0 hc1
    heval hns_pos hh_pos hM0 hM hMf0 hMf hL0 hL
  have hB := DGP.scale_bound_tendsto_zero (ns := ns) (h := h) hh_pos hh_zero h_nh2
    M Mf L (intervalBounds pt c).1 (intervalBounds pt c).2
  apply tendstoInMeasure_zero_of_sq_integral_tendsto_zero μ
  · intro n
    exact d.integrable_sum_abs_gramSample_sub_Amat_sq hk hM0 hM hns_pos pt c n
  · have hconst : Tendsto (fun n => (((p + 1 : ℕ) : ℝ) ^ 4) *
          (2 * M ^ 2 * Mf / ((ns n : ℝ) * h n) +
            (M * L * ((intervalBounds pt c).2 - (intervalBounds pt c).1) * h n) ^ 2))
          atTop (𝓝 0) := by
        simpa using hB.const_mul (((p + 1 : ℕ) : ℝ) ^ 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconst ?_ ?_
    · exact Eventually.of_forall fun n =>
        integral_nonneg_of_ae (ae_of_all _ fun _ => sq_nonneg _)
    · filter_upwards [hS2_event] with n hn
      exact hn

lemma DGP.gramSample_sub_Amat_tendstoInMeasure_zero
    (d : DGP p) (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {ns : ℕ → ℕ} {h x : ℕ → ℝ}
    (heval : EvaluationSequence d pt c h x) (hns_pos : ∀ n, 0 < ns n)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (h_nh2 : Tendsto (fun n => (ns n : ℝ) * (h n) ^ 2) atTop atTop) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun n ω => gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω)
      atTop (fun _ => 0) := by
  have hS := d.sum_abs_gramSample_sub_Amat_tendstoInMeasure_zero hk hp pt c hc0 hc1
    heval hns_pos hh_pos hh_zero h_nh2
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  refine tendstoInMeasure_zero_of_norm_le_prob hS ?_
  intro n ω
  have hnorm := norm_matrix_le_sum_entries
    (gramSample p hk.K (ns n) (h n) (x n) ω - d.Amat hk.K (x n) pt c)
  have hsum_nonneg : 0 ≤ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      |gramSample p hk.K (ns n) (h n) (x n) ω i j -
        (d.Amat hk.K (x n) pt c) i j| := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact abs_nonneg _
  rw [gramSampleSubAmat, Real.norm_eq_abs, abs_of_nonneg hsum_nonneg]
  simpa [Real.norm_eq_abs] using hnorm

lemma DGP.exists_uniform_Amat_inv_norm_bound
    (d : DGP p) (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) :
    ∃ C0 > 0, ∀ᶠ n in atTop, ‖amatInv d hk.K (x n) pt c‖ ≤ C0 := by
  obtain ⟨m, hm0, hm⟩ := d.exists_f_pos_lower
  let S := kernelMomentMatrix hk.K p pt c
  have hSunit : IsUnit S := (hk.kernelMomentMatrix_posDef p pt c hc0 hc1).isUnit
  have hSinv_ne : S⁻¹ ≠ 0 := by
    intro hzero
    have hmul : S * S⁻¹ = 1 := by
      simpa [Matrix.nonsing_inv_eq_ringInverse] using Ring.mul_inverse_cancel S hSunit
    rw [hzero, mul_zero] at hmul
    exact one_ne_zero hmul.symm
  have hSinv_pos : 0 < ‖S⁻¹‖ := norm_pos_iff.mpr hSinv_ne
  refine ⟨m⁻¹ * ‖S⁻¹‖, mul_pos (inv_pos.mpr hm0) hSinv_pos, ?_⟩
  filter_upwards [DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1] with n hx
  simpa [amatInv] using d.Amat_inv_norm_le hk hm0 hm hx pt c hc0 hc1

lemma DGP.gramSample_inv_good_of_small
    (d : DGP p) (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc d.xL d.xU) {C0 : ℝ} (hC0 : 0 < C0)
    {G : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hG : ‖G - d.Amat hk.K x pt c‖ < 1 / (2 * C0))
    (hAinv : ‖amatInv d hk.K x pt c‖ ≤ C0) :
    IsUnit G ∧ ‖G⁻¹ - amatInv d hk.K x pt c‖ ≤
        2 * C0 ^ 2 * ‖G - d.Amat hk.K x pt c‖ ∧
      ‖G⁻¹‖ ≤ 2 * C0 := by
  have hAunit : IsUnit (d.Amat hk.K x pt c) := d.Amat_isUnit hk x pt c hc0 hc1 hx
  have ht : ‖(d.Amat hk.K x pt c)⁻¹ * (G - d.Amat hk.K x pt c)‖ < 1 / 2 := by
    calc
      ‖(d.Amat hk.K x pt c)⁻¹ * (G - d.Amat hk.K x pt c)‖
          ≤ ‖(d.Amat hk.K x pt c)⁻¹‖ * ‖G - d.Amat hk.K x pt c‖ := norm_mul_le _ _
      _ ≤ C0 * ‖G - d.Amat hk.K x pt c‖ :=
          mul_le_mul_of_nonneg_right (by simpa [amatInv] using hAinv) (norm_nonneg _)
      _ < C0 * (1 / (2 * C0)) := mul_lt_mul_of_pos_left hG hC0
      _ = 1 / 2 := by field_simp [hC0.ne']
  obtain ⟨hunit, hdiff, hnorm⟩ :=
    matrix_inv_perturb_bound (d.Amat hk.K x pt c) G hAunit ht.le
  refine ⟨hunit, ?_, ?_⟩
  · have hdiff' : ‖G⁻¹ - amatInv d hk.K x pt c‖ ≤
        2 * ‖(d.Amat hk.K x pt c)⁻¹‖ ^ 2 * ‖G - d.Amat hk.K x pt c‖ := by
      simpa [amatInv] using hdiff
    calc
      ‖G⁻¹ - amatInv d hk.K x pt c‖
          ≤ 2 * ‖(d.Amat hk.K x pt c)⁻¹‖ ^ 2 * ‖G - d.Amat hk.K x pt c‖ := hdiff'
      _ ≤ 2 * C0 ^ 2 * ‖G - d.Amat hk.K x pt c‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [amatInv] using hAinv) 2
  · calc
      ‖G⁻¹‖ ≤ 2 * ‖(d.Amat hk.K x pt c)⁻¹‖ := hnorm
      _ ≤ 2 * C0 := by
          have hAinv' : ‖(d.Amat hk.K x pt c)⁻¹‖ ≤ C0 := by simpa [amatInv] using hAinv
          linarith

lemma DGP.gramSample_inv_badProb_tendsto_zero
    (d : DGP p) (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {ns : ℕ → ℕ} {h x : ℕ → ℝ}
    (heval : EvaluationSequence d pt c h x) (hns_pos : ∀ n, 0 < ns n)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (h_nh2 : Tendsto (fun n => (ns n : ℝ) * (h n) ^ 2) atTop atTop)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hAinv : ∀ᶠ n in atTop, ‖amatInv d hk.K (x n) pt c‖ ≤ C0) :
    Tendsto (fun n => (sampleMeasure (densityMeasure d.f)).real
      {ω | ¬ GramInvGood d hk.K (gramSample p hk.K (ns n) (h n) (x n) ω)
        (x n) pt c C0}) 
      atTop (𝓝 0) := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  have hGA := d.gramSample_sub_Amat_tendstoInMeasure_zero hk hp pt c hc0 hc1
    heval hns_pos hh_pos hh_zero h_nh2
  rw [tendstoInMeasure_iff_measureReal_norm] at hGA
  have hGAε : Tendsto (fun n => (sampleMeasure μ).real
      {ω | 1 / (2 * C0) ≤ ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖})
      atTop (𝓝 0) := by
    simpa using hGA (1 / (2 * C0)) (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ hGAε
  filter_upwards [hAinv, DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1]
    with n hAinvn hxn
  refine measureReal_mono ?_
  intro ω hbad
  by_contra hnot
  apply hbad
  have hlt : ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖ <
      1 / (2 * C0) := lt_of_not_ge hnot
  have hlt' : ‖gramSample p hk.K (ns n) (h n) (x n) ω -
      d.Amat hk.K (x n) pt c‖ < 1 / (2 * C0) := by
    simpa [gramSampleSubAmat] using hlt
  have hgood := d.gramSample_inv_good_of_small hk pt c hc0 hc1 hxn hC0 hlt' hAinvn
  simpa [GramInvGood, gramSampleSubAmat] using hgood

lemma DGP.gramSample_inv_sub_Amat_inv_tendstoInMeasure_zero
    (d : DGP p) (hk : Kernel) (hp : 1 ≤ p)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {ns : ℕ → ℕ} {h x : ℕ → ℝ}
    (heval : EvaluationSequence d pt c h x) (hns_pos : ∀ n, 0 < ns n)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (h_nh2 : Tendsto (fun n => (ns n : ℝ) * (h n) ^ 2) atTop atTop)
    {C0 : ℝ} (hC0 : 0 < C0)
    (hAinv : ∀ᶠ n in atTop, ‖amatInv d hk.K (x n) pt c‖ ≤ C0) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun n ω => gramSampleInvDiff d hk.K (ns n) (h n) (x n) pt c ω)
      atTop (fun _ => 0) := by
  let μ := densityMeasure d.f
  haveI : IsProbabilityMeasure μ := d.hprob
  haveI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  have hGA := d.gramSample_sub_Amat_tendstoInMeasure_zero hk hp pt c hc0 hc1
    heval hns_pos hh_pos hh_zero h_nh2
  rw [tendstoInMeasure_iff_measureReal_norm] at hGA
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro η hη
  have hδpos : 0 < η / (2 * C0 ^ 2) := by positivity
  have hGAδ : Tendsto (fun n => (sampleMeasure μ).real
      {ω | η / (2 * C0 ^ 2) ≤ ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖})
      atTop (𝓝 0) := by
    simpa using hGA (η / (2 * C0 ^ 2)) hδpos
  have hGAε : Tendsto (fun n => (sampleMeasure μ).real
      {ω | 1 / (2 * C0) ≤ ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖})
      atTop (𝓝 0) := by
    simpa using hGA (1 / (2 * C0)) (by positivity)
  have hsum : Tendsto (fun n => (sampleMeasure μ).real
        {ω | η / (2 * C0 ^ 2) ≤ ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖} +
      (sampleMeasure μ).real
        {ω | 1 / (2 * C0) ≤ ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖})
      atTop (𝓝 0) := by
    simpa using hGAδ.add hGAε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n => measureReal_nonneg) ?_
  filter_upwards [hAinv, DGP.EvaluationSequence.eventually_mem_support d heval hh_pos hc0 hc1]
    with n hAinvn hxn
  have hsubset : {ω | η ≤ ‖gramSampleInvDiff d hk.K (ns n) (h n) (x n) pt c ω - 0‖} ⊆
      {ω | η / (2 * C0 ^ 2) ≤ ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖} ∪
      {ω | 1 / (2 * C0) ≤ ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, sub_zero] at hω ⊢
    by_cases hbig : 1 / (2 * C0) ≤
        ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖
    · exact Or.inr hbig
    · left
      have hlt : ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖ <
          1 / (2 * C0) := lt_of_not_ge hbig
      have hlt' : ‖gramSample p hk.K (ns n) (h n) (x n) ω -
          d.Amat hk.K (x n) pt c‖ < 1 / (2 * C0) := by
        simpa [gramSampleSubAmat] using hlt
      have hgood := d.gramSample_inv_good_of_small hk pt c hc0 hc1 hxn hC0 hlt' hAinvn
      have hdiff : ‖gramSampleInvDiff d hk.K (ns n) (h n) (x n) pt c ω‖ ≤
          2 * C0 ^ 2 * ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖ := by
        simpa [gramSampleInvDiff, gramSampleInv, amatInv, gramSampleSubAmat] using hgood.2.1
      have h1 : η / (2 * C0 ^ 2) ≤
          ‖gramSampleInvDiff d hk.K (ns n) (h n) (x n) pt c ω‖ / (2 * C0 ^ 2) :=
        div_le_div_of_nonneg_right hω (by positivity)
      have h2 : ‖gramSampleInvDiff d hk.K (ns n) (h n) (x n) pt c ω‖ / (2 * C0 ^ 2) ≤
          ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖ := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      exact h1.trans h2
  calc
    (sampleMeasure μ).real {ω | η ≤ ‖gramSampleInvDiff d hk.K (ns n) (h n) (x n) pt c ω - 0‖}
        ≤ (sampleMeasure μ).real
            ({ω | η / (2 * C0 ^ 2) ≤ ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖} ∪
             {ω | 1 / (2 * C0) ≤ ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖}) :=
          measureReal_mono hsubset
    _ ≤ (sampleMeasure μ).real
          {ω | η / (2 * C0 ^ 2) ≤ ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖} +
        (sampleMeasure μ).real
          {ω | 1 / (2 * C0) ≤ ‖gramSampleSubAmat d hk.K (ns n) (h n) (x n) pt c ω‖} :=
        measureReal_union_le _ _

end Lemma1

/-! ### Taylor remainder estimates -/

section TaylorRemainder
variable {p : ℕ}

lemma iteratedDerivWithin_comp_const_sub (k : ℕ) (f : ℝ → ℝ) (s : Set ℝ) (a x : ℝ) :
    iteratedDerivWithin k (fun y => f (a - y)) s x =
      (-1 : ℝ) ^ k * iteratedDerivWithin k f (a +ᵥ -s) (a - x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
      have hfun : iteratedDerivWithin k (fun y => f (a - y)) s =
          fun y => (-1 : ℝ) ^ k * iteratedDerivWithin k f (a +ᵥ -s) (a - y) := by
        funext y
        exact ih y
      have hder : derivWithin
          (fun y => (-1 : ℝ) ^ k * (fun z => iteratedDerivWithin k f (a +ᵥ -s) z) (a - y)) s x =
          (-1 : ℝ) ^ k * derivWithin
            (fun y => (fun z => iteratedDerivWithin k f (a +ᵥ -s) z) (a - y)) s x := by
        simpa [smul_eq_mul] using derivWithin_fun_const_smul' (𝕜 := ℝ) (s := s) (x := x)
          (f := fun y => (fun z => iteratedDerivWithin k f (a +ᵥ -s) z) (a - y)) ((-1 : ℝ) ^ k)
      rw [hfun, hder, derivWithin_comp_const_sub, pow_succ]
      ring

lemma taylorWithinEval_comp_const_sub (k : ℕ) (f : ℝ → ℝ) (s : Set ℝ) (a x t : ℝ) :
    taylorWithinEval (fun y => f (a - y)) k s x t =
      taylorWithinEval f k (a +ᵥ -s) (a - x) (a - t) := by
  rw [taylor_within_apply, taylor_within_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDerivWithin_comp_const_sub]
  have hpow : (a - t - (a - x)) ^ i = (-1 : ℝ) ^ i * (t - x) ^ i := by
    have hbase : a - t - (a - x) = (-1 : ℝ) * (t - x) := by ring
    rw [hbase, mul_pow]
  rw [hpow]
  simp only [smul_eq_mul]
  ring

namespace DGP
variable (d : DGP p)

lemma taylor_remainder_exists {x t : ℝ} (hx : x ∈ Set.Icc d.xL d.xU)
    (ht : t ∈ Set.Icc d.xL d.xU) (hxt : x ≠ t) :
    ∃ ξ ∈ Set.Ioo (min x t) (max x t),
      d.F t - taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t =
        d.derivAt ξ (p + 1) * (t - x) ^ (p + 1) / ((p + 1).factorial : ℝ) := by
  rcases lt_or_gt_of_ne hxt with hlt | hgt
  · have hmove : taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t =
        taylorWithinEval d.F p (Set.Icc x t) x t := by
      have h := d.taylorWithinEval_support_eq_moving p hx ht hxt
      simpa [min_eq_left hlt.le, max_eq_right hlt.le] using h
    have hsmooth : ContDiffOn ℝ (p + 1) d.F (Set.Icc x t) :=
      d.hF_smooth.mono (Set.Icc_subset_Icc hx.1 ht.2)
    obtain ⟨ξ, hξ, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := d.F) hlt hsmooth
    have hξ_support : ξ ∈ Set.Icc d.xL d.xU := by
      have hξ' : x < ξ ∧ ξ < t := hξ
      exact ⟨le_trans hx.1 (le_of_lt hξ'.1), le_trans (le_of_lt hξ'.2) ht.2⟩
    have hξ_int : ξ ∈ Set.Ioo d.xL d.xU := by
      have hmin : ξ ∈ Set.Ioo x t := hξ
      exact ⟨lt_of_le_of_lt hx.1 hmin.1, lt_of_lt_of_le hmin.2 ht.2⟩
    have hnhds : Set.Icc d.xL d.xU ∈ 𝓝 ξ := by
      refine mem_of_superset (isOpen_Ioo.mem_nhds hξ_int) Set.Ioo_subset_Icc_self
    have hcd : ContDiffAt ℝ (p + 1) d.F ξ := (d.hF_smooth.contDiffAt hnhds).of_le (by simp)
    have hder : iteratedDeriv (p + 1) d.F ξ = d.derivAt ξ (p + 1) := by
      rw [DGP.derivAt]
      exact (iteratedDerivWithin_eq_iteratedDeriv d.uniqueDiffOn_support hcd hξ_support).symm
    refine ⟨ξ, by simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hξ, ?_⟩
    rw [hmove, hrem, hder]
  · have hL : 0 < x - t := sub_pos.mpr hgt
    let L : ℝ := x - t
    let G : ℝ → ℝ := fun y => d.F (x - y)
    have hmaps : Set.MapsTo (fun y : ℝ => x - y) (Set.Icc (0 : ℝ) L) (Set.Icc t x) := by
      intro y hy
      simp only [Set.mem_Icc] at hy ⊢
      constructor <;> linarith [hy.1, hy.2]
    have haff : ContDiff ℝ (p + 1) (fun y : ℝ => x - y) :=
      contDiff_const.sub contDiff_id
    have hG_smooth : ContDiffOn ℝ (p + 1) G (Set.Icc (0 : ℝ) L) :=
      d.hF_smooth.comp haff.contDiffOn (fun y hy => Set.Icc_subset_Icc ht.1 hx.2 (hmaps hy))
    obtain ⟨ξ, hξ, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := G) hL hG_smooth
    have hGF : G (L - 0) = d.F t := by
      change d.F (x - (L - 0)) = d.F t
      congr 1
      dsimp [L]
      ring
    have hset : x +ᵥ -(Set.Icc (0 : ℝ) L) = Set.Icc t x := by
      ext y
      constructor
      · intro hy
        rw [Set.mem_vadd_set] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        simp only [Set.mem_neg, Set.mem_Icc] at hz ⊢
        change t ≤ x + z ∧ x + z ≤ x
        constructor <;> linarith [hz.1, hz.2, hL]
      · intro hy
        refine ⟨y - x, ?_, ?_⟩
        · simp only [Set.mem_neg, Set.mem_Icc] at hy ⊢
          constructor <;> linarith [hy.1, hy.2]
        · change x + (y - x) = y
          ring
    have hTaylor : taylorWithinEval G p (Set.Icc (0 : ℝ) L) 0 (L - 0) =
        taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t := by
      have h1 := taylorWithinEval_comp_const_sub p d.F (Set.Icc (0 : ℝ) L) x 0 (L - 0)
      have h2 : taylorWithinEval d.F p (Set.Icc t x) x t =
          taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t := by
        have h := d.taylorWithinEval_support_eq_moving p hx ht hxt
        simpa [min_eq_right hgt.le, max_eq_left hgt.le] using h.symm
      have hx0 : x - 0 = x := sub_zero x
      have hxt' : x - L = t := by
        dsimp [L]
        ring
      have h1' : taylorWithinEval G p (Set.Icc (0 : ℝ) L) 0 (L - 0) =
          taylorWithinEval d.F p (x +ᵥ -(Set.Icc (0 : ℝ) L)) x t := by
        simpa [G, hx0, hxt'] using h1
      calc
        taylorWithinEval G p (Set.Icc (0 : ℝ) L) 0 (L - 0)
            = taylorWithinEval d.F p (x +ᵥ -(Set.Icc (0 : ℝ) L)) x t := h1'
        _ = taylorWithinEval d.F p (Set.Icc t x) x t := by rw [hset]
        _ = taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t := h2
    have hξ_between : x - ξ ∈ Set.Ioo t x := by
      have hξ' : ξ ∈ Set.Ioo 0 L := hξ
      simp only [Set.mem_Ioo]
      constructor <;> linarith [hξ'.1, hξ'.2]
    have hξ_support : x - ξ ∈ Set.Icc d.xL d.xU :=
      ⟨le_trans ht.1 hξ_between.1.le, le_trans hξ_between.2.le hx.2⟩
    have hξ_int : x - ξ ∈ Set.Ioo d.xL d.xU := by
      exact ⟨lt_of_le_of_lt ht.1 hξ_between.1, lt_of_lt_of_le hξ_between.2 hx.2⟩
    have hnhds : Set.Icc d.xL d.xU ∈ 𝓝 (x - ξ) :=
      mem_of_superset (isOpen_Ioo.mem_nhds hξ_int) Set.Ioo_subset_Icc_self
    have hcd : ContDiffAt ℝ (p + 1) d.F (x - ξ) :=
      (d.hF_smooth.contDiffAt hnhds).of_le (by simp)
    have hder_global : iteratedDeriv (p + 1) G ξ =
        (-1 : ℝ) ^ (p + 1) * iteratedDeriv (p + 1) d.F (x - ξ) := by
      have h := iteratedDeriv_comp_const_sub (n := p + 1) (f := d.F) (s := x)
      simpa [G, smul_eq_mul] using congrFun h ξ
    have hder_within : iteratedDeriv (p + 1) d.F (x - ξ) = d.derivAt (x - ξ) (p + 1) := by
      rw [DGP.derivAt]
      exact (iteratedDerivWithin_eq_iteratedDeriv d.uniqueDiffOn_support hcd hξ_support).symm
    have hpow : (-1 : ℝ) ^ (p + 1) * (L - 0) ^ (p + 1) = (t - x) ^ (p + 1) := by
      have hbase : L - 0 = (t - x) * (-1) := by dsimp [L]; ring
      rw [hbase, mul_pow]
      calc
        (-1 : ℝ) ^ (p + 1) * ((t - x) ^ (p + 1) * (-1 : ℝ) ^ (p + 1))
            = ((-1 : ℝ) ^ (p + 1) * (-1 : ℝ) ^ (p + 1)) * (t - x) ^ (p + 1) := by ring
        _ = (t - x) ^ (p + 1) := by
              have hsign : ((-1 : ℝ) ^ (p + 1)) * ((-1 : ℝ) ^ (p + 1)) = 1 := by
                rw [← pow_add]
                exact Even.neg_one_pow ⟨p + 1, by ring⟩
              rw [hsign, one_mul]
    refine ⟨x - ξ, by
      simp only [min_eq_right hgt.le, max_eq_left hgt.le]
      exact hξ_between, ?_⟩
    have hrem' : d.F t - taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t =
        iteratedDeriv (p + 1) G ξ * (L - 0) ^ (p + 1) / ((p + 1).factorial : ℝ) := by
      rw [← hGF, ← hTaylor]
      simpa [L] using hrem
    calc
      d.F t - taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t
          = iteratedDeriv (p + 1) G ξ * (L - 0) ^ (p + 1) / ((p + 1).factorial : ℝ) := hrem'
      _ = ((-1 : ℝ) ^ (p + 1) * iteratedDeriv (p + 1) d.F (x - ξ)) *
            (L - 0) ^ (p + 1) / ((p + 1).factorial : ℝ) := by rw [hder_global]
      _ = d.derivAt (x - ξ) (p + 1) * ((-1 : ℝ) ^ (p + 1) * (L - 0) ^ (p + 1)) /
            ((p + 1).factorial : ℝ) := by rw [hder_within]; ring
      _ = d.derivAt (x - ξ) (p + 1) * (t - x) ^ (p + 1) / ((p + 1).factorial : ℝ) := by rw [hpow]

end DGP
end TaylorRemainder

/-! ### Weight vectors and Taylor remainder bounds -/

section WeightAlgebra
variable {p : ℕ}

lemma kernelMomentMatrix_transpose (K : ℝ → ℝ) (p : ℕ) (pt : PointType) (c : ℝ) :
    (kernelMomentMatrix K p pt c)ᵀ = kernelMomentMatrix K p pt c := by
  ext i j
  simp only [Matrix.transpose_apply, kernelMomentMatrix, Matrix.of_apply]
  apply intervalIntegral.integral_congr
  intro u _
  ring

lemma DGP.Amat_transpose (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ) :
    (d.Amat K x pt c)ᵀ = d.Amat K x pt c := by
  simp only [DGP.Amat, Matrix.transpose_smul, kernelMomentMatrix_transpose]

lemma DGP.amatInv_transpose (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ) :
    ((d.Amat K x pt c)⁻¹)ᵀ = (d.Amat K x pt c)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, d.Amat_transpose]

lemma dotProduct_mulVec_of_transpose_eq {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : Aᵀ = A) (v w : n → ℝ) :
    v ⬝ᵥ (A *ᵥ w) = (A *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec]
  have hvec : v ᵥ* A = A *ᵥ v := by
    simpa [hA] using (Matrix.vecMul_transpose A v)
  rw [hvec, dotProduct_comm]

noncomputable def densityWeight {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (pt : PointType) (c : ℝ) : Fin (p + 1) → ℝ :=
  (d.Amat K x pt c)⁻¹ *ᵥ unitVec p 1

lemma DGP.biasScalar_eq_weight_dot_avec (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (pt : PointType) (c : ℝ) :
    d.biasScalar K x pt c = densityWeight d K x pt c ⬝ᵥ d.avec K x pt c := by
  unfold DGP.biasScalar densityWeight
  exact dotProduct_mulVec_of_transpose_eq (d.amatInv_transpose K x pt c)
    (unitVec p 1) (d.avec K x pt c)

lemma DGP.varianceScalar_eq_weight (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (pt : PointType) (c : ℝ) :
    d.varianceScalar K x pt c =
      densityWeight d K x pt c ⬝ᵥ (d.Bmat K x pt c *ᵥ densityWeight d K x pt c) := by
  rfl

noncomputable def baseDensityWeight (K : ℝ → ℝ) (p : ℕ) (pt : PointType) (c : ℝ) :
    Fin (p + 1) → ℝ :=
  (kernelMomentMatrix K p pt c)⁻¹ *ᵥ unitVec p 1

lemma DGP.densityWeight_eq_smul_base (d : DGP p) (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc d.xL d.xU) :
    densityWeight d hk.K x pt c = (d.f x)⁻¹ • baseDensityWeight hk.K p pt c := by
  let S := kernelMomentMatrix hk.K p pt c
  have hSunit : IsUnit S := (hk.kernelMomentMatrix_posDef p pt c hc0 hc1).isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hfne : d.f x ≠ 0 := ne_of_gt (d.hf_pos x hx)
  have hSmulInv : (d.f x • S)⁻¹ = (d.f x)⁻¹ • S⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hfne,
      Matrix.nonsing_inv_mul S hSdet, one_smul]
  unfold densityWeight baseDensityWeight DGP.Amat
  change ((d.f x • S)⁻¹ *ᵥ unitVec p 1) = (d.f x)⁻¹ • (S⁻¹ *ᵥ unitVec p 1)
  rw [hSmulInv, Matrix.smul_mulVec]

lemma DGP.varianceScalar_eq_f_mul_base (d : DGP p) (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc d.xL d.xU) :
    d.varianceScalar hk.K x pt c =
      d.f x * (baseDensityWeight hk.K p pt c ⬝ᵥ
        (kernelCovMatrix hk.K p pt c *ᵥ baseDensityWeight hk.K p pt c)) := by
  let w := densityWeight d hk.K x pt c
  let w0 := baseDensityWeight hk.K p pt c
  let C := kernelCovMatrix hk.K p pt c
  have hw : w = (d.f x)⁻¹ • w0 := d.densityWeight_eq_smul_base hk pt c hc0 hc1 hx
  have hfne : d.f x ≠ 0 := ne_of_gt (d.hf_pos x hx)
  have hB : d.Bmat hk.K x pt c = (d.f x) ^ 3 • C := rfl
  have hBw : d.Bmat hk.K x pt c *ᵥ w = (d.f x) ^ 2 • (C *ᵥ w0) := by
    rw [hB, hw, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
    congr 1
    field_simp [hfne]
  rw [d.varianceScalar_eq_weight]
  change w ⬝ᵥ (d.Bmat hk.K x pt c *ᵥ w) =
    d.f x * (w0 ⬝ᵥ (C *ᵥ w0))
  rw [hBw, hw]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp [hfne]

lemma DGP.taylor_remainder_abs_le (d : DGP p) :
    ∃ C ≥ 0, ∀ x ∈ Set.Icc d.xL d.xU, ∀ t ∈ Set.Icc d.xL d.xU,
      |d.F t - taylorWithinEval d.F p (Set.Icc d.xL d.xU) x t| ≤
        C * |t - x| ^ (p + 1) := by
  obtain ⟨C, hC0, hC⟩ := d.exists_derivAt_abs_bound (p + 1) le_rfl
  refine ⟨C / ((p + 1).factorial : ℝ), by positivity, ?_⟩
  intro x hx t ht
  by_cases hxt : x = t
  · subst hxt
    simp [taylorWithinEval_self]
  · obtain ⟨ξ, hξ, hrem⟩ :=
      d.taylor_remainder_exists (x := x) (t := t) hx ht hxt
    have hfact : (0 : ℝ) < ((p + 1).factorial : ℝ) := by positivity
    have hder : |d.derivAt ξ (p + 1)| ≤ C := by
      exact hC ξ (by
        exact ⟨le_trans (le_min hx.1 ht.1) hξ.1.le,
          le_trans hξ.2.le (max_le hx.2 ht.2)⟩)
    rw [hrem, abs_div, abs_mul, abs_pow, abs_of_pos hfact]
    calc
      |d.derivAt ξ (p + 1)| * |t - x| ^ (p + 1) / ((p + 1).factorial : ℝ)
          ≤ C * |t - x| ^ (p + 1) / ((p + 1).factorial : ℝ) := by
            gcongr
      _ = (C / ((p + 1).factorial : ℝ)) * |t - x| ^ (p + 1) := by ring

end WeightAlgebra




/-! ### Kernel covariance positivity and measurable linear influence -/

lemma intervalIntegral_swap_cont {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc a b)) :
    (∫ u in a..b, ∫ v in a..b, f u v) = ∫ v in a..b, ∫ u in a..b, f u v := by
  have hI : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
    have hc : IntegrableOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc a b) (volume.prod volume) :=
      hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hsub : Set.Ioc a b ×ˢ Set.Ioc a b ⊆ Set.Icc a b ×ˢ Set.Icc a b := by
      intro z hz
      exact ⟨⟨le_of_lt hz.1.1, hz.1.2⟩, ⟨le_of_lt hz.2.1, hz.2.2⟩⟩
    have h1 : IntegrableOn (Function.uncurry f) (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume) :=
      hc.mono_set hsub
    change Integrable (Function.uncurry f) ((volume.prod volume).restrict (Set.Ioc a b ×ˢ Set.Ioc a b)) at h1
    rwa [← Measure.prod_restrict] at h1
  simp_rw [intervalIntegral.integral_of_le hab]
  rw [integral_integral_swap hI]


lemma continuousOn_parametric_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc a b)) :
    ContinuousOn (fun u => ∫ w in a..b, f u w) (Set.Icc a b) := by
  have hIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  intro u₀ hu₀
  have hmeas : ∀ᶠ u in 𝓝[Set.Icc a b] u₀,
      AEStronglyMeasurable (f u) (volume.restrict (Set.uIoc a b)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hfu : ContinuousOn (fun w => f u w) (Set.Icc a b) :=
      hf.comp (continuousOn_const.prodMk continuousOn_id) (fun w hw => ⟨hu, hw⟩)
    have hres : volume.restrict (Set.uIoc a b) ≤ volume.restrict (Set.Icc a b) := by
      refine Measure.restrict_mono ?_ le_rfl
      intro w hw
      have := Set.uIoc_subset_uIcc hw
      rwa [hIcc] at this
    exact (hfu.aestronglyMeasurable measurableSet_Icc).mono_measure hres
  have hbound : ∀ᶠ u in 𝓝[Set.Icc a b] u₀,
      ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Set.uIoc a b → ‖f u w‖ ≤ C := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    refine Eventually.of_forall ?_
    intro w hw
    have hwI : w ∈ Set.Icc a b := by
      have := Set.uIoc_subset_uIcc hw
      rwa [hIcc] at this
    exact hC (u, w) ⟨hu, hwI⟩
  have hcont : ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Set.uIoc a b →
      ContinuousWithinAt (fun u => f u w) (Set.Icc a b) u₀ := by
    refine Eventually.of_forall ?_
    intro w hw
    have hwI : w ∈ Set.Icc a b := by
      have := Set.uIoc_subset_uIcc hw
      rwa [hIcc] at this
    have hmap : ContinuousWithinAt (fun u : ℝ => (u, w)) (Set.Icc a b) u₀ :=
      ContinuousWithinAt.prodMk continuousWithinAt_id continuousWithinAt_const
    have hcomp := (hf (u₀, w) ⟨hu₀, hwI⟩).comp (f := fun u : ℝ => (u, w)) hmap
      (fun u hu => ⟨hu, hwI⟩)
    simpa [Function.comp] using hcomp
  exact intervalIntegral.continuousWithinAt_of_dominated_interval (a := a) (b := b) (bound := fun _ => C)
    hmeas hbound intervalIntegrable_const hcont

lemma min_kernel_integral_eq {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ u in a..b, ∫ w in a..b, min u w * g u * g w)
      = a * (∫ u in a..b, g u) ^ 2 + ∫ s in a..b, (∫ u in s..b, g u) ^ 2 := by
  let G : ℝ → ℝ := fun u => ∫ t in a..u, g t
  let N : ℝ → ℝ := fun u => ∫ t in a..u, G t
  have hgint : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have hg_int_u : ∀ u ∈ Set.Icc a b, IntervalIntegrable g volume a u := by
    intro u hu
    exact (hg.mono (by intro t ht; exact ⟨ht.1, le_trans ht.2 hu.2⟩)).intervalIntegrable_of_Icc hu.1
  have hg_int_ub : ∀ u ∈ Set.Icc a b, IntervalIntegrable g volume u b := by
    intro u hu
    exact (hg.mono (by intro t ht; exact ⟨le_trans hu.1 ht.1, ht.2⟩)).intervalIntegrable_of_Icc hu.2
  have hGcont : ContinuousOn G (Set.Icc a b) := by
    have h : IntegrableOn g (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]
      exact hg.integrableOn_compact isCompact_Icc
    simpa [G, Set.uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval (f := g) (a := a) (b := b) h
  have hGint : IntervalIntegrable G volume a b := hGcont.intervalIntegrable_of_Icc hab
  have hG_int_u : ∀ u ∈ Set.Icc a b, IntervalIntegrable G volume a u := by
    intro u hu
    exact (hGcont.mono (by intro t ht; exact ⟨ht.1, le_trans ht.2 hu.2⟩)).intervalIntegrable_of_Icc hu.1
  have hNcont : ContinuousOn N (Set.Icc a b) := by
    have h : IntegrableOn G (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]
      exact hGcont.integrableOn_compact isCompact_Icc
    simpa [N, Set.uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval (f := G) (a := a) (b := b) h
  have hGderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt G (g u) u := by
    intro u hu
    have huI : u ∈ Set.Icc a b := ⟨hu.1.le, hu.2.le⟩
    have hgIoo : ContinuousOn g (Set.Ioo a b) := hg.mono Set.Ioo_subset_Icc_self
    have hmeas : StronglyMeasurableAtFilter g (𝓝 u) volume :=
      hgIoo.stronglyMeasurableAtFilter isOpen_Ioo u hu
    have hcu : ContinuousAt g u :=
      hg.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hu) Set.Ioo_subset_Icc_self)
    exact intervalIntegral.integral_hasDerivAt_right (hg_int_u u huI) hmeas hcu
  have hNderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt N (G u) u := by
    intro u hu
    have huI : u ∈ Set.Icc a b := ⟨hu.1.le, hu.2.le⟩
    have hGIoo : ContinuousOn G (Set.Ioo a b) := hGcont.mono Set.Ioo_subset_Icc_self
    have hmeas : StronglyMeasurableAtFilter G (𝓝 u) volume :=
      hGIoo.stronglyMeasurableAtFilter isOpen_Ioo u hu
    have hcu : ContinuousAt G u :=
      hGcont.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hu) Set.Ioo_subset_Icc_self)
    exact intervalIntegral.integral_hasDerivAt_right (hG_int_u u huI) hmeas hcu
  have hGa : G a = 0 := by simp [G]
  have hNa : N a = 0 := by simp [N]
  have hinner : ∀ u ∈ Set.Icc a b,
      (∫ w in a..b, min u w * g w) = u * G b - N u := by
    intro u hu
    have hmincont1 : ContinuousOn (fun w => min u w * g w) (Set.Icc a u) :=
      (continuous_const.min continuous_id).continuousOn.mul
        (hg.mono (by intro t ht; exact ⟨ht.1, le_trans ht.2 hu.2⟩))
    have hmincont2 : ContinuousOn (fun w => min u w * g w) (Set.Icc u b) :=
      (continuous_const.min continuous_id).continuousOn.mul
        (hg.mono (by intro t ht; exact ⟨le_trans hu.1 ht.1, ht.2⟩))
    have hmin_i1 : IntervalIntegrable (fun w => min u w * g w) volume a u :=
      hmincont1.intervalIntegrable_of_Icc hu.1
    have hmin_i2 : IntervalIntegrable (fun w => min u w * g w) volume u b :=
      hmincont2.intervalIntegrable_of_Icc hu.2
    have hsplit : (∫ w in a..b, min u w * g w) =
        (∫ w in a..u, min u w * g w) + ∫ w in u..b, min u w * g w :=
      (intervalIntegral.integral_add_adjacent_intervals hmin_i1 hmin_i2).symm
    have hleft_eq : (∫ w in a..u, min u w * g w) = ∫ w in a..u, w * g w := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [Set.uIcc_of_le hu.1] at hw
      change min u w * g w = w * g w
      rw [min_eq_right hw.2]
    have hright_eq : (∫ w in u..b, min u w * g w) = ∫ w in u..b, u * g w := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [Set.uIcc_of_le hu.2] at hw
      change min u w * g w = u * g w
      rw [min_eq_left hw.1]
    have hleft_ibp : (∫ w in a..u, w * g w) = u * G u - N u := by
      have hcontG : ContinuousOn G (Set.uIcc a u) := by
        rw [Set.uIcc_of_le hu.1]
        exact hGcont.mono (by intro t ht; exact ⟨ht.1, le_trans ht.2 hu.2⟩)
      have hcontId : ContinuousOn (fun w : ℝ => w) (Set.uIcc a u) := continuousOn_id
      have hderivId : ∀ w ∈ Set.Ioo (min a u) (max a u), HasDerivAt (fun x : ℝ => x) (1 : ℝ) w := by
        intro w _
        simpa using hasDerivAt_id w
      have hderivG : ∀ w ∈ Set.Ioo (min a u) (max a u), HasDerivAt G (g w) w := by
        intro w hw
        rw [min_eq_left hu.1, max_eq_right hu.1] at hw
        exact hGderiv w ⟨hw.1, lt_of_lt_of_le hw.2 hu.2⟩
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := a) (b := u) (u := fun x : ℝ => x) (v := G) (u' := fun _ => (1 : ℝ)) (v' := g)
        hcontId hcontG hderivId hderivG (intervalIntegrable_const) (hg_int_u u hu)
      calc
        (∫ w in a..u, w * g w)
            = u * G u - a * G a - ∫ w in a..u, (1 : ℝ) * G w := hibp
        _ = u * G u - N u := by
              simp [N, hGa]
    have hright_ibp : (∫ w in u..b, u * g w) = u * (G b - G u) := by
      rw [intervalIntegral.integral_const_mul]
      have hsub := intervalIntegral.integral_interval_sub_left (f := g) hgint (hg_int_u u hu)
      rw [← hsub]
    rw [hsplit, hleft_eq, hright_eq, hleft_ibp, hright_ibp]
    ring
  have houter : (∫ u in a..b, ∫ w in a..b, min u w * g u * g w)
      = ∫ u in a..b, g u * (u * G b - N u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have huI : u ∈ Set.Icc a b := hu
    have hgr : (∫ w in a..b, min u w * g u * g w)
        = g u * ∫ w in a..b, min u w * g w := by
      have hcongr : (∫ w in a..b, min u w * g u * g w)
          = ∫ w in a..b, g u * (min u w * g w) := by
        apply intervalIntegral.integral_congr
        intro w _
        ring
      rw [hcongr, intervalIntegral.integral_const_mul]
    change (∫ w in a..b, min u w * g u * g w) = g u * (u * G b - N u)
    rw [hgr, hinner u huI]
  rw [houter]
  have hg_cont : ContinuousOn g (Set.Icc a b) := hg
  have hGN_cont : ContinuousOn (fun u => u * g u) (Set.Icc a b) :=
    continuousOn_id.mul hg_cont
  have hN_g_cont : ContinuousOn (fun u => g u * N u) (Set.Icc a b) :=
    hg_cont.mul hNcont
  have hsplit_integral : (∫ u in a..b, g u * (u * G b - N u))
      = G b * (∫ u in a..b, u * g u) - (∫ u in a..b, g u * N u) := by
    have hcongr : (∫ u in a..b, g u * (u * G b - N u))
        = ∫ u in a..b, (G b * (u * g u) - g u * N u) := by
      apply intervalIntegral.integral_congr
      intro u _
      ring
    rw [hcongr]
    have hint1 : IntervalIntegrable (fun u => G b * (u * g u)) volume a b :=
      (hGN_cont.intervalIntegrable_of_Icc hab).const_mul _
    have hint2 : IntervalIntegrable (fun u => g u * N u) volume a b :=
      hN_g_cont.intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
  have hu_g : (∫ u in a..b, u * g u) = b * G b - ∫ u in a..b, G u := by
    have hcontId : ContinuousOn (fun w : ℝ => w) (Set.uIcc a b) := continuousOn_id
    have hcontG : ContinuousOn G (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact hGcont
    have hderivId : ∀ w ∈ Set.Ioo (min a b) (max a b), HasDerivAt (fun x : ℝ => x) (1 : ℝ) w := by
      intro w _; simpa using hasDerivAt_id w
    have hderivG : ∀ w ∈ Set.Ioo (min a b) (max a b), HasDerivAt G (g w) w := by
      intro w hw
      rw [min_eq_left hab, max_eq_right hab] at hw
      exact hGderiv w hw
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := a) (b := b) (u := fun x : ℝ => x) (v := G) (u' := fun _ => (1 : ℝ)) (v' := g)
      hcontId hcontG hderivId hderivG (intervalIntegrable_const) hgint
    calc
      (∫ u in a..b, u * g u)
          = b * G b - a * G a - ∫ u in a..b, (1 : ℝ) * G u := hibp
      _ = b * G b - ∫ u in a..b, G u := by simp [hGa]
  have hgN : (∫ u in a..b, g u * N u) = G b * (∫ u in a..b, G u) - ∫ u in a..b, (G u) ^ 2 := by
    have hcontN : ContinuousOn N (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact hNcont
    have hcontG : ContinuousOn G (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact hGcont
    have hderivN : ∀ w ∈ Set.Ioo (min a b) (max a b), HasDerivAt N (G w) w := by
      intro w hw
      rw [min_eq_left hab, max_eq_right hab] at hw
      exact hNderiv w hw
    have hderivG : ∀ w ∈ Set.Ioo (min a b) (max a b), HasDerivAt G (g w) w := by
      intro w hw
      rw [min_eq_left hab, max_eq_right hab] at hw
      exact hGderiv w hw
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := a) (b := b) (u := N) (v := G) (u' := G) (v' := g)
      hcontN hcontG hderivN hderivG hGint hgint
    have hintN : IntervalIntegrable (fun u => G u * G u) volume a b :=
      (hGcont.mul hGcont).intervalIntegrable_of_Icc hab
    have hcongr : (∫ u in a..b, g u * N u) = ∫ u in a..b, N u * g u := by
      apply intervalIntegral.integral_congr
      intro u _; ring
    rw [hcongr, hibp]
    have hNb : N b = ∫ u in a..b, G u := rfl
    rw [hNa, hNb, zero_mul, sub_zero]
    simp_rw [sq]
    ring
  have hGb : G b = ∫ u in a..b, g u := rfl
  have hNint : IntervalIntegrable N volume a b := hNcont.intervalIntegrable_of_Icc hab
  have hR : (∫ s in a..b, (G b - G s) ^ 2)
      = (b - a) * (G b) ^ 2 - 2 * G b * (∫ u in a..b, G u) + ∫ u in a..b, (G u) ^ 2 := by
    have hcongr : (∫ s in a..b, (G b - G s) ^ 2)
        = ∫ s in a..b, ((G b) ^ 2 - 2 * G b * G s + (G s) ^ 2) := by
      apply intervalIntegral.integral_congr
      intro s _
      ring
    rw [hcongr]
    have hintConst : IntervalIntegrable (fun _ : ℝ => (G b) ^ 2) volume a b := intervalIntegrable_const
    have hintG : IntervalIntegrable (fun s => 2 * G b * G s) volume a b := hGint.const_mul _
    have hintG2 : IntervalIntegrable (fun s => (G s) ^ 2) volume a b :=
      (hGcont.pow 2).intervalIntegrable_of_Icc hab
    calc
      (∫ s in a..b, ((G b) ^ 2 - 2 * G b * G s + (G s) ^ 2))
          = (∫ s in a..b, ((G b) ^ 2 - 2 * G b * G s)) + (∫ s in a..b, (G s) ^ 2) := by
              rw [intervalIntegral.integral_add (hintConst.sub hintG) hintG2]
      _ = ((∫ s in a..b, (G b) ^ 2) - (∫ s in a..b, 2 * G b * G s)) + (∫ s in a..b, (G s) ^ 2) := by
              rw [intervalIntegral.integral_sub hintConst hintG]
      _ = ((b - a) * (G b) ^ 2 - 2 * G b * (∫ u in a..b, G u)) + (∫ u in a..b, (G u) ^ 2) := by
              rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  have hsubst : (∫ s in a..b, (G b - G s) ^ 2) = ∫ s in a..b, (∫ u in s..b, g u) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hsI : s ∈ Set.Icc a b := hs
    have hsub := intervalIntegral.integral_interval_sub_left (f := g) hgint (hg_int_u s hsI)
    simpa [G] using congrArg (fun z => z ^ 2) hsub
  rw [hsplit_integral, hu_g, hgN, hGb]
  rw [← hsubst, hR]
  ring


namespace Kernel
variable (hk : Kernel)

lemma kernelCovMatrix_quadratic (p : ℕ) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (v : Fin (p + 1) → ℝ) :
    v ⬝ᵥ (kernelCovMatrix hk.K p pt c *ᵥ v) =
      ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
        ∫ w in (intervalBounds pt c).1..(intervalBounds pt c).2,
          min u w * (polyVec p u ⬝ᵥ v) * (polyVec p w ⬝ᵥ v) * hk.K u * hk.K w := by
  classical
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  let F : Fin (p + 1) → Fin (p + 1) → ℝ → ℝ → ℝ := fun i j u w =>
    min u w * polyVec p u i * polyVec p w j * hk.K u * hk.K w
  have hKcont : ContinuousOn hk.K (Set.Icc a b) := by
    simpa [a, b] using hk.continuousOn_region pt c hc0 hc1
  have hFcont (i j : Fin (p + 1)) :
      ContinuousOn (Function.uncurry (F i j)) (Set.Icc a b ×ˢ Set.Icc a b) := by
    have hmin : Continuous (Function.uncurry (fun u w : ℝ => min u w)) := continuous_min
    have hpolyi : Continuous (Function.uncurry (fun u w : ℝ => polyVec p u i)) := by
      unfold polyVec
      fun_prop
    have hpolyj : Continuous (Function.uncurry (fun u w : ℝ => polyVec p w j)) := by
      unfold polyVec
      fun_prop
    have hKu : ContinuousOn (Function.uncurry (fun u _w : ℝ => hk.K u)) (Set.Icc a b ×ˢ Set.Icc a b) :=
      hKcont.comp continuousOn_fst (fun q hq => hq.1)
    have hKw : ContinuousOn (Function.uncurry (fun _u w : ℝ => hk.K w)) (Set.Icc a b ×ˢ Set.Icc a b) :=
      hKcont.comp continuousOn_snd (fun q hq => hq.2)
    exact hmin.continuousOn.mul hpolyi.continuousOn |>.mul hpolyj.continuousOn |>.mul hKu |>.mul hKw
  have hFw_int (i j : Fin (p + 1)) {u : ℝ} (hu : u ∈ Set.Icc a b) :
      IntervalIntegrable (fun w => F i j u w) volume a b := by
    have hcont : ContinuousOn (fun w => F i j u w) (Set.Icc a b) := by
      have h := (hFcont i j).comp (continuousOn_const.prodMk continuousOn_id)
        (fun w hw => ⟨hu, hw⟩)
      simpa [Function.comp, Function.uncurry] using h
    exact hcont.intervalIntegrable_of_Icc hab
  have hparam_cont (i j : Fin (p + 1)) :
      ContinuousOn (fun u => ∫ w in a..b, F i j u w) (Set.Icc a b) := by
    have h := continuousOn_parametric_intervalIntegral hab (hFcont i j)
    simpa [Function.uncurry] using h
  have hinner_eq : ∀ u ∈ Set.Icc a b,
      (∫ w in a..b, min u w * (polyVec p u ⬝ᵥ v) * (polyVec p w ⬝ᵥ v) * hk.K u * hk.K w)
        = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            ∫ w in a..b, v i * (v j * F i j u w) := by
    intro u hu
    have hcongr : (∫ w in a..b,
          min u w * (polyVec p u ⬝ᵥ v) * (polyVec p w ⬝ᵥ v) * hk.K u * hk.K w)
        = ∫ w in a..b, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), v i * (v j * F i j u w) := by
      apply intervalIntegral.integral_congr
      intro w _
      simp only [polyVec_dotProduct]
      have hv1 : (polyOfVec p v).eval u = ∑ i : Fin (p + 1), v i * polyVec p u i := by
        rw [eval_polyOfVec]
        simp [polyVec]
      have hv2 : (polyOfVec p v).eval w = ∑ i : Fin (p + 1), v i * polyVec p w i := by
        rw [eval_polyOfVec]
        simp [polyVec]
      rw [hv1, hv2]
      calc
        ((min u w * ∑ i : Fin (p + 1), v i * polyVec p u i) *
            ∑ j : Fin (p + 1), v j * polyVec p w j) * hk.K u * hk.K w
            = (∑ i : Fin (p + 1), v i * polyVec p u i) *
                (∑ j : Fin (p + 1), v j * polyVec p w j) *
                min u w * hk.K u * hk.K w := by ring
        _ = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
                v i * polyVec p u i * (v j * polyVec p w j) * hk.K u * hk.K w * min u w := by
              rw [Finset.sum_mul_sum]
              simp only [Finset.sum_mul, Finset.sum_apply]
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), v i * (v j * F i j u w) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              dsimp [F]
              ring
    rw [hcongr]
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finset_sum]
      intro j _
      exact (hFw_int i j hu).const_mul (v j) |>.const_mul (v i)
    · intro i _
      have hsum : IntervalIntegrable
          (fun w => ∑ j : Fin (p + 1), v i * (v j * F i j u w)) volume a b := by
        convert IntervalIntegrable.sum Finset.univ
          (fun j _ => (hFw_int i j hu).const_mul (v j) |>.const_mul (v i)) using 1
        ext w
        simp [Finset.sum_apply]
      exact hsum
  have houter_eq :
      (∫ u in a..b, ∫ w in a..b,
          min u w * (polyVec p u ⬝ᵥ v) * (polyVec p w ⬝ᵥ v) * hk.K u * hk.K w)
        = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            ∫ u in a..b, ∫ w in a..b, v i * (v j * F i j u w) := by
    have hcongr : (∫ u in a..b, ∫ w in a..b,
          min u w * (polyVec p u ⬝ᵥ v) * (polyVec p w ⬝ᵥ v) * hk.K u * hk.K w)
        = ∫ u in a..b, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            ∫ w in a..b, v i * (v j * F i j u w) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      exact hinner_eq u hu
    rw [hcongr]
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finset_sum]
      intro j _
      have hcont : ContinuousOn (fun u => ∫ w in a..b, v i * (v j * F i j u w)) (Set.Icc a b) := by
        have h1 : ContinuousOn (fun u => v j * ∫ w in a..b, F i j u w) (Set.Icc a b) :=
          continuousOn_const.mul (hparam_cont i j)
        have h2 : ContinuousOn (fun u => v i * (v j * ∫ w in a..b, F i j u w)) (Set.Icc a b) :=
          continuousOn_const.mul h1
        simpa [mul_assoc] using h2
      exact hcont.intervalIntegrable_of_Icc hab
    · intro i _
      have hsumcont : ContinuousOn
          (fun u => ∑ j : Fin (p + 1), ∫ w in a..b, v i * (v j * F i j u w)) (Set.Icc a b) := by
        apply continuousOn_finset_sum
        intro j _
        have h1 : ContinuousOn (fun u => v j * ∫ w in a..b, F i j u w) (Set.Icc a b) :=
          continuousOn_const.mul (hparam_cont i j)
        have h2 : ContinuousOn (fun u => v i * (v j * ∫ w in a..b, F i j u w)) (Set.Icc a b) :=
          continuousOn_const.mul h1
        simpa [mul_assoc] using h2
      exact hsumcont.intervalIntegrable_of_Icc hab
  have hsum_eq : (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            ∫ u in a..b, ∫ w in a..b, v i * (v j * F i j u w))
        = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            v i * ((∫ u in a..b, ∫ w in a..b, F i j u w) * v j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    calc
      (∫ u in a..b, ∫ w in a..b, v i * (v j * F i j u w))
          = ∫ u in a..b, v i * (v j * ∫ w in a..b, F i j u w) := by
              apply intervalIntegral.integral_congr
              intro u _
              change (∫ w in a..b, v i * (v j * F i j u w))
                = v i * (v j * ∫ w in a..b, F i j u w)
              have hcongr2 : (∫ w in a..b, v i * (v j * F i j u w))
                  = ∫ w in a..b, (v i * v j) * F i j u w := by
                apply intervalIntegral.integral_congr
                intro w _
                ring
              rw [hcongr2, intervalIntegral.integral_const_mul]
              ring
      _ = v i * (v j * ∫ u in a..b, ∫ w in a..b, F i j u w) := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ = v i * ((∫ u in a..b, ∫ w in a..b, F i j u w) * v j) := by ring
  have hleft : v ⬝ᵥ (kernelCovMatrix hk.K p pt c *ᵥ v) =
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        v i * ((∫ u in a..b, ∫ w in a..b, F i j u w) * v j) := by
    simp [dotProduct, Matrix.mulVec, kernelCovMatrix, Matrix.of_apply, F, a, b, Finset.mul_sum,
      mul_assoc, mul_comm, mul_left_comm]
  rw [hleft, ← hsum_eq, ← houter_eq]

end Kernel

/-! ### Positivity of the base covariance -/

namespace Kernel
variable (hk : Kernel)

lemma base_weight_moment (p k : ℕ) (hklt : k < p + 1) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    baseDensityWeight hk.K p pt c ⬝ᵥ
        (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p k) =
      (unitVec p 1) ⟨k, hklt⟩ := by
  let S := kernelMomentMatrix hk.K p pt c
  have hSymm : Sᵀ = S := kernelMomentMatrix_transpose hk.K p pt c
  have hSunit : IsUnit S := (hk.kernelMomentMatrix_posDef p pt c hc0 hc1).isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  calc
    baseDensityWeight hk.K p pt c ⬝ᵥ (S *ᵥ unitVec p k)
        = (S *ᵥ baseDensityWeight hk.K p pt c) ⬝ᵥ unitVec p k :=
          dotProduct_mulVec_of_transpose_eq hSymm
            (baseDensityWeight hk.K p pt c) (unitVec p k)
    _ = (S *ᵥ (S⁻¹ *ᵥ unitVec p 1)) ⬝ᵥ unitVec p k := rfl
    _ = ((S * S⁻¹) *ᵥ unitVec p 1) ⬝ᵥ unitVec p k := by
          rw [Matrix.mulVec_mulVec]
    _ = (1 *ᵥ unitVec p 1) ⬝ᵥ unitVec p k := by
          rw [Matrix.mul_nonsing_inv S hSdet]
    _ = (unitVec p 1) ⟨k, hklt⟩ := by
          rw [Matrix.one_mulVec]
          exact dotProduct_unitVec (unitVec p 1) hklt

lemma integral_polyVec_dot_mul_K (p : ℕ) (v : Fin (p + 1) → ℝ)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
      (polyVec p u ⬝ᵥ v) * hk.K u) =
      v ⬝ᵥ (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 0) := by
  classical
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  have hKcont : ContinuousOn hk.K (Set.Icc a b) := by
    simpa [a, b] using hk.continuousOn_region pt c hc0 hc1
  have hterm : ∀ j : Fin (p + 1), IntervalIntegrable
      (fun u => v j * (polyVec p u j * hk.K u)) volume a b := by
    intro j
    have hpoly : Continuous (fun u : ℝ => polyVec p u j) := by
      unfold polyVec
      fun_prop
    exact ((hpoly.continuousOn.mul hKcont).intervalIntegrable_of_Icc hab).const_mul (v j)
  have hint_eq (j : Fin (p + 1)) :
      (∫ u in a..b, polyVec p u j * hk.K u) =
        (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 0) j := by
    simp only [Matrix.mulVec, kernelMomentMatrix, Matrix.of_apply, dotProduct]
    rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1))]
    · simp [unitVec]
      apply intervalIntegral.integral_congr
      intro u _
      simp [polyVec]
    · intro j' _ hj'
      have hne : (j' : ℕ) ≠ 0 := by
        intro h
        exact hj' (Fin.ext h)
      simp [unitVec, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  calc
    (∫ u in a..b, (polyVec p u ⬝ᵥ v) * hk.K u)
        = ∫ u in a..b, ∑ j : Fin (p + 1), v j * (polyVec p u j * hk.K u) := by
            apply intervalIntegral.integral_congr
            intro u _
            simp only [dotProduct, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
    _ = ∑ j : Fin (p + 1), ∫ u in a..b, v j * (polyVec p u j * hk.K u) :=
          intervalIntegral.integral_finset_sum (s := Finset.univ) (h := fun j _ => hterm j)
    _ = ∑ j : Fin (p + 1), v j * (∫ u in a..b, polyVec p u j * hk.K u) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [intervalIntegral.integral_const_mul]
    _ = ∑ j : Fin (p + 1),
          v j * (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 0) j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hint_eq j]
    _ = v ⬝ᵥ (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 0) := by
          simp [dotProduct, mul_assoc]

lemma integral_polyVec_dot_u_mul_K (hp : 1 ≤ p) (v : Fin (p + 1) → ℝ)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
      u * (polyVec p u ⬝ᵥ v) * hk.K u) =
      v ⬝ᵥ (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 1) := by
  classical
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  have h1lt : 1 < p + 1 := Nat.succ_lt_succ hp
  have hab : a ≤ b := (intervalBounds_lt pt c hc0).le
  have hKcont : ContinuousOn hk.K (Set.Icc a b) := by
    simpa [a, b] using hk.continuousOn_region pt c hc0 hc1
  have hterm : ∀ j : Fin (p + 1), IntervalIntegrable
      (fun u => v j * ((u * polyVec p u j) * hk.K u)) volume a b := by
    intro j
    have hpoly : Continuous (fun u : ℝ => u * polyVec p u j) := by
      unfold polyVec
      fun_prop
    exact ((hpoly.continuousOn.mul hKcont).intervalIntegrable_of_Icc hab).const_mul (v j)
  have hint_eq (j : Fin (p + 1)) :
      (∫ u in a..b, u * polyVec p u j * hk.K u) =
        (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 1) j := by
    simp only [Matrix.mulVec, kernelMomentMatrix, Matrix.of_apply, dotProduct]
    rw [Finset.sum_eq_single (⟨1, h1lt⟩ : Fin (p + 1))]
    · simp [unitVec]
      apply intervalIntegral.integral_congr
      intro u _
      simp only [polyVec, pow_one]
      ring
    · intro j' _ hj'
      have hne : (j' : ℕ) ≠ 1 := by
        intro h
        exact hj' (Fin.ext h)
      simp [unitVec, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  calc
    (∫ u in a..b, u * (polyVec p u ⬝ᵥ v) * hk.K u)
        = ∫ u in a..b, ∑ j : Fin (p + 1), v j * ((u * polyVec p u j) * hk.K u) := by
            apply intervalIntegral.integral_congr
            intro u _
            simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
    _ = ∑ j : Fin (p + 1), ∫ u in a..b, v j * ((u * polyVec p u j) * hk.K u) :=
          intervalIntegral.integral_finset_sum (s := Finset.univ) (h := fun j _ => hterm j)
    _ = ∑ j : Fin (p + 1), v j * (∫ u in a..b, u * polyVec p u j * hk.K u) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [intervalIntegral.integral_const_mul]
    _ = ∑ j : Fin (p + 1),
          v j * (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 1) j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hint_eq j]
    _ = v ⬝ᵥ (kernelMomentMatrix hk.K p pt c *ᵥ unitVec p 1) := by
          simp [dotProduct, mul_assoc]

end Kernel


lemma exists_Ioo_of_continuousOn_ne_zero {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {c : ℝ} (hc : c ∈ Set.Icc a b) (hne : g c ≠ 0) :
    ∃ x ∈ Set.Ioo a b, g x ≠ 0 := by
  by_cases hca : c = a
  · subst hca
    have hcont : ContinuousWithinAt g (Set.Icc c b) c := hg c ⟨le_rfl, hab.le⟩
    have hgcabs : 0 < |g c| := abs_pos.mpr hne
    obtain ⟨δ, hδpos, hδball⟩ :=
      (Metric.continuousWithinAt_iff.mp hcont) (|g c| / 2) (half_pos hgcabs)
    let t : ℝ := min ((b - c) / 2) (δ / 2)
    have htpos : 0 < t := lt_min (half_pos (sub_pos.mpr hab)) (half_pos hδpos)
    have htle1 : t ≤ (b - c) / 2 := min_le_left _ _
    have htle2 : t ≤ δ / 2 := min_le_right _ _
    have htlt_b : c + t < b := by
      have hb : 0 < (b - c) / 2 := half_pos (sub_pos.mpr hab)
      linarith
    let x : ℝ := c + t
    have hxIoo : x ∈ Set.Ioo c b := ⟨by dsimp [x]; linarith, by simpa [x] using htlt_b⟩
    have hxIcc : x ∈ Set.Icc c b := ⟨hxIoo.1.le, hxIoo.2.le⟩
    have hdist : dist x c < δ := by
      rw [Real.dist_eq]
      have hxsub : x - c = t := by dsimp [x]; ring
      rw [hxsub, abs_of_pos htpos]
      linarith
    have hclose := hδball hxIcc hdist
    rw [Real.dist_eq] at hclose
    have hgx_ne : g x ≠ 0 := by
      intro hgx0
      have hclose' : |g c| < |g c| / 2 := by simpa [hgx0] using hclose
      linarith
    exact ⟨x, hxIoo, hgx_ne⟩
  · by_cases hcb : c = b
    · subst hcb
      have hcont : ContinuousWithinAt g (Set.Icc a c) c := hg c ⟨hab.le, le_rfl⟩
      have hgcabs : 0 < |g c| := abs_pos.mpr hne
      obtain ⟨δ, hδpos, hδball⟩ :=
        (Metric.continuousWithinAt_iff.mp hcont) (|g c| / 2) (half_pos hgcabs)
      let t : ℝ := min ((c - a) / 2) (δ / 2)
      have htpos : 0 < t := lt_min (half_pos (sub_pos.mpr hab)) (half_pos hδpos)
      have htle1 : t ≤ (c - a) / 2 := min_le_left _ _
      have htle2 : t ≤ δ / 2 := min_le_right _ _
      have htgt_a : a < c - t := by
        have ha : 0 < (c - a) / 2 := half_pos (sub_pos.mpr hab)
        linarith
      let x : ℝ := c - t
      have hxIoo : x ∈ Set.Ioo a c := ⟨by simpa [x] using htgt_a, by dsimp [x]; linarith⟩
      have hxIcc : x ∈ Set.Icc a c := ⟨hxIoo.1.le, hxIoo.2.le⟩
      have hdist : dist x c < δ := by
        rw [Real.dist_eq]
        have hxsub : x - c = -t := by dsimp [x]; ring
        rw [hxsub, abs_neg, abs_of_pos htpos]
        linarith
      have hclose := hδball hxIcc hdist
      rw [Real.dist_eq] at hclose
      have hgx_ne : g x ≠ 0 := by
        intro hgx0
        have hclose' : |g c| < |g c| / 2 := by simpa [hgx0] using hclose
        linarith
      exact ⟨x, hxIoo, hgx_ne⟩
    · exact ⟨c, ⟨lt_of_le_of_ne hc.1 (Ne.symm hca), lt_of_le_of_ne hc.2 hcb⟩, hne⟩

lemma integral_tail_sq_pos {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hgint0 : ∫ u in a..b, g u = 0)
    (hne : ∃ c ∈ Set.Ioo a b, g c ≠ 0) :
    0 < ∫ s in a..b, (∫ u in s..b, g u) ^ 2 := by
  let H : ℝ → ℝ := fun s => (∫ u in s..b, g u) ^ 2
  have hab_le : a ≤ b := hab.le
  have hgint : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab_le
  have hprim : ContinuousOn (fun s => ∫ u in a..s, g u) (Set.Icc a b) := by
    have h : IntegrableOn g (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab_le]
      exact hg.integrableOn_compact isCompact_Icc
    simpa [Set.uIcc_of_le hab_le] using
      intervalIntegral.continuousOn_primitive_interval (f := g) (a := a) (b := b) h
  have hGcont : ContinuousOn (fun s => ∫ u in s..b, g u) (Set.Icc a b) := by
    have heq : Set.EqOn (fun s => ∫ u in s..b, g u)
        (fun s => (∫ u in a..b, g u) - ∫ u in a..s, g u) (Set.Icc a b) := by
      intro s hs
      have has : IntervalIntegrable g volume a s :=
        (hg.mono (by intro t ht; exact ⟨ht.1, ht.2.trans hs.2⟩)).intervalIntegrable_of_Icc hs.1
      exact (intervalIntegral.integral_interval_sub_left hgint has).symm
    exact (continuousOn_const.sub hprim).congr heq
  have hHcont : ContinuousOn H (Set.Icc a b) := hGcont.pow 2
  by_contra hnot
  push_neg at hnot
  have hHzero_or : 0 ≤ ∫ s in a..b, H s :=
    intervalIntegral.integral_nonneg hab_le (fun s _ => sq_nonneg _)
  have hHzero : ∫ s in a..b, H s = 0 := le_antisymm hnot hHzero_or
  have hHnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc a b)] H :=
    ae_of_all _ (fun _ => sq_nonneg _)
  have hHae_Ioc : H =ᵐ[(volume : Measure ℝ).restrict (Set.Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab_le hHnonneg
      (hHcont.intervalIntegrable_of_Icc hab_le)).mp hHzero
  have hHae_Ioo : H =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)] 0 := by
    exact ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl) hHae_Ioc
  have hHeq_Ioo : Set.EqOn H 0 (Set.Ioo a b) := by
    refine eqOn_of_ae_eq hHae_Ioo (hHcont.mono Set.Ioo_subset_Icc_self)
      continuousOn_const ?_
    intro s hs
    have hsub : Set.Ioo a b ⊆ closure (interior (Set.Ioo a b)) := by
      simpa [interior_Ioo] using (subset_closure : Set.Ioo a b ⊆ closure (Set.Ioo a b))
    exact hsub hs
  have hGzero_Ioo : ∀ s ∈ Set.Ioo a b, ∫ u in s..b, g u = 0 := by
    intro s hs
    have hsIcc : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs
    have hsIoc : s ∈ Set.Ioc a b := Set.Ioo_subset_Ioc_self hs
    have hH0 : H s = 0 := hHeq_Ioo hs
    exact (sq_eq_zero_iff.mp hH0)
  have hFzero_Ioo : ∀ s ∈ Set.Ioo a b, ∫ u in a..s, g u = 0 := by
    intro s hs
    have hsIcc : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs
    have has : IntervalIntegrable g volume a s :=
      (hg.mono (by intro t ht; exact ⟨ht.1, ht.2.trans hsIcc.2⟩)).intervalIntegrable_of_Icc hsIcc.1
    have hsub := intervalIntegral.integral_interval_sub_left hgint has
    have hGb := hGzero_Ioo s hs
    linarith
  have hae_deriv := IntervalIntegrable.ae_hasDerivAt_integral (f := g) (a := a) (b := b) hgint
  have hg_zero_ae_Ioo : g =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)] 0 := by
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b → g x = 0 := by
      filter_upwards [hae_deriv] with x hx hxIoo
      have hxIcc : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hxIoo
      have hderiv : HasDerivAt (fun y => ∫ t in a..y, g t) (g x) x := by
        have hxU : x ∈ Set.uIcc a b := by
          rw [Set.uIcc_of_le hab_le]
          exact hxIcc
        have haU : a ∈ Set.uIcc a b := by
          rw [Set.uIcc_of_le hab_le]
          exact ⟨le_rfl, hab_le⟩
        exact hx hxU a haU
      have hev : (fun y => ∫ t in a..y, g t) =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
        exact hFzero_Ioo y hy
      have hderiv0 : HasDerivAt (fun y => ∫ t in a..y, g t) 0 x :=
        (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
      exact hderiv.unique hderiv0
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hae
  have hGeq_Ioo : Set.EqOn g 0 (Set.Ioo a b) := by
    refine eqOn_of_ae_eq hg_zero_ae_Ioo (hg.mono Set.Ioo_subset_Icc_self)
      continuousOn_const ?_
    intro s hs
    have hsub : Set.Ioo a b ⊆ closure (interior (Set.Ioo a b)) := by
      simpa [interior_Ioo] using (subset_closure : Set.Ioo a b ⊆ closure (Set.Ioo a b))
    exact hsub hs
  obtain ⟨c, hc, hcne⟩ := hne
  exact hcne (hGeq_Ioo hc)

namespace Kernel
variable (hk : Kernel)

lemma kernelCovMatrix_quadratic_eq_min (p : ℕ) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (v : Fin (p + 1) → ℝ) :
    v ⬝ᵥ (kernelCovMatrix hk.K p pt c *ᵥ v) =
      ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
        ∫ w in (intervalBounds pt c).1..(intervalBounds pt c).2,
          min u w * ((polyVec p u ⬝ᵥ v) * hk.K u) *
            ((polyVec p w ⬝ᵥ v) * hk.K w) := by
  rw [hk.kernelCovMatrix_quadratic p pt c hc0 hc1 v]
  apply intervalIntegral.integral_congr
  intro u _
  apply intervalIntegral.integral_congr
  intro w _
  ring

lemma baseCovariance_pos (hp : 1 ≤ p) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 < baseDensityWeight hk.K p pt c ⬝ᵥ
      (kernelCovMatrix hk.K p pt c *ᵥ baseDensityWeight hk.K p pt c) := by
  classical
  let a := (intervalBounds pt c).1
  let b := (intervalBounds pt c).2
  let w0 := baseDensityWeight hk.K p pt c
  let S := kernelMomentMatrix hk.K p pt c
  let g : ℝ → ℝ := fun u => (polyVec p u ⬝ᵥ w0) * hk.K u
  have hab : a < b := intervalBounds_lt pt c hc0
  have hab_le : a ≤ b := hab.le
  have hKcont : ContinuousOn hk.K (Set.Icc a b) := by
    simpa [a, b] using hk.continuousOn_region pt c hc0 hc1
  have hgcont : ContinuousOn g (Set.Icc a b) := by
    have hpoly : Continuous (fun u : ℝ => polyVec p u ⬝ᵥ w0) := by
      unfold polyVec
      fun_prop
    exact hpoly.continuousOn.mul hKcont
  have hw0_ne : w0 ≠ 0 := by
    intro hzero
    have hSunit : IsUnit S := (hk.kernelMomentMatrix_posDef p pt c hc0 hc1).isUnit
    have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
    have hS_w0 : S *ᵥ w0 = unitVec p 1 := by
      dsimp [w0, S, baseDensityWeight]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSdet]
      exact Matrix.one_mulVec _
    have : unitVec p 1 = 0 := by
      rw [← hS_w0, hzero, Matrix.mulVec_zero]
    have hval : (unitVec p 1) (⟨1, Nat.succ_lt_succ hp⟩ : Fin (p + 1)) = 1 := by
      simp [unitVec]
    have : (1 : ℝ) = 0 := by
      rw [← hval, this, Pi.zero_apply]
    norm_num at this
  have hInt_poly_pos := hk.integral_poly_sq_mul_pos p pt c hc0 hc1 hw0_ne
  let Fpoly : ℝ → ℝ := fun u => ((polyOfVec p w0).eval u) ^ 2 * hk.K u
  have hFpoly_cont : ContinuousOn Fpoly (Set.Icc a b) := by
    dsimp [Fpoly]
    exact (Polynomial.continuous (polyOfVec p w0)).pow 2 |>.continuousOn.mul hKcont
  have hFpoly_nonneg : ∀ u ∈ Set.Icc a b, 0 ≤ Fpoly u := by
    intro u _
    dsimp [Fpoly]
    exact mul_nonneg (sq_nonneg _) (hk.h_nonneg u)
  have hExists_poly_pos : ∃ u ∈ Set.Icc a b, 0 < Fpoly u := by
    by_contra hnone
    push_neg at hnone
    have hFae : Fpoly =ᵐ[(volume : Measure ℝ).restrict (Set.Ioc a b)] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with u hu
      have huIcc : u ∈ Set.Icc a b := ⟨hu.1.le, hu.2⟩
      have hle : Fpoly u ≤ 0 := hnone u huIcc
      exact le_antisymm hle (hFpoly_nonneg u huIcc)
    have hFint_zero : ∫ u in a..b, Fpoly u = 0 := by
      rw [intervalIntegral.integral_of_le hab_le]
      exact integral_eq_zero_of_ae hFae
    have hpos' : 0 < ∫ u in a..b, Fpoly u := by
      simpa [a, b, Fpoly] using hInt_poly_pos
    linarith
  obtain ⟨u0, hu0Icc, hu0pos⟩ := hExists_poly_pos
  have hg_u0_ne : g u0 ≠ 0 := by
    intro hgu
    dsimp [g] at hgu
    have hpoly_eval : (polyVec p u0 ⬝ᵥ w0) = (polyOfVec p w0).eval u0 :=
      polyVec_dotProduct w0 u0
    rw [hpoly_eval] at hgu
    have hmul : (polyOfVec p w0).eval u0 * hk.K u0 = 0 := hgu
    have hF0 : Fpoly u0 = 0 := by
      dsimp [Fpoly]
      calc
        ((polyOfVec p w0).eval u0) ^ 2 * hk.K u0
            = ((polyOfVec p w0).eval u0) * ((polyOfVec p w0).eval u0 * hk.K u0) := by ring
        _ = 0 := by rw [hmul, mul_zero]
    linarith
  obtain ⟨c0, hc0Ioo, hc0_ne⟩ :=
    exists_Ioo_of_continuousOn_ne_zero hab hgcont hu0Icc hg_u0_ne
  have hIntg : ∫ u in a..b, g u = w0 ⬝ᵥ (S *ᵥ unitVec p 0) := by
    simpa [g, w0, S, a, b] using hk.integral_polyVec_dot_mul_K p w0 pt c hc0 hc1
  have hdot0 : w0 ⬝ᵥ (S *ᵥ unitVec p 0) = 0 := by
    have h0lt : 0 < p + 1 := Nat.succ_pos p
    have hbw := hk.base_weight_moment p 0 h0lt pt c hc0 hc1
    have hunit0 : (unitVec p 1) (⟨0, h0lt⟩ : Fin (p + 1)) = 0 := by
      simp [unitVec, show (0 : ℕ) ≠ 1 by norm_num]
    simpa [w0, S, hunit0] using hbw
  have hgint0 : ∫ u in a..b, g u = 0 := by
    rw [hIntg, hdot0]
  have hquad : w0 ⬝ᵥ (kernelCovMatrix hk.K p pt c *ᵥ w0) =
      ∫ u in a..b, ∫ w in a..b, min u w * g u * g w := by
    have h := hk.kernelCovMatrix_quadratic_eq_min p pt c hc0 hc1 w0
    simpa [a, b, g, mul_assoc] using h
  have hmin := min_kernel_integral_eq hab_le hgcont
  have htailpos : 0 < ∫ s in a..b, (∫ u in s..b, g u) ^ 2 :=
    integral_tail_sq_pos hab hgcont hgint0 ⟨c0, hc0Ioo, hc0_ne⟩
  calc
    0 < ∫ s in a..b, (∫ u in s..b, g u) ^ 2 := htailpos
    _ = a * (∫ u in a..b, g u) ^ 2 + ∫ s in a..b, (∫ u in s..b, g u) ^ 2 := by
          rw [hgint0]
          ring
    _ = ∫ u in a..b, ∫ w in a..b, min u w * g u * g w := hmin.symm
    _ = w0 ⬝ᵥ (kernelCovMatrix hk.K p pt c *ᵥ w0) := hquad.symm

end Kernel


namespace DGP
variable {p : ℕ} (d : DGP p)

lemma varianceScalar_pos (hk : Kernel) (hp : 1 ≤ p) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {x : ℝ} (hx : x ∈ Set.Icc d.xL d.xU) :
    0 < d.varianceScalar hk.K x pt c := by
  rw [d.varianceScalar_eq_f_mul_base hk pt c hc0 hc1 hx]
  exact mul_pos (d.hf_pos x hx) (hk.baseCovariance_pos hp pt c hc0 hc1)

lemma exists_varianceScalar_lower (hk : Kernel) (hp : 1 ≤ p) (pt : PointType) (c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ m > 0, ∀ x ∈ Set.Icc d.xL d.xU, m ≤ d.varianceScalar hk.K x pt c := by
  obtain ⟨mf, hmfpos, hmf⟩ := d.exists_f_pos_lower
  let B := baseDensityWeight hk.K p pt c ⬝ᵥ
    (kernelCovMatrix hk.K p pt c *ᵥ baseDensityWeight hk.K p pt c)
  have hBpos : 0 < B := hk.baseCovariance_pos hp pt c hc0 hc1
  refine ⟨mf * B, mul_pos hmfpos hBpos, ?_⟩
  intro x hx
  rw [d.varianceScalar_eq_f_mul_base hk pt c hc0 hc1 hx]
  exact mul_le_mul_of_nonneg_right (hmf x hx) hBpos.le

lemma exists_f_abs_bound_all : ∃ M ≥ 0, ∀ t : ℝ, |d.f t| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := d.exists_f_abs_bound
  refine ⟨M, hM0, ?_⟩
  intro t
  by_cases ht : t ∈ Set.Icc d.xL d.xU
  · exact hM t ht
  · have hz : d.f t = 0 := by
      apply d.hf_support
      have hnot : ¬ (d.xL ≤ t ∧ t ≤ d.xU) := by simpa [Set.mem_Icc] using ht
      rcases not_and_or.mp hnot with hlt | hgt
      · exact Or.inl (not_le.mp hlt)
      · exact Or.inr (not_le.mp hgt)
    rw [hz, abs_zero]
    exact hM0

end DGP

noncomputable def linInfluenceKernel {p : ℕ} (d : DGP p) (K : ℝ → ℝ)
    (w : Fin (p + 1) → ℝ) (x h t u : ℝ) : ℝ :=
  ((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u)) *
    (K u * d.f (x + h * u)) * (polyVec p u ⬝ᵥ w)

lemma measurable_linInfluenceKernel {p : ℕ} (d : DGP p) (hk : Kernel)
    (w : Fin (p + 1) → ℝ) (x h : ℝ) :
    Measurable (Function.uncurry (linInfluenceKernel d hk.K w x h)) := by
  have hmeas_le : MeasurableSet {z : ℝ × ℝ | z.1 ≤ x + h * z.2} := by
    exact measurableSet_le measurable_fst (measurable_const.add (measurable_const.mul measurable_snd))
  have hind : Measurable (fun z : ℝ × ℝ =>
      (if z.1 ≤ x + h * z.2 then (1 : ℝ) else 0)) :=
    Measurable.ite hmeas_le measurable_const measurable_const
  have hFarg : Measurable (fun z : ℝ × ℝ => d.F (x + h * z.2)) :=
    d.measurable_F.comp (measurable_const.add (measurable_const.mul measurable_snd))
  have hKarg : Measurable (fun z : ℝ × ℝ => hk.K z.2) :=
    hk.measurable.comp measurable_snd
  have hfarg : Measurable (fun z : ℝ × ℝ => d.f (x + h * z.2)) :=
    d.hf_meas.comp (measurable_const.add (measurable_const.mul measurable_snd))
  have hpoly : Measurable (fun z : ℝ × ℝ => polyVec p z.2 ⬝ᵥ w) := by
    have hcont : Continuous (fun u : ℝ => (polyOfVec p w).eval u) :=
      Polynomial.continuous (polyOfVec p w)
    have heq : (fun z : ℝ × ℝ => polyVec p z.2 ⬝ᵥ w) =
        fun z => (polyOfVec p w).eval z.2 := by
      funext z
      exact polyVec_dotProduct w z.2
    rw [heq]
    exact hcont.measurable.comp measurable_snd
  unfold Function.uncurry linInfluenceKernel
  exact (hind.sub hFarg).mul (hKarg.mul hfarg) |>.mul hpoly

lemma intervalIntegrable_of_bound_Ioc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} {C : ℝ}
    (hg : Measurable g) (hC : ∀ u ∈ Set.Ioc a b, |g u| ≤ C) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact Integrable.of_bound (hg.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with u hu
      simpa [Real.norm_eq_abs] using hC u hu)

lemma DGP.linInfluence_measurable_coord (hk : Kernel) (x : ℝ) (pt : PointType) (c : ℝ) (h : ℝ)
    (k : Fin (p + 1)) :
    Measurable (fun t => linInfluence d hk.K x pt c h k t) := by
  have hjoint : Measurable (Function.uncurry (fun (t : ℝ) (u : ℝ) =>
      ((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u)) *
        (hk.K u * d.f (x + h * u)) * polyVec p u k)) := by
    have hmeas_le : MeasurableSet {z : ℝ × ℝ | z.1 ≤ x + h * z.2} :=
      measurableSet_le measurable_fst (measurable_const.add (measurable_const.mul measurable_snd))
    have hind : Measurable (fun z : ℝ × ℝ =>
        (if z.1 ≤ x + h * z.2 then (1 : ℝ) else 0)) :=
      Measurable.ite hmeas_le measurable_const measurable_const
    have hFarg : Measurable (fun z : ℝ × ℝ => d.F (x + h * z.2)) :=
      d.measurable_F.comp (measurable_const.add (measurable_const.mul measurable_snd))
    have hKarg : Measurable (fun z : ℝ × ℝ => hk.K z.2) :=
      hk.measurable.comp measurable_snd
    have hfarg : Measurable (fun z : ℝ × ℝ => d.f (x + h * z.2)) :=
      d.hf_meas.comp (measurable_const.add (measurable_const.mul measurable_snd))
    have hpoly : Measurable (fun z : ℝ × ℝ => polyVec p z.2 k) := by
      have hcont : Continuous (fun u : ℝ => polyVec p u k) := by
        unfold polyVec
        fun_prop
      exact hcont.measurable.comp measurable_snd
    unfold Function.uncurry
    exact (hind.sub hFarg).mul (hKarg.mul hfarg) |>.mul hpoly
  have hinterval : Measurable (fun t => ∫ u in (intervalBounds pt c).1..(intervalBounds pt c).2,
      ((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u)) *
        (hk.K u * d.f (x + h * u)) * polyVec p u k) := by
    let a := (intervalBounds pt c).1
    let b := (intervalBounds pt c).2
    let F : ℝ → ℝ → ℝ := fun t u =>
      ((if t ≤ x + h * u then (1 : ℝ) else 0) - d.F (x + h * u)) *
        (hk.K u * d.f (x + h * u)) * polyVec p u k
    have hjoint' : Measurable (Function.uncurry F) := by
      simpa [F] using hjoint
    have hsm : StronglyMeasurable (Function.uncurry F) := hjoint'.stronglyMeasurable
    rcases le_total a b with hab | hba
    · have hEq : (fun t => ∫ u in a..b, F t u) =
          fun t => ∫ u, F t u ∂(volume.restrict (Set.Ioc a b)) := by
        funext t
        rw [intervalIntegral.integral_of_le hab]
      rw [show (fun t => ∫ u in a..b, F t u) = _ from hEq]
      exact (hsm.integral_prod_right' (ν := volume.restrict (Set.Ioc a b))).measurable
    · have hEq : (fun t => ∫ u in a..b, F t u) =
          fun t => -∫ u, F t u ∂(volume.restrict (Set.Ioc b a)) := by
        funext t
        rw [intervalIntegral.integral_of_ge hba]
      rw [show (fun t => ∫ u in a..b, F t u) = _ from hEq]
      have hsm' : StronglyMeasurable
          (fun t => ∫ u, Function.uncurry F (t, u) ∂(volume.restrict (Set.Ioc b a))) :=
        hsm.integral_prod_right' (ν := volume.restrict (Set.Ioc b a))
      exact hsm'.neg.measurable
  simpa [linInfluence] using hinterval


end

end LocalPolyDensity
