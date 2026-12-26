import Mathlib

set_option maxHeartbeats 1000000

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Classical

namespace GraphCombTesting

/-! ## Gaussian graph coordinates and fixed-size cliques -/

abbrev Edge (m : ℕ) := {e : Sym2 (Fin m) // ¬ e.IsDiag}

def kVertexSets (m k : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin m)).powersetCard k

lemma mem_kVertexSets {m k : ℕ} {V : Finset (Fin m)} :
    V ∈ kVertexSets m k ↔ V.card = k := by
  simp [kVertexSets]

lemma not_isDiag_of_mem_offDiag_image {m : ℕ} {V : Finset (Fin m)} {e : Sym2 (Fin m)}
    (he : e ∈ V.offDiag.image Sym2.mk) : ¬ e.IsDiag := by
  rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
  simp only [Finset.mem_offDiag] at hp
  rw [Sym2.mk_isDiag_iff]
  exact hp.2.2

def cliqueEdgeImage {m : ℕ} (V : Finset (Fin m))
    (e : {x // x ∈ V.offDiag.image Sym2.mk}) : Edge m :=
  ⟨e.1, not_isDiag_of_mem_offDiag_image e.2⟩

def cliqueEdges {m : ℕ} (V : Finset (Fin m)) : Finset (Edge m) :=
  (V.offDiag.image Sym2.mk).attach.image (cliqueEdgeImage V)

lemma card_cliqueEdges {m : ℕ} (V : Finset (Fin m)) :
    (cliqueEdges V).card = V.card.choose 2 := by
  classical
  have hinj : Function.Injective (cliqueEdgeImage V) := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun e : Edge m => e.1) hab
  rw [cliqueEdges, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  exact Sym2.card_image_offDiag V

lemma card_kVertexSets (m k : ℕ) : (kVertexSets m k).card = Nat.choose m k := by
  simp [kVertexSets]

lemma cliqueEdges_card_of_mem {m k : ℕ} {V : Finset (Fin m)} (hV : V ∈ kVertexSets m k) :
    (cliqueEdges V).card = Nat.choose k 2 := by
  rw [card_cliqueEdges]
  exact congrArg (fun n => Nat.choose n 2) ((mem_kVertexSets.mp hV))

/-! ## One-dimensional Gaussian facts and product densities -/

lemma gaussianReal_shift_density (μ : ℝ) :
    (gaussianReal 0 1).withDensity
      (fun x : ℝ => ENNReal.ofReal (Real.exp (μ * x - μ ^ 2 / 2))) = gaussianReal μ 1 := by
  have hpdf (x : ℝ) :
      gaussianPDF 0 1 x * ENNReal.ofReal (Real.exp (μ * x - μ ^ 2 / 2)) = gaussianPDF μ 1 x := by
    rw [gaussianPDF_def, gaussianPDF_def,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  ext s hs
  rw [withDensity_apply _ hs, gaussianReal_apply _ (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [gaussianReal_of_var_ne_zero (μ := 0) (v := 1) (by norm_num)]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul volume
    (by fun_prop : Measurable (gaussianPDF 0 1))
    (by fun_prop : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (μ * x - μ ^ 2 / 2)))) hs]
  simp_rw [Pi.mul_apply]
  congr 1
  funext x
  exact hpdf x

lemma pi_withDensity_real {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (hfin : ∀ i, ∫⁻ x, f i x ∂ μ i ≠ ∞) :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun y : ι → ℝ => ∏ i, f i (y i)) := by
  classical
  haveI : ∀ i, IsFiniteMeasure ((μ i).withDensity (f i)) :=
    fun i => isFiniteMeasure_withDensity (hfin i)
  haveI : ∀ i, SigmaFinite ((μ i).withDensity (f i)) := fun i => inferInstance
  haveI : ∀ i, SigmaFinite (μ i) := fun i => inferInstance
  symm
  refine (Measure.pi_eq (μ := fun i => (μ i).withDensity (f i)) (fun s hs => ?_)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  let Y : ι → ℝ → ℝ≥0∞ := fun i => (s i).indicator (f i)
  let X : ι → (ι → ℝ) → ℝ≥0∞ := fun i y => Y i (y i)
  have hXmeas : ∀ i, Measurable (X i) := by
    intro i
    exact ((hf i).indicator (hs i)).comp (measurable_pi_apply i)
  have h_ind : iIndepFun X (Measure.pi μ) := by
    have hbase : iIndepFun (fun (i : ι) (y : ι → ℝ) => y i) (Measure.pi μ) := by
      simpa using (iIndepFun_pi (μ := μ) (X := fun _ => id)
        (mX := fun _ => aemeasurable_id))
    exact hbase.comp (fun i x => Y i x) (fun i => (hf i).indicator (hs i))
  have hindicator : (fun y : ι → ℝ => (Set.univ.pi s).indicator (fun y => ∏ i, f i (y i)) y)
      = fun y => ∏ i, X i y := by
    funext y
    by_cases hy : y ∈ Set.univ.pi s
    · have hy' : ∀ i, y i ∈ s i := by simpa using hy
      simp [X, Y, hy']
    · simp only [Set.indicator_of_notMem hy]
      have hy' : ¬ ∀ i, y i ∈ s i := by simpa using hy
      push_neg at hy'
      obtain ⟨i, hi⟩ := hy'
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [X, Y, Set.indicator_of_notMem hi])
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs),
    hindicator, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X h_ind hXmeas]
  apply Finset.prod_congr rfl
  intro i _
  have hmp := measurePreserving_eval (μ := μ) i
  have hYmeas : Measurable (Y i) := (hf i).indicator (hs i)
  change (∫⁻ a, X i a ∂Measure.pi μ) = ((fun i => (μ i).withDensity (f i)) i) (s i)
  have hXcomp : (fun a : ι → ℝ => X i a) = Y i ∘ Function.eval i := rfl
  rw [hXcomp]
  change (∫⁻ a, Y i (Function.eval i a) ∂Measure.pi μ) = _
  rw [MeasurePreserving.lintegral_comp hmp hYmeas]
  simp only [Y]
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

lemma gaussianReal_hasSubgaussianMGF_center (μ : ℝ) :
    HasSubgaussianMGF (fun y : ℝ => y - μ) 1 (gaussianReal μ 1) := by
  refine ⟨?_, ?_⟩
  · intro t
    have h := integrable_exp_mul_gaussianReal (μ := μ) (v := 1) t
    convert h.const_mul (Real.exp (-(t * μ))) using 2 with y
    rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  · intro t
    have hsub : mgf (fun y : ℝ => y - μ) (gaussianReal μ 1) t
        = mgf (fun y : ℝ => y + (-μ)) (gaussianReal μ 1) t := rfl
    rw [hsub, mgf_add_const,
      mgf_gaussianReal (μ := μ) (v := 1) (hX := by simp)]
    simp only [NNReal.coe_one, one_mul]
    rw [← Real.exp_add]
    have hexp : μ * t + t ^ 2 / 2 + t * (-μ) = t ^ 2 / 2 := by ring
    rw [hexp]

/-! ## Fixed-size planted-clique Gaussian testing model -/

abbrev Observation (m : ℕ) := Edge m → ℝ

def nullMeasure (m : ℕ) : Measure (Observation m) :=
  Measure.pi (fun _ : Edge m => gaussianReal 0 1)

def cliqueMean {m : ℕ} (V : Finset (Fin m)) (μ : ℝ) (e : Edge m) : ℝ :=
  if e ∈ cliqueEdges V then μ else 0

def conditionalMeasure {m : ℕ} (V : Finset (Fin m)) (μ : ℝ) : Measure (Observation m) :=
  Measure.pi (fun e : Edge m => gaussianReal (cliqueMean V μ e) 1)

def mixtureMeasure (m k : ℕ) (μ : ℝ) : Measure (Observation m) :=
  ENNReal.ofReal (((kVertexSets m k).card : ℝ)⁻¹) •
    ∑ V ∈ kVertexSets m k, conditionalMeasure V μ

def supportLikelihood {m : ℕ} (V : Finset (Fin m)) (μ : ℝ) (y : Observation m) : ℝ :=
  ∏ e : Edge m, if e ∈ cliqueEdges V then Real.exp (μ * y e - μ ^ 2 / 2) else 1

def shiftWeight (μ x : ℝ) : ℝ := Real.exp (μ * x - μ ^ 2 / 2)

def mixtureDensity (m k : ℕ) (μ : ℝ) (y : Observation m) : ℝ :=
  ((kVertexSets m k).card : ℝ)⁻¹ *
    ∑ V ∈ kVertexSets m k, supportLikelihood V μ y

lemma supportLikelihood_nonneg {m : ℕ} (V : Finset (Fin m)) (μ : ℝ) (y : Observation m) :
    0 ≤ supportLikelihood V μ y := by
  apply Finset.prod_nonneg
  intro e _
  split_ifs <;> positivity

lemma integrable_shiftWeight_gaussianReal_zero (μ : ℝ) :
    Integrable (fun x : ℝ => shiftWeight μ x) (gaussianReal 0 1) := by
  unfold shiftWeight
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) μ).const_mul
    (Real.exp (μ ^ 2 * (-1 / 2)))
  refine h.congr ?_
  filter_upwards with x
  rw [← Real.exp_add]
  congr 1
  ring

lemma integral_shiftWeight_gaussianReal_zero (μ : ℝ) :
    ∫ x : ℝ, shiftWeight μ x ∂(gaussianReal 0 1) = 1 := by
  unfold shiftWeight
  have hsplit : (fun x : ℝ => Real.exp (μ * x - μ ^ 2 / 2)) =
      fun x => Real.exp (-(μ ^ 2) / 2) * Real.exp (μ * x) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, integral_const_mul]
  have hmgf : ∫ x : ℝ, Real.exp (μ * x) ∂(gaussianReal 0 1) = Real.exp (μ ^ 2 / 2) := by
    simpa [mgf] using (mgf_gaussianReal (μ := 0) (v := 1) (p := gaussianReal 0 1)
      (X := fun x : ℝ => x) (hX := by simp) μ)
  rw [hmgf, ← Real.exp_add]
  have hzero : -(μ ^ 2) / 2 + μ ^ 2 / 2 = 0 := by ring
  rw [hzero, Real.exp_zero]

lemma integral_shiftWeight_sq_gaussianReal_zero (μ : ℝ) :
    ∫ x : ℝ, shiftWeight μ x * shiftWeight μ x ∂(gaussianReal 0 1) = Real.exp (μ ^ 2) := by
  have hsplit : (fun x : ℝ => shiftWeight μ x * shiftWeight μ x) =
      fun x => Real.exp (μ ^ 2) * shiftWeight (2 * μ) x := by
    funext x
    unfold shiftWeight
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hsplit, integral_const_mul, integral_shiftWeight_gaussianReal_zero]
  ring

lemma integrable_supportLikelihood_mul {m : ℕ} (V W : Finset (Fin m)) (μ : ℝ) :
    Integrable (fun y : Observation m => supportLikelihood V μ y * supportLikelihood W μ y)
      (nullMeasure m) := by
  classical
  let f : Edge m → ℝ → ℝ := fun e x =>
    (if e ∈ cliqueEdges V then shiftWeight μ x else 1) *
      (if e ∈ cliqueEdges W then shiftWeight μ x else 1)
  have hf : ∀ e, Integrable (f e) (gaussianReal 0 1) := by
    intro e
    by_cases hV : e ∈ cliqueEdges V <;> by_cases hW : e ∈ cliqueEdges W
    · simp only [f, hV, hW, if_true]
      have hsq : (fun x : ℝ => shiftWeight μ x * shiftWeight μ x) =
          fun x => Real.exp (μ ^ 2) * shiftWeight (2 * μ) x := by
        funext x
        unfold shiftWeight
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [hsq]
      exact (integrable_shiftWeight_gaussianReal_zero (2 * μ)).const_mul (Real.exp (μ ^ 2))
    · simp only [f, hV, hW, if_true, if_false, mul_one]
      exact integrable_shiftWeight_gaussianReal_zero μ
    · simp only [f, hV, hW, if_false, if_true, one_mul]
      exact integrable_shiftWeight_gaussianReal_zero μ
    · simp only [f, hV, hW, if_false, mul_one]
      exact integrable_const 1
  have hprod : Integrable (fun y : Edge m → ℝ => ∏ e, f e (y e)) (Measure.pi (fun _ => gaussianReal 0 1)) :=
    Integrable.fintype_prod hf
  refine hprod.congr ?_
  filter_upwards with y
  rw [supportLikelihood, supportLikelihood]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases hV : e ∈ cliqueEdges V <;> by_cases hW : e ∈ cliqueEdges W <;>
    simp [f, hV, hW, shiftWeight]

lemma integral_supportLikelihood_mul {m : ℕ} (V W : Finset (Fin m)) (μ : ℝ) :
    ∫ y : Observation m, supportLikelihood V μ y * supportLikelihood W μ y ∂(nullMeasure m)
      = Real.exp (μ ^ 2 * ((cliqueEdges V ∩ cliqueEdges W).card : ℝ)) := by
  classical
  let f : Edge m → ℝ → ℝ := fun e x =>
    (if e ∈ cliqueEdges V then shiftWeight μ x else 1) *
      (if e ∈ cliqueEdges W then shiftWeight μ x else 1)
  have hfun : (fun y : Observation m => supportLikelihood V μ y * supportLikelihood W μ y)
      = fun y => ∏ e, f e (y e) := by
    funext y
    rw [supportLikelihood, supportLikelihood, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    by_cases hV : e ∈ cliqueEdges V <;> by_cases hW : e ∈ cliqueEdges W <;>
      simp [f, hV, hW, shiftWeight]
  rw [hfun]
  change ∫ y : Edge m → ℝ, (∏ e : Edge m, f e (y e)) ∂
      (Measure.pi (fun _ : Edge m => gaussianReal 0 1)) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  simp_rw [f]
  have hcoord : ∀ e : Edge m,
      ∫ x : ℝ,
        (if e ∈ cliqueEdges V then shiftWeight μ x else 1) *
          (if e ∈ cliqueEdges W then shiftWeight μ x else 1) ∂(gaussianReal 0 1)
        = if e ∈ cliqueEdges V ∩ cliqueEdges W then Real.exp (μ ^ 2) else 1 := by
    intro e
    by_cases hV : e ∈ cliqueEdges V <;> by_cases hW : e ∈ cliqueEdges W
    · have hmem : e ∈ cliqueEdges V ∩ cliqueEdges W := Finset.mem_inter.mpr ⟨hV, hW⟩
      simp only [hV, hW, if_true]
      simpa [hmem] using integral_shiftWeight_sq_gaussianReal_zero μ
    · have hmem : e ∉ cliqueEdges V ∩ cliqueEdges W := by
        intro h; exact hW (Finset.mem_inter.mp h).2
      simp only [hV, hW, if_true, if_false, mul_one]
      rw [integral_shiftWeight_gaussianReal_zero μ, if_neg hmem]
    · have hmem : e ∉ cliqueEdges V ∩ cliqueEdges W := by
        intro h; exact hV (Finset.mem_inter.mp h).1
      simp only [hV, hW, if_false, if_true, one_mul]
      rw [integral_shiftWeight_gaussianReal_zero μ, if_neg hmem]
    · have hmem : e ∉ cliqueEdges V ∩ cliqueEdges W := by
        intro h; exact hV (Finset.mem_inter.mp h).1
      simp only [hV, hW, if_false, mul_one]
      simp [hmem]
  simp_rw [hcoord]
  change (∏ e : Edge m,
      if e ∈ cliqueEdges V ∩ cliqueEdges W then Real.exp (μ ^ 2) else 1)
    = Real.exp (μ ^ 2 * ((cliqueEdges V ∩ cliqueEdges W).card : ℝ))
  rw [Finset.prod_ite_mem Finset.univ (cliqueEdges V ∩ cliqueEdges W) (fun _ => Real.exp (μ ^ 2))]
  simp only [Finset.univ_inter]
  rw [Finset.prod_const, ← Real.exp_nat_mul]
  congr 1
  ring

lemma mixtureDensity_nonneg {m k : ℕ} (μ : ℝ) (y : Observation m) :
    0 ≤ mixtureDensity m k μ y := by
  unfold mixtureDensity
  apply mul_nonneg
  · positivity
  · exact Finset.sum_nonneg fun V _ => supportLikelihood_nonneg V μ y

lemma conditionalMeasure_eq_withDensity {m : ℕ} (V : Finset (Fin m)) (μ : ℝ) :
    conditionalMeasure V μ = (nullMeasure m).withDensity
      (fun y : Observation m => ENNReal.ofReal (supportLikelihood V μ y)) := by
  classical
  let f : Edge m → ℝ → ℝ≥0∞ := fun e x =>
    ENNReal.ofReal (if e ∈ cliqueEdges V then Real.exp (μ * x - μ ^ 2 / 2) else 1)
  have hf : ∀ e, Measurable (f e) := by
    intro e
    by_cases he : e ∈ cliqueEdges V
    · simp [f, he]
      fun_prop
    · simp [f, he]
  have hcoord : ∀ e, (gaussianReal 0 1).withDensity (f e) = gaussianReal (cliqueMean V μ e) 1 := by
    intro e
    by_cases he : e ∈ cliqueEdges V
    · have h := gaussianReal_shift_density μ
      simpa [f, cliqueMean, he] using h
    · simp [f, cliqueMean, he, withDensity_one]
  have hfin : ∀ e, ∫⁻ x, f e x ∂(gaussianReal 0 1) ≠ ∞ := by
    intro e
    have hmeasure : ((gaussianReal 0 1).withDensity (f e)) Set.univ =
        (gaussianReal (cliqueMean V μ e) 1) Set.univ :=
      congrArg (fun ν : Measure ℝ => ν Set.univ) (hcoord e)
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmeasure
    simp only [measure_univ] at hmeasure
    have h1 : ∫⁻ x, f e x ∂(gaussianReal 0 1) = 1 := by
      simpa using hmeasure
    rw [h1]
    simp
  have hpi := pi_withDensity_real (fun _ : Edge m => gaussianReal 0 1) f hf hfin
  change conditionalMeasure V μ = (nullMeasure m).withDensity (fun y => ENNReal.ofReal (supportLikelihood V μ y))
  calc
    conditionalMeasure V μ
        = Measure.pi (fun e => (gaussianReal 0 1).withDensity (f e)) := by
          rw [conditionalMeasure]
          congr 1
          funext e
          exact (hcoord e).symm
    _ = (nullMeasure m).withDensity (fun y : Observation m => ∏ e, f e (y e)) := by
          simpa [nullMeasure] using hpi
    _ = (nullMeasure m).withDensity
          (fun y : Observation m => ENNReal.ofReal (supportLikelihood V μ y)) := by
          congr 1
          funext y
          simp only [supportLikelihood]
          rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => by split_ifs <;> positivity)]

lemma withDensity_finset_sum_left {α β : Type*} [MeasurableSpace β]
    (μ : Measure β) (s : Finset α) (f : α → β → ℝ≥0∞)
    (hf : ∀ a ∈ s, Measurable (f a)) :
    μ.withDensity (fun y => ∑ a ∈ s, f a y) = ∑ a ∈ s, μ.withDensity (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [withDensity_zero]
  | insert a s ha ih =>
      have hsum_fun : (fun y => ∑ b ∈ insert a s, f b y)
          = (fun y => f a y + ∑ b ∈ s, f b y) := by
        funext y
        exact Finset.sum_insert ha
      rw [hsum_fun]
      change μ.withDensity ((f a) + fun y => ∑ b ∈ s, f b y) = _
      rw [withDensity_add_left (μ := μ) (hf a (Finset.mem_insert_self a s))]
      rw [ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]
      rw [Finset.sum_insert ha]

lemma mixtureMeasure_eq_withDensity {m k : ℕ} (μ : ℝ) :
    mixtureMeasure m k μ = (nullMeasure m).withDensity
      (fun y : Observation m => ENNReal.ofReal (mixtureDensity m k μ y)) := by
  classical
  let s := kVertexSets m k
  let g : Finset (Fin m) → Observation m → ℝ≥0∞ :=
    fun V y => ENNReal.ofReal (supportLikelihood V μ y)
  have hg : ∀ V ∈ s, Measurable (g V) := by
    intro V _
    dsimp [g]
    unfold supportLikelihood
    measurability
  have hsum : (∑ V ∈ s, conditionalMeasure V μ) =
      (nullMeasure m).withDensity (fun y => ∑ V ∈ s, g V y) := by
    rw [withDensity_finset_sum_left _ _ g hg]
    apply Finset.sum_congr rfl
    intro V _
    exact conditionalMeasure_eq_withDensity V μ
  have hmeas_sum : Measurable (fun y : Observation m => ∑ V ∈ s, g V y) := by
    measurability
  have hscale : ENNReal.ofReal ((s.card : ℝ)⁻¹) •
      (nullMeasure m).withDensity (fun y => ∑ V ∈ s, g V y)
      = (nullMeasure m).withDensity
          (fun y => ENNReal.ofReal ((s.card : ℝ)⁻¹) • (∑ V ∈ s, g V y)) := by
    rw [← withDensity_smul (μ := nullMeasure m) (r := ENNReal.ofReal ((s.card : ℝ)⁻¹)) hmeas_sum]
    rfl
  calc
    mixtureMeasure m k μ
        = ENNReal.ofReal ((s.card : ℝ)⁻¹) •
            (nullMeasure m).withDensity (fun y => ∑ V ∈ s, g V y) := by
          rw [mixtureMeasure, hsum]
    _ = (nullMeasure m).withDensity
          (fun y => ENNReal.ofReal ((s.card : ℝ)⁻¹) • (∑ V ∈ s, g V y)) := hscale
    _ = (nullMeasure m).withDensity
          (fun y : Observation m => ENNReal.ofReal (mixtureDensity m k μ y)) := by
          congr 1
          funext y
          unfold mixtureDensity g
          change ENNReal.ofReal (((kVertexSets m k).card : ℝ)⁻¹) *
              (∑ V ∈ kVertexSets m k, ENNReal.ofReal (supportLikelihood V μ y)) = _
          rw [← ENNReal.ofReal_sum_of_nonneg
            (fun V _ => supportLikelihood_nonneg V μ y)]
          rw [ENNReal.ofReal_mul (by positivity)]

/-! ## Polynomial-order asymptotics and testing notions -/

/-- Polynomial separation `a ≪ b`: eventually `a ≤ C m^{-c} b` for some `c, C > 0`. -/
def PolyLt (a b : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ m in atTop, a m ≤ C * (m : ℝ) ^ (-c) * b m

def PolyGt (a b : ℕ → ℝ) : Prop := PolyLt b a

def PositivePolyOrder (k : ℕ → ℕ) : Prop :=
  ∃ β : ℝ, 0 < β ∧ ∀ᶠ (m : ℕ) in atTop, (m : ℝ) ^ β ≤ (k m : ℝ)

/-- Fixed-size `k m`-clique sequence satisfying the inherent clique-size constraints. -/
def CliqueSequence (k : ℕ → ℕ) : Prop :=
  PositivePolyOrder k ∧ ∀ᶠ (m : ℕ) in atTop, 2 ≤ k m ∧ k m ≤ m

structure MeasurableTest (m : ℕ) where
  toFun : Observation m → Bool
  measurable_toFun : Measurable toFun

def indicatorTest {m : ℕ} (stat : Observation m → ℝ) (hstat : Measurable stat) (t : ℝ) :
    MeasurableTest m where
  toFun y := decide (t < stat y)
  measurable_toFun := by
    apply measurable_to_bool
    have hset : (fun y : Observation m => decide (t < stat y)) ⁻¹' {true} = {y | t < stat y} := by
      ext y
      simp
    rw [hset]
    exact measurableSet_lt measurable_const hstat

def risk (k : ℕ → ℕ) (μ : ℕ → ℝ) (m : ℕ) (Δ : MeasurableTest m) : ℝ :=
  (nullMeasure m).real {y | Δ.toFun y = true} +
    (mixtureMeasure m (k m) (μ m)).real {y | Δ.toFun y = false}

def StrongDetection (k : ℕ → ℕ) (μ : ℕ → ℝ) (Δ : ∀ m, MeasurableTest m) : Prop :=
  Tendsto (fun m => risk k μ m (Δ m)) atTop (nhds 0)

def IsStatThreshold (k : ℕ → ℕ) (μstar : ℕ → ℝ) : Prop :=
  (∀ μ : ℕ → ℝ, (∀ᶠ (m : ℕ) in atTop, 0 < μ m) → PolyGt μ μstar →
    ∃ Δ : ∀ m, MeasurableTest m, StrongDetection k μ Δ) ∧
  (∀ μ : ℕ → ℝ, (∀ᶠ (m : ℕ) in atTop, 0 < μ m) → PolyLt μ μstar →
    ¬ ∃ Δ : ∀ m, MeasurableTest m, StrongDetection k μ Δ)

lemma nullMeasure_isProbability (m : ℕ) : IsProbabilityMeasure (nullMeasure m) := by
  unfold nullMeasure
  infer_instance

lemma conditionalMeasure_isProbability {m : ℕ} (V : Finset (Fin m)) (μ : ℝ) :
    IsProbabilityMeasure (conditionalMeasure V μ) := by
  unfold conditionalMeasure
  infer_instance

lemma card_kVertexSets_pos {m k : ℕ} (hk : k ≤ m) : 0 < (kVertexSets m k).card := by
  rw [card_kVertexSets]
  exact Nat.choose_pos hk

lemma mem_cliqueEdges {m : ℕ} {V : Finset (Fin m)} {e : Edge m} :
    e ∈ cliqueEdges V ↔ e.1 ∈ V.offDiag.image Sym2.mk := by
  classical
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact x.2
  · intro he
    refine Finset.mem_image.mpr ⟨⟨e.1, he⟩, Finset.mem_attach _ _, ?_⟩
    ext
    rfl

lemma mk_mem_offDiag_image_iff {m : ℕ} {V : Finset (Fin m)} {a b : Fin m} :
    Sym2.mk (a, b) ∈ V.offDiag.image Sym2.mk ↔ a ∈ V ∧ b ∈ V ∧ a ≠ b := by
  classical
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨p, hp, hp_eq⟩
    rcases Sym2.mk_eq_mk_iff.mp hp_eq with hp1 | hp1
    · subst p
      simpa [Finset.mem_offDiag] using hp
    · subst p
      simpa [Finset.mem_offDiag, and_assoc, and_left_comm, and_comm, ne_comm] using hp
  · rintro ⟨ha, hb, hab⟩
    exact Finset.mem_image.mpr ⟨(a, b), by simp [Finset.mem_offDiag, ha, hb, hab], rfl⟩

lemma cliqueEdges_inter {m : ℕ} (V W : Finset (Fin m)) :
    cliqueEdges (V ∩ W) = cliqueEdges V ∩ cliqueEdges W := by
  classical
  ext e
  rcases e with ⟨z, hz⟩
  revert hz
  induction z using Sym2.ind with
  | _ a b =>
      intro hz
      rw [Finset.mem_inter]
      simp only [mem_cliqueEdges]
      rw [mk_mem_offDiag_image_iff, mk_mem_offDiag_image_iff, mk_mem_offDiag_image_iff]
      simp only [Finset.mem_inter]
      tauto


def cliqueOverlapAverage (m k : ℕ) (g : ℕ → ℝ) : ℝ :=
  ((kVertexSets m k).card : ℝ)⁻¹ ^ 2 *
    ∑ V ∈ kVertexSets m k, ∑ W ∈ kVertexSets m k, g (V ∩ W).card

lemma card_cliqueEdges_inter_cliqueOverlap {m : ℕ} (V W : Finset (Fin m)) :
    (cliqueEdges V ∩ cliqueEdges W).card = (V ∩ W).card.choose 2 := by
  rw [← cliqueEdges_inter, card_cliqueEdges]

lemma integral_mixtureDensity_sq {m k : ℕ} (hkm : k ≤ m) (μ : ℝ) :
    ∫ y : Observation m, (mixtureDensity m k μ y) ^ 2 ∂(nullMeasure m)
      = cliqueOverlapAverage m k (fun h => Real.exp (μ ^ 2 * ((Nat.choose h 2 : ℕ) : ℝ))) := by
  classical
  let s := kVertexSets m k
  let N : ℝ := (s.card : ℝ)
  have hN : 0 < N := by
    dsimp [N, s]
    exact_mod_cast card_kVertexSets_pos hkm
  have hpoint : ∀ y : Observation m,
      (mixtureDensity m k μ y) ^ 2 =
        (N⁻¹ * N⁻¹) * ∑ V ∈ s, ∑ W ∈ s,
          supportLikelihood V μ y * supportLikelihood W μ y := by
    intro y
    unfold mixtureDensity
    change ((N⁻¹) * ∑ V ∈ s, supportLikelihood V μ y) ^ 2 = _
    rw [mul_pow]
    have hsq : (∑ V ∈ s, supportLikelihood V μ y) ^ 2 =
        ∑ V ∈ s, ∑ W ∈ s, supportLikelihood V μ y * supportLikelihood W μ y := by
      rw [sq, Finset.sum_mul_sum]
    rw [hsq]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  have hint_inner : ∀ V ∈ s, Integrable
      (fun y : Observation m => ∑ W ∈ s, supportLikelihood V μ y * supportLikelihood W μ y)
      (nullMeasure m) := by
    intro V _
    exact integrable_finset_sum s (fun W _ => integrable_supportLikelihood_mul V W μ)
  have hint_outer : Integrable
      (fun y : Observation m => ∑ V ∈ s, ∑ W ∈ s,
        supportLikelihood V μ y * supportLikelihood W μ y) (nullMeasure m) :=
    integrable_finset_sum s hint_inner
  have hsum : (∫ y : Observation m, ∑ V ∈ s, ∑ W ∈ s,
      supportLikelihood V μ y * supportLikelihood W μ y ∂(nullMeasure m)) =
      ∑ V ∈ s, ∑ W ∈ s, Real.exp (μ ^ 2 * ((Nat.choose (V ∩ W).card 2 : ℕ) : ℝ)) := by
    rw [integral_finset_sum s hint_inner]
    apply Finset.sum_congr rfl
    intro V hV
    rw [integral_finset_sum s (fun W _ => integrable_supportLikelihood_mul V W μ)]
    apply Finset.sum_congr rfl
    intro W hW
    rw [integral_supportLikelihood_mul V W μ]
    rw [card_cliqueEdges_inter_cliqueOverlap]
  rw [hsum]
  unfold cliqueOverlapAverage
  change N⁻¹ * N⁻¹ * (∑ V ∈ s, ∑ W ∈ s,
      Real.exp (μ ^ 2 * ((Nat.choose (V ∩ W).card 2 : ℕ) : ℝ))) =
    ((s.card : ℝ)⁻¹) ^ 2 * ∑ V ∈ s, ∑ W ∈ s,
      Real.exp (μ ^ 2 * ((Nat.choose (V ∩ W).card 2 : ℕ) : ℝ))
  dsimp [N]
  rw [sq]
  ring

lemma mixtureMeasure_isProbability {m k : ℕ} (hkm : k ≤ m) (μ : ℝ) :
    IsProbabilityMeasure (mixtureMeasure m k μ) := by
  classical
  apply isProbabilityMeasure_iff.mpr
  haveI : ∀ V : Finset (Fin m), IsProbabilityMeasure (conditionalMeasure V μ) :=
    fun V => conditionalMeasure_isProbability V μ
  let s := kVertexSets m k
  unfold mixtureMeasure
  change (ENNReal.ofReal ((s.card : ℝ)⁻¹) • (∑ V ∈ s, conditionalMeasure V μ)) Set.univ = 1
  rw [Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply]
  have hsum : (∑ V ∈ s, (conditionalMeasure V μ) Set.univ) = (s.card : ℝ≥0∞) := by
    simp [measure_univ]
  rw [hsum]
  change ENNReal.ofReal ((s.card : ℝ)⁻¹) * (s.card : ℝ≥0∞) = 1
  have hsR : 0 < (s.card : ℝ) := by exact_mod_cast card_kVertexSets_pos hkm
  rw [ENNReal.ofReal_inv_of_pos hsR, ENNReal.ofReal_natCast]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (card_kVertexSets_pos hkm).ne') ENNReal.coe_ne_top

lemma integrable_supportLikelihood {m : ℕ} (V : Finset (Fin m)) (μ : ℝ) :
    Integrable (supportLikelihood V μ) (nullMeasure m) := by
  classical
  let f : Edge m → ℝ → ℝ := fun e x =>
    if e ∈ cliqueEdges V then shiftWeight μ x else 1
  have hf : ∀ e, Integrable (f e) (gaussianReal 0 1) := by
    intro e
    by_cases he : e ∈ cliqueEdges V
    · simp only [f, he, if_true]
      exact integrable_shiftWeight_gaussianReal_zero μ
    · simp only [f, he, if_false]
      exact integrable_const 1
  have hprod : Integrable (fun y : Edge m → ℝ => ∏ e, f e (y e))
      (Measure.pi (fun _ : Edge m => gaussianReal 0 1)) :=
    Integrable.fintype_prod hf
  refine hprod.congr ?_
  filter_upwards with y
  unfold supportLikelihood
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : e ∈ cliqueEdges V <;> simp [f, he, shiftWeight]

lemma mixtureDensity_eq_scaled_sum {m k : ℕ} (μ : ℝ) (y : Observation m) :
    mixtureDensity m k μ y =
      ((kVertexSets m k).card : ℝ)⁻¹ *
        ∑ V ∈ kVertexSets m k, supportLikelihood V μ y := rfl

lemma integrable_mixtureDensity {m k : ℕ} (μ : ℝ) :
    Integrable (mixtureDensity m k μ) (nullMeasure m) := by
  classical
  unfold mixtureDensity
  exact (integrable_finset_sum (kVertexSets m k) (fun V _ => integrable_supportLikelihood V μ)).const_mul _

lemma integrable_mixtureDensity_sq {m k : ℕ} (hkm : k ≤ m) (μ : ℝ) :
    Integrable (fun y : Observation m => (mixtureDensity m k μ y) ^ 2) (nullMeasure m) := by
  classical
  let s := kVertexSets m k
  let N : ℝ := (s.card : ℝ)
  have hpoint : ∀ y : Observation m,
      (mixtureDensity m k μ y) ^ 2 =
        (N⁻¹ * N⁻¹) * ∑ V ∈ s, ∑ W ∈ s,
          supportLikelihood V μ y * supportLikelihood W μ y := by
    intro y
    unfold mixtureDensity
    change ((N⁻¹) * ∑ V ∈ s, supportLikelihood V μ y) ^ 2 = _
    rw [mul_pow]
    have hsq : (∑ V ∈ s, supportLikelihood V μ y) ^ 2 =
        ∑ V ∈ s, ∑ W ∈ s, supportLikelihood V μ y * supportLikelihood W μ y := by
      rw [sq, Finset.sum_mul_sum]
    rw [hsq]
    ring
  have hint_inner : ∀ V ∈ s, Integrable
      (fun y : Observation m => ∑ W ∈ s, supportLikelihood V μ y * supportLikelihood W μ y)
      (nullMeasure m) := by
    intro V _
    exact integrable_finset_sum s (fun W _ => integrable_supportLikelihood_mul V W μ)
  have hint_outer : Integrable
      (fun y : Observation m => ∑ V ∈ s, ∑ W ∈ s,
        supportLikelihood V μ y * supportLikelihood W μ y) (nullMeasure m) :=
    integrable_finset_sum s hint_inner
  have hscaled : Integrable
      (fun y : Observation m => (N⁻¹ * N⁻¹) * ∑ V ∈ s, ∑ W ∈ s,
        supportLikelihood V μ y * supportLikelihood W μ y) (nullMeasure m) :=
    hint_outer.const_mul (N⁻¹ * N⁻¹)
  refine hscaled.congr ?_
  filter_upwards with y
  exact (hpoint y).symm

lemma mixtureMeasure_real_eq_setIntegral {m k : ℕ} (μ : ℝ)
    (s : Set (Observation m)) (hs : MeasurableSet s) :
    (mixtureMeasure m k μ).real s =
      ∫ y in s, mixtureDensity m k μ y ∂(nullMeasure m) := by
  have hmeasL : Measurable (fun y : Observation m => mixtureDensity m k μ y) := by
    unfold mixtureDensity supportLikelihood
    measurability
  calc
    (mixtureMeasure m k μ).real s
        = ∫ y in s, (1 : ℝ) ∂(mixtureMeasure m k μ) := by
          rw [setIntegral_const]
          simp
    _ = ∫ y in s, (1 : ℝ) ∂((nullMeasure m).withDensity
          (fun y : Observation m => ENNReal.ofReal (mixtureDensity m k μ y))) := by
          rw [mixtureMeasure_eq_withDensity]
    _ = ∫ y in s, (ENNReal.ofReal (mixtureDensity m k μ y)).toReal • (1 : ℝ)
          ∂(nullMeasure m) := by
          exact setIntegral_withDensity_eq_setIntegral_toReal_smul
            hmeasL.ennreal_ofReal
            (by filter_upwards with y; exact ENNReal.ofReal_lt_top)
            (fun _ => (1 : ℝ)) hs
    _ = ∫ y in s, mixtureDensity m k μ y ∂(nullMeasure m) := by
          apply setIntegral_congr_fun hs
          intro y _
          change (ENNReal.ofReal (mixtureDensity m k μ y)).toReal • (1 : ℝ) =
            mixtureDensity m k μ y
          rw [ENNReal.toReal_ofReal (mixtureDensity_nonneg (m := m) (k := k) μ y)]
          simp

lemma integral_mixtureDensity_eq_one {m k : ℕ} (hkm : k ≤ m) (μ : ℝ) :
    ∫ y : Observation m, mixtureDensity m k μ y ∂(nullMeasure m) = 1 := by
  haveI : IsProbabilityMeasure (mixtureMeasure m k μ) := mixtureMeasure_isProbability hkm μ
  have h := mixtureMeasure_real_eq_setIntegral (m := m) (k := k) μ Set.univ MeasurableSet.univ
  rw [measureReal_def, measure_univ, ENNReal.toReal_one, setIntegral_univ] at h
  exact h.symm

lemma secondMoment_risk_lower_bound {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q]
    (L : α → ℝ) (hL0 : ∀ x, 0 ≤ L x)
    (hLint : Integrable L Q) (hLmean : ∫ x, L x ∂Q = 1)
    (hL2int : Integrable (fun x => (L x) ^ 2) Q)
    {C : ℝ} (hC : 1 < C) (hL2 : ∫ x, (L x) ^ 2 ∂Q ≤ C)
    {A : Set α} (hA : MeasurableSet A) :
    (if C ≤ 2 then 1 - C / 4 else C⁻¹) ≤ Q.real A + ∫ x in Aᶜ, L x ∂Q := by
  classical
  let m : α → ℝ := fun x => min 1 (L x)
  have hm0 : ∀ x, 0 ≤ m x := fun x => le_min zero_le_one (hL0 x)
  have hm1 : ∀ x, m x ≤ 1 := fun x => min_le_left _ _
  have hmL : ∀ x, m x ≤ L x := fun x => min_le_right _ _
  have hae_m : AEStronglyMeasurable m Q := by
    simpa [m, Function.comp_def] using
      (continuous_const.min continuous_id).comp_aestronglyMeasurable hLint.aestronglyMeasurable
  have hm_int : Integrable m Q := by
    refine (integrable_const (1 : ℝ)).mono' hae_m ?_
    filter_upwards with x
    simpa [Real.norm_eq_abs, abs_of_nonneg (hm0 x)] using hm1 x
  have hconst_int : Integrable (fun _ : α => (1 : ℝ)) Q := integrable_const _
  have h_one_real : Q.real A = ∫ x in A, (1 : ℝ) ∂Q := by
    rw [setIntegral_const]
    simp
  have h_restrict_A : ∫ x in A, m x ∂Q ≤ Q.real A := by
    rw [h_one_real]
    exact setIntegral_mono_on (μ := Q) (f := m) (g := fun _ => (1 : ℝ)) (s := A)
      hm_int.integrableOn hconst_int.integrableOn hA (fun x _ => hm1 x)
  have h_restrict_compl : ∫ x in Aᶜ, m x ∂Q ≤ ∫ x in Aᶜ, L x ∂Q := by
    exact setIntegral_mono_on (μ := Q) (f := m) (g := L) (s := Aᶜ)
      hm_int.integrableOn hLint.integrableOn hA.compl (fun x _ => hmL x)
  have hrisk_ge_min : ∫ x, m x ∂Q ≤ Q.real A + ∫ x in Aᶜ, L x ∂Q := by
    calc
      ∫ x, m x ∂Q
          = ∫ x in A, m x ∂Q + ∫ x in Aᶜ, m x ∂Q := by
              exact (integral_add_compl hA hm_int).symm
      _ ≤ Q.real A + ∫ x in Aᶜ, L x ∂Q := add_le_add h_restrict_A h_restrict_compl
  let a : ℝ := if C ≤ 2 then 1 else 2 / C
  have ha0 : 0 ≤ a := by
    dsimp [a]
    split_ifs <;> positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    split_ifs with h
    · exact le_rfl
    · have h2 : 2 < C := lt_of_not_ge h
      have hC0 : 0 < C := by linarith
      rw [div_le_one hC0]
      linarith
  have hminor : ∀ x, 0 ≤ x → a * x - (a ^ 2 / 4) * x ^ 2 ≤ min 1 x := by
    intro x hx
    by_cases hx1 : x ≤ 1
    · have hmin : min 1 x = x := min_eq_right hx1
      rw [hmin]
      have hcoef : 0 ≤ 1 - a + a ^ 2 * x / 4 := by
        have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
        have hsq : 0 ≤ a ^ 2 * x / 4 := by positivity
        linarith
      nlinarith [mul_nonneg hx hcoef]
    · have hx1' : 1 ≤ x := le_of_not_ge hx1
      have hmin : min 1 x = 1 := min_eq_left hx1'
      rw [hmin]
      have hsq : 0 ≤ (1 - a * x / 2) ^ 2 := sq_nonneg _
      nlinarith
  have hlin_int : Integrable (fun x => a * L x - (a ^ 2 / 4) * (L x) ^ 2) Q := by
    exact (hLint.const_mul a).sub (hL2int.const_mul (a ^ 2 / 4))
  have hminor_int : ∫ x, (a * L x - (a ^ 2 / 4) * (L x) ^ 2) ∂Q ≤ ∫ x, m x ∂Q :=
    integral_mono hlin_int hm_int (fun x => hminor (L x) (hL0 x))
  have hint_lin : ∫ x, (a * L x - (a ^ 2 / 4) * (L x) ^ 2) ∂Q =
      a - (a ^ 2 / 4) * (∫ x, (L x) ^ 2 ∂Q) := by
    rw [integral_sub (hLint.const_mul a) (hL2int.const_mul (a ^ 2 / 4)),
      integral_const_mul, integral_const_mul, hLmean, mul_one]
  have hbound : a - (a ^ 2 / 4) * C ≤ ∫ x, m x ∂Q := by
    rw [hint_lin] at hminor_int
    have ha2 : 0 ≤ a ^ 2 / 4 := by positivity
    have hmul : (a ^ 2 / 4) * (∫ x, (L x) ^ 2 ∂Q) ≤ (a ^ 2 / 4) * C :=
      mul_le_mul_of_nonneg_left hL2 ha2
    linarith
  have hfinal : (if C ≤ 2 then 1 - C / 4 else C⁻¹) ≤ a - (a ^ 2 / 4) * C := by
    dsimp [a]
    split_ifs with hC2
    · ring_nf
      rfl
    · have hC2' : C ≠ 0 := by linarith
      field_simp [hC2']
      ring_nf
      rfl
  exact hfinal.trans (hbound.trans hrisk_ge_min)

lemma no_strong_detection_of_second_moment {k : ℕ → ℕ} {μ : ℕ → ℝ}
    (hkm : ∀ᶠ m in atTop, k m ≤ m)
    {C : ℝ} (hC : 1 < C)
    (hsecond : ∀ᶠ m in atTop,
      ∫ y : Observation m, (mixtureDensity m (k m) (μ m) y) ^ 2 ∂(nullMeasure m) ≤ C) :
    ¬ ∃ Δ : ∀ m, MeasurableTest m, StrongDetection k μ Δ := by
  rintro ⟨Δ, hΔ⟩
  have hbound_eventually : ∀ᶠ m in atTop,
      (if C ≤ 2 then 1 - C / 4 else C⁻¹) ≤ risk k μ m (Δ m) := by
    filter_upwards [hkm, hsecond] with m hkm_m hsecond_m
    haveI : IsProbabilityMeasure (nullMeasure m) := nullMeasure_isProbability m
    have hset_true : MeasurableSet {y : Observation m | (Δ m).toFun y = true} :=
      (Δ m).measurable_toFun (measurableSet_singleton true)
    have hset_false : MeasurableSet {y : Observation m | (Δ m).toFun y = false} :=
      (Δ m).measurable_toFun (measurableSet_singleton false)
    have hfalse_eq : {y : Observation m | (Δ m).toFun y = false} =
        ({y : Observation m | (Δ m).toFun y = true})ᶜ := by
      ext y
      cases (Δ m).toFun y <;> simp
    have hmean := integral_mixtureDensity_eq_one hkm_m (μ m)
    have hL0 : ∀ y : Observation m, 0 ≤ mixtureDensity m (k m) (μ m) y :=
      mixtureDensity_nonneg (m := m) (k := k m) (μ m)
    have hLint := integrable_mixtureDensity (m := m) (k := k m) (μ m)
    have hL2int := integrable_mixtureDensity_sq (m := m) (k := k m) hkm_m (μ m)
    have hbound := secondMoment_risk_lower_bound (nullMeasure m) _ hL0 hLint hmean
      hL2int hC hsecond_m hset_true
    have hmix_false :
        (mixtureMeasure m (k m) (μ m)).real {y : Observation m | (Δ m).toFun y = false} =
          ∫ y in ({y : Observation m | (Δ m).toFun y = true})ᶜ,
            mixtureDensity m (k m) (μ m) y ∂(nullMeasure m) := by
      rw [mixtureMeasure_real_eq_setIntegral (μ m)
        {y : Observation m | (Δ m).toFun y = false} hset_false, hfalse_eq]
    unfold risk
    rw [hmix_false]
    exact hbound
  have hpos : 0 < (if C ≤ 2 then 1 - C / 4 else C⁻¹) := by
    split_ifs with hC2
    · linarith
    · positivity
  let δ : ℝ := if C ≤ 2 then 1 - C / 4 else C⁻¹
  have hev : ∀ᶠ m in atTop, dist (risk k μ m (Δ m)) 0 < δ :=
    hΔ.eventually (Metric.ball_mem_nhds 0 hpos)
  have hcontra := (hev.and hbound_eventually).exists
  rcases hcontra with ⟨m, hm_ball, hm_ge⟩
  have hm_lt : risk k μ m (Δ m) < δ := by
    have hball : |risk k μ m (Δ m)| < δ := by
      simpa [Real.dist_eq] using hm_ball
    exact (abs_lt.mp hball).2
  linarith

/-! ## Overlap distributions and the statistical lower bound -/

def vertexOverlapAverage (m k : ℕ) (g : ℕ → ℝ) : ℝ :=
  ((kVertexSets m k).card : ℝ)⁻¹ ^ 2 *
    ∑ V ∈ kVertexSets m k, ∑ W ∈ kVertexSets m k, g (V ∩ W).card

def binomExpect (k : ℕ) (q : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    (Nat.choose k i : ℝ) * q ^ i * (1 - q) ^ (k - i) * f i

lemma cliqueOverlapAverage_eq_vertexOverlapAverage (m k : ℕ) (g : ℕ → ℝ) :
    cliqueOverlapAverage m k g = vertexOverlapAverage m k g := by
  rfl

lemma overlapKernel_mem_clique (μ : ℝ) :
    (fun h : ℕ => Real.exp (μ ^ 2 * (Nat.choose h 2 : ℝ))) =
      (fun h : ℕ => Real.exp (μ ^ 2 * ((h : ℝ) * ((h : ℝ) - 1) / 2))) := by
  funext h
  rw [Nat.cast_choose_two ℝ]

lemma convexOn_exp_overlapKernel (μ : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (μ ^ 2 * (x * (x - 1) / 2))) := by
  have hquad : ConvexOn ℝ Set.univ (fun x : ℝ => μ ^ 2 * (x * (x - 1) / 2)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    have hdiff : a * (μ ^ 2 * (x * (x - 1) / 2)) + b * (μ ^ 2 * (y * (y - 1) / 2)) -
        μ ^ 2 * ((a * x + b * y) * (a * x + b * y - 1) / 2) =
        (μ ^ 2 / 2) * (a * b * (x - y) ^ 2) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    have hnonneg : 0 ≤ (μ ^ 2 / 2) * (a * b * (x - y) ^ 2) := by
      positivity
    linarith
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hq : μ ^ 2 * ((a * x + b * y) * (a * x + b * y - 1) / 2) ≤
      a * (μ ^ 2 * (x * (x - 1) / 2)) + b * (μ ^ 2 * (y * (y - 1) / 2)) := by
    simpa only [smul_eq_mul] using hquad.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hexp : Real.exp (μ ^ 2 * ((a * x + b * y) * (a * x + b * y - 1) / 2)) ≤
      Real.exp (a * (μ ^ 2 * (x * (x - 1) / 2)) +
        b * (μ ^ 2 * (y * (y - 1) / 2))) := Real.exp_le_exp.mpr hq
  have hconv := convexOn_exp.2 (Set.mem_univ (μ ^ 2 * (x * (x - 1) / 2)))
    (Set.mem_univ (μ ^ 2 * (y * (y - 1) / 2))) ha hb hab
  simpa only [smul_eq_mul] using hexp.trans hconv

/-- Hoeffding's convex-ordering comparison between sampling without replacement
(the overlap of two uniform `k`-subsets) and sampling with replacement
(`Bin(k, k/m)`), in the form cited in Appendix B.3. -/
axiom hoeffding_vertexOverlap_le_binomial
    (m k : ℕ) (hkm : k ≤ m) (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) :
    vertexOverlapAverage m k (fun h : ℕ => Φ (h : ℝ)) ≤
      binomExpect k ((k : ℝ) / (m : ℝ)) (fun h : ℕ => Φ (h : ℝ))

/-- Finner's inequality (Lemma 6, Finner 1992) specialized to the Bernoulli pair
interaction appearing in Appendix B.3, after evaluating the Bernoulli pair MGF. -/
axiom finner_binomial_pair_bound
    (k : ℕ) (hk : 2 ≤ k) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : ℝ) :
    binomExpect k q
        (fun B : ℕ => Real.exp (a * ((B : ℝ) * ((B : ℝ) - 1) / 2))) ≤
      (1 + q ^ 2 * (Real.exp (a * ((k : ℝ) - 1)) - 1)) ^ ((k : ℝ) / 2)

lemma integral_mixtureDensity_sq_eq_vertexOverlapAverage {m k : ℕ} (hkm : k ≤ m) (μ : ℝ) :
    ∫ y : Observation m, (mixtureDensity m k μ y) ^ 2 ∂(nullMeasure m) =
      vertexOverlapAverage m k
        (fun h : ℕ => Real.exp (μ ^ 2 * ((h : ℝ) * ((h : ℝ) - 1) / 2))) := by
  rw [integral_mixtureDensity_sq hkm μ]
  rw [cliqueOverlapAverage_eq_vertexOverlapAverage]
  congr 1
  funext h
  rw [Nat.cast_choose_two ℝ]

lemma integral_mixtureDensity_sq_le_exp {m k : ℕ} (hm : 0 < m) (hkm : k ≤ m) (hk2 : 2 ≤ k)
    (μ : ℝ) :
    ∫ y : Observation m, (mixtureDensity m k μ y) ^ 2 ∂(nullMeasure m) ≤
      Real.exp (((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
        (Real.exp (μ ^ 2 * (k : ℝ)) - 1)) := by
  have hq0 : 0 ≤ (k : ℝ) / (m : ℝ) := by positivity
  have hq1 : (k : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hkm
  have hkernel := integral_mixtureDensity_sq_eq_vertexOverlapAverage hkm μ
  calc
    ∫ y : Observation m, (mixtureDensity m k μ y) ^ 2 ∂(nullMeasure m)
        = vertexOverlapAverage m k
            (fun x : ℕ => Real.exp (μ ^ 2 * ((x : ℝ) * ((x : ℝ) - 1) / 2))) := by
          simpa [Function.comp_def] using hkernel
    _ ≤ binomExpect k ((k : ℝ) / (m : ℝ))
          (fun x : ℕ => Real.exp (μ ^ 2 * ((x : ℝ) * ((x : ℝ) - 1) / 2))) :=
          hoeffding_vertexOverlap_le_binomial m k hkm _ (convexOn_exp_overlapKernel μ)
    _ = binomExpect k ((k : ℝ) / (m : ℝ))
          (fun B : ℕ => Real.exp (μ ^ 2 * ((B : ℝ) * ((B : ℝ) - 1) / 2))) := by
          rfl
    _ ≤ (1 + ((k : ℝ) / (m : ℝ)) ^ 2 *
          (Real.exp (μ ^ 2 * ((k : ℝ) - 1)) - 1)) ^ ((k : ℝ) / 2) :=
          finner_binomial_pair_bound k hk2 hq0 hq1 (μ ^ 2)
    _ ≤ (1 + ((k : ℝ) / (m : ℝ)) ^ 2 *
          (Real.exp (μ ^ 2 * (k : ℝ)) - 1)) ^ ((k : ℝ) / 2) := by
          refine Real.rpow_le_rpow ?_ ?_ (by positivity)
          · have hdiff : 0 ≤ Real.exp (μ ^ 2 * ((k : ℝ) - 1)) - 1 := by
              have h : Real.exp (0 : ℝ) ≤ Real.exp (μ ^ 2 * ((k : ℝ) - 1)) := by
                apply Real.exp_le_exp.mpr
                have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
                  have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                  linarith
                positivity
              simpa using sub_nonneg.mpr h
            have hq2 : 0 ≤ ((k : ℝ) / (m : ℝ)) ^ 2 := sq_nonneg _
            nlinarith
          · have hkreal : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
            have hexpmono : Real.exp (μ ^ 2 * ((k : ℝ) - 1)) ≤
                Real.exp (μ ^ 2 * (k : ℝ)) := by
              apply Real.exp_le_exp.mpr
              nlinarith [sq_nonneg μ]
            have hq2 : 0 ≤ ((k : ℝ) / (m : ℝ)) ^ 2 := sq_nonneg _
            nlinarith
    _ ≤ (Real.exp (((k : ℝ) / (m : ℝ)) ^ 2 *
          (Real.exp (μ ^ 2 * (k : ℝ)) - 1))) ^ ((k : ℝ) / 2) := by
          refine Real.rpow_le_rpow ?_ ?_ (by positivity)
          · have hdiff : 0 ≤ Real.exp (μ ^ 2 * (k : ℝ)) - 1 := by
              have h : Real.exp (0 : ℝ) ≤ Real.exp (μ ^ 2 * (k : ℝ)) := by
                apply Real.exp_le_exp.mpr
                positivity
              simpa using sub_nonneg.mpr h
            have hq2 : 0 ≤ ((k : ℝ) / (m : ℝ)) ^ 2 := sq_nonneg _
            nlinarith
          · have hpos : 0 ≤ ((k : ℝ) / (m : ℝ)) ^ 2 *
                (Real.exp (μ ^ 2 * (k : ℝ)) - 1) := by
              have : 0 ≤ Real.exp (μ ^ 2 * (k : ℝ)) - 1 := by
                have h : Real.exp 0 ≤ Real.exp (μ ^ 2 * (k : ℝ)) :=
                  Real.exp_le_exp.mpr (by positivity)
                simpa using sub_nonneg.mpr h
              positivity
            have h := Real.add_one_le_exp (((k : ℝ) / (m : ℝ)) ^ 2 *
              (Real.exp (μ ^ 2 * (k : ℝ)) - 1))
            linarith
    _ = Real.exp (((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
          (Real.exp (μ ^ 2 * (k : ℝ)) - 1)) := by
          have hbase : Real.exp (((k : ℝ) / (m : ℝ)) ^ 2 *
              (Real.exp (μ ^ 2 * (k : ℝ)) - 1)) ≠ 0 := (Real.exp_pos _).ne'
          rw [Real.rpow_def_of_pos (Real.exp_pos _)]
          rw [Real.log_exp]
          congr 1
          field_simp [show (m : ℝ) ≠ 0 by positivity]

lemma exp_sub_one_le_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have h' := mul_le_mul_of_nonneg_left h hpos.le
  have hleft : (1 - x) * Real.exp x = Real.exp x - x * Real.exp x := by ring
  have hright : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith

lemma lemma3_statistical_bound_i {m k : ℕ} {δ μ : ℝ}
    (hm : 2 ≤ m) (hkm : k ≤ m) (hk2 : 2 ≤ k)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 ≤ μ)
    (hreg : (k : ℝ) ^ 3 / (m : ℝ) ^ 2 ≤ (m : ℝ) ^ (-δ))
    (hμ : μ ≤ Real.sqrt (δ * (k : ℝ)⁻¹ * Real.log (m : ℝ))) :
    ∫ y : Observation m, (mixtureDensity m k μ y) ^ 2 ∂(nullMeasure m) ≤
      Real.exp (1 / 2) := by
  have hm0 : 0 < m := by omega
  have hmpos : 0 < (m : ℝ) := by positivity
  have hkpos : 0 < (k : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ m by omega)
  have hrad_nonneg : 0 ≤ δ * (k : ℝ)⁻¹ * Real.log (m : ℝ) := by positivity
  have hμ_sq : μ ^ 2 ≤ δ * (k : ℝ)⁻¹ * Real.log (m : ℝ) := by
    have hsq := pow_le_pow_left₀ hμ0 hμ 2
    simpa [Real.sq_sqrt hrad_nonneg] using hsq
  have hμ2k : μ ^ 2 * (k : ℝ) ≤ δ * Real.log (m : ℝ) := by
    calc
      μ ^ 2 * (k : ℝ) ≤ (δ * (k : ℝ)⁻¹ * Real.log (m : ℝ)) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hμ_sq hkpos.le
      _ = δ * Real.log (m : ℝ) := by
        field_simp [ne_of_gt hkpos]
  have hmδ_eq : (m : ℝ) ^ δ = Real.exp (δ * Real.log (m : ℝ)) := by
    rw [Real.rpow_def_of_pos hmpos δ]
    congr 1
    ring
  have hexp_le : Real.exp (μ ^ 2 * (k : ℝ)) ≤ (m : ℝ) ^ δ := by
    rw [hmδ_eq]
    exact Real.exp_le_exp.mpr hμ2k
  have hdiff : Real.exp (μ ^ 2 * (k : ℝ)) - 1 ≤ (m : ℝ) ^ δ - 1 :=
    sub_le_sub_right hexp_le 1
  have hdiff_nonneg : 0 ≤ Real.exp (μ ^ 2 * (k : ℝ)) - 1 := by
    have h1 : Real.exp (0 : ℝ) ≤ Real.exp (μ ^ 2 * (k : ℝ)) := Real.exp_le_exp.mpr (by positivity)
    simpa using sub_nonneg.mpr h1
  have hreg_half : (k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) ≤ (m : ℝ) ^ (-δ) / 2 := by
    have hpos2 : (0 : ℝ) < 2 * (m : ℝ) ^ 2 := by positivity
    have := hreg
    field_simp at this ⊢
    nlinarith
  have hexp_bound : ((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
        (Real.exp (μ ^ 2 * (k : ℝ)) - 1) ≤ 1 / 2 := by
    have hstep : ((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
        (Real.exp (μ ^ 2 * (k : ℝ)) - 1) ≤
        ((m : ℝ) ^ (-δ) / 2) * ((m : ℝ) ^ δ - 1) := by
      exact mul_le_mul hreg_half hdiff hdiff_nonneg (by positivity)
    have hprod : (m : ℝ) ^ δ * (m : ℝ) ^ (-δ) = 1 := by
      rw [← Real.rpow_add hmpos, add_neg_cancel, Real.rpow_zero]
    have hsimpl : ((m : ℝ) ^ (-δ) / 2) * ((m : ℝ) ^ δ - 1) = (1 - (m : ℝ) ^ (-δ)) / 2 := by
      have hprod' : (m : ℝ) ^ (-δ) * (m : ℝ) ^ δ = 1 := by
        rw [mul_comm, hprod]
      calc
        ((m : ℝ) ^ (-δ) / 2) * ((m : ℝ) ^ δ - 1)
            = ((m : ℝ) ^ (-δ) * (m : ℝ) ^ δ) / 2 - (m : ℝ) ^ (-δ) / 2 := by ring
        _ = (1 - (m : ℝ) ^ (-δ)) / 2 := by rw [hprod']; ring
    have hstep' := hstep
    rw [hsimpl] at hstep'
    have hpowpos : 0 ≤ (m : ℝ) ^ (-δ) := Real.rpow_nonneg hmpos.le _
    have hle : (1 - (m : ℝ) ^ (-δ)) / 2 ≤ 1 / 2 := by linarith
    exact hstep'.trans hle
  calc
    ∫ y : Observation m, (mixtureDensity m k μ y) ^ 2 ∂(nullMeasure m)
        ≤ Real.exp (((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
            (Real.exp (μ ^ 2 * (k : ℝ)) - 1)) :=
          integral_mixtureDensity_sq_le_exp hm0 hkm hk2 μ
    _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hexp_bound

lemma lemma3_statistical_bound_ii {k : ℕ → ℕ} {μ : ℕ → ℝ}
    (hm2 : ∀ᶠ m in atTop, 2 ≤ m)
    (hkm : ∀ᶠ m in atTop, k m ≤ m)
    (hk2 : ∀ᶠ m in atTop, 2 ≤ k m)
    (hμ0 : ∀ᶠ m in atTop, 0 ≤ μ m)
    (hΩ : ∃ c0 : ℝ, 0 < c0 ∧ ∀ᶠ m in atTop,
      c0 ≤ (k m : ℝ) ^ 3 / (m : ℝ) ^ 2)
    (hμO : ∃ C0 : ℝ, 0 < C0 ∧ ∀ᶠ m in atTop,
      μ m ≤ C0 * (m : ℝ) / (k m : ℝ) ^ 2) :
    ∃ C : ℝ, 1 < C ∧ ∀ᶠ m in atTop,
      ∫ y : Observation m, (mixtureDensity m (k m) (μ m) y) ^ 2 ∂(nullMeasure m) ≤ C := by
  rcases hΩ with ⟨c0, hc0, hΩ_ev⟩
  rcases hμO with ⟨C0, hC0, hμ_ev⟩
  let B : ℝ := (C0 ^ 2 / 2) * Real.exp (C0 ^ 2 / c0)
  refine ⟨Real.exp B + 1, by have := Real.exp_pos B; linarith, ?_⟩
  filter_upwards [hm2, hkm, hk2, hΩ_ev, hμ_ev, hμ0] with m hm2_m hkm_m hk2_m hΩ_m hμ_m hμ0_m
  have hm0 : 0 < m := by omega
  have hmpos : 0 < (m : ℝ) := by positivity
  have hkpos : 0 < (k m : ℝ) := by positivity
  have hk2pos : 0 < (k m : ℝ) ^ 2 := by positivity
  have hk4pos : 0 < (k m : ℝ) ^ 4 := by positivity
  have hμsq : μ m ^ 2 ≤ C0 ^ 2 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4 := by
    have hμ_le := hμ_m
    have hC0pos : 0 < C0 * (m : ℝ) / (k m : ℝ) ^ 2 := by positivity
    have hμ_abs : |μ m| ≤ C0 * (m : ℝ) / (k m : ℝ) ^ 2 := by
      rw [abs_of_nonneg hμ0_m]
      exact hμ_le
    have hsq := pow_le_pow_left₀ (abs_nonneg (μ m)) hμ_abs 2
    have habs : |μ m| ^ 2 = μ m ^ 2 := sq_abs _
    rw [habs] at hsq
    calc
      μ m ^ 2 ≤ (C0 * (m : ℝ) / (k m : ℝ) ^ 2) ^ 2 := hsq
      _ = C0 ^ 2 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4 := by field_simp
  have hx_le : μ m ^ 2 * (k m : ℝ) ≤ C0 ^ 2 / c0 := by
    have hstep : μ m ^ 2 * (k m : ℝ) ≤
        (C0 ^ 2 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4) * (k m : ℝ) :=
      mul_le_mul_of_nonneg_right hμsq hkpos.le
    have hstep2 : (C0 ^ 2 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4) * (k m : ℝ) =
        C0 ^ 2 * ((m : ℝ) ^ 2 / (k m : ℝ) ^ 3) := by
      field_simp [ne_of_gt hkpos]
    have hratio : (m : ℝ) ^ 2 / (k m : ℝ) ^ 3 ≤ c0⁻¹ := by
      have hcne : c0 ≠ 0 := ne_of_gt hc0
      have hkne : (k m : ℝ) ^ 3 ≠ 0 := by positivity
      rw [div_le_iff₀ (by positivity)]
      have hΩm' : c0 * (m : ℝ) ^ 2 ≤ (k m : ℝ) ^ 3 := by
        have h := hΩ_m
        rw [le_div_iff₀ (by positivity)] at h
        nlinarith
      calc
        (m : ℝ) ^ 2 = c0⁻¹ * (c0 * (m : ℝ) ^ 2) := by
          field_simp [hcne]
        _ ≤ c0⁻¹ * (k m : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hΩm' (inv_nonneg.mpr hc0.le)
    have hC0sq : 0 ≤ C0 ^ 2 := sq_nonneg _
    have : C0 ^ 2 * ((m : ℝ) ^ 2 / (k m : ℝ) ^ 3) ≤ C0 ^ 2 * c0⁻¹ :=
      mul_le_mul_of_nonneg_left hratio hC0sq
    have hc0inv : C0 ^ 2 * c0⁻¹ = C0 ^ 2 / c0 := by rw [div_eq_mul_inv]
    linarith
  have hx_nonneg : 0 ≤ μ m ^ 2 * (k m : ℝ) := by positivity
  have hexp_le : Real.exp (μ m ^ 2 * (k m : ℝ)) ≤ Real.exp (C0 ^ 2 / c0) :=
    Real.exp_le_exp.mpr hx_le
  have hdiff := exp_sub_one_le_mul_exp hx_nonneg
  have hE : ((k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
      (Real.exp (μ m ^ 2 * (k m : ℝ)) - 1) ≤ B := by
    have hterm1 : ((k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
        (Real.exp (μ m ^ 2 * (k m : ℝ)) - 1) ≤
        ((k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
          ((μ m ^ 2 * (k m : ℝ)) * Real.exp (μ m ^ 2 * (k m : ℝ))) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hrebuild : ((k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
        ((μ m ^ 2 * (k m : ℝ)) * Real.exp (μ m ^ 2 * (k m : ℝ))) =
        (μ m ^ 2 * (k m : ℝ) ^ 4 / (2 * (m : ℝ) ^ 2)) *
          Real.exp (μ m ^ 2 * (k m : ℝ)) := by
      field_simp [ne_of_gt hmpos]
    have hpref : μ m ^ 2 * (k m : ℝ) ^ 4 / (2 * (m : ℝ) ^ 2) ≤ C0 ^ 2 / 2 := by
      have h := hμsq
      have hm2pos : 0 < (m : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (k m : ℝ) ^ 4 / (2 * (m : ℝ) ^ 2))
      have hmul' : μ m ^ 2 * ((k m : ℝ) ^ 4 / (2 * (m : ℝ) ^ 2)) ≤
          (C0 ^ 2 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4) * ((k m : ℝ) ^ 4 / (2 * (m : ℝ) ^ 2)) := hmul
      have hleft : μ m ^ 2 * ((k m : ℝ) ^ 4 / (2 * (m : ℝ) ^ 2)) =
          μ m ^ 2 * (k m : ℝ) ^ 4 / (2 * (m : ℝ) ^ 2) := by ring
      have hright : (C0 ^ 2 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4) *
          ((k m : ℝ) ^ 4 / (2 * (m : ℝ) ^ 2)) = C0 ^ 2 / 2 := by
        field_simp [ne_of_gt hk4pos, ne_of_gt hm2pos]
      rw [hleft, hright] at hmul'
      exact hmul'
    have hmul1 := mul_le_mul_of_nonneg_right hpref (Real.exp_pos (μ m ^ 2 * (k m : ℝ))).le
    have hmul2 := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ C0 ^ 2 / 2)
    have hchain : (μ m ^ 2 * (k m : ℝ) ^ 4 / (2 * (m : ℝ) ^ 2)) *
        Real.exp (μ m ^ 2 * (k m : ℝ)) ≤ B := by
      calc
        (μ m ^ 2 * (k m : ℝ) ^ 4 / (2 * (m : ℝ) ^ 2)) *
            Real.exp (μ m ^ 2 * (k m : ℝ))
            ≤ (C0 ^ 2 / 2) * Real.exp (μ m ^ 2 * (k m : ℝ)) := hmul1
        _ ≤ (C0 ^ 2 / 2) * Real.exp (C0 ^ 2 / c0) := hmul2
        _ = B := rfl
    calc
      ((k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
          (Real.exp (μ m ^ 2 * (k m : ℝ)) - 1)
          ≤ ((k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
              ((μ m ^ 2 * (k m : ℝ)) * Real.exp (μ m ^ 2 * (k m : ℝ))) := hterm1
      _ = (μ m ^ 2 * (k m : ℝ) ^ 4 / (2 * (m : ℝ) ^ 2)) *
              Real.exp (μ m ^ 2 * (k m : ℝ)) := hrebuild
      _ ≤ B := hchain
  calc
    ∫ y : Observation m, (mixtureDensity m (k m) (μ m) y) ^ 2 ∂(nullMeasure m)
        ≤ Real.exp (((k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
            (Real.exp (μ m ^ 2 * (k m : ℝ)) - 1)) :=
          integral_mixtureDensity_sq_le_exp hm0 hkm_m hk2_m (μ m)
    _ ≤ Real.exp B := Real.exp_le_exp.mpr hE
    _ ≤ Real.exp B + 1 := by linarith

/-! ## Low-degree second moment and the computational lower bound -/

def lowDegreeSecondMoment (m k : ℕ) (μ : ℝ) (D : ℕ) : ℝ :=
  vertexOverlapAverage m k (fun h : ℕ =>
    ∑ d ∈ Finset.range (D + 1),
      μ ^ (2 * d) / (d.factorial : ℝ) * (Nat.choose h 2 : ℝ) ^ d)

def lowDegreeSeriesTerm (m k : ℕ) (μ : ℝ) (d : ℕ) : ℝ :=
  μ ^ (2 * d) / ((2 : ℝ) ^ d * (d.factorial : ℝ)) *
    (((2 * d : ℕ) : ℝ) /
      Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) ^ (2 * d)

def lowDegreeSeries (m k : ℕ) (μ : ℝ) (D : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range D, lowDegreeSeriesTerm m k μ (j + 1)

lemma vertexOverlapAverage_const {m k : ℕ} (hkm : k ≤ m) (c : ℝ) :
    vertexOverlapAverage m k (fun _ => c) = c := by
  classical
  unfold vertexOverlapAverage
  have hcard_nat : 0 < (kVertexSets m k).card := card_kVertexSets_pos hkm
  have hcard : ((kVertexSets m k).card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hcard_nat)
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard]

lemma vertexOverlapAverage_add (m k : ℕ) (f g : ℕ → ℝ) :
    vertexOverlapAverage m k (fun h => f h + g h) =
      vertexOverlapAverage m k f + vertexOverlapAverage m k g := by
  classical
  unfold vertexOverlapAverage
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro V _
  rw [← Finset.sum_add_distrib]

lemma vertexOverlapAverage_zero (m k : ℕ) :
    vertexOverlapAverage m k (fun _ => 0) = 0 := by
  simp [vertexOverlapAverage]

lemma vertexOverlapAverage_finset_sum {ι : Type*} [DecidableEq ι]
    (m k : ℕ) (s : Finset ι) (g : ι → ℕ → ℝ) :
    vertexOverlapAverage m k (fun h => ∑ i ∈ s, g i h) =
      ∑ i ∈ s, vertexOverlapAverage m k (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vertexOverlapAverage_zero m k
  | insert a s ha ih =>
      have hfun : (fun h => ∑ i ∈ insert a s, g i h) = fun h => g a h + ∑ i ∈ s, g i h := by
        funext h
        exact Finset.sum_insert ha
      rw [hfun, vertexOverlapAverage_add, ih, Finset.sum_insert ha]

lemma vertexOverlapAverage_mono {m k : ℕ} {f g : ℕ → ℝ}
    (hfg : ∀ h, f h ≤ g h) :
    vertexOverlapAverage m k f ≤ vertexOverlapAverage m k g := by
  unfold vertexOverlapAverage
  have hcard : 0 ≤ ((kVertexSets m k).card : ℝ)⁻¹ ^ 2 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hcard
  refine Finset.sum_le_sum ?_
  intro V _
  refine Finset.sum_le_sum ?_
  intro W _
  exact hfg _

lemma vertexOverlapAverage_const_mul {m k : ℕ} (c : ℝ) (f : ℕ → ℝ) :
    vertexOverlapAverage m k (fun h => c * f h) =
      c * vertexOverlapAverage m k f := by
  unfold vertexOverlapAverage
  have hinner : ∀ V, (∑ W ∈ kVertexSets m k, c * f (V ∩ W).card) =
      c * ∑ W ∈ kVertexSets m k, f (V ∩ W).card := by
    intro V
    rw [Finset.mul_sum]
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  ring

lemma cast_choose_le_sq_half (h : ℕ) :
    (Nat.choose h 2 : ℝ) ≤ (h : ℝ) ^ 2 / 2 := by
  rw [Nat.cast_choose_two ℝ]
  have hh : 0 ≤ (h : ℝ) := by positivity
  nlinarith

lemma cast_choose_nonneg (h : ℕ) : 0 ≤ (Nat.choose h 2 : ℝ) := by positivity

lemma two_mul_pow_nonneg (x : ℝ) (d : ℕ) : 0 ≤ x ^ (2 * d) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg x) d

/-- Ahle's moment bound (Lemma 5, Ahle 2022, Corollary 1) specialized to the
binomial overlap `Bin(k, k/m)` as used in Appendix B.4. -/
axiom ahle_binomial_even_moment
    (m k d : ℕ) (hm : 0 < m) (hkm : k ≤ m) (hk2 : 2 ≤ k) (hd : 1 ≤ d) :
    binomExpect k ((k : ℝ) / (m : ℝ)) (fun B : ℕ => (B : ℝ) ^ (2 * d)) ≤
      (((2 * d : ℕ) : ℝ) /
        Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) ^ (2 * d)

lemma lowDegreeSecondMoment_le_series {m k D : ℕ} (hm : 0 < m) (hkm : k ≤ m)
    (hk2 : 2 ≤ k) (μ : ℝ) :
    lowDegreeSecondMoment m k μ D ≤ lowDegreeSeries m k μ D := by
  classical
  let f : ℕ → ℕ → ℝ := fun d h =>
    μ ^ (2 * d) / (d.factorial : ℝ) * (Nat.choose h 2 : ℝ) ^ d
  have hcum : lowDegreeSecondMoment m k μ D =
      ∑ d ∈ Finset.range (D + 1), vertexOverlapAverage m k (fun h => f d h) := by
    simpa [lowDegreeSecondMoment, f] using
      (vertexOverlapAverage_finset_sum m k (Finset.range (D + 1)) f)
  have hzero : vertexOverlapAverage m k (fun h => f 0 h) = 1 := by
    have hf0 : (fun h => f 0 h) = fun _ => (1 : ℝ) := by
      funext h
      simp [f]
    rw [hf0, vertexOverlapAverage_const hkm 1]
  have hterm : ∀ d, 1 ≤ d →
      vertexOverlapAverage m k (fun h => f d h) ≤ lowDegreeSeriesTerm m k μ d := by
    intro d hd
    let c : ℝ := μ ^ (2 * d) / ((2 : ℝ) ^ d * (d.factorial : ℝ))
    have hpoint : ∀ h, f d h ≤ c * (h : ℝ) ^ (2 * d) := by
      intro h
      have hch := cast_choose_le_sq_half h
      have hpow := pow_le_pow_left₀ (cast_choose_nonneg h) hch d
      have hcoeff_nonneg : 0 ≤ μ ^ (2 * d) / (d.factorial : ℝ) :=
        div_nonneg (two_mul_pow_nonneg μ d) (Nat.cast_nonneg _)
      calc
        f d h = (μ ^ (2 * d) / (d.factorial : ℝ)) * (Nat.choose h 2 : ℝ) ^ d := rfl
        _ ≤ (μ ^ (2 * d) / (d.factorial : ℝ)) * ((h : ℝ) ^ 2 / 2) ^ d :=
              mul_le_mul_of_nonneg_left hpow hcoeff_nonneg
        _ = c * (h : ℝ) ^ (2 * d) := by
              simp only [c]
              rw [div_pow]
              have hpow2 : ((h : ℝ) ^ 2) ^ d = (h : ℝ) ^ (2 * d) := by
                rw [← pow_mul]
              rw [hpow2]
              field_simp
    have hmono : vertexOverlapAverage m k (fun h => f d h) ≤
        vertexOverlapAverage m k (fun h => c * (h : ℝ) ^ (2 * d)) :=
      vertexOverlapAverage_mono hpoint
    have hscale : vertexOverlapAverage m k (fun h => c * (h : ℝ) ^ (2 * d)) =
        c * vertexOverlapAverage m k (fun h : ℕ => (h : ℝ) ^ (2 * d)) := by
      simpa using vertexOverlapAverage_const_mul (m := m) (k := k) c
        (fun h : ℕ => (h : ℝ) ^ (2 * d))
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ (2 * d)) := by
      apply (Even.strictConvexOn_pow ?_ ?_).convexOn
      · exact even_two_mul d
      · omega
    have hhoeff : vertexOverlapAverage m k (fun h : ℕ => (h : ℝ) ^ (2 * d)) ≤
        binomExpect k ((k : ℝ) / (m : ℝ)) (fun B : ℕ => (B : ℝ) ^ (2 * d)) := by
      simpa using hoeffding_vertexOverlap_le_binomial m k hkm
        (fun x : ℝ => x ^ (2 * d)) hconv
    have hahle : binomExpect k ((k : ℝ) / (m : ℝ)) (fun B : ℕ => (B : ℝ) ^ (2 * d)) ≤
        (((2 * d : ℕ) : ℝ) /
          Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) ^ (2 * d) :=
      ahle_binomial_even_moment m k d hm hkm hk2 hd
    calc
      vertexOverlapAverage m k (fun h => f d h)
          ≤ c * vertexOverlapAverage m k (fun h : ℕ => (h : ℝ) ^ (2 * d)) := by
            rw [hscale] at hmono
            exact hmono
      _ ≤ c * binomExpect k ((k : ℝ) / (m : ℝ)) (fun B : ℕ => (B : ℝ) ^ (2 * d)) :=
            mul_le_mul_of_nonneg_left hhoeff
              (div_nonneg (two_mul_pow_nonneg μ d)
                (mul_nonneg (pow_nonneg (by norm_num) d) (Nat.cast_nonneg _)))
      _ ≤ c * (((2 * d : ℕ) : ℝ) /
            Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) ^ (2 * d) :=
            mul_le_mul_of_nonneg_left hahle
              (div_nonneg (two_mul_pow_nonneg μ d)
                (mul_nonneg (pow_nonneg (by norm_num) d) (Nat.cast_nonneg _)))
      _ = lowDegreeSeriesTerm m k μ d := by rfl
  have hsplit : (∑ d ∈ Finset.range (D + 1), vertexOverlapAverage m k (fun h => f d h)) =
      (∑ j ∈ Finset.range D, vertexOverlapAverage m k (fun h => f (j + 1) h)) +
        vertexOverlapAverage m k (fun h => f 0 h) := by
    rw [Finset.sum_range_succ']
  calc
    lowDegreeSecondMoment m k μ D
        = ∑ d ∈ Finset.range (D + 1), vertexOverlapAverage m k (fun h => f d h) := hcum
    _ = (∑ j ∈ Finset.range D, vertexOverlapAverage m k (fun h => f (j + 1) h)) + 1 := by
          rw [hsplit, hzero]
    _ ≤ (∑ j ∈ Finset.range D, lowDegreeSeriesTerm m k μ (j + 1)) + 1 := by
          gcongr with j hj
          exact hterm (j + 1) (by omega)
    _ = lowDegreeSeries m k μ D := by
          unfold lowDegreeSeries
          ring

lemma lowDegreeSecondMoment_zero {m k : ℕ} (hkm : k ≤ m) (μ : ℝ) :
    lowDegreeSecondMoment m k μ 0 = 1 := by
  simp [lowDegreeSecondMoment, vertexOverlapAverage_const hkm]

lemma geom_shift_sum_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx12 : x ≤ 1 / 2) (D : ℕ) :
    ∑ j ∈ Finset.range D, x ^ (j + 1) ≤ 1 := by
  have hsum : ∑ j ∈ Finset.range D, x ^ (j + 1) = x * ∑ j ∈ Finset.range D, x ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  have hne : x ≠ 1 := by linarith
  have hxden : 0 < 1 - x := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  rw [hsum, geom_sum_eq hne D]
  have hformula : x * ((x ^ D - 1) / (x - 1)) = x * ((1 - x ^ D) / (1 - x)) := by
    field_simp [hx1]
    ring
  rw [hformula]
  have hpow_le : x ^ D ≤ 1 := pow_le_one₀ hx0 (by linarith)
  have hpow_nonneg : 0 ≤ x ^ D := pow_nonneg hx0 D
  have hfrac_le : (1 - x ^ D) / (1 - x) ≤ 1 / (1 - x) :=
    div_le_div_of_nonneg_right (by linarith [hpow_nonneg]) hxden.le
  have hmul := mul_le_mul_of_nonneg_left hfrac_le hx0
  calc
    x * ((1 - x ^ D) / (1 - x)) ≤ x * (1 / (1 - x)) := hmul
    _ = x / (1 - x) := by ring
    _ ≤ 1 := by
      rw [div_le_one hxden]
      linarith

lemma lowDegreeTerm_case1_algebra (μ L : ℝ) (hL : L ≠ 0) (d : ℕ) (hd : 1 ≤ d) :
    μ ^ (2 * d) / ((2 : ℝ) ^ d * (d.factorial : ℝ)) *
      (((2 * d : ℕ) : ℝ) / L) ^ (2 * d)
    = (2 * (μ / L) ^ 2 * (d : ℝ)) ^ d * ((d : ℝ) ^ d / (d.factorial : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have h2 : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by norm_num
  simp only [h2, div_pow, mul_pow]
  simp only [pow_mul]
  have hfour : ((2 : ℝ) ^ 2) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
    rw [← mul_pow]
    norm_num
  have hdsq : ((d : ℝ) ^ 2) ^ d = (d : ℝ) ^ d * (d : ℝ) ^ d := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hfour, hdsq]
  field_simp

lemma lowDegreeTerm_case1_le_geom (μ L : ℝ) (hL : 0 < L) (d : ℕ) (hd : 1 ≤ d) :
    μ ^ (2 * d) / ((2 : ℝ) ^ d * (d.factorial : ℝ)) *
      (((2 * d : ℕ) : ℝ) / L) ^ (2 * d) ≤
      (2 * Real.exp 1 * (μ / L) ^ 2 * (d : ℝ)) ^ d := by
  have hLne : L ≠ 0 := ne_of_gt hL
  have hfact := Real.pow_div_factorial_le_exp (d : ℝ) (by positivity) d
  have hEq := lowDegreeTerm_case1_algebra μ L hLne d hd
  rw [hEq]
  have hbase0 : 0 ≤ (2 * (μ / L) ^ 2 * (d : ℝ)) ^ d := by positivity
  have hmul := mul_le_mul_of_nonneg_left hfact hbase0
  have hexp_eq : Real.exp (d : ℝ) = (Real.exp 1) ^ d := by
    have := Real.exp_nat_mul (1 : ℝ) d
    simpa using this
  calc
    (2 * (μ / L) ^ 2 * (d : ℝ)) ^ d * ((d : ℝ) ^ d / (d.factorial : ℝ))
        ≤ (2 * (μ / L) ^ 2 * (d : ℝ)) ^ d * Real.exp (d : ℝ) := hmul
    _ = (2 * Real.exp 1 * (μ / L) ^ 2 * (d : ℝ)) ^ d := by
      rw [hexp_eq, ← mul_pow]
      ring

lemma lowDegreeSeriesTerm_le_case1Term {m k d : ℕ} {μ L : ℝ} (hL : 0 < L)
    (hlog_ge : L ≤ Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) :
    lowDegreeSeriesTerm m k μ d ≤
      μ ^ (2 * d) / ((2 : ℝ) ^ d * (d.factorial : ℝ)) *
        (((2 * d : ℕ) : ℝ) / L) ^ (2 * d) := by
  have hlog_pos : 0 < Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2) :=
    lt_of_lt_of_le hL hlog_ge
  have hquot : (((2 * d : ℕ) : ℝ) /
        Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) ≤
      (((2 * d : ℕ) : ℝ) / L) :=
    div_le_div_of_nonneg_left (by positivity) hL hlog_ge
  have hpow := pow_le_pow_left₀ (by positivity) hquot (2 * d)
  have hcoeff : 0 ≤ μ ^ (2 * d) / ((2 : ℝ) ^ d * (d.factorial : ℝ)) :=
    div_nonneg (two_mul_pow_nonneg μ d)
      (mul_nonneg (pow_nonneg (by norm_num) d) (Nat.cast_nonneg _))
  unfold lowDegreeSeriesTerm
  exact mul_le_mul_of_nonneg_left hpow hcoeff

lemma lowDegreeSeries_le_two_of_case1 {m k D : ℕ} {μ L : ℝ}
    (hm : 0 < m) (hkm : k ≤ m) (hk2 : 2 ≤ k) (hD : 1 ≤ D)
    (hμ0 : 0 ≤ μ) (hLpos : 0 < L)
    (hlog_ge : ∀ d, 1 ≤ d → d ≤ D →
      L ≤ Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2))
    (hμ_bound : μ / L ≤ 1 / (2 * Real.exp 1 * Real.sqrt (D : ℝ))) :
    lowDegreeSeries m k μ D ≤ 2 := by
  let x : ℝ := μ / L
  have hx0 : 0 ≤ x := div_nonneg hμ0 hLpos.le
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hDpos : 0 < (D : ℝ) := by exact_mod_cast hD
  have hsqrt_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
  have hden_pos : 0 < 2 * Real.exp 1 * Real.sqrt (D : ℝ) := by positivity
  have hx_sq := pow_le_pow_left₀ hx0 hμ_bound 2
  have hsqrt_sq : (Real.sqrt (D : ℝ)) ^ 2 = (D : ℝ) := Real.sq_sqrt hDpos.le
  have hx_sq' : x ^ 2 ≤ 1 / (4 * (Real.exp 1) ^ 2 * (D : ℝ)) := by
    calc
      x ^ 2 ≤ (1 / (2 * Real.exp 1 * Real.sqrt (D : ℝ))) ^ 2 := hx_sq
      _ = 1 / (4 * (Real.exp 1) ^ 2 * (D : ℝ)) := by
        simp only [div_pow, mul_pow, one_pow, hsqrt_sq]
        field_simp [ne_of_gt hepos, ne_of_gt hDpos]
        ring
  have hbase_le : ∀ d, 1 ≤ d → d ≤ D →
      2 * Real.exp 1 * x ^ 2 * (d : ℝ) ≤ 1 / (2 * Real.exp 1) := by
    intro d hd hdD
    have hdD' : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdD
    have hx2d : x ^ 2 * (d : ℝ) ≤ 1 / (4 * (Real.exp 1) ^ 2) := by
      calc
        x ^ 2 * (d : ℝ) ≤ (1 / (4 * (Real.exp 1) ^ 2 * (D : ℝ))) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right hx_sq' (by positivity)
        _ ≤ (1 / (4 * (Real.exp 1) ^ 2 * (D : ℝ))) * (D : ℝ) :=
          mul_le_mul_of_nonneg_left hdD' (by positivity)
        _ = 1 / (4 * (Real.exp 1) ^ 2) := by
          field_simp [ne_of_gt hepos, ne_of_gt hDpos]
    have hstep := mul_le_mul_of_nonneg_left hx2d (by positivity : 0 ≤ 2 * Real.exp 1)
    calc
      2 * Real.exp 1 * x ^ 2 * (d : ℝ) = (2 * Real.exp 1) * (x ^ 2 * (d : ℝ)) := by ring
      _ ≤ (2 * Real.exp 1) * (1 / (4 * (Real.exp 1) ^ 2)) := hstep
      _ = 1 / (2 * Real.exp 1) := by
        field_simp [ne_of_gt hepos]
        ring
  have hhalf : 1 / (2 * Real.exp 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * Real.exp 1)]
    have he1 : 1 ≤ Real.exp 1 := by
      simpa using Real.one_le_exp (zero_le_one : (0 : ℝ) ≤ 1)
    nlinarith
  have hsum_le : ∑ j ∈ Finset.range D,
      lowDegreeSeriesTerm m k μ (j + 1) ≤ 1 := by
    have hterm : ∀ j ∈ Finset.range D,
        lowDegreeSeriesTerm m k μ (j + 1) ≤ (1 / (2 * Real.exp 1)) ^ (j + 1) := by
      intro j hj
      have hjD : j < D := Finset.mem_range.mp hj
      have hd1 : 1 ≤ j + 1 := by omega
      have hdD : j + 1 ≤ D := by omega
      have hlog := hlog_ge (j + 1) hd1 hdD
      have h1 := lowDegreeSeriesTerm_le_case1Term (m := m) (k := k) (d := j + 1)
        (μ := μ) (L := L) hLpos hlog
      have h2 := lowDegreeTerm_case1_le_geom μ L hLpos (j + 1) hd1
      have h3 : (2 * Real.exp 1 * (μ / L) ^ 2 * ((j + 1 : ℕ) : ℝ)) ^ (j + 1) ≤
          (1 / (2 * Real.exp 1)) ^ (j + 1) := by
        exact pow_le_pow_left₀ (by positivity) (hbase_le (j + 1) hd1 hdD) (j + 1)
      exact h1.trans (h2.trans h3)
    exact (Finset.sum_le_sum hterm).trans
      (geom_shift_sum_le_one (by positivity) hhalf D)
  unfold lowDegreeSeries
  linarith

lemma log_scale_ge_of_reg {m k : ℕ} {δ : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hδ : 0 < δ)
    (hreg : (k : ℝ) ^ 2 / (m : ℝ) ≤ (m : ℝ) ^ (-δ)) :
    δ * Real.log (m : ℝ) ≤ Real.log ((m : ℝ) / (k : ℝ) ^ 2) := by
  have hmpos : 0 < (m : ℝ) := by positivity
  have hkpos : 0 < (k : ℝ) := by positivity
  have hk2pos : 0 < (k : ℝ) ^ 2 := by positivity
  have hmδpos : 0 < (m : ℝ) ^ δ := Real.rpow_pos_of_pos hmpos δ
  have hreg_mul : ((k : ℝ) ^ 2 / (m : ℝ)) * (m : ℝ) ≤
      (m : ℝ) ^ (-δ) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hreg hmpos.le
  have hk2_le : (k : ℝ) ^ 2 ≤ (m : ℝ) ^ (1 - δ) := by
    calc
      (k : ℝ) ^ 2 = ((k : ℝ) ^ 2 / (m : ℝ)) * (m : ℝ) := by
        field_simp [ne_of_gt hmpos]
      _ ≤ (m : ℝ) ^ (-δ) * (m : ℝ) := hreg_mul
      _ = (m : ℝ) ^ (1 - δ) := by
        calc
          (m : ℝ) ^ (-δ) * (m : ℝ) = (m : ℝ) ^ (-δ) * (m : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = (m : ℝ) ^ (-δ + 1) := (Real.rpow_add hmpos (-δ) 1).symm
          _ = (m : ℝ) ^ (1 - δ) := by
            congr 1
            ring
  have hmul : (m : ℝ) ^ δ * (k : ℝ) ^ 2 ≤ (m : ℝ) := by
    calc
      (m : ℝ) ^ δ * (k : ℝ) ^ 2 ≤ (m : ℝ) ^ δ * (m : ℝ) ^ (1 - δ) :=
        mul_le_mul_of_nonneg_left hk2_le (Real.rpow_nonneg hmpos.le δ)
      _ = (m : ℝ) := by
        rw [← Real.rpow_add hmpos]
        have h1 : δ + (1 - δ) = 1 := by ring
        rw [h1, Real.rpow_one]
  have hdiv : (m : ℝ) ^ δ ≤ (m : ℝ) / (k : ℝ) ^ 2 := by
    rw [le_div_iff₀ hk2pos]
    exact hmul
  calc
    δ * Real.log (m : ℝ) = Real.log ((m : ℝ) ^ δ) := (Real.log_rpow hmpos δ).symm
    _ ≤ Real.log ((m : ℝ) / (k : ℝ) ^ 2) :=
      Real.log_le_log (Real.rpow_pos_of_pos hmpos δ) hdiv

lemma lemma4_lowDegree_bound_i {k : ℕ → ℕ} {μ : ℕ → ℝ} {δ ε C : ℝ}
    (hm2 : ∀ᶠ m in atTop, 2 ≤ m)
    (hkm : ∀ᶠ m in atTop, k m ≤ m)
    (hk2 : ∀ᶠ m in atTop, 2 ≤ k m)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεδ : ε < δ) (hδ1 : δ < 1)
    (hC0 : 0 < C) (hCsmall : C ≤ δ / (2 * Real.exp 1))
    (hμ0 : ∀ᶠ m in atTop, 0 ≤ μ m)
    (hreg : ∀ᶠ m in atTop, (k m : ℝ) ^ 2 / (m : ℝ) ≤ (m : ℝ) ^ (-δ))
    (hμ : ∀ᶠ m in atTop,
      μ m ≤ C * (Real.log (m : ℝ)) ^ ((1 - ε) / 2)) :
    ∃ Cb : ℝ, 1 < Cb ∧ ∀ᶠ m in atTop,
      lowDegreeSecondMoment m (k m) (μ m)
        (Nat.floor ((Real.log (m : ℝ)) ^ (1 + ε))) ≤ Cb := by
  have hlog1 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have ht : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop 1
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [hm2, hkm, hk2, hμ0, hlog1, hreg, hμ] with m hm2_m hkm_m hk2_m hμ0_m hlog1_m hreg_m hμ_m
  have hm0 : 0 < m := by omega
  have hmpos : 0 < (m : ℝ) := by positivity
  have hk0 : 0 < k m := by omega
  have hkpos : 0 < (k m : ℝ) := by positivity
  have hk2pos : 0 < (k m : ℝ) ^ 2 := by positivity
  let ℓ : ℝ := Real.log (m : ℝ)
  have hℓ1 : 1 ≤ ℓ := hlog1_m
  have hℓpos : 0 < ℓ := by linarith
  let L : ℝ := Real.log ((m : ℝ) / (k m : ℝ) ^ 2)
  have hδℓ_le_L : δ * ℓ ≤ L := log_scale_ge_of_reg hm0 hk0 hδ0 hreg_m
  have hLpos : 0 < L := by
    have hδℓ_pos : 0 < δ * ℓ := mul_pos hδ0 hℓpos
    exact lt_of_lt_of_le hδℓ_pos hδℓ_le_L
  let D : ℕ := Nat.floor (ℓ ^ (1 + ε))
  have hDpos_real : 0 < ℓ ^ (1 + ε) := Real.rpow_pos_of_pos hℓpos _
  have hD1 : 1 ≤ D := by
    apply Nat.le_floor
    have hℓ_rpow_ge_one : (1 : ℝ) ≤ ℓ ^ (1 + ε) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hℓ1 (by linarith : 0 ≤ 1 + ε)
      simpa using h
    simpa using hℓ_rpow_ge_one
  have hD_le : (D : ℝ) ≤ ℓ ^ (1 + ε) := Nat.floor_le hDpos_real.le
  have hsqrt_le : Real.sqrt (D : ℝ) ≤ ℓ ^ ((1 + ε) / 2) := by
    have hsqrt_eq : Real.sqrt (ℓ ^ (1 + ε)) = ℓ ^ ((1 + ε) / 2) := by
      calc
        Real.sqrt (ℓ ^ (1 + ε)) = (ℓ ^ (1 + ε)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ = ℓ ^ ((1 + ε) * (1 / 2)) := (Real.rpow_mul hℓpos.le (1 + ε) (1 / 2)).symm
        _ = ℓ ^ ((1 + ε) / 2) := by congr 1; ring
    exact hsqrt_eq ▸ Real.sqrt_le_sqrt hD_le
  have hlog_ge : ∀ d, 1 ≤ d → d ≤ D →
      L ≤ Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k m : ℝ) ^ 2) := by
    intro d hd hdD
    have hx_nonneg : 0 ≤ (m : ℝ) / (k m : ℝ) ^ 2 := by positivity
    have hd2 : (1 : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * d by omega)
    have hx_le : (m : ℝ) / (k m : ℝ) ^ 2 ≤
        1 + ((2 * d : ℕ) : ℝ) * ((m : ℝ) / (k m : ℝ) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right hd2 hx_nonneg
      nlinarith
    have hbase_pos : 0 < (m : ℝ) / (k m : ℝ) ^ 2 := by positivity
    have hbase_le : (m : ℝ) / (k m : ℝ) ^ 2 ≤
        1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k m : ℝ) ^ 2 := by
      simpa [mul_div_assoc] using hx_le
    exact Real.log_le_log hbase_pos hbase_le
  have hμ_bound : μ m / L ≤ 1 / (2 * Real.exp 1 * Real.sqrt (D : ℝ)) := by
    have hμ_to_L : μ m / L ≤ μ m / (δ * ℓ) :=
      div_le_div_of_nonneg_left hμ0_m (mul_pos hδ0 hℓpos) hδℓ_le_L
    have hμ_to_C : μ m / (δ * ℓ) ≤
        (C * ℓ ^ ((1 - ε) / 2)) / (δ * ℓ) := by
      exact div_le_div_of_nonneg_right hμ_m (mul_pos hδ0 hℓpos).le
    have hC_to : (C * ℓ ^ ((1 - ε) / 2)) / (δ * ℓ) ≤
        ((δ / (2 * Real.exp 1)) * ℓ ^ ((1 - ε) / 2)) / (δ * ℓ) := by
      refine div_le_div_of_nonneg_right ?_ (mul_pos hδ0 hℓpos).le
      exact mul_le_mul_of_nonneg_right hCsmall (Real.rpow_nonneg hℓpos.le _)
    have hsimpl : ((δ / (2 * Real.exp 1)) * ℓ ^ ((1 - ε) / 2)) / (δ * ℓ) =
        (1 / (2 * Real.exp 1)) * (ℓ ^ ((-1 - ε) / 2)) := by
      have hpow : ℓ ^ ((1 - ε) / 2) / ℓ = ℓ ^ ((-1 - ε) / 2) := by
        calc
          ℓ ^ ((1 - ε) / 2) / ℓ = ℓ ^ ((1 - ε) / 2) / ℓ ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = ℓ ^ (((1 - ε) / 2) - 1) := (Real.rpow_sub hℓpos _ _).symm
          _ = ℓ ^ ((-1 - ε) / 2) := by congr 1; ring
      calc
        ((δ / (2 * Real.exp 1)) * ℓ ^ ((1 - ε) / 2)) / (δ * ℓ)
            = (1 / (2 * Real.exp 1)) * (ℓ ^ ((1 - ε) / 2) / ℓ) := by
              field_simp [ne_of_gt hδ0, ne_of_gt hℓpos]
        _ = (1 / (2 * Real.exp 1)) * ℓ ^ ((-1 - ε) / 2) := by rw [hpow]
    have hden_le : 2 * Real.exp 1 * Real.sqrt (D : ℝ) ≤
        2 * Real.exp 1 * ℓ ^ ((1 + ε) / 2) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have hden_pos1 : 0 < 2 * Real.exp 1 * Real.sqrt (D : ℝ) := by positivity
    have hden_pos2 : 0 < 2 * Real.exp 1 * ℓ ^ ((1 + ε) / 2) := by positivity
    have hinv_le : 1 / (2 * Real.exp 1 * ℓ ^ ((1 + ε) / 2)) ≤
        1 / (2 * Real.exp 1 * Real.sqrt (D : ℝ)) := by
      have h := inv_anti₀ hden_pos1 hden_le
      simpa [one_div] using h
    have hrhs_eq : (1 / (2 * Real.exp 1)) * ℓ ^ ((-1 - ε) / 2) =
        1 / (2 * Real.exp 1 * ℓ ^ ((1 + ε) / 2)) := by
      have hneg : ℓ ^ ((-1 - ε) / 2) = (ℓ ^ ((1 + ε) / 2))⁻¹ := by
        rw [← Real.rpow_neg hℓpos.le]
        congr 1
        ring
      rw [hneg]
      field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt (Real.rpow_pos_of_pos hℓpos _)]
    calc
      μ m / L ≤ μ m / (δ * ℓ) := hμ_to_L
      _ ≤ (C * ℓ ^ ((1 - ε) / 2)) / (δ * ℓ) := hμ_to_C
      _ ≤ ((δ / (2 * Real.exp 1)) * ℓ ^ ((1 - ε) / 2)) / (δ * ℓ) := hC_to
      _ = (1 / (2 * Real.exp 1)) * ℓ ^ ((-1 - ε) / 2) := hsimpl
      _ = 1 / (2 * Real.exp 1 * ℓ ^ ((1 + ε) / 2)) := hrhs_eq
      _ ≤ 1 / (2 * Real.exp 1 * Real.sqrt (D : ℝ)) := hinv_le
  have hseries_le := lowDegreeSeries_le_two_of_case1 hm0 hkm_m hk2_m hD1 hμ0_m hLpos hlog_ge hμ_bound
  have hdeg_le := lowDegreeSecondMoment_le_series (D := D) hm0 hkm_m hk2_m (μ m)
  exact hdeg_le.trans hseries_le

lemma le_log_one_add_two_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ Real.log (1 + 2 * x) := by
  have h := Real.le_log_one_add_of_nonneg (x := 2 * x) (by positivity)
  have hleft : x ≤ 2 * (2 * x) / (2 * x + 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hright : 2 * (2 * x) / (2 * x + 2) = 4 * x / (2 * x + 2) := by ring
  rw [hright] at hleft
  have hrel : 4 * x / (2 * x + 2) = 2 * (2 * x) / (2 * x + 2) := by ring
  exact hleft.trans (hrel.le.trans h)

lemma lowDegreeTerm_case2_algebra (μ k m : ℝ) (hk : k ≠ 0) (hm : m ≠ 0) (d : ℕ) :
    μ ^ (2 * d) / ((2 : ℝ) ^ d * (d.factorial : ℝ)) *
      (2 * k ^ 2 / m) ^ (2 * d)
    = (2 * μ ^ 2 * k ^ 4 / m ^ 2) ^ d / (d.factorial : ℝ) := by
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  simp only [div_pow, mul_pow]
  simp only [pow_mul]
  have hfour : ((2 : ℝ) ^ 2) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
    rw [← mul_pow]
    norm_num
  rw [hfour]
  field_simp [hk2, hm2]

lemma lowDegreeSeries_le_exp_of_case2 {m k D : ℕ} {μ C0 : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hμ0 : 0 ≤ μ) (hC0 : 0 ≤ C0)
    (hμ_bound : μ ≤ C0 * (m : ℝ) / (k : ℝ) ^ 2)
    (hsmall : ∀ d, 1 ≤ d → d ≤ D →
      0 ≤ (d : ℝ) * (m : ℝ) / (k : ℝ) ^ 2 ∧
        (d : ℝ) * (m : ℝ) / (k : ℝ) ^ 2 ≤ 1) :
    lowDegreeSeries m k μ D ≤ 1 + Real.exp (2 * C0 ^ 2) := by
  have hmpos : 0 < (m : ℝ) := by positivity
  have hkpos : 0 < (k : ℝ) := by positivity
  have hk2pos : 0 < (k : ℝ) ^ 2 := by positivity
  have hterm : ∀ d, 1 ≤ d → d ≤ D →
      lowDegreeSeriesTerm m k μ d ≤
        (2 * μ ^ 2 * (k : ℝ) ^ 4 / (m : ℝ) ^ 2) ^ d / (d.factorial : ℝ) := by
    intro d hd hdD
    rcases hsmall d hd hdD with ⟨hy0, hy1⟩
    let y : ℝ := (d : ℝ) * (m : ℝ) / (k : ℝ) ^ 2
    have hypos : 0 < y := by
      have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
      dsimp [y]
      positivity
    have hlog_ge : y ≤ Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2) := by
      have h := le_log_one_add_two_of_mem hy0 hy1
      have harg : 1 + 2 * y = 1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2 := by
        dsimp [y]
        have h2 : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by norm_num
        rw [h2]
        ring
      have h' : y ≤ Real.log (1 + 2 * y) := h
      have hlog_eq : Real.log (1 + 2 * y) =
          Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2) := by
        rw [harg]
      exact h'.trans_eq hlog_eq
    have hlog_pos : 0 < Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2) :=
      lt_of_lt_of_le hypos hlog_ge
    have hquot : (((2 * d : ℕ) : ℝ) /
          Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) ≤
        2 * (k : ℝ) ^ 2 / (m : ℝ) := by
      calc
        (((2 * d : ℕ) : ℝ) /
              Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2))
            ≤ ((2 * d : ℕ) : ℝ) / y :=
              div_le_div_of_nonneg_left (by positivity) hypos hlog_ge
        _ = 2 * (k : ℝ) ^ 2 / (m : ℝ) := by
          dsimp [y]
          have h2 : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by norm_num
          rw [h2]
          field_simp [ne_of_gt hkpos, ne_of_gt hmpos]
    have hpow := pow_le_pow_left₀ (by positivity) hquot (2 * d)
    have hcoeff : 0 ≤ μ ^ (2 * d) / ((2 : ℝ) ^ d * (d.factorial : ℝ)) :=
      div_nonneg (two_mul_pow_nonneg μ d)
        (mul_nonneg (pow_nonneg (by norm_num) d) (Nat.cast_nonneg _))
    have hbound := mul_le_mul_of_nonneg_left hpow hcoeff
    calc
      lowDegreeSeriesTerm m k μ d
          = μ ^ (2 * d) / ((2 : ℝ) ^ d * (d.factorial : ℝ)) *
              (((2 * d : ℕ) : ℝ) /
                Real.log (1 + ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) ^ (2 * d) := rfl
      _ ≤ μ ^ (2 * d) / ((2 : ℝ) ^ d * (d.factorial : ℝ)) *
            (2 * (k : ℝ) ^ 2 / (m : ℝ)) ^ (2 * d) := hbound
      _ = (2 * μ ^ 2 * (k : ℝ) ^ 4 / (m : ℝ) ^ 2) ^ d / (d.factorial : ℝ) :=
            lowDegreeTerm_case2_algebra μ (k : ℝ) (m : ℝ) (ne_of_gt hkpos) (ne_of_gt hmpos) d
  let x : ℝ := 2 * μ ^ 2 * (k : ℝ) ^ 4 / (m : ℝ) ^ 2
  have hx0 : 0 ≤ x := by positivity
  have hμsq : μ ^ 2 ≤ C0 ^ 2 * (m : ℝ) ^ 2 / (k : ℝ) ^ 4 := by
    have hμ_abs : |μ| ≤ C0 * (m : ℝ) / (k : ℝ) ^ 2 := by
      rw [abs_of_nonneg hμ0]
      exact hμ_bound
    have hsq := pow_le_pow_left₀ (abs_nonneg μ) hμ_abs 2
    have habs : |μ| ^ 2 = μ ^ 2 := sq_abs _
    rw [habs] at hsq
    calc
      μ ^ 2 ≤ (C0 * (m : ℝ) / (k : ℝ) ^ 2) ^ 2 := hsq
      _ = C0 ^ 2 * (m : ℝ) ^ 2 / (k : ℝ) ^ 4 := by field_simp
  have hx_le : x ≤ 2 * C0 ^ 2 := by
    dsimp [x]
    have hk4pos : 0 < (k : ℝ) ^ 4 := by positivity
    have hm2pos : 0 < (m : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hμsq
      (by positivity : 0 ≤ (k : ℝ) ^ 4 / (m : ℝ) ^ 2)
    have hleft : μ ^ 2 * ((k : ℝ) ^ 4 / (m : ℝ) ^ 2) =
        μ ^ 2 * (k : ℝ) ^ 4 / (m : ℝ) ^ 2 := by ring
    have hright : (C0 ^ 2 * (m : ℝ) ^ 2 / (k : ℝ) ^ 4) *
        ((k : ℝ) ^ 4 / (m : ℝ) ^ 2) = C0 ^ 2 := by
      field_simp [ne_of_gt hk4pos, ne_of_gt hm2pos]
    rw [hleft, hright] at hmul
    have hmul' : μ ^ 2 * (k : ℝ) ^ 4 / (m : ℝ) ^ 2 ≤ C0 ^ 2 := hmul
    have hx_div : 2 * μ ^ 2 * (k : ℝ) ^ 4 / (m : ℝ) ^ 2 =
        2 * (μ ^ 2 * (k : ℝ) ^ 4 / (m : ℝ) ^ 2) := by ring
    rw [hx_div]
    linarith
  have hsum_term : ∑ j ∈ Finset.range D,
        lowDegreeSeriesTerm m k μ (j + 1) ≤
      ∑ j ∈ Finset.range D, x ^ (j + 1) / ((j + 1).factorial : ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjD : j < D := Finset.mem_range.mp hj
    have hd1 : 1 ≤ j + 1 := by omega
    have hdD : j + 1 ≤ D := by omega
    simpa [x] using hterm (j + 1) hd1 hdD
  have hshift : ∑ j ∈ Finset.range D, x ^ (j + 1) / ((j + 1).factorial : ℝ) =
      (∑ d ∈ Finset.range (D + 1), x ^ d / (d.factorial : ℝ)) - 1 := by
    rw [Finset.sum_range_succ']
    have h0 : x ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by simp
    rw [h0]
    ring
  have hexp_sum := Real.sum_le_exp_of_nonneg hx0 (D + 1)
  have hsum_le : ∑ j ∈ Finset.range D,
        lowDegreeSeriesTerm m k μ (j + 1) ≤ Real.exp (2 * C0 ^ 2) := by
    calc
      ∑ j ∈ Finset.range D, lowDegreeSeriesTerm m k μ (j + 1)
          ≤ ∑ j ∈ Finset.range D, x ^ (j + 1) / ((j + 1).factorial : ℝ) := hsum_term
      _ = (∑ d ∈ Finset.range (D + 1), x ^ d / (d.factorial : ℝ)) - 1 := hshift
      _ ≤ Real.exp x - 1 := by linarith [hexp_sum]
      _ ≤ Real.exp (2 * C0 ^ 2) := by
        have hexp_mono := Real.exp_le_exp.mpr hx_le
        linarith
  unfold lowDegreeSeries
  linarith

lemma lemma4_lowDegree_bound_ii {k : ℕ → ℕ} {μ : ℕ → ℝ} {δ ε C0 : ℝ}
    (hm2 : ∀ᶠ m in atTop, 2 ≤ m)
    (hkm : ∀ᶠ m in atTop, k m ≤ m)
    (hk2 : ∀ᶠ m in atTop, 2 ≤ k m)
    (hδ0 : 0 < δ) (hε0 : 0 < ε) (hεδ : ε < δ) (hδ1 : δ < 1)
    (hC0 : 0 < C0)
    (hμ0 : ∀ᶠ m in atTop, 0 ≤ μ m)
    (hreg : ∀ᶠ m : ℕ in atTop,
      (Real.log (m : ℝ)) ^ (1 + δ) ≤ (k m : ℝ) ^ 2 / (m : ℝ))
    (hμ : ∀ᶠ m in atTop, μ m ≤ C0 * (m : ℝ) / (k m : ℝ) ^ 2) :
    ∃ Cb : ℝ, 1 < Cb ∧ ∀ᶠ m in atTop,
      lowDegreeSecondMoment m (k m) (μ m)
        (Nat.floor ((Real.log (m : ℝ)) ^ (1 + ε))) ≤ Cb := by
  have hlog1 : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have ht : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop 1
  have hlog_ratio : ∀ᶠ m : ℕ in atTop,
      (Real.log (m : ℝ)) ^ (ε - δ) ≤ 1 := by
    have hc : 0 < δ - ε := by linarith
    have hℓ : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ (δ - ε)) atTop atTop :=
      (tendsto_rpow_atTop hc).comp hℓ
    have hev : ∀ᶠ m : ℕ in atTop, 1 ≤ (Real.log (m : ℝ)) ^ (δ - ε) :=
      hpow.eventually_ge_atTop 1
    filter_upwards [hev, hlog1] with m hm hℓ1
    have hneg : (Real.log (m : ℝ)) ^ (ε - δ) =
        ((Real.log (m : ℝ)) ^ (δ - ε))⁻¹ := by
      rw [show ε - δ = -(δ - ε) by ring, Real.rpow_neg (by linarith)]
    rw [hneg]
    exact inv_le_one_of_one_le₀ hm
  let Cb : ℝ := 2 + Real.exp (2 * C0 ^ 2)
  refine ⟨Cb, ?_, ?_⟩
  · dsimp [Cb]
    linarith [Real.exp_pos (2 * C0 ^ 2)]
  filter_upwards [hm2, hkm, hk2, hμ0, hlog1, hlog_ratio, hreg, hμ]
    with m hm2_m hkm_m hk2_m hμ0_m hlog1_m hratio_m hreg_m hμ_m
  have hm0 : 0 < m := by omega
  have hmpos : 0 < (m : ℝ) := by positivity
  have hk0 : 0 < k m := by omega
  have hkpos : 0 < (k m : ℝ) := by positivity
  let ℓ : ℝ := Real.log (m : ℝ)
  have hℓpos : 0 < ℓ := by
    dsimp [ℓ]
    linarith
  let D : ℕ := Nat.floor (ℓ ^ (1 + ε))
  have hDpos_real : 0 < ℓ ^ (1 + ε) := Real.rpow_pos_of_pos hℓpos _
  have hD_le : (D : ℝ) ≤ ℓ ^ (1 + ε) := Nat.floor_le hDpos_real.le
  have hsmall : ∀ d, 1 ≤ d → d ≤ D →
      0 ≤ (d : ℝ) * (m : ℝ) / (k m : ℝ) ^ 2 ∧
        (d : ℝ) * (m : ℝ) / (k m : ℝ) ^ 2 ≤ 1 := by
    intro d hd hdD
    have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
    have hbase0 : 0 ≤ (d : ℝ) * (m : ℝ) / (k m : ℝ) ^ 2 := by positivity
    refine ⟨hbase0, ?_⟩
    have hdD' : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdD
    have hk2pos : 0 < (k m : ℝ) ^ 2 := by positivity
    have hreg_pos : 0 < ℓ ^ (1 + δ) := Real.rpow_pos_of_pos hℓpos _
    have hratio_le : (m : ℝ) / (k m : ℝ) ^ 2 ≤ (ℓ ^ (1 + δ))⁻¹ := by
      have h1 : 1 / ((k m : ℝ) ^ 2 / (m : ℝ)) = (m : ℝ) / (k m : ℝ) ^ 2 := by
        field_simp [ne_of_gt hk2pos, ne_of_gt hmpos]
      rw [← h1]
      simpa [one_div] using one_div_le_one_div_of_le hreg_pos hreg_m
    calc
      (d : ℝ) * (m : ℝ) / (k m : ℝ) ^ 2
          = (d : ℝ) * ((m : ℝ) / (k m : ℝ) ^ 2) := by ring
      _ ≤ (D : ℝ) * ((m : ℝ) / (k m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hdD' (by positivity)
      _ ≤ ℓ ^ (1 + ε) * ((m : ℝ) / (k m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hD_le (by positivity)
      _ ≤ ℓ ^ (1 + ε) * ((ℓ ^ (1 + δ))⁻¹) :=
            mul_le_mul_of_nonneg_left hratio_le (Real.rpow_nonneg hℓpos.le _)
      _ = ℓ ^ (ε - δ) := by
        rw [← Real.rpow_neg hℓpos.le (1 + δ), ← Real.rpow_add hℓpos]
        congr 1
        ring
      _ ≤ 1 := hratio_m
  have hseries_le := lowDegreeSeries_le_exp_of_case2 hm0 hk0 hμ0_m hC0.le hμ_m hsmall
  have hdeg_le := lowDegreeSecondMoment_le_series (D := D) hm0 hkm_m hk2_m (μ m)
  calc
    lowDegreeSecondMoment m (k m) (μ m) D
        ≤ lowDegreeSeries m (k m) (μ m) D := hdeg_le
    _ ≤ 1 + Real.exp (2 * C0 ^ 2) := hseries_le
    _ ≤ Cb := by dsimp [Cb]; linarith


/-! ## Proposition 2: outlier, average, and scan tests -/

lemma product_centered_hasSubgaussianMGF {m : ℕ} (a : Edge m → ℝ) (e : Edge m) :
    HasSubgaussianMGF (fun y : Observation m => y e - a e) 1
      (Measure.pi (fun e : Edge m => gaussianReal (a e) 1)) := by
  have hmp := measurePreserving_eval (μ := fun e : Edge m => gaussianReal (a e) 1) e
  have hmap : (Measure.pi (fun e : Edge m => gaussianReal (a e) 1)).map
      (fun y : Observation m => y e) = gaussianReal (a e) 1 := hmp.map_eq
  have hbase : HasSubgaussianMGF (fun x : ℝ => x - a e) 1
      (Measure.map (fun y : Observation m => y e)
        (Measure.pi (fun e : Edge m => gaussianReal (a e) 1))) := by
    rw [hmap]
    exact gaussianReal_hasSubgaussianMGF_center (a e)
  exact HasSubgaussianMGF.of_map (μ := Measure.pi (fun e : Edge m => gaussianReal (a e) 1))
    (Y := fun y : Observation m => y e) (X := fun x : ℝ => x - a e)
    (measurable_pi_apply e).aemeasurable hbase

lemma iIndep_eval_product {m : ℕ} (a : Edge m → ℝ) :
    iIndepFun (fun (e : Edge m) (y : Observation m) => y e)
      (Measure.pi (fun e : Edge m => gaussianReal (a e) 1)) := by
  simpa using (iIndepFun_pi
    (μ := fun e : Edge m => gaussianReal (a e) 1)
    (X := fun _ => id) (mX := fun _ => aemeasurable_id))

lemma sum_centered_hasSubgaussianMGF {m : ℕ} (a : Edge m → ℝ)
    (S : Finset (Edge m)) :
    HasSubgaussianMGF
      (fun y : Observation m => ∑ e ∈ S, (y e - a e))
      (S.card : ℝ≥0)
      (Measure.pi (fun e : Edge m => gaussianReal (a e) 1)) := by
  have hcent : iIndepFun (fun (e : Edge m) (y : Observation m) => y e - a e)
      (Measure.pi (fun e : Edge m => gaussianReal (a e) 1)) :=
    (iIndep_eval_product a).comp (fun e x => x - a e) (fun _ => measurable_id.sub measurable_const)
  have h := HasSubgaussianMGF.sum_of_iIndepFun hcent (c := fun _ => (1 : ℝ≥0))
    (s := S) (fun e _ => product_centered_hasSubgaussianMGF a e)
  simpa using h

lemma sum_centered_upper_tail {m : ℕ} (a : Edge m → ℝ) (S : Finset (Edge m))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun e : Edge m => gaussianReal (a e) 1)).real
      {y : Observation m | ε ≤ ∑ e ∈ S, (y e - a e)}
      ≤ Real.exp (-ε ^ 2 / (2 * (S.card : ℝ))) := by
  have h := (sum_centered_hasSubgaussianMGF a S).measure_ge_le hε
  simpa using h

lemma sum_centered_lower_tail {m : ℕ} (a : Edge m → ℝ) (S : Finset (Edge m))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun e : Edge m => gaussianReal (a e) 1)).real
      {y : Observation m | ∑ e ∈ S, (y e - a e) ≤ -ε}
      ≤ Real.exp (-ε ^ 2 / (2 * (S.card : ℝ))) := by
  have h := (sum_centered_hasSubgaussianMGF a S).neg.measure_ge_le hε
  have hset : {y : Observation m | ∑ e ∈ S, (y e - a e) ≤ -ε} =
      {y : Observation m | ε ≤ -(∑ e ∈ S, (y e - a e))} := by
    ext y
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  simpa using h

lemma single_lower_tail {m : ℕ} (a : Edge m → ℝ) (e : Edge m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun e : Edge m => gaussianReal (a e) 1)).real
      {y : Observation m | y e - a e ≤ -ε}
      ≤ Real.exp (-ε ^ 2 / 2) := by
  have h := (product_centered_hasSubgaussianMGF a e).neg.measure_ge_le hε
  have hset : {y : Observation m | y e - a e ≤ -ε} =
      {y : Observation m | ε ≤ -(y e - a e)} := by
    ext y
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  simpa using h

lemma single_upper_tail {m : ℕ} (a : Edge m → ℝ) (e : Edge m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun e : Edge m => gaussianReal (a e) 1)).real
      {y : Observation m | ε ≤ y e - a e}
      ≤ Real.exp (-ε ^ 2 / 2) := by
  have h := (product_centered_hasSubgaussianMGF a e).measure_ge_le hε
  simpa using h

lemma mixtureMeasure_real_apply {m k : ℕ} (μ : ℝ) (s : Set (Observation m)) :
    (mixtureMeasure m k μ).real s =
      ((kVertexSets m k).card : ℝ)⁻¹ *
        ∑ V ∈ kVertexSets m k, (conditionalMeasure V μ).real s := by
  classical
  rw [mixtureMeasure, measureReal_def, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul]
  have hof : (ENNReal.ofReal ((kVertexSets m k).card : ℝ)⁻¹).toReal =
      ((kVertexSets m k).card : ℝ)⁻¹ := by
    exact ENNReal.toReal_ofReal (by positivity)
  rw [hof]
  congr 1
  simp only [measureReal_def]
  rw [Measure.coe_finset_sum, Finset.sum_apply, ENNReal.toReal_sum]
  · intro V hV
    haveI : IsProbabilityMeasure (conditionalMeasure V μ) := conditionalMeasure_isProbability V μ
    simp

lemma cliqueEdges_univ (m : ℕ) :
    cliqueEdges (Finset.univ : Finset (Fin m)) = Finset.univ := by
  classical
  ext e
  simp only [Finset.mem_univ, iff_true]
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ a b =>
      rw [mem_cliqueEdges, mk_mem_offDiag_image_iff]
      rw [Sym2.mk_isDiag_iff] at hz
      simp [hz]

lemma card_edge_univ (m : ℕ) :
    Fintype.card (Edge m) = Nat.choose m 2 := by
  classical
  rw [← Finset.card_univ, ← cliqueEdges_univ m, card_cliqueEdges]
  simp

lemma sum_cliqueMean {m : ℕ} (V : Finset (Fin m)) (μ : ℝ) :
    ∑ e : Edge m, cliqueMean V μ e = μ * (cliqueEdges V).card := by
  classical
  unfold cliqueMean
  rw [Finset.sum_ite_mem]
  simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

noncomputable def outlierTest (m : ℕ) (t : ℝ) : MeasurableTest m where
  toFun y := decide (∃ e : Edge m, t < y e)
  measurable_toFun := by
    apply measurable_to_bool
    have hset : (fun y : Observation m => decide (∃ e : Edge m, t < y e)) ⁻¹' {true} =
        ⋃ e : Edge m, {y : Observation m | t < y e} := by
      ext y
      simp
    rw [hset]
    exact MeasurableSet.iUnion (fun e =>
      measurableSet_lt measurable_const (measurable_pi_apply e))

noncomputable def averageTest (m : ℕ) (t : ℝ) : MeasurableTest m where
  toFun y := decide (t < ∑ e : Edge m, y e)
  measurable_toFun := by
    apply measurable_to_bool
    have hset : (fun y : Observation m => decide (t < ∑ e : Edge m, y e)) ⁻¹' {true} =
        {y : Observation m | t < ∑ e : Edge m, y e} := by
      ext y
      simp
    rw [hset]
    exact measurableSet_lt measurable_const
      (Finset.measurable_fun_sum Finset.univ (fun e _ => measurable_pi_apply e))

noncomputable def scanTest (m k : ℕ) (t : ℝ) : MeasurableTest m where
  toFun y := decide (∃ V ∈ kVertexSets m k, t < ∑ e ∈ cliqueEdges V, y e)
  measurable_toFun := by
    apply measurable_to_bool
    have hset : (fun y : Observation m =>
          decide (∃ V ∈ kVertexSets m k, t < ∑ e ∈ cliqueEdges V, y e)) ⁻¹' {true} =
        ⋃ V ∈ kVertexSets m k, {y : Observation m | t < ∑ e ∈ cliqueEdges V, y e} := by
      ext y
      simp
    rw [hset]
    exact Finset.measurableSet_biUnion (kVertexSets m k) (fun V hV =>
      measurableSet_lt measurable_const
        (Finset.measurable_fun_sum (cliqueEdges V) (fun e _ => measurable_pi_apply e)))

lemma outlierTest_null_le {m : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (nullMeasure m).real {y : Observation m | (outlierTest m t).toFun y = true} ≤
      (Nat.choose m 2 : ℝ) * Real.exp (-t ^ 2 / 2) := by
  classical
  haveI : IsProbabilityMeasure (nullMeasure m) := nullMeasure_isProbability m
  have htrue : {y : Observation m | (outlierTest m t).toFun y = true} =
      ⋃ e : Edge m, {y : Observation m | t < y e} := by
    ext y
    simp [outlierTest]
  rw [htrue]
  have hle := measureReal_iUnion_fintype_le (μ := nullMeasure m)
    (f := fun e : Edge m => {y : Observation m | t < y e})
  refine hle.trans ?_
  have hterm : ∀ e : Edge m,
      (nullMeasure m).real {y : Observation m | t < y e} ≤ Real.exp (-t ^ 2 / 2) := by
    intro e
    have hsubset : {y : Observation m | t < y e} ⊆ {y : Observation m | t ≤ y e} := by
      intro y hy
      simp only [Set.mem_setOf_eq] at hy ⊢
      exact le_of_lt hy
    have htail : (Measure.pi (fun _ : Edge m => gaussianReal (0 : ℝ) 1)).real
        {y : Observation m | t ≤ y e - 0} ≤ Real.exp (-t ^ 2 / 2) :=
      single_upper_tail (m := m) (a := fun _ => 0) e ht
    have hmono := measureReal_mono (μ := nullMeasure m) hsubset
    have htail' : (nullMeasure m).real {y : Observation m | t ≤ y e} ≤
        Real.exp (-t ^ 2 / 2) := by
      simpa [nullMeasure] using htail
    exact hmono.trans htail'
  calc
    ∑ e : Edge m, (nullMeasure m).real {y : Observation m | t < y e}
        ≤ ∑ _e : Edge m, Real.exp (-t ^ 2 / 2) :=
          Finset.sum_le_sum (fun e _ => hterm e)
    _ = (Fintype.card (Edge m) : ℝ) * Real.exp (-t ^ 2 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ = (Nat.choose m 2 : ℝ) * Real.exp (-t ^ 2 / 2) := by
          rw [card_edge_univ]

lemma cliqueEdges_nonempty_of_mem {m k : ℕ} {V : Finset (Fin m)}
    (hV : V ∈ kVertexSets m k) (hk2 : 2 ≤ k) : (cliqueEdges V).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  have hcard := cliqueEdges_card_of_mem hV
  rw [hempty, Finset.card_empty] at hcard
  have hpos : 0 < Nat.choose k 2 := Nat.choose_pos hk2
  omega

lemma outlierTest_mixture_le {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m) {μ t : ℝ} (htμ : t ≤ μ) :
    (mixtureMeasure m k μ).real {y : Observation m | (outlierTest m t).toFun y = false} ≤
      Real.exp (-(μ - t) ^ 2 / 2) := by
  classical
  rw [mixtureMeasure_real_apply]
  have hcard : 0 < (kVertexSets m k).card := card_kVertexSets_pos hkm
  have hcard_ne : ((kVertexSets m k).card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hcard)
  have hterm : ∀ V ∈ kVertexSets m k,
      (conditionalMeasure V μ).real {y : Observation m | (outlierTest m t).toFun y = false} ≤
        Real.exp (-(μ - t) ^ 2 / 2) := by
    intro V hV
    haveI : IsProbabilityMeasure (conditionalMeasure V μ) := conditionalMeasure_isProbability V μ
    obtain ⟨e0, he0⟩ := cliqueEdges_nonempty_of_mem hV hk2
    have hmean : cliqueMean V μ e0 = μ := by
      simp [cliqueMean, he0]
    have hsubset : {y : Observation m | (outlierTest m t).toFun y = false} ⊆
        {y : Observation m | y e0 - cliqueMean V μ e0 ≤ -(μ - t)} := by
      intro y hy
      simp only [Set.mem_setOf_eq] at hy ⊢
      have hnot : ¬ ∃ e : Edge m, t < y e := by
        simpa [outlierTest] using hy
      have hle : y e0 ≤ t := le_of_not_gt (fun hlt => hnot ⟨e0, hlt⟩)
      rw [hmean]
      linarith
    have hε : 0 ≤ μ - t := sub_nonneg.mpr htμ
    have htail : (Measure.pi (fun e : Edge m => gaussianReal (cliqueMean V μ e) 1)).real
        {y : Observation m | y e0 - cliqueMean V μ e0 ≤ -(μ - t)} ≤
          Real.exp (-(μ - t) ^ 2 / 2) :=
      single_lower_tail (m := m) (a := cliqueMean V μ) e0 hε
    have hmono := measureReal_mono (μ := conditionalMeasure V μ) hsubset
    have htail' : (conditionalMeasure V μ).real
        {y : Observation m | y e0 - cliqueMean V μ e0 ≤ -(μ - t)} ≤
          Real.exp (-(μ - t) ^ 2 / 2) := by
      simpa [conditionalMeasure] using htail
    exact hmono.trans htail' 
  calc
    ((kVertexSets m k).card : ℝ)⁻¹ *
        ∑ V ∈ kVertexSets m k,
          (conditionalMeasure V μ).real {y : Observation m | (outlierTest m t).toFun y = false}
        ≤ ((kVertexSets m k).card : ℝ)⁻¹ *
            ∑ _V ∈ kVertexSets m k, Real.exp (-(μ - t) ^ 2 / 2) := by
          gcongr with V hV
          exact hterm V hV
    _ = Real.exp (-(μ - t) ^ 2 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp [hcard_ne]

lemma outlierTest_risk_le {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    {μ t : ℝ} (ht0 : 0 ≤ t) (htμ : t ≤ μ) :
    risk (fun _ => k) (fun _ => μ) m (outlierTest m t) ≤
      (Nat.choose m 2 : ℝ) * Real.exp (-t ^ 2 / 2) +
        Real.exp (-(μ - t) ^ 2 / 2) := by
  unfold risk
  simpa [measureReal_def] using
    add_le_add (outlierTest_null_le (m := m) ht0)
      (outlierTest_mixture_le (m := m) (k := k) hk2 hkm htμ)
lemma averageTest_null_le {m : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (nullMeasure m).real {y : Observation m | (averageTest m t).toFun y = true} ≤
      Real.exp (-t ^ 2 / (2 * (Nat.choose m 2 : ℝ))) := by
  classical
  haveI : IsProbabilityMeasure (nullMeasure m) := nullMeasure_isProbability m
  have hsubset : {y : Observation m | (averageTest m t).toFun y = true} ⊆
      {y : Observation m | t ≤ ∑ e ∈ (Finset.univ : Finset (Edge m)), (y e - 0)} := by
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    have hlt : t < ∑ e : Edge m, y e := by
      simpa [averageTest] using hy
    simpa using le_of_lt hlt
  have htail : (Measure.pi (fun _ : Edge m => gaussianReal (0 : ℝ) 1)).real
      {y : Observation m | t ≤ ∑ e ∈ (Finset.univ : Finset (Edge m)), (y e - 0)} ≤
        Real.exp (-t ^ 2 / (2 * (Finset.univ : Finset (Edge m)).card : ℝ)) :=
    sum_centered_upper_tail (m := m) (a := fun _ => 0) Finset.univ ht
  have hmono := measureReal_mono (μ := nullMeasure m) hsubset
  have htail' : (nullMeasure m).real
      {y : Observation m | t ≤ ∑ e ∈ (Finset.univ : Finset (Edge m)), (y e - 0)} ≤
        Real.exp (-t ^ 2 / (2 * (Finset.univ : Finset (Edge m)).card : ℝ)) := by
    simpa [nullMeasure] using htail
  have hfin := hmono.trans htail'
  rw [Finset.card_univ, card_edge_univ] at hfin
  exact hfin

lemma averageTest_mixture_le {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m) {μ : ℝ} (hμ : 0 ≤ μ) :
    (mixtureMeasure m k μ).real
      {y : Observation m | (averageTest m (μ * (Nat.choose k 2 : ℝ) / 2)).toFun y = false} ≤
      Real.exp (-(μ * (Nat.choose k 2 : ℝ)) ^ 2 / (8 * (Nat.choose m 2 : ℝ))) := by
  classical
  let K : ℝ := (Nat.choose k 2 : ℝ)
  let n : ℝ := (Nat.choose m 2 : ℝ)
  change (mixtureMeasure m k μ).real
      {y : Observation m | (averageTest m (μ * K / 2)).toFun y = false} ≤
      Real.exp (-(μ * K) ^ 2 / (8 * n))
  rw [mixtureMeasure_real_apply]
  have hcard : 0 < (kVertexSets m k).card := card_kVertexSets_pos hkm
  have hcard_ne : ((kVertexSets m k).card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hcard)
  have hkm2 : 2 ≤ m := le_trans hk2 hkm
  have hnpos : 0 < n := by
    dsimp [n]
    exact_mod_cast Nat.choose_pos hkm2
  have hn0 : n ≠ 0 := ne_of_gt hnpos
  have hterm : ∀ V ∈ kVertexSets m k,
      (conditionalMeasure V μ).real
        {y : Observation m | (averageTest m (μ * K / 2)).toFun y = false} ≤
        Real.exp (-(μ * K) ^ 2 / (8 * n)) := by
    intro V hV
    haveI : IsProbabilityMeasure (conditionalMeasure V μ) := conditionalMeasure_isProbability V μ
    have hsubset : {y : Observation m | (averageTest m (μ * K / 2)).toFun y = false} ⊆
        {y : Observation m |
          ∑ e ∈ (Finset.univ : Finset (Edge m)), (y e - cliqueMean V μ e) ≤ -(μ * K / 2)} := by
      intro y hy
      simp only [Set.mem_setOf_eq] at hy ⊢
      have hnot : ¬ (μ * K / 2 < ∑ e : Edge m, y e) := by
        simpa [averageTest] using hy
      have hle : (∑ e : Edge m, y e) ≤ μ * K / 2 := le_of_not_gt hnot
      have hclique_sum : (∑ e ∈ (Finset.univ : Finset (Edge m)), cliqueMean V μ e) = μ * K := by
        have h := sum_cliqueMean V μ
        rw [cliqueEdges_card_of_mem hV] at h
        simpa [K] using h
      have hdiff : (∑ e ∈ (Finset.univ : Finset (Edge m)), (y e - cliqueMean V μ e)) =
          (∑ e : Edge m, y e) - μ * K := by
        rw [Finset.sum_sub_distrib, hclique_sum]
      rw [hdiff]
      linarith
    have hε : 0 ≤ μ * K / 2 := by positivity
    have htail : (Measure.pi (fun e : Edge m => gaussianReal (cliqueMean V μ e) 1)).real
        {y : Observation m |
          ∑ e ∈ (Finset.univ : Finset (Edge m)), (y e - cliqueMean V μ e) ≤ -(μ * K / 2)} ≤
          Real.exp (-(μ * K / 2) ^ 2 / (2 * (Finset.univ : Finset (Edge m)).card : ℝ)) :=
      sum_centered_lower_tail (m := m) (a := cliqueMean V μ) Finset.univ hε
    have hmono := measureReal_mono (μ := conditionalMeasure V μ) hsubset
    have htail' : (conditionalMeasure V μ).real
        {y : Observation m |
          ∑ e ∈ (Finset.univ : Finset (Edge m)), (y e - cliqueMean V μ e) ≤ -(μ * K / 2)} ≤
          Real.exp (-(μ * K / 2) ^ 2 / (2 * (Finset.univ : Finset (Edge m)).card : ℝ)) := by
      simpa [conditionalMeasure] using htail
    have hfin := hmono.trans htail'
    rw [Finset.card_univ, card_edge_univ] at hfin
    have hn0' : (Nat.choose m 2 : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Nat.choose_pos hkm2))
    have hexp_eq : -(μ * K / 2) ^ 2 / (2 * (Nat.choose m 2 : ℝ)) =
        -(μ * K) ^ 2 / (8 * n) := by
      dsimp [n]
      field_simp [hn0']
      ring
    simpa [hexp_eq] using hfin
  calc
    ((kVertexSets m k).card : ℝ)⁻¹ *
        ∑ V ∈ kVertexSets m k,
          (conditionalMeasure V μ).real
            {y : Observation m | (averageTest m (μ * K / 2)).toFun y = false}
        ≤ ((kVertexSets m k).card : ℝ)⁻¹ *
            ∑ _V ∈ kVertexSets m k, Real.exp (-(μ * K) ^ 2 / (8 * n)) := by
          gcongr with V hV
          exact hterm V hV
    _ = Real.exp (-(μ * K) ^ 2 / (8 * n)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp [hcard_ne]

lemma averageTest_risk_le {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m) {μ : ℝ} (hμ : 0 ≤ μ) :
    risk (fun _ => k) (fun _ => μ) m
        (averageTest m (μ * (Nat.choose k 2 : ℝ) / 2)) ≤
      2 * Real.exp (-(μ * (Nat.choose k 2 : ℝ)) ^ 2 /
        (8 * (Nat.choose m 2 : ℝ))) := by
  have hK0 : 0 ≤ (Nat.choose k 2 : ℝ) := by positivity
  unfold risk
  have hnull := averageTest_null_le (m := m) (t := μ * (Nat.choose k 2 : ℝ) / 2) (by positivity)
  have hmix := averageTest_mixture_le (m := m) (k := k) hk2 hkm hμ
  have hnull' : (nullMeasure m).real
      {y : Observation m |
        (averageTest m (μ * (Nat.choose k 2 : ℝ) / 2)).toFun y = true} ≤
      Real.exp (-(μ * (Nat.choose k 2 : ℝ)) ^ 2 /
        (8 * (Nat.choose m 2 : ℝ))) := by
    have hm := hnull
    have hexp : -(μ * (Nat.choose k 2 : ℝ) / 2) ^ 2 / (2 * (Nat.choose m 2 : ℝ)) =
        -(μ * (Nat.choose k 2 : ℝ)) ^ 2 / (8 * (Nat.choose m 2 : ℝ)) := by
      have hm2 : 2 ≤ m := le_trans hk2 hkm
      have hnpos : (Nat.choose m 2 : ℝ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (Nat.choose_pos hm2))
      field_simp [hnpos]
      ring
    simpa [hexp] using hm
  linarith
lemma scanTest_null_le {m k : ℕ} {t : ℝ} (ht : 0 ≤ t) (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    (nullMeasure m).real {y : Observation m | (scanTest m k t).toFun y = true} ≤
      (Nat.choose m k : ℝ) * Real.exp (-t ^ 2 / (2 * (Nat.choose k 2 : ℝ))) := by
  classical
  haveI : IsProbabilityMeasure (nullMeasure m) := nullMeasure_isProbability m
  have htrue : {y : Observation m | (scanTest m k t).toFun y = true} =
      ⋃ V ∈ kVertexSets m k,
        {y : Observation m | t < ∑ e ∈ cliqueEdges V, y e} := by
    ext y
    simp [scanTest]
  rw [htrue]
  have hle := measureReal_biUnion_finset_le (μ := nullMeasure m) (kVertexSets m k)
    (fun V : Finset (Fin m) => {y : Observation m | t < ∑ e ∈ cliqueEdges V, y e})
  refine hle.trans ?_
  have hterm : ∀ V ∈ kVertexSets m k,
      (nullMeasure m).real {y : Observation m | t < ∑ e ∈ cliqueEdges V, y e} ≤
        Real.exp (-t ^ 2 / (2 * (Nat.choose k 2 : ℝ))) := by
    intro V hV
    have hsubset : {y : Observation m | t < ∑ e ∈ cliqueEdges V, y e} ⊆
        {y : Observation m |
          t ≤ ∑ e ∈ cliqueEdges V, (y e - 0)} := by
      intro y hy
      simp only [Set.mem_setOf_eq] at hy ⊢
      simpa using le_of_lt hy
    have htail : (Measure.pi (fun _ : Edge m => gaussianReal (0 : ℝ) 1)).real
        {y : Observation m |
          t ≤ ∑ e ∈ cliqueEdges V, (y e - 0)} ≤
          Real.exp (-t ^ 2 / (2 * (cliqueEdges V).card : ℝ)) :=
      sum_centered_upper_tail (m := m) (a := fun _ => 0) (cliqueEdges V) ht
    have hmono := measureReal_mono (μ := nullMeasure m) hsubset
    have htail' : (nullMeasure m).real
        {y : Observation m | t ≤ ∑ e ∈ cliqueEdges V, (y e - 0)} ≤
          Real.exp (-t ^ 2 / (2 * (cliqueEdges V).card : ℝ)) := by
      simpa [nullMeasure] using htail
    have hfin := hmono.trans htail'
    rw [cliqueEdges_card_of_mem hV] at hfin
    exact hfin
  calc
    ∑ V ∈ kVertexSets m k,
        (nullMeasure m).real {y : Observation m | t < ∑ e ∈ cliqueEdges V, y e}
        ≤ ∑ _V ∈ kVertexSets m k,
            Real.exp (-t ^ 2 / (2 * (Nat.choose k 2 : ℝ))) :=
          Finset.sum_le_sum (fun V hV => hterm V hV)
    _ = ((kVertexSets m k).card : ℝ) *
          Real.exp (-t ^ 2 / (2 * (Nat.choose k 2 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.choose m k : ℝ) *
          Real.exp (-t ^ 2 / (2 * (Nat.choose k 2 : ℝ))) := by
          rw [card_kVertexSets]

lemma scanTest_mixture_le {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    {μ t : ℝ} (ht0 : 0 ≤ t) (htm : t ≤ μ * (Nat.choose k 2 : ℝ)) :
    (mixtureMeasure m k μ).real {y : Observation m | (scanTest m k t).toFun y = false} ≤
      Real.exp (-(μ * (Nat.choose k 2 : ℝ) - t) ^ 2 / (2 * (Nat.choose k 2 : ℝ))) := by
  classical
  let K : ℝ := (Nat.choose k 2 : ℝ)
  change (mixtureMeasure m k μ).real
      {y : Observation m | (scanTest m k t).toFun y = false} ≤
      Real.exp (-(μ * K - t) ^ 2 / (2 * K))
  have hKpos : 0 < K := by
    dsimp [K]
    exact_mod_cast Nat.choose_pos hk2
  have hK0 : K ≠ 0 := ne_of_gt hKpos
  rw [mixtureMeasure_real_apply]
  have hcard : 0 < (kVertexSets m k).card := card_kVertexSets_pos hkm
  have hcard_ne : ((kVertexSets m k).card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hcard)
  have hterm : ∀ V ∈ kVertexSets m k,
      (conditionalMeasure V μ).real {y : Observation m | (scanTest m k t).toFun y = false} ≤
        Real.exp (-(μ * K - t) ^ 2 / (2 * K)) := by
    intro V hV
    haveI : IsProbabilityMeasure (conditionalMeasure V μ) := conditionalMeasure_isProbability V μ
    have hclique_mean : (∑ e ∈ cliqueEdges V, cliqueMean V μ e) = μ * K := by
      calc
        (∑ e ∈ cliqueEdges V, cliqueMean V μ e) = ∑ _e ∈ cliqueEdges V, μ := by
          apply Finset.sum_congr rfl
          intro e he
          simp [cliqueMean, he]
        _ = (cliqueEdges V).card * μ := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = μ * K := by
          rw [cliqueEdges_card_of_mem hV]
          dsimp [K]
          ring
    have hsubset : {y : Observation m | (scanTest m k t).toFun y = false} ⊆
        {y : Observation m |
          ∑ e ∈ cliqueEdges V, (y e - cliqueMean V μ e) ≤ -(μ * K - t)} := by
      intro y hy
      simp only [Set.mem_setOf_eq] at hy ⊢
      have hnot : ¬ ∃ W ∈ kVertexSets m k, t < ∑ e ∈ cliqueEdges W, y e := by
        simpa [scanTest] using hy
      have hle : (∑ e ∈ cliqueEdges V, y e) ≤ t := by
        by_contra hgt
        exact hnot ⟨V, hV, lt_of_not_ge hgt⟩
      have hdiff : (∑ e ∈ cliqueEdges V, (y e - cliqueMean V μ e)) =
          (∑ e ∈ cliqueEdges V, y e) - μ * K := by
        rw [Finset.sum_sub_distrib, hclique_mean]
      rw [hdiff]
      linarith
    have hε : 0 ≤ μ * K - t := sub_nonneg.mpr htm
    have htail : (Measure.pi (fun e : Edge m => gaussianReal (cliqueMean V μ e) 1)).real
        {y : Observation m |
          ∑ e ∈ cliqueEdges V, (y e - cliqueMean V μ e) ≤ -(μ * K - t)} ≤
          Real.exp (-(μ * K - t) ^ 2 / (2 * (cliqueEdges V).card : ℝ)) :=
      sum_centered_lower_tail (m := m) (a := cliqueMean V μ) (cliqueEdges V) hε
    have hmono := measureReal_mono (μ := conditionalMeasure V μ) hsubset
    have htail' : (conditionalMeasure V μ).real
        {y : Observation m |
          ∑ e ∈ cliqueEdges V, (y e - cliqueMean V μ e) ≤ -(μ * K - t)} ≤
          Real.exp (-(μ * K - t) ^ 2 / (2 * (cliqueEdges V).card : ℝ)) := by
      simpa [conditionalMeasure] using htail
    have hfin := hmono.trans htail'
    rw [cliqueEdges_card_of_mem hV] at hfin
    -- hfin exponent uses m.choose? no k.choose; K let should unfold
    simpa [K] using hfin
  calc
    ((kVertexSets m k).card : ℝ)⁻¹ *
        ∑ V ∈ kVertexSets m k,
          (conditionalMeasure V μ).real {y : Observation m | (scanTest m k t).toFun y = false}
        ≤ ((kVertexSets m k).card : ℝ)⁻¹ *
            ∑ _V ∈ kVertexSets m k, Real.exp (-(μ * K - t) ^ 2 / (2 * K)) := by
          gcongr with V hV
          exact hterm V hV
    _ = Real.exp (-(μ * K - t) ^ 2 / (2 * K)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp [hcard_ne]

lemma scanTest_risk_le {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    {μ t : ℝ} (ht0 : 0 ≤ t) (htm : t ≤ μ * (Nat.choose k 2 : ℝ)) :
    risk (fun _ => k) (fun _ => μ) m (scanTest m k t) ≤
      (Nat.choose m k : ℝ) * Real.exp (-t ^ 2 / (2 * (Nat.choose k 2 : ℝ))) +
        Real.exp (-(μ * (Nat.choose k 2 : ℝ) - t) ^ 2 / (2 * (Nat.choose k 2 : ℝ))) := by
  unfold risk
  exact add_le_add (scanTest_null_le (m := m) (k := k) ht0 hk2 hkm)
    (scanTest_mixture_le (m := m) (k := k) hk2 hkm ht0 htm)
lemma exp_neg_log_eq_inv {x : ℝ} (hx : 0 < x) :
    Real.exp (-Real.log x) = x⁻¹ := by
  rw [Real.exp_neg, Real.exp_log hx]

lemma proposition2_outlier {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    {δ μ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 ≤ μ)
    (hμ : μ ≥ Real.sqrt (2 * Real.log (2 * (Nat.choose m 2 : ℝ) / δ)) +
      Real.sqrt (2 * Real.log (2 / δ))) :
    let t : ℝ := Real.sqrt (2 * Real.log (2 * (Nat.choose m 2 : ℝ) / δ))
    risk (fun _ => k) (fun _ => μ) m (outlierTest m t) ≤ δ := by
  classical
  intro t
  have hm2 : 2 ≤ m := le_trans hk2 hkm
  have hnpos : 0 < (Nat.choose m 2 : ℝ) := by exact_mod_cast Nat.choose_pos hm2
  have hn1 : (1 : ℝ) ≤ (Nat.choose m 2 : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hm2)
  have harg1 : 1 ≤ 2 * (Nat.choose m 2 : ℝ) / δ := by
    rw [one_le_div hδ0]
    nlinarith
  have harg1pos : 0 < 2 * (Nat.choose m 2 : ℝ) / δ := by positivity
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = 2 * Real.log (2 * (Nat.choose m 2 : ℝ) / δ) := by
    dsimp [t]
    rw [Real.sq_sqrt]
    have hlog0 : 0 ≤ Real.log (2 * (Nat.choose m 2 : ℝ) / δ) := Real.log_nonneg harg1
    positivity
  let B : ℝ := Real.sqrt (2 * Real.log (2 / δ))
  have hB2 : B ^ 2 = 2 * Real.log (2 / δ) := by
    dsimp [B]
    rw [Real.sq_sqrt]
    have harg2 : 1 ≤ 2 / δ := by
      rw [one_le_div hδ0]
      linarith
    have hlog0 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg harg2
    positivity
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have htμ : t ≤ μ := by
    dsimp [t, B] at hμ ⊢
    linarith
  have hdev : B ≤ μ - t := by
    dsimp [t, B] at hμ ⊢
    linarith
  have hrootle := outlierTest_risk_le (m := m) (k := k) hk2 hkm ht0 htμ
  refine hrootle.trans ?_
  have hnull_eq : (Nat.choose m 2 : ℝ) * Real.exp (-t ^ 2 / 2) = δ / 2 := by
    have hhalf : -t ^ 2 / 2 = -Real.log (2 * (Nat.choose m 2 : ℝ) / δ) := by
      rw [ht_sq]
      ring
    rw [hhalf, exp_neg_log_eq_inv harg1pos]
    field_simp [ne_of_gt hnpos, ne_of_gt hδ0]
  have halt_le : Real.exp (-(μ - t) ^ 2 / 2) ≤ δ / 2 := by
    have harg2 : 1 ≤ 2 / δ := by
      rw [one_le_div hδ0]
      linarith
    have hlog20 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg harg2
    have hlog2pos : 0 < 2 / δ := by positivity
    have hsq : B ^ 2 ≤ (μ - t) ^ 2 := pow_le_pow_left₀ hB0 hdev 2
    have hexp_arg : -(μ - t) ^ 2 / 2 ≤ -Real.log (2 / δ) := by
      have hdiv : B ^ 2 / 2 ≤ (μ - t) ^ 2 / 2 :=
        div_le_div_of_nonneg_right hsq (by norm_num)
      have hBdiv : B ^ 2 / 2 = Real.log (2 / δ) := by
        rw [hB2]
        ring
      nlinarith
    calc
      Real.exp (-(μ - t) ^ 2 / 2) ≤ Real.exp (-Real.log (2 / δ)) :=
        Real.exp_le_exp.mpr hexp_arg
      _ = (2 / δ)⁻¹ := exp_neg_log_eq_inv hlog2pos
      _ = δ / 2 := by field_simp [ne_of_gt hδ0]
  linarith

lemma proposition2_average {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    {δ μ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 ≤ μ)
    (hμ : μ ≥ Real.sqrt (8 * (Nat.choose m 2 : ℝ) /
      (Nat.choose k 2 : ℝ) ^ 2 * Real.log (2 / δ))) :
    risk (fun _ => k) (fun _ => μ) m
        (averageTest m (μ * (Nat.choose k 2 : ℝ) / 2)) ≤ δ := by
  classical
  have hm2 : 2 ≤ m := le_trans hk2 hkm
  have hnpos : 0 < (Nat.choose m 2 : ℝ) := by exact_mod_cast Nat.choose_pos hm2
  have hKpos_nat : 0 < Nat.choose k 2 := Nat.choose_pos hk2
  have hKpos : 0 < (Nat.choose k 2 : ℝ) := by exact_mod_cast hKpos_nat
  have harg2 : 1 ≤ 2 / δ := by
    rw [one_le_div hδ0]
    linarith
  have hlog20 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg harg2
  have hbase0 : 0 ≤ 8 * (Nat.choose m 2 : ℝ) /
      (Nat.choose k 2 : ℝ) ^ 2 * Real.log (2 / δ) := by positivity
  have hμ_sq : 8 * (Nat.choose m 2 : ℝ) /
      (Nat.choose k 2 : ℝ) ^ 2 * Real.log (2 / δ) ≤ μ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hμ 2
    simpa [Real.sq_sqrt hbase0] using hsq
  have hexp_arg : Real.log (2 / δ) ≤ μ ^ 2 * (Nat.choose k 2 : ℝ) ^ 2 /
      (8 * (Nat.choose m 2 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hμ_sq
      (by positivity : 0 ≤ (Nat.choose k 2 : ℝ) ^ 2 / (8 * (Nat.choose m 2 : ℝ)))
    have hleft : (8 * (Nat.choose m 2 : ℝ) / (Nat.choose k 2 : ℝ) ^ 2 *
          Real.log (2 / δ)) *
        ((Nat.choose k 2 : ℝ) ^ 2 / (8 * (Nat.choose m 2 : ℝ))) = Real.log (2 / δ) := by
      field_simp [ne_of_gt hnpos, ne_of_gt hKpos]
    rw [hleft] at hmul
    simpa [mul_div_assoc] using hmul
  have hr := averageTest_risk_le (m := m) (k := k) hk2 hkm hμ0
  refine hr.trans ?_
  have hexp_le : Real.exp (-(μ * (Nat.choose k 2 : ℝ)) ^ 2 /
      (8 * (Nat.choose m 2 : ℝ))) ≤ δ / 2 := by
    have hneg : -(μ * (Nat.choose k 2 : ℝ)) ^ 2 /
        (8 * (Nat.choose m 2 : ℝ)) ≤ -Real.log (2 / δ) := by
      have heq : -(μ * (Nat.choose k 2 : ℝ)) ^ 2 /
          (8 * (Nat.choose m 2 : ℝ)) =
          -(μ ^ 2 * (Nat.choose k 2 : ℝ) ^ 2 / (8 * (Nat.choose m 2 : ℝ))) := by ring
      rw [heq]
      linarith
    calc
      Real.exp (-(μ * (Nat.choose k 2 : ℝ)) ^ 2 / (8 * (Nat.choose m 2 : ℝ)))
          ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr hneg
      _ = (2 / δ)⁻¹ := exp_neg_log_eq_inv (by positivity)
      _ = δ / 2 := by field_simp [ne_of_gt hδ0]
  linarith
lemma sqrt_div_mul_of_pos {a K : ℝ} (ha : 0 ≤ a) (hK : 0 < K) :
    Real.sqrt (a / K) * K = Real.sqrt (a * K) := by
  have hKne : K ≠ 0 := ne_of_gt hK
  have hKs : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hKs_ne : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  calc
    Real.sqrt (a / K) * K = (Real.sqrt a / Real.sqrt K) * K := by
      rw [Real.sqrt_div ha]
    _ = Real.sqrt a * (K / Real.sqrt K) := by ring
    _ = Real.sqrt a * Real.sqrt K := by
      congr 1
      rw [div_eq_iff hKs_ne]
      simpa [pow_two] using (Real.sq_sqrt hK.le).symm
    _ = Real.sqrt (a * K) := (Real.sqrt_mul ha K).symm

lemma proposition2_scan {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    {δ μ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 ≤ μ)
    (hμ : μ ≥ Real.sqrt (2 * Real.log (Nat.choose m k : ℝ) /
        (Nat.choose k 2 : ℝ)) +
      2 * Real.sqrt (2 * Real.log (2 / δ) / (Nat.choose k 2 : ℝ))) :
    let C : ℝ := (Nat.choose m k : ℝ)
    let K : ℝ := (Nat.choose k 2 : ℝ)
    let t : ℝ := (μ * K + Real.sqrt (2 * K * Real.log C)) / 2
    risk (fun _ => k) (fun _ => μ) m (scanTest m k t) ≤ δ := by
  classical
  intro C K t
  have hm2 : 2 ≤ m := le_trans hk2 hkm
  have hKpos_nat : 0 < Nat.choose k 2 := Nat.choose_pos hk2
  have hKpos : 0 < K := by
    dsimp [K]
    exact_mod_cast hKpos_nat
  have hCpos_nat : 0 < Nat.choose m k := Nat.choose_pos hkm
  have hCpos : 0 < C := by
    dsimp [C]
    exact_mod_cast hCpos_nat
  have hC1 : (1 : ℝ) ≤ C := by
    dsimp [C]
    exact_mod_cast Nat.succ_le_of_lt hCpos_nat
  have hlogC0 : 0 ≤ Real.log C := Real.log_nonneg hC1
  have harg2 : 1 ≤ 2 / δ := by
    rw [one_le_div hδ0]
    linarith
  have hlog2d0 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg harg2
  have hlog2dpos : 0 < 2 / δ := by positivity
  let A : ℝ := Real.sqrt (2 * K * Real.log C)
  let B : ℝ := Real.sqrt (2 * K * Real.log (2 / δ))
  let t' : ℝ := (μ * K + A) / 2
  have ht_eq : t = t' := by
    dsimp [t, t', A]
  rw [ht_eq]
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = 2 * K * Real.log C := by
    dsimp [A]
    rw [Real.sq_sqrt (by positivity)]
  have hB2 : B ^ 2 = 2 * K * Real.log (2 / δ) := by
    dsimp [B]
    rw [Real.sq_sqrt (by positivity)]
  have hsqrt1 : Real.sqrt (2 * Real.log C / K) * K = A := by
    calc
      Real.sqrt (2 * Real.log C / K) * K = Real.sqrt (2 * Real.log C * K) :=
        sqrt_div_mul_of_pos (by positivity) hKpos
      _ = A := by
        dsimp [A]
        congr 1
        ring
  have hsqrt2 : Real.sqrt (2 * Real.log (2 / δ) / K) * K = B := by
    calc
      Real.sqrt (2 * Real.log (2 / δ) / K) * K =
          Real.sqrt (2 * Real.log (2 / δ) * K) :=
        sqrt_div_mul_of_pos (by positivity) hKpos
      _ = B := by
        dsimp [B]
        congr 1
        ring
  have hμ_mul : Real.sqrt (2 * Real.log C / K) * K +
      2 * (Real.sqrt (2 * Real.log (2 / δ) / K) * K) ≤ μ * K := by
    have hmul := mul_le_mul_of_nonneg_right hμ hKpos.le
    calc
      Real.sqrt (2 * Real.log C / K) * K +
          2 * (Real.sqrt (2 * Real.log (2 / δ) / K) * K)
          = (Real.sqrt (2 * Real.log C / K) +
              2 * Real.sqrt (2 * Real.log (2 / δ) / K)) * K := by ring
      _ ≤ μ * K := by
        simpa [C, K] using hmul
  have hABle : A + 2 * B ≤ μ * K := by
    simpa [hsqrt1, hsqrt2] using hμ_mul
  have hA_le : A ≤ μ * K := by linarith
  have hAB_le : A + B ≤ t' := by
    dsimp [t']
    linarith
  have hBdev : B ≤ μ * K - t' := by
    dsimp [t']
    linarith
  have ht0 : 0 ≤ t' := by
    dsimp [t']
    nlinarith [mul_nonneg hμ0 hKpos.le]
  have htm : t' ≤ μ * K := by
    dsimp [t']
    linarith
  have hr := scanTest_risk_le (m := m) (k := k) hk2 hkm ht0 htm
  refine hr.trans ?_
  have hAlt : Real.exp (-(μ * K - t') ^ 2 / (2 * K)) ≤ δ / 2 := by
    have hsq : B ^ 2 ≤ (μ * K - t') ^ 2 := pow_le_pow_left₀ hB0 hBdev 2
    have hBdiv : B ^ 2 / (2 * K) = Real.log (2 / δ) := by
      rw [hB2]
      field_simp [ne_of_gt hKpos]
    have hdiv : B ^ 2 / (2 * K) ≤ (μ * K - t') ^ 2 / (2 * K) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    have hexp_arg : -(μ * K - t') ^ 2 / (2 * K) ≤ -Real.log (2 / δ) := by
      have hrewrite : -(μ * K - t') ^ 2 / (2 * K) =
          -((μ * K - t') ^ 2 / (2 * K)) := by ring
      rw [hrewrite]
      linarith
    calc
      Real.exp (-(μ * K - t') ^ 2 / (2 * K))
          ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr hexp_arg
      _ = (2 / δ)⁻¹ := exp_neg_log_eq_inv hlog2dpos
      _ = δ / 2 := by field_simp [ne_of_gt hδ0]
  have hNull : C * Real.exp (-t' ^ 2 / (2 * K)) ≤ δ / 2 := by
    have hABnonneg : 0 ≤ A + B := add_nonneg hA0 hB0
    have hsq1 : (A + B) ^ 2 ≤ t' ^ 2 := pow_le_pow_left₀ hABnonneg hAB_le 2
    have hsq2 : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by nlinarith
    have hsum_sq : A ^ 2 + B ^ 2 ≤ t' ^ 2 := le_trans hsq2 hsq1
    have hAdiv : A ^ 2 / (2 * K) = Real.log C := by
      rw [hA2]
      field_simp [ne_of_gt hKpos]
    have hBdiv : B ^ 2 / (2 * K) = Real.log (2 / δ) := by
      rw [hB2]
      field_simp [ne_of_gt hKpos]
    have hdiv : (A ^ 2 + B ^ 2) / (2 * K) ≤ t' ^ 2 / (2 * K) :=
      div_le_div_of_nonneg_right hsum_sq (by positivity)
    have hdecomp : (A ^ 2 + B ^ 2) / (2 * K) =
        Real.log C + Real.log (2 / δ) := by
      rw [add_div, hAdiv, hBdiv]
    rw [hdecomp] at hdiv
    have hargC : 0 < C * (2 / δ) := by positivity
    have hlogprod : Real.log (C * (2 / δ)) = Real.log C + Real.log (2 / δ) :=
      Real.log_mul (ne_of_gt hCpos) (ne_of_gt hlog2dpos)
    have hexp_arg : -t' ^ 2 / (2 * K) ≤ -Real.log (C * (2 / δ)) := by
      rw [hlogprod]
      have hrewrite : -t' ^ 2 / (2 * K) = -(t' ^ 2 / (2 * K)) := by ring
      rw [hrewrite]
      linarith
    calc
      C * Real.exp (-t' ^ 2 / (2 * K))
          ≤ C * Real.exp (-Real.log (C * (2 / δ))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hCpos.le
      _ = C * (C * (2 / δ))⁻¹ := by rw [exp_neg_log_eq_inv hargC]
      _ = δ / 2 := by
        field_simp [ne_of_gt hCpos, ne_of_gt hδ0]
  linarith
lemma lowDegreeSeriesTerm_le_unified {m k d : ℕ} {μ : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hμ : 0 ≤ μ) (hd : 1 ≤ d) :
    lowDegreeSeriesTerm m k μ d ≤
      (μ ^ 2 * ((k : ℝ) ^ 2 / (m : ℝ) + (d : ℝ)) ^ 2 / 2) ^ d / (d.factorial : ℝ) := by
  have hmpos : 0 < (m : ℝ) := by positivity
  have hkpos : 0 < (k : ℝ) := by positivity
  have hk2pos : 0 < (k : ℝ) ^ 2 := by positivity
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
  let s : ℝ := (k : ℝ) ^ 2 / (m : ℝ)
  have hs0 : 0 < s := by dsimp [s]; positivity
  let x : ℝ := ((2 * d : ℕ) : ℝ) * (m : ℝ) / (k : ℝ) ^ 2
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hlog_lower : 2 * x / (x + 2) ≤ Real.log (1 + x) :=
    Real.le_log_one_add_of_nonneg hx0
  have hlower_pos : 0 < 2 * x / (x + 2) := by dsimp [x]; positivity
  have hlog_pos : 0 < Real.log (1 + x) := lt_of_lt_of_le hlower_pos hlog_lower
  have hquot_le : (((2 * d : ℕ) : ℝ) / Real.log (1 + x)) ≤ s + (d : ℝ) := by
    have h2dpos : 0 < ((2 * d : ℕ) : ℝ) := by positivity
    calc
      (((2 * d : ℕ) : ℝ) / Real.log (1 + x))
          ≤ (((2 * d : ℕ) : ℝ)) / (2 * x / (x + 2)) := by
            exact div_le_div_of_nonneg_left h2dpos.le hlower_pos hlog_lower
      _ = s + (d : ℝ) := by
            have h2d : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by norm_num
            dsimp [x, s]
            rw [h2d]
            field_simp [ne_of_gt hmpos, ne_of_gt hk2pos]
            ring
  have hcoeff_nonneg : 0 ≤ μ ^ (2 * d) / ((2 : ℝ) ^ d * (d.factorial : ℝ)) := by
    apply div_nonneg
    · exact two_mul_pow_nonneg μ d
    · positivity
  have hpow := pow_le_pow_left₀ (by positivity) hquot_le (2 * d)
  have hbound := mul_le_mul_of_nonneg_left hpow hcoeff_nonneg
  calc
    lowDegreeSeriesTerm m k μ d
        = μ ^ (2 * d) / ((2 : ℝ) ^ d * (d.factorial : ℝ)) *
            (((2 * d : ℕ) : ℝ) / Real.log (1 + x)) ^ (2 * d) := by
          unfold lowDegreeSeriesTerm
          dsimp [x]
    _ ≤ μ ^ (2 * d) / ((2 : ℝ) ^ d * (d.factorial : ℝ)) * (s + (d : ℝ)) ^ (2 * d) := hbound
    _ = (μ ^ 2 * (s + (d : ℝ)) ^ 2 / 2) ^ d / (d.factorial : ℝ) := by
          have hsqpow : (s + (d : ℝ)) ^ (2 * d) = ((s + (d : ℝ)) ^ 2) ^ d := by
            rw [← pow_mul]
          have hmu : μ ^ (2 * d) = (μ ^ 2) ^ d := by rw [pow_mul]
          rw [hsqpow, hmu]
          calc
            (μ ^ 2) ^ d / ((2 : ℝ) ^ d * (d.factorial : ℝ)) *
                ((s + (d : ℝ)) ^ 2) ^ d
                = ((μ ^ 2) ^ d * ((s + (d : ℝ)) ^ 2) ^ d) /
                    ((2 : ℝ) ^ d * (d.factorial : ℝ)) := by ring
            _ = (μ ^ 2 * (s + (d : ℝ)) ^ 2) ^ d /
                    ((2 : ℝ) ^ d * (d.factorial : ℝ)) := by rw [← mul_pow]
            _ = (μ ^ 2 * (s + (d : ℝ)) ^ 2 / 2) ^ d / (d.factorial : ℝ) := by
                  rw [div_pow]
                  field_simp

lemma lowDegreeSeries_le_two_of_unified {m k D : ℕ} {μ : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hμ : 0 ≤ μ)
    (hsmall : ∀ d, 1 ≤ d → d ≤ D →
      μ * ((k : ℝ) ^ 2 / (m : ℝ) + (d : ℝ)) ≤ 1 / 8) :
    lowDegreeSeries m k μ D ≤ 2 := by
  have hterm : ∀ d, 1 ≤ d → d ≤ D →
      lowDegreeSeriesTerm m k μ d ≤ (1 / 128 : ℝ) ^ d := by
    intro d hd hdD
    have h1 := lowDegreeSeriesTerm_le_unified (m := m) (k := k) (d := d) (μ := μ)
      hm hk hμ hd
    have hsm := hsmall d hd hdD
    have hsm0 : 0 ≤ μ * ((k : ℝ) ^ 2 / (m : ℝ) + (d : ℝ)) := by
      apply mul_nonneg hμ
      have : 0 ≤ (k : ℝ) ^ 2 / (m : ℝ) := by positivity
      positivity
    have hsq := pow_le_pow_left₀ hsm0 hsm 2
    have hbase : μ ^ 2 * ((k : ℝ) ^ 2 / (m : ℝ) + (d : ℝ)) ^ 2 / 2 ≤ 1 / 128 := by
      have hrew : μ ^ 2 * ((k : ℝ) ^ 2 / (m : ℝ) + (d : ℝ)) ^ 2 / 2 =
          (μ * ((k : ℝ) ^ 2 / (m : ℝ) + (d : ℝ))) ^ 2 / 2 := by ring
      rw [hrew]
      nlinarith
    have hbase0 : 0 ≤ μ ^ 2 * ((k : ℝ) ^ 2 / (m : ℝ) + (d : ℝ)) ^ 2 / 2 := by positivity
    have hpow := pow_le_pow_left₀ hbase0 hbase d
    have hfact1 : (1 : ℝ) ≤ (d.factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hpow_nonneg : 0 ≤ (1 / 128 : ℝ) ^ d := by positivity
    calc
      lowDegreeSeriesTerm m k μ d
          ≤ (μ ^ 2 * ((k : ℝ) ^ 2 / (m : ℝ) + (d : ℝ)) ^ 2 / 2) ^ d /
              (d.factorial : ℝ) := h1
      _ ≤ (1 / 128 : ℝ) ^ d / (d.factorial : ℝ) :=
          div_le_div_of_nonneg_right hpow (by positivity)
      _ ≤ (1 / 128 : ℝ) ^ d := div_le_self hpow_nonneg hfact1
  unfold lowDegreeSeries
  have hsum : ∑ j ∈ Finset.range D, lowDegreeSeriesTerm m k μ (j + 1) ≤
      ∑ j ∈ Finset.range D, (1 / 128 : ℝ) ^ (j + 1) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjD : j < D := Finset.mem_range.mp hj
    exact hterm (j + 1) (by omega) (by omega)
  have hgeom : ∑ j ∈ Finset.range D, (1 / 128 : ℝ) ^ (j + 1) ≤ 1 :=
    geom_shift_sum_le_one (by norm_num) (by norm_num) D
  linarith [hsum.trans hgeom]

lemma integral_mixtureDensity_sq_le_exp_unified {m k : ℕ} {μ : ℝ}
    (hm : 0 < m) (hkm : k ≤ m) (hk2 : 2 ≤ k)
    (hμ0 : 0 ≤ μ)
    (hz : μ ^ 2 * (k : ℝ) ≤ 1)
    (hsz : ((k : ℝ) ^ 3 / (m : ℝ) ^ 2) * (μ ^ 2 * (k : ℝ)) ≤ 1) :
    ∫ y : Observation m, (mixtureDensity m k μ y) ^ 2 ∂(nullMeasure m) ≤
      Real.exp (Real.exp 1 / 2) := by
  have hz0 : 0 ≤ μ ^ 2 * (k : ℝ) := by positivity
  have hdiff := exp_sub_one_le_mul_exp hz0
  have hxexp : Real.exp (μ ^ 2 * (k : ℝ)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hz
  have hprod : ((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
      (Real.exp (μ ^ 2 * (k : ℝ)) - 1) ≤ Real.exp 1 / 2 := by
    have hstep1 : ((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
        (Real.exp (μ ^ 2 * (k : ℝ)) - 1) ≤
        ((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
          ((μ ^ 2 * (k : ℝ)) * Real.exp (μ ^ 2 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hrebuild : ((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
          ((μ ^ 2 * (k : ℝ)) * Real.exp (μ ^ 2 * (k : ℝ))) =
        (((k : ℝ) ^ 3 / (m : ℝ) ^ 2) * (μ ^ 2 * (k : ℝ))) *
          Real.exp (μ ^ 2 * (k : ℝ)) / 2 := by
      field_simp [ne_of_gt hm]
    have hsz0 : 0 ≤ ((k : ℝ) ^ 3 / (m : ℝ) ^ 2) * (μ ^ 2 * (k : ℝ)) := by positivity
    have hstep2 : (((k : ℝ) ^ 3 / (m : ℝ) ^ 2) * (μ ^ 2 * (k : ℝ))) *
          Real.exp (μ ^ 2 * (k : ℝ)) / 2 ≤ Real.exp 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hsz
        (Real.exp_pos (μ ^ 2 * (k : ℝ))).le
      have h2 := mul_le_mul_of_nonneg_left hxexp zero_le_one
      nlinarith
    calc
      ((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
          (Real.exp (μ ^ 2 * (k : ℝ)) - 1)
          ≤ ((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
              ((μ ^ 2 * (k : ℝ)) * Real.exp (μ ^ 2 * (k : ℝ))) := hstep1
      _ = (((k : ℝ) ^ 3 / (m : ℝ) ^ 2) * (μ ^ 2 * (k : ℝ))) *
              Real.exp (μ ^ 2 * (k : ℝ)) / 2 := hrebuild
      _ ≤ Real.exp 1 / 2 := hstep2
  calc
    ∫ y : Observation m, (mixtureDensity m k μ y) ^ 2 ∂(nullMeasure m)
        ≤ Real.exp (((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
            (Real.exp (μ ^ 2 * (k : ℝ)) - 1)) :=
          integral_mixtureDensity_sq_le_exp hm hkm hk2 μ
    _ ≤ Real.exp (Real.exp 1 / 2) := Real.exp_le_exp.mpr hprod

/-! ## Asymptotic helpers -/

lemma tendsto_log_rpow_mul_rpow_neg {r c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ r * (m : ℝ) ^ (-c)) atTop (nhds 0) := by
  have hoo : (fun x : ℝ => Real.log x ^ r) =o[atTop] (fun x : ℝ => x ^ c) :=
    isLittleO_log_rpow_rpow_atTop r hc
  have hcomp := hoo.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop)
  have hdiv := hcomp.tendsto_div_nhds_zero
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  simp only [Function.comp_apply]
  rw [Real.rpow_neg hmpos.le c]
  rw [div_eq_mul_inv]

lemma eventually_const_mul_rpow_neg_mul_log_rpow_le
    {C r c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      C * (m : ℝ) ^ (-c) * (Real.log (m : ℝ)) ^ r ≤ ε := by
  have hlim := (tendsto_log_rpow_mul_rpow_neg (r := r) (c := c) hc).const_mul C
  have hlim0 : Tendsto (fun m : ℕ =>
      C * ((Real.log (m : ℝ)) ^ r * (m : ℝ) ^ (-c))) atTop (nhds 0) := by
    simpa using hlim
  have hev := hlim0.eventually (Iio_mem_nhds hε)
  filter_upwards [hev] with m hm
  calc
    C * (m : ℝ) ^ (-c) * (Real.log (m : ℝ)) ^ r
        = C * ((Real.log (m : ℝ)) ^ r * (m : ℝ) ^ (-c)) := by ring
    _ ≤ ε := le_of_lt hm

lemma eventually_const_mul_rpow_neg_le {C c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, C * (m : ℝ) ^ (-c) ≤ ε := by
  have hbase : Tendsto (fun m : ℕ => (m : ℝ) ^ (-c)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop hc).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop)
  have hlim0 : Tendsto (fun m : ℕ => C * (m : ℝ) ^ (-c)) atTop (nhds 0) := by
    simpa using hbase.const_mul C
  exact (hlim0.eventually (Iio_mem_nhds hε)).mono (fun m hm => le_of_lt hm)

lemma eventually_const_sqrt_log_le_rpow {A c : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    ∀ᶠ m : ℕ in atTop, A * Real.sqrt (Real.log (m : ℝ)) ≤ (m : ℝ) ^ c := by
  have hc2 : 0 < c / 2 := by linarith
  have hoo : (fun x : ℝ => Real.log x ^ (1 / 2 : ℝ)) =o[atTop]
      (fun x : ℝ => x ^ (c / 2)) :=
    isLittleO_log_rpow_rpow_atTop (1 / 2) hc2
  have hcomp := hoo.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop)
  have hle := hcomp.eventuallyLE
  have hpow_top : Tendsto (fun m : ℕ => (m : ℝ) ^ (c / 2)) atTop atTop :=
    (tendsto_rpow_atTop hc2).comp tendsto_natCast_atTop_atTop
  have hAev : ∀ᶠ m : ℕ in atTop, A ≤ (m : ℝ) ^ (c / 2) :=
    hpow_top.eventually_ge_atTop A
  filter_upwards [hle, hAev, eventually_ge_atTop (1 : ℕ)] with m hmle hmA hm1
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm1
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  have hsqrt : Real.sqrt (Real.log (m : ℝ)) = (Real.log (m : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
  have hnorm1 : ‖(Real.log (m : ℝ)) ^ (1 / 2 : ℝ)‖ = Real.sqrt (Real.log (m : ℝ)) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog_nonneg _), hsqrt]
  have hnorm2 : ‖(m : ℝ) ^ (c / 2)‖ = (m : ℝ) ^ (c / 2) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hmpos.le _)]
  simp only [Function.comp_apply, hnorm1, hnorm2] at hmle
  calc
    A * Real.sqrt (Real.log (m : ℝ))
        ≤ (m : ℝ) ^ (c / 2) * Real.sqrt (Real.log (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hmA (Real.sqrt_nonneg _)
    _ ≤ (m : ℝ) ^ (c / 2) * (m : ℝ) ^ (c / 2) :=
          mul_le_mul_of_nonneg_left hmle (Real.rpow_nonneg hmpos.le _)
    _ = (m : ℝ) ^ c := by
          rw [← Real.rpow_add hmpos (c / 2) (c / 2)]
          congr 1
          ring

lemma risk_nonneg {k : ℕ → ℕ} {μ : ℕ → ℝ} {m : ℕ} {Δ : MeasurableTest m} :
    0 ≤ risk k μ m Δ := by
  unfold risk
  positivity

lemma strongDetection_of_risk_le {k : ℕ → ℕ} {μ : ℕ → ℝ}
    {Δ : ∀ m, MeasurableTest m} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (nhds 0))
    (hle : ∀ᶠ m in atTop, risk k μ m (Δ m) ≤ δ m) :
    StrongDetection k μ Δ := by
  exact squeeze_zero' (Eventually.of_forall (fun m => risk_nonneg)) hle hδ

lemma risk_congr {k : ℕ → ℕ} {μ₁ μ₂ : ℕ → ℝ} {m : ℕ}
    (hμ : μ₁ m = μ₂ m) {Δ₁ Δ₂ : MeasurableTest m}
    (hΔ : Δ₁.toFun = Δ₂.toFun) :
    risk k μ₁ m Δ₁ = risk k μ₂ m Δ₂ := by
  unfold risk
  rw [hμ, hΔ]

lemma choose_two_ge_sq_div_four {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) ^ 2) / 4 ≤ (Nat.choose k 2 : ℝ) := by
  rw [Nat.cast_choose_two]
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnonneg : 0 ≤ (k : ℝ) * ((k : ℝ) - 2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma log_cast_choose_le {m k : ℕ} (hm : 0 < m) (hkm : k ≤ m) :
    Real.log (Nat.choose m k : ℝ) ≤ (k : ℝ) * Real.log (m : ℝ) := by
  have hchoose_pos_nat : 0 < Nat.choose m k := Nat.choose_pos hkm
  have hchoose_pos : 0 < (Nat.choose m k : ℝ) := by exact_mod_cast hchoose_pos_nat
  have hchoose_le : (Nat.choose m k : ℝ) ≤ (m : ℝ) ^ k := by
    exact_mod_cast Nat.choose_le_pow m k
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlog := Real.log_le_log hchoose_pos hchoose_le
  rwa [Real.log_pow] at hlog

noncomputable def muStatStar (k : ℕ → ℕ) (m : ℕ) : ℝ :=
  if (k m : ℝ) ^ 3 / (m : ℝ) ^ 2 ≤ 1 then
    1 / Real.sqrt (k m)
  else
    (m : ℝ) / (k m : ℝ) ^ 2

noncomputable def muCompStar (k : ℕ → ℕ) (m : ℕ) : ℝ :=
  if (k m : ℝ) ^ 2 / (m : ℝ) ≤ 1 then
    1
  else
    (m : ℝ) / (k m : ℝ) ^ 2

noncomputable def riskTarget (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

noncomputable def scanStatThreshold (m k : ℕ) (μ : ℝ) : ℝ :=
  let K : ℝ := (Nat.choose k 2 : ℝ)
  let C : ℝ := (Nat.choose m k : ℝ)
  (μ * K + Real.sqrt (2 * K * Real.log C)) / 2

noncomputable def averageStatThreshold (k : ℕ) (μ : ℝ) : ℝ :=
  μ * (Nat.choose k 2 : ℝ) / 2

noncomputable def outlierStatThreshold (m : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (2 * (Nat.choose m 2 : ℝ) / δ))

noncomputable def statBranch (k : ℕ → ℕ) (m : ℕ) : Prop :=
  (k m : ℝ) ^ 3 / (m : ℝ) ^ 2 ≤ 1

noncomputable def statScanAux (k : ℕ → ℕ) (μ : ℕ → ℝ) (m : ℕ) : ℝ :=
  if statBranch k m then μ m
  else 11 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ)

noncomputable def statAvgAux (k : ℕ → ℕ) (μ : ℕ → ℝ) (m : ℕ) : ℝ :=
  if statBranch k m then
    12 * Real.sqrt (Real.log (m : ℝ)) * (m : ℝ) / (k m : ℝ) ^ 2
  else μ m

noncomputable def statScanFamily (k : ℕ → ℕ) (μ : ℕ → ℝ) (m : ℕ) : MeasurableTest m :=
  scanTest m (k m) (scanStatThreshold m (k m) (μ m))

noncomputable def statAvgFamily (k : ℕ → ℕ) (μ : ℕ → ℝ) (m : ℕ) : MeasurableTest m :=
  averageTest m (averageStatThreshold (k m) (μ m))

noncomputable def statCombinedFamily (k : ℕ → ℕ) (μ : ℕ → ℝ) (m : ℕ) : MeasurableTest m :=
  if statBranch k m then statScanFamily k μ m else statAvgFamily k μ m

noncomputable def compBranch (k : ℕ → ℕ) (m : ℕ) : Prop :=
  (k m : ℝ) ^ 2 / (m : ℝ) ≤ 1

noncomputable def compOutAux (k : ℕ → ℕ) (μ : ℕ → ℝ) (m : ℕ) : ℝ :=
  if compBranch k m then μ m else 5 * Real.sqrt (Real.log (m : ℝ))

noncomputable def compAvgAux (k : ℕ → ℕ) (μ : ℕ → ℝ) (m : ℕ) : ℝ :=
  if compBranch k m then
    12 * Real.sqrt (Real.log (m : ℝ)) * (m : ℝ) / (k m : ℝ) ^ 2
  else μ m

noncomputable def compOutFamily (k : ℕ → ℕ) (μ : ℕ → ℝ) (m : ℕ) : MeasurableTest m :=
  outlierTest m (outlierStatThreshold m (riskTarget m))

noncomputable def compAvgFamily (k : ℕ → ℕ) (μ : ℕ → ℝ) (m : ℕ) : MeasurableTest m :=
  averageTest m (averageStatThreshold (k m) (μ m))

noncomputable def compCombinedFamily (k : ℕ → ℕ) (μ : ℕ → ℝ) (m : ℕ) : MeasurableTest m :=
  if compBranch k m then compOutFamily k μ m else compAvgFamily k μ m

lemma riskTarget_pos (m : ℕ) : 0 < riskTarget m := by
  unfold riskTarget
  positivity

lemma riskTarget_lt_one {m : ℕ} (hm : 1 ≤ m) : riskTarget m < 1 := by
  unfold riskTarget
  rw [div_lt_one (by positivity)]
  have : (1 : ℝ) < (m : ℝ) + 1 := by
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  exact this

lemma tendsto_riskTarget : Tendsto riskTarget atTop (nhds 0) := by
  unfold riskTarget
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma scanTest_risk_le_target_eventually
    {k : ℕ → ℕ} {μ : ℕ → ℝ}
    (hk2 : ∀ᶠ m in atTop, 2 ≤ k m)
    (hkm : ∀ᶠ m in atTop, k m ≤ m)
    (hμpos : ∀ᶠ m in atTop, 0 < μ m)
    (hcond : ∀ᶠ m : ℕ in atTop,
      11 * Real.sqrt (Real.log (m : ℝ)) ≤ μ m * Real.sqrt (k m : ℝ)) :
    ∀ᶠ m in atTop,
      risk k μ m (scanTest m (k m) (scanStatThreshold m (k m) (μ m))) ≤ riskTarget m := by
  filter_upwards [hk2, hkm, hμpos, hcond, eventually_ge_atTop (3 : ℕ)]
    with m hk2_m hkm_m hμpos_m hcond_m hm3
  have hm0 : 0 < m := by omega
  have hmpos : 0 < (m : ℝ) := by positivity
  have hkpos : 0 < (k m : ℝ) := by positivity
  have hL0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hCpos_nat : 0 < Nat.choose m (k m) := Nat.choose_pos hkm_m
  have hCpos : 0 < (Nat.choose m (k m) : ℝ) := by exact_mod_cast hCpos_nat
  have hKpos_nat : 0 < Nat.choose (k m) 2 := Nat.choose_pos hk2_m
  have hKpos : 0 < (Nat.choose (k m) 2 : ℝ) := by exact_mod_cast hKpos_nat
  have hKge : ((k m : ℝ) ^ 2) / 4 ≤ (Nat.choose (k m) 2 : ℝ) :=
    choose_two_ge_sq_div_four hk2_m
  have hlogC : Real.log (Nat.choose m (k m) : ℝ) ≤ (k m : ℝ) * Real.log (m : ℝ) :=
    log_cast_choose_le hm0 hkm_m
  have hterm1 : Real.sqrt (2 * Real.log (Nat.choose m (k m) : ℝ) /
        (Nat.choose (k m) 2 : ℝ)) ≤
      3 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ) := by
    have hle : 2 * Real.log (Nat.choose m (k m) : ℝ) / (Nat.choose (k m) 2 : ℝ) ≤
        8 * Real.log (m : ℝ) / (k m : ℝ) := by
      have hnum : 2 * Real.log (Nat.choose m (k m) : ℝ) ≤
          2 * ((k m : ℝ) * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogC (by norm_num)
      have hdiv1 : 2 * Real.log (Nat.choose m (k m) : ℝ) / (Nat.choose (k m) 2 : ℝ) ≤
          (2 * ((k m : ℝ) * Real.log (m : ℝ))) / (Nat.choose (k m) 2 : ℝ) :=
        div_le_div_of_nonneg_right hnum hKpos.le
      have hdiv2 : (2 * ((k m : ℝ) * Real.log (m : ℝ))) / (Nat.choose (k m) 2 : ℝ) ≤
          (2 * ((k m : ℝ) * Real.log (m : ℝ))) / (((k m : ℝ) ^ 2) / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hKge
      have heq : (2 * ((k m : ℝ) * Real.log (m : ℝ))) / (((k m : ℝ) ^ 2) / 4) =
          8 * Real.log (m : ℝ) / (k m : ℝ) := by
        field_simp [ne_of_gt hkpos]
        ring
      exact (hdiv1.trans hdiv2).trans_eq heq
    have hLk : Real.sqrt (Real.log (m : ℝ) / (k m : ℝ)) =
        Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ) :=
      Real.sqrt_div hL0 _
    have hsqrt8 : Real.sqrt (8 : ℝ) ≤ 3 := by
      have h8 : (8 : ℝ) ≤ 3 ^ 2 := by norm_num
      have h := Real.sqrt_le_sqrt h8
      simpa using h
    calc
      Real.sqrt (2 * Real.log (Nat.choose m (k m) : ℝ) /
            (Nat.choose (k m) 2 : ℝ))
          ≤ Real.sqrt (8 * (Real.log (m : ℝ) / (k m : ℝ))) := by
            apply Real.sqrt_le_sqrt
            have hrew : 8 * (Real.log (m : ℝ) / (k m : ℝ)) =
                8 * Real.log (m : ℝ) / (k m : ℝ) := by ring
            rw [hrew]
            exact hle
      _ = Real.sqrt 8 * Real.sqrt (Real.log (m : ℝ) / (k m : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
      _ = Real.sqrt 8 * (Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ)) := by
            rw [hLk]
      _ ≤ 3 * (Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ)) :=
            mul_le_mul_of_nonneg_right hsqrt8 (by positivity)
      _ = 3 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ) := by ring
  have hterm2 : 2 * Real.sqrt (2 * Real.log (2 / riskTarget m) /
        (Nat.choose (k m) 2 : ℝ)) ≤
      8 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ) := by
    have htwo : 2 / riskTarget m = 2 * ((m : ℝ) + 1) := by
      unfold riskTarget
      field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    have hlog2 : Real.log (2 / riskTarget m) ≤ 2 * Real.log (m : ℝ) := by
      rw [htwo]
      have hle_arg : 2 * ((m : ℝ) + 1) ≤ (m : ℝ) ^ 2 := by
        have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        nlinarith
      have hpos_arg : 0 < 2 * ((m : ℝ) + 1) := by positivity
      have hlog := Real.log_le_log hpos_arg hle_arg
      rwa [Real.log_pow] at hlog
    have hle : 2 * Real.log (2 / riskTarget m) / (Nat.choose (k m) 2 : ℝ) ≤
        16 * Real.log (m : ℝ) / ((k m : ℝ) ^ 2) := by
      have hnum : 2 * Real.log (2 / riskTarget m) ≤ 4 * Real.log (m : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog2 (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      have hdiv1 : 2 * Real.log (2 / riskTarget m) / (Nat.choose (k m) 2 : ℝ) ≤
          (4 * Real.log (m : ℝ)) / (Nat.choose (k m) 2 : ℝ) :=
        div_le_div_of_nonneg_right hnum hKpos.le
      have hdiv2 : (4 * Real.log (m : ℝ)) / (Nat.choose (k m) 2 : ℝ) ≤
          (4 * Real.log (m : ℝ)) / (((k m : ℝ) ^ 2) / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hKge
      have heq : (4 * Real.log (m : ℝ)) / (((k m : ℝ) ^ 2) / 4) =
          16 * Real.log (m : ℝ) / ((k m : ℝ) ^ 2) := by
        field_simp [ne_of_gt hkpos]
        ring
      exact (hdiv1.trans hdiv2).trans_eq heq
    have hsqrt_le : Real.sqrt (2 * Real.log (2 / riskTarget m) /
          (Nat.choose (k m) 2 : ℝ)) ≤
        4 * Real.sqrt (Real.log (m : ℝ)) / (k m : ℝ) := by
      calc
        Real.sqrt (2 * Real.log (2 / riskTarget m) / (Nat.choose (k m) 2 : ℝ))
            ≤ Real.sqrt (16 * (Real.log (m : ℝ) / ((k m : ℝ) ^ 2))) := by
              apply Real.sqrt_le_sqrt
              have hrew : 16 * (Real.log (m : ℝ) / ((k m : ℝ) ^ 2)) =
                  16 * Real.log (m : ℝ) / ((k m : ℝ) ^ 2) := by ring
              rw [hrew]
              exact hle
        _ = Real.sqrt 16 * Real.sqrt (Real.log (m : ℝ) / ((k m : ℝ) ^ 2)) := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
        _ = 4 * (Real.sqrt (Real.log (m : ℝ)) / Real.sqrt ((k m : ℝ) ^ 2)) := by
              rw [Real.sqrt_div hL0 (((k m : ℝ) ^ 2))]
              have h16 : Real.sqrt (16 : ℝ) = 4 := by norm_num
              rw [h16]
        _ = 4 * (Real.sqrt (Real.log (m : ℝ)) / (k m : ℝ)) := by
              rw [Real.sqrt_sq hkpos.le]
        _ = 4 * Real.sqrt (Real.log (m : ℝ)) / (k m : ℝ) := by ring
    have hkge1 : (1 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast (show 1 ≤ k m by omega)
    have hsqrt_le_k : Real.sqrt (k m : ℝ) ≤ (k m : ℝ) := by
      have hsq : (k m : ℝ) ≤ (k m : ℝ) ^ 2 := by nlinarith
      exact (Real.sqrt_le_left hkpos.le).mpr hsq
    have hinv : 1 / (k m : ℝ) ≤ 1 / Real.sqrt (k m : ℝ) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hkpos) hsqrt_le_k
    have hdiv_le : Real.sqrt (Real.log (m : ℝ)) / (k m : ℝ) ≤
        Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ) := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg (Real.log (m : ℝ)))
    have h2 := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 2)
    have h3 := mul_le_mul_of_nonneg_left hdiv_le (by norm_num : (0 : ℝ) ≤ 4)
    calc
      2 * Real.sqrt (2 * Real.log (2 / riskTarget m) /
            (Nat.choose (k m) 2 : ℝ))
          ≤ 2 * (4 * Real.sqrt (Real.log (m : ℝ)) / (k m : ℝ)) := h2
      _ = 8 * (Real.sqrt (Real.log (m : ℝ)) / (k m : ℝ)) := by ring
      _ ≤ 8 * (Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ)) := by
            have h4 := h3
            nlinarith
      _ = 8 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ) := by ring
  have hthreshold : Real.sqrt (2 * Real.log (Nat.choose m (k m) : ℝ) /
        (Nat.choose (k m) 2 : ℝ)) +
      2 * Real.sqrt (2 * Real.log (2 / riskTarget m) /
        (Nat.choose (k m) 2 : ℝ)) ≤ μ m := by
    have hsum := add_le_add hterm1 hterm2
    have hsum' : Real.sqrt (2 * Real.log (Nat.choose m (k m) : ℝ) /
          (Nat.choose (k m) 2 : ℝ)) +
        2 * Real.sqrt (2 * Real.log (2 / riskTarget m) /
          (Nat.choose (k m) 2 : ℝ)) ≤
        11 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ) := by
      calc
        _ ≤ 3 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ) +
            8 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ) := hsum
        _ = 11 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ) := by ring
    have hcond_div : 11 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ) ≤ μ m := by
      have hsk : 0 < Real.sqrt (k m : ℝ) := Real.sqrt_pos.mpr hkpos
      have h := hcond_m
      rw [div_le_iff₀ hsk]
      simpa [mul_comm] using h
    exact hsum'.trans hcond_div
  have hδ0 : 0 < riskTarget m := riskTarget_pos m
  have hδ1 : riskTarget m < 1 := riskTarget_lt_one (by omega)
  have hμ0 : 0 ≤ μ m := le_of_lt hμpos_m
  have hprop := proposition2_scan (m := m) (k := k m) hk2_m hkm_m hδ0 hδ1 hμ0 hthreshold
  simpa [scanStatThreshold] using hprop

lemma averageTest_risk_le_target_eventually
    {k : ℕ → ℕ} {μ : ℕ → ℝ}
    (hk2 : ∀ᶠ m : ℕ in atTop, 2 ≤ k m)
    (hkm : ∀ᶠ m : ℕ in atTop, k m ≤ m)
    (hμpos : ∀ᶠ m : ℕ in atTop, 0 < μ m)
    (hcond : ∀ᶠ m : ℕ in atTop,
      12 * Real.sqrt (Real.log (m : ℝ)) ≤ μ m * (k m : ℝ) ^ 2 / (m : ℝ)) :
    ∀ᶠ m in atTop,
      risk k μ m (averageTest m (averageStatThreshold (k m) (μ m))) ≤ riskTarget m := by
  filter_upwards [hk2, hkm, hμpos, hcond, eventually_ge_atTop (3 : ℕ)]
    with m hk2_m hkm_m hμpos_m hcond_m hm3
  have hm0 : 0 < m := by omega
  have hmpos : 0 < (m : ℝ) := by positivity
  have hkpos : 0 < (k m : ℝ) := by positivity
  have hL0 : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hKpos_nat : 0 < Nat.choose (k m) 2 := Nat.choose_pos hk2_m
  have hKpos : 0 < (Nat.choose (k m) 2 : ℝ) := by exact_mod_cast hKpos_nat
  have hKge : ((k m : ℝ) ^ 2) / 4 ≤ (Nat.choose (k m) 2 : ℝ) :=
    choose_two_ge_sq_div_four hk2_m
  have hKsq_ge : ((k m : ℝ) ^ 4) / 16 ≤ (Nat.choose (k m) 2 : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ((k m : ℝ) ^ 2) / 4) hKge 2
    have heq : (((k m : ℝ) ^ 2) / 4) ^ 2 = ((k m : ℝ) ^ 4) / 16 := by ring
    simpa [heq] using hsq
  have hchoose_m : (Nat.choose m 2 : ℝ) ≤ (m : ℝ) ^ 2 / 2 := cast_choose_le_sq_half m
  have htwo : 2 / riskTarget m = 2 * ((m : ℝ) + 1) := by
    unfold riskTarget
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
  have hlog2 : Real.log (2 / riskTarget m) ≤ 2 * Real.log (m : ℝ) := by
    rw [htwo]
    have hle_arg : 2 * ((m : ℝ) + 1) ≤ (m : ℝ) ^ 2 := by
      have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      nlinarith
    have hpos_arg : 0 < 2 * ((m : ℝ) + 1) := by positivity
    have hlog := Real.log_le_log hpos_arg hle_arg
    rwa [Real.log_pow] at hlog
  have hlog2_nonneg : 0 ≤ Real.log (2 / riskTarget m) := by
    apply Real.log_nonneg
    rw [htwo]
    have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    nlinarith
  have hratio_step : (Nat.choose m 2 : ℝ) / ((Nat.choose (k m) 2 : ℝ) ^ 2) ≤
      8 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4 := by
    have h1 : (Nat.choose m 2 : ℝ) / ((Nat.choose (k m) 2 : ℝ) ^ 2) ≤
        ((m : ℝ) ^ 2 / 2) / ((Nat.choose (k m) 2 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hchoose_m (by positivity)
    have h2 : ((m : ℝ) ^ 2 / 2) / ((Nat.choose (k m) 2 : ℝ) ^ 2) ≤
        ((m : ℝ) ^ 2 / 2) / (((k m : ℝ) ^ 4) / 16) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hKsq_ge
    have heq : ((m : ℝ) ^ 2 / 2) / (((k m : ℝ) ^ 4) / 16) =
        8 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4 := by
      field_simp [ne_of_gt hkpos]
      ring
    exact (h1.trans h2).trans_eq heq
  have hinside_le : 8 * ((Nat.choose m 2 : ℝ) / ((Nat.choose (k m) 2 : ℝ) ^ 2)) *
        Real.log (2 / riskTarget m) ≤
      128 * (m : ℝ) ^ 2 * Real.log (m : ℝ) / (k m : ℝ) ^ 4 := by
    have hA : 8 * ((Nat.choose m 2 : ℝ) / ((Nat.choose (k m) 2 : ℝ) ^ 2)) ≤
        8 * (8 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hratio_step (by norm_num)
    have hprod1 := mul_le_mul_of_nonneg_right hA hlog2_nonneg
    have hcoef_nonneg : 0 ≤ 8 * (8 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4) := by positivity
    have hprod2 := mul_le_mul_of_nonneg_left hlog2 hcoef_nonneg
    have hEq : 8 * (8 * (m : ℝ) ^ 2 / (k m : ℝ) ^ 4) * (2 * Real.log (m : ℝ)) =
        128 * (m : ℝ) ^ 2 * Real.log (m : ℝ) / (k m : ℝ) ^ 4 := by
      field_simp [ne_of_gt hkpos]
      ring
    exact (hprod1.trans hprod2).trans_eq hEq
  have hsqrt_le : Real.sqrt (8 * (Nat.choose m 2 : ℝ) /
        (Nat.choose (k m) 2 : ℝ) ^ 2 * Real.log (2 / riskTarget m)) ≤
      12 * ((m : ℝ) * Real.sqrt (Real.log (m : ℝ)) / (k m : ℝ) ^ 2) := by
    have hrewrite : 8 * (Nat.choose m 2 : ℝ) /
          (Nat.choose (k m) 2 : ℝ) ^ 2 * Real.log (2 / riskTarget m) =
        8 * ((Nat.choose m 2 : ℝ) / ((Nat.choose (k m) 2 : ℝ) ^ 2)) *
          Real.log (2 / riskTarget m) := by ring
    rw [hrewrite]
    have hright_nonneg : 0 ≤ 12 * ((m : ℝ) * Real.sqrt (Real.log (m : ℝ)) / (k m : ℝ) ^ 2) := by
      positivity
    refine (Real.sqrt_le_left hright_nonneg).mpr ?_
    have hsq_right : (12 * ((m : ℝ) * Real.sqrt (Real.log (m : ℝ)) / (k m : ℝ) ^ 2)) ^ 2 =
        144 * (m : ℝ) ^ 2 * Real.log (m : ℝ) / (k m : ℝ) ^ 4 := by
      have hLsq : (Real.sqrt (Real.log (m : ℝ))) ^ 2 = Real.log (m : ℝ) :=
        Real.sq_sqrt hL0
      field_simp [ne_of_gt hkpos]
      rw [hLsq]
      ring
    rw [hsq_right]
    have hnonneg_rem : 0 ≤ (m : ℝ) ^ 2 * Real.log (m : ℝ) / (k m : ℝ) ^ 4 := by positivity
    have hinside' : 8 * ((Nat.choose m 2 : ℝ) / ((Nat.choose (k m) 2 : ℝ) ^ 2)) *
          Real.log (2 / riskTarget m) ≤
        128 * ((m : ℝ) ^ 2 * Real.log (m : ℝ) / (k m : ℝ) ^ 4) := by
      simpa [mul_assoc, mul_div_assoc] using hinside_le
    have hstep : 128 * ((m : ℝ) ^ 2 * Real.log (m : ℝ) / (k m : ℝ) ^ 4) ≤
        144 * ((m : ℝ) ^ 2 * Real.log (m : ℝ) / (k m : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_right (by norm_num : (128 : ℝ) ≤ 144) hnonneg_rem
    have hEq : 144 * ((m : ℝ) ^ 2 * Real.log (m : ℝ) / (k m : ℝ) ^ 4) =
        144 * (m : ℝ) ^ 2 * Real.log (m : ℝ) / (k m : ℝ) ^ 4 := by ring
    calc
      8 * ((Nat.choose m 2 : ℝ) / ((Nat.choose (k m) 2 : ℝ) ^ 2)) *
            Real.log (2 / riskTarget m)
          ≤ 128 * ((m : ℝ) ^ 2 * Real.log (m : ℝ) / (k m : ℝ) ^ 4) := hinside'
      _ ≤ 144 * ((m : ℝ) ^ 2 * Real.log (m : ℝ) / (k m : ℝ) ^ 4) := hstep
      _ = 144 * (m : ℝ) ^ 2 * Real.log (m : ℝ) / (k m : ℝ) ^ 4 := hEq
  have hthreshold : μ m ≥ Real.sqrt (8 * (Nat.choose m 2 : ℝ) /
      (Nat.choose (k m) 2 : ℝ) ^ 2 * Real.log (2 / riskTarget m)) := by
    refine hsqrt_le.trans ?_
    have hmult := mul_le_mul_of_nonneg_right hcond_m
      (by positivity : 0 ≤ (m : ℝ) / (k m : ℝ) ^ 2)
    have hleft : 12 * Real.sqrt (Real.log (m : ℝ)) * ((m : ℝ) / (k m : ℝ) ^ 2) =
        12 * ((m : ℝ) * Real.sqrt (Real.log (m : ℝ)) / (k m : ℝ) ^ 2) := by ring
    have hright : μ m * (k m : ℝ) ^ 2 / (m : ℝ) * ((m : ℝ) / (k m : ℝ) ^ 2) = μ m := by
      field_simp [ne_of_gt hmpos, ne_of_gt hkpos]
    rw [hleft, hright] at hmult
    exact hmult
  have hδ0 : 0 < riskTarget m := riskTarget_pos m
  have hδ1 : riskTarget m < 1 := riskTarget_lt_one (by omega)
  have hμ0 : 0 ≤ μ m := le_of_lt hμpos_m
  have hprop := proposition2_average (m := m) (k := k m) hk2_m hkm_m hδ0 hδ1 hμ0 hthreshold
  simpa [averageStatThreshold] using hprop

lemma outlierTest_risk_le_target_eventually
    {k : ℕ → ℕ} {μ : ℕ → ℝ}
    (hk2 : ∀ᶠ m : ℕ in atTop, 2 ≤ k m)
    (hkm : ∀ᶠ m : ℕ in atTop, k m ≤ m)
    (hμpos : ∀ᶠ m : ℕ in atTop, 0 < μ m)
    (hcond : ∀ᶠ m : ℕ in atTop, 5 * Real.sqrt (Real.log (m : ℝ)) ≤ μ m) :
    ∀ᶠ m in atTop,
      risk k μ m (outlierTest m (outlierStatThreshold m (riskTarget m))) ≤ riskTarget m := by
  filter_upwards [hk2, hkm, hμpos, hcond, eventually_ge_atTop (3 : ℕ)]
    with m hk2_m hkm_m hμpos_m hcond_m hm3
  have hmpos : 0 < (m : ℝ) := by positivity
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hL0 : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hδ0 : 0 < riskTarget m := riskTarget_pos m
  have hδ1 : riskTarget m < 1 := riskTarget_lt_one (by omega)
  have hμ0 : 0 ≤ μ m := le_of_lt hμpos_m
  have hCpos_nat : 0 < Nat.choose m 2 := Nat.choose_pos (by omega : 2 ≤ m)
  have hCpos : 0 < (Nat.choose m 2 : ℝ) := by exact_mod_cast hCpos_nat
  have harg1_eq : 2 * (Nat.choose m 2 : ℝ) / riskTarget m =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) + 1) := by
    unfold riskTarget
    rw [Nat.cast_choose_two]
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
  have harg1_pos : 0 < 2 * (Nat.choose m 2 : ℝ) / riskTarget m := by
    rw [harg1_eq]
    have : 0 < (m : ℝ) - 1 := by linarith
    positivity
  have harg1_le : 2 * (Nat.choose m 2 : ℝ) / riskTarget m ≤ (m : ℝ) ^ 3 := by
    rw [harg1_eq]
    nlinarith
  have hlog1 : Real.log (2 * (Nat.choose m 2 : ℝ) / riskTarget m) ≤ 3 * Real.log (m : ℝ) := by
    have hlog := Real.log_le_log harg1_pos harg1_le
    rwa [Real.log_pow] at hlog
  have hinside1 : 2 * Real.log (2 * (Nat.choose m 2 : ℝ) / riskTarget m) ≤
      6 * Real.log (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog1 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hterm1 : Real.sqrt (2 * Real.log (2 * (Nat.choose m 2 : ℝ) / riskTarget m)) ≤
      3 * Real.sqrt (Real.log (m : ℝ)) := by
    have hsqrt6 : Real.sqrt (6 : ℝ) ≤ 3 := by
      have h6 : (6 : ℝ) ≤ 3 ^ 2 := by norm_num
      simpa using Real.sqrt_le_sqrt h6
    calc
      Real.sqrt (2 * Real.log (2 * (Nat.choose m 2 : ℝ) / riskTarget m))
          ≤ Real.sqrt (6 * Real.log (m : ℝ)) := Real.sqrt_le_sqrt hinside1
      _ = Real.sqrt 6 * Real.sqrt (Real.log (m : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
      _ ≤ 3 * Real.sqrt (Real.log (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hsqrt6 (Real.sqrt_nonneg _)
  have htwo : 2 / riskTarget m = 2 * ((m : ℝ) + 1) := by
    unfold riskTarget
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
  have hinside2 : 2 * Real.log (2 / riskTarget m) ≤ 4 * Real.log (m : ℝ) := by
    rw [htwo]
    have hle_arg : 2 * ((m : ℝ) + 1) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hpos_arg : 0 < 2 * ((m : ℝ) + 1) := by positivity
    have hlog := Real.log_le_log hpos_arg hle_arg
    rw [Real.log_pow] at hlog
    calc
      2 * Real.log (2 * ((m : ℝ) + 1)) ≤ 2 * (2 * Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2)
      _ = 4 * Real.log (m : ℝ) := by ring
  have hterm2 : Real.sqrt (2 * Real.log (2 / riskTarget m)) ≤
      2 * Real.sqrt (Real.log (m : ℝ)) := by
    calc
      Real.sqrt (2 * Real.log (2 / riskTarget m))
          ≤ Real.sqrt (4 * Real.log (m : ℝ)) := Real.sqrt_le_sqrt hinside2
      _ = Real.sqrt 4 * Real.sqrt (Real.log (m : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      _ = 2 * Real.sqrt (Real.log (m : ℝ)) := by norm_num
  have hthreshold :
      Real.sqrt (2 * Real.log (2 * (Nat.choose m 2 : ℝ) / riskTarget m)) +
        Real.sqrt (2 * Real.log (2 / riskTarget m)) ≤ μ m := by
    calc
      Real.sqrt (2 * Real.log (2 * (Nat.choose m 2 : ℝ) / riskTarget m)) +
          Real.sqrt (2 * Real.log (2 / riskTarget m))
          ≤ 3 * Real.sqrt (Real.log (m : ℝ)) +
              2 * Real.sqrt (Real.log (m : ℝ)) := add_le_add hterm1 hterm2
      _ = 5 * Real.sqrt (Real.log (m : ℝ)) := by ring
      _ ≤ μ m := hcond_m
  have hprop := proposition2_outlier (m := m) (k := k m) hk2_m hkm_m hδ0 hδ1 hμ0 hthreshold
  simpa [outlierStatThreshold] using hprop

/-! ## Low-degree polynomial separation and computational model -/

noncomputable def polyEval {m : ℕ} (p : MvPolynomial (Edge m) ℝ) (y : Observation m) : ℝ :=
  MvPolynomial.eval (fun e => y e) p

noncomputable def polyMean {m : ℕ} (measure : Measure (Observation m))
    (p : MvPolynomial (Edge m) ℝ) : ℝ :=
  ∫ y, polyEval p y ∂measure

noncomputable def polyVar {m : ℕ} (measure : Measure (Observation m))
    (p : MvPolynomial (Edge m) ℝ) : ℝ :=
  (∫ y, (polyEval p y) ^ 2 ∂measure) - (polyMean measure p) ^ 2

def PolyStrongSeparation (k : ℕ → ℕ) (μ : ℕ → ℝ) (D : ℕ → ℕ)
    (f : ∀ m, MvPolynomial (Edge m) ℝ) : Prop :=
  (∀ᶠ m : ℕ in atTop, MvPolynomial.totalDegree (f m) ≤ D m) ∧
  Tendsto (fun m : ℕ =>
    (polyMean (mixtureMeasure m (k m) (μ m)) (f m) - polyMean (nullMeasure m) (f m)) /
      Real.sqrt (max (polyVar (mixtureMeasure m (k m) (μ m)) (f m))
        (polyVar (nullMeasure m) (f m))))
    atTop atTop

def NoStronglySeparatingPolys (k : ℕ → ℕ) (μ : ℕ → ℝ) (D : ℕ → ℕ) : Prop :=
  ¬ ∃ f : ∀ m, MvPolynomial (Edge m) ℝ, PolyStrongSeparation k μ D f

/-- Lemma 2 (Low-degree second moment method), citing Bandeira et al. (2022,
Proposition 6.2) for the projection identity (6), together with Proposition 1's
degree-`D` overlap identity identifying `lowDegreeSecondMoment` with
`E_Q[(L^{≤D})^2]` (Hopkins, 2018; Kunisky et al., 2019). -/
axiom lowDegree_no_strong_separation
    {k : ℕ → ℕ} {μ : ℕ → ℝ} {D : ℕ → ℕ} {C : ℝ}
    (hC : 1 < C)
    (hbound : ∀ᶠ m : ℕ in atTop,
      lowDegreeSecondMoment m (k m) (μ m) (D m) ≤ C) :
    NoStronglySeparatingPolys k μ D

/-- Opaque predicate coding whether a sequence of tests is computable in
polynomial time in the ambient graph size `m`. -/
opaque IsPolyTimeTest : (∀ m, MeasurableTest m) → Prop

axiom outlierTest_isPolyTimeTest (t : ℕ → ℝ) :
    IsPolyTimeTest (fun m => outlierTest m (t m))

axiom averageTest_isPolyTimeTest (t : ℕ → ℝ) :
    IsPolyTimeTest (fun m => averageTest m (t m))

axiom IsPolyTimeTest.ite (P : ℕ → Prop) [DecidablePred P]
    {Δ₁ Δ₂ : ∀ m, MeasurableTest m}
    (h₁ : IsPolyTimeTest Δ₁) (h₂ : IsPolyTimeTest Δ₂) :
    IsPolyTimeTest (fun m => if P m then Δ₁ m else Δ₂ m)

def IsCompThreshold (k : ℕ → ℕ) (μstar : ℕ → ℝ) : Prop :=
  (∀ μ : ℕ → ℝ, (∀ᶠ m : ℕ in atTop, 0 < μ m) → PolyGt μ μstar →
    ∃ Δ : ∀ m, MeasurableTest m, IsPolyTimeTest Δ ∧ StrongDetection k μ Δ) ∧
  (∀ μ : ℕ → ℝ, (∀ᶠ m : ℕ in atTop, 0 < μ m) → PolyLt μ μstar →
    ¬ ∃ Δ : ∀ m, MeasurableTest m, IsPolyTimeTest Δ ∧ StrongDetection k μ Δ)

/-- Conjecture 1 (Working low-degree hypothesis) for the fixed-size Gaussian
clique model, with ambient dimension `n = choose m 2`. This is an explicit
working hypothesis of the paper, not a theorem. -/
axiom conjecture1_low_degree_hypothesis
    {k : ℕ → ℕ} {μ : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {D : ℕ → ℕ}
    (hdeg : ∀ᶠ m : ℕ in atTop,
      (Real.log (Nat.choose m 2 : ℝ)) ^ (1 + ε) ≤ (D m : ℝ))
    {C : ℝ} (hC : 1 < C)
    (hbound : ∀ᶠ m : ℕ in atTop,
      lowDegreeSecondMoment m (k m) (μ m) (D m) ≤ C)
    (Δ : ∀ m, MeasurableTest m) (hΔ : IsPolyTimeTest Δ)
    (hdetect : StrongDetection k μ Δ) : False

/-! ## Upper bounds for Theorem 1 -/

set_option maxHeartbeats 100000 in
lemma statThreshold_upper_clique (k : ℕ → ℕ) (hk : CliqueSequence k) :
    ∀ μ : ℕ → ℝ, (∀ᶠ m : ℕ in atTop, 0 < μ m) → PolyGt μ (muStatStar k) →
      ∃ Δ : ∀ m, MeasurableTest m, StrongDetection k μ Δ := by
  classical
  intro μ hμpos hgt
  rcases hk with ⟨hpos, hclique⟩
  simp only [PolyGt, PolyLt] at hgt
  rcases hgt with ⟨c, hc, C, hC, hdom⟩
  have hpow11 : ∀ᶠ m : ℕ in atTop,
      11 * C * Real.sqrt (Real.log (m : ℝ)) ≤ (m : ℝ) ^ c :=
    eventually_const_sqrt_log_le_rpow hc (by positivity : 0 ≤ 11 * C)
  have hpow12 : ∀ᶠ m : ℕ in atTop,
      12 * C * Real.sqrt (Real.log (m : ℝ)) ≤ (m : ℝ) ^ c :=
    eventually_const_sqrt_log_le_rpow hc (by positivity : 0 ≤ 12 * C)
  have hclique_ev : ∀ᶠ m : ℕ in atTop, 2 ≤ k m ∧ k m ≤ m := hclique
  have hk2_ev : ∀ᶠ m : ℕ in atTop, 2 ≤ k m := hclique_ev.mono (fun _ h => h.1)
  have hkm_ev : ∀ᶠ m : ℕ in atTop, k m ≤ m := hclique_ev.mono (fun _ h => h.2)
  have hscan_pos : ∀ᶠ m : ℕ in atTop, 0 < statScanAux k μ m := by
    filter_upwards [hclique_ev, hμpos, eventually_ge_atTop (3 : ℕ)]
      with m hcl hμp hm3
    by_cases hP : statBranch k m
    · simp only [statScanAux, hP, if_true]
      exact hμp
    · simp only [statScanAux, hP, if_false]
      have hkpos : 0 < (k m : ℝ) := by
        have : (2 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hcl.1
        linarith
      have hlogpos : 0 < Real.log (m : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < m by omega))
      positivity
  have hscan_cond : ∀ᶠ m : ℕ in atTop,
      11 * Real.sqrt (Real.log (m : ℝ)) ≤ statScanAux k μ m * Real.sqrt (k m : ℝ) := by
    filter_upwards [hclique_ev, hdom, hpow11, hμpos, eventually_ge_atTop (3 : ℕ)]
      with m hcl hdom_m hpow_m hμp hm3
    by_cases hP : statBranch k m
    · simp only [statScanAux, hP, if_true]
      have hkpos : 0 < (k m : ℝ) := by
        have : (2 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hcl.1
        linarith
      have hsk : 0 < Real.sqrt (k m : ℝ) := Real.sqrt_pos.mpr hkpos
      have hms : muStatStar k m = 1 / Real.sqrt (k m : ℝ) := by
        have hcond : (k m : ℝ) ^ 3 / (m : ℝ) ^ 2 ≤ 1 := by
          simpa [statBranch] using hP
        unfold muStatStar
        rw [if_pos hcond]
      have hle := hdom_m
      rw [hms] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hsk.le
      have hleft : (1 / Real.sqrt (k m : ℝ)) * Real.sqrt (k m : ℝ) = 1 := by
        field_simp [ne_of_gt hsk]
      have hright : C * (m : ℝ) ^ (-c) * μ m * Real.sqrt (k m : ℝ) =
          C * (m : ℝ) ^ (-c) * (μ m * Real.sqrt (k m : ℝ)) := by ring
      rw [hleft, hright] at hmul
      have hmpos : 0 < (m : ℝ) := by positivity
      have hmc_nonneg : 0 ≤ (m : ℝ) ^ c := Real.rpow_nonneg hmpos.le c
      have hpow_cancel : (m : ℝ) ^ c * (m : ℝ) ^ (-c) = 1 := by
        rw [← Real.rpow_add hmpos, add_neg_cancel, Real.rpow_zero]
      have h1 : (m : ℝ) ^ c ≤ C * (μ m * Real.sqrt (k m : ℝ)) := by
        calc
          (m : ℝ) ^ c = (m : ℝ) ^ c * 1 := by ring
          _ ≤ (m : ℝ) ^ c * (C * (m : ℝ) ^ (-c) * (μ m * Real.sqrt (k m : ℝ))) :=
              mul_le_mul_of_nonneg_left hmul hmc_nonneg
          _ = C * ((m : ℝ) ^ c * (m : ℝ) ^ (-c)) * (μ m * Real.sqrt (k m : ℝ)) := by ring
          _ = C * (μ m * Real.sqrt (k m : ℝ)) := by rw [hpow_cancel]; ring
      have hCineq : C * (11 * Real.sqrt (Real.log (m : ℝ))) ≤
          C * (μ m * Real.sqrt (k m : ℝ)) := by
        calc
          C * (11 * Real.sqrt (Real.log (m : ℝ))) =
              11 * C * Real.sqrt (Real.log (m : ℝ)) := by ring
          _ ≤ (m : ℝ) ^ c := hpow_m
          _ ≤ C * (μ m * Real.sqrt (k m : ℝ)) := h1
      exact (mul_le_mul_iff_of_pos_left hC).mp hCineq
    · simp only [statScanAux, hP, if_false]
      have hkpos : 0 < (k m : ℝ) := by
        have : (2 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hcl.1
        linarith
      have hsk : 0 < Real.sqrt (k m : ℝ) := Real.sqrt_pos.mpr hkpos
      have hrew : 11 * Real.sqrt (Real.log (m : ℝ)) / Real.sqrt (k m : ℝ) *
            Real.sqrt (k m : ℝ) = 11 * Real.sqrt (Real.log (m : ℝ)) := by
        field_simp [ne_of_gt hsk]
      simpa [hrew]
  have havg_pos : ∀ᶠ m : ℕ in atTop, 0 < statAvgAux k μ m := by
    filter_upwards [hclique_ev, hμpos, eventually_ge_atTop (3 : ℕ)]
      with m hcl hμp hm3
    by_cases hP : statBranch k m
    · simp only [statAvgAux, hP, if_true]
      have hkpos : 0 < (k m : ℝ) := by
        have : (2 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hcl.1
        linarith
      have hlogpos : 0 < Real.log (m : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < m by omega))
      positivity
    · simp only [statAvgAux, hP, if_false]
      exact hμp
  have havg_cond : ∀ᶠ m : ℕ in atTop,
      12 * Real.sqrt (Real.log (m : ℝ)) ≤ statAvgAux k μ m * (k m : ℝ) ^ 2 / (m : ℝ) := by
    filter_upwards [hclique_ev, hdom, hpow12, hμpos, eventually_ge_atTop (3 : ℕ)]
      with m hcl hdom_m hpow_m hμp hm3
    have hmpos : 0 < (m : ℝ) := by positivity
    have hkpos : 0 < (k m : ℝ) := by
      have : (2 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hcl.1
      linarith
    by_cases hP : statBranch k m
    · simp only [statAvgAux, hP, if_true]
      have hrew : 12 * Real.sqrt (Real.log (m : ℝ)) * (m : ℝ) / (k m : ℝ) ^ 2 *
            (k m : ℝ) ^ 2 / (m : ℝ) = 12 * Real.sqrt (Real.log (m : ℝ)) := by
        field_simp [ne_of_gt hmpos, ne_of_gt hkpos]
      rw [hrew]
    · simp only [statAvgAux, hP, if_false]
      have hms : muStatStar k m = (m : ℝ) / (k m : ℝ) ^ 2 := by
        have hcond : ¬ ((k m : ℝ) ^ 3 / (m : ℝ) ^ 2 ≤ 1) := by
          simpa [statBranch] using hP
        unfold muStatStar
        rw [if_neg hcond]
      have hle := hdom_m
      rw [hms] at hle
      have hmkpos : 0 < (m : ℝ) / (k m : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hle
        (by positivity : 0 ≤ (k m : ℝ) ^ 2 / (m : ℝ))
      have hleft : ((m : ℝ) / (k m : ℝ) ^ 2) * ((k m : ℝ) ^ 2 / (m : ℝ)) = 1 := by
        field_simp [ne_of_gt hmpos, ne_of_gt hkpos]
      have hright : C * (m : ℝ) ^ (-c) * μ m * ((k m : ℝ) ^ 2 / (m : ℝ)) =
          C * (m : ℝ) ^ (-c) * (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) := by ring
      rw [hleft, hright] at hmul
      have hmc_nonneg : 0 ≤ (m : ℝ) ^ c := Real.rpow_nonneg hmpos.le c
      have hpow_cancel : (m : ℝ) ^ c * (m : ℝ) ^ (-c) = 1 := by
        rw [← Real.rpow_add hmpos, add_neg_cancel, Real.rpow_zero]
      have h1 : (m : ℝ) ^ c ≤ C * (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) := by
        calc
          (m : ℝ) ^ c = (m : ℝ) ^ c * 1 := by ring
          _ ≤ (m : ℝ) ^ c * (C * (m : ℝ) ^ (-c) * (μ m * (k m : ℝ) ^ 2 / (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hmul hmc_nonneg
          _ = C * ((m : ℝ) ^ c * (m : ℝ) ^ (-c)) *
                (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) := by ring
          _ = C * (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) := by rw [hpow_cancel]; ring
      have hCineq : C * (12 * Real.sqrt (Real.log (m : ℝ))) ≤
          C * (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) := by
        calc
          C * (12 * Real.sqrt (Real.log (m : ℝ))) =
              12 * C * Real.sqrt (Real.log (m : ℝ)) := by ring
          _ ≤ (m : ℝ) ^ c := hpow_m
          _ ≤ C * (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) := h1
      exact (mul_le_mul_iff_of_pos_left hC).mp hCineq
  have hscan_ev := scanTest_risk_le_target_eventually
    (k := k) (μ := statScanAux k μ) hk2_ev hkm_ev hscan_pos hscan_cond
  have havg_ev := averageTest_risk_le_target_eventually
    (k := k) (μ := statAvgAux k μ) hk2_ev hkm_ev havg_pos havg_cond
  have hrisk : ∀ᶠ m : ℕ in atTop,
      risk k μ m (statCombinedFamily k μ m) ≤ riskTarget m := by
    filter_upwards [hscan_ev, havg_ev] with m hscan_m havg_m
    by_cases hP : statBranch k m
    · have hμscan_eq : statScanAux k μ m = μ m := by
        unfold statScanAux
        rw [if_pos hP]
      have hΔfun : (scanTest m (k m)
            (scanStatThreshold m (k m) (statScanAux k μ m))).toFun =
          (statCombinedFamily k μ m).toFun := by
        simp only [statCombinedFamily, statScanFamily, hP, if_true, hμscan_eq]
      have hrisk_eq := risk_congr (k := k) hμscan_eq hΔfun
      rw [hrisk_eq] at hscan_m
      exact hscan_m
    · have hμavg_eq : statAvgAux k μ m = μ m := by
        unfold statAvgAux
        rw [if_neg hP]
      have hΔfun : (averageTest m
            (averageStatThreshold (k m) (statAvgAux k μ m))).toFun =
          (statCombinedFamily k μ m).toFun := by
        simp only [statCombinedFamily, statAvgFamily, hP, if_false, hμavg_eq]
      have hrisk_eq := risk_congr (k := k) hμavg_eq hΔfun
      rw [hrisk_eq] at havg_m
      exact havg_m
  exact ⟨statCombinedFamily k μ, strongDetection_of_risk_le tendsto_riskTarget hrisk⟩

lemma compThreshold_upper_clique (k : ℕ → ℕ) (hk : CliqueSequence k) :
    ∀ μ : ℕ → ℝ, (∀ᶠ m : ℕ in atTop, 0 < μ m) → PolyGt μ (muCompStar k) →
      ∃ Δ : ∀ m, MeasurableTest m, IsPolyTimeTest Δ ∧ StrongDetection k μ Δ := by
  classical
  intro μ hμpos hgt
  rcases hk with ⟨hpos, hclique⟩
  simp only [PolyGt, PolyLt] at hgt
  rcases hgt with ⟨c, hc, C, hC, hdom⟩
  have hclique_ev : ∀ᶠ m : ℕ in atTop, 2 ≤ k m ∧ k m ≤ m := hclique
  have hk2_ev : ∀ᶠ m : ℕ in atTop, 2 ≤ k m := hclique_ev.mono (fun _ h => h.1)
  have hkm_ev : ∀ᶠ m : ℕ in atTop, k m ≤ m := hclique_ev.mono (fun _ h => h.2)
  have hpow5 : ∀ᶠ m : ℕ in atTop,
      5 * C * Real.sqrt (Real.log (m : ℝ)) ≤ (m : ℝ) ^ c :=
    eventually_const_sqrt_log_le_rpow hc (by positivity : 0 ≤ 5 * C)
  have hpow12 : ∀ᶠ m : ℕ in atTop,
      12 * C * Real.sqrt (Real.log (m : ℝ)) ≤ (m : ℝ) ^ c :=
    eventually_const_sqrt_log_le_rpow hc (by positivity : 0 ≤ 12 * C)
  have hout_pos : ∀ᶠ m : ℕ in atTop, 0 < compOutAux k μ m := by
    filter_upwards [hμpos, eventually_ge_atTop (3 : ℕ)] with m hμp hm3
    by_cases hP : compBranch k m
    · simp only [compOutAux, hP, if_true]
      exact hμp
    · simp only [compOutAux, hP, if_false]
      have hlogpos : 0 < Real.log (m : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < m by omega))
      positivity
  have hout_cond : ∀ᶠ m : ℕ in atTop, 5 * Real.sqrt (Real.log (m : ℝ)) ≤ compOutAux k μ m := by
    filter_upwards [hdom, hpow5, hμpos, eventually_ge_atTop (3 : ℕ)]
      with m hdom_m hpow_m hμp hm3
    by_cases hP : compBranch k m
    · simp only [compOutAux, hP, if_true]
      have hmpos : 0 < (m : ℝ) := by positivity
      have hms : muCompStar k m = 1 := by
        have hcond : (k m : ℝ) ^ 2 / (m : ℝ) ≤ 1 := by
          simpa [compBranch] using hP
        unfold muCompStar
        rw [if_pos hcond]
      have hle := hdom_m
      rw [hms] at hle
      have hmc_nonneg : 0 ≤ (m : ℝ) ^ c := Real.rpow_nonneg hmpos.le c
      have hpow_cancel : (m : ℝ) ^ c * (m : ℝ) ^ (-c) = 1 := by
        rw [← Real.rpow_add hmpos, add_neg_cancel, Real.rpow_zero]
      have h1 : (m : ℝ) ^ c ≤ C * μ m := by
        calc
          (m : ℝ) ^ c = (m : ℝ) ^ c * 1 := by ring
          _ ≤ (m : ℝ) ^ c * (C * (m : ℝ) ^ (-c) * μ m) :=
              mul_le_mul_of_nonneg_left hle hmc_nonneg
          _ = C * ((m : ℝ) ^ c * (m : ℝ) ^ (-c)) * μ m := by ring
          _ = C * μ m := by rw [hpow_cancel]; ring
      have hCineq : C * (5 * Real.sqrt (Real.log (m : ℝ))) ≤ C * μ m := by
        calc
          C * (5 * Real.sqrt (Real.log (m : ℝ))) =
              5 * C * Real.sqrt (Real.log (m : ℝ)) := by ring
          _ ≤ (m : ℝ) ^ c := hpow_m
          _ ≤ C * μ m := h1
      exact (mul_le_mul_iff_of_pos_left hC).mp hCineq
    · have hcond : ¬ ((k m : ℝ) ^ 2 / (m : ℝ) ≤ 1) := by
        simpa [compBranch] using hP
      simp only [compOutAux, hP, if_false]
      rfl
  have havg_pos : ∀ᶠ m : ℕ in atTop, 0 < compAvgAux k μ m := by
    filter_upwards [hclique_ev, hμpos, eventually_ge_atTop (3 : ℕ)]
      with m hcl hμp hm3
    by_cases hP : compBranch k m
    · simp only [compAvgAux, hP, if_true]
      have hkpos : 0 < (k m : ℝ) := by
        have : (2 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hcl.1
        linarith
      have hlogpos : 0 < Real.log (m : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < m by omega))
      positivity
    · simp only [compAvgAux, hP, if_false]
      exact hμp
  have havg_cond : ∀ᶠ m : ℕ in atTop,
      12 * Real.sqrt (Real.log (m : ℝ)) ≤ compAvgAux k μ m * (k m : ℝ) ^ 2 / (m : ℝ) := by
    filter_upwards [hclique_ev, hdom, hpow12, hμpos, eventually_ge_atTop (3 : ℕ)]
      with m hcl hdom_m hpow_m hμp hm3
    have hmpos : 0 < (m : ℝ) := by positivity
    have hkpos : 0 < (k m : ℝ) := by
      have : (2 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hcl.1
      linarith
    by_cases hP : compBranch k m
    · simp only [compAvgAux, hP, if_true]
      have hrew : 12 * Real.sqrt (Real.log (m : ℝ)) * (m : ℝ) / (k m : ℝ) ^ 2 *
            (k m : ℝ) ^ 2 / (m : ℝ) = 12 * Real.sqrt (Real.log (m : ℝ)) := by
        field_simp [ne_of_gt hmpos, ne_of_gt hkpos]
      rw [hrew]
    · simp only [compAvgAux, hP, if_false]
      have hms : muCompStar k m = (m : ℝ) / (k m : ℝ) ^ 2 := by
        have hcond : ¬ ((k m : ℝ) ^ 2 / (m : ℝ) ≤ 1) := by
          simpa [compBranch] using hP
        unfold muCompStar
        rw [if_neg hcond]
      have hle := hdom_m
      rw [hms] at hle
      have hmul := mul_le_mul_of_nonneg_right hle
        (by positivity : 0 ≤ (k m : ℝ) ^ 2 / (m : ℝ))
      have hleft : ((m : ℝ) / (k m : ℝ) ^ 2) * ((k m : ℝ) ^ 2 / (m : ℝ)) = 1 := by
        field_simp [ne_of_gt hmpos, ne_of_gt hkpos]
      have hright : C * (m : ℝ) ^ (-c) * μ m * ((k m : ℝ) ^ 2 / (m : ℝ)) =
          C * (m : ℝ) ^ (-c) * (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) := by ring
      rw [hleft, hright] at hmul
      have hmc_nonneg : 0 ≤ (m : ℝ) ^ c := Real.rpow_nonneg hmpos.le c
      have hpow_cancel : (m : ℝ) ^ c * (m : ℝ) ^ (-c) = 1 := by
        rw [← Real.rpow_add hmpos, add_neg_cancel, Real.rpow_zero]
      have h1 : (m : ℝ) ^ c ≤ C * (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) := by
        calc
          (m : ℝ) ^ c = (m : ℝ) ^ c * 1 := by ring
          _ ≤ (m : ℝ) ^ c * (C * (m : ℝ) ^ (-c) * (μ m * (k m : ℝ) ^ 2 / (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hmul hmc_nonneg
          _ = C * ((m : ℝ) ^ c * (m : ℝ) ^ (-c)) *
                (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) := by ring
          _ = C * (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) := by rw [hpow_cancel]; ring
      have hCineq : C * (12 * Real.sqrt (Real.log (m : ℝ))) ≤
          C * (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) := by
        calc
          C * (12 * Real.sqrt (Real.log (m : ℝ))) =
              12 * C * Real.sqrt (Real.log (m : ℝ)) := by ring
          _ ≤ (m : ℝ) ^ c := hpow_m
          _ ≤ C * (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) := h1
      exact (mul_le_mul_iff_of_pos_left hC).mp hCineq
  have hout_ev := outlierTest_risk_le_target_eventually
    (k := k) (μ := compOutAux k μ) hk2_ev hkm_ev hout_pos hout_cond
  have havg_ev := averageTest_risk_le_target_eventually
    (k := k) (μ := compAvgAux k μ) hk2_ev hkm_ev havg_pos havg_cond
  have hrisk : ∀ᶠ m : ℕ in atTop,
      risk k μ m (compCombinedFamily k μ m) ≤ riskTarget m := by
    filter_upwards [hout_ev, havg_ev] with m hout_m havg_m
    by_cases hP : compBranch k m
    · have hμout_eq : compOutAux k μ m = μ m := by
        unfold compOutAux
        rw [if_pos hP]
      have hΔfun : (outlierTest m (outlierStatThreshold m (riskTarget m))).toFun =
          (compCombinedFamily k μ m).toFun := by
        simp only [compCombinedFamily, compOutFamily, hP, if_true]
      have hrisk_eq := risk_congr (k := k) hμout_eq hΔfun
      rw [hrisk_eq] at hout_m
      exact hout_m
    · have hμavg_eq : compAvgAux k μ m = μ m := by
        unfold compAvgAux
        rw [if_neg hP]
      have hΔfun : (averageTest m
            (averageStatThreshold (k m) (compAvgAux k μ m))).toFun =
          (compCombinedFamily k μ m).toFun := by
        simp only [compCombinedFamily, compAvgFamily, hP, if_false, hμavg_eq]
      have hrisk_eq := risk_congr (k := k) hμavg_eq hΔfun
      rw [hrisk_eq] at havg_m
      exact havg_m
  have hpoly : IsPolyTimeTest (compCombinedFamily k μ) := by
    have h1 : IsPolyTimeTest
        (fun m => outlierTest m (outlierStatThreshold m (riskTarget m))) :=
      outlierTest_isPolyTimeTest (fun m => outlierStatThreshold m (riskTarget m))
    have h2 : IsPolyTimeTest
        (fun m => averageTest m (averageStatThreshold (k m) (μ m))) :=
      averageTest_isPolyTimeTest (fun m => averageStatThreshold (k m) (μ m))
    have hite := IsPolyTimeTest.ite (fun m => compBranch k m) h1 h2
    simpa [compCombinedFamily, compOutFamily, compAvgFamily] using hite
  exact ⟨compCombinedFamily k μ, hpoly,
    strongDetection_of_risk_le tendsto_riskTarget hrisk⟩

/-! ## Lower bounds for Theorem 1 -/

lemma statThreshold_lower_clique (k : ℕ → ℕ) (hk : CliqueSequence k) :
    ∀ μ : ℕ → ℝ, (∀ᶠ m : ℕ in atTop, 0 < μ m) → PolyLt μ (muStatStar k) →
      ¬ ∃ Δ : ∀ m, MeasurableTest m, StrongDetection k μ Δ := by
  intro μ hμpos hlt
  rcases hk with ⟨hpos, hclique⟩
  simp only [PolyLt] at hlt
  rcases hlt with ⟨c, hc, C, hC, hdom⟩
  have hclique_ev : ∀ᶠ m : ℕ in atTop, 2 ≤ k m ∧ k m ≤ m := hclique
  have hkm_ev : ∀ᶠ m : ℕ in atTop, k m ≤ m := hclique_ev.mono (fun _ h => h.2)
  have hm3_ev : ∀ᶠ m : ℕ in atTop, 3 ≤ m := eventually_ge_atTop (3 : ℕ)
  have hq_le : ∀ᶠ m : ℕ in atTop, C * (m : ℝ) ^ (-c) ≤ 1 :=
    eventually_const_mul_rpow_neg_le hc (by norm_num)
  have hsmall : ∀ᶠ m : ℕ in atTop,
      μ m ^ 2 * (k m : ℝ) ≤ 1 ∧
        ((k m : ℝ) ^ 3 / (m : ℝ) ^ 2) * (μ m ^ 2 * (k m : ℝ)) ≤ 1 := by
    filter_upwards [hclique_ev, hμpos, hdom, hq_le, hm3_ev]
      with m hcl hμp hdom_m hq_m hm3
    have hmpos : 0 < (m : ℝ) := by positivity
    have hkpos : 0 < (k m : ℝ) := by
      have : (2 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hcl.1
      linarith
    have hq0 : 0 ≤ C * (m : ℝ) ^ (-c) := by positivity
    have hq_sq_le : (C * (m : ℝ) ^ (-c)) ^ 2 ≤ 1 := by nlinarith
    by_cases hs : (k m : ℝ) ^ 3 / (m : ℝ) ^ 2 ≤ 1
    · have hle : μ m ≤ C * (m : ℝ) ^ (-c) * (1 / Real.sqrt (k m : ℝ)) := by
        have h := hdom_m
        unfold muStatStar at h
        simp [hs] at h
        simpa [one_div] using h
      have hsq := pow_le_pow_left₀ (le_of_lt hμp) hle 2
      have hsk : 0 < Real.sqrt (k m : ℝ) := Real.sqrt_pos.mpr hkpos
      have hkey : (C * (m : ℝ) ^ (-c) * (1 / Real.sqrt (k m : ℝ))) ^ 2 * (k m : ℝ) =
          (C * (m : ℝ) ^ (-c)) ^ 2 := by
        field_simp [ne_of_gt hsk, ne_of_gt hkpos]
        rw [Real.sq_sqrt hkpos.le]
      have hzk_le : μ m ^ 2 * (k m : ℝ) ≤ (C * (m : ℝ) ^ (-c)) ^ 2 := by
        calc
          μ m ^ 2 * (k m : ℝ)
              ≤ (C * (m : ℝ) ^ (-c) * (1 / Real.sqrt (k m : ℝ))) ^ 2 * (k m : ℝ) :=
                mul_le_mul_of_nonneg_right hsq hkpos.le
          _ = (C * (m : ℝ) ^ (-c)) ^ 2 := hkey
      have hzk0 : 0 ≤ μ m ^ 2 * (k m : ℝ) := by positivity
      have hsz_le : ((k m : ℝ) ^ 3 / (m : ℝ) ^ 2) * (μ m ^ 2 * (k m : ℝ)) ≤
          μ m ^ 2 * (k m : ℝ) := by
        nlinarith
      exact ⟨hzk_le.trans hq_sq_le, hsz_le.trans (hzk_le.trans hq_sq_le)⟩
    · have hs_gt : 1 < (k m : ℝ) ^ 3 / (m : ℝ) ^ 2 := lt_of_not_ge hs
      have hle : μ m ≤ C * (m : ℝ) ^ (-c) * ((m : ℝ) / (k m : ℝ) ^ 2) := by
        have h := hdom_m
        unfold muStatStar at h
        simp [hs] at h
        exact h
      let q : ℝ := C * (m : ℝ) ^ (-c)
      have hw_le : μ m * (k m : ℝ) ^ 2 / (m : ℝ) ≤ q := by
        have hmul := mul_le_mul_of_nonneg_right hle
          (by positivity : 0 ≤ (k m : ℝ) ^ 2 / (m : ℝ))
        have hleft : μ m * ((k m : ℝ) ^ 2 / (m : ℝ)) =
            μ m * (k m : ℝ) ^ 2 / (m : ℝ) := by ring
        have hright : C * (m : ℝ) ^ (-c) * ((m : ℝ) / (k m : ℝ) ^ 2) *
              ((k m : ℝ) ^ 2 / (m : ℝ)) = C * (m : ℝ) ^ (-c) := by
          field_simp [ne_of_gt hmpos, ne_of_gt hkpos]
        rw [hleft, hright] at hmul
        simpa [q] using hmul
      have hw0 : 0 ≤ μ m * (k m : ℝ) ^ 2 / (m : ℝ) := by positivity
      have hw_sq_le : (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) ^ 2 ≤ 1 :=
        (pow_le_pow_left₀ hw0 hw_le 2).trans hq_sq_le
      have hsz_eq : (μ m * (k m : ℝ) ^ 2 / (m : ℝ)) ^ 2 =
          ((k m : ℝ) ^ 3 / (m : ℝ) ^ 2) * (μ m ^ 2 * (k m : ℝ)) := by
        field_simp [ne_of_gt hmpos, ne_of_gt hkpos]
      have hsz_le : ((k m : ℝ) ^ 3 / (m : ℝ) ^ 2) * (μ m ^ 2 * (k m : ℝ)) ≤ 1 := by
        rw [← hsz_eq]
        exact hw_sq_le
      have hzk0 : 0 ≤ μ m ^ 2 * (k m : ℝ) := by positivity
      have hzk_le : μ m ^ 2 * (k m : ℝ) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_right hs_gt.le hzk0
        nlinarith
      exact ⟨hzk_le, hsz_le⟩
  have hsecond : ∀ᶠ m : ℕ in atTop,
      ∫ y : Observation m, (mixtureDensity m (k m) (μ m) y) ^ 2 ∂(nullMeasure m) ≤
        Real.exp (Real.exp 1 / 2) := by
    filter_upwards [hclique_ev, hsmall, hm3_ev, hμpos] with m hcl hsm hm3 hμp
    have hm0 : 0 < m := by omega
    exact integral_mixtureDensity_sq_le_exp_unified hm0 hcl.2 hcl.1
      (le_of_lt hμp) hsm.1 hsm.2
  have hCbig : 1 < Real.exp (Real.exp 1 / 2) := by
    rw [Real.one_lt_exp_iff]
    positivity
  exact no_strong_detection_of_second_moment hkm_ev hCbig hsecond

noncomputable def conjectureDegreeScale (m : ℕ) : ℕ :=
  Nat.ceil ((Real.log (Nat.choose m 2 : ℝ)) ^ (2 : ℝ))

lemma log_choose_two_le_two_log {m : ℕ} (hm : 2 ≤ m) :
    Real.log (Nat.choose m 2 : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have hmpos : 0 < (m : ℝ) := by positivity
  have hchoose_pos_nat : 0 < Nat.choose m 2 := Nat.choose_pos hm
  have hchoose_pos : 0 < (Nat.choose m 2 : ℝ) := by exact_mod_cast hchoose_pos_nat
  have hchoose_le_half : (Nat.choose m 2 : ℝ) ≤ (m : ℝ) ^ 2 / 2 :=
    cast_choose_le_sq_half m
  have hchoose_le : (Nat.choose m 2 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hm2_nonneg : 0 ≤ (m : ℝ) ^ 2 := by positivity
    nlinarith
  have hlog := Real.log_le_log hchoose_pos hchoose_le
  rw [Real.log_pow] at hlog
  norm_num at hlog
  exact hlog

lemma compThreshold_lower_clique (k : ℕ → ℕ) (hk : CliqueSequence k) :
    ∀ μ : ℕ → ℝ, (∀ᶠ m : ℕ in atTop, 0 < μ m) → PolyLt μ (muCompStar k) →
      ¬ ∃ Δ : ∀ m, MeasurableTest m, IsPolyTimeTest Δ ∧ StrongDetection k μ Δ := by
  classical
  intro μ hμpos hlt
  rcases hk with ⟨hpos, hclique⟩
  simp only [PolyLt] at hlt
  rcases hlt with ⟨c, hc, C, hC, hdom⟩
  have hclique_ev : ∀ᶠ m : ℕ in atTop, 2 ≤ k m ∧ k m ≤ m := hclique
  have hm3_ev : ∀ᶠ m : ℕ in atTop, 3 ≤ m := eventually_ge_atTop (3 : ℕ)
  have hD_le : ∀ᶠ m : ℕ in atTop,
      (conjectureDegreeScale m : ℝ) ≤ 4 * (Real.log (m : ℝ)) ^ 2 + 1 := by
    filter_upwards [hm3_ev] with m hm3
    have hm2 : 2 ≤ m := by omega
    have hchoose_pos_nat : 0 < Nat.choose m 2 := Nat.choose_pos hm2
    have hchoose_ge_one : 1 ≤ Nat.choose m 2 := Nat.succ_le_of_lt hchoose_pos_nat
    have hlog_nonneg : 0 ≤ Real.log (Nat.choose m 2 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hchoose_ge_one)
    have hlogR_nonneg : 0 ≤ Real.log (m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have hlog_le := log_choose_two_le_two_log hm2
    have hsq_le : (Real.log (Nat.choose m 2 : ℝ)) ^ 2 ≤
        (2 * Real.log (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog_nonneg hlog_le 2
    have hsq_le' : (Real.log (Nat.choose m 2 : ℝ)) ^ 2 ≤
        4 * (Real.log (m : ℝ)) ^ 2 := by nlinarith
    have hx0 : 0 ≤ (Real.log (Nat.choose m 2 : ℝ)) ^ (2 : ℝ) :=
      Real.rpow_nonneg hlog_nonneg _
    have hceil := Nat.ceil_lt_add_one hx0
    have hceil' : (conjectureDegreeScale m : ℝ) <
        (Real.log (Nat.choose m 2 : ℝ)) ^ 2 + 1 := by
      simpa [conjectureDegreeScale, Real.rpow_two] using hceil
    linarith
  have hq1 : ∀ᶠ m : ℕ in atTop, C * (m : ℝ) ^ (-c) * 2 ≤ 1 / 16 := by
    have h := eventually_const_mul_rpow_neg_le (C := 2 * C) (c := c)
      (ε := (1 / 16 : ℝ)) hc (by norm_num)
    filter_upwards [h] with m hm
    calc
      C * (m : ℝ) ^ (-c) * 2 = (2 * C) * (m : ℝ) ^ (-c) := by ring
      _ ≤ 1 / 16 := hm
  have hqlog : ∀ᶠ m : ℕ in atTop,
      C * (m : ℝ) ^ (-c) * (4 * (Real.log (m : ℝ)) ^ 2) ≤ 1 / 16 := by
    have h := eventually_const_mul_rpow_neg_mul_log_rpow_le
      (C := 4 * C) (r := (2 : ℝ)) (c := c) (ε := (1 / 16 : ℝ))
      hc (by norm_num)
    filter_upwards [h] with m hm
    calc
      C * (m : ℝ) ^ (-c) * (4 * (Real.log (m : ℝ)) ^ 2) =
          (4 * C) * (m : ℝ) ^ (-c) * (Real.log (m : ℝ)) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        ring
      _ ≤ 1 / 16 := hm
  have hprod : ∀ᶠ m : ℕ in atTop,
      C * (m : ℝ) ^ (-c) * (1 + (conjectureDegreeScale m : ℝ)) ≤ 1 / 8 := by
    filter_upwards [hD_le, hq1, hqlog] with m hDm hq1m hqlogm
    have hq_nonneg : 0 ≤ C * (m : ℝ) ^ (-c) := by positivity
    have h1D_le : 1 + (conjectureDegreeScale m : ℝ) ≤
        2 + 4 * (Real.log (m : ℝ)) ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1D_le hq_nonneg
    have hsum : C * (m : ℝ) ^ (-c) * 2 +
        C * (m : ℝ) ^ (-c) * (4 * (Real.log (m : ℝ)) ^ 2) ≤ 1 / 8 := by
      linarith
    calc
      C * (m : ℝ) ^ (-c) * (1 + (conjectureDegreeScale m : ℝ))
          ≤ C * (m : ℝ) ^ (-c) * (2 + 4 * (Real.log (m : ℝ)) ^ 2) := hmul
      _ = C * (m : ℝ) ^ (-c) * 2 +
            C * (m : ℝ) ^ (-c) * (4 * (Real.log (m : ℝ)) ^ 2) := by ring
      _ ≤ 1 / 8 := hsum
  have hsmall : ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d ≤ conjectureDegreeScale m →
      μ m * ((k m : ℝ) ^ 2 / (m : ℝ) + (d : ℝ)) ≤ 1 / 8 := by
    filter_upwards [hclique_ev, hμpos, hdom, hprod] with m hcl hμp hdom_m hprod_m
    intro d _hd hdD
    have hm0 : 0 < m := by have := hcl.1; have := hcl.2; omega
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm0
    have hkpos : 0 < (k m : ℝ) := by
      have : (2 : ℝ) ≤ (k m : ℝ) := by exact_mod_cast hcl.1
      linarith
    let s : ℝ := (k m : ℝ) ^ 2 / (m : ℝ)
    have hs0 : 0 < s := by dsimp [s]; positivity
    have hd0 : 0 ≤ (d : ℝ) := by positivity
    have hsd0 : 0 ≤ s + (d : ℝ) := by positivity
    have hq0 : 0 ≤ C * (m : ℝ) ^ (-c) := by positivity
    have hdD' : (d : ℝ) ≤ (conjectureDegreeScale m : ℝ) := by exact_mod_cast hdD
    have hbase : μ m * (s + (d : ℝ)) ≤
        C * (m : ℝ) ^ (-c) * (1 + (conjectureDegreeScale m : ℝ)) := by
      by_cases hs : s ≤ 1
      · have hscond : (k m : ℝ) ^ 2 / (m : ℝ) ≤ 1 := by simpa [s] using hs
        have hcomp : muCompStar k m = 1 := by
          unfold muCompStar
          rw [if_pos hscond]
        have hmu_le : μ m ≤ C * (m : ℝ) ^ (-c) := by
          simpa [hcomp] using hdom_m
        have hsd_le : s + (d : ℝ) ≤ 1 + (d : ℝ) := by linarith
        have hstep : μ m * (s + (d : ℝ)) ≤
            C * (m : ℝ) ^ (-c) * (1 + (d : ℝ)) :=
          mul_le_mul hmu_le hsd_le hsd0 hq0
        have h1d_le : 1 + (d : ℝ) ≤ 1 + (conjectureDegreeScale m : ℝ) := by linarith
        exact hstep.trans (mul_le_mul_of_nonneg_left h1d_le hq0)
      · have hs_gt : 1 < s := lt_of_not_ge hs
        have hscond : ¬ ((k m : ℝ) ^ 2 / (m : ℝ) ≤ 1) := by simpa [s] using hs
        have hcomp : muCompStar k m = (m : ℝ) / (k m : ℝ) ^ 2 := by
          unfold muCompStar
          rw [if_neg hscond]
        have hmu_le : μ m ≤ C * (m : ℝ) ^ (-c) * ((m : ℝ) / (k m : ℝ) ^ 2) := by
          simpa [hcomp] using hdom_m
        have hmk : (m : ℝ) / (k m : ℝ) ^ 2 = 1 / s := by
          dsimp [s]
          field_simp [ne_of_gt hmpos, ne_of_gt hkpos]
        have hratio_le : (m : ℝ) / (k m : ℝ) ^ 2 * (s + (d : ℝ)) ≤ 1 + (d : ℝ) := by
          rw [hmk]
          have hsd_le : s + (d : ℝ) ≤ s * (1 + (d : ℝ)) := by nlinarith
          have hinv0 : 0 ≤ 1 / s := by positivity
          calc
            1 / s * (s + (d : ℝ)) ≤ 1 / s * (s * (1 + (d : ℝ))) :=
              mul_le_mul_of_nonneg_left hsd_le hinv0
            _ = 1 + (d : ℝ) := by field_simp [ne_of_gt hs0]
        have hstep : μ m * (s + (d : ℝ)) ≤
            C * (m : ℝ) ^ (-c) * (1 + (d : ℝ)) := by
          calc
            μ m * (s + (d : ℝ))
                ≤ (C * (m : ℝ) ^ (-c) * ((m : ℝ) / (k m : ℝ) ^ 2)) *
                    (s + (d : ℝ)) := mul_le_mul_of_nonneg_right hmu_le hsd0
            _ = C * (m : ℝ) ^ (-c) *
                  ((m : ℝ) / (k m : ℝ) ^ 2 * (s + (d : ℝ))) := by ring
            _ ≤ C * (m : ℝ) ^ (-c) * (1 + (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hratio_le hq0
        have h1d_le : 1 + (d : ℝ) ≤ 1 + (conjectureDegreeScale m : ℝ) := by linarith
        exact hstep.trans (mul_le_mul_of_nonneg_left h1d_le hq0)
    exact hbase.trans hprod_m
  have hsecond : ∀ᶠ m : ℕ in atTop,
      lowDegreeSecondMoment m (k m) (μ m) (conjectureDegreeScale m) ≤ 2 := by
    filter_upwards [hclique_ev, hμpos, hsmall, hm3_ev] with m hcl hμp hsm hm3
    have hm0 : 0 < m := by omega
    have hkpos : 0 < k m := by have := hcl.1; omega
    have hle := lowDegreeSecondMoment_le_series (D := conjectureDegreeScale m)
      hm0 hcl.2 hcl.1 (μ m)
    exact hle.trans (lowDegreeSeries_le_two_of_unified hm0 hkpos (le_of_lt hμp) hsm)
  have hdeg : ∀ᶠ m : ℕ in atTop,
      (Real.log (Nat.choose m 2 : ℝ)) ^ (1 + (1 : ℝ)) ≤
        (conjectureDegreeScale m : ℝ) := by
    filter_upwards [hm3_ev] with m hm3
    have hle := Nat.le_ceil ((Real.log (Nat.choose m 2 : ℝ)) ^ (2 : ℝ))
    have hExp : (1 : ℝ) + 1 = 2 := by norm_num
    rw [hExp]
    simpa [conjectureDegreeScale] using hle
  rintro ⟨Δ, hpoly, hdetect⟩
  exact conjecture1_low_degree_hypothesis (k := k) (μ := μ) (ε := (1 : ℝ))
    (by norm_num) (D := conjectureDegreeScale) hdeg (C := 2) (by norm_num)
    hsecond Δ hpoly hdetect

theorem theorem1 (k : ℕ → ℕ) (hk : CliqueSequence k) :
    IsStatThreshold k (muStatStar k) ∧ IsCompThreshold k (muCompStar k) :=
  ⟨⟨statThreshold_upper_clique k hk, statThreshold_lower_clique k hk⟩,
    ⟨compThreshold_upper_clique k hk, compThreshold_lower_clique k hk⟩⟩

end GraphCombTesting
