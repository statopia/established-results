import Model

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace LassoFDR
noncomputable section

/-! ### The standard Gaussian law and soft-thresholding -/

/-- Standard normal probability law. -/
def stdGaussian : Measure ℝ := gaussianReal 0 (1 : ℝ≥0)

/-- Integral of a real function against the standard normal law. -/
def gaussExp (f : ℝ → ℝ) : ℝ := ∫ w, f w ∂stdGaussian

/-- Probability under the standard normal law. -/
def gaussProb (s : Set ℝ) : ℝ := (stdGaussian s).toReal

instance stdGaussianIsProbabilityMeasure : IsProbabilityMeasure stdGaussian := by
  change IsProbabilityMeasure (gaussianReal 0 (1 : ℝ≥0))
  infer_instance

lemma stdGaussian_isProbability : IsProbabilityMeasure stdGaussian :=
  stdGaussianIsProbabilityMeasure

lemma integral_gauss_eq_phi {f : ℝ → ℝ} (hf : Integrable (fun w => f w * phi w) volume) :
    gaussExp f = ∫ w, f w * phi w := by
  unfold gaussExp stdGaussian
  have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := (1 : ℝ≥0))
    (by norm_num : (1 : ℝ≥0) ≠ 0) (f := f)
  rw [h]
  apply integral_congr_ae
  filter_upwards with w
  simp [gaussianPDFReal_def, phi_eq, smul_eq_mul]
  ring

lemma gaussProb_eq_two_Phi_neg {α : ℝ} (hα : 0 < α) :
    gaussProb {w : ℝ | α < |w|} = 2 * Phi (-α) := by
  have hmeas : MeasurableSet {w : ℝ | α < |w|} :=
    measurableSet_lt measurable_const measurable_abs
  unfold gaussProb
  rw [show {w : ℝ | α < |w|} = Set.Ioi α ∪ Set.Iio (-α) by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio]
    constructor
    · intro h
      rcases lt_or_ge 0 w with hw | hw
      · exact Or.inl (by simpa [abs_of_pos hw] using h)
      · have habs : |w| = -w := abs_of_nonpos hw
        exact Or.inr (by linarith)
    · rintro (h | h)
      · rw [abs_of_pos (by linarith)]
        exact h
      · rw [abs_of_neg (by linarith)]
        linarith]
  have hdis : Disjoint (Set.Ioi α) (Set.Iio (-α)) := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    simp only [Set.mem_Ioi, Set.mem_Iio] at hw1 hw2
    linarith
  rw [measure_union hdis measurableSet_Iio]
  · have hdis' : Disjoint (Set.Ioi α) (Set.Iio (-α)) := hdis
    have h1 : (stdGaussian (Set.Ioi α)).toReal = Phi (-α) := by
      unfold stdGaussian
      have h := gaussianReal_apply_eq_integral (0 : ℝ) (v := (1 : ℝ≥0)) (by norm_num) (Set.Ioi α)
      rw [h]
      have hnn : 0 ≤ ∫ x in Set.Ioi α, gaussianPDFReal 0 1 x :=
        setIntegral_nonneg measurableSet_Ioi (fun x _ => gaussianPDFReal_nonneg 0 1 x)
      rw [ENNReal.toReal_ofReal hnn]
      have hphi : (∫ x in Set.Ioi α, gaussianPDFReal 0 1 x) =
          ∫ x in Set.Ioi α, phi x := rfl
      rw [hphi, integral_Ioi_eq_Phi_neg]
    have h2 : (stdGaussian (Set.Iio (-α))).toReal = Phi (-α) := by
      have hmap : stdGaussian.map (fun w : ℝ => -w) = stdGaussian := by
        unfold stdGaussian
        simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
      have hpre : (Set.Iio (-α)) = (fun w : ℝ => -w) ⁻¹' (Set.Ioi α) := by
        ext w; simp only [Set.mem_Iio, Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
      rw [hpre]
      have hneg : stdGaussian ((fun w : ℝ => -w) ⁻¹' (Set.Ioi α)) =
          stdGaussian (Set.Ioi α) := by
        calc
          stdGaussian ((fun w : ℝ => -w) ⁻¹' (Set.Ioi α))
              = (stdGaussian.map (fun w : ℝ => -w)) (Set.Ioi α) := by
                rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
          _ = stdGaussian (Set.Ioi α) := by rw [hmap]
      rw [hneg]
      exact h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1, h2]
    ring

end
end LassoFDR
