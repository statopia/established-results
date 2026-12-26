import AMP

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace LassoFDR
noncomputable section

def threeAtomPrior (ε ε0 xL xH : ℝ) : Measure ℝ :=
  ENNReal.ofReal (ε * (1 - ε0)) • Measure.dirac xL +
  ENNReal.ofReal (ε * ε0) • Measure.dirac xH +
  ENNReal.ofReal (1 - ε) • Measure.dirac 0

lemma threeAtomPrior_apply_univ (ε ε0 xL xH : ℝ) :
    threeAtomPrior ε ε0 xL xH Set.univ =
      ENNReal.ofReal (ε * (1 - ε0)) + ENNReal.ofReal (ε * ε0) + ENNReal.ofReal (1 - ε) := by
  simp [threeAtomPrior, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply]

lemma threeAtomPrior_isProb {ε ε0 xL xH : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε00 : 0 < ε0) (hε01 : ε0 < 1) :
    IsProbabilityMeasure (threeAtomPrior ε ε0 xL xH) := by
  constructor
  rw [threeAtomPrior_apply_univ]
  have h1 : 0 ≤ ε * (1 - ε0) := mul_nonneg hε0.le (by linarith)
  have h2 : 0 ≤ ε * ε0 := mul_nonneg hε0.le hε00.le
  have h3 : 0 ≤ 1 - ε := by linarith
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3]
  have hsum : ε * (1 - ε0) + ε * ε0 + (1 - ε) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

lemma threeAtomPrior_nonzero {ε ε0 xL xH : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε00 : 0 < ε0) (hε01 : ε0 < 1)
    (hxL : xL ≠ 0) (hxH : xH ≠ 0) :
    threeAtomPrior ε ε0 xL xH {x : ℝ | x ≠ 0} = ENNReal.ofReal ε := by
  have hnot0 : (0 : ℝ) ∉ {x : ℝ | x ≠ 0} := by simp
  have hL : xL ∈ {x : ℝ | x ≠ 0} := hxL
  have hH : xH ∈ {x : ℝ | x ≠ 0} := hxH
  have hmeas : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton 0).compl
  simp only [threeAtomPrior, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply',
    hmeas, Set.indicator_of_mem hL, Set.indicator_of_mem hH, Set.indicator_of_notMem hnot0]
  simp [smul_eq_mul]
  have h1 : 0 ≤ ε * (1 - ε0) := mul_nonneg hε0.le (by linarith)
  have h2 : 0 ≤ ε * ε0 := mul_nonneg hε0.le hε00.le
  rw [← ENNReal.ofReal_add h1 h2]
  congr 1
  ring

lemma integrable_threeAtomPrior_sq (ε ε0 xL xH : ℝ) :
    Integrable (fun x : ℝ => x ^ 2) (threeAtomPrior ε ε0 xL xH) := by
  unfold threeAtomPrior
  refine Integrable.add_measure ?_ ?_
  · refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac (f := fun x : ℝ => x ^ 2) (a := xL) (by simp)).smul_measure (by simp)
    · exact (integrable_dirac (f := fun x : ℝ => x ^ 2) (a := xH) (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (f := fun x : ℝ => x ^ 2) (a := 0) (by simp)).smul_measure (by simp)

lemma threeAtomPrior_isPriorLaw {ε ε0 xL xH : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε00 : 0 < ε0) (hε01 : ε0 < 1)
    (hxL : xL ≠ 0) (hxH : xH ≠ 0) :
    IsPriorLaw (threeAtomPrior ε ε0 xL xH) ε := by
  refine ⟨threeAtomPrior_isProb hε0 hε1 hε00 hε01, ?_, integrable_threeAtomPrior_sq _ _ _ _⟩
  exact threeAtomPrior_nonzero hε0 hε1 hε00 hε01 hxL hxH

lemma integral_threeAtomPrior (f : ℝ → ℝ) (ε ε0 xL xH : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε00 : 0 < ε0) (hε01 : ε0 < 1) :
    ∫ x, f x ∂(threeAtomPrior ε ε0 xL xH) =
      (ε * (1 - ε0)) * f xL + (ε * ε0) * f xH + (1 - ε) * f 0 := by
  have hL : Integrable f (ENNReal.ofReal (ε * (1 - ε0)) • Measure.dirac xL) :=
    (integrable_dirac (f := f) (a := xL) (by simp)).smul_measure (by simp)
  have hH : Integrable f (ENNReal.ofReal (ε * ε0) • Measure.dirac xH) :=
    (integrable_dirac (f := f) (a := xH) (by simp)).smul_measure (by simp)
  have h0 : Integrable f (ENNReal.ofReal (1 - ε) • Measure.dirac 0) :=
    (integrable_dirac (f := f) (a := 0) (by simp)).smul_measure (by simp)
  have hLH : Integrable f (ENNReal.ofReal (ε * (1 - ε0)) • Measure.dirac xL +
      ENNReal.ofReal (ε * ε0) • Measure.dirac xH) := hL.add_measure hH
  unfold threeAtomPrior
  rw [integral_add_measure hLH h0, integral_add_measure hL hH]
  rw [integral_smul_measure, integral_smul_measure, integral_smul_measure]
  rw [integral_dirac, integral_dirac, integral_dirac]
  have h1 : (ENNReal.ofReal (ε * (1 - ε0))).toReal = ε * (1 - ε0) :=
    ENNReal.toReal_ofReal (mul_nonneg hε0.le (by linarith))
  have h2 : (ENNReal.ofReal (ε * ε0)).toReal = ε * ε0 :=
    ENNReal.toReal_ofReal (mul_nonneg hε0.le hε00.le)
  have h3 : (ENNReal.ofReal (1 - ε)).toReal = 1 - ε :=
    ENNReal.toReal_ofReal (by linarith)
  simp [h1, h2, h3, smul_eq_mul]

end
end LassoFDR
