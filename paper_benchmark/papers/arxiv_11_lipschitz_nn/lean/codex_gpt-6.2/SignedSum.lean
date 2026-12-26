import Serial
import ApproximationClass

open Set
open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

private noncomputable def signedGain (a : ℝ) : Affine 1 1 := ⟨!![a], 0⟩

private noncomputable def signedScaleNetwork {d : ℕ} (a : ℝ) (N : Network d 1) : Network d 1 :=
  (Network.output (signedGain a)).comp N

private theorem signedScaleNetwork_eval {d : ℕ} (a : ℝ) (N : Network d 1) (x : Vec d) :
    (signedScaleNetwork a N).scalar x = a * N.scalar x := by
  simp [signedScaleNetwork, signedGain, Network.eval, Network.scalar, Affine.eval, Matrix.vecHead]

private theorem signedScaleNetwork_ssnp {d : ℕ} (a : ℝ) (N : Network d 1) :
    ((signedScaleNetwork a N).ssnp : ℝ) ≤ |a| *(N.ssnp:ℝ) := by
  have hg : (spectral (signedGain a).weight : ℝ) ≤ |a| := by
    apply spectral_le_of_sq _ (abs_nonneg _)
    intro x
    simp [signedGain, dotProduct, mul_pow]
  exact (Network.ssnp_comp_le_real _ _).trans
    (mul_le_mul_of_nonneg_right ((NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans hg) (by positivity))

theorem signedSum_approximation {ι : Type*} {d W : ℕ} (T : Finset ι)
    (A : ι → Network d 1) (g : ι → Point d → ℝ) (a : ι → ℝ) {G e : ℝ}
    (hG : 0 ≤ G) (he : 0 ≤ e)
    (hA : ∀ i ∈ T, 0 < (A i).depth ∧ (A i).width ≤ W ∧ ((A i).ssnp : ℝ) ≤ G ∧
      ∀ x ∈ cube d, |(A i).scalar x.ofLp-g i x| ≤ G*e ∧ |(A i).scalar x.ofLp| ≤ G) :
    ∃ N : Network d 1,
      N.depth = ∑ i ∈ T, ((A i).depth+1) ∧ N.width ≤ (1+d)+max 1 W ∧
      (N.ssnp : ℝ) ≤ Real.exp ((∑ i ∈ T, |a i|)*G) ∧
      ∀ x ∈ cube d, |N.scalar x.ofLp - ∑ i ∈ T, a i*g i x| ≤ ((∑ i ∈ T, |a i|)*G)*e := by
  let P (i : ι) := signedScaleNetwork (a i) (A i)
  let b (i : ι) := |a i| *G
  have hp (i : ι) : (P i).depth = (A i).depth := by
    simp [P,signedScaleNetwork,Network.depth]
  have hpw (i : ι) (hi : i ∈ T) : (P i).width ≤ max 1 W :=
    (Network.width_comp_le _ _).trans (max_le (le_max_left _ _) ((hA i hi).2.1.trans (le_max_right _ _)))
  have hpe (i : ι) (hi : i ∈ T) (x : Point d) (hx : x ∈ cube d) :
      |(P i).scalar x.ofLp - a i*g i x| ≤ b i*e ∧ |(P i).scalar x.ofLp| ≤ b i := by
    rw [signedScaleNetwork_eval, ← mul_sub, abs_mul, abs_mul]
    exact ⟨(mul_le_mul_of_nonneg_left ((hA i hi).2.2.2 x hx).1 (abs_nonneg _)).trans_eq (by
      dsimp only [b]; ring), mul_le_mul_of_nonneg_left ((hA i hi).2.2.2 x hx).2 (abs_nonneg _)⟩
  obtain ⟨N,hNd,hNw,hNg,hNe⟩ := serialSumIndexed T P b
    (fun i hi => ⟨(hp i).symm ▸ (hA i hi).1, hpw i hi, mul_nonneg (abs_nonneg _) hG⟩)
    (fun i hi x hx => (hpe i hi (WithLp.toLp 2 x) hx).2)
  refine ⟨N, by simpa only [hp] using hNd, hNw, ?_, ?_⟩
  · refine hNg.trans (Real.exp_le_exp.mpr ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      (signedScaleNetwork_ssnp (a i) (A i)).trans (mul_le_mul_of_nonneg_left (hA i hi).2.2.1 (abs_nonneg _))
  · intro x hx
    rw [hNe x.ofLp hx, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ T, |(P i).scalar x.ofLp-a i*g i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ T, b i*e := Finset.sum_le_sum fun i hi => (hpe i hi x hx).1
      _ = _ := by simp only [b, ← Finset.sum_mul]

end LipschitzApproximation
