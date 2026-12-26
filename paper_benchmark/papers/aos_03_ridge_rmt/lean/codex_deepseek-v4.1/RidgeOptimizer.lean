import RidgeFinite
import probe_resolvent
import probe_psd

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix
open Matrix

namespace RidgeRMT

lemma trace_mul_sampleResolvent_pow_eq_sum {p n : ℕ}
    (S0 : Matrix (Fin p) (Fin p) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    let hC := sampleCovariance_posSemidef X
    let U : Matrix (Fin p) (Fin p) ℝ := (hC.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    let d : Fin p → ℝ := hC.1.eigenvalues
    (S0 * (sampleResolvent X lam) ^ k).trace =
      ∑ i, (Uᵀ * S0 * U) i i * ((d i + lam)⁻¹) ^ k := by
  classical
  let hC : (sampleCovariance X).PosSemidef := sampleCovariance_posSemidef X
  let U : Matrix (Fin p) (Fin p) ℝ := (hC.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  let d : Fin p → ℝ := hC.1.eigenvalues
  let Dinv : Matrix (Fin p) (Fin p) ℝ := diagonal (fun i => (d i + lam)⁻¹)
  have hUstar : star (hC.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U]
  have hU1 : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hC.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hU2 : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hC.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hB : sampleResolvent X lam = U * Dinv * Uᵀ := by
    simpa [sampleResolvent, hC, U, d, Dinv] using
      (real_resolvent_inv (sampleCovariance X) hC lam hlam)
  have hBpow : (sampleResolvent X lam) ^ k = U * (Dinv ^ k) * Uᵀ := by
    rw [hB]
    exact conj_pow_of_orthogonal U Dinv hU1 hU2 k
  have hDpow : Dinv ^ k = diagonal (fun i => ((d i + lam)⁻¹) ^ k) := by
    simpa only [Dinv, Pi.pow_apply] using
      (Matrix.diagonal_pow (fun i => (d i + lam)⁻¹) k)
  rw [hBpow, hDpow]
  have hcyc : (S0 * (U * diagonal (fun i => ((d i + lam)⁻¹) ^ k) * Uᵀ)).trace =
      ((Uᵀ * S0 * U) * diagonal (fun i => ((d i + lam)⁻¹) ^ k)).trace := by
    calc
      (S0 * (U * diagonal (fun i => ((d i + lam)⁻¹) ^ k) * Uᵀ)).trace
          = ((S0 * U * diagonal (fun i => ((d i + lam)⁻¹) ^ k)) * Uᵀ).trace := by
              simp only [Matrix.mul_assoc]
      _ = (Uᵀ * (S0 * U * diagonal (fun i => ((d i + lam)⁻¹) ^ k))).trace :=
              Matrix.trace_mul_comm _ _
      _ = ((Uᵀ * S0 * U) * diagonal (fun i => ((d i + lam)⁻¹) ^ k)).trace := by
              simp only [Matrix.mul_assoc]
  rw [hcyc, trace_mul_diagonal_real]

lemma ridgeK_eq_spectral_sum {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let hC := sampleCovariance_posSemidef X
    let U : Matrix (Fin p) (Fin p) ℝ := (hC.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    let d : Fin p → ℝ := hC.1.eigenvalues
    ridgeK S0 X lam = (p : ℝ)⁻¹ * ∑ i, (Uᵀ * S0 * U) i i * (d i + lam)⁻¹ := by
  unfold ridgeK
  have h := trace_mul_sampleResolvent_pow_eq_sum S0 X hlam 1
  simpa [pow_one] using congrArg (fun t : ℝ => (p : ℝ)⁻¹ * t) h

lemma ridgeK2_eq_spectral_sum {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let hC := sampleCovariance_posSemidef X
    let U : Matrix (Fin p) (Fin p) ℝ := (hC.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    let d : Fin p → ℝ := hC.1.eigenvalues
    ridgeK2 S0 X lam = (p : ℝ)⁻¹ * ∑ i, (Uᵀ * S0 * U) i i * ((d i + lam)⁻¹) ^ 2 := by
  unfold ridgeK2
  have h := trace_mul_sampleResolvent_pow_eq_sum S0 X hlam 2
  simpa [pow_two] using congrArg (fun t : ℝ => (p : ℝ)⁻¹ * t) h

lemma ridgeRiskDesign_spectral_sum {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (α2 : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let hC := sampleCovariance_posSemidef X
    let U : Matrix (Fin p) (Fin p) ℝ := (hC.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    let d : Fin p → ℝ := hC.1.eigenvalues
    ridgeRiskDesign S0 X α2 lam =
      1 + (p : ℝ)⁻¹ * ∑ i, (Uᵀ * S0 * U) i i *
        (((p : ℝ) / (n : ℝ)) / (d i + lam) +
          lam * (lam * α2 - (p : ℝ) / (n : ℝ)) * ((d i + lam)⁻¹) ^ 2) := by
  classical
  let hC : (sampleCovariance X).PosSemidef := sampleCovariance_posSemidef X
  let U : Matrix (Fin p) (Fin p) ℝ := (hC.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  let d : Fin p → ℝ := hC.1.eigenvalues
  let γp : ℝ := (p : ℝ) / (n : ℝ)
  let w : Fin p → ℝ := fun i => (Uᵀ * S0 * U) i i
  have hK : ridgeK S0 X lam = (p : ℝ)⁻¹ * ∑ i, w i * (d i + lam)⁻¹ := by
    simpa [hC, U, d, w] using ridgeK_eq_spectral_sum S0 X hlam
  have hK2 : ridgeK2 S0 X lam = (p : ℝ)⁻¹ * ∑ i, w i * ((d i + lam)⁻¹) ^ 2 := by
    simpa [hC, U, d, w] using ridgeK2_eq_spectral_sum S0 X hlam
  unfold ridgeRiskDesign
  rw [hK, hK2]
  dsimp only
  have hrewrite : ∀ i, w i *
      (γp / (d i + lam) + lam * (lam * α2 - γp) * ((d i + lam)⁻¹) ^ 2) =
      γp * (w i * (d i + lam)⁻¹) +
        lam * (lam * α2 - γp) * (w i * ((d i + lam)⁻¹) ^ 2) := by
    intro i
    have hdpos : d i + lam ≠ 0 := by
      have hd : 0 ≤ d i := hC.eigenvalues_nonneg i
      linarith
    field_simp [hdpos]
  calc
    1 + γp * ((p : ℝ)⁻¹ * ∑ i, w i * (d i + lam)⁻¹) +
        lam * (lam * α2 - γp) * ((p : ℝ)⁻¹ * ∑ i, w i * ((d i + lam)⁻¹) ^ 2)
        = 1 + (p : ℝ)⁻¹ * (γp * ∑ i, w i * (d i + lam)⁻¹ +
            lam * (lam * α2 - γp) * ∑ i, w i * ((d i + lam)⁻¹) ^ 2) := by ring
    _ = 1 + (p : ℝ)⁻¹ * ∑ i, (γp * (w i * (d i + lam)⁻¹) +
          lam * (lam * α2 - γp) * (w i * ((d i + lam)⁻¹) ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = 1 + (p : ℝ)⁻¹ * ∑ i, w i *
          (γp / (d i + lam) + lam * (lam * α2 - γp) * ((d i + lam)⁻¹) ^ 2) := by
          congr 1
          exact congrArg (fun t : ℝ => (p : ℝ)⁻¹ * t)
            (Finset.sum_congr rfl (fun i _ => (hrewrite i).symm))

lemma bracket_minimized_at {α2 γp d lam : ℝ} (hα2 : 0 < α2) (hγp : 0 < γp)
    (hd : 0 ≤ d) (hlam : 0 < lam) :
    γp / (d + γp / α2) ≤
      γp / (d + lam) + lam * (lam * α2 - γp) * ((d + lam)⁻¹) ^ 2 := by
  let lamStar : ℝ := γp / α2
  have hlamStar : 0 < lamStar := div_pos hγp hα2
  have hden1 : 0 < d + lam := by linarith
  have hden0 : 0 < d + lamStar := by linarith
  have hdiff : (γp / (d + lam) + lam * (lam * α2 - γp) * ((d + lam)⁻¹) ^ 2) -
      γp / (d + lamStar) =
      α2 * d * (lam - lamStar) ^ 2 / ((d + lam) ^ 2 * (d + lamStar)) := by
    have hden1' : d + lam ≠ 0 := hden1.ne'
    have hden0' : d + lamStar ≠ 0 := hden0.ne'
    have hα2' : α2 ≠ 0 := hα2.ne'
    dsimp [lamStar]
    field_simp [hden1', hden0', hα2']
    ring
  have hnonneg : 0 ≤ α2 * d * (lam - lamStar) ^ 2 / ((d + lam) ^ 2 * (d + lamStar)) := by
    have hnum : 0 ≤ α2 * d * (lam - lamStar) ^ 2 := by positivity
    have hden : 0 < (d + lam) ^ 2 * (d + lamStar) := by positivity
    positivity
  have hsub_nonneg : 0 ≤ (γp / (d + lam) +
      lam * (lam * α2 - γp) * ((d + lam)⁻¹) ^ 2) - γp / (d + lamStar) := by
    rw [hdiff]
    exact hnonneg
  simpa [lamStar] using sub_nonneg.mp hsub_nonneg

lemma ridgeRiskDesign_at_optimum {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (S0 : Matrix (Fin p) (Fin p) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) {α2 : ℝ}
    (hα2 : 0 < α2) :
    ridgeRiskDesign S0 X α2 (((p : ℝ) / (n : ℝ)) / α2) =
      1 + ((p : ℝ) / (n : ℝ)) * ridgeK S0 X (((p : ℝ) / (n : ℝ)) / α2) := by
  unfold ridgeRiskDesign
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hα0 : α2 ≠ 0 := hα2.ne'
  have hzero : (((p : ℝ) / (n : ℝ)) / α2) * α2 - (p : ℝ) / (n : ℝ) = 0 := by
    rw [div_mul_cancel₀ _ hα0]
    ring
  simp [hzero]

lemma ridgeRiskDesign_optimal_lam {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (S0 : Matrix (Fin p) (Fin p) ℝ) (hS0 : S0.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) {α2 lam : ℝ} (hα2 : 0 < α2) (hlam : 0 < lam) :
    ridgeRiskDesign S0 X α2 (((p : ℝ) / (n : ℝ)) / α2) ≤
      ridgeRiskDesign S0 X α2 lam := by
  classical
  let hC : (sampleCovariance X).PosSemidef := sampleCovariance_posSemidef X
  let U : Matrix (Fin p) (Fin p) ℝ := (hC.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  let d : Fin p → ℝ := hC.1.eigenvalues
  let γp : ℝ := (p : ℝ) / (n : ℝ)
  let lamStar : ℝ := γp / α2
  let w : Fin p → ℝ := fun i => (Uᵀ * S0 * U) i i
  have hγp : 0 < γp := by
    have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hlamStar : 0 < lamStar := div_pos hγp hα2
  have hRopt := ridgeRiskDesign_spectral_sum (S0 := S0) (X := X) (α2 := α2)
    (lam := lamStar) hlamStar
  have hRlam := ridgeRiskDesign_spectral_sum (S0 := S0) (X := X) (α2 := α2)
    (lam := lam) hlam
  have hRopt' : ridgeRiskDesign S0 X α2 lamStar =
      1 + (p : ℝ)⁻¹ * ∑ i, w i *
        (γp / (d i + lamStar) + lamStar * (lamStar * α2 - γp) * ((d i + lamStar)⁻¹) ^ 2) := by
    simpa [hC, U, d, γp, lamStar, w] using hRopt
  have hRlam' : ridgeRiskDesign S0 X α2 lam =
      1 + (p : ℝ)⁻¹ * ∑ i, w i *
        (γp / (d i + lam) + lam * (lam * α2 - γp) * ((d i + lam)⁻¹) ^ 2) := by
    simpa [hC, U, d, γp, w] using hRlam
  rw [hRopt', hRlam']
  have hsum_le : ∑ i, w i * (γp / (d i + lamStar) +
        lamStar * (lamStar * α2 - γp) * ((d i + lamStar)⁻¹) ^ 2) ≤
      ∑ i, w i * (γp / (d i + lam) +
        lam * (lam * α2 - γp) * ((d i + lam)⁻¹) ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    have hd : 0 ≤ d i := hC.eigenvalues_nonneg i
    have hw : 0 ≤ w i := diag_conj_nonneg_real U S0 hS0 i
    have hb := bracket_minimized_at (α2 := α2) (γp := γp) (d := d i) (lam := lam)
      hα2 hγp hd hlam
    have hlamStar_sub : lamStar * α2 - γp = 0 := by
      dsimp [lamStar]
      rw [div_mul_cancel₀ _ hα2.ne']
      ring
    have hbstar :
        γp / (d i + lamStar) +
            lamStar * (lamStar * α2 - γp) * ((d i + lamStar)⁻¹) ^ 2 =
          γp / (d i + γp / α2) := by
      rw [hlamStar_sub]
      simp [lamStar]
    rw [hbstar]
    exact mul_le_mul_of_nonneg_left hb hw
  have hp_inv_nonneg : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hmul := mul_le_mul_of_nonneg_left hsum_le hp_inv_nonneg
  simpa [lamStar, γp] using add_le_add_left hmul 1

end RidgeRMT
