import BoundaryProduct
import ApproximationClass

open Set
open scoped BigOperators NNReal Matrix

namespace LipschitzApproximation

theorem signedProductOfSignals {d n : ℕ} {B A₀ Q : ℝ} (hB : 0 < B)
    (hA₀ : 0 ≤ A₀) (hQ : 0 ≤ Q) (A : Network d 1) (V : Fin n → Network d 1)
    {L W : ℕ} (hAd : A.depth ≤ L) (hAw : A.width ≤ W) (hAg : (A.ssnp : ℝ) ≤ A₀)
    (hL : ∀ i, (V i).depth ≤ L) (hW : ∀ i, (V i).width ≤ W)
    (hG : ∀ i, ((V i).ssnp : ℝ) ≤ Q/B)
    (hA : ∀ x : Vec d, (∀ j, x j ∈ Icc (0:ℝ) 1) → |A.scalar x| ≤ 2*B)
    (hV : ∀ x : Vec d, (∀ j, x j ∈ Icc (0:ℝ) 1) →
      ∀ i, (V i).scalar x ∈ Icc (0:ℝ) 1)
    (m : ℕ) :
    let k₁ := Nat.clog 2 (1+n)
    let k₀ := Nat.clog 2 n
    let C := max (A₀/4) ((Real.sqrt 2)^n*Q)
    let W₁ := max (max W 1 + (d+n*W)) (9*leafCount k₁)
    let W₀ := max (d+n*W) (9*leafCount k₀)
    ∃ N : Network d 1,
      N.depth ≤ L + (k₁+k₀)*(m+1) ∧ N.width ≤ max 2 (W₁+W₀) ∧
      (N.ssnp : ℝ) ≤ 2 * (4*C * productBudget k₁ * (Real.sqrt (1+n) * Real.sqrt 2) +
        2*C * productBudget k₀ * Real.sqrt n) ∧
      ∀ x : Vec d, (∀ j, x j ∈ Icc (0:ℝ) 1) →
      |N.scalar x - A.scalar x * ∏ i, (V i).scalar x| ≤
        (4*(2^k₁-1 : ℝ)+2*(2^k₀-1 : ℝ))*B*mesh (m+1)^2 ∧
      |N.scalar x| ≤ 6*B := by
  let k₁ := Nat.clog 2 (1+n)
  let k₀ := Nat.clog 2 n
  let C := max (A₀/4) ((Real.sqrt 2)^n*Q)
  let Q' : ℝ≥0 := ⟨Q/B, div_nonneg hQ hB.le⟩
  let C' : ℝ≥0 := ⟨C/B, div_nonneg ((div_nonneg hA₀ (by norm_num)).trans (le_max_left _ _)) hB.le⟩
  obtain ⟨P,hPd,hPw,hPg,hPe⟩ := sharedInputSignals V Q' hL hW
    (fun i => NNReal.coe_le_coe.mp (hG i)) 0
  have hPe' (x : Vec d) (hx : ∀ j, x j ∈ Icc (0:ℝ) 1) :
      P.eval x = fun i => (V i).scalar x :=
    hPe x (fun i => by simpa only [Pi.zero_apply, add_zero] using (hV x hx i).1)
  have hP' : P.ssnp ≤ C' := by
    apply NNReal.coe_le_coe.mp
    exact hPg.trans (by
      change (Real.sqrt 2)^n * (Q/B) ≤ C/B
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hB.le)
  have hNA : ((normalizedSignedNetwork A (2*B)).ssnp : ℝ) ≤ C' := by
    refine (normalizedSigned_ssnp A (by positivity : 0 < 2*B)).trans ?_
    refine (mul_le_mul_of_nonneg_left hAg (by positivity)).trans ?_
    change (2*(2*B))⁻¹*A₀ ≤ C/B
    rw [show (2*(2*B))⁻¹*A₀ = (A₀/4)/B by field_simp; ring]
    exact div_le_div_of_nonneg_right (le_max_left _ _) hB.le
  obtain ⟨N,hNd,hNw,hNg,hNe⟩ := boundaryProduct A P (by positivity : 0 < 2*B) C'
    hNA hP' m hA (fun x hx i => by rw [hPe' x hx]; exact hV x hx i)
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · rw [hNd, hPd]
    have hmax : max A.depth L = L := max_eq_right hAd
    rw [hmax, Nat.add_mul]
    apply max_le
    · omega
    · omega
  · exact hNw.trans (max_le_max_left _ (Nat.add_le_add
      (max_le_max (Nat.add_le_add (max_le_max_right _ hAw) hPw) le_rfl)
      (max_le_max hPw le_rfl)))
  · refine hNg.trans_eq ?_
    change 2 * (2*(2*B) * productBudget k₁ *
        (Real.sqrt (1+n) * Real.sqrt 2 * (C/B)) +
        (2*B) * productBudget k₀ * (Real.sqrt n * (C/B))) = _
    field_simp [hB.ne']
    ring
  · intro x hx
    obtain ⟨he,hb⟩ := hNe x hx
    rw [hPe' x hx] at he
    exact ⟨he.trans_eq (by ring), hb.trans_eq (by ring)⟩

end LipschitzApproximation
