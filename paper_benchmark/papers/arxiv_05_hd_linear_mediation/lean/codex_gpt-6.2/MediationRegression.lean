import MediationMatrix

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology BigOperators ENNReal Real Matrix

noncomputable section
namespace Mediation

def fullRank {n q : ℕ} (B : Mat n q) : Prop := IsUnit (gram B).det

def projection {n q : ℕ} (B : Mat n q) : Mat n n := 1 - B * (gram B)⁻¹ * Bᵀ

lemma projection_mul_design {n q : ℕ} {B : Mat n q} (hB : fullRank B) :
    projection B * B = 0 := by
  unfold projection
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← gram,
    nonsing_inv_mul _ hB, Matrix.mul_one, sub_self]

lemma gram_inv_symm {n q : ℕ} (B : Mat n q) : ((gram B)⁻¹)ᵀ = (gram B)⁻¹ := by
  rw [transpose_nonsing_inv]
  congr 1
  simp [gram]

lemma projection_symm {n q : ℕ} (B : Mat n q) : (projection B)ᵀ = projection B := by
  simp [projection, transpose_mul, gram_inv_symm, Matrix.mul_assoc]

lemma projection_idempotent {n q : ℕ} (B : Mat n q) (hB : fullRank B) :
    projection B * projection B = projection B := by
  change projection B * (1 - B * (gram B)⁻¹ * Bᵀ) = projection B
  rw [mul_sub, mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, projection_mul_design hB, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

lemma projection_trace {n q : ℕ} {B : Mat n q} (hB : fullRank B) :
    (projection B).trace = (n : ℝ) - q := by
  unfold projection
  rw [trace_sub, trace_mul_comm, ← Matrix.mul_assoc, ← gram, mul_nonsing_inv _ hB]
  simp

lemma fullRank_iff_rank {n q : ℕ} (B : Mat n q) : fullRank B ↔ B.rank = q := by
  rw [fullRank, ← Matrix.isUnit_iff_isUnit_det]
  have hh := Matrix.rank_transpose_mul_self B
  change (gram B).rank = B.rank at hh
  rw [← hh]
  constructor
  · intro h
    simpa using Matrix.rank_of_isUnit (gram B) h
  · intro h
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    change Function.Surjective (gram B).mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using h

lemma projection_frame {n q : ℕ} {B : Mat n q} (hB : fullRank B) (hq : q ≤ n) :
    ∃ U : Mat n (n-q), Uᵀ * U = 1 ∧ U * Uᵀ = projection B := by
  let P := projection B
  have hP : P.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using projection_symm B
  let O : Mat n n := hP.eigenvectorUnitary
  let Λ := hP.eigenvalues
  have hO : Oᵀ * O = 1 := by
    have h := Unitary.coe_star_mul_self hP.eigenvectorUnitary
    change Oᴴ * O = 1 at h
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hOO : O * Oᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hP.eigenvectorUnitary
    change O * Oᴴ = 1 at h
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdiag : Oᵀ * P * O = diagonal Λ := by
    have h := hP.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    change Oᴴ * P * O = diagonal Λ at h
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : P = O * diagonal Λ * Oᵀ := by
    calc
      _ = O * (Oᵀ * P * O) * Oᵀ := by
        rw [← mul_assoc, ← mul_assoc O Oᵀ, hOO, one_mul, mul_assoc, hOO, mul_one]
      _ = _ := by rw [hdiag]
  have hId : diagonal Λ * diagonal Λ = diagonal Λ := by
    calc
      _ = (Oᵀ * P * O) * (Oᵀ * P * O) := by rw [hdiag]
      _ = Oᵀ * (P*P) * O := by simp only [mul_assoc, ← mul_assoc O Oᵀ, hOO, one_mul]
      _ = diagonal Λ := by
        change Oᵀ * (projection B * projection B) * O = _
        rw [projection_idempotent B hB, ← hdiag]
  have heig (i : Fin n) : Λ i = 0 ∨ Λ i = 1 := by
    have h := congrFun (congrFun hId i) i
    simp [Matrix.diagonal_mul_diagonal, Pi.mul_apply] at h
    apply or_iff_not_imp_left.mpr
    intro hne
    exact (mul_left_cancel₀ hne (by simpa using h : Λ i * Λ i = Λ i * 1))
  let I := {i : Fin n // Λ i ≠ 0}
  have hcard : Fintype.card I = n-q := by
    have ht := hP.trace_eq_sum_eigenvalues
    have hsum : (∑ i : Fin n, Λ i) = (Fintype.card I : ℝ) := by
      have he (i : Fin n) : Λ i = if Λ i ≠ 0 then 1 else 0 := by
        rcases heig i with h | h <;> simp [h]
      calc
        _ = ∑ i : Fin n, if Λ i ≠ 0 then (1:ℝ) else 0 := Finset.sum_congr rfl fun i _ => he i
        _ = _ := by rw [← Finset.sum_filter]; simp [I, Fintype.card_subtype]
    change P.trace = ∑ i, Λ i at ht
    rw [hsum, projection_trace hB] at ht
    exact_mod_cast (by rw [Nat.cast_sub hq]; exact ht.symm : (Fintype.card I : ℝ) = (↑(n-q) : ℝ))
  let e : Fin (n-q) ≃ I := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let U : Mat n (n-q) := fun i j => O i (e j).1
  refine ⟨U, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun hO (e i).1) (e j).1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U] at h ⊢
    rw [h]
    rw [Matrix.one_apply, Matrix.one_apply]
    have he : (e i).1 = (e j).1 ↔ i = j := ⟨fun h => e.injective (Subtype.ext h), fun h => congrArg (fun j => (e j).1) h⟩
    exact ite_congr (propext he) (fun _ => rfl) (fun _ => rfl)
  · change U * Uᵀ = P
    rw [hspec]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U]
    have hm (k : Fin n) : (∑ l, O i l * diagonal Λ l k) = O i k * Λ k := by
      change (O * diagonal Λ) i k = _
      exact Matrix.mul_diagonal Λ O i k
    simp_rw [hm]
    have hsum : (∑ k : Fin (n-q), O i (e k).1 * O j (e k).1) =
        ∑ k : I, O i k.1 * O j k.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum, ← Fintype.sum_subtype_add_sum_subtype (fun k : Fin n => Λ k ≠ 0)]
    have hz : ∑ k : {k : Fin n // ¬Λ k ≠ 0}, O i k.1 * Λ k.1 * O j k.1 = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [not_not.mp k.2]
    rw [hz, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    have hk := (heig k.1).resolve_left k.2
    simp [hk]

/-- Formula (3.1), after residualizing the unpenalized columns. -/
def partialRidge {n q p : ℕ} (B : Mat n q) (M : Mat n p) (Y : Vec n) (lam : ℝ) : Vec p :=
  (Mᵀ * projection B * M + lam • 1)⁻¹ *ᵥ ((Mᵀ * projection B) *ᵥ Y)

/-- Formula (3.7), selecting the exposure coefficient from the multivariate OLS fit. -/
def olsBeta {n q p : ℕ} (B : Mat n q) (M : Mat n p) (e : Vec q) : Vec p :=
  (Mᵀ * B * (gram B)⁻¹) *ᵥ e

lemma ols_structural {n q p : ℕ} {B : Mat n q} (hB : fullRank B)
    (ρ : Mat p q) (E : Mat n p) (e : Vec q) :
    olsBeta B (B * ρᵀ + E) e =
      ρ *ᵥ e + Eᵀ *ᵥ (B *ᵥ ((gram B)⁻¹ *ᵥ e)) := by
  unfold olsBeta
  rw [transpose_add, transpose_mul, transpose_transpose, Matrix.add_mul, Matrix.add_mul, add_mulVec]
  rw [Matrix.mul_assoc ρ, ← gram, Matrix.mul_assoc ρ, mul_nonsing_inv _ hB, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec]

lemma partialRidge_residual {n q p : ℕ} {B : Mat n q} (hB : fullRank B)
    (ρ : Mat p q) (E : Mat n p) (θ : Vec p) (a : Vec q) (D : Vec n) (lam : ℝ) :
    partialRidge B (B * ρᵀ + E) (B *ᵥ a + (B * ρᵀ + E) *ᵥ θ + D) lam =
      (Eᵀ * projection B * E + lam • 1)⁻¹ *ᵥ
        ((Eᵀ * projection B * E) *ᵥ θ + (Eᵀ * projection B) *ᵥ D) := by
  have hb := projection_mul_design hB
  have hbt : Bᵀ * projection B = 0 := by
    have ht := congrArg Matrix.transpose hb
    simpa [transpose_mul, projection_symm] using ht
  have hM : (B * ρᵀ + E)ᵀ * projection B = Eᵀ * projection B := by
    simp [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_assoc, hbt]
  have hMe : Eᵀ * projection B * (B * ρᵀ + E) = Eᵀ * projection B * E := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_assoc (Eᵀ), hb, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  unfold partialRidge
  rw [hM, hMe]
  congr 1
  rw [mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, hMe, Matrix.mul_assoc (Eᵀ), hb, Matrix.mul_zero, zero_mulVec, zero_add]

lemma partialRidge_frame {n q p r : ℕ} (B : Mat n q) (U : Mat n r)
    (hU : U * Uᵀ = projection B) (E : Mat n p) (θ : Vec p) (D : Vec n) (lam : ℝ) :
    (Eᵀ * projection B * E + lam • 1)⁻¹ *ᵥ
        ((Eᵀ * projection B * E) *ᵥ θ + (Eᵀ * projection B) *ᵥ D) =
      (gram (Uᵀ * E) + lam • 1)⁻¹ *ᵥ
        (gram (Uᵀ * E) *ᵥ θ + (Uᵀ * E)ᵀ *ᵥ (Uᵀ *ᵥ D)) := by
  simp [gram, ← hU, transpose_mul, Matrix.mul_assoc, mulVec_mulVec]

lemma ridge_shrinkage {r p : ℕ} (E : Mat r p) (θ : Vec p) (D : Vec r)
    {κ : ℝ} (hk : 0 < κ) (hr : 0 < r) :
    (gram E + ((r : ℝ)*κ) • 1)⁻¹ *ᵥ
        (gram E *ᵥ θ + Eᵀ *ᵥ D) =
      θ - κ • (resolvent (sampleGram E) κ *ᵥ θ) +
        (r : ℝ)⁻¹ • (resolvent (sampleGram E) κ *ᵥ (Eᵀ *ᵥ D)) := by
  let G := resolvent (sampleGram E) κ
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have hinv : (gram E + ((r : ℝ)*κ) • 1)⁻¹ = (r : ℝ)⁻¹ • G := by
    apply Matrix.inv_eq_right_inv
    change (gram E + ((r : ℝ)*κ) • 1) * ((r : ℝ)⁻¹ • G) = 1
    rw [Matrix.mul_smul, ← Matrix.smul_mul, smul_add, smul_smul, inv_mul_cancel_left₀ hr']
    exact base_mul_resolvent (sampleGram_psd E) hk
  have h := resolvent_mul_base (sampleGram_psd E) hk
  rw [mul_add, Matrix.mul_smul, mul_one] at h
  have hG : G * sampleGram E = 1 - κ • G := eq_sub_of_add_eq h
  rw [hinv, smul_mulVec, mulVec_add, smul_add, mulVec_mulVec, ← smul_mulVec,
    ← Matrix.mul_smul]
  change (G * sampleGram E) *ᵥ θ + _ = _
  rw [hG, sub_mulVec, one_mulVec, smul_mulVec]

end Mediation
