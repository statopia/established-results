import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace RidgeRMT

section Bilinear

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def bilinVec {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  ∑ i, x i * ∑ j, B i j * y j

noncomputable def bilin {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ)
    (x : Ω → ι → ℝ) (y : Ω → κ → ℝ) : Ω → ℝ :=
  fun ω => bilinVec B (x ω) (y ω)

lemma integral_pair_mul_pair {ι κ : Type*}
    (xBlock : Ω → ι → ℝ) (yBlock : Ω → κ → ℝ)
    (hx : Measurable xBlock) (hy : Measurable yBlock)
    (hxy : xBlock ⟂ᵢ[μ] yBlock)
    (i k : ι) (j l : κ) :
    ∫ ω, (xBlock ω i * xBlock ω k) * (yBlock ω j * yBlock ω l) ∂μ =
      (∫ ω, xBlock ω i * xBlock ω k ∂μ) *
        (∫ ω, yBlock ω j * yBlock ω l ∂μ) := by
  let f : (ι → ℝ) → ℝ := fun v => v i * v k
  let g : (κ → ℝ) → ℝ := fun v => v j * v l
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have hcomp : (f ∘ xBlock) ⟂ᵢ[μ] (g ∘ yBlock) := hxy.comp hf hg
  have hfx : AEStronglyMeasurable (f ∘ xBlock) μ := (hf.comp hx).aestronglyMeasurable
  have hgy : AEStronglyMeasurable (g ∘ yBlock) μ := (hg.comp hy).aestronglyMeasurable
  simpa [f, g, Function.comp_def] using
    hcomp.integral_mul_eq_mul_integral hfx hgy

lemma integral_bilin_sq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ)
    (xBlock : Ω → ι → ℝ) (yBlock : Ω → κ → ℝ)
    (hx : Measurable xBlock) (hy : Measurable yBlock)
    (hxy : xBlock ⟂ᵢ[μ] yBlock)
    (Cx : Matrix ι ι ℝ) (Cy : Matrix κ κ ℝ)
    (hCy_symm : Cyᵀ = Cy)
    (hx_cov_int : ∀ i k, Integrable (fun ω => xBlock ω i * xBlock ω k) μ)
    (hy_cov_int : ∀ j l, Integrable (fun ω => yBlock ω j * yBlock ω l) μ)
    (hx_cov : ∀ i k, ∫ ω, xBlock ω i * xBlock ω k ∂μ = Cx i k)
    (hy_cov : ∀ j l, ∫ ω, yBlock ω j * yBlock ω l ∂μ = Cy j l) :
    ∫ ω, (bilin B xBlock yBlock ω) ^ 2 ∂μ =
      (Cx * B * Cy * Bᵀ).trace := by
  classical
  have hexpand : (fun ω => (bilin B xBlock yBlock ω) ^ 2) =
      fun ω => ∑ i : ι, ∑ k : ι, ∑ j : κ, ∑ l : κ,
        (B i j * B k l) * ((xBlock ω i * xBlock ω k) * (yBlock ω j * yBlock ω l)) := by
    funext ω
    let t : ι → κ → ℝ := fun i j => xBlock ω i * B i j * yBlock ω j
    have hbilin : bilin B xBlock yBlock ω = ∑ i : ι, ∑ j : κ, t i j := by
      unfold bilin bilinVec
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [t]
      ring
    have houter :
        (∑ i : ι, ∑ j : κ, t i j) * (∑ k : ι, ∑ l : κ, t k l) =
          ∑ i : ι, ∑ k : ι,
            (∑ j : κ, t i j) * (∑ l : κ, t k l) := by
      rw [Finset.sum_mul_sum]
    have hinner : ∀ i k : ι,
        (∑ j : κ, t i j) * (∑ l : κ, t k l) =
          ∑ j : κ, ∑ l : κ,
            (B i j * B k l) * ((xBlock ω i * xBlock ω k) * (yBlock ω j * yBlock ω l)) := by
      intro i k
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      simp only [t]
      ring
    calc
      (bilin B xBlock yBlock ω) ^ 2
          = (∑ i : ι, ∑ j : κ, t i j) *
              (∑ k : ι, ∑ l : κ, t k l) := by
              rw [pow_two, hbilin]
      _ = ∑ i : ι, ∑ k : ι,
            (∑ j : κ, t i j) * (∑ l : κ, t k l) := houter
      _ = ∑ i : ι, ∑ k : ι, ∑ j : κ, ∑ l : κ,
            (B i j * B k l) * ((xBlock ω i * xBlock ω k) * (yBlock ω j * yBlock ω l)) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro k _
              exact hinner i k
  rw [hexpand]
  have hterm_int : ∀ i k j l, Integrable (fun ω =>
      (B i j * B k l) * ((xBlock ω i * xBlock ω k) *
        (yBlock ω j * yBlock ω l))) μ := by
    intro i k j l
    let f : (ι → ℝ) → ℝ := fun v => v i * v k
    let g : (κ → ℝ) → ℝ := fun v => v j * v l
    have hf : Measurable f := by fun_prop
    have hg : Measurable g := by fun_prop
    have hcomp : (f ∘ xBlock) ⟂ᵢ[μ] (g ∘ yBlock) := hxy.comp hf hg
    have hmul : Integrable (fun ω => (f ∘ xBlock) ω * (g ∘ yBlock) ω) μ :=
      hcomp.integrable_mul
        (by simpa [f, Function.comp_def] using hx_cov_int i k)
        (by simpa [g, Function.comp_def] using hy_cov_int j l)
    simpa [f, g, Function.comp_def, mul_assoc] using hmul.const_mul (B i j * B k l)
  have hsum_step : ∫ ω, (∑ i : ι, ∑ k : ι, ∑ j : κ, ∑ l : κ,
      (B i j * B k l) * ((xBlock ω i * xBlock ω k) *
        (yBlock ω j * yBlock ω l))) ∂μ =
      ∑ i : ι, ∑ k : ι, ∑ j : κ, ∑ l : κ,
        (B i j * B k l) * ((∫ ω, xBlock ω i * xBlock ω k ∂μ) *
          (∫ ω, yBlock ω j * yBlock ω l ∂μ)) := by
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl; intro i _
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl; intro k _
        rw [integral_finset_sum]
        · apply Finset.sum_congr rfl; intro j _
          rw [integral_finset_sum]
          · apply Finset.sum_congr rfl; intro l _
            rw [integral_const_mul]
            rw [integral_pair_mul_pair xBlock yBlock hx hy hxy i k j l]
          · intro l _; exact hterm_int i k j l
        · intro j _; exact integrable_finset_sum Finset.univ (fun l _ => hterm_int i k j l)
      · intro k _; exact integrable_finset_sum Finset.univ (fun j _ =>
          integrable_finset_sum Finset.univ (fun l _ => hterm_int i k j l))
    · intro i _; exact integrable_finset_sum Finset.univ (fun k _ =>
        integrable_finset_sum Finset.univ (fun j _ =>
          integrable_finset_sum Finset.univ (fun l _ => hterm_int i k j l)))
  rw [hsum_step]
  simp_rw [hx_cov, hy_cov]
  have htrace : (Cx * B * Cy * Bᵀ).trace =
      ∑ i : ι, ∑ k : ι, ∑ j : κ, ∑ l : κ,
        Cx i k * B i j * Cy j l * B k l := by
    classical
    have hcy : ∀ j l, Cy l j = Cy j l := by
      intro j l
      have := congrFun (congrFun hCy_symm j) l
      simpa [Matrix.transpose_apply] using this
    have hBCB : ∀ j l, (Bᵀ * Cx * B) j l =
        ∑ i : ι, ∑ k : ι, B i j * Cx i k * B k l := by
      intro j l
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      calc
        (∑ k : ι, (∑ i : ι, B i j * Cx i k) * B k l)
            = ∑ k : ι, ∑ i : ι, B i j * Cx i k * B k l := by
                apply Finset.sum_congr rfl
                intro k _
                rw [Finset.sum_mul]
        _ = ∑ i : ι, ∑ k : ι, B i j * Cx i k * B k l := Finset.sum_comm
    calc
      (Cx * B * Cy * Bᵀ).trace
          = (Bᵀ * Cx * B * Cy).trace := by
              rw [Matrix.trace_mul_comm (Cx * B * Cy) Bᵀ]
              simp only [Matrix.mul_assoc]
      _ = ∑ j : κ, (Bᵀ * Cx * B * Cy) j j := by rfl
      _ = ∑ j : κ, ∑ l : κ, (Bᵀ * Cx * B) j l * Cy l j := by
              apply Finset.sum_congr rfl; intro j _
              simp only [Matrix.mul_apply]
      _ = ∑ j : κ, ∑ l : κ, ∑ i : ι, ∑ k : ι,
              B i j * Cx i k * B k l * Cy l j := by
              apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro l _
              rw [hBCB j l]
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_mul]
      _ = ∑ j : κ, ∑ l : κ, ∑ i : ι, ∑ k : ι,
              Cx i k * B i j * Cy j l * B k l := by
              apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro l _
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro k _
              rw [hcy j l]
              ring
      _ = ∑ j : κ, ∑ i : ι, ∑ l : κ, ∑ k : ι,
              Cx i k * B i j * Cy j l * B k l := by
              apply Finset.sum_congr rfl; intro j _
              rw [Finset.sum_comm]
      _ = ∑ i : ι, ∑ j : κ, ∑ l : κ, ∑ k : ι,
              Cx i k * B i j * Cy j l * B k l := Finset.sum_comm
      _ = ∑ i : ι, ∑ j : κ, ∑ k : ι, ∑ l : κ,
              Cx i k * B i j * Cy j l * B k l := by
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              exact Finset.sum_comm
      _ = ∑ i : ι, ∑ k : ι, ∑ j : κ, ∑ l : κ,
              Cx i k * B i j * Cy j l * B k l := by
              apply Finset.sum_congr rfl; intro i _
              exact Finset.sum_comm
  rw [htrace]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _
  ring

lemma bilin_sq_eq_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ) (xBlock : Ω → ι → ℝ) (yBlock : Ω → κ → ℝ) :
    (fun ω => (bilin B xBlock yBlock ω) ^ 2) =
      fun ω => ∑ i : ι, ∑ k : ι, ∑ j : κ, ∑ l : κ,
        (B i j * B k l) * ((xBlock ω i * xBlock ω k) * (yBlock ω j * yBlock ω l)) := by
  funext ω
  let t : ι → κ → ℝ := fun i j => xBlock ω i * B i j * yBlock ω j
  have hbilin : bilin B xBlock yBlock ω = ∑ i : ι, ∑ j : κ, t i j := by
    unfold bilin bilinVec
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [t]
    ring
  have houter :
      (∑ i : ι, ∑ j : κ, t i j) * (∑ k : ι, ∑ l : κ, t k l) =
        ∑ i : ι, ∑ k : ι,
          (∑ j : κ, t i j) * (∑ l : κ, t k l) := by
    rw [Finset.sum_mul_sum]
  have hinner : ∀ i k : ι,
      (∑ j : κ, t i j) * (∑ l : κ, t k l) =
        ∑ j : κ, ∑ l : κ,
          (B i j * B k l) * ((xBlock ω i * xBlock ω k) * (yBlock ω j * yBlock ω l)) := by
    intro i k
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    simp only [t]
    ring
  calc
    (bilin B xBlock yBlock ω) ^ 2
        = (∑ i : ι, ∑ j : κ, t i j) *
            (∑ k : ι, ∑ l : κ, t k l) := by
            rw [pow_two, hbilin]
    _ = ∑ i : ι, ∑ k : ι,
          (∑ j : κ, t i j) * (∑ l : κ, t k l) := houter
    _ = ∑ i : ι, ∑ k : ι, ∑ j : κ, ∑ l : κ,
          (B i j * B k l) * ((xBlock ω i * xBlock ω k) * (yBlock ω j * yBlock ω l)) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro k _
            exact hinner i k

lemma integrable_bilin_sq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℝ)
    (xBlock : Ω → ι → ℝ) (yBlock : Ω → κ → ℝ)
    (hx : Measurable xBlock) (hy : Measurable yBlock)
    (hxy : xBlock ⟂ᵢ[μ] yBlock)
    (hx_cov_int : ∀ i k, Integrable (fun ω => xBlock ω i * xBlock ω k) μ)
    (hy_cov_int : ∀ j l, Integrable (fun ω => yBlock ω j * yBlock ω l) μ) :
    Integrable (fun ω => (bilin B xBlock yBlock ω) ^ 2) μ := by
  classical
  rw [bilin_sq_eq_sum B xBlock yBlock]
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro k _
  apply integrable_finset_sum
  intro j _
  apply integrable_finset_sum
  intro l _
  let f : (ι → ℝ) → ℝ := fun v => v i * v k
  let g : (κ → ℝ) → ℝ := fun v => v j * v l
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have hcomp : (f ∘ xBlock) ⟂ᵢ[μ] (g ∘ yBlock) := hxy.comp hf hg
  have hmul : Integrable (fun ω => (f ∘ xBlock) ω * (g ∘ yBlock) ω) μ :=
    hcomp.integrable_mul
      (by simpa [f, Function.comp_def] using hx_cov_int i k)
      (by simpa [g, Function.comp_def] using hy_cov_int j l)
  simpa [f, g, Function.comp_def, mul_assoc] using hmul.const_mul (B i j * B k l)

end Bilinear

section FiniteRisk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def ridgeDenom {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Xᵀ * X + (lam * (n : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)

noncomputable def ridgeResolvent {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (ridgeDenom X lam)⁻¹

noncomputable def ridgeHatVec {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (w : Fin p → ℝ) (eps : Fin n → ℝ) : Fin p → ℝ :=
  ridgeResolvent X lam *ᵥ (Xᵀ *ᵥ (X *ᵥ w + eps))

noncomputable def ridgeDeltaVec {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (w : Fin p → ℝ) (eps : Fin n → ℝ) : Fin p → ℝ :=
  ridgeHatVec X lam w eps - w

noncomputable def ridgeTestError {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (w : Fin p → ℝ) (eps : Fin n → ℝ) (x : Fin p → ℝ) (eps0 : ℝ) : ℝ :=
  eps0 - x ⬝ᵥ ridgeDeltaVec X lam w eps

lemma ridgeDenom_posDef {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) : (ridgeDenom X lam).PosDef := by
  have hS : (Xᵀ * X).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self X
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hc : 0 < lam * (n : ℝ) := by exact mul_pos hlam (Nat.cast_pos.mpr hn)
  have hI : ((lam * (n : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one hc
  exact Matrix.PosDef.posSemidef_add hS hI

lemma ridgeResolvent_mul_denom {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    ridgeResolvent X lam * ridgeDenom X lam = 1 := by
  classical
  letI : Invertible (ridgeDenom X lam) :=
    (ridgeDenom_posDef X hlam hn).isUnit.invertible
  simpa [ridgeResolvent] using Matrix.mul_inv_of_invertible (ridgeDenom X lam)

lemma ridgeResolvent_denom_mul {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    ridgeDenom X lam * ridgeResolvent X lam = 1 := by
  classical
  letI : Invertible (ridgeDenom X lam) :=
    (ridgeDenom_posDef X hlam hn).isUnit.invertible
  simpa [ridgeResolvent] using Matrix.inv_mul_of_invertible (ridgeDenom X lam)

lemma ridgeResolvent_symm {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    (ridgeResolvent X lam)ᵀ = ridgeResolvent X lam := by
  classical
  let D : Matrix (Fin p) (Fin p) ℝ := ridgeDenom X lam
  have hD : D = Dᵀ := by
    unfold D ridgeDenom
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_transpose]
  have hRD : ridgeResolvent X lam * D = 1 := ridgeResolvent_mul_denom X hlam hn
  have htrans : D * (ridgeResolvent X lam)ᵀ = 1 := by
    have := congrArg Matrix.transpose hRD
    rw [Matrix.transpose_mul, Matrix.transpose_one, ← hD] at this
    exact this
  have hleft : D⁻¹ = (ridgeResolvent X lam)ᵀ := Matrix.inv_eq_right_inv htrans
  exact hleft.symm

noncomputable def ridgeA {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (-(lam * (n : ℝ))) • ridgeResolvent X lam

noncomputable def ridgeB {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    Matrix (Fin p) (Fin n) ℝ :=
  ridgeResolvent X lam * Xᵀ

noncomputable def ridgeStack {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    Matrix (Fin p) (Fin p ⊕ Fin n) ℝ :=
  Matrix.of fun i q => Sum.elim (fun j => ridgeA X lam i j) (fun l => ridgeB X lam i l) q

@[simp] lemma ridgeStack_inl {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (i : Fin p) (j : Fin p) :
    ridgeStack X lam i (Sum.inl j) = ridgeA X lam i j := rfl

@[simp] lemma ridgeStack_inr {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (i : Fin p) (j : Fin n) :
    ridgeStack X lam i (Sum.inr j) = ridgeB X lam i j := rfl

noncomputable def sampleCovariance {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • (Xᵀ * X)

noncomputable def sampleResolvent {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (sampleCovariance X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹

lemma ridgeStack_mulVec {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (w : Fin p → ℝ) (eps : Fin n → ℝ) :
    ridgeStack X lam *ᵥ Sum.elim w eps = ridgeA X lam *ᵥ w + ridgeB X lam *ᵥ eps := by
  ext i
  simp [Matrix.mulVec, dotProduct, ridgeStack, Fintype.sum_sum_type, Finset.mul_sum,
    mul_add, Finset.sum_add_distrib]

lemma ridgeHat_sub {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) (w : Fin p → ℝ) (eps : Fin n → ℝ) :
    ridgeDeltaVec X lam w eps = ridgeA X lam *ᵥ w + ridgeB X lam *ᵥ eps := by
  classical
  let S : Matrix (Fin p) (Fin p) ℝ := Xᵀ * X
  let c : ℝ := lam * (n : ℝ)
  let D : Matrix (Fin p) (Fin p) ℝ := S + c • (1 : Matrix (Fin p) (Fin p) ℝ)
  let R : Matrix (Fin p) (Fin p) ℝ := D⁻¹
  have hD : ridgeDenom X lam = D := rfl
  have hR : ridgeResolvent X lam = R := rfl
  have hRD : R * D = 1 := by
    simpa [R, D, hD, hR] using ridgeResolvent_mul_denom X hlam hn
  have hRS : R * S = 1 - c • R := by
    have hDsub : D = S + c • (1 : Matrix (Fin p) (Fin p) ℝ) := rfl
    calc
      R * S = R * (D - c • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
        rw [hDsub]; simp
      _ = R * D - c • (R * (1 : Matrix (Fin p) (Fin p) ℝ)) := by
        rw [Matrix.mul_sub, Matrix.mul_smul]
      _ = 1 - c • R := by rw [hRD]; simp
  have hcalc :
      ridgeHatVec X lam w eps = w + ridgeA X lam *ᵥ w + ridgeB X lam *ᵥ eps := by
    unfold ridgeHatVec
    rw [show Xᵀ *ᵥ (X *ᵥ w + eps) = Xᵀ *ᵥ (X *ᵥ w) + Xᵀ *ᵥ eps by rw [Matrix.mulVec_add]]
    rw [show Xᵀ *ᵥ (X *ᵥ w) = S *ᵥ w by simp [S, Matrix.mulVec_mulVec]]
    rw [Matrix.mulVec_add]
    rw [show ridgeResolvent X lam *ᵥ (S *ᵥ w) =
        (ridgeResolvent X lam * S) *ᵥ w by rw [Matrix.mulVec_mulVec]]
    rw [show ridgeResolvent X lam *ᵥ (Xᵀ *ᵥ eps) =
        (ridgeResolvent X lam * Xᵀ) *ᵥ eps by rw [Matrix.mulVec_mulVec]]
    have hRS' : ridgeResolvent X lam * S = 1 - c • ridgeResolvent X lam := by
      simpa [S, c, D, R, hD, hR] using hRS
    rw [hRS']
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [show ridgeA X lam *ᵥ w =
        (-(lam * (n : ℝ))) • (ridgeResolvent X lam *ᵥ w) by
          rw [ridgeA, Matrix.smul_mulVec]]
    rw [sub_eq_add_neg, ← neg_smul]
    rfl
  rw [ridgeDeltaVec, hcalc]
  abel

noncomputable def blockCov (p n : ℕ) (α2 : ℝ) :
    Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℝ :=
  Matrix.of fun q r =>
    match q, r with
    | Sum.inl i, Sum.inl k => if i = k then α2 / (p : ℝ) else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr j, Sum.inr l => if j = l then 1 else 0

lemma blockCov_transpose (p n : ℕ) (α2 : ℝ) :
    (blockCov p n α2)ᵀ = blockCov p n α2 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [blockCov, Matrix.transpose_apply, eq_comm]

lemma stack_blockCov_stack_transpose {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (lam α2 : ℝ) :
    ridgeStack X lam * blockCov p n α2 * (ridgeStack X lam)ᵀ =
      (α2 / (p : ℝ)) • (ridgeA X lam * (ridgeA X lam)ᵀ) +
        ridgeB X lam * (ridgeB X lam)ᵀ := by
  classical
  ext i k
  simp [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    ridgeStack, blockCov, Fintype.sum_sum_type, Finset.mul_sum,
    Finset.sum_ite_eq', mul_ite, mul_assoc]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma transpose_eq_of_posSemidef {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) : Sᵀ = S := by
  have h := hS.1
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma ridgeA_mul_transpose {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    ridgeA X lam * (ridgeA X lam)ᵀ =
      ((lam * (n : ℝ)) ^ 2) • (ridgeResolvent X lam * ridgeResolvent X lam) := by
  have hR : (ridgeResolvent X lam)ᵀ = ridgeResolvent X lam :=
    ridgeResolvent_symm X hlam hn
  calc
    ridgeA X lam * (ridgeA X lam)ᵀ
        = ((-(lam * (n : ℝ))) • ridgeResolvent X lam) *
            ((-(lam * (n : ℝ))) • (ridgeResolvent X lam)ᵀ) := by
            simp [ridgeA, Matrix.transpose_smul, Matrix.transpose_neg]
    _ = ((-(lam * (n : ℝ))) * (-(lam * (n : ℝ)))) •
          (ridgeResolvent X lam * (ridgeResolvent X lam)ᵀ) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ((lam * (n : ℝ)) ^ 2) • (ridgeResolvent X lam * ridgeResolvent X lam) := by
            rw [hR]
            ring_nf

lemma ridgeB_mul_transpose {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    ridgeB X lam * (ridgeB X lam)ᵀ =
      ridgeResolvent X lam * (Xᵀ * X) * ridgeResolvent X lam := by
  have hR : (ridgeResolvent X lam)ᵀ = ridgeResolvent X lam :=
    ridgeResolvent_symm X hlam hn
  calc
    ridgeB X lam * (ridgeB X lam)ᵀ
        = (ridgeResolvent X lam * Xᵀ) * (X * (ridgeResolvent X lam)ᵀ) := by
            simp [ridgeB, Matrix.transpose_mul]
    _ = ridgeResolvent X lam * Xᵀ * X * ridgeResolvent X lam := by
            rw [hR]
            simp only [Matrix.mul_assoc]
    _ = ridgeResolvent X lam * (Xᵀ * X) * ridgeResolvent X lam := by
            simp only [Matrix.mul_assoc]

lemma resolvent_mul_S_mul_resolvent {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    ridgeResolvent X lam * (Xᵀ * X) * ridgeResolvent X lam =
      ridgeResolvent X lam - (lam * (n : ℝ)) • (ridgeResolvent X lam * ridgeResolvent X lam) := by
  classical
  let S : Matrix (Fin p) (Fin p) ℝ := Xᵀ * X
  let c : ℝ := lam * (n : ℝ)
  let D : Matrix (Fin p) (Fin p) ℝ := ridgeDenom X lam
  let R : Matrix (Fin p) (Fin p) ℝ := ridgeResolvent X lam
  have hRD : R * D = 1 := ridgeResolvent_mul_denom X hlam hn
  have hD : D = S + c • (1 : Matrix (Fin p) (Fin p) ℝ) := rfl
  have hRS : R * S = 1 - c • R := by
    calc
      R * S = R * (D - c • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
        rw [hD]; simp
      _ = R * D - c • (R * 1) := by rw [Matrix.mul_sub, Matrix.mul_smul]
      _ = 1 - c • R := by rw [hRD]; simp
  calc
    R * S * R = (R * S) * R := by simp only [Matrix.mul_assoc]
    _ = (1 - c • R) * R := by rw [hRS]
    _ = R - c • (R * R) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]

lemma sampleCov_hatDenom {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (hn : n ≠ 0) :
    ((n : ℝ)⁻¹ • (Xᵀ * X) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) =
      (n : ℝ)⁻¹ • ridgeDenom X lam := by
  ext i j
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [ridgeDenom, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.one_apply, smul_eq_mul]
  field_simp [hnR]

lemma hatResolvent_eq {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) :
    ((n : ℝ)⁻¹ • (Xᵀ * X) + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      (n : ℝ) • ridgeResolvent X lam := by
  classical
  let D : Matrix (Fin p) (Fin p) ℝ := ridgeDenom X lam
  let R : Matrix (Fin p) (Fin p) ℝ := ridgeResolvent X lam
  have hn0 : (n : ℝ) ≠ 0 := by exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hDR : D * R = 1 := ridgeResolvent_denom_mul X hlam hn
  have hA : ((n : ℝ)⁻¹ • (Xᵀ * X) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) =
      (n : ℝ)⁻¹ • D := by simpa [D] using sampleCov_hatDenom X lam (Nat.ne_of_gt hn)
  have hprod : ((n : ℝ)⁻¹ • D) * ((n : ℝ) • R) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn0
    rw [this, one_smul, hDR]
  rw [hA]
  exact Matrix.inv_eq_right_inv hprod

lemma trace_ridgeStack_cov_eq {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (S0 : Matrix (Fin p) (Fin p) ℝ)
    (hS0 : S0.PosSemidef) {lam α2 : ℝ} (hlam : 0 < lam) :
    (S0 * ridgeStack X lam * blockCov p n α2 * (ridgeStack X lam)ᵀ).trace =
      (α2 / (p : ℝ)) * ((lam * (n : ℝ)) ^ 2) *
          (S0 * ridgeResolvent X lam * ridgeResolvent X lam).trace +
        (S0 * ridgeResolvent X lam).trace -
          (lam * (n : ℝ)) * (S0 * ridgeResolvent X lam * ridgeResolvent X lam).trace := by
  classical
  let R : Matrix (Fin p) (Fin p) ℝ := ridgeResolvent X lam
  let T : Matrix (Fin p) (Fin p) ℝ := S0
  have hS0T : S0ᵀ = S0 := transpose_eq_of_posSemidef hS0
  have hC : ridgeStack X lam * blockCov p n α2 * (ridgeStack X lam)ᵀ =
      (α2 / (p : ℝ)) • (ridgeA X lam * (ridgeA X lam)ᵀ) +
        ridgeB X lam * (ridgeB X lam)ᵀ := stack_blockCov_stack_transpose X lam α2
  have hAt : ridgeA X lam * (ridgeA X lam)ᵀ =
      ((lam * (n : ℝ)) ^ 2) • (R * R) := ridgeA_mul_transpose X hlam hn
  have hBt : ridgeB X lam * (ridgeB X lam)ᵀ =
      R * (Xᵀ * X) * R := ridgeB_mul_transpose X hlam hn
  have hBR : R * (Xᵀ * X) * R = R - (lam * (n : ℝ)) • (R * R) :=
    resolvent_mul_S_mul_resolvent X hlam hn
  have htr_add : ∀ A B : Matrix (Fin p) (Fin p) ℝ,
      (S0 * (A + B)).trace = (S0 * A).trace + (S0 * B).trace := by
    intro A B
    rw [Matrix.mul_add, Matrix.trace_add]
  have htr_smul : ∀ (c : ℝ) (A : Matrix (Fin p) (Fin p) ℝ),
      (S0 * (c • A)).trace = c * (S0 * A).trace := by
    intro c A
    rw [Matrix.mul_smul, Matrix.trace_smul]
    rfl
  calc
    (S0 * ridgeStack X lam * blockCov p n α2 * (ridgeStack X lam)ᵀ).trace
        = (S0 * (ridgeStack X lam * blockCov p n α2 * (ridgeStack X lam)ᵀ)).trace := by
            simp only [Matrix.mul_assoc]
    _ = (S0 * ((α2 / (p : ℝ)) • (ridgeA X lam * (ridgeA X lam)ᵀ) +
          ridgeB X lam * (ridgeB X lam)ᵀ)).trace := by rw [hC]
    _ = (α2 / (p : ℝ)) * (S0 * (ridgeA X lam * (ridgeA X lam)ᵀ)).trace +
          (S0 * (ridgeB X lam * (ridgeB X lam)ᵀ)).trace := by
            rw [htr_add, htr_smul]
    _ = (α2 / (p : ℝ)) * (S0 * (((lam * (n : ℝ)) ^ 2) • (R * R))).trace +
          (S0 * (R * (Xᵀ * X) * R)).trace := by rw [hAt, hBt]
    _ = (α2 / (p : ℝ)) * (((lam * (n : ℝ)) ^ 2) * (S0 * (R * R)).trace) +
          (S0 * (R - (lam * (n : ℝ)) • (R * R))).trace := by
            rw [htr_smul, hBR]
    _ = (α2 / (p : ℝ)) * ((lam * (n : ℝ)) ^ 2) * (S0 * R * R).trace +
          (S0 * R).trace - (lam * (n : ℝ)) * (S0 * R * R).trace := by
            rw [Matrix.mul_sub, Matrix.trace_sub, htr_smul]
            simp only [Matrix.mul_assoc]
            ring

lemma trace_ridgeStack_cov_eq_hat {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (S0 : Matrix (Fin p) (Fin p) ℝ)
    (hS0 : S0.PosSemidef) {lam α2 : ℝ} (hlam : 0 < lam) :
    (S0 * ridgeStack X lam * blockCov p n α2 * (ridgeStack X lam)ᵀ).trace =
      (n : ℝ)⁻¹ * (S0 * sampleResolvent X lam).trace +
        (lam * (lam * α2 - (p : ℝ) / (n : ℝ)) / (p : ℝ)) *
          (S0 * (sampleResolvent X lam * sampleResolvent X lam)).trace := by
  classical
  let R : Matrix (Fin p) (Fin p) ℝ := ridgeResolvent X lam
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hH : sampleResolvent X lam = (n : ℝ) • R := by
    simpa [sampleResolvent, sampleCovariance, R] using hatResolvent_eq X hlam hn
  have hR : R = (n : ℝ)⁻¹ • sampleResolvent X lam := by
    rw [hH, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have hR1 : S0 * R = (n : ℝ)⁻¹ • (S0 * sampleResolvent X lam) := by
    rw [hR, Matrix.mul_smul]
  have hRR : S0 * R * R =
      ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) • (S0 * (sampleResolvent X lam * sampleResolvent X lam)) := by
    rw [hR]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  have htrR : (S0 * R).trace = (n : ℝ)⁻¹ * (S0 * sampleResolvent X lam).trace := by
    rw [hR1, Matrix.trace_smul]
    rfl
  have htrRR : (S0 * R * R).trace =
      (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * (S0 * (sampleResolvent X lam * sampleResolvent X lam)).trace := by
    rw [hRR, Matrix.trace_smul]
    rfl
  rw [trace_ridgeStack_cov_eq hp hn X S0 hS0 hlam]
  rw [htrR, htrRR]
  field_simp [hp0, hn0]
  ring

lemma integrable_of_integrable_sq {f : Ω → ℝ}
    (hmeas : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun ω => f ω * f ω) μ) : Integrable f μ := by
  have hg : Integrable (fun ω => 1 + f ω * f ω) μ := (integrable_const 1).add hf2
  refine hg.mono' hmeas ?_
  filter_upwards with ω
  have h1 : 0 ≤ (|f ω| - 1) ^ 2 := sq_nonneg _
  have hsq : (|f ω|) ^ 2 = (f ω) ^ 2 := sq_abs (f ω)
  have hle : |f ω| ≤ 1 + f ω * f ω := by nlinarith
  simpa [Real.norm_eq_abs] using hle

lemma dot_ridgeDelta_eq_bilin {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) (w : Fin p → ℝ) (eps : Fin n → ℝ) (x : Fin p → ℝ) :
    x ⬝ᵥ ridgeDeltaVec X lam w eps =
      bilinVec (ridgeStack X lam) x (Sum.elim w eps) := by
  classical
  rw [ridgeHat_sub X hlam hn]
  unfold bilinVec
  simp only [dotProduct, Pi.add_apply, Matrix.mulVec, ridgeStack_inl, ridgeStack_inr,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, mul_add,
    Finset.sum_add_distrib]

lemma ridgeTestError_eq_sub_bilin {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hlam : 0 < lam) (hn : 0 < n) (w : Fin p → ℝ) (eps : Fin n → ℝ)
    (x : Fin p → ℝ) (eps0 : ℝ) :
    ridgeTestError X lam w eps x eps0 =
      eps0 - bilinVec (ridgeStack X lam) x (Sum.elim w eps) := by
  rw [ridgeTestError, dot_ridgeDelta_eq_bilin X hlam hn]

lemma integral_ridgeTestError_sq {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (S0 : Matrix (Fin p) (Fin p) ℝ)
    (hS0 : S0.PosSemidef) {lam α2 : ℝ} (hlam : 0 < lam)
    (w : Ω → Fin p → ℝ) (eps : Ω → Fin n → ℝ)
    (x : Ω → Fin p → ℝ) (eps0 : Ω → ℝ)
    (hw : Measurable w) (heps : Measurable eps)
    (hx : Measurable x) (heps0 : Measurable eps0)
    (hWeps : w ⟂ᵢ[μ] eps)
    (hWE_x : (fun ω => (w ω, eps ω)) ⟂ᵢ[μ] x)
    (hWEX_eps0 : (fun ω => ((w ω, eps ω), x ω)) ⟂ᵢ[μ] eps0)
    (hw_mean : ∀ i, ∫ ω, w ω i ∂μ = 0)
    (heps_mean : ∀ j, ∫ ω, eps ω j ∂μ = 0)
    (heps0_mean : ∫ ω, eps0 ω ∂μ = 0)
    (hw_cov_int : ∀ i k, Integrable (fun ω => w ω i * w ω k) μ)
    (heps_cov_int : ∀ j l, Integrable (fun ω => eps ω j * eps ω l) μ)
    (hx_cov_int : ∀ i k, Integrable (fun ω => x ω i * x ω k) μ)
    (heps0_sq_int : Integrable (fun ω => eps0 ω * eps0 ω) μ)
    (hw_cov : ∀ i k, ∫ ω, w ω i * w ω k ∂μ =
      if i = k then α2 / (p : ℝ) else 0)
    (heps_cov : ∀ j l, ∫ ω, eps ω j * eps ω l ∂μ =
      if j = l then 1 else 0)
    (hx_cov : ∀ i k, ∫ ω, x ω i * x ω k ∂μ = S0 i k)
    (heps0_sq : ∫ ω, eps0 ω * eps0 ω ∂μ = 1) :
    ∫ ω, (ridgeTestError X lam (w ω) (eps ω) (x ω) (eps0 ω)) ^ 2 ∂μ =
      1 + (n : ℝ)⁻¹ * (S0 * sampleResolvent X lam).trace +
        (lam * (lam * α2 - (p : ℝ) / (n : ℝ)) / (p : ℝ)) *
          (S0 * (sampleResolvent X lam * sampleResolvent X lam)).trace := by
  classical
  let z : Ω → Fin p ⊕ Fin n → ℝ := fun ω => Sum.elim (w ω) (eps ω)
  let B : Matrix (Fin p) (Fin p ⊕ Fin n) ℝ := ridgeStack X lam
  let L : Ω → ℝ := fun ω => bilinVec B (x ω) (z ω)
  have hz_meas : Measurable z := by
    rw [measurable_pi_iff]
    intro q
    rcases q with i | j
    · simpa [z] using (measurable_pi_apply i).comp hw
    · simpa [z] using (measurable_pi_apply j).comp heps
  have hx_z : x ⟂ᵢ[μ] z := by
    let phi : (Fin p → ℝ) × (Fin n → ℝ) → (Fin p ⊕ Fin n → ℝ) :=
      fun u => Sum.elim u.1 u.2
    have hphi : Measurable phi := by
      rw [measurable_pi_iff]
      intro q
      rcases q with i | j
      · simpa [phi] using (measurable_pi_apply i).comp measurable_fst
      · simpa [phi] using (measurable_pi_apply j).comp measurable_snd
    have h := hWE_x.symm.comp measurable_id hphi
    simpa [z, phi, Function.comp_def] using h
  have hw_int : ∀ i, Integrable (fun ω => w ω i) μ := by
    intro i
    apply integrable_of_integrable_sq
    · exact ((measurable_pi_apply i).comp hw).aestronglyMeasurable
    · simpa using hw_cov_int i i
  have heps_int : ∀ j, Integrable (fun ω => eps ω j) μ := by
    intro j
    apply integrable_of_integrable_sq
    · exact ((measurable_pi_apply j).comp heps).aestronglyMeasurable
    · simpa using heps_cov_int j j
  have heps0_int : Integrable eps0 μ := by
    apply integrable_of_integrable_sq
    · exact heps0.aestronglyMeasurable
    · simpa using heps0_sq_int
  have hcross_int : ∀ i j, Integrable (fun ω => w ω i * eps ω j) μ := by
    intro i j
    have hcomp : (fun ω => w ω i) ⟂ᵢ[μ] (fun ω => eps ω j) :=
      hWeps.comp (measurable_pi_apply i) (measurable_pi_apply j)
    exact hcomp.integrable_mul (hw_int i) (heps_int j)
  have hcross_zero : ∀ i j, ∫ ω, w ω i * eps ω j ∂μ = 0 := by
    intro i j
    have hcomp : (fun ω => w ω i) ⟂ᵢ[μ] (fun ω => eps ω j) :=
      hWeps.comp (measurable_pi_apply i) (measurable_pi_apply j)
    have h := hcomp.integral_mul_eq_mul_integral
      ((measurable_pi_apply i).comp hw).aestronglyMeasurable
      ((measurable_pi_apply j).comp heps).aestronglyMeasurable
    simpa [Pi.mul_apply, hw_mean i, heps_mean j] using h
  have hz_cov_int : ∀ q r,
      Integrable (fun ω => z ω q * z ω r) μ := by
    intro q r
    rcases q with i | j <;> rcases r with k | m
    · simpa [z] using hw_cov_int i k
    · simpa [z] using hcross_int i m
    · simp only [z, Sum.elim_inr, Sum.elim_inl]
      have hcomp : (fun ω => eps ω j) ⟂ᵢ[μ] (fun ω => w ω k) :=
        hWeps.symm.comp (measurable_pi_apply j) (measurable_pi_apply k)
      exact hcomp.integrable_mul (heps_int j) (hw_int k)
    · simpa [z] using heps_cov_int j m
  have hz_cov : ∀ q r,
      ∫ ω, z ω q * z ω r ∂μ = blockCov p n α2 q r := by
    intro q r
    rcases q with i | j <;> rcases r with k | m
    · simpa [z, blockCov] using hw_cov i k
    · simpa [z, blockCov] using hcross_zero i m
    · simp only [z, Sum.elim_inr, Sum.elim_inl, blockCov, Matrix.of_apply]
      have hcomp : (fun ω => eps ω j) ⟂ᵢ[μ] (fun ω => w ω k) :=
        hWeps.symm.comp (measurable_pi_apply j) (measurable_pi_apply k)
      have h := hcomp.integral_mul_eq_mul_integral
        ((measurable_pi_apply j).comp heps).aestronglyMeasurable
        ((measurable_pi_apply k).comp hw).aestronglyMeasurable
      simpa [Pi.mul_apply, heps_mean j, hw_mean k] using h
    · simpa [z, blockCov] using heps_cov j m
  have hL2_int : Integrable (fun ω => (L ω) ^ 2) μ := by
    simpa [L, B] using
      (integrable_bilin_sq (μ := μ) B x z hx hz_meas hx_z hx_cov_int hz_cov_int)
  have hL_meas : Measurable L := by
    dsimp [L, bilinVec]
    fun_prop
  have hL_int : Integrable L μ :=
    integrable_of_integrable_sq hL_meas.aestronglyMeasurable (by simpa [pow_two] using hL2_int)
  have heps0_L_indep : eps0 ⟂ᵢ[μ] L := by
    let zfun : ((Fin p → ℝ) × (Fin n → ℝ)) × (Fin p → ℝ) → (Fin p ⊕ Fin n → ℝ) :=
      fun u => Sum.elim u.1.1 u.1.2
    have hzfun : Measurable zfun := by
      rw [measurable_pi_iff]
      intro q
      rcases q with i | j
      · simpa [zfun] using
          (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
      · simpa [zfun] using
          (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    have hBilin : Measurable (fun v : (Fin p → ℝ) × (Fin p ⊕ Fin n → ℝ) =>
        bilinVec B v.1 v.2) := by
      dsimp [bilinVec]
      fun_prop
    have hpair : Measurable (fun u : ((Fin p → ℝ) × (Fin n → ℝ)) × (Fin p → ℝ) =>
        (u.2, zfun u)) := Measurable.prodMk measurable_snd hzfun
    let psi : ((Fin p → ℝ) × (Fin n → ℝ)) × (Fin p → ℝ) → ℝ :=
      fun u => bilinVec B u.2 (zfun u)
    have hpsi : Measurable psi := by
      have := hBilin.comp hpair
      simpa [psi, Function.comp_def] using this
    have h := hWEX_eps0.symm.comp measurable_id hpsi
    simpa [L, z, zfun, psi, Function.comp_def] using h
  have hcross_int2 : Integrable (fun ω => eps0 ω * L ω) μ :=
    heps0_L_indep.integrable_mul heps0_int hL_int
  have hcross_zero2 : ∫ ω, eps0 ω * L ω ∂μ = 0 := by
    have h := heps0_L_indep.integral_mul_eq_mul_integral heps0.aestronglyMeasurable
      hL_meas.aestronglyMeasurable
    simpa [Pi.mul_apply, heps0_mean] using h
  have hsq : (fun ω => (ridgeTestError X lam (w ω) (eps ω) (x ω) (eps0 ω)) ^ 2) =
      fun ω => ((L ω) ^ 2 + (eps0 ω) ^ 2) - 2 * (eps0 ω * L ω) := by
    funext ω
    rw [ridgeTestError_eq_sub_bilin X hlam hn]
    simp only [L, z, B]
    ring
  have hL2_eq : ∫ ω, (L ω) ^ 2 ∂μ =
      (S0 * B * blockCov p n α2 * Bᵀ).trace := by
    simpa [L, B] using
      (integral_bilin_sq (μ := μ) B x z hx hz_meas hx_z S0 (blockCov p n α2)
        (blockCov_transpose p n α2) hx_cov_int hz_cov_int hx_cov hz_cov)
  rw [hsq]
  have heps0_sq_int' : Integrable (fun ω => (eps0 ω) ^ 2) μ := by
    simpa [pow_two] using heps0_sq_int
  have h1 : Integrable (fun ω => (L ω) ^ 2 + (eps0 ω) ^ 2) μ :=
    hL2_int.add heps0_sq_int'
  have h2 : Integrable (fun ω => 2 * (eps0 ω * L ω)) μ := hcross_int2.const_mul 2
  rw [integral_sub h1 h2]
  rw [integral_add hL2_int heps0_sq_int']
  rw [integral_const_mul]
  have heps0_sq' : ∫ ω, (eps0 ω) ^ 2 ∂μ = 1 := by
    simpa [pow_two] using heps0_sq
  simp [heps0_sq', hcross_zero2]
  rw [hL2_eq]
  dsimp [B]
  rw [trace_ridgeStack_cov_eq_hat hp hn X S0 hS0 hlam]
  ring

end FiniteRisk

end RidgeRMT
