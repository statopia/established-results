import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace ProbeBilin

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def bilin {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (x : Ω → Fin m → ℝ) (y : Ω → Fin n → ℝ) : Ω → ℝ :=
  fun ω => ∑ i, x ω i * ∑ j, B i j * y ω j

lemma integral_pair_mul_pair {m n : ℕ}
    (xBlock : Ω → Fin m → ℝ) (yBlock : Ω → Fin n → ℝ)
    (hx : Measurable xBlock) (hy : Measurable yBlock)
    (hxy : xBlock ⟂ᵢ[μ] yBlock)
    (i k : Fin m) (j l : Fin n) :
    ∫ ω, (xBlock ω i * xBlock ω k) * (yBlock ω j * yBlock ω l) ∂μ =
      (∫ ω, xBlock ω i * xBlock ω k ∂μ) *
        (∫ ω, yBlock ω j * yBlock ω l ∂μ) := by
  let f : (Fin m → ℝ) → ℝ := fun v => v i * v k
  let g : (Fin n → ℝ) → ℝ := fun v => v j * v l
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  have hcomp : (f ∘ xBlock) ⟂ᵢ[μ] (g ∘ yBlock) := hxy.comp hf hg
  have hfx : AEStronglyMeasurable (f ∘ xBlock) μ := (hf.comp hx).aestronglyMeasurable
  have hgy : AEStronglyMeasurable (g ∘ yBlock) μ := (hg.comp hy).aestronglyMeasurable
  simpa [f, g, Function.comp_def] using
    hcomp.integral_mul_eq_mul_integral hfx hgy

lemma integral_bilin_sq {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ)
    (xBlock : Ω → Fin m → ℝ) (yBlock : Ω → Fin n → ℝ)
    (hx : Measurable xBlock) (hy : Measurable yBlock)
    (hxy : xBlock ⟂ᵢ[μ] yBlock)
    (Cx : Matrix (Fin m) (Fin m) ℝ) (Cy : Matrix (Fin n) (Fin n) ℝ)
    (hCy_symm : Cyᵀ = Cy)
    (hx_cov_int : ∀ i k, Integrable (fun ω => xBlock ω i * xBlock ω k) μ)
    (hy_cov_int : ∀ j l, Integrable (fun ω => yBlock ω j * yBlock ω l) μ)
    (hx_cov : ∀ i k, ∫ ω, xBlock ω i * xBlock ω k ∂μ = Cx i k)
    (hy_cov : ∀ j l, ∫ ω, yBlock ω j * yBlock ω l ∂μ = Cy j l) :
    ∫ ω, (bilin B xBlock yBlock ω) ^ 2 ∂μ =
      (Cx * B * Cy * Bᵀ).trace := by
  classical
  have hexpand : (fun ω => (bilin B xBlock yBlock ω) ^ 2) =
      fun ω => ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin n, ∑ l : Fin n,
        (B i j * B k l) * ((xBlock ω i * xBlock ω k) * (yBlock ω j * yBlock ω l)) := by
    funext ω
    let t : Fin m → Fin n → ℝ := fun i j => xBlock ω i * B i j * yBlock ω j
    have hbilin : bilin B xBlock yBlock ω = ∑ i : Fin m, ∑ j : Fin n, t i j := by
      unfold bilin
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [t]
      ring
    have houter :
        (∑ i : Fin m, ∑ j : Fin n, t i j) * (∑ k : Fin m, ∑ l : Fin n, t k l) =
          ∑ i : Fin m, ∑ k : Fin m,
            (∑ j : Fin n, t i j) * (∑ l : Fin n, t k l) := by
      rw [Finset.sum_mul_sum]
    have hinner : ∀ i k : Fin m,
        (∑ j : Fin n, t i j) * (∑ l : Fin n, t k l) =
          ∑ j : Fin n, ∑ l : Fin n,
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
          = (∑ i : Fin m, ∑ j : Fin n, t i j) *
              (∑ k : Fin m, ∑ l : Fin n, t k l) := by
              rw [pow_two, hbilin]
      _ = ∑ i : Fin m, ∑ k : Fin m,
            (∑ j : Fin n, t i j) * (∑ l : Fin n, t k l) := houter
      _ = ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin n, ∑ l : Fin n,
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
    let f : (Fin m → ℝ) → ℝ := fun v => v i * v k
    let g : (Fin n → ℝ) → ℝ := fun v => v j * v l
    have hf : Measurable f := by fun_prop
    have hg : Measurable g := by fun_prop
    have hcomp : (f ∘ xBlock) ⟂ᵢ[μ] (g ∘ yBlock) := hxy.comp hf hg
    have hmul : Integrable (fun ω => (f ∘ xBlock) ω * (g ∘ yBlock) ω) μ :=
      hcomp.integrable_mul
        (by simpa [f, Function.comp_def] using hx_cov_int i k)
        (by simpa [g, Function.comp_def] using hy_cov_int j l)
    simpa [f, g, Function.comp_def, mul_assoc] using hmul.const_mul (B i j * B k l)
  -- helper: integral of finite sum
  have hsum_step : ∫ ω, (∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin n, ∑ l : Fin n,
      (B i j * B k l) * ((xBlock ω i * xBlock ω k) *
        (yBlock ω j * yBlock ω l))) ∂μ =
      ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin n, ∑ l : Fin n,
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
  -- trace computation
  have htrace : (Cx * B * Cy * Bᵀ).trace =
      ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin n, ∑ l : Fin n,
        Cx i k * B i j * Cy j l * B k l := by
    classical
    have hcy : ∀ j l, Cy l j = Cy j l := by
      intro j l
      have := congrFun (congrFun hCy_symm j) l
      simpa [Matrix.transpose_apply] using this
    have hBCB : ∀ j l, (Bᵀ * Cx * B) j l =
        ∑ i : Fin m, ∑ k : Fin m, B i j * Cx i k * B k l := by
      intro j l
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      calc
        (∑ k : Fin m, (∑ i : Fin m, B i j * Cx i k) * B k l)
            = ∑ k : Fin m, ∑ i : Fin m, B i j * Cx i k * B k l := by
                apply Finset.sum_congr rfl
                intro k _
                rw [Finset.sum_mul]
        _ = ∑ i : Fin m, ∑ k : Fin m, B i j * Cx i k * B k l :=
                Finset.sum_comm
    calc
      (Cx * B * Cy * Bᵀ).trace
          = (Bᵀ * Cx * B * Cy).trace := by
              rw [Matrix.trace_mul_comm (Cx * B * Cy) Bᵀ]
              simp only [Matrix.mul_assoc]
      _ = ∑ j : Fin n, (Bᵀ * Cx * B * Cy) j j := by rfl
      _ = ∑ j : Fin n, ∑ l : Fin n, (Bᵀ * Cx * B) j l * Cy l j := by
              apply Finset.sum_congr rfl; intro j _
              simp only [Matrix.mul_apply]
      _ = ∑ j : Fin n, ∑ l : Fin n, ∑ i : Fin m, ∑ k : Fin m,
              B i j * Cx i k * B k l * Cy l j := by
              apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro l _
              rw [hBCB j l]
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_mul]
      _ = ∑ j : Fin n, ∑ l : Fin n, ∑ i : Fin m, ∑ k : Fin m,
              Cx i k * B i j * Cy j l * B k l := by
              apply Finset.sum_congr rfl; intro j _
              apply Finset.sum_congr rfl; intro l _
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro k _
              rw [hcy j l]
              ring
      _ = ∑ j : Fin n, ∑ i : Fin m, ∑ l : Fin n, ∑ k : Fin m,
              Cx i k * B i j * Cy j l * B k l := by
              apply Finset.sum_congr rfl; intro j _
              rw [Finset.sum_comm]
      _ = ∑ i : Fin m, ∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin m,
              Cx i k * B i j * Cy j l * B k l := Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin m, ∑ l : Fin n,
              Cx i k * B i j * Cy j l * B k l := by
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              exact Finset.sum_comm
      _ = ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin n, ∑ l : Fin n,
              Cx i k * B i j * Cy j l * B k l := by
              apply Finset.sum_congr rfl; intro i _
              exact Finset.sum_comm
  rw [htrace]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro l _
  ring

end ProbeBilin
