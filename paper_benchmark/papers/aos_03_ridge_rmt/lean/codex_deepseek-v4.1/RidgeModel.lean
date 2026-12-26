import RidgeComplex
import RidgeProb

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Matrix Uniformity MatrixOrder
open Matrix

namespace RidgeRMT

instance measurableSpaceMatrix {m n : Type*} {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs (MeasurableSpace (m → n → α))

structure HighDimModel (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : ProbabilityMeasure ℝ) (γ α2 C C12 : ℝ) where
  p : ℕ → ℕ
  n : ℕ → ℕ
  hp : ∀ k, 0 < p k
  hn : ∀ k, 0 < n k
  hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop
  hn_top : Tendsto (fun k => (n k : ℝ)) atTop atTop
  hγ : 0 < γ
  hα2 : 0 < α2
  hC : 0 ≤ C
  hC12 : 0 ≤ C12
  hγp : Tendsto (fun k => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 γ)
  S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ
  hS : ∀ k, (S k).PosSemidef
  hS_bound : ∀ k (i : Fin (p k)), (hS k).1.eigenvalues i ≤ C
  hS_conv : Tendsto (fun k => spectralMeasure (S k) (hS k) (hp k)) atTop (𝓝 H)
  Z : ∀ k, Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ
  hZ_meas : ∀ k, Measurable (Z k)
  hZ_iindep : ∀ k,
    iIndepFun (fun (q : Fin (n k) × Fin (p k)) (ω : Ω) => Z k ω q.1 q.2) μ
  hZ_ident : ∀ k (q r : Fin (n k) × Fin (p k)),
    IdentDistrib (fun ω => Z k ω q.1 q.2) (fun ω => Z k ω r.1 r.2) μ μ
  hZ_mean : ∀ k (q : Fin (n k) × Fin (p k)),
    ∫ ω, Z k ω q.1 q.2 ∂μ = 0
  hZ_var : ∀ k (q : Fin (n k) × Fin (p k)),
    ∫ ω, (Z k ω q.1 q.2) ^ 2 ∂μ = 1
  hZ_moment12 : ∀ k (q : Fin (n k) × Fin (p k)),
    Integrable (fun ω => |Z k ω q.1 q.2| ^ 12) μ ∧
      ∫ ω, |Z k ω q.1 q.2| ^ 12 ∂μ ≤ C12
  U : ∀ k, Ω → RidgeAux (p k) (n k)
  hU : ∀ k, RidgeAuxLaws μ (S k) α2 (U k)
  hZ_indep_U : ∀ k, (fun ω => Z k ω) ⟂ᵢ[μ] (U k)

namespace HighDimModel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {H : ProbabilityMeasure ℝ} {γ α2 C C12 : ℝ}

noncomputable def X (M : HighDimModel Ω μ H γ α2 C C12) (k : ℕ) (ω : Ω) :
    Matrix (Fin (M.n k)) (Fin (M.p k)) ℝ :=
  M.Z k ω * CFC.sqrt (M.S k)

lemma supportedH (M : HighDimModel Ω μ H γ α2 C C12) :
    SupportedOnNonnegBounded H :=
  support_of_spectral_convergence (p := M.p) (S := M.S) M.hS M.hp M.hC M.hS_bound
    M.hS_conv

lemma measurable_matrix_mul_const {p n : ℕ}
    (Z : Ω → Matrix (Fin n) (Fin p) ℝ) (hZ : Measurable Z)
    (C0 : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (fun ω => Z ω * C0) := by
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro j
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum _ fun l _ => ?_
  have hZil : Measurable (fun ω => Z ω i l) :=
    let h1 : Measurable (fun A : Fin n → Fin p → ℝ => A i l) :=
      (measurable_pi_apply l).comp (measurable_pi_apply i)
    h1.comp hZ
  exact hZil.mul measurable_const

lemma measurable_X (M : HighDimModel Ω μ H γ α2 C C12) (k : ℕ) :
    Measurable (M.X k) := by
  simpa [X] using measurable_matrix_mul_const (M.Z k) (M.hZ_meas k) (CFC.sqrt (M.S k))

lemma indep_X_U (M : HighDimModel Ω μ H γ α2 C C12) (k : ℕ) :
    (M.X k) ⟂ᵢ[μ] (M.U k) := by
  have hmul : Measurable (fun A : Matrix (Fin (M.n k)) (Fin (M.p k)) ℝ =>
      A * CFC.sqrt (M.S k)) :=
    measurable_matrix_mul_const (p := M.p k) (n := M.n k) id measurable_id _
  have hcomp := (M.hZ_indep_U k).comp hmul measurable_id
  simpa [X, Function.comp_def] using hcomp

noncomputable def conditionalRisk (M : HighDimModel Ω μ H γ α2 C C12)
    (k : ℕ) (lam : ℝ) : Ω → ℝ :=
  μ[fun ω => ridgeErrorSqOfAux (p := M.p k) (n := M.n k) lam (M.X k ω, M.U k ω) |
    MeasurableSpace.comap (M.X k) inferInstance]

lemma conditionalRisk_eq_ridgeRiskDesign (M : HighDimModel Ω μ H γ α2 C C12)
    (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    M.conditionalRisk k lam =ᵐ[μ]
      fun ω => ridgeRiskDesign (M.S k) (M.X k ω) α2 lam := by
  have hD : Measurable (M.X k) := M.measurable_X k
  have hIndep : (M.X k) ⟂ᵢ[μ] (M.U k) := M.indep_X_U k
  have h := condExp_ridgeRisk_eq_design (μ := μ) (M.hp k) (M.hn k) (M.S k) (M.hS k)
    (α2 := α2) (lam := lam) hlam (M.X k) (M.U k) hD hIndep (M.hU k)
  simpa [conditionalRisk] using h

end HighDimModel

end RidgeRMT
