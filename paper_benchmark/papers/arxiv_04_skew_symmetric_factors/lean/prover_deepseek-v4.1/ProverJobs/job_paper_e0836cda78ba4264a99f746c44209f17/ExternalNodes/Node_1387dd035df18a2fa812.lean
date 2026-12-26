import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base

namespace PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open Filter Topology MeasureTheory ProbabilityTheory in (∀ (N : ℕ → ℕ)
    (hN : ∀ n : ℕ, 1 ≤ N n)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 1 / 2)
    (δ : ℝ) (hδ : 0 < δ)
    (μp : ℕ → ℝ) (hμp : ∀ p : ℕ, 0 < μp p)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ∀ (n : ℕ) (i j : Fin (N n)), Ω → ℂ)
    (h_meas : ∀ (n : ℕ), 3 ≤ N n → ∀ (i j : Fin (N n)), Measurable (h n i j))
    (h_indep : ∀ (n : ℕ), 3 ≤ N n →
      ProbabilityTheory.iIndepFun
        (fun ij : {p : Fin (N n) × Fin (N n) // (p.1 : ℕ) ≤ (p.2 : ℕ)} => h n ij.1.1 ij.1.2) P)
    (h_herm : ∀ (n : ℕ) (i j : Fin (N n)) (ω : Ω), h n i j ω = star (h n j i ω))
    (h_diag_real : ∀ (n : ℕ) (i : Fin (N n)) (ω : Ω), (h n i i ω).im = 0)
    (h_mean : ∀ (n : ℕ), 3 ≤ N n → ∀ (i j : Fin (N n)),
      ∫ ω, h n i j ω ∂P = 0)
    (S : ∀ n : ℕ, Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hS_real : ∀ n : ℕ, 3 ≤ N n → ∀ (i j : Fin (N n)),
      S n i j = (∫ ω, h n i j ω * star (h n i j ω) ∂P).re)
    (hS_symm : ∀ n : ℕ, 3 ≤ N n → ∀ (i j : Fin (N n)), S n i j = S n j i)
    (hS_stoch : ∀ n : ℕ, 3 ≤ N n → ∀ (i : Fin (N n)),
      ∑ j : Fin (N n), S n i j = 1)
    (hS_nonneg : ∀ n : ℕ, 3 ≤ N n → ∀ (i j : Fin (N n)), 0 ≤ S n i j)
    (hS_irred : ∀ n : ℕ, 3 ≤ N n → ∀ (v : Fin (N n) → ℝ),
      (∀ i : Fin (N n), v i = 1 ∨ v i = -1) →
      (∃ i j : Fin (N n), v i ≠ v j) →
      ∃ i j : Fin (N n), v i ≠ v j ∧ 0 < S n i j)
    (M : ℕ → ℝ)
    (hM_pow : ∀ n : ℕ, 3 ≤ N n → (N n : ℝ) ^ δ ≤ M n)
    (hM_le : ∀ n : ℕ, 3 ≤ N n → M n ≤ (N n : ℝ))
    (hM_def : ∀ n : ℕ, 3 ≤ N n →
      ∃ (i j : Fin (N n)), M n = (S n i j)⁻¹ ∧ ∀ (k l : Fin (N n)), S n k l ≤ S n i j)
    (h_mom : ∀ p : ℕ, ∃ (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → 3 ≤ N n →
      ∀ i j : Fin (N n),
      (0 < S n i j →
        ∫ ω, ‖(h n i j ω) / ((Real.sqrt (S n i j) : ℂ))‖ ^ p ∂P ≤ μp p) ∧
      (S n i j = 0 →
        Real.Gamma ((p : ℝ) / 2 + 1) ≤ μp p))
    (m_sc : ℂ → ℂ)
    (h_sc_def : ∀ z : ℂ, 0 < z.im →
      m_sc z = ((2 * Real.pi : ℂ)⁻¹) *
        ∫ y in Set.Icc (-2 : ℝ) 2, (Real.sqrt (4 - y ^ 2) : ℂ) / ((y : ℂ) - z))
    (h_sc_root : ∀ z : ℂ, 0 < z.im → m_sc z + (m_sc z)⁻¹ + z = 0)
    (h_sc_im : ∀ z : ℂ, 0 < z.im → 0 < (m_sc z).im)
    (h_sc_principal : ∀ z : ℂ, 0 < z.im → 0 ≤ z.re →
      m_sc z = (-z + Complex.sqrt (z ^ 2 - 4)) / 2)
    (G : ∀ (n : ℕ), Ω → ℂ → Matrix (Fin (N n)) (Fin (N n)) ℂ)
    (hG : ∀ (n : ℕ), 3 ≤ N n → ∀ (ω : Ω) (z : ℂ),
      G n ω z = (Matrix.of (fun i j : Fin (N n) => h n i j ω)
          - z • (1 : Matrix (Fin (N n)) (Fin (N n)) ℂ))⁻¹)
    (GammaT : ∀ (n : ℕ), ℂ → ℝ)
    (hGammaT : ∀ (n : ℕ), 3 ≤ N n → ∀ z : ℂ,
      GammaT n z =
        ⨆ (u : Fin (N n) → ℂ), ⨆ (_ : (∀ k : Fin (N n), ‖u k‖ ≤ 1) ∧ ∑ k : Fin (N n), u k = 0),
          ⨆ (i : Fin (N n)),
            ‖(((1 : Matrix (Fin (N n)) (Fin (N n)) ℂ)
                - (m_sc z) ^ 2 • (S n).map (fun t : ℝ => (t : ℂ)))⁻¹).mulVec u i‖)
    (Adm : ∀ (n : ℕ), ℝ → Set ℝ)
    (hAdm : ∀ (n : ℕ), 3 ≤ N n → ∀ (E : ℝ), |E| ≤ 10 → ∀ (t : ℝ), 0 < t →
      (t ∈ Adm n E ↔
        (∀ (τ : ℝ), t ≤ τ → τ ≤ 10 →
          (M n * τ)⁻¹ ≤ (M n) ^ (-γ) / (GammaT n ((E : ℂ) + (τ : ℂ) * Complex.I)) ^ 3 ∧
          (M n * τ)⁻¹ ≤ (M n) ^ (2 * γ)⁻¹ /
            ((GammaT n ((E : ℂ) + (τ : ℂ) * Complex.I)) ^ 4 *
              (m_sc ((E : ℂ) + (τ : ℂ) * Complex.I)).im))))
    (eta_tilde : ∀ (n : ℕ), ℝ → ℝ)
    (heta_ne : ∀ (n : ℕ), 3 ≤ N n → ∀ (E : ℝ), |E| ≤ 10 → (Adm n E).Nonempty)
    (heta_min : ∀ (n : ℕ), 3 ≤ N n → ∀ (E : ℝ), |E| ≤ 10 →
      eta_tilde n E ∈ Adm n E ∧ ∀ (t : ℝ), t ∈ Adm n E → eta_tilde n E ≤ t), ∀ (ε : ℝ), 0 < ε → ∀ (D : ℝ), 0 < D →
        ∃ (n₀ : ℕ), ∀ (n : ℕ), n₀ ≤ n → 3 ≤ N n →
          ∀ (E : ℝ), |E| ≤ 10 → ∀ (η : ℝ), 0 < η → η ≤ 10 →
            eta_tilde n E ≤ η →
            P.real {ω : Ω |
              ((N n : ℝ) ^ ε) *
                ((Real.sqrt ((m_sc ((E : ℂ) + (η : ℂ) * Complex.I)).im / (M n * η))) +
                  (M n * η)⁻¹) <
              (⨆ (i : Fin (N n)), ⨆ (j : Fin (N n)),
                ‖G n ω ((E : ℂ) + (η : ℂ) * Complex.I) i j -
                  (if i = j then m_sc ((E : ℂ) + (η : ℂ) * Complex.I) else 0)‖)} ≤
              (n : ℝ) ^ (-D)))
axiom ExternalRevision_100fe81223c4e612ae86664916f89b162082e28e43162a051acc5dc1ebc77ab7.citation : (open Filter Topology MeasureTheory ProbabilityTheory in (∀ (N : ℕ → ℕ)
    (hN : ∀ n : ℕ, 1 ≤ N n)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 1 / 2)
    (δ : ℝ) (hδ : 0 < δ)
    (μp : ℕ → ℝ) (hμp : ∀ p : ℕ, 0 < μp p)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ∀ (n : ℕ) (i j : Fin (N n)), Ω → ℂ)
    (h_meas : ∀ (n : ℕ), 3 ≤ N n → ∀ (i j : Fin (N n)), Measurable (h n i j))
    (h_indep : ∀ (n : ℕ), 3 ≤ N n →
      ProbabilityTheory.iIndepFun
        (fun ij : {p : Fin (N n) × Fin (N n) // (p.1 : ℕ) ≤ (p.2 : ℕ)} => h n ij.1.1 ij.1.2) P)
    (h_herm : ∀ (n : ℕ) (i j : Fin (N n)) (ω : Ω), h n i j ω = star (h n j i ω))
    (h_diag_real : ∀ (n : ℕ) (i : Fin (N n)) (ω : Ω), (h n i i ω).im = 0)
    (h_mean : ∀ (n : ℕ), 3 ≤ N n → ∀ (i j : Fin (N n)),
      ∫ ω, h n i j ω ∂P = 0)
    (S : ∀ n : ℕ, Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hS_real : ∀ n : ℕ, 3 ≤ N n → ∀ (i j : Fin (N n)),
      S n i j = (∫ ω, h n i j ω * star (h n i j ω) ∂P).re)
    (hS_symm : ∀ n : ℕ, 3 ≤ N n → ∀ (i j : Fin (N n)), S n i j = S n j i)
    (hS_stoch : ∀ n : ℕ, 3 ≤ N n → ∀ (i : Fin (N n)),
      ∑ j : Fin (N n), S n i j = 1)
    (hS_nonneg : ∀ n : ℕ, 3 ≤ N n → ∀ (i j : Fin (N n)), 0 ≤ S n i j)
    (hS_irred : ∀ n : ℕ, 3 ≤ N n → ∀ (v : Fin (N n) → ℝ),
      (∀ i : Fin (N n), v i = 1 ∨ v i = -1) →
      (∃ i j : Fin (N n), v i ≠ v j) →
      ∃ i j : Fin (N n), v i ≠ v j ∧ 0 < S n i j)
    (M : ℕ → ℝ)
    (hM_pow : ∀ n : ℕ, 3 ≤ N n → (N n : ℝ) ^ δ ≤ M n)
    (hM_le : ∀ n : ℕ, 3 ≤ N n → M n ≤ (N n : ℝ))
    (hM_def : ∀ n : ℕ, 3 ≤ N n →
      ∃ (i j : Fin (N n)), M n = (S n i j)⁻¹ ∧ ∀ (k l : Fin (N n)), S n k l ≤ S n i j)
    (h_mom : ∀ p : ℕ, ∃ (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → 3 ≤ N n →
      ∀ i j : Fin (N n),
      (0 < S n i j →
        ∫ ω, ‖(h n i j ω) / ((Real.sqrt (S n i j) : ℂ))‖ ^ p ∂P ≤ μp p) ∧
      (S n i j = 0 →
        Real.Gamma ((p : ℝ) / 2 + 1) ≤ μp p))
    (m_sc : ℂ → ℂ)
    (h_sc_def : ∀ z : ℂ, 0 < z.im →
      m_sc z = ((2 * Real.pi : ℂ)⁻¹) *
        ∫ y in Set.Icc (-2 : ℝ) 2, (Real.sqrt (4 - y ^ 2) : ℂ) / ((y : ℂ) - z))
    (h_sc_root : ∀ z : ℂ, 0 < z.im → m_sc z + (m_sc z)⁻¹ + z = 0)
    (h_sc_im : ∀ z : ℂ, 0 < z.im → 0 < (m_sc z).im)
    (h_sc_principal : ∀ z : ℂ, 0 < z.im → 0 ≤ z.re →
      m_sc z = (-z + Complex.sqrt (z ^ 2 - 4)) / 2)
    (G : ∀ (n : ℕ), Ω → ℂ → Matrix (Fin (N n)) (Fin (N n)) ℂ)
    (hG : ∀ (n : ℕ), 3 ≤ N n → ∀ (ω : Ω) (z : ℂ),
      G n ω z = (Matrix.of (fun i j : Fin (N n) => h n i j ω)
          - z • (1 : Matrix (Fin (N n)) (Fin (N n)) ℂ))⁻¹)
    (GammaT : ∀ (n : ℕ), ℂ → ℝ)
    (hGammaT : ∀ (n : ℕ), 3 ≤ N n → ∀ z : ℂ,
      GammaT n z =
        ⨆ (u : Fin (N n) → ℂ), ⨆ (_ : (∀ k : Fin (N n), ‖u k‖ ≤ 1) ∧ ∑ k : Fin (N n), u k = 0),
          ⨆ (i : Fin (N n)),
            ‖(((1 : Matrix (Fin (N n)) (Fin (N n)) ℂ)
                - (m_sc z) ^ 2 • (S n).map (fun t : ℝ => (t : ℂ)))⁻¹).mulVec u i‖)
    (Adm : ∀ (n : ℕ), ℝ → Set ℝ)
    (hAdm : ∀ (n : ℕ), 3 ≤ N n → ∀ (E : ℝ), |E| ≤ 10 → ∀ (t : ℝ), 0 < t →
      (t ∈ Adm n E ↔
        (∀ (τ : ℝ), t ≤ τ → τ ≤ 10 →
          (M n * τ)⁻¹ ≤ (M n) ^ (-γ) / (GammaT n ((E : ℂ) + (τ : ℂ) * Complex.I)) ^ 3 ∧
          (M n * τ)⁻¹ ≤ (M n) ^ (2 * γ)⁻¹ /
            ((GammaT n ((E : ℂ) + (τ : ℂ) * Complex.I)) ^ 4 *
              (m_sc ((E : ℂ) + (τ : ℂ) * Complex.I)).im))))
    (eta_tilde : ∀ (n : ℕ), ℝ → ℝ)
    (heta_ne : ∀ (n : ℕ), 3 ≤ N n → ∀ (E : ℝ), |E| ≤ 10 → (Adm n E).Nonempty)
    (heta_min : ∀ (n : ℕ), 3 ≤ N n → ∀ (E : ℝ), |E| ≤ 10 →
      eta_tilde n E ∈ Adm n E ∧ ∀ (t : ℝ), t ∈ Adm n E → eta_tilde n E ≤ t), ∀ (ε : ℝ), 0 < ε → ∀ (D : ℝ), 0 < D →
        ∃ (n₀ : ℕ), ∀ (n : ℕ), n₀ ≤ n → 3 ≤ N n →
          ∀ (E : ℝ), |E| ≤ 10 → ∀ (η : ℝ), 0 < η → η ≤ 10 →
            eta_tilde n E ≤ η →
            P.real {ω : Ω |
              ((N n : ℝ) ^ ε) *
                ((Real.sqrt ((m_sc ((E : ℂ) + (η : ℂ) * Complex.I)).im / (M n * η))) +
                  (M n * η)⁻¹) <
              (⨆ (i : Fin (N n)), ⨆ (j : Fin (N n)),
                ‖G n ω ((E : ℂ) + (η : ℂ) * Complex.I) i j -
                  (if i = j then m_sc ((E : ℂ) + (η : ℂ) * Complex.I) else 0)‖)} ≤
              (n : ℝ) ^ (-D)))

