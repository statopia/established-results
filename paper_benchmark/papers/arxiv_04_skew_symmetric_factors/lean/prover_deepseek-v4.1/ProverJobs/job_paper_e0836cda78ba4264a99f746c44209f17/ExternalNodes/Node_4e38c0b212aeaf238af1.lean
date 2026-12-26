import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base

namespace PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (∀ (Ω : ℕ → Type*)
    (mΩ : ∀ N : ℕ, MeasurableSpace (Ω N))
    (P : ∀ N : ℕ, MeasureTheory.Measure (Ω N))
    (isProb : ∀ N : ℕ, @MeasureTheory.IsProbabilityMeasure (Ω N) (mΩ N) (P N))
    (H : ∀ N : ℕ, Ω N → Matrix (Fin N) (Fin N) ℂ)
    (Hherm : ∀ (N : ℕ) (ω : Ω N), star (H N ω) = H N ω)
    (Hindep : ∀ N : ℕ,
      @ProbabilityTheory.iIndepFun (Ω N) {p : Fin N × Fin N // (p.1 : ℕ) ≤ (p.2 : ℕ)} (mΩ N)
        (fun (_ : {p : Fin N × Fin N // (p.1 : ℕ) ≤ (p.2 : ℕ)}) => ℂ)
        (fun (_ : {p : Fin N × Fin N // (p.1 : ℕ) ≤ (p.2 : ℕ)}) => inferInstance)
        (fun p ω => H N ω p.1.1 p.1.2) (P N))
    (Hmean : ∀ (N : ℕ) (i j : Fin N),
      @MeasureTheory.integral (Ω N) ℂ _ _ (mΩ N) (P N)
        (fun ω => H N ω i j) = 0)
    (Hmom : ∀ p : ℕ, ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ (N : ℕ) (i j : Fin N),
        @MeasureTheory.integral (Ω N) ℝ _ _ (mΩ N) (P N)
          (fun ω => ‖((Real.sqrt (N : ℝ)) : ℂ) * H N ω i j‖ ^ p) ≤ Cp)
    (hvar : ∃ Ch : ℝ, 0 < Ch ∧
      ∀ (N : ℕ) (i j : Fin N),
        @MeasureTheory.integral (Ω N) ℝ _ _ (mΩ N) (P N)
          (fun ω => ‖H N ω i j‖ ^ (2 : ℕ)) ≤ Ch * ((N : ℝ))⁻¹)
    (omega : ℝ) (homega0 : 0 < omega) (homega1 : omega < 1)
    (Sdom : ∀ N : ℕ, Set ℂ)
    (hSdom : ∀ (N : ℕ), 1 ≤ N →
      ∀ z ∈ Sdom N, |z.re| ≤ omega⁻¹ ∧ (N : ℝ) ^ (-1 + omega) ≤ z.im ∧ z.im ≤ omega⁻¹)
    (mtilde : ∀ N : ℕ, ℂ → ℂ)
    (Psitilde : ∀ N : ℕ, ℂ → ℝ)
    (c : ℝ) (C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hm_lower : ∀ (N : ℕ), 1 ≤ N → ∀ z ∈ Sdom N, c ≤ ‖mtilde N z‖)
    (hm_upper : ∀ (N : ℕ), 1 ≤ N → ∀ z ∈ Sdom N, ‖mtilde N z‖ ≤ C)
    (hPsi_lower : ∀ (N : ℕ), 1 ≤ N → ∀ z ∈ Sdom N, c * ((N : ℝ))⁻¹ ≤ Psitilde N z)
    (hPsi_upper : ∀ (N : ℕ), 1 ≤ N → ∀ z ∈ Sdom N, Psitilde N z ≤ (N : ℝ) ^ (-c))
    (hPsi_nonneg : ∀ (N : ℕ), 1 ≤ N → ∀ z ∈ Sdom N, 0 ≤ Psitilde N z)
    (hentry : ∀ eps : ℝ, 0 < eps → ∀ D : ℝ, 0 < D →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z ∈ Sdom N, ∀ i j : Fin N,
        (@P N) (Set.preimage (fun ω : Ω N =>
            ‖((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j
              - (if i = j then mtilde N z else 0)‖)
              (Set.Ioi ((N : ℝ) ^ eps * Psitilde N z)))
          ≤ ENNReal.ofReal ((N : ℝ) ^ (-D))),
    ∀ eps : ℝ, 0 < eps → ∀ D : ℝ, 0 < D →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z ∈ Sdom N, ∀ v w : Fin N → ℂ,
        (@P N) (Set.preimage (fun ω : Ω N =>
            ‖Statlib.Imported.conjInner w
                ((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.mulVec v)
              - ((N : ℂ))⁻¹ *
                  Matrix.trace ((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹)
                  * Statlib.Imported.conjInner w v‖)
            (Set.Ioi ((N : ℝ) ^ eps * Psitilde N z)))
          ≤ ENNReal.ofReal ((N : ℝ) ^ (-D)))
axiom ext_a_bloemendal_l_erdos_a_knowles_h_t_yau_and_j_yin_4e38c0b2 : (∀ (Ω : ℕ → Type*)
    (mΩ : ∀ N : ℕ, MeasurableSpace (Ω N))
    (P : ∀ N : ℕ, MeasureTheory.Measure (Ω N))
    (isProb : ∀ N : ℕ, @MeasureTheory.IsProbabilityMeasure (Ω N) (mΩ N) (P N))
    (H : ∀ N : ℕ, Ω N → Matrix (Fin N) (Fin N) ℂ)
    (Hherm : ∀ (N : ℕ) (ω : Ω N), star (H N ω) = H N ω)
    (Hindep : ∀ N : ℕ,
      @ProbabilityTheory.iIndepFun (Ω N) {p : Fin N × Fin N // (p.1 : ℕ) ≤ (p.2 : ℕ)} (mΩ N)
        (fun (_ : {p : Fin N × Fin N // (p.1 : ℕ) ≤ (p.2 : ℕ)}) => ℂ)
        (fun (_ : {p : Fin N × Fin N // (p.1 : ℕ) ≤ (p.2 : ℕ)}) => inferInstance)
        (fun p ω => H N ω p.1.1 p.1.2) (P N))
    (Hmean : ∀ (N : ℕ) (i j : Fin N),
      @MeasureTheory.integral (Ω N) ℂ _ _ (mΩ N) (P N)
        (fun ω => H N ω i j) = 0)
    (Hmom : ∀ p : ℕ, ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ (N : ℕ) (i j : Fin N),
        @MeasureTheory.integral (Ω N) ℝ _ _ (mΩ N) (P N)
          (fun ω => ‖((Real.sqrt (N : ℝ)) : ℂ) * H N ω i j‖ ^ p) ≤ Cp)
    (hvar : ∃ Ch : ℝ, 0 < Ch ∧
      ∀ (N : ℕ) (i j : Fin N),
        @MeasureTheory.integral (Ω N) ℝ _ _ (mΩ N) (P N)
          (fun ω => ‖H N ω i j‖ ^ (2 : ℕ)) ≤ Ch * ((N : ℝ))⁻¹)
    (omega : ℝ) (homega0 : 0 < omega) (homega1 : omega < 1)
    (Sdom : ∀ N : ℕ, Set ℂ)
    (hSdom : ∀ (N : ℕ), 1 ≤ N →
      ∀ z ∈ Sdom N, |z.re| ≤ omega⁻¹ ∧ (N : ℝ) ^ (-1 + omega) ≤ z.im ∧ z.im ≤ omega⁻¹)
    (mtilde : ∀ N : ℕ, ℂ → ℂ)
    (Psitilde : ∀ N : ℕ, ℂ → ℝ)
    (c : ℝ) (C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hm_lower : ∀ (N : ℕ), 1 ≤ N → ∀ z ∈ Sdom N, c ≤ ‖mtilde N z‖)
    (hm_upper : ∀ (N : ℕ), 1 ≤ N → ∀ z ∈ Sdom N, ‖mtilde N z‖ ≤ C)
    (hPsi_lower : ∀ (N : ℕ), 1 ≤ N → ∀ z ∈ Sdom N, c * ((N : ℝ))⁻¹ ≤ Psitilde N z)
    (hPsi_upper : ∀ (N : ℕ), 1 ≤ N → ∀ z ∈ Sdom N, Psitilde N z ≤ (N : ℝ) ^ (-c))
    (hPsi_nonneg : ∀ (N : ℕ), 1 ≤ N → ∀ z ∈ Sdom N, 0 ≤ Psitilde N z)
    (hentry : ∀ eps : ℝ, 0 < eps → ∀ D : ℝ, 0 < D →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z ∈ Sdom N, ∀ i j : Fin N,
        (@P N) (Set.preimage (fun ω : Ω N =>
            ‖((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j
              - (if i = j then mtilde N z else 0)‖)
              (Set.Ioi ((N : ℝ) ^ eps * Psitilde N z)))
          ≤ ENNReal.ofReal ((N : ℝ) ^ (-D))),
    ∀ eps : ℝ, 0 < eps → ∀ D : ℝ, 0 < D →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z ∈ Sdom N, ∀ v w : Fin N → ℂ,
        (@P N) (Set.preimage (fun ω : Ω N =>
            ‖Statlib.Imported.conjInner w
                ((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.mulVec v)
              - ((N : ℂ))⁻¹ *
                  Matrix.trace ((H N ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹)
                  * Statlib.Imported.conjInner w v‖)
            (Set.Ioi ((N : ℝ) ^ eps * Psitilde N z)))
          ≤ ENNReal.ofReal ((N : ℝ) ^ (-D)))

