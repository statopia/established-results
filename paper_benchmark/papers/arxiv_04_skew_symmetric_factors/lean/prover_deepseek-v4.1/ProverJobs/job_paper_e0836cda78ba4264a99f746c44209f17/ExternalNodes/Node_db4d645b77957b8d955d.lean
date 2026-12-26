import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base

namespace PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17

-- External DAG node: ext_model_3 (AXIOM)
example : Prop := (open MeasureTheory Filter Topology Statlib.Imported in (∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : ∀ (N M : ℕ), Fin N → Fin M → Ω → ℂ),
        
        
        
        (hX : ∀ N M : ℕ, 1 ≤ N → 1 ≤ M →
          ProbabilityTheory.iIndepFun (fun p : Fin N × Fin M => X N M p.1 p.2) μ ∧
          (∀ (i : Fin N) (μ' : Fin M),
            (∫ ω, X N M i μ' ω ∂μ = 0) ∧
            (∫ ω, ‖X N M i μ' ω‖ ^ (2 : ℕ) ∂μ =
              (Real.sqrt ((N : ℝ) * (M : ℝ)))⁻¹)) ∧
          
          ∀ k : ℕ, 1 ≤ k →
            ∃ Ck : ℝ, 0 < Ck ∧ ∀ (i : Fin N) (μ' : Fin M),
              (∫ ω, ‖X N M i μ' ω‖ ^ k ∂μ) ≤ Ck) →

        
        (hAR : ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ C) →
        (hAR' : ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → (N : ℝ) ^ (1 / C) ≤ (M : ℝ)) →
        
        
        ∀ (vw : (N M : ℕ) → Fin N → ℂ × ℂ),
          
          (∀ (N M : ℕ), 1 ≤ N → 1 ≤ M → (1 : ℝ) / 2 ≤ (M : ℝ) / (N : ℝ) →
            (∑ j : Fin N, ‖(vw N M j).1‖ ^ 2 = (1 : ℝ)) ∧
            (∑ j : Fin N, ‖(vw N M j).2‖ ^ 2 = (1 : ℝ))) →
          ∀ (om : ℝ) (eps : ℝ) (D : ℝ),
            0 < om → om < 1 → 0 < eps → 0 < D →
            
            ∀ᶠ (N : ℕ) in (atTop : Filter ℕ),
              ∀ M : ℕ, 1 ≤ M → (1 : ℝ) / 2 ≤ (M : ℝ) / (N : ℝ) →
                μ {ω : Ω | ∀ z : ℂ,
                      let φ : ℝ := (M : ℝ) / (N : ℝ);
                      let ρ : ℝ := Real.sqrt φ + 1 / Real.sqrt φ;
                      
                      
                      
                      
                      
                      
                      
                      
                      let mphi : ℂ :=
                        (-(z + 1 - (φ : ℂ)) -
                            Complex.sqrt ((z + 1 - (φ : ℂ)) ^ 2 - 4 * z)) /
                          (2 * z);

                      let Xm : Matrix (Fin N) (Fin M) ℂ := Matrix.of fun i j => X N M i j ω;
                      let R : Matrix (Fin N) (Fin N) ℂ :=
                        (Xm * Matrix.conjTranspose Xm - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹;
                      let onS : Prop :=
                        
                        
                        
                        
                        
                        
                        
                        
                        
                        
                        
                        
                        
                        0 < z.im ∧
                          min (‖Complex.sqrt ρ + 2 - (z.re : ℂ)‖)
                              (‖Complex.sqrt ρ - 2 - (z.re : ℂ)‖) ≤ 1 / om ∧
                          (min M N : ℝ) ^ (-(1 : ℝ) + om) ≤ z.im ∧
                          z.im ≤ 1 / om ∧ om ≤ ‖z‖;






                      onS →
                        ‖ conjInner (fun j : Fin N => (vw N M j).2)
                              (R.mulVec (fun j : Fin N => (vw N M j).1)) -
                            conjInner (fun j : Fin N => (vw N M j).2)
                              (fun j : Fin N => (vw N M j).1) * mphi‖ ≤
                          (N : ℝ) ^ eps *
                            (Real.sqrt (mphi.im / ((N : ℝ) * z.im)) + ((N : ℝ) * z.im)⁻¹)} ≥
                  (1 : ENNReal) - ENNReal.ofReal ((N : ℝ) ^ (-D))))
axiom ext_a_bloemendal_l_erdos_a_knowles_h_t_yau_and_j_yin_db4d645b : (open MeasureTheory Filter Topology Statlib.Imported in (∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : ∀ (N M : ℕ), Fin N → Fin M → Ω → ℂ),
        
        
        
        (hX : ∀ N M : ℕ, 1 ≤ N → 1 ≤ M →
          ProbabilityTheory.iIndepFun (fun p : Fin N × Fin M => X N M p.1 p.2) μ ∧
          (∀ (i : Fin N) (μ' : Fin M),
            (∫ ω, X N M i μ' ω ∂μ = 0) ∧
            (∫ ω, ‖X N M i μ' ω‖ ^ (2 : ℕ) ∂μ =
              (Real.sqrt ((N : ℝ) * (M : ℝ)))⁻¹)) ∧
          
          ∀ k : ℕ, 1 ≤ k →
            ∃ Ck : ℝ, 0 < Ck ∧ ∀ (i : Fin N) (μ' : Fin M),
              (∫ ω, ‖X N M i μ' ω‖ ^ k ∂μ) ≤ Ck) →

        
        (hAR : ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → (M : ℝ) ≤ (N : ℝ) ^ C) →
        (hAR' : ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → (N : ℝ) ^ (1 / C) ≤ (M : ℝ)) →
        
        
        ∀ (vw : (N M : ℕ) → Fin N → ℂ × ℂ),
          
          (∀ (N M : ℕ), 1 ≤ N → 1 ≤ M → (1 : ℝ) / 2 ≤ (M : ℝ) / (N : ℝ) →
            (∑ j : Fin N, ‖(vw N M j).1‖ ^ 2 = (1 : ℝ)) ∧
            (∑ j : Fin N, ‖(vw N M j).2‖ ^ 2 = (1 : ℝ))) →
          ∀ (om : ℝ) (eps : ℝ) (D : ℝ),
            0 < om → om < 1 → 0 < eps → 0 < D →
            
            ∀ᶠ (N : ℕ) in (atTop : Filter ℕ),
              ∀ M : ℕ, 1 ≤ M → (1 : ℝ) / 2 ≤ (M : ℝ) / (N : ℝ) →
                μ {ω : Ω | ∀ z : ℂ,
                      let φ : ℝ := (M : ℝ) / (N : ℝ);
                      let ρ : ℝ := Real.sqrt φ + 1 / Real.sqrt φ;
                      
                      
                      
                      
                      
                      
                      
                      
                      let mphi : ℂ :=
                        (-(z + 1 - (φ : ℂ)) -
                            Complex.sqrt ((z + 1 - (φ : ℂ)) ^ 2 - 4 * z)) /
                          (2 * z);

                      let Xm : Matrix (Fin N) (Fin M) ℂ := Matrix.of fun i j => X N M i j ω;
                      let R : Matrix (Fin N) (Fin N) ℂ :=
                        (Xm * Matrix.conjTranspose Xm - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹;
                      let onS : Prop :=
                        
                        
                        
                        
                        
                        
                        
                        
                        
                        
                        
                        
                        
                        0 < z.im ∧
                          min (‖Complex.sqrt ρ + 2 - (z.re : ℂ)‖)
                              (‖Complex.sqrt ρ - 2 - (z.re : ℂ)‖) ≤ 1 / om ∧
                          (min M N : ℝ) ^ (-(1 : ℝ) + om) ≤ z.im ∧
                          z.im ≤ 1 / om ∧ om ≤ ‖z‖;






                      onS →
                        ‖ conjInner (fun j : Fin N => (vw N M j).2)
                              (R.mulVec (fun j : Fin N => (vw N M j).1)) -
                            conjInner (fun j : Fin N => (vw N M j).2)
                              (fun j : Fin N => (vw N M j).1) * mphi‖ ≤
                          (N : ℝ) ^ eps *
                            (Real.sqrt (mphi.im / ((N : ℝ) * z.im)) + ((N : ℝ) * z.im)⁻¹)} ≥
                  (1 : ENNReal) - ENNReal.ofReal ((N : ℝ) ^ (-D))))

