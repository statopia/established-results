import Lean
import ProverJobs.job_paper_0a565700c25942ebb317cb116b1f2d12.Vocabulary
import ProverJobs.job_paper_0a565700c25942ebb317cb116b1f2d12.ProvedNodes
import ProverJobs.job_paper_0a565700c25942ebb317cb116b1f2d12.Base

namespace PaperProofTasks.job_paper_0a565700c25942ebb317cb116b1f2d12

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_0a565700c25942ebb317cb116b1f2d12.Statlib
open MeasureTheory Filter Topology
open scoped Topology

theorem paper_0a565700c25942ebb317cb116b1f2d12
    {Ω : Type*} [MeasurableSpace Ω]
    (p : ℕ → ℕ) (s : ℕ → ℕ)
    (μ : (n : ℕ) → (Fin (p n) → ℝ) → Measure Ω)
    (ell : (n : ℕ) → Ω → ℝ → (Fin (p n) → ℝ) → ℝ)
    (paramSpace : (n : ℕ) → Set (ℝ × (Fin (p n) → ℝ)))
    (penalty : (n : ℕ) → (ℝ × (Fin (p n) → ℝ)) → ℝ)
    (lamPrime : ℕ → ℝ)
    (eta1 eta2 eta3 eta4 : ℕ → ℝ)
    (hatTheta : (n : ℕ) → Ω → ℝ)
    (hatGamma : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (hatW : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (info : (n : ℕ) → (Fin (p n) → ℝ) → InfoMatrix (p n))
    (hProb : ∀ n γ, IsProbabilityMeasure (μ n γ))
    (hSparse : Tendsto (fun n : ℕ => (s n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hParam : ∀ n γStar, γStar ∈ Theta0 p s n → (0, γStar) ∈ paramSpace n)
    (hSmooth : ∀ n γStar, γStar ∈ Theta0 p s n →
      ∀ᵐ ω ∂(μ n γStar),
        ContDiff ℝ 2 (fun z : ℝ × (Fin (p n) → ℝ) => ell n ω z.1 z.2))
    (hInfo : ∀ n γStar, γStar ∈ Theta0 p s n →
      IsUnit (info n γStar).gg.det ∧
      Integrable (fun ω => dThetaTheta (ell n ω) 0 γStar) (μ n γStar) ∧
      MeasureTheory.integral (μ n γStar) (fun ω => dThetaTheta (ell n ω) 0 γStar)
        = (info n γStar).tt ∧
      (∀ j : Fin (p n),
        Integrable (fun ω => dThetaGamma (ell n ω) 0 γStar j) (μ n γStar) ∧
        Integrable (fun ω => dGammaTheta (ell n ω) 0 γStar j) (μ n γStar) ∧
        MeasureTheory.integral (μ n γStar) (fun ω => dThetaGamma (ell n ω) 0 γStar j)
          = (info n γStar).tg j ∧
        MeasureTheory.integral (μ n γStar) (fun ω => dGammaTheta (ell n ω) 0 γStar j)
          = (info n γStar).tg j) ∧
      (∀ i j : Fin (p n),
        Integrable (fun ω => dGammaGamma (ell n ω) 0 γStar i j) (μ n γStar) ∧
        MeasureTheory.integral (μ n γStar) (fun ω => dGammaGamma (ell n ω) 0 γStar i j)
          = (info n γStar).gg i j))
    (hEst : ∀ n ω,
      (hatTheta n ω, hatGamma n ω) ∈ paramSpace n ∧
      (∀ z ∈ paramSpace n,
        ell n ω (hatTheta n ω) (hatGamma n ω) + penalty n (hatTheta n ω, hatGamma n ω)
          ≤ ell n ω z.1 z.2 + penalty n z) ∧
      ‖rowDiff (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω)‖ ≤ lamPrime n ∧
      (∀ u : Fin (p n) → ℝ,
        ‖rowDiff (ell n ω) (hatTheta n ω) (hatGamma n ω) u‖ ≤ lamPrime n →
        Statlib.HighDim.Vocabulary.l1Norm (hatW n ω)
          ≤ Statlib.HighDim.Vocabulary.l1Norm u))
    (hRates : Tendsto eta1 atTop (𝓝 0) ∧ Tendsto eta2 atTop (𝓝 0) ∧
      Tendsto eta3 atTop (𝓝 0) ∧ Tendsto eta4 atTop (𝓝 0))
    (hMeas :
      (∀ n, Measurable (hatTheta n)) ∧
      (∀ n, Measurable (hatGamma n)) ∧
      (∀ n, Measurable (hatW n)) ∧
      (∀ n, Measurable (fun ω =>
        hatS0 (ell n ω) (hatGamma n ω) (hatW n ω))) ∧
      (∀ n γStar, γStar ∈ Theta0 p s n →
        Measurable (fun ω => dTheta (ell n ω) 0 γStar)) ∧
      (∀ n γStar, γStar ∈ Theta0 p s n → ∀ j : Fin (p n),
        Measurable (fun ω => dGamma (ell n ω) 0 γStar j)) ∧
      (∀ n γStar, γStar ∈ Theta0 p s n → ∀ j : Fin (p n),
        Measurable (fun ω => dThetaGamma (ell n ω) 0 γStar j)) ∧
      (∀ n γStar, γStar ∈ Theta0 p s n → ∀ i j : Fin (p n),
        Measurable (fun ω => dGammaGamma (ell n ω) 0 γStar i j)) ∧
      (∀ n γStar c, γStar ∈ Theta0 p s n →
        MeasurableSet {ω | evF1 c (hatGamma n ω) γStar} ∧
        MeasurableSet {ω | evF2 c (hatW n ω) (info n γStar)} ∧
        MeasurableSet {ω | evF3 c (ell n ω) γStar} ∧
        MeasurableSet {ω | evF4 c (ell n ω) (hatGamma n ω) γStar (hatW n ω)}) ∧
      (∀ n γStar, γStar ∈ Theta0 p s n → ∀ t : ℝ,
        MeasurableSet {ω | centralizedScore n (ell n ω) γStar (info n γStar) ≤ t}))
    (hUniform : ∃ C1 C2 C3 C4 : ℝ,
      0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n →
        1 - ε < (μ n γStar).real {ω | evF1 (C1 * eta1 n) (hatGamma n ω) γStar}) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n →
        1 - ε < (μ n γStar).real
          {ω | evF2 (C2 * eta2 n) (hatW n ω) (info n γStar)}) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n →
        1 - ε < (μ n γStar).real {ω | evF3 (C3 * eta3 n) (ell n ω) γStar}) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n →
        1 - ε < (μ n γStar).real
          {ω | evF4 (C4 * eta4 n) (ell n ω) (hatGamma n ω) γStar (hatW n ω)}))
    (hCLT : ∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n → ∀ t : ℝ,
      |(μ n γStar).real
          {ω | centralizedScore n (ell n ω) γStar (info n γStar) ≤ t}
        - gaussCDF t| < ε)
    (hIbound : ∃ C' : ℝ,
      0 < C' ∧ ∀ n γStar, γStar ∈ Theta0 p s n → C' ≤ Ipartial (info n γStar))
    : (∃ C : ℝ,
          0 < C ∧
          ∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n →
            1 - ε < (μ n γStar).real
              {ω | |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
                      - linearScore (ell n ω) γStar (info n γStar)|
                    ≤ C * (eta2 n * eta3 n + eta1 n * eta4 n)}) ∧
      (Tendsto
          (fun n : ℕ => Real.sqrt (n : ℝ) * (eta2 n * eta3 n + eta1 n * eta4 n))
          atTop (𝓝 0) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ γStar, γStar ∈ Theta0 p s n → ∀ t : ℝ,
          |(μ n γStar).real
              {ω | Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
                    * invSqrt (Ipartial (info n γStar)) ≤ t}
            - gaussCDF t| < ε)
:= by
  /- @proof-region region.root.f37dbe7c8519 begin -/
  rcases hUniform with ⟨C1, C2, C3, C4, hC1, hC2, hC3, hC4, hU1, hU2, hU3, hU4⟩
  rcases hIbound with ⟨Cp, hCp, hCp_bound⟩
  rcases hMeas with ⟨_, _, _, _, _, _, _, _, hMeasEv, _⟩
  let C : ℝ := C2 * C3 + C1 * C4
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  constructor
  · refine ⟨C, hCpos, ?_⟩
    intro ε hε
    have hε4 : 0 < ε / 4 := by positivity
    filter_upwards [hU1 (ε / 4) hε4, hU2 (ε / 4) hε4,
      hU3 (ε / 4) hε4, hU4 (ε / 4) hε4] with n hn1 hn2 hn3 hn4
    intro γStar hγStar
    let F1 : Set Ω := {ω | evF1 (C1 * eta1 n) (hatGamma n ω) γStar}
    let F2 : Set Ω := {ω | evF2 (C2 * eta2 n) (hatW n ω) (info n γStar)}
    let F3 : Set Ω := {ω | evF3 (C3 * eta3 n) (ell n ω) γStar}
    let F4 : Set Ω :=
      {ω | evF4 (C4 * eta4 n) (ell n ω) (hatGamma n ω) γStar (hatW n ω)}
    let F : Set Ω := F1 ∩ (F2 ∩ (F3 ∩ F4))
    have hm1 : MeasurableSet F1 :=
      (hMeasEv n γStar (C1 * eta1 n) hγStar).1
    have hm2 : MeasurableSet F2 :=
      (hMeasEv n γStar (C2 * eta2 n) hγStar).2.1
    have hm3 : MeasurableSet F3 :=
      (hMeasEv n γStar (C3 * eta3 n) hγStar).2.2.1
    have hm4 : MeasurableSet F4 :=
      (hMeasEv n γStar (C4 * eta4 n) hγStar).2.2.2
    have hmF : MeasurableSet F := hm1.inter (hm2.inter (hm3.inter hm4))
    have hn1' : 1 - ε / 4 < (μ n γStar).real F1 := hn1 γStar hγStar
    have hn2' : 1 - ε / 4 < (μ n γStar).real F2 := hn2 γStar hγStar
    have hn3' : 1 - ε / 4 < (μ n γStar).real F3 := hn3 γStar hγStar
    have hn4' : 1 - ε / 4 < (μ n γStar).real F4 := hn4 γStar hγStar
    haveI : IsProbabilityMeasure (μ n γStar) := hProb n γStar
    have hμuniv : (μ n γStar).real Set.univ = 1 := by simp
    have hc1 : (μ n γStar).real F1ᶜ < ε / 4 := by
      have hsum := measureReal_add_measureReal_compl (μ := μ n γStar) hm1
      rw [hμuniv] at hsum
      linarith
    have hc2 : (μ n γStar).real F2ᶜ < ε / 4 := by
      have hsum := measureReal_add_measureReal_compl (μ := μ n γStar) hm2
      rw [hμuniv] at hsum
      linarith
    have hc3 : (μ n γStar).real F3ᶜ < ε / 4 := by
      have hsum := measureReal_add_measureReal_compl (μ := μ n γStar) hm3
      rw [hμuniv] at hsum
      linarith
    have hc4 : (μ n γStar).real F4ᶜ < ε / 4 := by
      have hsum := measureReal_add_measureReal_compl (μ := μ n γStar) hm4
      rw [hμuniv] at hsum
      linarith
    have hFc_sub : Fᶜ ⊆ F1ᶜ ∪ (F2ᶜ ∪ (F3ᶜ ∪ F4ᶜ)) := by
      intro ω hω
      simp only [F, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at hω ⊢
      tauto
    have hFc_lt : (μ n γStar).real Fᶜ < ε := by
      have hle0 : (μ n γStar).real Fᶜ ≤
          (μ n γStar).real (F1ᶜ ∪ (F2ᶜ ∪ (F3ᶜ ∪ F4ᶜ))) :=
        measureReal_mono hFc_sub
      have hle1 := measureReal_union_le (μ := μ n γStar) F1ᶜ (F2ᶜ ∪ (F3ᶜ ∪ F4ᶜ))
      have hle2 := measureReal_union_le (μ := μ n γStar) F2ᶜ (F3ᶜ ∪ F4ᶜ)
      have hle3 := measureReal_union_le (μ := μ n γStar) F3ᶜ F4ᶜ
      linarith
    have hFgt : 1 - ε < (μ n γStar).real F := by
      have hsumF := measureReal_add_measureReal_compl (μ := μ n γStar) hmF
      rw [hμuniv] at hsumF
      linarith
    let B : Set Ω :=
      {ω | |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
              - linearScore (ell n ω) γStar (info n γStar)|
            ≤ C * (eta2 n * eta3 n + eta1 n * eta4 n)}
    let N : Set Ω :=
      {ω | ¬ ContDiff ℝ 2
        (fun z : ℝ × (Fin (p n) → ℝ) => ell n ω z.1 z.2)}
    have hNnull : (μ n γStar) N = 0 := by
      have hae := hSmooth n γStar hγStar
      rw [MeasureTheory.ae_iff] at hae
      exact hae
    have hNreal : (μ n γStar).real N = 0 := by
      simp [Measure.real, hNnull]
    have hF_sub_BN : F ⊆ B ∪ N := by
      intro ω hωF
      by_cases hωN : ω ∈ N
      · exact Or.inr hωN
      · left
        have hC2ω : ContDiff ℝ 2
            (fun z : ℝ × (Fin (p n) → ℝ) => ell n ω z.1 z.2) := by
          simpa [N] using hωN
        have h1 : evF1 (C1 * eta1 n) (hatGamma n ω) γStar := hωF.1
        have h2 : evF2 (C2 * eta2 n) (hatW n ω) (info n γStar) := hωF.2.1
        have h3 : evF3 (C3 * eta3 n) (ell n ω) γStar := hωF.2.2.1
        have h4 : evF4 (C4 * eta4 n) (ell n ω) (hatGamma n ω) γStar (hatW n ω) :=
          hωF.2.2.2
        let f : ℝ → (Fin (p n) → ℝ) → ℝ := fun θ γ => ell n ω θ γ
        have hC2f : ContDiff ℝ 2
            (fun z : ℝ × (Fin (p n) → ℝ) => f z.1 z.2) := by
          simpa [f] using hC2ω
        have hseg := smooth_segment_score_approximation_5d04a66f
          (p n) f hC2f γStar (hatGamma n ω) (wStar (info n γStar)) (hatW n ω)
        let g : Fin (p n) → ℝ := fun j => dGamma f 0 γStar j
        let β : Fin (p n) → ℝ := fun j => hatW n ω j - wStar (info n γStar) j
        have hβ_bound : Statlib.HighDim.Vocabulary.l1Norm β ≤ C2 * eta2 n := by
          simpa [evF2, β] using h2
        have hg_bound : ‖g‖ ≤ C3 * eta3 n := by
          simpa [evF3, g] using h3
        have hδ_bound :
            Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar) ≤ C1 * eta1 n := by
          simpa [evF1] using h1
        have hst_bound : ∀ v ∈ Set.Icc (0 : ℝ) 1,
            ‖stabilityVec f (hatGamma n ω) γStar (hatW n ω) v‖ ≤ C4 * eta4 n := by
          intro v hv
          simpa [evF4, f] using h4 v hv
        have hl1_nonneg_β : 0 ≤ Statlib.HighDim.Vocabulary.l1Norm β :=
          Statlib.HighDim.Geometry.l1Norm_nonneg β
        have hl1_nonneg_δ : 0 ≤
            Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar) :=
          Statlib.HighDim.Geometry.l1Norm_nonneg (hatGamma n ω - γStar)
        have hb1_nonneg : 0 ≤ C1 * eta1 n := le_trans hl1_nonneg_δ hδ_bound
        have hb2_nonneg : 0 ≤ C2 * eta2 n := le_trans hl1_nonneg_β hβ_bound
        have hb3_nonneg : 0 ≤ C3 * eta3 n := le_trans (norm_nonneg g) hg_bound
        have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
        have hb4_nonneg : 0 ≤ C4 * eta4 n :=
          le_trans (norm_nonneg (stabilityVec f (hatGamma n ω) γStar (hatW n ω) 0))
            (hst_bound 0 h0mem)
        have hcoord : ∀ j : Fin (p n), |(-g) j| ≤ C3 * eta3 n := by
          intro j
          have hle := norm_le_pi_norm g j
          have hle' : |g j| ≤ ‖g‖ := by
            simpa [Real.norm_eq_abs] using hle
          simpa [abs_neg] using le_trans hle' hg_bound
        have hI1_aux :=
          Statlib.HighDim.Vocabulary.abs_sum_mul_le_l1Norm_mul_coord_bound
            β (fun j => -g j) (C3 * eta3 n) hb3_nonneg hcoord
        have hsum_eq : (∑ j : Fin (p n),
              (wStar (info n γStar) j - hatW n ω j) * dGamma f 0 γStar j)
            = ∑ j : Fin (p n), β j * (-g j) := by
          apply Finset.sum_congr rfl
          intro j _
          dsimp [β, g]
          ring
        have hI1_le : |∑ j : Fin (p n),
              (wStar (info n γStar) j - hatW n ω j) * dGamma f 0 γStar j|
            ≤ (C2 * eta2 n) * (C3 * eta3 n) := by
          calc
            |∑ j : Fin (p n),
                (wStar (info n γStar) j - hatW n ω j) * dGamma f 0 γStar j|
                = |∑ j : Fin (p n), β j * (-g j)| := by rw [hsum_eq]
            _ ≤ Statlib.HighDim.Vocabulary.l1Norm β * (C3 * eta3 n) := hI1_aux
            _ ≤ (C2 * eta2 n) * (C3 * eta3 n) :=
              mul_le_mul_of_nonneg_right hβ_bound hb3_nonneg
        have hsup_le :
            (⨆ v ∈ Set.Icc (0 : ℝ) 1,
              ‖stabilityVec f (hatGamma n ω) γStar (hatW n ω) v‖)
              ≤ C4 * eta4 n := by
          apply Real.iSup_le
          · intro v
            apply Real.iSup_le
            · intro hv
              exact hst_bound v hv
            · exact hb4_nonneg
          · exact hb4_nonneg
        have hdist_term_le :
            (⨆ v ∈ Set.Icc (0 : ℝ) 1,
              ‖stabilityVec f (hatGamma n ω) γStar (hatW n ω) v‖)
              * Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar)
            ≤ (C4 * eta4 n) * (C1 * eta1 n) := by
          calc
            (⨆ v ∈ Set.Icc (0 : ℝ) 1,
                ‖stabilityVec f (hatGamma n ω) γStar (hatW n ω) v‖)
                * Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar)
                ≤ (C4 * eta4 n) *
                    Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar) :=
                  mul_le_mul_of_nonneg_right hsup_le hl1_nonneg_δ
            _ ≤ (C4 * eta4 n) * (C1 * eta1 n) :=
                  mul_le_mul_of_nonneg_left hδ_bound hb4_nonneg
        have hseg' : |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
              - linearScore (ell n ω) γStar (info n γStar)|
            ≤ |∑ j : Fin (p n),
                (wStar (info n γStar) j - hatW n ω j) * dGamma f 0 γStar j|
              + (⨆ v ∈ Set.Icc (0 : ℝ) 1,
                ‖stabilityVec f (hatGamma n ω) γStar (hatW n ω) v‖)
                * Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar) := by
          simpa [f, hatS0, linearScore] using hseg
        have hbound : |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
              - linearScore (ell n ω) γStar (info n γStar)|
            ≤ C * (eta2 n * eta3 n + eta1 n * eta4 n) := by
          calc
            |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
                - linearScore (ell n ω) γStar (info n γStar)|
                ≤ |∑ j : Fin (p n),
                    (wStar (info n γStar) j - hatW n ω j) *
                      dGamma f 0 γStar j|
                  + (⨆ v ∈ Set.Icc (0 : ℝ) 1,
                    ‖stabilityVec f (hatGamma n ω) γStar (hatW n ω) v‖)
                    * Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar) := hseg'
            _ ≤ (C2 * eta2 n) * (C3 * eta3 n)
                  + (C4 * eta4 n) * (C1 * eta1 n) := add_le_add hI1_le hdist_term_le
            _ ≤ C * (eta2 n * eta3 n + eta1 n * eta4 n) := by
              have heta1 : 0 ≤ eta1 n := by
                by_contra h
                push_neg at h
                have hneg := mul_neg_of_pos_of_neg hC1 h
                linarith
              have heta2 : 0 ≤ eta2 n := by
                by_contra h
                push_neg at h
                have hneg := mul_neg_of_pos_of_neg hC2 h
                linarith
              have heta3 : 0 ≤ eta3 n := by
                by_contra h
                push_neg at h
                have hneg := mul_neg_of_pos_of_neg hC3 h
                linarith
              have heta4 : 0 ≤ eta4 n := by
                by_contra h
                push_neg at h
                have hneg := mul_neg_of_pos_of_neg hC4 h
                linarith
              have hη23 : 0 ≤ eta2 n * eta3 n := mul_nonneg heta2 heta3
              have hη14 : 0 ≤ eta1 n * eta4 n := mul_nonneg heta1 heta4
              have hC23 : 0 ≤ C2 * C3 := mul_nonneg (le_of_lt hC2) (le_of_lt hC3)
              have hC14 : 0 ≤ C1 * C4 := mul_nonneg (le_of_lt hC1) (le_of_lt hC4)
              have hdiff :
                  (C2 * C3 + C1 * C4) * (eta2 n * eta3 n + eta1 n * eta4 n)
                    - ((C2 * eta2 n) * (C3 * eta3 n)
                        + (C4 * eta4 n) * (C1 * eta1 n))
                    = (C2 * C3) * (eta1 n * eta4 n)
                        + (C1 * C4) * (eta2 n * eta3 n) := by ring
              have hnonneg1 : 0 ≤ (C2 * C3) * (eta1 n * eta4 n) :=
                mul_nonneg hC23 hη14
              have hnonneg2 : 0 ≤ (C1 * C4) * (eta2 n * eta3 n) :=
                mul_nonneg hC14 hη23
              dsimp [C]
              linarith
        exact hbound
    have hFB : (μ n γStar).real F ≤ (μ n γStar).real B := by
      have hup : (μ n γStar).real F ≤ (μ n γStar).real (B ∪ N) :=
        measureReal_mono hF_sub_BN
      have hu := measureReal_union_le (μ := μ n γStar) B N
      linarith
    linarith
  · intro hT ε hε
    let R : ℕ → ℝ := fun n => eta2 n * eta3 n + eta1 n * eta4 n
    let q : ℕ → ℝ := fun n =>
      (C / Real.sqrt Cp) * |Real.sqrt (n : ℝ) * R n|
    have hT' : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * R n) atTop (𝓝 0) := by
      simpa [R] using hT
    have hTabs : Tendsto (fun n : ℕ => |Real.sqrt (n : ℝ) * R n|) atTop (𝓝 0) := by
      simpa using hT'.abs
    have hq_tendsto : Tendsto q atTop (𝓝 0) := by
      have hmul : Tendsto
          (fun n : ℕ => (C / Real.sqrt Cp) * |Real.sqrt (n : ℝ) * R n|)
          atTop (𝓝 ((C / Real.sqrt Cp) * 0)) :=
        tendsto_const_nhds.mul hTabs
      simpa [q, mul_zero] using hmul
    have hq_small : ∀ᶠ n : ℕ in atTop, |q n| < ε / 3 := by
      have htarget : 0 < ε / 3 := by positivity
      have hball := hq_tendsto.eventually (Metric.ball_mem_nhds (0 : ℝ) htarget)
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hball
    have hgaussLip : ∀ (t x : ℝ),
        |gaussCDF (t + x) - gaussCDF t| ≤ |x| := by
      intro t x
      dsimp [gaussCDF, Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF]
      have hpdf_bound : ∀ y : ℝ,
          ProbabilityTheory.gaussianPDFReal 0 1 y ≤ 1 := by
        intro y
        have hformula :
            ProbabilityTheory.gaussianPDFReal 0 1 y =
              1 / (1 * Real.sqrt (2 * Real.pi)) *
                Real.exp (-(0 - y) ^ 2 / (2 * (1 : ℝ) ^ 2)) := by
          simpa using
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussian_kernel_eq_gaussianPDFReal
              (σ := (1 : ℝ)) (by norm_num) 0 y).symm
        rw [hformula]
        have hden_pos : 0 < 1 * Real.sqrt (2 * Real.pi) := by positivity
        have hsqrt_ge_one : 1 ≤ Real.sqrt (2 * Real.pi) := by
          have harg : (1 : ℝ) ^ 2 ≤ 2 * Real.pi := by
            nlinarith [Real.pi_gt_three]
          simpa using Real.sqrt_le_sqrt harg
        have hfac_le_one : 1 / (1 * Real.sqrt (2 * Real.pi)) ≤ 1 := by
          rw [div_le_iff₀ hden_pos]
          nlinarith
        have hnum : 0 ≤ (0 - y) ^ 2 := sq_nonneg _
        have hden : 0 < 2 * (1 : ℝ) ^ 2 := by norm_num
        have hquot : 0 ≤ (0 - y) ^ 2 / (2 * (1 : ℝ) ^ 2) :=
          div_nonneg hnum (le_of_lt hden)
        have harg : -(0 - y) ^ 2 / (2 * (1 : ℝ) ^ 2) ≤ 0 := by linarith
        have hexp_le : Real.exp (-(0 - y) ^ 2 / (2 * (1 : ℝ) ^ 2)) ≤ 1 := by
          calc
            Real.exp (-(0 - y) ^ 2 / (2 * (1 : ℝ) ^ 2))
                ≤ Real.exp 0 := Real.exp_le_exp.mpr harg
            _ = 1 := Real.exp_zero
        have hexp_nonneg :
            0 ≤ Real.exp (-(0 - y) ^ 2 / (2 * (1 : ℝ) ^ 2)) :=
          Real.exp_nonneg _
        have hle := mul_le_mul hfac_le_one hexp_le hexp_nonneg (by norm_num : (0 : ℝ) ≤ 1)
        simpa using hle
      have hIoc_bound : ∀ a b : ℝ, a ≤ b →
          (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc a b)
            ≤ b - a := by
        intro a b hab
        have hf_int : IntegrableOn (ProbabilityTheory.gaussianPDFReal 0 1) (Set.Ioc a b) :=
          (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
        have hfin : (volume : Measure ℝ) (Set.Ioc a b) ≠ ⊤ := by
          by_cases habeq : a = b
          · subst b
            simp
          · have hlt : a < b := lt_of_le_of_ne hab habeq
            intro htop
            have hreal := Real.volume_real_Ioc (a := a) (b := b)
            have hzero : (volume : Measure ℝ).real (Set.Ioc a b) = 0 := by
              simp [Measure.real, htop]
            rw [hreal] at hzero
            have hpos : 0 < max (b - a) 0 :=
              lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ _)
            linarith
        have hg_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc a b) := by
          apply MeasureTheory.integrableOn_const
          · exact hfin
          · simp
        have hmono := MeasureTheory.setIntegral_mono hf_int hg_int
          (fun y => hpdf_bound y)
        have hconst_int :
            (∫ y in Set.Ioc a b, (1 : ℝ)) = b - a := by
          rw [MeasureTheory.setIntegral_const]
          have hvol : (volume : Measure ℝ).real (Set.Ioc a b) = b - a := by
            rw [Real.volume_real_Ioc, max_eq_left]
            linarith [hab]
          rw [hvol]
          simp [smul_eq_mul]
        rw [hconst_int] at hmono
        have hIntNonneg :
            0 ≤ ∫ y in Set.Ioc a b, ProbabilityTheory.gaussianPDFReal 0 1 y :=
          MeasureTheory.integral_nonneg
            (fun y => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y)
        calc
          (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc a b)
              = ((ProbabilityTheory.gaussianReal 0 1) (Set.Ioc a b)).toReal := rfl
          _ = (ENNReal.ofReal
                (∫ y in Set.Ioc a b, ProbabilityTheory.gaussianPDFReal 0 1 y)).toReal := by
              rw [ProbabilityTheory.gaussianReal_apply_eq_integral
                0 (v := (1 : NNReal)) one_ne_zero (Set.Ioc a b)]
          _ = ∫ y in Set.Ioc a b, ProbabilityTheory.gaussianPDFReal 0 1 y :=
              ENNReal.toReal_ofReal hIntNonneg
          _ ≤ (b - a) := hmono
      by_cases hx : 0 ≤ x
      · have hab : t ≤ t + x := by linarith
        have hdisj : Disjoint (Set.Iic t) (Set.Ioc t (t + x)) := by
          rw [Set.disjoint_left]
          intro y hy1 hy2
          exact (not_lt_of_ge (Set.mem_Iic.mp hy1)) (Set.mem_Ioc.mp hy2).1
        have hunion : Set.Iic t ∪ Set.Ioc t (t + x) = Set.Iic (t + x) := by
          ext y
          constructor
          · rintro (hy | hy)
            · exact Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp hy) (by linarith))
            · exact Set.mem_Iic.mpr (Set.mem_Ioc.mp hy).2
          · intro hy
            by_cases hyt : y ≤ t
            · exact Or.inl (Set.mem_Iic.mpr hyt)
            · exact Or.inr (Set.mem_Ioc.mpr
                ⟨lt_of_not_ge hyt, Set.mem_Iic.mp hy⟩)
        have hunion_real := MeasureTheory.measureReal_union
          (μ := ProbabilityTheory.gaussianReal 0 1) (s₁ := Set.Iic t)
          (s₂ := Set.Ioc t (t + x)) hdisj measurableSet_Ioc
          (measure_ne_top _ _) (measure_ne_top _ _)
        rw [hunion] at hunion_real
        have hdiff_eq :
            (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (t + x))
                - (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t)
              = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc t (t + x)) := by
          linarith
        have hnonneg : 0 ≤ (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc t (t + x)) :=
          ENNReal.toReal_nonneg
        change |(ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (t + x))
            - (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t)| ≤ |x|
        have hbound := hIoc_bound t (t + x) hab
        rw [hdiff_eq, abs_of_nonneg hnonneg]
        have hlen : (t + x - t) = x := by ring
        rw [hlen] at hbound
        simpa [abs_of_nonneg hx] using hbound
      · have hxneg : x < 0 := lt_of_not_ge hx
        have hab : t + x ≤ t := by linarith
        have hdisj : Disjoint (Set.Iic (t + x)) (Set.Ioc (t + x) t) := by
          rw [Set.disjoint_left]
          intro y hy1 hy2
          exact (not_lt_of_ge (Set.mem_Iic.mp hy1)) (Set.mem_Ioc.mp hy2).1
        have hunion : Set.Iic (t + x) ∪ Set.Ioc (t + x) t = Set.Iic t := by
          ext y
          constructor
          · rintro (hy | hy)
            · exact Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp hy) hab)
            · exact Set.mem_Iic.mpr (Set.mem_Ioc.mp hy).2
          · intro hy
            by_cases hyt : y ≤ t + x
            · exact Or.inl (Set.mem_Iic.mpr hyt)
            · exact Or.inr (Set.mem_Ioc.mpr
                ⟨lt_of_not_ge hyt, Set.mem_Iic.mp hy⟩)
        have hunion_real := MeasureTheory.measureReal_union
          (μ := ProbabilityTheory.gaussianReal 0 1) (s₁ := Set.Iic (t + x))
          (s₂ := Set.Ioc (t + x) t) hdisj measurableSet_Ioc
          (measure_ne_top _ _) (measure_ne_top _ _)
        rw [hunion] at hunion_real
        have hdiff_eq :
            (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (t + x))
                - (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t)
              = -((ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc (t + x) t)) := by
          linarith
        have hnonneg : 0 ≤ (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioc (t + x) t) :=
          ENNReal.toReal_nonneg
        change |(ProbabilityTheory.gaussianReal 0 1).real (Set.Iic (t + x))
            - (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t)| ≤ |x|
        have hbound := hIoc_bound (t + x) t hab
        rw [hdiff_eq, abs_neg, abs_of_nonneg hnonneg]
        have hlen : (t - (t + x)) = -x := by ring
        rw [hlen] at hbound
        have hneg : |x| = -x := abs_of_neg hxneg
        simpa [hneg] using hbound
    have hδpos : 0 < ε / 12 := by positivity
    have hε3pos : 0 < ε / 3 := by positivity
    filter_upwards [hU1 (ε / 12) hδpos, hU2 (ε / 12) hδpos,
      hU3 (ε / 12) hδpos, hU4 (ε / 12) hδpos,
      hCLT (ε / 3) hε3pos, hq_small] with n hn1 hn2 hn3 hn4 hCLTn hqsmall
    intro γStar hγStar t
    let F1 : Set Ω := {ω | evF1 (C1 * eta1 n) (hatGamma n ω) γStar}
    let F2 : Set Ω := {ω | evF2 (C2 * eta2 n) (hatW n ω) (info n γStar)}
    let F3 : Set Ω := {ω | evF3 (C3 * eta3 n) (ell n ω) γStar}
    let F4 : Set Ω :=
      {ω | evF4 (C4 * eta4 n) (ell n ω) (hatGamma n ω) γStar (hatW n ω)}
    let F : Set Ω := F1 ∩ (F2 ∩ (F3 ∩ F4))
    have hm1 : MeasurableSet F1 :=
      (hMeasEv n γStar (C1 * eta1 n) hγStar).1
    have hm2 : MeasurableSet F2 :=
      (hMeasEv n γStar (C2 * eta2 n) hγStar).2.1
    have hm3 : MeasurableSet F3 :=
      (hMeasEv n γStar (C3 * eta3 n) hγStar).2.2.1
    have hm4 : MeasurableSet F4 :=
      (hMeasEv n γStar (C4 * eta4 n) hγStar).2.2.2
    have hmF : MeasurableSet F := hm1.inter (hm2.inter (hm3.inter hm4))
    have hn1' : 1 - ε / 12 < (μ n γStar).real F1 := hn1 γStar hγStar
    have hn2' : 1 - ε / 12 < (μ n γStar).real F2 := hn2 γStar hγStar
    have hn3' : 1 - ε / 12 < (μ n γStar).real F3 := hn3 γStar hγStar
    have hn4' : 1 - ε / 12 < (μ n γStar).real F4 := hn4 γStar hγStar
    haveI : IsProbabilityMeasure (μ n γStar) := hProb n γStar
    have hμuniv : (μ n γStar).real Set.univ = 1 := by simp
    have hc1 : (μ n γStar).real F1ᶜ < ε / 12 := by
      have hsum := measureReal_add_measureReal_compl (μ := μ n γStar) hm1
      rw [hμuniv] at hsum
      linarith
    have hc2 : (μ n γStar).real F2ᶜ < ε / 12 := by
      have hsum := measureReal_add_measureReal_compl (μ := μ n γStar) hm2
      rw [hμuniv] at hsum
      linarith
    have hc3 : (μ n γStar).real F3ᶜ < ε / 12 := by
      have hsum := measureReal_add_measureReal_compl (μ := μ n γStar) hm3
      rw [hμuniv] at hsum
      linarith
    have hc4 : (μ n γStar).real F4ᶜ < ε / 12 := by
      have hsum := measureReal_add_measureReal_compl (μ := μ n γStar) hm4
      rw [hμuniv] at hsum
      linarith
    have hFc_sub : Fᶜ ⊆ F1ᶜ ∪ (F2ᶜ ∪ (F3ᶜ ∪ F4ᶜ)) := by
      intro ω hω
      simp only [F, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at hω ⊢
      tauto
    have hFc_lt : (μ n γStar).real Fᶜ < ε / 3 := by
      have hle0 : (μ n γStar).real Fᶜ ≤
          (μ n γStar).real (F1ᶜ ∪ (F2ᶜ ∪ (F3ᶜ ∪ F4ᶜ))) :=
        measureReal_mono hFc_sub
      have hle1 := measureReal_union_le (μ := μ n γStar) F1ᶜ (F2ᶜ ∪ (F3ᶜ ∪ F4ᶜ))
      have hle2 := measureReal_union_le (μ := μ n γStar) F2ᶜ (F3ᶜ ∪ F4ᶜ)
      have hle3 := measureReal_union_le (μ := μ n γStar) F3ᶜ F4ᶜ
      linarith
    let N : Set Ω :=
      {ω | ¬ ContDiff ℝ 2
        (fun z : ℝ × (Fin (p n) → ℝ) => ell n ω z.1 z.2)}
    have hNnull : (μ n γStar) N = 0 := by
      have hae := hSmooth n γStar hγStar
      rw [MeasureTheory.ae_iff] at hae
      exact hae
    have hNreal : (μ n γStar).real N = 0 := by
      simp [Measure.real, hNnull]
    have hF_bound : ∀ (ω : Ω), ω ∈ F →
        ContDiff ℝ 2
          (fun z : ℝ × (Fin (p n) → ℝ) => ell n ω z.1 z.2) →
        |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
            - linearScore (ell n ω) γStar (info n γStar)| ≤ C * R n := by
      intro ω hωF hC2ω
      have h1 : evF1 (C1 * eta1 n) (hatGamma n ω) γStar := hωF.1
      have h2 : evF2 (C2 * eta2 n) (hatW n ω) (info n γStar) := hωF.2.1
      have h3 : evF3 (C3 * eta3 n) (ell n ω) γStar := hωF.2.2.1
      have h4 : evF4 (C4 * eta4 n) (ell n ω) (hatGamma n ω) γStar (hatW n ω) :=
        hωF.2.2.2
      let f : ℝ → (Fin (p n) → ℝ) → ℝ := fun θ γ => ell n ω θ γ
      have hC2f : ContDiff ℝ 2
          (fun z : ℝ × (Fin (p n) → ℝ) => f z.1 z.2) := by
        simpa [f] using hC2ω
      have hseg := smooth_segment_score_approximation_5d04a66f
        (p n) f hC2f γStar (hatGamma n ω) (wStar (info n γStar)) (hatW n ω)
      let g : Fin (p n) → ℝ := fun j => dGamma f 0 γStar j
      let β : Fin (p n) → ℝ := fun j => hatW n ω j - wStar (info n γStar) j
      have hβ_bound : Statlib.HighDim.Vocabulary.l1Norm β ≤ C2 * eta2 n := by
        simpa [evF2, β] using h2
      have hg_bound : ‖g‖ ≤ C3 * eta3 n := by
        simpa [evF3, g] using h3
      have hδ_bound :
          Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar) ≤ C1 * eta1 n := by
        simpa [evF1] using h1
      have hst_bound : ∀ v ∈ Set.Icc (0 : ℝ) 1,
          ‖stabilityVec f (hatGamma n ω) γStar (hatW n ω) v‖ ≤ C4 * eta4 n := by
        intro v hv
        simpa [evF4, f] using h4 v hv
      have hl1_nonneg_β : 0 ≤ Statlib.HighDim.Vocabulary.l1Norm β :=
        Statlib.HighDim.Geometry.l1Norm_nonneg β
      have hl1_nonneg_δ : 0 ≤
          Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar) :=
        Statlib.HighDim.Geometry.l1Norm_nonneg (hatGamma n ω - γStar)
      have hb1_nonneg : 0 ≤ C1 * eta1 n := le_trans hl1_nonneg_δ hδ_bound
      have hb2_nonneg : 0 ≤ C2 * eta2 n := le_trans hl1_nonneg_β hβ_bound
      have hb3_nonneg : 0 ≤ C3 * eta3 n := le_trans (norm_nonneg g) hg_bound
      have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
      have hb4_nonneg : 0 ≤ C4 * eta4 n :=
        le_trans (norm_nonneg (stabilityVec f (hatGamma n ω) γStar (hatW n ω) 0))
          (hst_bound 0 h0mem)
      have hcoord : ∀ j : Fin (p n), |(-g) j| ≤ C3 * eta3 n := by
        intro j
        have hle := norm_le_pi_norm g j
        have hle' : |g j| ≤ ‖g‖ := by
          simpa [Real.norm_eq_abs] using hle
        simpa [abs_neg] using le_trans hle' hg_bound
      have hI1_aux :=
        Statlib.HighDim.Vocabulary.abs_sum_mul_le_l1Norm_mul_coord_bound
          β (fun j => -g j) (C3 * eta3 n) hb3_nonneg hcoord
      have hsum_eq : (∑ j : Fin (p n),
            (wStar (info n γStar) j - hatW n ω j) * dGamma f 0 γStar j)
          = ∑ j : Fin (p n), β j * (-g j) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [β, g]
        ring
      have hI1_le : |∑ j : Fin (p n),
            (wStar (info n γStar) j - hatW n ω j) * dGamma f 0 γStar j|
          ≤ (C2 * eta2 n) * (C3 * eta3 n) := by
        calc
          |∑ j : Fin (p n),
              (wStar (info n γStar) j - hatW n ω j) * dGamma f 0 γStar j|
              = |∑ j : Fin (p n), β j * (-g j)| := by rw [hsum_eq]
          _ ≤ Statlib.HighDim.Vocabulary.l1Norm β * (C3 * eta3 n) := hI1_aux
          _ ≤ (C2 * eta2 n) * (C3 * eta3 n) :=
            mul_le_mul_of_nonneg_right hβ_bound hb3_nonneg
      have hsup_le :
          (⨆ v ∈ Set.Icc (0 : ℝ) 1,
            ‖stabilityVec f (hatGamma n ω) γStar (hatW n ω) v‖)
            ≤ C4 * eta4 n := by
        apply Real.iSup_le
        · intro v
          apply Real.iSup_le
          · intro hv
            exact hst_bound v hv
          · exact hb4_nonneg
        · exact hb4_nonneg
      have hdist_term_le :
          (⨆ v ∈ Set.Icc (0 : ℝ) 1,
            ‖stabilityVec f (hatGamma n ω) γStar (hatW n ω) v‖)
            * Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar)
          ≤ (C4 * eta4 n) * (C1 * eta1 n) := by
        calc
          (⨆ v ∈ Set.Icc (0 : ℝ) 1,
              ‖stabilityVec f (hatGamma n ω) γStar (hatW n ω) v‖)
              * Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar)
              ≤ (C4 * eta4 n) *
                  Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar) :=
                mul_le_mul_of_nonneg_right hsup_le hl1_nonneg_δ
          _ ≤ (C4 * eta4 n) * (C1 * eta1 n) :=
                mul_le_mul_of_nonneg_left hδ_bound hb4_nonneg
      have hseg' : |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
            - linearScore (ell n ω) γStar (info n γStar)|
          ≤ |∑ j : Fin (p n),
              (wStar (info n γStar) j - hatW n ω j) * dGamma f 0 γStar j|
            + (⨆ v ∈ Set.Icc (0 : ℝ) 1,
              ‖stabilityVec f (hatGamma n ω) γStar (hatW n ω) v‖)
              * Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar) := by
        simpa [f, hatS0, linearScore] using hseg
      have hbound : |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
            - linearScore (ell n ω) γStar (info n γStar)| ≤ C * R n := by
        have heta1 : 0 ≤ eta1 n := by
          by_contra h
          push_neg at h
          have hneg := mul_neg_of_pos_of_neg hC1 h
          linarith
        have heta2 : 0 ≤ eta2 n := by
          by_contra h
          push_neg at h
          have hneg := mul_neg_of_pos_of_neg hC2 h
          linarith
        have heta3 : 0 ≤ eta3 n := by
          by_contra h
          push_neg at h
          have hneg := mul_neg_of_pos_of_neg hC3 h
          linarith
        have heta4 : 0 ≤ eta4 n := by
          by_contra h
          push_neg at h
          have hneg := mul_neg_of_pos_of_neg hC4 h
          linarith
        have hη23 : 0 ≤ eta2 n * eta3 n := mul_nonneg heta2 heta3
        have hη14 : 0 ≤ eta1 n * eta4 n := mul_nonneg heta1 heta4
        have hC23 : 0 ≤ C2 * C3 := mul_nonneg (le_of_lt hC2) (le_of_lt hC3)
        have hC14 : 0 ≤ C1 * C4 := mul_nonneg (le_of_lt hC1) (le_of_lt hC4)
        have hdiff :
            (C2 * C3 + C1 * C4) * (eta2 n * eta3 n + eta1 n * eta4 n)
              - ((C2 * eta2 n) * (C3 * eta3 n)
                  + (C4 * eta4 n) * (C1 * eta1 n))
              = (C2 * C3) * (eta1 n * eta4 n)
                  + (C1 * C4) * (eta2 n * eta3 n) := by ring
        have hnonneg1 : 0 ≤ (C2 * C3) * (eta1 n * eta4 n) :=
          mul_nonneg hC23 hη14
        have hnonneg2 : 0 ≤ (C1 * C4) * (eta2 n * eta3 n) :=
          mul_nonneg hC14 hη23
        calc
          |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
              - linearScore (ell n ω) γStar (info n γStar)|
              ≤ |∑ j : Fin (p n),
                  (wStar (info n γStar) j - hatW n ω j) *
                    dGamma f 0 γStar j|
                + (⨆ v ∈ Set.Icc (0 : ℝ) 1,
                  ‖stabilityVec f (hatGamma n ω) γStar (hatW n ω) v‖)
                  * Statlib.HighDim.Vocabulary.l1Norm (hatGamma n ω - γStar) := hseg'
          _ ≤ (C2 * eta2 n) * (C3 * eta3 n)
                + (C4 * eta4 n) * (C1 * eta1 n) := add_le_add hI1_le hdist_term_le
          _ ≤ C * (eta2 n * eta3 n + eta1 n * eta4 n) := by
            dsimp [C]
            linarith
          _ = C * R n := by simp [R]
      exact hbound
    have hIp_le : Cp ≤ Ipartial (info n γStar) := hCp_bound n γStar hγStar
    have hIpos : 0 < Ipartial (info n γStar) := lt_of_lt_of_le hCp hIp_le
    let Y : Ω → ℝ := fun ω => centralizedScore n (ell n ω) γStar (info n γStar)
    let Z : Ω → ℝ := fun ω =>
      Real.sqrt (n : ℝ) * hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
        * invSqrt (Ipartial (info n γStar))
    have hZY : ∀ (ω : Ω), ω ∈ F → ω ∉ N →
        |Z ω - Y ω| ≤ q n := by
      intro ω hωF hωN
      have hC2ω : ContDiff ℝ 2
          (fun z : ℝ × (Fin (p n) → ℝ) => ell n ω z.1 z.2) := by
        simpa [N] using hωN
      have hdiff := hF_bound ω hωF hC2ω
      have hR_nonneg : 0 ≤ R n := by
        by_contra hR
        push_neg at hR
        have hneg : C * R n < 0 := mul_neg_of_pos_of_neg hCpos hR
        have hnonneg := abs_nonneg
          (hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
            - linearScore (ell n ω) γStar (info n γStar))
        linarith
      have hInvs : invSqrt (Ipartial (info n γStar))
          = (Real.sqrt (Ipartial (info n γStar)))⁻¹ := by
        simp [invSqrt, hIpos]
      have hZY_eq : Z ω - Y ω =
          (Real.sqrt (n : ℝ) / Real.sqrt (Ipartial (info n γStar))) *
            (hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
              - linearScore (ell n ω) γStar (info n γStar)) := by
        dsimp [Z, Y, centralizedScore]
        rw [hInvs]
        simp only [div_eq_mul_inv]
        ring
      have hquot_nonneg : 0 ≤
          Real.sqrt (n : ℝ) / Real.sqrt (Ipartial (info n γStar)) :=
        div_nonneg (Real.sqrt_nonneg _)
          (le_of_lt (Real.sqrt_pos.mpr hIpos))
      have hZY_abs : |Z ω - Y ω| =
          (Real.sqrt (n : ℝ) / Real.sqrt (Ipartial (info n γStar))) *
            |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
              - linearScore (ell n ω) γStar (info n γStar)| := by
        rw [hZY_eq, abs_mul, abs_of_nonneg hquot_nonneg]
      have hsqrt_le : Real.sqrt Cp ≤ Real.sqrt (Ipartial (info n γStar)) :=
        Real.sqrt_le_sqrt hIp_le
      have hsqrtCp_pos : 0 < Real.sqrt Cp := Real.sqrt_pos.mpr hCp
      have hinv_le : (Real.sqrt (Ipartial (info n γStar)))⁻¹
          ≤ (Real.sqrt Cp)⁻¹ := by
        simpa [one_div] using one_div_le_one_div_of_le hsqrtCp_pos hsqrt_le
      have hfactor_le :
          Real.sqrt (n : ℝ) / Real.sqrt (Ipartial (info n γStar))
            ≤ Real.sqrt (n : ℝ) / Real.sqrt Cp := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hinv_le (Real.sqrt_nonneg (n : ℝ))
      have hfactor_nonneg : 0 ≤ Real.sqrt (n : ℝ) / Real.sqrt Cp :=
        div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsqrtCp_pos)
      calc
        |Z ω - Y ω|
            = (Real.sqrt (n : ℝ) / Real.sqrt (Ipartial (info n γStar))) *
                |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
                  - linearScore (ell n ω) γStar (info n γStar)| := hZY_abs
        _ ≤ (Real.sqrt (n : ℝ) / Real.sqrt Cp) *
                |hatS0 (ell n ω) (hatGamma n ω) (hatW n ω)
                  - linearScore (ell n ω) γStar (info n γStar)| :=
              mul_le_mul_of_nonneg_right hfactor_le (abs_nonneg _)
        _ ≤ (Real.sqrt (n : ℝ) / Real.sqrt Cp) * (C * R n) :=
              mul_le_mul_of_nonneg_left hdiff hfactor_nonneg
        _ = q n := by
              have hprod_nonneg : 0 ≤ Real.sqrt (n : ℝ) * R n :=
                mul_nonneg (Real.sqrt_nonneg _) hR_nonneg
              dsimp [q]
              rw [abs_of_nonneg hprod_nonneg]
              ring
    let SZ : Set Ω := {ω | Z ω ≤ t}
    let SYU : Set Ω := {ω | Y ω ≤ t + q n}
    let SYL : Set Ω := {ω | Y ω ≤ t - q n}
    have hSZ_F_sub : SZ ∩ F ⊆ SYU ∪ N := by
      intro ω hω
      by_cases hωN : ω ∈ N
      · exact Or.inr hωN
      · left
        have hZle : Z ω ≤ t := hω.1
        have hq := hZY ω hω.2 hωN
        have hYle : Y ω ≤ t + q n := by
          have hle := (abs_le.mp hq).1
          linarith
        exact hYle
    have hUpperDist : (μ n γStar).real SZ
        ≤ (μ n γStar).real SYU + (μ n γStar).real Fᶜ := by
      have hm : (μ n γStar).real (SZ ∩ F) ≤ (μ n γStar).real (SYU ∪ N) :=
        measureReal_mono (μ := μ n γStar) hSZ_F_sub (measure_ne_top _ _)
      have hu := measureReal_union_le (μ := μ n γStar) SYU N
      have hsub : SZ ⊆ (SZ ∩ F) ∪ Fᶜ := by
        intro ω hω
        by_cases hωF : ω ∈ F
        · exact Or.inl ⟨hω, hωF⟩
        · exact Or.inr hωF
      have hm2 : (μ n γStar).real SZ ≤
          (μ n γStar).real ((SZ ∩ F) ∪ Fᶜ) :=
        measureReal_mono (μ := μ n γStar) hsub (measure_ne_top _ _)
      have hu2 := measureReal_union_le (μ := μ n γStar) (SZ ∩ F) Fᶜ
      linarith
    have hSYL_F_sub : SYL ∩ F ⊆ SZ ∪ N := by
      intro ω hω
      by_cases hωN : ω ∈ N
      · exact Or.inr hωN
      · left
        have hYle : Y ω ≤ t - q n := hω.1
        have hq := hZY ω hω.2 hωN
        have hZle : Z ω ≤ t := by
          have hle := (abs_le.mp hq).2
          linarith
        exact hZle
    have hLowerDist : (μ n γStar).real SYL - (μ n γStar).real Fᶜ
        ≤ (μ n γStar).real SZ := by
      have hm : (μ n γStar).real (SYL ∩ F) ≤ (μ n γStar).real (SZ ∪ N) :=
        measureReal_mono (μ := μ n γStar) hSYL_F_sub (measure_ne_top _ _)
      have hu := measureReal_union_le (μ := μ n γStar) SZ N
      have hsub : SYL ⊆ (SYL ∩ F) ∪ Fᶜ := by
        intro ω hω
        by_cases hωF : ω ∈ F
        · exact Or.inl ⟨hω, hωF⟩
        · exact Or.inr hωF
      have hm2 : (μ n γStar).real SYL ≤
          (μ n γStar).real ((SYL ∩ F) ∪ Fᶜ) :=
        measureReal_mono (μ := μ n γStar) hsub (measure_ne_top _ _)
      have hu2 := measureReal_union_le (μ := μ n γStar) (SYL ∩ F) Fᶜ
      linarith
    have hCLT_U := hCLTn γStar hγStar (t + q n)
    have hCLT_L := hCLTn γStar hγStar (t - q n)
    have hCLT_U' : |(μ n γStar).real SYU - gaussCDF (t + q n)| < ε / 3 := by
      simpa [SYU, Y] using hCLT_U
    have hCLT_L' : |(μ n γStar).real SYL - gaussCDF (t - q n)| < ε / 3 := by
      simpa [SYL, Y] using hCLT_L
    have hG_plus : |gaussCDF (t + q n) - gaussCDF t| < ε / 3 := by
      have hle := hgaussLip t (q n)
      exact lt_of_le_of_lt hle hqsmall
    have hG_minus : |gaussCDF (t - q n) - gaussCDF t| < ε / 3 := by
      have hle := hgaussLip t (-q n)
      have hle' : |gaussCDF (t - q n) - gaussCDF t| ≤ |q n| := by
        simpa [sub_eq_add_neg, abs_neg] using hle
      exact lt_of_le_of_lt hle' hqsmall
    have hSZ_upper : (μ n γStar).real SZ < gaussCDF t + ε := by
      have h1 := (abs_lt.mp hCLT_U').2
      have h2 := (abs_lt.mp hG_plus).2
      linarith
    have hSZ_lower : gaussCDF t - ε < (μ n γStar).real SZ := by
      have h1 := (abs_lt.mp hCLT_L').1
      have h2 := (abs_lt.mp hG_minus).1
      linarith
    change |(μ n γStar).real SZ - gaussCDF t| < ε
    rw [abs_lt]
    constructor <;> linarith
  /- @proof-region region.root.f37dbe7c8519 end -/

end Statlib.Imported

