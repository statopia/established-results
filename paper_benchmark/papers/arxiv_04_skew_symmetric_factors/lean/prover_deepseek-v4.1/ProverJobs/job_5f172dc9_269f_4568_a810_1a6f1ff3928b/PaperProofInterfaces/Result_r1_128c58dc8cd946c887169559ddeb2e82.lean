import Lean
import ProverJobs.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.ExternalNodes.Node_318ed2ef8c6c4aeb8b42
import ProverJobs.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.ExternalNodes.Node_55c788d57ff4412cb788
import ProverJobs.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Vocabulary
import ProverJobs.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.ProvedNodes
import ProverJobs.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Base

namespace PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

theorem paper_38771a0d44e94aa0ad984b8b46b4ea3c
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_ident : ∀ p : UpperTriIndex,
      ProbabilityTheory.IdentDistrib (upperTriX ε p)
        (upperTriX ε ⟨(0, 1), by norm_num⟩) μ μ)
    (hε_mem : ∀ (p : UpperTriIndex) (k : ℕ), 1 ≤ k →
      MeasureTheory.MemLp (upperTriX ε p) (k : ENNReal) μ)
    (hε_mean : ∀ p : UpperTriIndex, ∫ ω, upperTriX ε p ω ∂μ = 0)
    (hε_var : ∀ p : UpperTriIndex, ∫ ω, (upperTriX ε p ω) ^ 2 ∂μ = 1)
    (r : ℕ) (θ : Fin r → ℝ)
    (hθ_pos : ∀ j : Fin r, 0 < θ j)
    (hθ_anti : Antitone θ)
    (u v : (n : ℕ) → Fin r → Fin n → ℝ)
    (h_ortho : ∀ n : ℕ, 2 * r ≤ n → IsOrthonormalPair (u n) (v n))
    (D : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ) (hD : D.IsDiag)
    (K : Set ℝ) (hK_compact : IsCompact K)
    (hK_away : K ⊆ (Set.Icc (-2 : ℝ) 2)ᶜ)
    (hF : ∀ a ∈ K, limitingDeterminant D a ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, ∀ a ∈ K,
      a ∉ spectrum ℝ (perturbedHermitianMatrix ε u v D n ω)
:= by
  /- @proof-region region.root.aa9cd5fdda70 begin -/
  by_cases hKempty : K = ∅
  · filter_upwards with ω
    filter_upwards with n a ha
    simp [hKempty] at ha
  · let p0 : UpperTriIndex := ⟨(0, 1), by norm_num⟩
    let ν : Measure ℝ := Measure.map (upperTriX ε p0) μ
    haveI hν_prob : IsProbabilityMeasure ν := by
      dsimp [ν]
      exact Measure.isProbabilityMeasure_map (hε_meas p0).aemeasurable
    have hν_mean : ∫ x : ℝ, x ∂ν = 0 := by
      dsimp [ν]
      have hmap := MeasureTheory.integral_map (μ := μ) (φ := upperTriX ε p0)
        (f := fun x : ℝ => x) (hε_meas p0).aemeasurable
        (continuous_id.aestronglyMeasurable)
      simpa [hε_mean p0] using hmap
    have hν_var : ∫ x : ℝ, x ^ 2 ∂ν = 1 := by
      dsimp [ν]
      have hmap := MeasureTheory.integral_map (μ := μ) (φ := upperTriX ε p0)
        (f := fun x : ℝ => x ^ 2) (hε_meas p0).aemeasurable
        (by fun_prop : Continuous (fun x : ℝ => x ^ 2)).aestronglyMeasurable
      simpa [hε_var p0] using hmap
    have hν_pow : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν := by
      intro k
      by_cases hk : k = 0
      · subst k
        simp
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        have hmem := hε_mem p0 k hk1
        have hint0 : Integrable (fun ω : Ω => |upperTriX ε p0 ω| ^ k) μ := by
          have h := hmem.integrable_norm_pow hk
          simpa [Real.norm_eq_abs] using h
        dsimp [ν]
        exact (MeasureTheory.integrable_map_measure
          (f := upperTriX ε p0) (μ := μ)
          (by fun_prop : Continuous (fun x : ℝ => |x| ^ k)).aestronglyMeasurable
          (hε_meas p0).aemeasurable).2
          (by simpa [Function.comp] using hint0)
    have hA7 :=
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.paper_50cb5d4118fe442f8b084f6b51bd5c0b
        (Ω := Ω) (μ := μ) ν hν_mean hν_var hν_pow
        ε hε_meas hε_indep (fun p => (hε_ident p).map_eq)
    let Kc : Set ℂ := (fun a : ℝ => (a : ℂ)) '' K
    have hKc_compact : IsCompact Kc := by
      dsimp [Kc]
      exact hK_compact.image Complex.continuous_ofReal
    have hKc_away : Kc ⊆ (Set.image (fun x : ℝ => (x : ℂ)) (Set.Icc (-2 : ℝ) 2))ᶜ := by
      intro z hz hzmem
      rcases hz with ⟨a, ha, rfl⟩
      rcases hzmem with ⟨x, hx, hxa⟩
      have hax : x = a := Complex.ofReal_injective hxa
      exact hK_away ha (by simpa [hax] using hx)
    have hA9 :=
      PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.paper_8aa42d8541a7477b89232792edfb13c6
        (Ω := Ω) (μ := μ)
        ε hε_meas hε_indep hε_ident hε_mem hε_mean hε_var
        r θ hθ_pos hθ_anti u v h_ortho Kc hKc_compact hKc_away
    have hK_nonempty : K.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      exact hKempty
    have hcont_m : ContinuousOn (fun a : ℝ => semicircleStieltjes (a : ℂ)) K := by
      intro a ha
      exact (semicircle_stieltjes_real_continuity_0dc0d8fd a (hK_away ha)).continuousWithinAt
    have hcont_g : Continuous (fun z : ℂ =>
        Matrix.det ((1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) +
          z • D.map (fun x : ℝ => (x : ℂ)))) := by
      apply Continuous.matrix_det
      fun_prop
    have hcont_F : ContinuousOn (fun a : ℝ => limitingDeterminant D a) K := by
      simpa [limitingDeterminant, Function.comp] using
        hcont_g.comp_continuousOn hcont_m
    have hcont_norm : ContinuousOn (fun a : ℝ => ‖limitingDeterminant D a‖) K :=
      continuous_norm.comp_continuousOn hcont_F
    obtain ⟨aF, haF_K, hFmin⟩ :=
      hK_compact.exists_isMinOn hK_nonempty hcont_norm
    let η : ℝ := ‖limitingDeterminant D aF‖
    have hη_pos : 0 < η := by
      dsimp [η]
      exact norm_pos_iff.mpr (hF aF haF_K)
    have hη_le : ∀ a ∈ K, η ≤ ‖limitingDeterminant D a‖ := by
      intro a ha
      exact hFmin ha
    obtain ⟨amin, haminK, hminabs⟩ :=
      hK_compact.exists_isMinOn hK_nonempty
        (by fun_prop : ContinuousOn (fun a : ℝ => |a|) K)
    have hamin_abs_gt2 : 2 < |amin| := by
      have hnot : ¬ |amin| ≤ 2 := by
        intro hle
        exact hK_away haminK (abs_le.mp hle)
      linarith
    let δ : ℝ := (|amin| - 2) / 2
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      linarith
    have h2δ_lt : 2 + δ < |amin| := by
      dsimp [δ]
      linarith
    have hK_abs_ge : ∀ a ∈ K, |amin| ≤ |a| := by
      intro a ha
      exact hminabs ha
    have hW_herm : ∀ (n : ℕ) (ω : Ω), (hermitianNoiseMatrix ε n ω).IsHermitian := by
      intro n ω
      rw [Matrix.IsHermitian]
      ext i j
      simp only [Matrix.conjTranspose_apply, hermitianNoiseMatrix, Matrix.smul_apply,
        Matrix.map_apply, skewNoiseMatrix, Matrix.of_apply]
      by_cases hij : (i : ℕ) < (j : ℕ)
      · have hji : ¬ (j : ℕ) < (i : ℕ) := by omega
        simp [hij, hji]
      · by_cases hji : (j : ℕ) < (i : ℕ)
        · simp [hij, hji]
        · simp [hij, hji]
    have h_spec_W_ae : ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop,
        ∀ x ∈ spectrum ℝ (hermitianNoiseMatrix ε n ω), |x| ≤ 2 + δ := by
      filter_upwards [hA7.2.1, hA7.2.2.1] with ω htop hbot
      have htop_ev : ∀ᶠ n : ℕ in Filter.atTop,
          dist (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n 1 ω) 2 < δ := by
        filter_upwards [htop.eventually (Metric.ball_mem_nhds (2 : ℝ) hδ_pos)] with n hn
        simpa [Metric.mem_ball] using hn
      have hbot_ev : ∀ᶠ n : ℕ in Filter.atTop,
          dist (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n n ω) (-2) < δ := by
        filter_upwards [hbot.eventually (Metric.ball_mem_nhds (-2 : ℝ) hδ_pos)] with n hn
        simpa [Metric.mem_ball] using hn
      have hn_ev : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n :=
        Filter.eventually_atTop.mpr ⟨1, fun n hn => hn⟩
      filter_upwards [htop_ev, hbot_ev, hn_ev] with n htn hbn hn1
      intro x hx
      have hW := hW_herm n ω
      have hWeq :
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix ε n ω =
            hermitianNoiseMatrix ε n ω := by
        unfold PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix
        unfold hermitianNoiseMatrix
        ext i j
        simp only [Matrix.smul_apply, Matrix.map_apply,
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.skewNoiseMatrix,
          skewNoiseMatrix, Matrix.of_apply]
        simp only [Complex.ofReal_inv]
        by_cases hij : (i : ℕ) < (j : ℕ)
        · have hji : ¬ (j : ℕ) < (i : ℕ) := by omega
          simp [hij, hji]
          ring
        · by_cases hji : (j : ℕ) < (i : ℕ)
          · simp [hij, hji]
            ring
          · simp [hij, hji]
      have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
      let i0 : Fin (Fintype.card (Fin n)) := ⟨0, by rw [hcard]; omega⟩
      let ilast : Fin (Fintype.card (Fin n)) :=
        ⟨Fintype.card (Fin n) - 1, by rw [hcard]; omega⟩
      have htn' : |PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n 1 ω - 2| < δ := by
        simpa [Real.dist_eq] using htn
      have hbn' : |PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n n ω - (-2)| < δ := by
        simpa [Real.dist_eq] using hbn
      have htop_eq :
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n 1 ω =
            hW.eigenvalues₀ i0 := by
        simp [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess,
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.jthEigenvalue,
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.descendingEigenvalues,
          hWeq, hcard, hn1, i0]
      have hbot_eq :
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n n ω =
            hW.eigenvalues₀ ilast := by
        simp [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess,
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.jthEigenvalue,
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.descendingEigenvalues,
          hWeq, hcard, hn1, ilast]
      have htop_lt :
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n 1 ω < 2 + δ := by
        have h := (abs_lt.mp htn').2
        linarith
      have hbot_gt :
          -2 - δ < PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n n ω := by
        have h := (abs_lt.mp hbn').1
        linarith
      rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hW] at hx
      rcases hx with ⟨i, rfl⟩
      have hmem_e : (hW.eigenvalues i : ℂ) ∈
          (hermitianNoiseMatrix ε n ω).charpoly.roots := by
        rw [Matrix.IsHermitian.roots_charpoly_eq_eigenvalues hW]
        exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
      rw [Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀ hW] at hmem_e
      rcases Multiset.mem_map.mp hmem_e with ⟨k, hk_mem, hk_val⟩
      have hk_eq : hW.eigenvalues₀ k = hW.eigenvalues i := by
        simpa using congrArg Complex.re hk_val
      have hk_le_last : k ≤ ilast := by
        show (k : ℕ) ≤ ilast.1
        dsimp [ilast]
        have hklt : (k : ℕ) < Fintype.card (Fin n) := k.isLt
        omega
      have hzero_le_k : i0 ≤ k := by
        show (i0 : ℕ) ≤ k.1
        dsimp [i0]
        exact Nat.zero_le k.1
      have hanti := Matrix.IsHermitian.eigenvalues₀_antitone hW
      have hge_bot :
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n n ω ≤
            hW.eigenvalues₀ k := by
        rw [hbot_eq]
        exact hanti hk_le_last
      have hle_top :
          hW.eigenvalues₀ k ≤ PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n 1 ω := by
        rw [htop_eq]
        exact hanti hzero_le_k
      have hlow : -2 - δ ≤ hW.eigenvalues i := by
        rw [← hk_eq]
        linarith
      have hhigh : hW.eigenvalues i ≤ 2 + δ := by
        rw [← hk_eq]
        linarith
      exact abs_le.mpr ⟨by linarith, hhigh⟩
    have hEqU : ∀ n : ℕ,
        PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.complexSignalBasis (u n) (v n) =
          signalSubspaceMatrix (u n) (v n) := by
      intro n
      unfold PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.complexSignalBasis
      unfold signalSubspaceMatrix
      rfl
    have hEqW8 : ∀ n ω,
        PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.hermitianNoiseMatrix ε n ω =
          hermitianNoiseMatrix ε n ω := by
      intro n ω
      unfold PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.hermitianNoiseMatrix
      unfold hermitianNoiseMatrix
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply,
        PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.skewNoiseMatrix,
        skewNoiseMatrix]
      rw [div_eq_mul_inv]
      simp only [smul_eq_mul]
      ring
    have hA_unit_ae : ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, ∀ a ∈ K,
        IsUnit ((hermitianNoiseMatrix ε n ω - (a : ℂ) • 1).det) := by
      filter_upwards [h_spec_W_ae] with ω hspec
      filter_upwards [hspec] with n hb
      intro a ha
      have hnotspec : a ∉ spectrum ℝ (hermitianNoiseMatrix ε n ω) := by
        intro hmem
        have hle := hb a hmem
        have hge := hK_abs_ge a ha
        linarith
      have hu : IsUnit
          ((algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) a) - hermitianNoiseMatrix ε n ω) := by
        by_contra hnu
        exact hnotspec hnu
      have hunit : IsUnit (hermitianNoiseMatrix ε n ω - (a : ℂ) • 1) := by
        have hscalar :
            (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) a) = (a : ℂ) • 1 := by
          ext i j
          simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply, Matrix.smul_apply]
        have hneg : hermitianNoiseMatrix ε n ω - (a : ℂ) • 1 =
            -((algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) a) - hermitianNoiseMatrix ε n ω) := by
          rw [hscalar]
          abel
        rw [hneg]
        exact hu.neg
      exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hmat_mul_norm_le : ∀ {m : ℕ}
        (A B : Matrix (Fin m) (Fin m) ℂ),
        ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
      intro m A B
      exact norm_mul_le A B
    have hinv_cont : ∀ (n : ℕ) (ω : Ω),
        (∀ a ∈ K, IsUnit ((hermitianNoiseMatrix ε n ω - (a : ℂ) • 1).det)) →
        ContinuousOn (fun a : ℝ =>
          (hermitianNoiseMatrix ε n ω - (a : ℂ) • 1)⁻¹) K := by
      intro n ω hunit a0 ha0
      have hA_cont : Continuous (fun a : ℝ =>
          hermitianNoiseMatrix ε n ω - (a : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        fun_prop
      have hdet_ne :
          (hermitianNoiseMatrix ε n ω - (a0 : ℂ) • 1).det ≠ 0 :=
        (hunit a0 ha0).ne_zero
      have hRing : ContinuousAt Ring.inverse
          (hermitianNoiseMatrix ε n ω - (a0 : ℂ) • 1).det := by
        simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet_ne
      have hInv : ContinuousAt Inv.inv
          (hermitianNoiseMatrix ε n ω - (a0 : ℂ) • 1) :=
        continuousAt_matrix_inv (hermitianNoiseMatrix ε n ω - (a0 : ℂ) • 1) hRing
      have hinv_at : ContinuousAt (fun a : ℝ =>
          (hermitianNoiseMatrix ε n ω - (a : ℂ) • 1)⁻¹) a0 :=
        ContinuousAt.comp
          (f := fun a : ℝ => hermitianNoiseMatrix ε n ω - (a : ℂ) • 1)
          (x := a0) hInv hA_cont.continuousAt
      exact hinv_at.continuousWithinAt
    have hM_cont : ∀ (n : ℕ) (ω : Ω),
        (∀ a ∈ K, IsUnit ((hermitianNoiseMatrix ε n ω - (a : ℂ) • 1).det)) →
        ContinuousOn (fun a : ℝ =>
          PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
            u v ε n ω (a : ℂ)) K := by
      intro n ω hunit
      let U := signalSubspaceMatrix (u n) (v n)
      have hcomp_eq : (fun a : ℝ =>
          PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
            u v ε n ω (a : ℂ)) =
          fun a : ℝ => U.conjTranspose *
            (hermitianNoiseMatrix ε n ω - (a : ℂ) • 1)⁻¹ * U := by
        funext a
        unfold PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
        rw [hEqU n, hEqW8 n ω]
      rw [hcomp_eq]
      intro a0 ha0
      have hinva := hinv_cont n ω hunit a0 ha0
      have hT_cont : Continuous (fun B : Matrix (Fin n) (Fin n) ℂ =>
          U.conjTranspose * B * U) :=
        Continuous.matrix_mul
          (Continuous.matrix_mul continuous_const continuous_id)
          continuous_const
      have hcomp_at : ContinuousWithinAt (fun a : ℝ =>
          U.conjTranspose *
            (hermitianNoiseMatrix ε n ω - (a : ℂ) • 1)⁻¹ * U) K a0 :=
        hT_cont.continuousAt.comp_continuousWithinAt hinva
      exact hcomp_at
    have hg_cont : ∀ (n : ℕ) (ω : Ω),
        (∀ a ∈ K, IsUnit ((hermitianNoiseMatrix ε n ω - (a : ℂ) • 1).det)) →
        ContinuousOn (fun a : ℝ =>
          ‖PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
              u v ε n ω (a : ℂ) - semicircleStieltjes (a : ℂ) • 1‖) K := by
      intro n ω hunit
      have hsub : ContinuousOn (fun a : ℝ =>
          PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
              u v ε n ω (a : ℂ) -
            semicircleStieltjes (a : ℂ) • (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)) K :=
        (hM_cont n ω hunit).sub (hcont_m.smul continuousOn_const)
      exact continuous_norm.comp_continuousOn hsub
    let eK : K ≃ Kc := Equiv.ofBijective
      (fun a : K => (⟨(a.1 : ℂ), ⟨a.1, a.2, rfl⟩⟩ : Kc))
      ⟨by
        intro a b hab
        apply Subtype.ext
        exact Complex.ofReal_injective (congrArg Subtype.val hab),
       by
        intro z
        rcases z.2 with ⟨a, ha, hz⟩
        refine ⟨⟨a, ha⟩, ?_⟩
        apply Subtype.ext
        exact hz⟩
    have hsup_to_sSup : ∀ (ω : Ω) (n : ℕ),
        (⨆ z : Kc,
          ‖PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
              u v ε n ω z.1 - semicircleStieltjes z.1 • 1‖) =
          sSup ((fun a : ℝ =>
            ‖PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
                u v ε n ω (a : ℂ) - semicircleStieltjes (a : ℂ) • 1‖) '' K) := by
      intro ω n
      let F : ℂ → ℝ := fun z =>
        ‖PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
            u v ε n ω z - semicircleStieltjes z • 1‖
      let g : ℝ → ℝ := fun a => F (a : ℂ)
      have h1 : (⨆ z : Kc, F z.1) = ⨆ a : K, g a.1 :=
        (Equiv.iSup_congr eK (fun a : K => by rfl)).symm
      have h2 : (⨆ a : K, g a.1) = sSup (g '' K) := by
        change sSup (Set.range (fun a : K => g a.1)) = sSup (g '' K)
        congr 1
        ext y
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨a.1, a.2, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨⟨a, ha⟩, rfl⟩
      exact h1.trans h2
    have hg_sup_ae : ∀ᵐ ω ∂μ, ∀ eps > 0, ∀ᶠ n in Filter.atTop,
        ∀ a ∈ K,
          ‖PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
              u v ε n ω (a : ℂ) - semicircleStieltjes (a : ℂ) • 1‖ < eps := by
      filter_upwards [hA_unit_ae, hA9] with ω hunitEv hA9ω
      intro eps heps
      have hresTend := hA9ω.1
      have hsup_ev : ∀ᶠ n : ℕ in Filter.atTop,
          (⨆ z : Kc,
            ‖PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
                u v ε n ω z.1 - semicircleStieltjes z.1 • 1‖) < eps := by
        filter_upwards [hresTend.eventually (Metric.ball_mem_nhds (0 : ℝ) heps)] with n hn
        have hn' : |(⨆ z : Kc,
            ‖PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
                u v ε n ω z.1 - semicircleStieltjes z.1 • 1‖)| < eps := by
          simpa [Metric.mem_ball, Real.dist_eq] using hn
        exact (abs_lt.mp hn').2
      filter_upwards [hsup_ev, hunitEv] with n hsupn hnunit
      have hcontn := hg_cont n ω hnunit
      have hs := hK_compact.sSup_lt_iff_of_continuous hK_nonempty hcontn eps
      apply hs.mp
      rwa [← hsup_to_sSup ω n]
    have hm_norm_cont : ContinuousOn (fun a : ℝ =>
        ‖semicircleStieltjes (a : ℂ)‖) K :=
      continuous_norm.comp_continuousOn hcont_m
    obtain ⟨am, hamK, hmmax⟩ :=
      hK_compact.exists_isMaxOn hK_nonempty hm_norm_cont
    let Mm : ℝ := ‖semicircleStieltjes (am : ℂ)‖
    have hMm_nonneg : 0 ≤ Mm := norm_nonneg _
    have hm_le_Mm : ∀ a ∈ K, ‖semicircleStieltjes (a : ℂ)‖ ≤ Mm := by
      intro a ha
      exact hmmax ha
    let DC : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
      D.map (fun x : ℝ => (x : ℂ))
    let R : ℝ := 1 + ‖DC‖ * (1 + Mm)
    have hR_nonneg : 0 ≤ R := by
      dsimp [R]
      have h1 : 0 ≤ ‖DC‖ * (1 + Mm) :=
        mul_nonneg (norm_nonneg DC) (by linarith)
      linarith
    have hball_compact :
        IsCompact (Metric.closedBall (0 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) R) := by
      by_cases hN : 2 * r = 0
      · haveI : IsEmpty (Fin (2 * r)) := by
          rw [hN]
          infer_instance
        haveI : Finite (Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) := inferInstance
        exact (Set.toFinite _).isCompact
      · haveI : NeZero (2 * r) := ⟨hN⟩
        let E := EuclideanSpace ℂ (Fin (2 * r))
        let L := E →L[ℂ] E
        let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (2 * r))
        have hTnorm : ∀ A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ, ‖T A‖ = ‖A‖ := by
          intro A
          rw [Matrix.l2_opNorm_def]
          congr 1
        have hTinv_norm : ∀ B : L, ‖T.symm B‖ = ‖B‖ := by
          intro B
          simpa using (hTnorm (T.symm B)).symm
        have hT_cont : Continuous T := by
          rw [Metric.continuous_iff]
          intro x eps heps
          refine ⟨eps, heps, ?_⟩
          intro y hy
          have hsub : T y - T x = T (y - x) := (map_sub T y x).symm
          have hdist : dist (T y) (T x) = dist y x := by
            rw [dist_eq_norm, dist_eq_norm, hsub, hTnorm]
          simpa [hdist] using hy
        have hTinv_cont : Continuous T.symm := by
          rw [Metric.continuous_iff]
          intro x eps heps
          refine ⟨eps, heps, ?_⟩
          intro y hy
          have hsub : T.symm y - T.symm x = T.symm (y - x) :=
            (map_sub T.symm y x).symm
          have hdist : dist (T.symm y) (T.symm x) = dist y x := by
            rw [dist_eq_norm, dist_eq_norm, hsub, hTinv_norm]
          simpa [hdist] using hy
        haveI : ProperSpace L := FiniteDimensional.proper ℂ L
        have hLball_compact : IsCompact (Metric.closedBall (0 : L) R) :=
          ProperSpace.isCompact_closedBall 0 R
        have hTball_image :
            T.symm '' (Metric.closedBall (0 : L) R) =
              Metric.closedBall (0 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) R := by
          ext A
          constructor
          · rintro ⟨B, hB, rfl⟩
            rw [Metric.mem_closedBall] at hB ⊢
            simpa [dist_eq_norm, hTinv_norm] using hB
          · intro hA
            refine ⟨T A, ?_, by simp⟩
            rw [Metric.mem_closedBall] at hA ⊢
            simpa [dist_eq_norm, hTnorm] using hA
        rw [← hTball_image]
        exact hLball_compact.image hTinv_cont
    have hdet_cont : Continuous (fun X : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ => X.det) :=
      Continuous.matrix_det continuous_id
    have hdet_uc :=
      hball_compact.uniformContinuousOn_of_continuous hdet_cont.continuousOn
    obtain ⟨rdet, hrdet_pos, hrdet⟩ :=
      (Metric.uniformContinuousOn_iff.mp hdet_uc) (η / 2) (half_pos hη_pos)
    let epsM : ℝ := rdet / (2 * (‖DC‖ + 1))
    have hden_pos : 0 < 2 * (‖DC‖ + 1) := by
      have := norm_nonneg DC
      linarith
    have hepsM_pos : 0 < epsM := div_pos hrdet_pos hden_pos
    have hDCeps_lt : ‖DC‖ * epsM < rdet := by
      have hEq : ‖DC‖ * epsM = (‖DC‖ * rdet) / (2 * (‖DC‖ + 1)) := by
        dsimp [epsM]
        ring
      rw [hEq, div_lt_iff₀ hden_pos]
      have hposdiff : 0 < rdet * (‖DC‖ + 2) :=
        mul_pos hrdet_pos (by linarith [norm_nonneg DC])
      nlinarith [norm_nonneg DC, hrdet_pos, hposdiff]
    have hmatrix_smul_norm : ∀ (c : ℂ)
        (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ),
        ‖c • A‖ ≤ ‖c‖ * ‖A‖ := by
      intro c A
      rw [Matrix.l2_opNorm_def]
      have hmap :
          (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (c • A) =
            c • ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) := by
        simp
      rw [hmap, norm_smul]
      rw [← Matrix.l2_opNorm_def A]
    have hmatrix_one_norm_le :
        ‖(1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      change ‖(Matrix.toEuclideanLin (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)) v‖ ≤
        1 * ‖v‖
      rw [Matrix.toEuclideanLin_apply]
      simp
    have hdet_bound_ae : ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, ∀ a ∈ K,
        ‖Matrix.det ((1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) +
            DC * PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
              u v ε n ω (a : ℂ)) -
          limitingDeterminant D a‖ < η / 2 := by
      filter_upwards [hg_sup_ae] with ω hconv
      have hcloseM : ∀ᶠ n : ℕ in Filter.atTop, ∀ a ∈ K,
          ‖PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
              u v ε n ω (a : ℂ) - semicircleStieltjes (a : ℂ) • 1‖ < epsM :=
        hconv epsM hepsM_pos
      have hclose1 : ∀ᶠ n : ℕ in Filter.atTop, ∀ a ∈ K,
          ‖PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
              u v ε n ω (a : ℂ) - semicircleStieltjes (a : ℂ) • 1‖ < 1 :=
        hconv 1 zero_lt_one
      filter_upwards [hcloseM, hclose1] with n hMclose hMone
      intro a ha
      let M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
        PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
          u v ε n ω (a : ℂ)
      let C : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
        semicircleStieltjes (a : ℂ) • 1
      let B : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ := 1 + DC * M
      let Blim : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
        1 + semicircleStieltjes (a : ℂ) • DC
      have hC_norm : ‖C‖ ≤ ‖semicircleStieltjes (a : ℂ)‖ := by
        dsimp [C]
        calc
          ‖semicircleStieltjes (a : ℂ) • (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)‖ ≤
              ‖semicircleStieltjes (a : ℂ)‖ *
                ‖(1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)‖ :=
            hmatrix_smul_norm _ _
          _ ≤ ‖semicircleStieltjes (a : ℂ)‖ * 1 :=
            mul_le_mul_of_nonneg_left hmatrix_one_norm_le (norm_nonneg _)
          _ = ‖semicircleStieltjes (a : ℂ)‖ := mul_one _
      have hM_bound : ‖M‖ ≤ 1 + Mm := by
        have hsum := norm_add_le (M - C) C
        have heq : (M - C) + C = M := sub_add_cancel M C
        rw [heq] at hsum
        have h1' : ‖M - C‖ ≤ 1 := le_of_lt (hMone a ha)
        have hC' : ‖C‖ ≤ Mm := hC_norm.trans (hm_le_Mm a ha)
        linarith
      have hB_norm : ‖B‖ ≤ R := by
        have hprod_bound : ‖DC * M‖ ≤ ‖DC‖ * (1 + Mm) :=
          (norm_mul_le DC M).trans
            (mul_le_mul_of_nonneg_left hM_bound (norm_nonneg DC))
        have hadd := norm_add_le (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (DC * M)
        dsimp [B, R]
        linarith [hmatrix_one_norm_le]
      have hBlim_norm : ‖Blim‖ ≤ R := by
        have hprod_bound : ‖semicircleStieltjes (a : ℂ) • DC‖ ≤ Mm * ‖DC‖ :=
          (hmatrix_smul_norm _ DC).trans
            (mul_le_mul_of_nonneg_right (hm_le_Mm a ha) (norm_nonneg DC))
        have hadd := norm_add_le (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)
          (semicircleStieltjes (a : ℂ) • DC)
        dsimp [Blim, R]
        nlinarith [norm_nonneg DC, hMm_nonneg, hmatrix_one_norm_le]
      have hB_mem : B ∈ Metric.closedBall
          (0 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) R := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
        exact hB_norm
      have hBlim_mem : Blim ∈ Metric.closedBall
          (0 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) R := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
        exact hBlim_norm
      have hdiff_norm : dist B Blim < rdet := by
        rw [dist_eq_norm]
        have hEq : B - Blim = DC * (M - C) := by
          dsimp [B, Blim, C]
          rw [Matrix.mul_sub]
          simp only [Matrix.mul_smul, Matrix.mul_one]
          abel
        rw [hEq]
        have hprod := norm_mul_le DC (M - C)
        have hclose_le : ‖M - C‖ ≤ epsM := le_of_lt (hMclose a ha)
        have hmul_le : ‖DC‖ * ‖M - C‖ ≤ ‖DC‖ * epsM :=
          mul_le_mul_of_nonneg_left hclose_le (norm_nonneg DC)
        exact (hprod.trans hmul_le).trans_lt hDCeps_lt
      have hdist_det : dist B.det Blim.det < η / 2 :=
        hrdet B hB_mem Blim hBlim_mem hdiff_norm
      have hdet_dist : ‖B.det - Blim.det‖ < η / 2 := by
        simpa [dist_eq_norm] using hdist_det
      simpa [B, Blim, M, limitingDeterminant, DC] using hdet_dist
    filter_upwards [hA_unit_ae, hdet_bound_ae] with ω hAunit hdetbound
    filter_upwards [hAunit, hdetbound] with n hA_n hdet_n
    intro a ha
    let W : Matrix (Fin n) (Fin n) ℂ := hermitianNoiseMatrix ε n ω
    let U : Matrix (Fin n) (Fin (2 * r)) ℂ := signalSubspaceMatrix (u n) (v n)
    let A : Matrix (Fin n) (Fin n) ℂ := W - (a : ℂ) • 1
    have hAdetUnit : IsUnit A.det := hA_n a ha
    have hsecond_ne :
        Matrix.det ((1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) +
          DC * PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
            u v ε n ω (a : ℂ)) ≠ 0 := by
      intro hzero
      have hdist := hdet_n a ha
      rw [hzero, zero_sub, norm_neg] at hdist
      have hle := hη_le a ha
      linarith [hη_pos]
    have hM_eq :
        PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
            u v ε n ω (a : ℂ) =
          U.conjTranspose * A⁻¹ * U := by
      dsimp [A, U, W]
      unfold PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
      rw [hEqU n, hEqW8 n ω]
      rfl
    have hHsub_eq :
        perturbedHermitianMatrix ε u v D n ω - (a : ℂ) • 1 =
          A + U * (DC * U.conjTranspose) := by
      dsimp [A, U, W, DC, perturbedHermitianMatrix]
      rw [Matrix.mul_assoc]
      abel
    have hV_eq :
        (DC * U.conjTranspose) * A⁻¹ * U =
          DC * PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
            u v ε n ω (a : ℂ) := by
      rw [hM_eq]
      simp [Matrix.mul_assoc]
    have hdet_formula :
        (perturbedHermitianMatrix ε u v D n ω - (a : ℂ) • 1).det =
          A.det * Matrix.det ((1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) +
            DC * PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
              u v ε n ω (a : ℂ)) := by
      rw [hHsub_eq]
      have hlem := Matrix.det_add_mul (A := A) U (DC * U.conjTranspose) hAdetUnit
      rw [hlem, hV_eq]
    have hAdet_ne : A.det ≠ 0 := hAdetUnit.ne_zero
    have hHdet_ne :
        (perturbedHermitianMatrix ε u v D n ω - (a : ℂ) • 1).det ≠ 0 := by
      rw [hdet_formula]
      exact mul_ne_zero hAdet_ne hsecond_ne
    have hH_unit :
        IsUnit (perturbedHermitianMatrix ε u v D n ω - (a : ℂ) • 1) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hHdet_ne)
    have hscalar :
        (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) a) = (a : ℂ) • 1 := by
      ext i j
      simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply, Matrix.smul_apply]
    intro hmem
    apply hmem
    change IsUnit ((algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) a) -
      perturbedHermitianMatrix ε u v D n ω)
    have hneg :
        (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) a) -
            perturbedHermitianMatrix ε u v D n ω =
          -(perturbedHermitianMatrix ε u v D n ω - (a : ℂ) • 1) := by
      rw [hscalar]
      abel
    rw [hneg]
    exact hH_unit.neg
  /- @proof-region region.root.aa9cd5fdda70 end -/

end Statlib.Imported

