import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_631608334_5c3ac5f7_adb84c32
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_776480877_3776e48c_0bf6316d
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ExternalNodes.Node_a5e3aca30a584647934f

namespace PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem exterior_cauchy_resolvent_fluctuation_a544eafc : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_ident : ∀ p : UpperTriIndex,
      ProbabilityTheory.IdentDistrib (upperTriX ε p)
        (upperTriX ε upperTriIndex01) μ μ)
    (hε_memLp : ∀ p : UpperTriIndex, ∀ k : ℕ, 1 ≤ k →
      MeasureTheory.MemLp (upperTriX ε p) (k : ENNReal) μ)
    (hε_mean : ∀ p : UpperTriIndex, ∫ ω, upperTriX ε p ω ∂μ = 0)
    (hε_second : ∀ p : UpperTriIndex, ∫ ω, (upperTriX ε p ω) ^ 2 ∂μ = 1)
    (x : ℂ) (hx : (8 : ℝ) < ‖x‖)
    (v w : (n : ℕ) → Fin n → ℂ)
    (hv : ∀ n : ℕ, 1 ≤ n → ∑ i : Fin n, ‖v n i‖ ^ 2 = (1 : ℝ))
    (hw : ∀ n : ℕ, 1 ≤ n → ∑ i : Fin n, ‖w n i‖ ^ 2 = (1 : ℝ)),
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun n : ℕ =>
          conjInner (w n) ((resolventMatrix ε x n ω).mulVec (v n))
            - normalizedResolventTrace ε x n ω * conjInner (w n) (v n))
        atTop (𝓝 (0 : ℂ)) := by
  /- @proof-region region.target-node.session.98d4d1ee72c557e2 begin -/
  intro Ω _ μ _ ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second
    x hx v w hv hw
  have hcircle :=
    circle_uniform_resolvent_fluctuation_5c3ac5f7 ε hε_meas hε_indep hε_ident
      hε_memLp hε_mean hε_second v w hv hw
  have hx6 : (6 : ℝ) < ‖x‖ := by linarith
  let ν : Measure ℝ := μ.map (upperTriX ε upperTriIndex01)
  haveI hνprob : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (μ.map (upperTriX ε upperTriIndex01))
    exact Measure.isProbabilityMeasure_map (hε_meas upperTriIndex01).aemeasurable
  have hνmean : ∫ t : ℝ, t ∂ν = 0 := by
    change ∫ t : ℝ, t ∂μ.map (upperTriX ε upperTriIndex01) = 0
    rw [MeasureTheory.integral_map (hε_meas upperTriIndex01).aemeasurable
      (by fun_prop)]
    exact hε_mean upperTriIndex01
  have hνsecond : ∫ t : ℝ, t ^ 2 ∂ν = 1 := by
    change ∫ t : ℝ, t ^ 2 ∂μ.map (upperTriX ε upperTriIndex01) = 1
    rw [MeasureTheory.integral_map (hε_meas upperTriIndex01).aemeasurable
      (by fun_prop)]
    exact hε_second upperTriIndex01
  have hν_mom : ∀ k : ℕ, Integrable (fun t : ℝ => |t| ^ k) ν := by
    intro k
    by_cases hk : k = 0
    · subst k
      simpa using (MeasureTheory.integrable_const (1 : ℝ) (μ := ν))
    · have hk1 : 1 ≤ k := by omega
      have hμint : Integrable
          (fun ω => |upperTriX ε upperTriIndex01 ω| ^ k) μ := by
        simpa [Real.norm_eq_abs] using
          (hε_memLp upperTriIndex01 k hk1).integrable_norm_pow hk
      change Integrable (fun t : ℝ => |t| ^ k)
        (μ.map (upperTriX ε upperTriIndex01))
      exact (MeasureTheory.integrable_map_measure
        (f := upperTriX ε upperTriIndex01) (g := fun t : ℝ => |t| ^ k)
        (by fun_prop) (hε_meas upperTriIndex01).aemeasurable).2 hμint
  have hext :=
    PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.paper_50cb5d4118fe442f8b084f6b51bd5c0b
      (Ω := Ω) (μ := μ) ν hνmean hνsecond hν_mom ε hε_meas hε_indep
      (fun p => (hε_ident p).map_eq)
  filter_upwards [hcircle, hext.2.1, hext.2.2.1] with ω hcirc htop hbot
  have hspec : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ ∀ z : ℂ, (6 : ℝ) ≤ ‖z‖ →
        Matrix.det (WComplex ε n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)) ≠ 0 := by
    have htop3 : ∀ᶠ n : ℕ in atTop,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
          ε n 1 ω < (3 : ℝ) :=
      htop.eventually (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3))
    have hbot3 : ∀ᶠ n : ℕ in atTop,
        (-3 : ℝ) <
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
            ε n n ω :=
      hbot.eventually (Ioi_mem_nhds (by norm_num : (-3 : ℝ) < -2))
    filter_upwards [eventually_ge_atTop 1, htop3, hbot3] with n hn htn hbn
    refine ⟨hn, ?_⟩
    intro z hz
    let B : Matrix (Fin n) (Fin n) ℂ :=
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix
        ε n ω
    have hB : B.IsHermitian :=
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix_isHermitian
        ε n ω
    have hWB : WComplex ε n ω = B := by
      ext i j
      simp [WComplex, B, skewNoiseMatrix,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.skewNoiseMatrix,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix,
        Matrix.smul_apply, Matrix.map_apply, mul_assoc, mul_comm]
    rw [hWB]
    let jtop : Fin (Fintype.card (Fin n)) := Fin.cast (by simp) (⟨0, by omega⟩ : Fin n)
    let jbot : Fin (Fintype.card (Fin n)) :=
      Fin.cast (by simp) (⟨n - 1, by omega⟩ : Fin n)
    have htopEig : hB.eigenvalues₀ jtop < 3 := by
      simpa [jtop,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.jthEigenvalue,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.descendingEigenvalues,
        hn] using htn
    have hbotEig : (-3 : ℝ) < hB.eigenvalues₀ jbot := by
      simpa [jbot,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.jthEigenvalue,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.descendingEigenvalues,
        hn] using hbn
    have hEigRange : ∀ j : Fin (Fintype.card (Fin n)),
        (-3 : ℝ) < hB.eigenvalues₀ j ∧ hB.eigenvalues₀ j < 3 := by
      intro j
      have htop_le : jtop ≤ j := by
        simp [jtop, Fin.le_def, Fintype.card_fin]
      have hle_bot : j ≤ jbot := by
        have hjlt : (j : ℕ) < n := by simpa using j.isLt
        have hjbot_val : (jbot : ℕ) = n - 1 := by simp [jbot]
        exact Fin.le_def.mpr (by omega)
      refine ⟨lt_of_lt_of_le hbotEig ?_, lt_of_le_of_lt ?_ htopEig⟩
      · exact hB.eigenvalues₀_antitone hle_bot
      · exact hB.eigenvalues₀_antitone htop_le
    have hEvRange : ∀ i : Fin n, |hB.eigenvalues i| < 3 := by
      intro i
      let jj : Fin (Fintype.card (Fin n)) :=
        (Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin n))) (β := Fin n)
          (by simp)).symm i
      have hi := hEigRange jj
      simpa [Matrix.IsHermitian.eigenvalues, jj, abs_lt] using hi
    have hden : ∀ i : Fin n, (hB.eigenvalues i : ℂ) - z ≠ 0 := by
      intro i hzero
      have hzi : z = (hB.eigenvalues i : ℂ) := (sub_eq_zero.mp hzero).symm
      have hnorm := congrArg norm hzi
      simp at hnorm
      have hi := hEvRange i
      linarith
    have hprod : (∏ i : Fin n, ((hB.eigenvalues i : ℂ) - z)) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hden i)
    let U : Matrix (Fin n) (Fin n) ℂ := hB.eigenvectorUnitary
    have hUU : star U * U = 1 := by
      simpa [U] using Matrix.UnitaryGroup.star_mul_self hB.eigenvectorUnitary
    have hconj : star U * B * U =
        Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
      simpa [U, Unitary.conjStarAlgAut_apply] using
        hB.conjStarAlgAut_star_eigenvectorUnitary
    have hmat : star U * (B - z • (1 : Matrix (Fin n) (Fin n) ℂ)) * U =
        Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ) - z) := by
      calc
        star U * (B - z • (1 : Matrix (Fin n) (Fin n) ℂ)) * U
            = star U * B * U - z • (star U * U) := by
                simp [Matrix.mul_assoc, mul_sub, sub_mul]
        _ = star U * B * U - z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
                rw [hUU]
        _ = Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ) - z) := by
                rw [hconj]
                ext i j
                by_cases hij : i = j
                · subst j
                  simp [Matrix.diagonal]
                · simp [Matrix.diagonal, hij]
    have hdetEq := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdetEq
    have hne : ((star U).det * (B - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det) *
        U.det ≠ 0 := by
      rw [hdetEq]
      exact hprod
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖conjInner (w n) ((resolventMatrix ε x n ω).mulVec (v n))
          - normalizedResolventTrace ε x n ω * conjInner (w n) (v n)‖ ≤
        (3 : ℝ) *
          ⨆ z : {z : ℂ // ‖z‖ = (6 : ℝ)},
            ‖conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
              - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)‖ := by
    filter_upwards [hspec] with n hsn
    obtain ⟨hn, hdet⟩ := hsn
    simpa [resolventMatrix, normalizedResolventTrace] using
      exterior_resolvent_cauchy_bound_3776e48c n hn (WComplex ε n ω) (v n) (w n)
        x hx hdet
  let E : ℕ → ENNReal := fun n =>
    ⨆ z : {z : ℂ // ‖z‖ = (6 : ℝ)},
      ENNReal.ofReal
        ‖conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
          - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)‖
  have hE_tend : Tendsto E atTop (𝓝 0) := by
    simpa [E] using hcirc
  have hE_lt : ∀ᶠ n : ℕ in atTop, E n < (1 : ENNReal) :=
    hE_tend.eventually (Iio_mem_nhds (by simp : (0 : ENNReal) < 1))
  have hsup_le : ∀ᶠ n : ℕ in atTop,
      (⨆ z : {z : ℂ // ‖z‖ = (6 : ℝ)},
          ‖conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
            - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)‖) ≤
        (E n).toReal := by
    filter_upwards [hE_lt] with n hn
    have hne : E n ≠ ⊤ := ne_top_of_lt (lt_trans hn ENNReal.one_lt_top)
    haveI : Nonempty {z : ℂ // ‖z‖ = (6 : ℝ)} :=
      ⟨⟨(6 : ℂ), by norm_num⟩⟩
    apply ciSup_le
    intro z
    have hle : ENNReal.ofReal
        ‖conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
          - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)‖ ≤ E n :=
      le_iSup
        (fun z : {z : ℂ // ‖z‖ = (6 : ℝ)} =>
          ENNReal.ofReal
            ‖conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
              - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)‖) z
    simpa using ENNReal.toReal_mono hne hle
  have hscaled : Tendsto (fun n : ℕ => (3 : ℝ) * (E n).toReal) atTop (𝓝 0) := by
    have hE_toReal : Tendsto (fun n : ℕ => (E n).toReal) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal (a := (0 : ENNReal)) (by simp)).comp hE_tend
    simpa using hE_toReal.const_mul (3 : ℝ)
  have hscaled_bound : ∀ᶠ n : ℕ in atTop,
      ‖conjInner (w n) ((resolventMatrix ε x n ω).mulVec (v n))
          - normalizedResolventTrace ε x n ω * conjInner (w n) (v n)‖ ≤
        (3 : ℝ) * (E n).toReal := by
    filter_upwards [hbound, hsup_le] with n hb hs
    calc
      ‖conjInner (w n) ((resolventMatrix ε x n ω).mulVec (v n))
          - normalizedResolventTrace ε x n ω * conjInner (w n) (v n)‖
          ≤ (3 : ℝ) *
              ⨆ z : {z : ℂ // ‖z‖ = (6 : ℝ)},
                ‖conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
                  - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)‖ := hb
      _ ≤ (3 : ℝ) * (E n).toReal :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
  have hnorm : Tendsto
      (fun n : ℕ =>
        ‖conjInner (w n) ((resolventMatrix ε x n ω).mulVec (v n))
          - normalizedResolventTrace ε x n ω * conjInner (w n) (v n)‖)
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) hscaled_bound hscaled
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa using hnorm
  /- @proof-region region.target-node.session.98d4d1ee72c557e2 end -/

end Statlib.Imported

