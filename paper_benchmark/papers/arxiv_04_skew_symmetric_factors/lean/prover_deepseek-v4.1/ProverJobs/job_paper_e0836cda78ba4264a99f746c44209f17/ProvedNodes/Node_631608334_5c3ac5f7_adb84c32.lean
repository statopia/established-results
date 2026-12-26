import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_1765443257_f4858c48_2a581ef9
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_440735062_90cd275f_df176b39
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
theorem circle_uniform_resolvent_fluctuation_5c3ac5f7 : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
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
    (v w : (n : ℕ) → Fin n → ℂ)
    (hv : ∀ n : ℕ, 1 ≤ n → ∑ i : Fin n, ‖v n i‖ ^ 2 = (1 : ℝ))
    (hw : ∀ n : ℕ, 1 ≤ n → ∑ i : Fin n, ‖w n i‖ ^ 2 = (1 : ℝ)),
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun n : ℕ =>
          ⨆ z : {z : ℂ // ‖z‖ = (6 : ℝ)},
            ENNReal.ofReal
              ‖conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
                - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)‖)
        atTop (𝓝 (0 : ENNReal)) := by
  /- @proof-region region.target-node.session.2f4f467d164f4911 begin -/
  intro Ω _ μ _ ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second v w hv hw
  have hW_eq : ∀ (n : ℕ) (ω : Ω),
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix ε n ω
        = WComplex ε n ω := by
    intro n ω
    ext i j
    simp [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix,
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.skewNoiseMatrix,
      WComplex, skewNoiseMatrix, Matrix.map_apply, mul_assoc, mul_comm, mul_left_comm]
  let ν : Measure ℝ := Measure.map (upperTriX ε upperTriIndex01) μ
  haveI hν_prob : IsProbabilityMeasure ν := by
    constructor
    dsimp [ν]
    rw [MeasureTheory.Measure.map_apply (hε_meas upperTriIndex01) MeasurableSet.univ]
    simp
  have hν_mean : ∫ x : ℝ, x ∂ν = 0 := by
    dsimp [ν]
    rw [MeasureTheory.integral_map (f := fun x : ℝ => x)
      (hε_meas upperTriIndex01).aemeasurable
      (by exact aestronglyMeasurable_id)]
    exact hε_mean upperTriIndex01
  have hν_second : ∫ x : ℝ, x ^ 2 ∂ν = 1 := by
    dsimp [ν]
    rw [MeasureTheory.integral_map (f := fun x : ℝ => x ^ 2)
      (hε_meas upperTriIndex01).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) (Measure.map (upperTriX ε upperTriIndex01) μ))]
    exact hε_second upperTriIndex01
  have hν_moments : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν := by
    intro k
    by_cases hk : k = 0
    · subst k
      simp only [pow_zero]
      exact MeasureTheory.integrable_const (μ := ν) 1
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hIp : Integrable (fun ω => |upperTriX ε upperTriIndex01 ω| ^ k) μ := by
        have h' := (hε_memLp upperTriIndex01 k hk1).integrable_norm_pow hk
        simpa [Real.norm_eq_abs] using h'
      dsimp [ν]
      rw [MeasureTheory.integrable_map_measure]
      · exact hIp
      · exact ((continuous_abs.pow k).measurable).aestronglyMeasurable
      · exact (hε_meas upperTriIndex01).aemeasurable
  have hν_map : ∀ p : UpperTriIndex,
      Measure.map (upperTriX ε p) μ = ν := by
    intro p
    exact (hε_ident p).map_eq
  have hExt :=
    PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.paper_50cb5d4118fe442f8b084f6b51bd5c0b
      (Ω := Ω) (μ := μ) (ν := ν) hν_mean hν_second hν_moments
      ε hε_meas hε_indep hν_map
  have hTopAe : ∀ᵐ ω ∂μ,
      Tendsto
        (fun n : ℕ =>
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
            ε n 1 ω)
        atTop (𝓝 (2 : ℝ)) := hExt.2.1
  have hBotAe : ∀ᵐ ω ∂μ,
      Tendsto
        (fun n : ℕ =>
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
            ε n n ω)
        atTop (𝓝 (-2 : ℝ)) := hExt.2.2.1
  have hTopBoundAe : ∀ᵐ ω ∂μ,
      ∀ᶠ n in atTop,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
          ε n 1 ω < (3 : ℝ) :=
    hTopAe.mono fun _ hω =>
      hω.eventually (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3))
  have hBotBoundAe : ∀ᵐ ω ∂μ,
      ∀ᶠ n in atTop,
        (-3 : ℝ) <
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
            ε n n ω :=
    hBotAe.mono fun _ hω =>
      hω.eventually (Ioi_mem_nhds (by norm_num : (-3 : ℝ) < -2))
  have hEigenBoundsAe : ∀ᵐ ω ∂μ,
      ∀ᶠ n in atTop, ∀ i : Fin (Fintype.card (Fin n)),
        (-3 : ℝ) <
          (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix_isHermitian
            ε n ω).eigenvalues₀ i ∧
        (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix_isHermitian
            ε n ω).eigenvalues₀ i < (3 : ℝ) := by
    filter_upwards [hTopBoundAe, hBotBoundAe] with ω hωtop hωbot
    rw [Filter.eventually_atTop] at hωtop hωbot ⊢
    obtain ⟨N₁, hN₁⟩ := hωtop
    obtain ⟨N₂, hN₂⟩ := hωbot
    refine ⟨max (max N₁ N₂) 1, ?_⟩
    intro n hn i
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have htop := hN₁ n hnN₁
    have hbot := hN₂ n hnN₂
    let hherm : (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix ε n ω).IsHermitian :=
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix_isHermitian ε n ω
    let i0 : Fin (Fintype.card (Fin n)) := ⟨0, by simp [Fintype.card_fin]; omega⟩
    let ilast : Fin (Fintype.card (Fin n)) :=
      ⟨n - 1, by simp [Fintype.card_fin]; omega⟩
    have htop' : hherm.eigenvalues₀ i0 < (3 : ℝ) := by
      simpa [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.jthEigenvalue,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.descendingEigenvalues,
        i0, hn1] using htop
    have hbot' : (-3 : ℝ) < hherm.eigenvalues₀ ilast := by
      simpa [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.jthEigenvalue,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.descendingEigenvalues,
        ilast, hn1] using hbot
    have hanti : Antitone hherm.eigenvalues₀ := hherm.eigenvalues₀_antitone
    have hi0 : i0 ≤ i := by
      exact Fin.mk_le_mk.mpr (Nat.zero_le i.val)
    have hiLast : i ≤ ilast := by
      apply Fin.mk_le_mk.mpr
      have hi := i.isLt
      simp [Fintype.card_fin] at hi
      simp [ilast]
      omega
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le hbot' (hanti hiLast)
    · exact lt_of_le_of_lt (hanti hi0) htop'
  have hLipAe : ∀ᵐ ω ∂μ,
      ∀ᶠ n in atTop, ∀ z z' : ℂ, ‖z‖ = (6 : ℝ) → ‖z'‖ = (6 : ℝ) →
        ‖(conjInner (w n) ((resolventMatrix ε z n ω).mulVec (v n))
              - normalizedResolventTrace ε z n ω * conjInner (w n) (v n))
            - (conjInner (w n) ((resolventMatrix ε z' n ω).mulVec (v n))
              - normalizedResolventTrace ε z' n ω * conjInner (w n) (v n))‖
          ≤ (2 / 9 : ℝ) * ‖z - z'‖ := by
    filter_upwards [hEigenBoundsAe] with ω hEig
    rw [Filter.eventually_atTop] at hEig ⊢
    obtain ⟨N, hN⟩ := hEig
    refine ⟨max N 1, ?_⟩
    intro n hn z z' hz hz'
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hEigN := hN n hnN
    let hherm : (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix ε n ω).IsHermitian :=
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix_isHermitian ε n ω
    have hWherm : (WComplex ε n ω).IsHermitian := by
      rw [← hW_eq n ω]
      exact hherm
    have hEigDet : ∀ lam : ℝ,
        (WComplex ε n ω - (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 →
          (-3 : ℝ) < lam ∧ lam < (3 : ℝ) := by
      intro lam hdet
      have hscalar : Matrix.scalar (Fin n) (lam : ℂ) - WComplex ε n ω
          = -(WComplex ε n ω - (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.scalar, Matrix.smul_apply, Matrix.one_apply, hij]
      have heval : Polynomial.eval (lam : ℂ) (WComplex ε n ω).charpoly = 0 := by
        rw [Matrix.eval_charpoly, hscalar, Matrix.det_neg, hdet, mul_zero]
      have hpoly : (WComplex ε n ω).charpoly ≠ 0 :=
        (Matrix.charpoly_monic (WComplex ε n ω)).ne_zero
      have hmem : (lam : ℂ) ∈ (WComplex ε n ω).charpoly.roots := by
        rw [Polynomial.mem_roots hpoly]
        exact heval
      rw [hWherm.roots_charpoly_eq_eigenvalues₀] at hmem
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hmem
      obtain ⟨i, hival⟩ := hmem
      have hlam : hWherm.eigenvalues₀ i = lam := by
        have hival' : (hWherm.eigenvalues₀ i : ℂ) = (lam : ℂ) := by simpa using hival
        exact_mod_cast hival'
      have hcongr : hherm.eigenvalues₀ i = hWherm.eigenvalues₀ i := by
        exact Matrix.IsHermitian.eigenvalues₀.congr_simp (hW_eq n ω) hherm i i rfl
      rcases hEigN i with ⟨hlo, hhi⟩
      rw [hcongr, hlam] at hlo hhi
      exact ⟨hlo, hhi⟩
    have hLip :=
      (hermitian_resolvent_circle_fluctuation_lipschitz_f4858c48
        n hn1 (WComplex ε n ω) hWherm hEigDet (v n) (w n)
        (hv n hn1) (hw n hn1) z z' hz hz').2.2
    simpa [resolventMatrix, normalizedResolventTrace] using hLip
  let Γ : Type := {z : ℂ // ‖z‖ = (6 : ℝ)}
  haveI : CompactSpace Γ := by
    have hset : {z : ℂ | ‖z‖ = (6 : ℝ)} = Metric.sphere (0 : ℂ) (6 : ℝ) := by
      ext z
      simp [Metric.sphere, dist_eq_norm]
    change CompactSpace {z : ℂ // z ∈ ({z : ℂ | ‖z‖ = (6 : ℝ)} : Set ℂ)}
    rw [hset]
    infer_instance
  haveI : Nonempty Γ := ⟨⟨(6 : ℂ), by simp⟩⟩
  obtain ⟨D, hDcount, hDdense⟩ :=
    TopologicalSpace.SeparableSpace.exists_countable_dense (α := Γ)
  haveI : Countable D := hDcount.to_subtype
  have hPointAe : ∀ z : Γ, ∀ᵐ ω ∂μ,
      Tendsto
        (fun n : ℕ =>
          conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
            - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n))
        atTop (𝓝 (0 : ℂ)) := by
    intro z
    have hx : ¬ (z.1.im = 0 ∧ (-2 : ℝ) ≤ z.1.re ∧ z.1.re ≤ 2) := by
      rintro ⟨him, hlo, hhi⟩
      have hzre : z.1 = (z.1.re : ℂ) := by
        apply Complex.ext <;> simp [him]
      have hnorm : ‖z.1‖ = |z.1.re| := by
        rw [hzre]
        exact Complex.norm_real _
      rw [z.2] at hnorm
      have habs : |z.1.re| ≤ 2 := abs_le.mpr ⟨hlo, hhi⟩
      linarith
    have hx_bound : ‖z.1‖ ≤ (8 : ℝ) := by
      rw [z.2]
      norm_num
    exact local_pointwise_resolvent_fluctuation_90cd275f
      ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second
      z.1 hx hx_bound v w hv hw
  have hAllPoints : ∀ᵐ ω ∂μ, ∀ d : D,
      Tendsto
        (fun n : ℕ =>
          conjInner (w n) ((resolventMatrix ε (d : Γ).1 n ω).mulVec (v n))
            - normalizedResolventTrace ε (d : Γ).1 n ω * conjInner (w n) (v n))
        atTop (𝓝 (0 : ℂ)) := by
    rw [MeasureTheory.ae_all_iff]
    intro d
    exact hPointAe d.1
  filter_upwards [hAllPoints, hLipAe] with ω hconv hlip
  rw [ENNReal.tendsto_nhds (by simp : (0 : ENNReal) ≠ ⊤)]
  intro εE hεE
  by_cases htop : εE = ⊤
  · exact Filter.Eventually.of_forall (fun _ => by simp [htop])
  have hεEpos : 0 < εE.toReal :=
    ENNReal.toReal_pos (ne_of_gt hεE) htop
  let εT : ℝ := εE.toReal / 2
  have hεT : 0 < εT := half_pos hεEpos
  let ρ : ℝ := εT / 2
  have hρ : 0 < ρ := half_pos hεT
  have hcover : (Set.univ : Set Γ) ⊆ ⋃ d : D, Metric.ball (d : Γ) ρ := by
    intro z _
    rw [Set.mem_iUnion]
    have hzcl : z ∈ closure (D : Set Γ) := by
      rw [hDdense.closure_eq]
      exact Set.mem_univ z
    obtain ⟨d, hdD, hdist⟩ := (Metric.mem_closure_iff.mp hzcl) ρ hρ
    refine ⟨⟨d, hdD⟩, ?_⟩
    exact Metric.mem_ball.mpr hdist
  obtain ⟨t, htcover⟩ :=
    (isCompact_univ (X := Γ)).elim_finite_subcover
      (fun d : D => Metric.ball (d : Γ) ρ)
      (fun _ => Metric.isOpen_ball)
      hcover
  have hCenter : ∀ᶠ n : ℕ in atTop, ∀ d ∈ t,
      ‖conjInner (w n) ((resolventMatrix ε (d : Γ).1 n ω).mulVec (v n))
          - normalizedResolventTrace ε (d : Γ).1 n ω * conjInner (w n) (v n)‖ < ρ := by
    rw [Filter.eventually_all_finset]
    intro d _
    have hd := Metric.tendsto_nhds.mp (hconv d) ρ hρ
    exact hd.mono fun n hn => by
      simpa [dist_zero_right] using hn
  filter_upwards [hCenter, hlip] with n hcenter hlipn
  have hEachLe : ∀ z : Γ,
      ‖conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
          - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)‖
        ≤ (11 / 18 : ℝ) * εT := by
    intro z
    have hzmem : z ∈ (Set.univ : Set Γ) := Set.mem_univ z
    have hzcover := htcover hzmem
    simp only [Set.mem_iUnion, Set.mem_iUnion₂] at hzcover
    obtain ⟨d, hdt, hzball⟩ := hzcover
    have hdist : dist z (d : Γ) < ρ := Metric.mem_ball.mp hzball
    have hdist' : ‖z.1 - (d : Γ).1‖ < ρ := by
      simpa [dist_eq_norm] using hdist
    have hlipzd := hlipn z.1 (d : Γ).1 z.2 (d : Γ).2
    let Fz := conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
        - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)
    let Fd := conjInner (w n) ((resolventMatrix ε (d : Γ).1 n ω).mulVec (v n))
        - normalizedResolventTrace ε (d : Γ).1 n ω * conjInner (w n) (v n)
    have htriangle : ‖Fz‖ ≤ ‖Fz - Fd‖ + ‖Fd‖ := by
      simpa [sub_add_cancel] using norm_add_le (Fz - Fd) Fd
    have hdiff : ‖Fz - Fd‖ < (2 / 9 : ℝ) * ρ := by
      exact lt_of_le_of_lt (by simpa [Fz, Fd] using hlipzd)
        (mul_lt_mul_of_pos_left hdist' (by norm_num))
    have hcenterd : ‖Fd‖ < ρ := by simpa [Fd] using hcenter d hdt
    have hlt :
        ‖conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
            - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)‖
          < (11 / 18 : ℝ) * εT :=
      calc
        ‖conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
            - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)‖
            = ‖Fz‖ := rfl
        _ ≤ ‖Fz - Fd‖ + ‖Fd‖ := htriangle
        _ < (2 / 9 : ℝ) * ρ + ρ := add_lt_add hdiff hcenterd
        _ = (11 / 18 : ℝ) * εT := by dsimp [ρ]; ring
    exact le_of_lt hlt
  have hsup_le : (⨆ z : Γ,
      ENNReal.ofReal
        ‖conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
          - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)‖)
        ≤ ENNReal.ofReal ((11 / 18 : ℝ) * εT) := by
    apply ciSup_le
    intro z
    exact ENNReal.ofReal_le_ofReal (hEachLe z)
  have hC_le : ENNReal.ofReal ((11 / 18 : ℝ) * εT) ≤ εE := by
    have hCT : (11 / 18 : ℝ) * εT ≤ εT := by
      have hεTnonneg : 0 ≤ εT := le_of_lt hεT
      nlinarith
    calc
      ENNReal.ofReal ((11 / 18 : ℝ) * εT) ≤ ENNReal.ofReal εT :=
        ENNReal.ofReal_le_ofReal hCT
      _ ≤ εE := by
        rw [← ENNReal.ofReal_toReal htop]
        apply ENNReal.ofReal_le_ofReal
        dsimp [εT]
        nlinarith [ENNReal.toReal_nonneg (a := εE)]
  have hbound : (⨆ z : Γ,
      ENNReal.ofReal
        ‖conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
          - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)‖) ≤ εE :=
    le_trans hsup_le hC_le
  show (⨆ z : {z : ℂ // ‖z‖ = (6 : ℝ)},
      ENNReal.ofReal
        ‖conjInner (w n) ((resolventMatrix ε z.1 n ω).mulVec (v n))
          - normalizedResolventTrace ε z.1 n ω * conjInner (w n) (v n)‖)
        ∈ Set.Icc (0 - εE) (0 + εE)
  rw [Set.mem_Icc]
  constructor
  · simp
  · simpa only [zero_add] using hbound
  /- @proof-region region.target-node.session.2f4f467d164f4911 end -/

end Statlib.Imported

