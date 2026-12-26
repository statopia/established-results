import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_1294241438_2ea7a41b_3cf4d595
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
theorem local_pointwise_resolvent_fluctuation_90cd275f : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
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
    (x : ℂ)
    (hx_away : ¬ (x.im = 0 ∧ (-2 : ℝ) ≤ x.re ∧ x.re ≤ 2))
    (hx_bound : ‖x‖ ≤ (8 : ℝ))
    (v w : (n : ℕ) → Fin n → ℂ)
    (hv : ∀ n : ℕ, 1 ≤ n → ∑ i : Fin n, ‖v n i‖ ^ 2 = (1 : ℝ))
    (hw : ∀ n : ℕ, 1 ≤ n → ∑ i : Fin n, ‖w n i‖ ^ 2 = (1 : ℝ)),
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun n : ℕ =>
          conjInner (w n) ((resolventMatrix ε x n ω).mulVec (v n))
            - normalizedResolventTrace ε x n ω * conjInner (w n) (v n))
        atTop (𝓝 (0 : ℂ)) := by
  /- @proof-region region.target-node.session.aa205e1464575950 begin -/
  intro Ω _ μ _ ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second
    x hx hx_bound v w hv hw
  classical
  let ν : Measure ℝ := μ.map (upperTriX ε upperTriIndex01)
  haveI hνprob : IsProbabilityMeasure ν := by
    dsimp [ν]
    exact Measure.isProbabilityMeasure_map (hε_meas upperTriIndex01).aemeasurable
  have hνmean : ∫ t : ℝ, t ∂ν = 0 := by
    rw [integral_map (hε_meas upperTriIndex01).aemeasurable (by fun_prop)]
    exact hε_mean upperTriIndex01
  have hνsecond : ∫ t : ℝ, (t ^ 2 : ℝ) ∂ν = 1 := by
    rw [integral_map (hε_meas upperTriIndex01).aemeasurable (by fun_prop)]
    exact hε_second upperTriIndex01
  have hνmom : ∀ k : ℕ, Integrable (fun t : ℝ => |t| ^ k) ν := by
    intro k
    dsimp [ν]
    rw [MeasureTheory.integrable_map_measure]
    · by_cases hk : k = 0
      · subst hk
        simpa only [Function.comp_apply, pow_zero] using
          (integrable_const (1 : ℝ) (μ := μ))
      · have h := (hε_memLp upperTriIndex01 k (Nat.one_le_iff_ne_zero.mpr hk)).integrable_norm_pow hk
        simpa only [Real.norm_eq_abs] using h
    · fun_prop
    · exact (hε_meas upperTriIndex01).aemeasurable
  have hmap : ∀ p : UpperTriIndex, Measure.map (upperTriX ε p) μ = ν := by
    intro p
    rw [show ν = Measure.map (upperTriX ε upperTriIndex01) μ from rfl]
    exact (hε_ident p).map_eq
  have h_ext := PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.paper_50cb5d4118fe442f8b084f6b51bd5c0b
    ν hνmean hνsecond hνmom ε hε_meas hε_indep hmap
  rcases h_ext with ⟨h_esm, h_eig_top, h_eig_bot, h_stielt, h_obs⟩
  have hW_eq : ∀ n ω,
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix ε n ω
        = WComplex ε n ω := by
    intro n ω
    ext i j
    simp [WComplex, PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix]
    ac_rfl
  have hx_not : x ∉ PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.realSegmentInComplex (-2) 2 := by
    simpa [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.realSegmentInComplex] using hx
  have htrace_x : ∀ᵐ ω ∂μ,
      Tendsto (fun n => normalizedResolventTrace ε x n ω) atTop
        (𝓝 (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleStieltjesTransform x)) := by
    filter_upwards [h_stielt x hx_not] with ω hω
    simpa [normalizedResolventTrace, resolventMatrix,
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerStieltjesTransform,
      hW_eq, div_eq_mul_inv, mul_comm] using hω
  have hW_herm : ∀ (n : ℕ) (ω : Ω), (WComplex ε n ω).IsHermitian := by
    intro n ω
    have hskew_anti : ∀ i j : Fin n,
        skewNoiseMatrix ε n ω j i = - skewNoiseMatrix ε n ω i j := by
      intro i j
      dsimp [skewNoiseMatrix]
      by_cases hij : (i : ℕ) < (j : ℕ)
      · have hji : ¬ (j : ℕ) < (i : ℕ) := not_lt.mpr (le_of_lt hij)
        simp [hij, hji]
      · by_cases hji : (j : ℕ) < (i : ℕ)
        · simp [hij, hji]
        · simp [hij, hji]
    rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, WComplex, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    rw [hskew_anti j i]
    simp [Complex.conj_I]
  have parseval_basis : ∀ {n : ℕ}
      (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (z : Fin n → ℂ),
      ∑ i, ‖z i‖ ^ 2 =
        ∑ j, ‖(b.repr ((EuclideanSpace.equiv (Fin n) ℂ).symm z)).ofLp j‖ ^ 2 := by
    intro n b z
    let Z : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm z
    have hZ : Z.ofLp = z := by
      dsimp [Z]
    calc
      ∑ i, ‖z i‖ ^ 2 = ‖Z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [hZ]
      _ = ‖b.repr Z‖ ^ 2 := by
        rw [b.repr.norm_map]
      _ = ∑ j, ‖(b.repr Z).ofLp j‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
  have coeff_of_basis_sum : ∀ {n : ℕ}
      (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (d : Fin n → ℂ),
      (b.repr ((EuclideanSpace.equiv (Fin n) ℂ).symm
        (∑ j, d j • (b j).ofLp))).ofLp = d := by
    intro n b d
    let Z : EuclideanSpace ℂ (Fin n) :=
      (EuclideanSpace.equiv (Fin n) ℂ).symm (∑ j, d j • (b j).ofLp)
    have hZ : Z = ∑ j, d j • b j := by
      apply WithLp.ofLp_injective
      ext i
      simp [Z, EuclideanSpace.equiv, Finset.sum_apply]
    have hrep_b : ∀ j : Fin n, b.repr (b j) = EuclideanSpace.single j 1 := by
      intro j
      rw [← b.repr_symm_single j]
      exact b.repr.apply_symm_apply (EuclideanSpace.single j 1)
    have hrepr : b.repr Z = ∑ j, d j • b.repr (b j) := by
      rw [hZ]
      simp [map_sum, map_smul]
    rw [hrepr]
    ext k
    simp [hrep_b, Finset.sum_apply, Pi.single_apply]
  have herm_mulVec_l2 : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
      (hM : M.IsHermitian) (R : ℝ), 0 ≤ R →
      (∀ j : Fin n, |hM.eigenvalues j| ≤ R) →
      ∀ y : Fin n → ℂ,
        ∑ i, ‖(M.mulVec y) i‖ ^ 2 ≤ R ^ 2 * ∑ i, ‖y i‖ ^ 2 := by
    intro n M hM R hR hlam y
    let b := hM.eigenvectorBasis
    let Y : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm y
    let c : Fin n → ℂ := fun j => (b.repr Y).ofLp j
    have hY : Y.ofLp = y := by
      dsimp [Y]
    have hy_exp : y = ∑ j, c j • (b j).ofLp := by
      have hsum := b.sum_repr Y
      calc
        y = Y.ofLp := hY.symm
        _ = (∑ j, c j • b j).ofLp := by rw [hsum]
        _ = ∑ j, c j • (b j).ofLp := by
          ext i
          simp [c, Finset.sum_apply]
    have hmb : ∀ j : Fin n,
        M.mulVec (b j).ofLp = hM.eigenvalues j • (b j).ofLp := by
      intro j
      simpa [b] using hM.mulVec_eigenvectorBasis j
    have hMy_exp : M.mulVec y =
        ∑ j, (c j * (hM.eigenvalues j : ℂ)) • (b j).ofLp := by
      calc
        M.mulVec y = M.mulVec (∑ j, c j • (b j).ofLp) := by rw [hy_exp]
        _ = ∑ j, c j • M.mulVec (b j).ofLp := by
          simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
        _ = ∑ j, c j • (hM.eigenvalues j • (b j).ofLp) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hmb j]
        _ = ∑ j, (c j * (hM.eigenvalues j : ℂ)) • (b j).ofLp := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Complex.coe_smul (hM.eigenvalues j) ((b j).ofLp), smul_smul]
    have hcoeff : (b.repr
        ((EuclideanSpace.equiv (Fin n) ℂ).symm (M.mulVec y))).ofLp =
        fun j => c j * (hM.eigenvalues j : ℂ) := by
      rw [hMy_exp]
      exact coeff_of_basis_sum b (fun j => c j * (hM.eigenvalues j : ℂ))
    have hparse_y : ∑ i, ‖y i‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
      simpa [c, Y] using parseval_basis b y
    calc
      ∑ i, ‖(M.mulVec y) i‖ ^ 2
          = ∑ j, ‖(b.repr ((EuclideanSpace.equiv (Fin n) ℂ).symm
              (M.mulVec y))).ofLp j‖ ^ 2 := parseval_basis b (M.mulVec y)
      _ = ∑ j, ‖c j * (hM.eigenvalues j : ℂ)‖ ^ 2 := by rw [hcoeff]
      _ ≤ ∑ j, R ^ 2 * ‖c j‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have hnorm : ‖c j * (hM.eigenvalues j : ℂ)‖ ^ 2
            = ‖c j‖ ^ 2 * |hM.eigenvalues j| ^ 2 := by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
        have hsq : |hM.eigenvalues j| ^ 2 ≤ R ^ 2 := by
          nlinarith [abs_nonneg (hM.eigenvalues j), hlam j, hR]
        rw [hnorm]
        calc
          ‖c j‖ ^ 2 * |hM.eigenvalues j| ^ 2
              ≤ ‖c j‖ ^ 2 * R ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖c j‖)
          _ = R ^ 2 * ‖c j‖ ^ 2 := by ring
      _ = R ^ 2 * ∑ j, ‖c j‖ ^ 2 := by rw [Finset.mul_sum]
      _ = R ^ 2 * ∑ i, ‖y i‖ ^ 2 := by rw [← hparse_y]
  have basis_expand : ∀ {n : ℕ}
      (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (y : Fin n → ℂ),
      y = ∑ j, (b.repr ((EuclideanSpace.equiv (Fin n) ℂ).symm y)).ofLp j •
        (b j).ofLp := by
    intro n b y
    let c : Fin n → ℂ :=
      fun j => (b.repr ((EuclideanSpace.equiv (Fin n) ℂ).symm y)).ofLp j
    let Y : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm y
    have hY : Y.ofLp = y := by
      dsimp [Y]
    have hsum := b.sum_repr Y
    calc
      y = Y.ofLp := hY.symm
      _ = (∑ j, c j • b j).ofLp := by rw [hsum]
      _ = ∑ j, c j • (b j).ofLp := by
        ext i
        simp [c, Finset.sum_apply]
  have herm_resolvent_l2 : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
      (hM : M.IsHermitian) (z : ℂ) (δ : ℝ), 0 < δ →
      (∀ j : Fin n, δ ≤ ‖(hM.eigenvalues j : ℂ) - z‖) →
      IsUnit (M - z • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      ∀ y : Fin n → ℂ,
        ∑ i, ‖(((M - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec y) i‖ ^ 2 ≤
          (δ ^ 2)⁻¹ * ∑ i, ‖y i‖ ^ 2 := by
    intro n M hM z δ hδ hspec
    let b := hM.eigenvectorBasis
    let A : Matrix (Fin n) (Fin n) ℂ :=
      M - z • (1 : Matrix (Fin n) (Fin n) ℂ)
    have hmb : ∀ j : Fin n,
        M.mulVec (b j).ofLp = hM.eigenvalues j • (b j).ofLp := by
      intro j
      simpa [b] using hM.mulVec_eigenvectorBasis j
    have hAb : ∀ j : Fin n,
        A.mulVec (b j).ofLp =
          ((hM.eigenvalues j : ℂ) - z) • (b j).ofLp := by
      intro j
      dsimp [A]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, hmb j,
        ← Complex.coe_smul (hM.eigenvalues j) ((b j).ofLp), sub_smul]
    have hsep : ∀ j : Fin n, ((hM.eigenvalues j : ℂ) - z) ≠ 0 := by
      intro j hj
      have hle := hspec j
      rw [hj, norm_zero] at hle
      linarith
    have hinj : Function.Injective A.mulVec := by
      intro x y hxy
      have hdiff : A.mulVec (x - y) = 0 := by
        rw [Matrix.mulVec_sub, hxy, sub_self]
      let c : Fin n → ℂ := fun j =>
        (b.repr ((EuclideanSpace.equiv (Fin n) ℂ).symm (x - y))).ofLp j
      have hAexp : A.mulVec (x - y) =
          ∑ j, (c j * ((hM.eigenvalues j : ℂ) - z)) • (b j).ofLp := by
        calc
          A.mulVec (x - y) =
              A.mulVec (∑ j, c j • (b j).ofLp) := by rw [basis_expand b (x - y)]
          _ = ∑ j, c j • A.mulVec (b j).ofLp := by
            simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
          _ = ∑ j, c j • (((hM.eigenvalues j : ℂ) - z) • (b j).ofLp) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hAb j]
          _ = ∑ j, (c j * ((hM.eigenvalues j : ℂ) - z)) • (b j).ofLp := by
            apply Finset.sum_congr rfl
            intro j _
            rw [smul_smul]
      have hcoeff0 : (fun j : Fin n =>
          c j * ((hM.eigenvalues j : ℂ) - z)) = 0 := by
        have hrepr : (b.repr
            ((EuclideanSpace.equiv (Fin n) ℂ).symm (A.mulVec (x - y)))).ofLp =
            fun j => c j * ((hM.eigenvalues j : ℂ) - z) := by
          rw [hAexp]
          exact coeff_of_basis_sum b
            (fun j => c j * ((hM.eigenvalues j : ℂ) - z))
        have hzero_repr : (b.repr
            ((EuclideanSpace.equiv (Fin n) ℂ).symm (A.mulVec (x - y)))).ofLp =
            fun _ : Fin n => (0 : ℂ) := by
          rw [hdiff]
          ext j
          simp
        exact hrepr.symm.trans hzero_repr
      have hc0 : c = 0 := by
        ext j
        have hprod := congrFun hcoeff0 j
        exact (mul_eq_zero.mp hprod).resolve_right (hsep j)
      have hsub0 : x - y = 0 := by
        rw [basis_expand b (x - y)]
        change (∑ j, c j • (b j).ofLp) = 0
        rw [hc0]
        simp
      exact sub_eq_zero.mp hsub0
    have hAunit : IsUnit A := (Matrix.mulVec_injective_iff_isUnit).mp hinj
    refine ⟨by simpa [A] using hAunit, ?_⟩
    intro y
    let c : Fin n → ℂ := fun j =>
      (b.repr ((EuclideanSpace.equiv (Fin n) ℂ).symm y)).ofLp j
    let u : Fin n → ℂ :=
      ∑ j, (c j * ((hM.eigenvalues j : ℂ) - z)⁻¹) • (b j).ofLp
    have hcoinv : ∀ j : Fin n,
        (c j * ((hM.eigenvalues j : ℂ) - z)⁻¹) *
          ((hM.eigenvalues j : ℂ) - z) = c j := by
      intro j
      rw [mul_assoc, inv_mul_cancel₀ (hsep j), mul_one]
    have hAu : A.mulVec u = y := by
      calc
        A.mulVec u =
            ∑ j, (c j * ((hM.eigenvalues j : ℂ) - z)⁻¹) •
              A.mulVec (b j).ofLp := by
          dsimp [u]
          simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
        _ = ∑ j, (c j * ((hM.eigenvalues j : ℂ) - z)⁻¹) •
              (((hM.eigenvalues j : ℂ) - z) • (b j).ofLp) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hAb j]
        _ = ∑ j, ((c j * ((hM.eigenvalues j : ℂ) - z)⁻¹) *
              ((hM.eigenvalues j : ℂ) - z)) • (b j).ofLp := by
          apply Finset.sum_congr rfl
          intro j _
          rw [smul_smul]
        _ = ∑ j, c j • (b j).ofLp := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hcoinv j]
        _ = y := (basis_expand b y).symm
    have hunitdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAunit
    have hA_inv_mul : A.mulVec (A⁻¹.mulVec y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunitdet, Matrix.one_mulVec]
    have h_inv_eq : A⁻¹.mulVec y = u := hinj (hA_inv_mul.trans hAu.symm)
    rw [show A⁻¹ = (M - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ from rfl,
      h_inv_eq]
    have hcoeff_u : (b.repr
        ((EuclideanSpace.equiv (Fin n) ℂ).symm u)).ofLp =
        fun j => c j * ((hM.eigenvalues j : ℂ) - z)⁻¹ := by
      dsimp [u]
      exact coeff_of_basis_sum b
        (fun j => c j * ((hM.eigenvalues j : ℂ) - z)⁻¹)
    have hparse_y : ∑ i, ‖y i‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
      simpa [c] using parseval_basis b y
    calc
      ∑ i, ‖u i‖ ^ 2
          = ∑ j, ‖(b.repr ((EuclideanSpace.equiv (Fin n) ℂ).symm u)).ofLp j‖ ^ 2 :=
            parseval_basis b u
      _ = ∑ j, ‖c j * ((hM.eigenvalues j : ℂ) - z)⁻¹‖ ^ 2 := by rw [hcoeff_u]
      _ ≤ ∑ j, (δ ^ 2)⁻¹ * ‖c j‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have hnpos : 0 < ‖(hM.eigenvalues j : ℂ) - z‖ :=
          lt_of_lt_of_le hδ (hspec j)
        have hsq : δ ^ 2 ≤ ‖(hM.eigenvalues j : ℂ) - z‖ ^ 2 := by
          nlinarith [hδ, hspec j, norm_nonneg ((hM.eigenvalues j : ℂ) - z)]
        have hinv : (‖(hM.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ :=
          inv_anti₀ (sq_pos_of_pos hδ) hsq
        calc
          ‖c j * ((hM.eigenvalues j : ℂ) - z)⁻¹‖ ^ 2
              = ‖c j‖ ^ 2 * (‖(hM.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹ := by
            rw [norm_mul, mul_pow, norm_inv, inv_pow]
          _ ≤ ‖c j‖ ^ 2 * (δ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖c j‖)
          _ = (δ ^ 2)⁻¹ * ‖c j‖ ^ 2 := by ring
      _ = (δ ^ 2)⁻¹ * ∑ j, ‖c j‖ ^ 2 := by rw [Finset.mul_sum]
      _ = (δ ^ 2)⁻¹ * ∑ i, ‖y i‖ ^ 2 := by rw [← hparse_y]
  have conjInner_bound : ∀ {n : ℕ} (u z : Fin n → ℂ),
      ‖conjInner u z‖ ≤
        Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖z i‖ ^ 2) := by
    intro n u z
    let U : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm u
    let Z : EuclideanSpace ℂ (Fin n) := (EuclideanSpace.equiv (Fin n) ℂ).symm z
    have hU : U.ofLp = u := by dsimp [U]
    have hZ : Z.ofLp = z := by dsimp [Z]
    have hinner : conjInner u z = inner ℂ U Z := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [conjInner, hU, hZ, dotProduct, mul_comm]
    rw [hinner]
    calc
      ‖inner ℂ U Z‖ ≤ ‖U‖ * ‖Z‖ := norm_inner_le_norm U Z
      _ = Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖z i‖ ^ 2) := by
        rw [EuclideanSpace.norm_eq U, EuclideanSpace.norm_eq Z]
        simp [hU, hZ]
  let eNorm : {n : ℕ} → (Fin n → ℂ) → ℝ := fun {n} y =>
    ‖(EuclideanSpace.equiv (Fin n) ℂ).symm y‖
  have eNorm_sq : ∀ {n : ℕ} (y : Fin n → ℂ),
      eNorm y ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
    intro n y
    dsimp [eNorm]
    rw [EuclideanSpace.norm_sq_eq]
  have eNorm_eq_zero : ∀ {n : ℕ} (y : Fin n → ℂ),
      eNorm y = 0 ↔ y = 0 := by
    intro n y
    constructor
    · intro h
      dsimp [eNorm] at h
      have hE : (EuclideanSpace.equiv (Fin n) ℂ).symm y = 0 := norm_eq_zero.mp h
      have hof := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v.ofLp) hE
      simpa [EuclideanSpace.equiv] using hof
    · intro h
      subst h
      simp [eNorm]
  have eNorm_nonneg : ∀ {n : ℕ} (y : Fin n → ℂ), 0 ≤ eNorm y := by
    intro n y
    dsimp [eNorm]
    exact norm_nonneg _
  have eNorm_sub_le : ∀ {n : ℕ} (x z : Fin n → ℂ),
      eNorm (x - z) ≤ eNorm x + eNorm z := by
    intro n x z
    dsimp [eNorm]
    exact norm_sub_le _ _
  have eNorm_mulVec_le_of_sq : ∀ {n : ℕ}
      (A : Matrix (Fin n) (Fin n) ℂ) (K : ℝ), 0 ≤ K →
      (∀ y : Fin n → ℂ,
        ∑ i, ‖(A.mulVec y) i‖ ^ 2 ≤ K ^ 2 * ∑ i, ‖y i‖ ^ 2) →
      ∀ y : Fin n → ℂ, eNorm (A.mulVec y) ≤ K * eNorm y := by
    intro n A K hK hA y
    have hsq : eNorm (A.mulVec y) ^ 2 ≤ (K * eNorm y) ^ 2 := by
      rw [eNorm_sq (A.mulVec y), mul_pow, eNorm_sq y]
      exact hA y
    calc
      eNorm (A.mulVec y) = Real.sqrt (eNorm (A.mulVec y) ^ 2) :=
        (Real.sqrt_sq (eNorm_nonneg (A.mulVec y))).symm
      _ ≤ Real.sqrt ((K * eNorm y) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = K * eNorm y := Real.sqrt_sq (mul_nonneg hK (eNorm_nonneg y))
  have invertible_perturb : ∀ {n : ℕ}
      (A C : Matrix (Fin n) (Fin n) ℂ) (K m : ℝ),
      0 ≤ K → 0 ≤ m → K * m < 1 → IsUnit A →
      (∀ y : Fin n → ℂ, eNorm (A⁻¹.mulVec y) ≤ K * eNorm y) →
      (∀ y : Fin n → ℂ, eNorm (C.mulVec y) ≤ m * eNorm y) →
      IsUnit (A + C) ∧
        ∀ y : Fin n → ℂ, eNorm (((A + C)⁻¹).mulVec y) ≤
          (K / (1 - K * m)) * eNorm y := by
    intro n A C K m hK hm hKm hAunit hAinv hC
    let B : Matrix (Fin n) (Fin n) ℂ := A + C
    have hunitdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAunit
    have hA_inv_apply : ∀ y : Fin n → ℂ, A⁻¹.mulVec (A.mulVec y) = y := by
      intro y
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunitdetA, Matrix.one_mulVec]
    have hzero_only : ∀ z : Fin n → ℂ, B.mulVec z = 0 → z = 0 := by
      intro z hz
      have hsum : A.mulVec z + C.mulVec z = 0 := by
        simpa [B, Matrix.add_mulVec] using hz
      have hAz : A.mulVec z = - C.mulVec z := by
        have hsub := congrArg (fun w : Fin n → ℂ => w - C.mulVec z) hsum
        simpa using hsub
      have hzeq : z = - A⁻¹.mulVec (C.mulVec z) := by
        have hmap := congrArg (fun w : Fin n → ℂ => A⁻¹.mulVec w) hAz
        simpa [Matrix.mulVec_neg, hA_inv_apply z] using hmap
      have hle : eNorm z ≤ (K * m) * eNorm z := by
        calc
          eNorm z = eNorm (- A⁻¹.mulVec (C.mulVec z)) :=
            congrArg eNorm hzeq
          _ = eNorm (A⁻¹.mulVec (C.mulVec z)) := by
            dsimp [eNorm]
            simp
          _ ≤ K * eNorm (C.mulVec z) := hAinv (C.mulVec z)
          _ ≤ K * (m * eNorm z) :=
            mul_le_mul_of_nonneg_left (hC z) hK
          _ = (K * m) * eNorm z := by ring
      have hz0 : eNorm z = 0 := by
        by_contra hne
        have hpos : 0 < eNorm z :=
          lt_of_le_of_ne (eNorm_nonneg z) (Ne.symm hne)
        have hlt : (K * m) * eNorm z < eNorm z := by
          simpa using mul_lt_mul_of_pos_right hKm hpos
        nlinarith
      exact (eNorm_eq_zero z).mp hz0
    have hinj : Function.Injective B.mulVec := by
      intro x y hxy
      have hdiff : B.mulVec (x - y) = 0 := by
        rw [Matrix.mulVec_sub, hxy, sub_self]
      exact sub_eq_zero.mp (hzero_only (x - y) hdiff)
    have hBunit : IsUnit B := (Matrix.mulVec_injective_iff_isUnit).mp hinj
    have hunitdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hBunit
    refine ⟨by simpa [B] using hBunit, ?_⟩
    intro y
    let z : Fin n → ℂ := B⁻¹.mulVec y
    have hBz : B.mulVec z = y := by
      dsimp [z]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hunitdetB, Matrix.one_mulVec]
    have hsum : A.mulVec z + C.mulVec z = y := by
      simpa [B, Matrix.add_mulVec] using hBz
    have hGy : A⁻¹.mulVec y = z + A⁻¹.mulVec (C.mulVec z) := by
      calc
        A⁻¹.mulVec y = A⁻¹.mulVec (A.mulVec z + C.mulVec z) := by rw [hsum]
        _ = A⁻¹.mulVec (A.mulVec z) + A⁻¹.mulVec (C.mulVec z) := by
          rw [Matrix.mulVec_add]
        _ = z + A⁻¹.mulVec (C.mulVec z) := by rw [hA_inv_apply z]
    have hzeq : z = A⁻¹.mulVec y - A⁻¹.mulVec (C.mulVec z) := by
      rw [hGy]
      simp
    have hbound : eNorm z ≤ K * eNorm y + (K * m) * eNorm z := by
      calc
        eNorm z = eNorm (A⁻¹.mulVec y - A⁻¹.mulVec (C.mulVec z)) :=
          congrArg eNorm hzeq
        _ ≤ eNorm (A⁻¹.mulVec y) + eNorm (A⁻¹.mulVec (C.mulVec z)) :=
          eNorm_sub_le _ _
        _ ≤ K * eNorm y + K * eNorm (C.mulVec z) :=
          add_le_add (hAinv y) (hAinv (C.mulVec z))
        _ ≤ K * eNorm y + K * (m * eNorm z) :=
          add_le_add (le_refl (K * eNorm y))
            (mul_le_mul_of_nonneg_left (hC z) hK)
        _ = K * eNorm y + (K * m) * eNorm z := by ring
    have hdenpos : 0 < 1 - K * m := by linarith
    have hmulineq : eNorm z * (1 - K * m) ≤ K * eNorm y := by
      nlinarith
    have hle : eNorm z ≤ K * eNorm y / (1 - K * m) :=
      (le_div_iff₀ hdenpos).mpr hmulineq
    calc
      eNorm (((A + C)⁻¹).mulVec y) = eNorm z := by rfl
      _ ≤ K * eNorm y / (1 - K * m) := hle
      _ = (K / (1 - K * m)) * eNorm y := by ring
  have inv_sub_bound : ∀ {n : ℕ}
      (A B : Matrix (Fin n) (Fin n) ℂ) (KA KB M : ℝ),
      0 ≤ KA → 0 ≤ KB → 0 ≤ M → IsUnit A → IsUnit B →
      (∀ y : Fin n → ℂ, eNorm (A⁻¹.mulVec y) ≤ KA * eNorm y) →
      (∀ y : Fin n → ℂ, eNorm (B⁻¹.mulVec y) ≤ KB * eNorm y) →
      (∀ y : Fin n → ℂ, eNorm ((B - A).mulVec y) ≤ M * eNorm y) →
      ∀ y : Fin n → ℂ,
        eNorm ((A⁻¹ - B⁻¹).mulVec y) ≤ (KA * M * KB) * eNorm y := by
    intro n A B KA KB M hKA hKB hM hAunit hBunit hAinv hBinv hBA y
    have hiff : IsUnit A ↔ IsUnit B := ⟨fun _ => hBunit, fun _ => hAunit⟩
    have hmat : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := Matrix.inv_sub_inv hiff
    have hact : ((A⁻¹ * (B - A) * B⁻¹).mulVec y) =
        A⁻¹.mulVec ((B - A).mulVec (B⁻¹.mulVec y)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    calc
      eNorm ((A⁻¹ - B⁻¹).mulVec y)
          = eNorm (A⁻¹.mulVec ((B - A).mulVec (B⁻¹.mulVec y))) := by
            rw [hmat, hact]
      _ ≤ KA * eNorm ((B - A).mulVec (B⁻¹.mulVec y)) := hAinv _
      _ ≤ KA * (M * eNorm (B⁻¹.mulVec y)) :=
        mul_le_mul_of_nonneg_left (hBA _) hKA
      _ ≤ KA * (M * (KB * eNorm y)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hBinv y) hM) hKA
      _ = (KA * M * KB) * eNorm y := by ring
  have h_eig_top_W : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ =>
        if hn : 1 ≤ n then
          (hW_herm n ω).eigenvalues₀ ⟨0, by simp only [Fintype.card_fin]; omega⟩
        else 0) atTop (𝓝 (2 : ℝ)) := by
    filter_upwards [h_eig_top] with ω hω
    unfold PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.jthEigenvalue
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.descendingEigenvalues at hω
    refine hω.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [hn, hW_eq]
  have h_eig_bot_W : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ =>
        if hn : 1 ≤ n then
          (hW_herm n ω).eigenvalues₀ ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩
        else 0) atTop (𝓝 (-2 : ℝ)) := by
    filter_upwards [h_eig_bot] with ω hω
    unfold PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.jthEigenvalue
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.descendingEigenvalues at hω
    refine hω.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [hn, hW_eq]
  have eNorm_smul : ∀ {n : ℕ} (a : ℂ) (y : Fin n → ℂ),
      eNorm (a • y) = ‖a‖ * eNorm y := by
    intro n a y
    dsimp [eNorm]
    simp [norm_smul]
  let Wstd : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℂ := fun n ω =>
    (((Real.sqrt ((n : ℝ) - 1))⁻¹ : ℝ) : ℂ) •
      ((skewNoiseMatrix ε n ω).map (fun t : ℝ => Complex.I * (t : ℂ)))
  have hWstd_herm : ∀ (n : ℕ) (ω : Ω), (Wstd n ω).IsHermitian := by
    intro n ω
    have hskew_anti : ∀ i j : Fin n,
        skewNoiseMatrix ε n ω j i = - skewNoiseMatrix ε n ω i j := by
      intro i j
      dsimp [skewNoiseMatrix]
      by_cases hij : (i : ℕ) < (j : ℕ)
      · have hji : ¬ (j : ℕ) < (i : ℕ) := not_lt.mpr (le_of_lt hij)
        simp [hij, hji]
      · by_cases hji : (j : ℕ) < (i : ℕ)
        · simp [hij, hji]
        · simp [hij, hji]
    rw [Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, Wstd, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    rw [hskew_anti j i]
    simp [Complex.conj_I]
  have hWstd_eq_smul : ∀ n ω, 2 ≤ n →
      Wstd n ω =
        ((Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) - 1) : ℝ) : ℂ) •
          WComplex ε n ω := by
    intro n ω hn
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsn : Real.sqrt (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have hsn1 : Real.sqrt ((n : ℝ) - 1) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have hsnC : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsn
    have hsn1C : ((Real.sqrt ((n : ℝ) - 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsn1
    ext i j
    simp [Wstd, WComplex, Matrix.smul_apply, Matrix.map_apply]
    field_simp [hsnC, hsn1C]
  have eigenvalues_mem_eigenvalues₀ : ∀ {n : ℕ}
      (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (j : Fin n),
      ∃ k : Fin (Fintype.card (Fin n)), hA.eigenvalues j = hA.eigenvalues₀ k := by
    intro n A hA j
    have hrootsA := Matrix.IsHermitian.roots_charpoly_eq_eigenvalues hA
    have hroots0 := Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀ hA
    have hmem : (RCLike.ofReal (hA.eigenvalues j) : ℂ) ∈ A.charpoly.roots := by
      rw [hrootsA]
      exact Multiset.mem_map.mpr ⟨j, by simp, rfl⟩
    rw [hroots0] at hmem
    rcases Multiset.mem_map.mp hmem with ⟨k, _hk, hk_eq⟩
    refine ⟨k, ?_⟩
    have hre := congrArg Complex.re hk_eq
    simpa using hre.symm
  have hW_spec_le : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ∀ j : Fin n, |(hW_herm n ω).eigenvalues j| ≤ (3 : ℝ) := by
    filter_upwards [h_eig_top_W, h_eig_bot_W] with ω htop hbot
    have hevtop : ∀ᶠ n : ℕ in atTop,
        (if hn : 1 ≤ n then
          (hW_herm n ω).eigenvalues₀ ⟨0, by simp only [Fintype.card_fin]; omega⟩
        else 0) < (3 : ℝ) :=
      htop.eventually (isOpen_Iio.mem_nhds (by norm_num : (2 : ℝ) < 3))
    have hevbot : ∀ᶠ n : ℕ in atTop,
        (-3 : ℝ) < (if hn : 1 ≤ n then
          (hW_herm n ω).eigenvalues₀ ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩
        else 0) :=
      hbot.eventually (isOpen_Ioi.mem_nhds (by norm_num : (-3 : ℝ) < -2))
    filter_upwards [hevtop, hevbot, eventually_ge_atTop 2] with n hntop hnbot hn2
    have hn1 : 1 ≤ n := le_trans (by norm_num) hn2
    rw [dif_pos hn1] at hntop hnbot
    intro j
    rcases eigenvalues_mem_eigenvalues₀ (WComplex ε n ω) (hW_herm n ω) j with ⟨k, hk⟩
    let i0 : Fin (Fintype.card (Fin n)) :=
      ⟨0, by simp only [Fintype.card_fin]; omega⟩
    let ilast : Fin (Fintype.card (Fin n)) :=
      ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩
    have hk_ge : i0 ≤ k := Fin.mk_le_mk.mpr (Nat.zero_le k.val)
    have hk_le : k ≤ ilast := by
      apply Fin.mk_le_mk.mpr
      have hklt : k.val < Fintype.card (Fin n) := k.isLt
      simp only [Fintype.card_fin] at hklt
      change k.val ≤ n - 1
      omega
    have hanti := (hW_herm n ω).eigenvalues₀_antitone
    have hlow : (-3 : ℝ) < (hW_herm n ω).eigenvalues₀ k :=
      lt_of_lt_of_le hnbot (hanti hk_le)
    have hhigh : (hW_herm n ω).eigenvalues₀ k < (3 : ℝ) :=
      lt_of_le_of_lt (hanti hk_ge) hntop
    have habs : |(hW_herm n ω).eigenvalues₀ k| ≤ (3 : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [hk] using habs
  have hW_op_le : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ∀ y : Fin n → ℂ,
        eNorm ((WComplex ε n ω).mulVec y) ≤ (3 : ℝ) * eNorm y := by
    filter_upwards [hW_spec_le] with ω hω
    filter_upwards [hω] with n hn
    exact eNorm_mulVec_le_of_sq (WComplex ε n ω) 3 (by norm_num)
      (herm_mulVec_l2 (WComplex ε n ω) (hW_herm n ω) 3 (by norm_num) hn)
  have h_std := standardized_simultaneous_sup_v2_2ea7a41b
    ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second v w hv hw
  have hmsc_def : ∀ z : ℂ,
      (∫ t : ℝ, ((t : ℂ) - z)⁻¹
        ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure) =
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleStieltjesTransform z := by
    intro z
    rfl
  have hsem_support : ∀ᵐ t : ℝ ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
      t ∈ Set.Icc (-2 : ℝ) 2 := by
    dsimp [Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
      Statlib.RandomMatrix.Vocabulary.semicircleDensity]
    rw [MeasureTheory.ae_withDensity_iff]
    · filter_upwards with t ht
      by_contra hnot
      have hcond : ¬ (-2 ≤ t ∧ t ≤ 2) := by simpa [Set.mem_Icc] using hnot
      simpa [hcond] using ht
    · have hbase : Measurable (fun x : ℝ =>
          if -2 ≤ x ∧ x ≤ 2 then √(4 - x ^ 2) / (2 * Real.pi) else 0) := by
        refine Measurable.ite measurableSet_Icc ?_ measurable_const
        · fun_prop
      exact ENNReal.measurable_ofReal.comp hbase
  have hmsc_diff_bound : ∀ (r d : ℝ), 0 < d →
      (∀ t : ℝ, t ∈ Set.Icc (-2 : ℝ) 2 → d ≤ |t - r|) →
      ∀ z : ℂ, ‖z - (r : ℂ)‖ < d / 2 →
        ‖PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleStieltjesTransform z -
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleStieltjesTransform (r : ℂ)‖
        ≤ (2 / d ^ 2) * ‖z - (r : ℂ)‖ := by
    intro r d hd hdist z hzsmall
    let μ := Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    haveI hμprob : IsProbabilityMeasure μ :=
      Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure
    let w : ℝ := ‖z - (r : ℂ)‖
    have hw_lt : w < d / 2 := hzsmall
    have hw_nonneg : 0 ≤ w := norm_nonneg _
    let gz : ℝ → ℂ := fun t => ((t : ℂ) - z)⁻¹
    let gr : ℝ → ℂ := fun t => ((t : ℂ) - (r : ℂ))⁻¹
    have hgz_meas : Measurable gz := by
      dsimp [gz]
      fun_prop
    have hgr_meas : Measurable gr := by
      dsimp [gr]
      fun_prop
    have hgz_ae : AEStronglyMeasurable gz μ := hgz_meas.aestronglyMeasurable
    have hgr_ae : AEStronglyMeasurable gr μ := hgr_meas.aestronglyMeasurable
    have hden_bounds : ∀ t : ℝ, t ∈ Set.Icc (-2 : ℝ) 2 →
        d ≤ ‖(t : ℂ) - (r : ℂ)‖ ∧ d / 2 ≤ ‖(t : ℂ) - z‖ := by
      intro t ht
      have hB_eq : (t : ℂ) - (r : ℂ) = ((t - r : ℝ) : ℂ) := by
        push_cast
        ring
      have hB : d ≤ ‖(t : ℂ) - (r : ℂ)‖ := by
        rw [hB_eq, Complex.norm_real, Real.norm_eq_abs]
        exact hdist t ht
      let A : ℂ := (t : ℂ) - z
      let B : ℂ := (t : ℂ) - (r : ℂ)
      have hBeq : B = A + (z - (r : ℂ)) := by
        dsimp [A, B]
        ring
      have htri : ‖B‖ ≤ ‖A‖ + w := by
        rw [hBeq]
        exact norm_add_le _ _
      have hA : d / 2 ≤ ‖(t : ℂ) - z‖ := by
        have hlow : d - w ≤ ‖A‖ := by linarith
        have : d - w > d / 2 := by linarith
        linarith
      exact ⟨hB, hA⟩
    have hgz_int : Integrable gz μ := by
      apply MeasureTheory.Integrable.of_bound hgz_ae (2 / d)
      filter_upwards [hsem_support] with t ht
      have hA : d / 2 ≤ ‖(t : ℂ) - z‖ := (hden_bounds t ht).2
      have hApos : 0 < ‖(t : ℂ) - z‖ := lt_of_lt_of_le (half_pos hd) hA
      dsimp [gz]
      rw [norm_inv]
      calc
        ‖(t : ℂ) - z‖⁻¹ ≤ (d / 2)⁻¹ := inv_anti₀ (half_pos hd) hA
        _ = 2 / d := by
          field_simp [ne_of_gt hd]
    have hgr_int : Integrable gr μ := by
      apply MeasureTheory.Integrable.of_bound hgr_ae (1 / d)
      filter_upwards [hsem_support] with t ht
      have hB : d ≤ ‖(t : ℂ) - (r : ℂ)‖ := (hden_bounds t ht).1
      have hBpos : 0 < ‖(t : ℂ) - (r : ℂ)‖ := lt_of_lt_of_le hd hB
      dsimp [gr]
      rw [norm_inv]
      calc
        ‖(t : ℂ) - (r : ℂ)‖⁻¹ ≤ d⁻¹ := inv_anti₀ hd hB
        _ = 1 / d := by rw [one_div]
    have hdiff_bound : ∀ᵐ t : ℝ ∂μ,
        ‖gz t - gr t‖ ≤ (2 / d ^ 2) * w := by
      filter_upwards [hsem_support] with t ht
      have hbounds := hden_bounds t ht
      have hB : d ≤ ‖(t : ℂ) - (r : ℂ)‖ := hbounds.1
      have hA : d / 2 ≤ ‖(t : ℂ) - z‖ := hbounds.2
      have hApos : 0 < ‖(t : ℂ) - z‖ := lt_of_lt_of_le (half_pos hd) hA
      have hBpos : 0 < ‖(t : ℂ) - (r : ℂ)‖ := lt_of_lt_of_le hd hB
      have hA_ne : (t : ℂ) - z ≠ 0 := norm_pos_iff.mp hApos
      have hB_ne : (t : ℂ) - (r : ℂ) ≠ 0 := norm_pos_iff.mp hBpos
      have hdiff_eq : gz t - gr t =
          (z - (r : ℂ)) *
            (((t : ℂ) - z)⁻¹ * ((t : ℂ) - (r : ℂ))⁻¹) := by
        dsimp [gz, gr]
        field_simp [hA_ne, hB_ne]
        ring
      rw [hdiff_eq]
      simp only [norm_mul, norm_inv]
      have hAinv : (‖(t : ℂ) - z‖)⁻¹ ≤ (d / 2)⁻¹ :=
        inv_anti₀ (half_pos hd) hA
      have hBinv : (‖(t : ℂ) - (r : ℂ)‖)⁻¹ ≤ d⁻¹ := inv_anti₀ hd hB
      have hprod : (‖(t : ℂ) - z‖)⁻¹ * (‖(t : ℂ) - (r : ℂ)‖)⁻¹ ≤
          (d / 2)⁻¹ * d⁻¹ :=
        mul_le_mul hAinv hBinv (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      calc
        ‖z - (r : ℂ)‖ * ((‖(t : ℂ) - z‖)⁻¹ * (‖(t : ℂ) - (r : ℂ)‖)⁻¹)
            ≤ ‖z - (r : ℂ)‖ * ((d / 2)⁻¹ * d⁻¹) :=
              mul_le_mul_of_nonneg_left hprod hw_nonneg
        _ = (2 / d ^ 2) * w := by
          dsimp [w]
          field_simp [ne_of_gt hd]
    have hdiff_int : Integrable (fun t : ℝ => gz t - gr t) μ :=
      hgz_int.sub hgr_int
    have hint_mono : ∫ t : ℝ, ‖gz t - gr t‖ ∂μ ≤
        ∫ _ : ℝ, (2 / d ^ 2) * w ∂μ :=
      MeasureTheory.integral_mono_ae hdiff_int.norm (integrable_const _) hdiff_bound
    have hconst_int : (∫ _ : ℝ, (2 / d ^ 2) * w ∂μ) = (2 / d ^ 2) * w := by
      simp [MeasureTheory.integral_const]
    rw [← hmsc_def z, ← hmsc_def (r : ℂ)]
    calc
      ‖(∫ t : ℝ, gz t ∂μ) - (∫ t : ℝ, gr t ∂μ)‖
          = ‖∫ t : ℝ, (gz t - gr t) ∂μ‖ := by
            rw [MeasureTheory.integral_sub hgz_int hgr_int]
      _ ≤ ∫ t : ℝ, ‖gz t - gr t‖ ∂μ :=
        MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, (2 / d ^ 2) * w ∂μ := hint_mono
      _ = (2 / d ^ 2) * w := hconst_int
  let cScale : ℕ → ℝ := fun n =>
    Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) - 1)
  have hcScale_near : ∀ᶠ n : ℕ in atTop,
      |cScale n - 1| ≤ 2 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : 0 < (n : ℝ) := by linarith
    have hn1pos : 0 < (n : ℝ) - 1 := by linarith
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsn1 : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hc_ge : 1 ≤ cScale n := by
      dsimp [cScale]
      rw [le_div_iff₀ hsn1]
      simpa using Real.sqrt_le_sqrt (show (n : ℝ) - 1 ≤ n by linarith)
    have hc_sq : (cScale n) ^ 2 = (n : ℝ) / ((n : ℝ) - 1) := by
      dsimp [cScale]
      rw [div_pow, Real.sq_sqrt (le_of_lt hnpos), Real.sq_sqrt (le_of_lt hn1pos)]
    have hboundSquare : (n : ℝ) / ((n : ℝ) - 1) ≤
        (1 + 1 / ((n : ℝ) - 1)) ^ 2 := by
      have hden : ((n : ℝ) - 1) ≠ 0 := ne_of_gt hn1pos
      field_simp [hden]
      nlinarith
    have hc_le : cScale n ≤ 1 + 1 / ((n : ℝ) - 1) := by
      have hc_nonneg : 0 ≤ cScale n :=
        div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsn1)
      have hb_nonneg : 0 ≤ 1 + 1 / ((n : ℝ) - 1) := by
        have : 0 ≤ 1 / ((n : ℝ) - 1) := by
          rw [one_div]
          exact inv_nonneg.mpr (le_of_lt hn1pos)
        linarith
      have hsqle : (cScale n) ^ 2 ≤ (1 + 1 / ((n : ℝ) - 1)) ^ 2 := by
        rw [hc_sq]
        exact hboundSquare
      calc
        cScale n = Real.sqrt ((cScale n) ^ 2) := (Real.sqrt_sq hc_nonneg).symm
        _ ≤ Real.sqrt ((1 + 1 / ((n : ℝ) - 1)) ^ 2) := Real.sqrt_le_sqrt hsqle
        _ = 1 + 1 / ((n : ℝ) - 1) := Real.sqrt_sq hb_nonneg
    have habs_eq : |cScale n - 1| = cScale n - 1 :=
      abs_of_nonneg (sub_nonneg.mpr hc_ge)
    have hsmall : cScale n - 1 ≤ 1 / ((n : ℝ) - 1) := by linarith
    have hdivle : 1 / ((n : ℝ) - 1) ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ hn1pos hnpos]
      nlinarith
    rw [habs_eq]
    exact le_trans hsmall hdivle
  have h_two_div : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa [div_eq_mul_inv, mul_comm] using h
  have hcScale_abs_tendsto : Tendsto (fun n : ℕ => |cScale n - 1|) atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h_two_div ?_ ?_
    · filter_upwards with n
      exact abs_nonneg _
    · exact hcScale_near
  have h_m_tendsto : Tendsto (fun n : ℕ => 3 * |cScale n - 1|) atTop (𝓝 (0 : ℝ)) := by
    have h := hcScale_abs_tendsto.const_mul 3
    simpa [mul_comm] using h
  have hWdiff_op_le : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      ∀ y : Fin n → ℂ,
        eNorm ((Wstd n ω - WComplex ε n ω).mulVec y) ≤
          (3 * |cScale n - 1|) * eNorm y := by
    filter_upwards [hW_op_le] with ω hω
    filter_upwards [hω, eventually_ge_atTop 2] with n hWn hn2
    have hcst : Wstd n ω = ((cScale n : ℝ) : ℂ) • WComplex ε n ω := by
      simpa [cScale] using hWstd_eq_smul n ω hn2
    have hsub_mat : Wstd n ω - WComplex ε n ω =
        (((cScale n - 1 : ℝ) : ℂ) • WComplex ε n ω) := by
      rw [hcst, Complex.ofReal_sub, sub_smul]
      simp only [Complex.ofReal_one, one_smul]
    intro y
    calc
      eNorm ((Wstd n ω - WComplex ε n ω).mulVec y)
          = eNorm ((((cScale n - 1 : ℝ) : ℂ) • WComplex ε n ω).mulVec y) := by
            rw [hsub_mat]
      _ = eNorm ((((cScale n - 1 : ℝ) : ℂ)) •
            (WComplex ε n ω).mulVec y) := by
            rw [Matrix.smul_mulVec]
      _ = ‖(((cScale n - 1 : ℝ) : ℂ))‖ *
            eNorm ((WComplex ε n ω).mulVec y) := by
            rw [eNorm_smul]
      _ = |cScale n - 1| * eNorm ((WComplex ε n ω).mulVec y) := by
            rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |cScale n - 1| * (3 * eNorm y) :=
            mul_le_mul_of_nonneg_left (hWn y) (abs_nonneg _)
      _ = (3 * |cScale n - 1|) * eNorm y := by ring
  have h_pow_half : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    have h := (tendsto_rpow_neg_atTop (y := (1 / 2 : ℝ)) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h
  have h_pow_eighth : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    have h := (tendsto_rpow_neg_atTop (y := (1 / 8 : ℝ)) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h
  have tendsto_zero_of_norm_bound : ∀ {f : ℕ → ℂ} {B : ℕ → ℝ},
      Tendsto B atTop (𝓝 (0 : ℝ)) →
      (∀ᶠ n : ℕ in atTop, ‖f n‖ ≤ B n) →
      Tendsto f atTop (𝓝 (0 : ℂ)) := by
    intro f B hB hf
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (Filter.Eventually.of_forall (fun n => norm_nonneg (f n))) hf
  have resolvent_eNorm_bound : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
      (hM : M.IsHermitian) (z : ℂ) (δ : ℝ), 0 < δ →
      (∀ j : Fin n, δ ≤ ‖(hM.eigenvalues j : ℂ) - z‖) →
      IsUnit (M - z • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      ∀ y : Fin n → ℂ,
        eNorm (((M - z • 1)⁻¹).mulVec y) ≤ δ⁻¹ * eNorm y := by
    intro n M hM z δ hδ hspec
    rcases herm_resolvent_l2 M hM z δ hδ hspec with ⟨hunit, hsum⟩
    refine ⟨hunit, ?_⟩
    apply eNorm_mulVec_le_of_sq ((M - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) δ⁻¹
      (inv_nonneg.mpr (le_of_lt hδ))
    intro y
    have h := hsum y
    simpa [inv_pow] using h
  have eNorm_sqrt : ∀ {n : ℕ} (y : Fin n → ℂ),
      Real.sqrt (∑ i, ‖y i‖ ^ 2) = eNorm y := by
    intro n y
    rw [← eNorm_sq y, Real.sqrt_sq (eNorm_nonneg y)]
  have conjInner_eNorm_bound : ∀ {n : ℕ} (u z : Fin n → ℂ),
      ‖conjInner u z‖ ≤ eNorm u * eNorm z := by
    intro n u z
    simpa only [eNorm_sqrt u, eNorm_sqrt z] using conjInner_bound u z
  have unit_eNorm : ∀ {n : ℕ} (u : Fin n → ℂ),
      (∑ i, ‖u i‖ ^ 2 = (1 : ℝ)) → eNorm u = (1 : ℝ) := by
    intro n u hu
    have hsq : eNorm u ^ 2 = (1 : ℝ) := by
      rw [eNorm_sq, hu]
    have hnon := eNorm_nonneg u
    nlinarith
  have conjInner_sub_right : ∀ {n : ℕ} (u x y : Fin n → ℂ),
      conjInner u (x - y) = conjInner u x - conjInner u y := by
    intro n u x y
    simp only [conjInner, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_sub]
  have conjInner_smul_right : ∀ {n : ℕ} (u : Fin n → ℂ) (a : ℂ) (x : Fin n → ℂ),
      conjInner u (a • x) = a * conjInner u x := by
    intro n u a x
    simp only [conjInner, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring_nf
  have conjInner_sub_mulVec : ∀ {n : ℕ}
      (u : Fin n → ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
      conjInner u ((A - B).mulVec v) =
        conjInner u (A.mulVec v) - conjInner u (B.mulVec v) := by
    intro n u A B v
    rw [Matrix.sub_mulVec, conjInner_sub_right]
  have conjInner_smul_one_mulVec : ∀ {n : ℕ}
      (u v : Fin n → ℂ) (a : ℂ),
      conjInner u ((a • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec v) =
        a * conjInner u v := by
    intro n u v a
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, conjInner_smul_right]
  have hupper : ∀ (z : ℂ), 0 < z.im → ‖z‖ ≤ (8 : ℝ) →
      ∀ (v' w' : (n : ℕ) → Fin n → ℂ),
      (∀ n : ℕ, 1 ≤ n → ∑ i : Fin n, ‖v' n i‖ ^ 2 = (1 : ℝ)) →
      (∀ n : ℕ, 1 ≤ n → ∑ i : Fin n, ‖w' n i‖ ^ 2 = (1 : ℝ)) →
      ∀ᵐ ω ∂μ,
        Tendsto
          (fun n : ℕ =>
            conjInner (w' n) ((resolventMatrix ε z n ω).mulVec (v' n))
              - normalizedResolventTrace ε z n ω * conjInner (w' n) (v' n))
          atTop (𝓝 (0 : ℂ)) := by
    intro z hzim hzbound v' w' hv' hw'
    have hstd' := standardized_simultaneous_sup_v2_2ea7a41b
      ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second v' w' hv' hw'
    have hz_not : z ∉ PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.realSegmentInComplex (-2) 2 := by
      intro hzmem
      have hzmem' : z.im = 0 ∧ (-2 : ℝ) ≤ z.re ∧ z.re ≤ 2 := by
        simpa [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.realSegmentInComplex] using hzmem
      linarith [hzmem'.1]
    have htrace_z : ∀ᵐ ω ∂μ,
        Tendsto (fun n => normalizedResolventTrace ε z n ω) atTop
          (𝓝 (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleStieltjesTransform z)) := by
      filter_upwards [h_stielt z hz_not] with ω hωtr
      simpa [normalizedResolventTrace, resolventMatrix,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerStieltjesTransform,
        hW_eq, div_eq_mul_inv, mul_comm] using hωtr
    have hdom_im : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ z.im := by
      have hlt := h_pow_half.eventually (isOpen_Iio.mem_nhds hzim)
      filter_upwards [hlt] with n hn
      exact le_of_lt hn
    have hzre_le : |z.re| ≤ (19 : ℝ) / 2 := by
      have h := Complex.abs_re_le_norm z
      have h' : ‖z‖ ≤ (19 : ℝ) / 2 := le_trans hzbound (by norm_num)
      exact le_trans h h'
    have hzim_le : z.im ≤ (19 : ℝ) / 2 := by
      calc
        z.im = |z.im| := (abs_of_pos hzim).symm
        _ ≤ ‖z‖ := Complex.abs_im_le_norm z
        _ ≤ (8 : ℝ) := hzbound
        _ ≤ (19 : ℝ) / 2 := by norm_num
    filter_upwards [hstd', htrace_z, hWdiff_op_le] with ω hstdω htraceω hWdiffω
    have hstd_bound : ∀ᶠ n : ℕ in atTop,
        ‖conjInner (w' n)
          ((((Wstd n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
              - PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleStieltjesTransform z •
                (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec (v' n)))‖
          ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
      filter_upwards [hstdω, hdom_im, eventually_ge_atTop 2] with n hstdn hη hn2
      have hdom : |z.re| ≤ (19 : ℝ) / 2 ∧
          (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ z.im ∧ z.im ≤ (19 : ℝ) / 2 :=
        ⟨hzre_le, hη, hzim_le⟩
      have h := hstdn z hdom
      simpa [Wstd, hmsc_def z] using h
    let msc : ℂ :=
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleStieltjesTransform z
    have hKW_nonneg : 0 ≤ z.im⁻¹ := inv_nonneg.mpr (le_of_lt hzim)
    have htrace_diff : Tendsto
        (fun n => ‖msc - normalizedResolventTrace ε z n ω‖) atTop (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun n => msc - normalizedResolventTrace ε z n ω)
          atTop (𝓝 (0 : ℂ)) := by
        have hconst : Tendsto (fun _ : ℕ => msc) atTop (𝓝 msc) := tendsto_const_nhds
        have h := hconst.sub htraceω
        simpa [msc] using h
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp h0)
    let C : ℝ := (z.im⁻¹ * z.im⁻¹) * 3
    have hB_tend : Tendsto
        (fun n : ℕ => (n : ℝ) ^ (-(1 / 8 : ℝ)) + C * |cScale n - 1|
          + ‖msc - normalizedResolventTrace ε z n ω‖) atTop (𝓝 (0 : ℝ)) := by
      have hcT := hcScale_abs_tendsto.const_mul C
      have htail : Tendsto
          (fun n : ℕ => C * |cScale n - 1|
            + ‖msc - normalizedResolventTrace ε z n ω‖) atTop (𝓝 (0 : ℝ)) := by
        simpa using hcT.add htrace_diff
      have hboth := h_pow_eighth.add htail
      simpa [add_assoc] using hboth
    apply tendsto_zero_of_norm_bound hB_tend
    filter_upwards [hstd_bound, hWdiffω, hdom_im, eventually_ge_atTop 2] with n hstd_n hdiff_n _ hn2
    have hn1 : 1 ≤ n := le_trans (by norm_num) hn2
    have hspecW : ∀ j : Fin n,
        z.im ≤ ‖((hW_herm n ω).eigenvalues j : ℂ) - z‖ := by
      intro j
      have h := Complex.abs_im_le_norm (((hW_herm n ω).eigenvalues j : ℂ) - z)
      have him : (((hW_herm n ω).eigenvalues j : ℂ) - z).im = -z.im := by simp
      rw [him, abs_neg, abs_of_pos hzim] at h
      exact h
    have hspecWs : ∀ j : Fin n,
        z.im ≤ ‖((hWstd_herm n ω).eigenvalues j : ℂ) - z‖ := by
      intro j
      have h := Complex.abs_im_le_norm (((hWstd_herm n ω).eigenvalues j : ℂ) - z)
      have him : (((hWstd_herm n ω).eigenvalues j : ℂ) - z).im = -z.im := by simp
      rw [him, abs_neg, abs_of_pos hzim] at h
      exact h
    rcases resolvent_eNorm_bound (WComplex ε n ω) (hW_herm n ω) z z.im hzim hspecW with
      ⟨hWu, hWbound⟩
    rcases resolvent_eNorm_bound (Wstd n ω) (hWstd_herm n ω) z z.im hzim hspecWs with
      ⟨hWsu, hWsboud⟩
    let Mdiff : ℝ := 3 * |cScale n - 1|
    have hMdiff_nonneg : 0 ≤ Mdiff := by positivity
    have hBA : ∀ y : Fin n → ℂ,
        eNorm (((Wstd n ω - z • 1) - (WComplex ε n ω - z • 1)).mulVec y) ≤
          Mdiff * eNorm y := by
      intro y
      have hmat : (Wstd n ω - z • 1) - (WComplex ε n ω - z • 1) =
          Wstd n ω - WComplex ε n ω := by abel
      rw [hmat]
      exact hdiff_n y
    have hsub := inv_sub_bound (WComplex ε n ω - z • 1) (Wstd n ω - z • 1)
      z.im⁻¹ z.im⁻¹ Mdiff hKW_nonneg hKW_nonneg hMdiff_nonneg hWu hWsu
      hWbound hWsboud hBA
    have hvunit : eNorm (v' n) = (1 : ℝ) := unit_eNorm (v' n) (hv' n hn1)
    have hwunit : eNorm (w' n) = (1 : ℝ) := unit_eNorm (w' n) (hw' n hn1)
    let stdTerm : ℂ := conjInner (w' n)
      ((((Wstd n ω - z • 1)⁻¹ - msc • 1).mulVec (v' n)))
    let diffTerm : ℂ := conjInner (w' n)
      (((((WComplex ε n ω - z • 1)⁻¹) - ((Wstd n ω - z • 1)⁻¹)).mulVec (v' n)))
    let traceTerm : ℂ := (msc - normalizedResolventTrace ε z n ω) * conjInner (w' n) (v' n)
    have hstd_norm : ‖stdTerm‖ ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
      dsimp [stdTerm, msc]
      exact hstd_n
    have hdiff_norm : ‖diffTerm‖ ≤ C * |cScale n - 1| := by
      have h1 : ‖diffTerm‖ ≤ eNorm (w' n) *
          eNorm (((((WComplex ε n ω - z • 1)⁻¹) -
            ((Wstd n ω - z • 1)⁻¹)).mulVec (v' n))) :=
        conjInner_eNorm_bound (w' n) _
      have h2 : eNorm (((((WComplex ε n ω - z • 1)⁻¹) -
            ((Wstd n ω - z • 1)⁻¹)).mulVec (v' n))) ≤
          (z.im⁻¹ * Mdiff * z.im⁻¹) * eNorm (v' n) := hsub (v' n)
      have hw_nonneg : 0 ≤ eNorm (w' n) := eNorm_nonneg (w' n)
      have h2' : eNorm (w' n) *
          eNorm (((((WComplex ε n ω - z • 1)⁻¹) -
            ((Wstd n ω - z • 1)⁻¹)).mulVec (v' n))) ≤
          eNorm (w' n) * ((z.im⁻¹ * Mdiff * z.im⁻¹) * eNorm (v' n)) :=
        mul_le_mul_of_nonneg_left h2 hw_nonneg
      have h3 : eNorm (w' n) * ((z.im⁻¹ * Mdiff * z.im⁻¹) * eNorm (v' n)) =
          C * |cScale n - 1| := by
        rw [hwunit, hvunit]
        dsimp [Mdiff, C]
        ring
      exact le_trans h1 (le_trans h2' (le_of_eq h3))
    have htrace_norm : ‖traceTerm‖ ≤ ‖msc - normalizedResolventTrace ε z n ω‖ := by
      have h1 : ‖traceTerm‖ = ‖msc - normalizedResolventTrace ε z n ω‖ *
          ‖conjInner (w' n) (v' n)‖ := by
        dsimp [traceTerm]
        rw [norm_mul]
      have h2 : ‖conjInner (w' n) (v' n)‖ ≤ (1 : ℝ) := by
        have hb := conjInner_eNorm_bound (w' n) (v' n)
        simpa [hwunit, hvunit] using hb
      rw [h1]
      have hnon := norm_nonneg (msc - normalizedResolventTrace ε z n ω)
      have := mul_le_mul_of_nonneg_left h2 hnon
      simpa using this
    have hdecomp :
        conjInner (w' n) ((resolventMatrix ε z n ω).mulVec (v' n))
          - normalizedResolventTrace ε z n ω * conjInner (w' n) (v' n)
        = stdTerm + diffTerm + traceTerm := by
      have hstd_eq : stdTerm =
          conjInner (w' n) (((Wstd n ω - z • 1)⁻¹).mulVec (v' n))
            - msc * conjInner (w' n) (v' n) := by
        dsimp [stdTerm]
        rw [Matrix.sub_mulVec, conjInner_sub_right, conjInner_smul_one_mulVec]
      have hdiff_eq : diffTerm =
          conjInner (w' n) (((WComplex ε n ω - z • 1)⁻¹).mulVec (v' n))
            - conjInner (w' n) (((Wstd n ω - z • 1)⁻¹).mulVec (v' n)) := by
        dsimp [diffTerm]
        rw [conjInner_sub_mulVec]
      dsimp [resolventMatrix, normalizedResolventTrace]
      rw [hstd_eq, hdiff_eq]
      dsimp [traceTerm, normalizedResolventTrace, resolventMatrix]
      ring_nf
    have htri : ‖stdTerm + diffTerm + traceTerm‖ ≤
        ‖stdTerm‖ + ‖diffTerm‖ + ‖traceTerm‖ := by
      calc
        ‖stdTerm + diffTerm + traceTerm‖
            ≤ ‖stdTerm + diffTerm‖ + ‖traceTerm‖ := norm_add_le _ _
        _ ≤ ‖stdTerm‖ + ‖diffTerm‖ + ‖traceTerm‖ := by
          linarith [norm_add_le stdTerm diffTerm]
    have hsum_le : ‖stdTerm‖ + ‖diffTerm‖ + ‖traceTerm‖ ≤
        (n : ℝ) ^ (-(1 / 8 : ℝ)) + C * |cScale n - 1|
          + ‖msc - normalizedResolventTrace ε z n ω‖ := by
      linarith [hstd_norm, hdiff_norm, htrace_norm]
    calc
      ‖conjInner (w' n) ((resolventMatrix ε z n ω).mulVec (v' n))
          - normalizedResolventTrace ε z n ω * conjInner (w' n) (v' n)‖
          = ‖stdTerm + diffTerm + traceTerm‖ := by rw [hdecomp]
      _ ≤ ‖stdTerm‖ + ‖diffTerm‖ + ‖traceTerm‖ := htri
      _ ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) + C * |cScale n - 1|
          + ‖msc - normalizedResolventTrace ε z n ω‖ := hsum_le
  have conjInner_swap : ∀ {n : ℕ} (u v : Fin n → ℂ),
      star (conjInner u v) = conjInner v u := by
    intro n u v
    rw [conjInner, conjInner, star_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [star_mul, star_star]
  have conjInner_mulVec_adjoint : ∀ {n : ℕ}
      (M : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ),
      conjInner v (M.conjTranspose.mulVec u) =
        star (conjInner u (M.mulVec v)) := by
    intro n M u v
    simp only [conjInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have trace_conjTranspose : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ),
      Matrix.trace M.conjTranspose = star (Matrix.trace M) := by
    intro n M
    simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, map_sum]
  by_cases hpos : 0 < x.im
  · exact hupper x hpos hx_bound v w hv hw
  · by_cases hneg : x.im < 0
    · have hstar_pos : 0 < (star x).im := by simp [hneg]
      have hstar_bound : ‖star x‖ ≤ (8 : ℝ) := by simpa using hx_bound
      have hup := hupper (star x) hstar_pos hstar_bound w v hw hv
      have hpoint : ∀ (ω : Ω) (n : ℕ),
          conjInner (w n) ((resolventMatrix ε x n ω).mulVec (v n))
            - normalizedResolventTrace ε x n ω * conjInner (w n) (v n)
          = star (conjInner (v n) ((resolventMatrix ε (star x) n ω).mulVec (w n))
            - normalizedResolventTrace ε (star x) n ω * conjInner (v n) (w n)) := by
        intro ω n
        let M := WComplex ε n ω
        have hMcd : M.conjTranspose = M := hW_herm n ω
        let A : Matrix (Fin n) (Fin n) ℂ := M - x • (1 : Matrix (Fin n) (Fin n) ℂ)
        let B : Matrix (Fin n) (Fin n) ℂ := M - (star x) • (1 : Matrix (Fin n) (Fin n) ℂ)
        have hBA : A.conjTranspose = B := by
          simp only [A, B, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_one, hMcd]
        have hres_adj : (resolventMatrix ε x n ω).conjTranspose =
            resolventMatrix ε (star x) n ω := by
          dsimp [resolventMatrix, A, B] at hBA ⊢
          rw [Matrix.conjTranspose_nonsing_inv, hBA]
        have hadj_apply : ∀ (u v' : Fin n → ℂ),
            conjInner u ((resolventMatrix ε x n ω).mulVec v') =
              star (conjInner v' ((resolventMatrix ε (star x) n ω).mulVec u)) := by
          intro u v'
          have h := conjInner_mulVec_adjoint (resolventMatrix ε x n ω) u v'
          have h' : conjInner v'
              ((resolventMatrix ε x n ω).conjTranspose.mulVec u) =
              star (conjInner u ((resolventMatrix ε x n ω).mulVec v')) := h
          rw [hres_adj] at h'
          simpa using (congrArg star h').symm
        have htr : normalizedResolventTrace ε x n ω =
            star (normalizedResolventTrace ε (star x) n ω) := by
          dsimp [normalizedResolventTrace]
          have htrace : Matrix.trace (resolventMatrix ε (star x) n ω) =
              star (Matrix.trace (resolventMatrix ε x n ω)) := by
            rw [← hres_adj, trace_conjTranspose]
          have hstarn : star ((n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by simp
          have hexpr : star ((n : ℂ)⁻¹ *
              Matrix.trace (resolventMatrix ε (star x) n ω)) =
              (n : ℂ)⁻¹ * Matrix.trace (resolventMatrix ε x n ω) := by
            rw [star_mul, hstarn]
            rw [show star (Matrix.trace (resolventMatrix ε (star x) n ω)) =
                Matrix.trace (resolventMatrix ε x n ω) by
              rw [htrace, star_star]]
            ring
          exact hexpr.symm
        rw [hadj_apply (w n) (v n), htr, star_sub, star_mul]
        have hswap := conjInner_swap (v n) (w n)
        rw [hswap]
        ring
      filter_upwards [hup] with ω hωlim
      have hstarlim : Tendsto
          (fun n : ℕ => star
            (conjInner (v n) ((resolventMatrix ε (star x) n ω).mulVec (w n))
              - normalizedResolventTrace ε (star x) n ω * conjInner (v n) (w n)))
          atTop (𝓝 (0 : ℂ)) := by
        simpa [star_zero] using hωlim.star
      exact hstarlim.congr (fun n => (hpoint ω n).symm)
    · have him0 : x.im = 0 := by
        have h1 : ¬ x.im > 0 := hpos
        have h2 : ¬ x.im < 0 := hneg
        linarith
      have hx_eq : x = (x.re : ℂ) := by
        apply Complex.ext <;> simp [him0]
      have hr_out : (2 : ℝ) < x.re ∨ x.re < -2 := by
        by_cases h2 : (2 : ℝ) < x.re
        · exact Or.inl h2
        · right
          by_contra hnot
          have hge : (-2 : ℝ) ≤ x.re := le_of_not_gt hnot
          exact hx ⟨him0, hge, le_of_not_gt h2⟩
      let δ : ℝ :=
        if (2 : ℝ) < x.re then (x.re - 2) / 2 else (-2 - x.re) / 2
      have hδpos : 0 < δ := by
        dsimp [δ]
        by_cases h2 : (2 : ℝ) < x.re
        · rw [if_pos h2]
          linarith
        · rw [if_neg h2]
          rcases hr_out with hgt | hlt
          · exact (False.elim (h2 hgt))
          · linarith
      have hspec_event : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
          ∀ j : Fin n, δ ≤ ‖((hW_herm n ω).eigenvalues j : ℂ) - x‖ := by
        filter_upwards [h_eig_top_W, h_eig_bot_W] with ω htop hbot
        have htop_ev : ∀ᶠ n : ℕ in atTop,
            (if hn : 1 ≤ n then
              (hW_herm n ω).eigenvalues₀ ⟨0, by simp only [Fintype.card_fin]; omega⟩
            else 0) < 2 + δ :=
          htop.eventually (isOpen_Iio.mem_nhds (by linarith : (2 : ℝ) < 2 + δ))
        have hbot_ev : ∀ᶠ n : ℕ in atTop,
            -2 - δ < (if hn : 1 ≤ n then
              (hW_herm n ω).eigenvalues₀ ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩
            else 0) :=
          hbot.eventually (isOpen_Ioi.mem_nhds (by linarith : -2 - δ < (-2 : ℝ)))
        filter_upwards [htop_ev, hbot_ev, eventually_ge_atTop 2] with n hntop hnbot hn1
        rw [dif_pos (by omega : 1 ≤ n)] at hntop hnbot
        intro j
        rcases eigenvalues_mem_eigenvalues₀ (WComplex ε n ω) (hW_herm n ω) j with ⟨k, hk⟩
        let i0 : Fin (Fintype.card (Fin n)) :=
          ⟨0, by simp only [Fintype.card_fin]; omega⟩
        let ilast : Fin (Fintype.card (Fin n)) :=
          ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩
        have hk_ge : i0.val ≤ k.val := Nat.zero_le _
        have hk_le : k.val ≤ ilast.val := by
          change k.val ≤ n - 1
          have hklt := k.isLt
          simp only [Fintype.card_fin] at hklt
          omega
        have hanti := (hW_herm n ω).eigenvalues₀_antitone
        have hlow0 : -2 - δ < (hW_herm n ω).eigenvalues₀ k :=
          lt_of_lt_of_le hnbot (hanti hk_le)
        have hhigh0 : (hW_herm n ω).eigenvalues₀ k < 2 + δ :=
          lt_of_le_of_lt (hanti hk_ge) hntop
        have hlow : -2 - δ < (hW_herm n ω).eigenvalues j := by
          simpa [hk] using hlow0
        have hhigh : (hW_herm n ω).eigenvalues j < 2 + δ := by
          simpa [hk] using hhigh0
        rw [hx_eq, ← Complex.ofReal_sub]
        simp only [Complex.norm_real, Real.norm_eq_abs]
        have hδcase : δ = (x.re - 2) / 2 ∨ δ = (-2 - x.re) / 2 := by
          dsimp [δ]
          by_cases h2 : (2 : ℝ) < x.re
          · left; rw [if_pos h2]
          · right; rw [if_neg h2]
        rcases hδcase with hδeq | hδeq
        · rw [hδeq] at hhigh
          have hneg : ((hW_herm n ω).eigenvalues j - x.re) < 0 := by linarith
          rw [abs_of_neg hneg, hδeq]
          linarith
        · rw [hδeq] at hlow
          have hpos' : 0 ≤ (hW_herm n ω).eigenvalues j - x.re := by linarith
          rw [abs_of_nonneg hpos', hδeq]
          linarith
      let η : ℕ → ℝ := fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))
      let zc : ℕ → ℂ := fun n => x + Complex.I * (η n : ℂ)
      have hη_pos : ∀ᶠ n : ℕ in atTop, 0 < η n := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        dsimp [η]
        exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      have hη_le_half : ∀ᶠ n : ℕ in atTop, η n < δ / 2 :=
        h_pow_half.eventually (isOpen_Iio.mem_nhds (half_pos hδpos))
      have hη_le_domain : ∀ᶠ n : ℕ in atTop, η n ≤ (19 : ℝ) / 2 := by
        have h := h_pow_half.eventually
          (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < (19 : ℝ) / 2))
        filter_upwards [h] with n hn
        exact le_of_lt hn
      have hxre_le : |x.re| ≤ (19 : ℝ) / 2 := by
        calc
          |x.re| ≤ ‖x‖ := Complex.abs_re_le_norm x
          _ ≤ (8 : ℝ) := hx_bound
          _ ≤ (19 : ℝ) / 2 := by norm_num
      have hMsmall : ∀ᶠ n : ℕ in atTop, 3 * |cScale n - 1| < δ / 4 :=
        h_m_tendsto.eventually (isOpen_Iio.mem_nhds (by linarith : (0 : ℝ) < δ / 4))
      have hz_diff_norm : ∀ᶠ n : ℕ in atTop, ‖zc n - x‖ = η n := by
        filter_upwards [hη_pos] with n hηn
        have hsub : zc n - x = Complex.I * (η n : ℂ) := by
          dsimp [zc]
          ring
        rw [hsub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hηn]
      have hdist_sc : ∀ t : ℝ, t ∈ Set.Icc (-2 : ℝ) 2 → δ ≤ |t - x.re| := by
        intro t ht
        rcases hr_out with hgt | hlt
        · have hδeq : δ = (x.re - 2) / 2 := by
            dsimp [δ]
            rw [if_pos hgt]
          have hneg : t - x.re < 0 := by linarith [ht.2]
          rw [abs_of_neg hneg, hδeq]
          linarith [ht.2]
        · have hδeq : δ = (-2 - x.re) / 2 := by
            dsimp [δ]
            rw [if_neg (by linarith : ¬ (2 : ℝ) < x.re)]
          have hnonneg : 0 ≤ t - x.re := by linarith [ht.1]
          rw [abs_of_nonneg hnonneg, hδeq]
          linarith [ht.1]
      filter_upwards [h_std, htrace_x, hWdiff_op_le, hspec_event] with
        ω hstdω htraceω hWdiffω hsep_event
      let mscx : ℂ :=
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleStieltjesTransform x
      have htrace_diff : Tendsto
          (fun n : ℕ => ‖mscx - normalizedResolventTrace ε x n ω‖)
          atTop (𝓝 (0 : ℝ)) := by
        have hconst : Tendsto (fun _ : ℕ => mscx) atTop (𝓝 mscx) := tendsto_const_nhds
        have h0 : Tendsto (fun n : ℕ => mscx - normalizedResolventTrace ε x n ω)
            atTop (𝓝 (0 : ℂ)) := by
          have h := hconst.sub htraceω
          simpa [mscx] using h
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp h0)
      let C1 : ℝ := 10 * δ⁻¹ * δ⁻¹
      let C2 : ℝ := 6 * δ⁻¹ * δ⁻¹
      have hB_tend : Tendsto
          (fun n : ℕ => (n : ℝ) ^ (-(1 / 8 : ℝ)) + C1 * η n
            + C2 * |cScale n - 1| + ‖mscx - normalizedResolventTrace ε x n ω‖)
          atTop (𝓝 (0 : ℝ)) := by
        have hηT : Tendsto (fun n : ℕ => C1 * η n) atTop (𝓝 (0 : ℝ)) := by
          simpa [η] using h_pow_half.const_mul C1
        have hcT := hcScale_abs_tendsto.const_mul C2
        have htail : Tendsto
            (fun n : ℕ => C1 * η n + C2 * |cScale n - 1|
              + ‖mscx - normalizedResolventTrace ε x n ω‖) atTop (𝓝 (0 : ℝ)) := by
          have h12 : Tendsto
              (fun n : ℕ => C1 * η n + C2 * |cScale n - 1|) atTop (𝓝 (0 : ℝ)) := by
            simpa using hηT.add hcT
          have h123 := h12.add htrace_diff
          simpa using h123
        have hboth := h_pow_eighth.add htail
        simpa [add_assoc] using hboth
      apply tendsto_zero_of_norm_bound hB_tend
      filter_upwards [hstdω, hWdiffω, hsep_event, hη_pos, hη_le_half,
        hη_le_domain, hMsmall, hz_diff_norm, eventually_ge_atTop 2] with
        n hstd_n hdiff_n hsep_n hηpos_n hηhalf_n hηdom_n hMsmall_n hznorm_n hn2
      have hn1 : 1 ≤ n := le_trans (by norm_num) hn2
      have hηnonneg : 0 ≤ η n := le_of_lt hηpos_n
      rcases resolvent_eNorm_bound (WComplex ε n ω) (hW_herm n ω) x δ hδpos hsep_n with
        ⟨hWux, hWbx⟩
      have hspecZ : ∀ j : Fin n,
          δ / 2 ≤ ‖((hW_herm n ω).eigenvalues j : ℂ) - zc n‖ := by
        intro j
        have htri : ‖(((hW_herm n ω).eigenvalues j : ℂ) - x)‖ ≤
            ‖(((hW_herm n ω).eigenvalues j : ℂ) - zc n)‖ + ‖zc n - x‖ := by
          have heq : (((hW_herm n ω).eigenvalues j : ℂ) - zc n) + (zc n - x) =
              ((hW_herm n ω).eigenvalues j : ℂ) - x := by ring
          rw [← heq]
          exact norm_add_le _ _
        linarith [hsep_n j, htri, hznorm_n, le_of_lt hηhalf_n]
      rcases resolvent_eNorm_bound (WComplex ε n ω) (hW_herm n ω) (zc n)
        (δ / 2) (half_pos hδpos) hspecZ with ⟨hWuz, hWbz⟩
      let Mdiff : ℝ := 3 * |cScale n - 1|
      have hMdiff_nonneg : 0 ≤ Mdiff := by positivity
      have hMdiff_small : Mdiff < δ / 4 := by simpa [Mdiff] using hMsmall_n
      have hinvδ_pos : 0 < δ⁻¹ := inv_pos.mpr hδpos
      have hKx_nonneg : 0 ≤ δ⁻¹ := le_of_lt hinvδ_pos
      have hq_lt_quarter : δ⁻¹ * Mdiff < 1 / 4 := by
        have h := mul_lt_mul_of_pos_left hMdiff_small hinvδ_pos
        have hc : δ⁻¹ * (δ / 4) = 1 / 4 := by
          field_simp [ne_of_gt hδpos]
        linarith [h, hc]
      have hmulx : δ⁻¹ * Mdiff < 1 := by linarith
      have hsumx : (WComplex ε n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ)) +
          (Wstd n ω - WComplex ε n ω) =
          Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ) := by abel
      rcases invertible_perturb (WComplex ε n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))
        (Wstd n ω - WComplex ε n ω) δ⁻¹ Mdiff hKx_nonneg hMdiff_nonneg hmulx
        hWux hWbx hdiff_n with ⟨hunit_sumx, hbound_sumx⟩
      have hWstd_ux : IsUnit (Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        simpa [hsumx] using hunit_sumx
      have hWstd_bx : ∀ y : Fin n → ℂ,
          eNorm (((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec y) ≤
            (δ⁻¹ / (1 - δ⁻¹ * Mdiff)) * eNorm y := by
        intro y
        simpa [hsumx] using hbound_sumx y
      have hdenx_pos : 0 < 1 - δ⁻¹ * Mdiff := by linarith
      have hKxstd_le : δ⁻¹ / (1 - δ⁻¹ * Mdiff) ≤ 2 * δ⁻¹ := by
        rw [div_le_iff₀ hdenx_pos]
        have hq_nonneg : 0 ≤ δ⁻¹ * Mdiff := mul_nonneg hKx_nonneg hMdiff_nonneg
        have hqbound : δ⁻¹ * (δ⁻¹ * Mdiff) < δ⁻¹ * (1 / 4) :=
          mul_lt_mul_of_pos_left hq_lt_quarter hinvδ_pos
        nlinarith
      have hKz_pos : 0 < (δ / 2)⁻¹ := inv_pos.mpr (half_pos hδpos)
      have hKz_nonneg : 0 ≤ (δ / 2)⁻¹ := le_of_lt hKz_pos
      have hq_lt_half : (δ / 2)⁻¹ * Mdiff < 1 / 2 := by
        have h := mul_lt_mul_of_pos_left hMdiff_small hKz_pos
        have hc : (δ / 2)⁻¹ * (δ / 4) = 1 / 2 := by
          field_simp [ne_of_gt hδpos]
          ring
        linarith [h, hc]
      have hmulz : (δ / 2)⁻¹ * Mdiff < 1 := by linarith
      have hsumz : (WComplex ε n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ)) +
          (Wstd n ω - WComplex ε n ω) =
          Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ) := by abel
      rcases invertible_perturb (WComplex ε n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ))
        (Wstd n ω - WComplex ε n ω) (δ / 2)⁻¹ Mdiff hKz_nonneg hMdiff_nonneg hmulz
        hWuz hWbz hdiff_n with ⟨hunit_sumz, hbound_sumz⟩
      have hWstd_uz : IsUnit (Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        simpa [hsumz] using hunit_sumz
      have hWstd_bz : ∀ y : Fin n → ℂ,
          eNorm (((Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec y) ≤
            ((δ / 2)⁻¹ / (1 - (δ / 2)⁻¹ * Mdiff)) * eNorm y := by
        intro y
        simpa [hsumz] using hbound_sumz y
      have hdenz_pos : 0 < 1 - (δ / 2)⁻¹ * Mdiff := by linarith
      have hKzstd_le : (δ / 2)⁻¹ / (1 - (δ / 2)⁻¹ * Mdiff) ≤ 4 * δ⁻¹ := by
        rw [div_le_iff₀ hdenz_pos]
        have hq_nonneg : 0 ≤ (δ / 2)⁻¹ * Mdiff := mul_nonneg hKz_nonneg hMdiff_nonneg
        have hqbound : (δ / 2)⁻¹ * ((δ / 2)⁻¹ * Mdiff) <
            (δ / 2)⁻¹ * (1 / 2) :=
          mul_lt_mul_of_pos_left hq_lt_half hKz_pos
        have hKz_le : (δ / 2)⁻¹ ≤ 2 * δ⁻¹ := by
          have hc : (δ / 2)⁻¹ = 2 * δ⁻¹ := by field_simp [ne_of_gt hδpos]
          linarith
        nlinarith
      let Kxstd : ℝ := δ⁻¹ / (1 - δ⁻¹ * Mdiff)
      let Kzstd : ℝ := (δ / 2)⁻¹ / (1 - (δ / 2)⁻¹ * Mdiff)
      have hKxstd_le' : Kxstd ≤ 2 * δ⁻¹ := by simpa [Kxstd] using hKxstd_le
      have hKzstd_le' : Kzstd ≤ 4 * δ⁻¹ := by simpa [Kzstd] using hKzstd_le
      have hKxstd_nonneg : 0 ≤ Kxstd :=
        div_nonneg hKx_nonneg (le_of_lt hdenx_pos)
      have hKzstd_nonneg : 0 ≤ Kzstd :=
        div_nonneg hKz_nonneg (le_of_lt hdenz_pos)
      have hWstd_bx' : ∀ y : Fin n → ℂ,
          eNorm (((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec y) ≤
            Kxstd * eNorm y := by
        intro y
        simpa [Kxstd] using hWstd_bx y
      have hWstd_bz' : ∀ y : Fin n → ℂ,
          eNorm (((Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec y) ≤
            Kzstd * eNorm y := by
        intro y
        simpa [Kzstd] using hWstd_bz y
      have hBAz : ∀ y : Fin n → ℂ,
          eNorm (((Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ)) -
            (Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))).mulVec y) ≤
            η n * eNorm y := by
        intro y
        have hm1 : (Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ)) -
            (Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ)) =
            x • (1 : Matrix (Fin n) (Fin n) ℂ) -
              zc n • (1 : Matrix (Fin n) (Fin n) ℂ) := by abel
        have hm2 : x • (1 : Matrix (Fin n) (Fin n) ℂ) -
            zc n • (1 : Matrix (Fin n) (Fin n) ℂ) =
            (x - zc n) • (1 : Matrix (Fin n) (Fin n) ℂ) :=
          (sub_smul x (zc n) (1 : Matrix (Fin n) (Fin n) ℂ)).symm
        rw [hm1, hm2, Matrix.smul_mulVec, Matrix.one_mulVec, eNorm_smul,
          norm_sub_rev, hznorm_n]
      have hsubxz := inv_sub_bound
        (Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))
        (Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ))
        Kxstd Kzstd (η n) hKxstd_nonneg hKzstd_nonneg hηnonneg
        hWstd_ux hWstd_uz hWstd_bx' hWstd_bz' hBAz
      have hKprod_le : Kxstd * Kzstd ≤ 8 * δ⁻¹ * δ⁻¹ := by
        have h2pos : 0 ≤ 2 * δ⁻¹ := mul_nonneg (by norm_num) hKx_nonneg
        have h1 := mul_le_mul hKxstd_le' hKzstd_le' hKzstd_nonneg h2pos
        calc
          Kxstd * Kzstd ≤ (2 * δ⁻¹) * (4 * δ⁻¹) := h1
          _ = 8 * δ⁻¹ * δ⁻¹ := by ring
      have hsubxz_le : ∀ y : Fin n → ℂ,
          eNorm (((((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) -
            ((Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).mulVec y)) ≤
            (8 * δ⁻¹ * δ⁻¹ * η n) * eNorm y := by
        intro y
        have h := hsubxz y
        have hcoeff := mul_le_mul_of_nonneg_right hKprod_le
          (mul_nonneg hηnonneg (eNorm_nonneg y))
        calc
          eNorm (((((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) -
            ((Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).mulVec y))
              ≤ Kxstd * η n * Kzstd * eNorm y := h
          _ = (Kxstd * Kzstd) * (η n * eNorm y) := by ring
          _ ≤ (8 * δ⁻¹ * δ⁻¹) * (η n * eNorm y) := hcoeff
          _ = (8 * δ⁻¹ * δ⁻¹ * η n) * eNorm y := by ring
      have hvunit : eNorm (v n) = (1 : ℝ) := unit_eNorm (v n) (hv n hn1)
      have hwunit : eNorm (w n) = (1 : ℝ) := unit_eNorm (w n) (hw n hn1)
      have hdiffStd_bound :
          ‖conjInner (w n)
            (((((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) -
              ((Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).mulVec (v n)))‖ ≤
            8 * δ⁻¹ * δ⁻¹ * η n := by
        have h1 := conjInner_eNorm_bound (w n)
          (((((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) -
            ((Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).mulVec (v n)))
        have h2 := hsubxz_le (v n)
        have h3 := mul_le_mul_of_nonneg_left h2 (eNorm_nonneg (w n))
        simpa [hwunit, hvunit] using le_trans h1 h3
      have hBAw : ∀ y : Fin n → ℂ,
          eNorm (((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ)) -
            (WComplex ε n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))).mulVec y) ≤
            Mdiff * eNorm y := by
        intro y
        have hm : (Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ)) -
            (WComplex ε n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ)) =
            Wstd n ω - WComplex ε n ω := by abel
        rw [hm]
        exact hdiff_n y
      have hsubW := inv_sub_bound
        (WComplex ε n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))
        (Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))
        δ⁻¹ Kxstd Mdiff hKx_nonneg hKxstd_nonneg hMdiff_nonneg
        hWux hWstd_ux hWbx hWstd_bx' hBAw
      have hWK_le : δ⁻¹ * Mdiff * Kxstd ≤
          6 * δ⁻¹ * δ⁻¹ * |cScale n - 1| := by
        have h := mul_le_mul_of_nonneg_left hKxstd_le'
          (mul_nonneg hKx_nonneg hMdiff_nonneg)
        have hm : δ⁻¹ * Mdiff * (2 * δ⁻¹) =
            6 * δ⁻¹ * δ⁻¹ * |cScale n - 1| := by
          dsimp [Mdiff]
          ring
        linarith [h, hm]
      have hsubW_le : ∀ y : Fin n → ℂ,
          eNorm (((((WComplex ε n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) -
            ((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).mulVec y)) ≤
            (6 * δ⁻¹ * δ⁻¹ * |cScale n - 1|) * eNorm y := by
        intro y
        have h := hsubW y
        have hcoeff := mul_le_mul_of_nonneg_right hWK_le (eNorm_nonneg y)
        calc
          eNorm (((((WComplex ε n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) -
            ((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).mulVec y))
              ≤ δ⁻¹ * Mdiff * Kxstd * eNorm y := h
          _ ≤ (6 * δ⁻¹ * δ⁻¹ * |cScale n - 1|) * eNorm y := hcoeff
      have hdiffW_bound :
          ‖conjInner (w n)
            (((((WComplex ε n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) -
              ((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).mulVec (v n)))‖ ≤
            6 * δ⁻¹ * δ⁻¹ * |cScale n - 1| := by
        have h1 := conjInner_eNorm_bound (w n)
          (((((WComplex ε n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) -
            ((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).mulVec (v n)))
        have h2 := hsubW_le (v n)
        have h3 := mul_le_mul_of_nonneg_left h2 (eNorm_nonneg (w n))
        simpa [hwunit, hvunit] using le_trans h1 h3
      let mscz : ℂ :=
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleStieltjesTransform (zc n)
      have hzre : (zc n).re = x.re := by simp [zc, him0]
      have hzim : (zc n).im = η n := by simp [zc, him0]
      have hdom_z : |(zc n).re| ≤ (19 : ℝ) / 2 ∧
          (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (zc n).im ∧
          (zc n).im ≤ (19 : ℝ) / 2 := by
        rw [hzre, hzim]
        exact ⟨hxre_le, le_rfl, hηdom_n⟩
      have hstdTerm_bound :
          ‖conjInner (w n)
            (((((Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) -
              mscz • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec (v n)))‖ ≤
            (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
        have hraw := hstd_n (zc n) hdom_z
        dsimp [mscz]
        simpa [Wstd, hmsc_def (zc n)] using hraw
      have hzsmall : ‖zc n - (x.re : ℂ)‖ < δ / 2 := by
        rw [← hx_eq, hznorm_n]
        exact hηhalf_n
      have hmsc_shift : ‖mscz - mscx‖ ≤ 2 * δ⁻¹ * δ⁻¹ * η n := by
        have hmd := hmsc_diff_bound x.re δ hδpos hdist_sc (zc n) hzsmall
        have hmd' : ‖mscz - mscx‖ ≤ (2 / δ ^ 2) * η n := by
          simpa [mscz, mscx, ← hx_eq, hznorm_n] using hmd
        have hcoef : (2 / δ ^ 2) * η n = (2 * δ⁻¹ * δ⁻¹) * η n := by
          field_simp [ne_of_gt hδpos]
        rw [hcoef] at hmd'
        simpa [mul_assoc] using hmd'
      have hCwv_le : ‖conjInner (w n) (v n)‖ ≤ (1 : ℝ) := by
        have hb := conjInner_eNorm_bound (w n) (v n)
        simpa [hwunit, hvunit] using hb
      have htrShift_bound :
          ‖(mscz - mscx) * conjInner (w n) (v n)‖ ≤
            2 * δ⁻¹ * δ⁻¹ * η n := by
        rw [norm_mul]
        have hbound_nonneg : 0 ≤ 2 * δ⁻¹ * δ⁻¹ * η n :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hKx_nonneg) hKx_nonneg) hηnonneg
        have h := mul_le_mul hmsc_shift hCwv_le (norm_nonneg _) hbound_nonneg
        simpa using h
      have htraceEnd_bound :
          ‖(mscx - normalizedResolventTrace ε x n ω) * conjInner (w n) (v n)‖ ≤
            ‖mscx - normalizedResolventTrace ε x n ω‖ := by
        rw [norm_mul]
        have hnon := norm_nonneg (mscx - normalizedResolventTrace ε x n ω)
        have h := mul_le_mul_of_nonneg_left hCwv_le hnon
        simpa using h
      let stdTerm : ℂ := conjInner (w n)
        (((((Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) -
          mscz • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec (v n)))
      let trShift : ℂ := (mscz - mscx) * conjInner (w n) (v n)
      let diffStd : ℂ := conjInner (w n)
        (((((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) -
          ((Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).mulVec (v n)))
      let diffW : ℂ := conjInner (w n)
        (((((WComplex ε n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) -
          ((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).mulVec (v n)))
      let endTerm : ℂ :=
        (mscx - normalizedResolventTrace ε x n ω) * conjInner (w n) (v n)
      have hstdTerm_bound' : ‖stdTerm‖ ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
        simpa [stdTerm] using hstdTerm_bound
      have htrShift_bound' : ‖trShift‖ ≤ 2 * δ⁻¹ * δ⁻¹ * η n := by
        simpa [trShift] using htrShift_bound
      have hdiffStd_bound' : ‖diffStd‖ ≤ 8 * δ⁻¹ * δ⁻¹ * η n := by
        simpa [diffStd] using hdiffStd_bound
      have hdiffW_bound' : ‖diffW‖ ≤ 6 * δ⁻¹ * δ⁻¹ * |cScale n - 1| := by
        simpa [diffW] using hdiffW_bound
      have hend_bound' : ‖endTerm‖ ≤ ‖mscx - normalizedResolventTrace ε x n ω‖ := by
        simpa [endTerm] using htraceEnd_bound
      have hdecomp :
          conjInner (w n) ((resolventMatrix ε x n ω).mulVec (v n))
            - normalizedResolventTrace ε x n ω * conjInner (w n) (v n)
          = stdTerm + trShift + diffStd + diffW + endTerm := by
        have hstd_eq : stdTerm =
            conjInner (w n)
              ((((Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec (v n)))
              - mscz * conjInner (w n) (v n) := by
          dsimp [stdTerm]
          rw [Matrix.sub_mulVec, conjInner_sub_right, conjInner_smul_one_mulVec]
        have hdiffStd_eq : diffStd =
            conjInner (w n)
              ((((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec (v n)))
              - conjInner (w n)
                ((((Wstd n ω - zc n • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec (v n))) := by
          dsimp [diffStd]
          rw [conjInner_sub_mulVec]
        have hdiffW_eq : diffW =
            conjInner (w n)
              ((((WComplex ε n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec (v n)))
              - conjInner (w n)
                ((((Wstd n ω - x • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec (v n))) := by
          dsimp [diffW]
          rw [conjInner_sub_mulVec]
        dsimp [resolventMatrix, normalizedResolventTrace]
        rw [hstd_eq, hdiffStd_eq, hdiffW_eq]
        dsimp [trShift, endTerm, normalizedResolventTrace, resolventMatrix]
        ring_nf
      have htri : ‖stdTerm + trShift + diffStd + diffW + endTerm‖ ≤
          ‖stdTerm‖ + ‖trShift‖ + ‖diffStd‖ + ‖diffW‖ + ‖endTerm‖ := by
        have a1 := norm_add_le (stdTerm + trShift + diffStd + diffW) endTerm
        have a2 := norm_add_le (stdTerm + trShift + diffStd) diffW
        have a3 := norm_add_le (stdTerm + trShift) diffStd
        have a4 := norm_add_le stdTerm trShift
        linarith
      have hC1 : (2 * δ⁻¹ * δ⁻¹ * η n) + (8 * δ⁻¹ * δ⁻¹ * η n) = C1 * η n := by
        dsimp [C1]
        ring
      have hC2 : 6 * δ⁻¹ * δ⁻¹ * |cScale n - 1| = C2 * |cScale n - 1| := by
        dsimp [C2]
      have hsum_le : ‖stdTerm‖ + ‖trShift‖ + ‖diffStd‖ + ‖diffW‖ + ‖endTerm‖ ≤
          (n : ℝ) ^ (-(1 / 8 : ℝ)) + C1 * η n
            + C2 * |cScale n - 1| + ‖mscx - normalizedResolventTrace ε x n ω‖ := by
        linarith [hstdTerm_bound', htrShift_bound', hdiffStd_bound',
          hdiffW_bound', hend_bound', hC1, hC2]
      calc
        ‖conjInner (w n) ((resolventMatrix ε x n ω).mulVec (v n))
            - normalizedResolventTrace ε x n ω * conjInner (w n) (v n)‖
            = ‖stdTerm + trShift + diffStd + diffW + endTerm‖ := by rw [hdecomp]
        _ ≤ ‖stdTerm‖ + ‖trShift‖ + ‖diffStd‖ + ‖diffW‖ + ‖endTerm‖ := htri
        _ ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) + C1 * η n
            + C2 * |cScale n - 1| + ‖mscx - normalizedResolventTrace ε x n ω‖ := hsum_le
  /- @proof-region region.target-node.session.aa205e1464575950 end -/

end Statlib.Imported

