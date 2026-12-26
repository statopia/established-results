import Lean
import ProverJobs.job_paper_60816a0e092e4629ad52d77e8fde58da.Vocabulary
import ProverJobs.job_paper_60816a0e092e4629ad52d77e8fde58da.Base
import ProverJobs.job_paper_60816a0e092e4629ad52d77e8fde58da.ProvedNodes.Node_1040578658_0dac8212_064780ef
import ProverJobs.job_paper_60816a0e092e4629ad52d77e8fde58da.ProvedNodes.Node_2488088630_8de97823_097e9ce6
import ProverJobs.job_paper_60816a0e092e4629ad52d77e8fde58da.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported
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
theorem fixed_cutoff_spectral_limit_cea8d89d : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (σ : ℝ) (hσ : 0 < σ)
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : iIndepFun (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_ident : ∀ p : UpperTriIndex,
      IdentDistrib (upperTriX ε p) (upperTriX ε ⟨(0, 1), by norm_num⟩) μ μ)
    (hε_memLp : ∀ p : UpperTriIndex,
      MemLp (upperTriX ε p) (4 : ENNReal) μ)
    (hε_mean : ∀ p : UpperTriIndex, ∫ ω, upperTriX ε p ω ∂μ = 0)
    (L : ℕ) (hL : 0 < sL μ ε L),
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun n : ℕ =>
          matrixSpectralNorm
            (hermitianNoiseMatrix ε n ω -
              hermitianNoiseMatrix (truncatedArray μ ε σ L) n ω))
        atTop (𝓝 (2 * tauL μ ε σ L)) := by
  /- @proof-region region.target-node.session.2f7264c57af1a011 begin -/
  intro Ω _ μ _ σ hσ ε hε_meas hε_indep hε_ident hε_memLp hε_mean L hL
  classical
  let T : ℕ → ℕ → Ω → ℝ := truncatedArray μ ε σ L
  let δ : ℕ → ℕ → Ω → ℝ := fun k l ω => ε k l ω - T k l ω
  let φ : ℝ → ℂ := fun x => Complex.I * ((x - epsScaled μ ε σ L x : ℝ) : ℂ)
  let X : ℕ → ℕ → Ω → ℂ := fun k l ω => if k < l then φ (ε k l ω) else 0
  have hTprops := truncated_array_properties_0dac8212 σ hσ ε hε_meas hε_indep hε_ident L hL
  rcases hTprops with ⟨hT_indep, hT_ident, hT_bdd, hT_mean, hT_second⟩
  have htruncBasis_meas : Measurable (truncBasis L) := by
    unfold truncBasis
    exact Measurable.ite (isClosed_le continuous_abs continuous_const).measurableSet
      measurable_id measurable_const
  have hscale_meas : Measurable (fun x : ℝ => epsScaled μ ε σ L x) := by
    unfold epsScaled epsHat
    exact (htruncBasis_meas.sub measurable_const).const_mul (σ / sL μ ε L)
  have hφ_meas : Measurable φ := by
    unfold φ
    have hreal : Measurable (fun x : ℝ => x - epsScaled μ ε σ L x) :=
      measurable_id.sub hscale_meas
    exact (continuous_const.mul Complex.continuous_ofReal).measurable.comp hreal
  have hX_meas : ∀ k l : ℕ, Measurable (X k l) := by
    intro k l
    by_cases hkl : k < l
    · let p : UpperTriIndex := ⟨(k, l), hkl⟩
      have hεkl : Measurable (fun ω => ε k l ω) := by
        simpa [upperTriX] using hε_meas p
      have hcomp : Measurable (fun ω => φ (ε k l ω)) := hφ_meas.comp hεkl
      simpa [X, hkl] using hcomp
    · simp [X, hkl]
  let p0 : UpperTriIndex := ⟨(0, 1), by norm_num⟩
  have hX_strict : ∀ p : UpperTriIndex,
      (fun ω => X p.1.1 p.1.2 ω) = φ ∘ upperTriX ε p := by
    intro p
    funext ω
    simp [Function.comp_def, X, upperTriX, p.2]
  have hX_indep : iIndepFun (fun p : UpperTriIndex => X p.1.1 p.1.2) μ := by
    have hcomp := hε_indep.comp (fun _ : UpperTriIndex => φ) (fun _ => hφ_meas)
    have hfun : (fun p : UpperTriIndex => X p.1.1 p.1.2) =
        (fun p : UpperTriIndex => φ ∘ upperTriX ε p) := by
      funext p
      exact hX_strict p
    rw [hfun]
    exact hcomp
  have hX_ident : ∀ p q : UpperTriIndex,
      IdentDistrib (fun ω => X p.1.1 p.1.2 ω) (fun ω => X q.1.1 q.1.2 ω) μ μ := by
    intro p q
    have hp0 : IdentDistrib (φ ∘ upperTriX ε p) (φ ∘ upperTriX ε p0) μ μ :=
      (hε_ident p).comp hφ_meas
    have hq0 : IdentDistrib (φ ∘ upperTriX ε q) (φ ∘ upperTriX ε p0) μ μ :=
      (hε_ident q).comp hφ_meas
    have hpq : IdentDistrib (φ ∘ upperTriX ε p) (φ ∘ upperTriX ε q) μ μ :=
      hp0.trans hq0.symm
    simpa [hX_strict] using hpq
  have hT_meas : ∀ p : UpperTriIndex, Measurable (upperTriX T p) := by
    intro p
    have hcomp := hscale_meas.comp (hε_meas p)
    simpa [T, upperTriX, truncatedArray] using hcomp
  have hT_integrable : ∀ p : UpperTriIndex, Integrable (upperTriX T p) μ := by
    intro p
    exact Integrable.of_bound (hT_meas p).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using hT_bdd.2 p ω)
  have hT_memLp4 : ∀ p : UpperTriIndex, MemLp (upperTriX T p) (4 : ENNReal) μ := by
    intro p
    exact MemLp.of_bound (hT_meas p).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using hT_bdd.2 p ω)
  have hX_mean : ∀ p : UpperTriIndex,
      ∫ ω, X p.1.1 p.1.2 ω ∂μ = 0 := by
    intro p
    have hε_int_p : Integrable (upperTriX ε p) μ :=
      (hε_memLp p).integrable (by norm_num : (1 : ENNReal) ≤ (4 : ENNReal))
    calc
      ∫ ω, X p.1.1 p.1.2 ω ∂μ
          = ∫ ω, Complex.I * (((upperTriX ε p ω - upperTriX T p ω : ℝ) : ℂ)) ∂μ := by
            apply integral_congr_ae
            filter_upwards with ω
            simp [X, φ, upperTriX, T, truncatedArray, p.2]
      _ = Complex.I * ∫ ω, (((upperTriX ε p ω - upperTriX T p ω : ℝ) : ℂ)) ∂μ := by
            rw [integral_const_mul]
      _ = Complex.I * (((∫ ω, upperTriX ε p ω ∂μ -
              ∫ ω, upperTriX T p ω ∂μ : ℝ) : ℂ)) := by
            rw [integral_complex_ofReal, integral_sub hε_int_p (hT_integrable p)]
      _ = 0 := by
            rw [hε_mean p, hT_mean p]
            norm_num
  have hX_second : ∀ p : UpperTriIndex,
      ∫ ω, ‖X p.1.1 p.1.2 ω‖ ^ 2 ∂μ = (tauL μ ε σ L) ^ 2 := by
    intro p
    have hnorm_meas : Measurable (fun z : ℂ => ‖z‖ ^ 2) :=
      (continuous_norm.pow 2).measurable
    have hnorm_ident : IdentDistrib (fun ω => ‖X p.1.1 p.1.2 ω‖ ^ 2)
        (fun ω => ‖X p0.1.1 p0.1.2 ω‖ ^ 2) μ μ :=
      (hX_ident p p0).comp hnorm_meas
    have hq_nonneg : 0 ≤ ∫ ω, (ε 0 1 ω - epsScaled μ ε σ L (ε 0 1 ω)) ^ 2 ∂μ :=
      integral_nonneg (fun ω => sq_nonneg _)
    have htau_sq : (tauL μ ε σ L) ^ 2 =
        ∫ ω, (ε 0 1 ω - epsScaled μ ε σ L (ε 0 1 ω)) ^ 2 ∂μ := by
      unfold tauL
      exact Real.sq_sqrt hq_nonneg
    rw [hnorm_ident.integral_eq, htau_sq]
    apply integral_congr_ae
    filter_upwards with ω
    simp [p0, X, φ, upperTriX, T, truncatedArray]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hX_fourth : ∀ p : UpperTriIndex,
      Integrable (fun ω => ‖X p.1.1 p.1.2 ω‖ ^ 4) μ := by
    intro p
    have hdiff_memLp := (hε_memLp p).sub (hT_memLp4 p)
    have hint := hdiff_memLp.integrable_norm_pow (p := 4) (by norm_num)
    apply hint.congr
    filter_upwards with ω
    simp [X, φ, upperTriX, T, truncatedArray, p.2, Complex.norm_real, Real.norm_eq_abs]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let W : ∀ (n : ℕ) (ω : Ω), Matrix (Fin n) (Fin n) ℂ :=
    fun n ω => hermitianNoiseMatrix δ n ω
  have hW_entry : ∀ (n : ℕ) (ω : Ω) (i j : Fin n), (i : ℕ) < (j : ℕ) →
      W n ω i j = X i.val j.val ω / (Real.sqrt (n : ℝ) : ℂ) := by
    intro n ω i j hij
    have hijFin : i < j := hij
    simp [W, hermitianNoiseMatrix, skewNoiseMatrix, hijFin, X, φ, δ, T, truncatedArray]
  have hW_conj : ∀ (n : ℕ) (ω : Ω) (i j : Fin n),
      W n ω j i = star (W n ω i j) := by
    intro n ω i j
    by_cases hij : (i : ℕ) < (j : ℕ)
    · have hijFin : i < j := hij
      have hjiFin : ¬ j < i := by intro h; omega
      simp [W, hermitianNoiseMatrix, skewNoiseMatrix, hijFin, hjiFin, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I]
    · by_cases hji : (j : ℕ) < (i : ℕ)
      · have hijFin : ¬ i < j := by intro h; exact hij h
        have hjiFin : j < i := hji
        simp [W, hermitianNoiseMatrix, skewNoiseMatrix, hijFin, hjiFin, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_I]
      · have hval : i = j := Fin.ext (by omega)
        subst hval
        simp [W, hermitianNoiseMatrix, skewNoiseMatrix]
  have hW_diag : ∀ (n : ℕ) (ω : Ω) (i : Fin n), W n ω i i = 0 := by
    intro n ω i
    simp [W, hermitianNoiseMatrix, skewNoiseMatrix]
  have hdiff_eq : ∀ (n : ℕ) (ω : Ω),
      hermitianNoiseMatrix ε n ω - hermitianNoiseMatrix T n ω = W n ω := by
    intro n ω
    ext i j
    simp only [W, hermitianNoiseMatrix, Matrix.sub_apply, Matrix.of_apply, skewNoiseMatrix, δ]
    split_ifs <;> push_cast <;> ring
  have hray_norm : ∀ (n : ℕ) (hn : 1 ≤ n) (ω : Ω),
      sSup {lam : ℝ | ∃ z : Fin n → ℂ, (∑ i : Fin n, ‖z i‖ ^ 2) = 1 ∧
        lam = (∑ i : Fin n,
          (star (z i) * ∑ j : Fin n, W n ω i j * z j)).re} =
      matrixSpectralNorm
        (hermitianNoiseMatrix ε n ω - hermitianNoiseMatrix T n ω) := by
    intro n hn ω
    rw [hdiff_eq n ω]
    let M : Matrix (Fin n) (Fin n) ℂ := W n ω
    let A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) M
    let R : Set ℝ := {lam : ℝ | ∃ z : Fin n → ℂ, (∑ i : Fin n, ‖z i‖ ^ 2) = 1 ∧
      lam = (∑ i : Fin n, (star (z i) * ∑ j : Fin n, M i j * z j)).re}
    let E : Set ℝ := {r : ℝ | ∃ v : Fin n → ℂ, v ≠ 0 ∧ M.mulVec v = (r : ℂ) • v}
    let lamR : ℝ := sSup E
    change sSup R = matrixSpectralNorm M
    have hskew := skew_hermitian_norm_eigenvalue_8de97823 δ n hn ω
    obtain ⟨hHerm, hconjM, heigreal, heigsym, hnonneg, hmax, habsmax, hnorm_eq⟩ := hskew
    have hA_apply : ∀ z : Fin n → ℂ, (A (WithLp.toLp 2 z)).ofLp = M.mulVec z := by
      intro z
      simp [A, Matrix.toEuclideanLin_apply]
    have hray_as_inner : ∀ z : Fin n → ℂ,
        (∑ i : Fin n, (star (z i) * ∑ j : Fin n, M i j * z j)).re =
          (inner ℂ (WithLp.toLp 2 z) (A (WithLp.toLp 2 z))).re := by
      intro z
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [WithLp.ofLp_toLp]
      rw [hA_apply z]
      congr 1
      simp only [dotProduct, Matrix.mulVec]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    have hbound : ∀ lam ∈ R, lam ≤ matrixSpectralNorm M := by
      rintro lam ⟨z, hzsum, rfl⟩
      let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 z
      have hx_sq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [x] using hzsum
      rw [hray_as_inner z]
      have hcs : ‖inner ℂ x (A x)‖ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm x (A x)
      have hop : ‖A x‖ ≤ ‖A‖ * ‖x‖ := ContinuousLinearMap.le_opNorm A x
      have hineq : ‖inner ℂ x (A x)‖ ≤ ‖A‖ := by
        calc
          ‖inner ℂ x (A x)‖ ≤ ‖x‖ * ‖A x‖ := hcs
          _ ≤ ‖x‖ * (‖A‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left hop (norm_nonneg x)
          _ = ‖A‖ * ‖x‖ ^ 2 := by ring
          _ = ‖A‖ := by rw [hx_sq, mul_one]
      calc
        (inner ℂ x (A x)).re ≤ ‖inner ℂ x (A x)‖ := Complex.re_le_norm _
        _ ≤ ‖A‖ := hineq
        _ = matrixSpectralNorm M := rfl
    have hmemE : lamR ∈ E := hmax.1
    rcases hmemE with ⟨v, hvne, hveig⟩
    let xv : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
    have hxv_ne : xv ≠ 0 := by
      intro hxv0
      apply hvne
      have := congrArg WithLp.ofLp hxv0
      simpa [xv] using this
    have hxv_sq : ‖xv‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have hxv_pos : 0 < ‖xv‖ := norm_pos_iff.mpr hxv_ne
    let c : ℂ := ((‖xv‖⁻¹ : ℝ) : ℂ)
    let z : Fin n → ℂ := fun i => c * v i
    have hsum_z : ∑ i : Fin n, ‖z i‖ ^ 2 = 1 := by
      have hfactor : ∑ i : Fin n, ‖z i‖ ^ 2 =
          (‖xv‖⁻¹) ^ 2 * ∑ i : Fin n, ‖v i‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [z, c, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hsinv : |‖xv‖⁻¹| = ‖xv‖⁻¹ :=
          abs_of_nonneg (inv_nonneg.mpr (le_of_lt hxv_pos))
        rw [hsinv]
        ring
      rw [hfactor, ← hxv_sq]
      change (‖xv‖⁻¹) ^ 2 * ‖xv‖ ^ 2 = 1
      field_simp [ne_of_gt hxv_pos]
    have hz_eig : M.mulVec z = (lamR : ℂ) • z := by
      have hmul : M.mulVec z = c • M.mulVec v := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, z]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hmul, hveig]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, z]
      ring
    let xz : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 z
    have hxz_sq : ‖xz‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [xz] using hsum_z
    have hA_eig : A xz = (lamR : ℂ) • xz := by
      apply WithLp.ofLp_injective
      rw [hA_apply z]
      change M.mulVec z = ((lamR : ℂ) • xz).ofLp
      rw [hz_eig]
      simp [xz]
    have hinner_re : (inner ℂ xz (A xz)).re = lamR := by
      rw [hA_eig, inner_smul_right, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hself : (inner ℂ xz xz).re = ‖xz‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) xz
      rw [hself, hxz_sq]
      simp
    have hmemR : lamR ∈ R := by
      refine ⟨z, hsum_z, ?_⟩
      rw [hray_as_inner z]
      exact hinner_re.symm
    have hbddR : BddAbove R := by
      refine ⟨matrixSpectralNorm M, ?_⟩
      intro lam hlam
      exact hbound lam hlam
    have hupper : sSup R ≤ matrixSpectralNorm M := by
      apply csSup_le ⟨lamR, hmemR⟩
      intro lam hlam
      exact hbound lam hlam
    have hnorm_eq' : matrixSpectralNorm M = lamR := hnorm_eq
    have hlower : matrixSpectralNorm M ≤ sSup R := by
      rw [hnorm_eq']
      exact le_csSup hbddR hmemR
    exact le_antisymm hupper hlower
  by_cases hτ0 : tauL μ ε σ L = 0
  · have hcoord_zero : ∀ p : UpperTriIndex,
        ∀ᵐ ω ∂μ, upperTriX ε p ω = upperTriX T p ω := by
      intro p
      let d : Ω → ℝ := fun ω => upperTriX ε p ω - upperTriX T p ω
      have hnorm_sq_eq : ∀ ω, ‖X p.1.1 p.1.2 ω‖ ^ 2 = d ω ^ 2 := by
        intro ω
        simp [X, φ, d, upperTriX, T, truncatedArray, p.2]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hint_eq : ∫ ω, ‖X p.1.1 p.1.2 ω‖ ^ 2 ∂μ = ∫ ω, d ω ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with ω
        exact hnorm_sq_eq ω
      have hd_int_zero : ∫ ω, d ω ^ 2 ∂μ = 0 := by
        rw [← hint_eq, hX_second p, hτ0]
        norm_num
      have hε2 : MemLp (upperTriX ε p) (2 : ENNReal) μ :=
        (hε_memLp p).mono_exponent (by norm_num)
      have hT2 : MemLp (upperTriX T p) (2 : ENNReal) μ :=
        (hT_memLp4 p).mono_exponent (by norm_num)
      have hd_mem : MemLp d (2 : ENNReal) μ := hε2.sub hT2
      have hnorm_int := hd_mem.integrable_norm_pow (p := 2) (by norm_num)
      have hd_sq_int : Integrable (fun ω => d ω ^ 2) μ := by
        apply hnorm_int.congr
        filter_upwards with ω
        simp [Real.norm_eq_abs, sq_abs]
      have hd_ae := (integral_eq_zero_iff_of_nonneg
        (fun ω => sq_nonneg (d ω)) hd_sq_int).mp hd_int_zero
      filter_upwards [hd_ae] with ω hω
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
    haveI : Countable UpperTriIndex := by
      change Countable {p : ℕ × ℕ // p.1 < p.2}
      infer_instance
    have hall_ae : ∀ᵐ ω ∂μ, ∀ p : UpperTriIndex,
        upperTriX ε p ω = upperTriX T p ω :=
      MeasureTheory.ae_all_iff.mpr hcoord_zero
    filter_upwards [hall_ae] with ω hωcoord
    have hδzero : ∀ k l : ℕ, k < l → δ k l ω = 0 := by
      intro k l hkl
      have hp : upperTriX ε ⟨(k, l), hkl⟩ ω = upperTriX T ⟨(k, l), hkl⟩ ω := hωcoord ⟨(k, l), hkl⟩
      have hp' : ε k l ω = T k l ω := by
        simpa [upperTriX] using hp
      simp [δ, hp']
    have hskew_zero : ∀ n : ℕ, skewNoiseMatrix δ n ω = 0 := by
      intro n
      ext i j
      simp only [Matrix.zero_apply, skewNoiseMatrix, Matrix.of_apply]
      split_ifs with hij hji
      · exact hδzero i.val j.val hij
      · simp [hδzero j.val i.val hji]
      · rfl
    have hmat_zero : ∀ n : ℕ,
        hermitianNoiseMatrix ε n ω - hermitianNoiseMatrix T n ω = 0 := by
      intro n
      rw [hdiff_eq n ω]
      change hermitianNoiseMatrix δ n ω = 0
      ext i j
      simp [hermitianNoiseMatrix, hskew_zero n]
    have hseq_zero : (fun n : ℕ =>
        matrixSpectralNorm
          (hermitianNoiseMatrix ε n ω -
            hermitianNoiseMatrix (truncatedArray μ ε σ L) n ω)) = fun _ : ℕ => (0 : ℝ) := by
      funext n
      rw [hmat_zero n]
      unfold matrixSpectralNorm
      rw [map_zero, norm_zero]
    rw [hseq_zero, hτ0]
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · have hτpos : 0 < tauL μ ε σ L := by
      exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hτ0)
    have hext := ext_z_d_bai_methodologies_in_spectral_analysis_of_6515c10a
      μ (tauL μ ε σ L) hτpos X hX_meas hX_indep hX_ident hX_mean hX_second hX_fourth
      W hW_entry hW_conj hW_diag
    filter_upwards [hext] with ω hω
    have hev : (fun n : ℕ => sSup {lam : ℝ | ∃ z : Fin n → ℂ,
        (∑ i : Fin n, ‖z i‖ ^ 2) = 1 ∧
        lam = (∑ i : Fin n,
          (star (z i) * ∑ j : Fin n, W n ω i j * z j)).re}) =ᶠ[atTop]
        (fun n : ℕ =>
          matrixSpectralNorm
            (hermitianNoiseMatrix ε n ω -
              hermitianNoiseMatrix (truncatedArray μ ε σ L) n ω)) := by
      refine eventually_atTop.mpr ⟨1, ?_⟩
      intro n hn
      dsimp only
      rw [hray_norm n hn ω]
    exact hω.congr' hev
  /- @proof-region region.target-node.session.2f7264c57af1a011 end -/

end Statlib.Imported

