import Statlib.RandomMatrix.MeasuresAreProbability
import Lean
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Vocabulary
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Base
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ProvedNodes.Node_2729479922_4afeb4b3_829ed5a1

namespace PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem fixed_parameter_comparison_6267bf37 : ∀ (W : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ)
    (hW : ∀ n : ℕ, 0 < n → (W n).IsHermitian)
    (r : (n : ℕ) → Fin n → ℝ)
    (hr : ∀ (n : ℕ) (i : Fin n), |r n i| ≤ 1)
    (v w : (n : ℕ) → EuclideanSpace ℂ (Fin n))
    (hv : ∀ n : ℕ, 0 < n → ‖v n‖ = 1)
    (hw : ∀ n : ℕ, 0 < n → ‖w n‖ = 1)
    (x : ℂ) (hx : x ∉ Complex.ofReal '' Set.Icc (-2 : ℝ) 2)
    (hxIm : 0 ≤ x.im) (L : ℝ) (hL : ‖x‖ + 1 < L),
    let d : ℝ := Metric.infDist x (Complex.ofReal '' Set.Icc (-2 : ℝ) 2)
    let B (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
      W n + ((Real.sqrt (n : ℝ))⁻¹ : ℝ) • Matrix.diagonal (fun i : Fin n => (r n i : ℂ))
    let a (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))
    let Wstd (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := a n • W n
    let D (n : ℕ) : Set ℂ := {z : ℂ |
      |z.re| ≤ L ∧ (n : ℝ) ^ (-(1 : ℝ) / 8) ≤ z.im ∧ z.im ≤ L}
    let R (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
      (A - z • 1)⁻¹
    let msc (z : ℂ) : ℂ :=
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    let err (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : ℂ :=
      (∑ i : Fin n, star (w n i) * ((R n A z).mulVec (fun j : Fin n => v n j)) i) -
        msc z * (∑ i : Fin n, star (w n i) * v n i)
    (∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W n)‖ ≤ 3 ∧
      (∀ (hn : 0 < n) (j : Fin n), d / 2 ≤ ‖((hW n hn).eigenvalues j : ℂ) - x‖) ∧
      (∀ q : ℂ, q ∈ spectrum ℂ (Wstd n) → d / 2 ≤ ‖q - x‖)) →
    (∀ eps : ℝ, 0 < eps → ∀ᶠ n : ℕ in atTop,
      ∀ z : ℂ, z ∈ D n → ‖err n (B n) z‖ ≤ eps) →
    Tendsto (fun n : ℕ => err n (W n) x) atTop (𝓝 (0 : ℂ)) := by
  /- @proof-region region.target-node.session.9ab5efaa3871f1d6 begin -/
  intro W hW r hr v w hv hw x hx hxIm L hL d B a Wstd D R msc err htail hlaw
  have hK : IsCompact (Complex.ofReal '' Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hd : 0 < d := by
    apply (hK.isClosed.notMem_iff_infDist_pos _).mp hx
    exact ⟨0, ⟨0, by norm_num, by simp⟩⟩
  let t (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 8)
  let z (n : ℕ) : ℂ := x + (t n : ℂ) * Complex.I
  have ht (n : ℕ) (hn : 0 < n) : 0 < t n := by
    dsimp [t]
    positivity
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := (1 : ℝ) / 8) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [t, neg_div] using h
  have hzdist (n : ℕ) (hn : 0 < n) : ‖z n - x‖ = t n := by
    have he : z n - x = (t n : ℂ) * Complex.I := by dsimp [z]; ring
    rw [he, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (ht n hn)]
  have hzim (n : ℕ) : (z n).im = x.im + t n := by
    simp [z, Complex.add_im, Complex.mul_im]
  have hzre (n : ℕ) : (z n).re = x.re := by
    simp [z, Complex.add_re, Complex.mul_re]
  have hD : ∀ᶠ n in atTop, z n ∈ D n := by
    have him := (abs_le.mp (Complex.abs_im_le_norm x)).2
    have htL := (tendsto_order.mp ht0).2 (L - x.im) (by linarith)
    filter_upwards [htL] with n hn
    change |(z n).re| ≤ L ∧ t n ≤ (z n).im ∧ (z n).im ≤ L
    rw [hzre, hzim]
    exact ⟨(Complex.abs_re_le_norm x).trans (by linarith), by linarith, by linarith⟩
  have hsmall : ∀ᶠ n in atTop, t n < d / 4 :=
    (tendsto_order.mp ht0).2 _ (by positivity)
  have hgapZ (n : ℕ) (hn : 0 < n) (hs : t n < d / 4)
      (hg : ∀ j : Fin n, d / 2 ≤ ‖((hW n hn).eigenvalues j : ℂ) - x‖) :
      ∀ j : Fin n, d / 4 ≤ ‖((hW n hn).eigenvalues j : ℂ) - z n‖ := by
    intro j
    have he : ((hW n hn).eigenvalues j : ℂ) - x =
        (((hW n hn).eigenvalues j : ℂ) - z n) + (z n - x) := by ring
    have h := norm_add_le (((hW n hn).eigenvalues j : ℂ) - z n) (z n - x)
    rw [← he, hzdist n hn] at h
    linarith [hg j]
  let P (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖
  have hPmul (n : ℕ) (A C : Matrix (Fin n) (Fin n) ℂ) : P n (A * C) ≤ P n A * P n C := by
    simp only [P, map_mul]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have hinvdiff (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℂ)
      (hS : S.det ≠ 0) (hT : T.det ≠ 0) :
      P n (S⁻¹ - T⁻¹) ≤ P n S⁻¹ * P n (T - S) * P n T⁻¹ := by
    have he : S⁻¹ - T⁻¹ = (S⁻¹ * (T - S)) * T⁻¹ := by
      rw [mul_sub, sub_mul, mul_assoc S⁻¹ T T⁻¹,
        Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hT), mul_one,
        Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS), one_mul]
    rw [he]
    exact (hPmul n _ _).trans (mul_le_mul_of_nonneg_right (hPmul n _ _) (norm_nonneg _))
  have hdiag (n : ℕ) (f : Fin n → ℂ) : P n (Matrix.diagonal f) = ‖f‖ := by
    exact Matrix.l2_opNorm_diagonal f
  have hB (n : ℕ) (hn : 0 < n) : (B n).IsHermitian := by
    apply (hW n hn).add
    rw [← Matrix.diagonal_smul]
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    change star (((Real.sqrt (n : ℝ))⁻¹ : ℝ) • (fun i : Fin n => (r n i : ℂ))) = _
    funext i
    change star (((Real.sqrt (n : ℝ))⁻¹ : ℝ) • (r n i : ℂ)) = _
    simp [Complex.real_smul]
  let p (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 2)
  have hpert (n : ℕ) : P n (B n - W n) ≤ p n := by
    have he : B n - W n = ((Real.sqrt (n : ℝ))⁻¹ : ℝ) •
        Matrix.diagonal (fun i : Fin n => (r n i : ℂ)) := by dsimp [B]; abel
    rw [he, ← Matrix.diagonal_smul, hdiag]
    apply (pi_norm_le_iff_of_nonneg (by dsimp [p]; positivity)).mpr
    intro i
    change ‖((Real.sqrt (n : ℝ))⁻¹ : ℝ) • (r n i : ℂ)‖ ≤ p n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), Complex.norm_real,
      Real.norm_eq_abs]
    have hnp : (0 : ℝ) ≤ n := by positivity
    dsimp only [p]
    rw [neg_div, Real.rpow_neg hnp, ← Real.sqrt_eq_rpow]
    simpa using mul_le_mul_of_nonneg_left (hr n i) (by positivity : 0 ≤ (Real.sqrt (n : ℝ))⁻¹)
  have hBres (n : ℕ) (hn : 0 < n) :
      (B n - z n • 1).det ≠ 0 ∧ P n (R n (B n) (z n)) ≤ (t n)⁻¹ := by
    have hh := hermitian_shift_inverse_4afeb4b3 n hn (B n) (hB n hn) (z n) (t n) (ht n hn)
      (by
        intro j
        have hi : (((hB n hn).eigenvalues j : ℂ) - z n).im = -(x.im + t n) := by
          simp [Complex.sub_im, hzim]
        have h := Complex.abs_im_le_norm (((hB n hn).eigenvalues j : ℂ) - z n)
        rw [hi, abs_neg, abs_of_nonneg (by linarith [ht n hn])] at h
        linarith)
    exact ⟨hh.1, hh.2.2⟩
  let c : ℝ := (d / 4)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let u (n : ℕ) : ℝ := (n : ℝ) ^ (-(3 : ℝ) / 8)
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := (3 : ℝ) / 8) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [u, neg_div] using h
  have hpt (n : ℕ) (hn : 0 < n) : p n * (t n)⁻¹ = u n := by
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hexp : -(1 : ℝ) / 2 + 1 / 8 = -(3 : ℝ) / 8 := by norm_num
    dsimp only [p, t, u]
    have he : -(1 : ℝ) / 8 = -((1 : ℝ) / 8) := by ring
    rw [he, Real.rpow_neg hnr.le, inv_inv, ← Real.rpow_add hnr, hexp]
  have hRxz : ∀ᶠ n in atTop,
      P n (R n (W n) x - R n (B n) (z n)) ≤ c * c * t n + c * u n := by
    filter_upwards [htail, hsmall] with n H hs
    have hn : 0 < n := by omega
    have hg := H.2.2.1 hn
    have hxW := hermitian_shift_inverse_4afeb4b3 n hn (W n) (hW n hn) x (d / 4)
      (by positivity) (fun j => (by linarith : d / 4 ≤ d / 2).trans (hg j))
    have hzW := hermitian_shift_inverse_4afeb4b3 n hn (W n) (hW n hn) (z n) (d / 4)
      (by positivity) (hgapZ n hn hs hg)
    have hzB := hBres n hn
    let S := W n - x • 1
    let T := W n - z n • 1
    let V := B n - z n • 1
    have hxbound : P n S⁻¹ ≤ c := hxW.2.2
    have hzbound : P n T⁻¹ ≤ c := hzW.2.2
    have hdiff : T - S = (x - z n) • 1 := by
      dsimp only [S, T]
      rw [sub_smul]
      abel
    have hshift : P n (T - S) ≤ t n := by
      haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      rw [hdiff]
      simp only [P, map_smul, map_one, norm_smul]
      rw [norm_sub_rev, hzdist n hn]
      simp
    have hA : P n (S⁻¹ - T⁻¹) ≤ c * c * t n := by
      calc
        _ ≤ P n S⁻¹ * P n (T - S) * P n T⁻¹ := hinvdiff n S T hxW.1 hzW.1
        _ ≤ c * t n * c := by gcongr
        _ = c * c * t n := by ring
    have hdiff' : V - T = B n - W n := by dsimp only [V, T]; abel
    have hC : P n (T⁻¹ - V⁻¹) ≤ c * u n := by
      calc
        _ ≤ P n T⁻¹ * P n (V - T) * P n V⁻¹ := hinvdiff n T V hzW.1 hzB.1
        _ ≤ c * p n * (t n)⁻¹ := by
          rw [hdiff']
          have hb : P n V⁻¹ ≤ (t n)⁻¹ := hzB.2
          gcongr
          exact hpert n
        _ = c * u n := by rw [mul_assoc, hpt n hn]
    change P n (S⁻¹ - V⁻¹) ≤ _
    have he : S⁻¹ - V⁻¹ = (S⁻¹ - T⁻¹) + (T⁻¹ - V⁻¹) := by abel
    rw [he]
    have he' : P n ((S⁻¹ - T⁻¹) + (T⁻¹ - V⁻¹)) ≤
        P n (S⁻¹ - T⁻¹) + P n (T⁻¹ - V⁻¹) := by
      simp only [P, map_add]
      exact norm_add_le _ _
    linarith
  let μ := Statlib.RandomMatrix.Vocabulary.semicircleMeasure
  letI : IsProbabilityMeasure μ := Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure
  have hsupp : ∀ᵐ s : ℝ ∂μ, s ∈ Set.Icc (-2 : ℝ) 2 := by
    rw [ae_iff]
    change μ (Set.Icc (-2 : ℝ) 2)ᶜ = 0
    unfold μ Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    rw [withDensity_apply _ isClosed_Icc.measurableSet.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (μ := volume) (s := (Set.Icc (-2 : ℝ) 2)ᶜ)
      isClosed_Icc.measurableSet.compl] with s hs
    have hs' : s < -2 ∨ 2 < s := by
      by_contra! hh
      exact hs ⟨hh.1, hh.2⟩
    have hs2 : 4 - s ^ 2 ≤ 0 := by rcases hs' with hh | hh <;> nlinarith
    simp [Statlib.RandomMatrix.Vocabulary.semicircleDensity, Real.sqrt_eq_zero_of_nonpos hs2]
  have hkernel (y : ℂ) : Measurable (fun s : ℝ => ((s : ℂ) - y)⁻¹) :=
    (Complex.measurable_ofReal.sub measurable_const).inv
  have hbK (s : ℝ) (hs : s ∈ Set.Icc (-2 : ℝ) 2) : d ≤ ‖(s : ℂ) - x‖ := by
    have h := Metric.infDist_le_dist_of_mem (x := x) (s := Complex.ofReal '' Set.Icc (-2 : ℝ) 2)
      (y := (s : ℂ)) ⟨s, hs, rfl⟩
    simpa only [Complex.dist_eq, norm_sub_rev x (s : ℂ)] using h
  let k : ℝ := (d / 2)⁻¹
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hmsc : ∀ᶠ n in atTop, ‖msc x - msc (z n)‖ ≤ k * k * t n := by
    filter_upwards [htail, hsmall] with n H hs
    have hn : 0 < n := by omega
    have hbx (s : ℝ) (hs : s ∈ Set.Icc (-2 : ℝ) 2) : d / 2 ≤ ‖(s : ℂ) - x‖ :=
      (by linarith : d / 2 ≤ d).trans (hbK s hs)
    have hbz (s : ℝ) (hs' : s ∈ Set.Icc (-2 : ℝ) 2) : d / 2 ≤ ‖(s : ℂ) - z n‖ := by
      have h := norm_add_le ((s : ℂ) - z n) (z n - x)
      have he : (s : ℂ) - z n + (z n - x) = (s : ℂ) - x := by ring
      rw [he, hzdist n hn] at h
      linarith [hbK s hs']
    have hbound (y : ℂ) (s : ℝ) (h : d / 2 ≤ ‖(s : ℂ) - y‖) :
        ‖((s : ℂ) - y)⁻¹‖ ≤ k := by
      rw [norm_inv]
      exact (inv_le_inv₀ (by linarith) (by positivity : 0 < d / 2)).mpr h
    have hi (y : ℂ) (hy : ∀ s ∈ Set.Icc (-2 : ℝ) 2, d / 2 ≤ ‖(s : ℂ) - y‖) :
        Integrable (fun s : ℝ => ((s : ℂ) - y)⁻¹) μ := by
      apply Integrable.of_bound (hkernel y).aestronglyMeasurable k
      filter_upwards [hsupp] with s h
      exact hbound y s (hy s h)
    change ‖(∫ s : ℝ, ((s : ℂ) - x)⁻¹ ∂μ) - (∫ s : ℝ, ((s : ℂ) - z n)⁻¹ ∂μ)‖ ≤ _
    rw [← integral_sub (hi x hbx) (hi (z n) hbz)]
    have hp : ∀ᵐ s : ℝ ∂μ, ‖((s : ℂ) - x)⁻¹ - ((s : ℂ) - z n)⁻¹‖ ≤ k * k * t n := by
      filter_upwards [hsupp] with s h
      have hnx : (s : ℂ) - x ≠ 0 := by
        intro he
        have hh := hbx s h
        rw [he, norm_zero] at hh
        linarith
      have hnz : (s : ℂ) - z n ≠ 0 := by
        intro he
        have hh := hbz s h
        rw [he, norm_zero] at hh
        linarith
      have he : ((s : ℂ) - x)⁻¹ - ((s : ℂ) - z n)⁻¹ =
          ((s : ℂ) - x)⁻¹ * ((s : ℂ) - z n)⁻¹ * (x - z n) := by
        field_simp
        <;> ring
      rw [he, norm_mul, norm_mul, norm_sub_rev x (z n), hzdist n hn]
      have h1 := hbound x s (hbx s h)
      have h2 := hbound (z n) s (hbz s h)
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (norm_nonneg _) hk) (ht n hn).le
    simpa [Measure.real] using norm_integral_le_of_norm_le_const hp
  have hinner (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
      (∑ i : Fin n, star (w n i) * (A.mulVec (fun j : Fin n => v n j)) i) =
        inner ℂ (w n) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (v n)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have ha : Matrix.toEuclideanCLM (𝕜 := ℂ) A (v n) =
        Matrix.toEuclideanLin A (v n) := by
      exact congrArg (fun f : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) => f (v n))
        (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A)
    rw [ha, Matrix.toEuclideanLin_apply]
    simp only [dotProduct]
    apply Finset.sum_congr rfl
    intro i hi
    change _ = (A.mulVec (v n).ofLp) i * star ((w n).ofLp i)
    exact mul_comm _ _
  have hinnerId (n : ℕ) : (∑ i : Fin n, star (w n i) * v n i) = inner ℂ (w n) (v n) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_comm _ _
  have herror (n : ℕ) (hn : 0 < n) :
      ‖err n (W n) x - err n (B n) (z n)‖ ≤
        P n (R n (W n) x - R n (B n) (z n)) + ‖msc x - msc (z n)‖ := by
    let A := R n (W n) x
    let C := R n (B n) (z n)
    change ‖((∑ i : Fin n, star (w n i) * (A.mulVec (fun j : Fin n => v n j)) i) -
      msc x * (∑ i : Fin n, star (w n i) * v n i)) -
      ((∑ i : Fin n, star (w n i) * (C.mulVec (fun j : Fin n => v n j)) i) -
      msc (z n) * (∑ i : Fin n, star (w n i) * v n i))‖ ≤ _
    rw [hinner n A, hinner n C, hinnerId]
    have he :
        (inner ℂ (w n) (Matrix.toEuclideanCLM (𝕜 := ℂ) A (v n)) - msc x * inner ℂ (w n) (v n)) -
        (inner ℂ (w n) (Matrix.toEuclideanCLM (𝕜 := ℂ) C (v n)) - msc (z n) * inner ℂ (w n) (v n)) =
        inner ℂ (w n) (Matrix.toEuclideanCLM (𝕜 := ℂ) (A - C) (v n)) -
          (msc x - msc (z n)) * inner ℂ (w n) (v n) := by
      rw [map_sub, ContinuousLinearMap.sub_apply, inner_sub_right, sub_mul]
      abel
    rw [he]
    have h1 : ‖inner ℂ (w n) (Matrix.toEuclideanCLM (𝕜 := ℂ) (A - C) (v n))‖ ≤ P n (A - C) := by
      have hi := norm_inner_le_norm (𝕜 := ℂ) (w n) (Matrix.toEuclideanCLM (𝕜 := ℂ) (A - C) (v n))
      have ho := (Matrix.toEuclideanCLM (𝕜 := ℂ) (A - C)).le_opNorm (v n)
      rw [hw n hn, one_mul] at hi
      rw [hv n hn, mul_one] at ho
      exact hi.trans ho
    have h2 : ‖inner ℂ (w n) (v n)‖ ≤ 1 := by
      simpa [hw n hn, hv n hn] using norm_inner_le_norm (𝕜 := ℂ) (w n) (v n)
    have h3 : ‖(msc x - msc (z n)) * inner ℂ (w n) (v n)‖ ≤ ‖msc x - msc (z n)‖ := by
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_left h2 (norm_nonneg (msc x - msc (z n)))
    exact (norm_sub_le _ _).trans (add_le_add h1 h3)
  have hrate : Tendsto (fun n => c * c * t n + c * u n + k * k * t n) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := c * c)).mul ht0
    have h2 := (tendsto_const_nhds (x := c)).mul hu0
    have h3 := (tendsto_const_nhds (x := k * k)).mul ht0
    simpa only [mul_zero, add_zero] using (h1.add h2).add h3
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hrate' := (tendsto_order.mp hrate).2 (ε / 2) (by positivity)
  filter_upwards [htail, hD, hRxz, hmsc, hrate', hlaw (ε / 2) (by positivity)] with
    n H Hdom HR Hm Hrate Hlaw
  have hn : 0 < n := by omega
  have he := herror n hn
  have hl := Hlaw (z n) Hdom
  have ht' := norm_sub_le (err n (W n) x - err n (B n) (z n)) (-err n (B n) (z n))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ht'
  rw [Complex.dist_eq, sub_zero]
  linarith
  /- @proof-region region.target-node.session.9ab5efaa3871f1d6 end -/

end Statlib.Imported

