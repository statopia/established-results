import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Vocabulary
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ProvedNodes.Node_1730264857_58f87722_963c6a8a
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ExternalNodes.Node_1504ef4c7d2642d28822

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb


open Filter MeasureTheory ProbabilityTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Statlib.Imported
open scoped Matrix.Norms.L2Operator

open Filter MeasureTheory ProbabilityTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem compact_uniform_compression_05524823 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (eps : SkewSpikeNoiseIndex → Ω → ℝ)
    (hMeasurable : ∀ p : SkewSpikeNoiseIndex, Measurable (eps p))
    (hIndependent : iIndepFun eps μ)
    (hIdentical : ∀ p q : SkewSpikeNoiseIndex, IdentDistrib (eps p) (eps q) μ μ)
    (hMean : ∀ p : SkewSpikeNoiseIndex, (∫ ω : Ω, eps p ω ∂μ) = 0)
    (hVariance : ∀ p : SkewSpikeNoiseIndex, variance (eps p) μ = 1)
    (hMoments : ∀ (p : SkewSpikeNoiseIndex) (k : ℕ), 0 < k →
      Integrable (fun ω : Ω => |eps p ω| ^ k) μ)
    (d : ℕ) (T : Matrix (Fin d) (Fin d) ℂ)
    (U : (n : ℕ) → Matrix (Fin n) (Fin d) ℂ)
    (hU : ∀ n : ℕ, max 1 d ≤ n → (U n).conjTranspose * U n = 1),
    let W (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
      skewSpikeTimesI ((Real.sqrt (n : ℝ))⁻¹ • skewSpikeNoise eps n ω)
    let O : Set ℂ := (Complex.ofReal '' Set.Icc (-2 : ℝ) 2)ᶜ
    let mSC (z : ℂ) : ℂ :=
      ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    let M (n : ℕ) (ω : Ω) (z : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
      (U n).conjTranspose * (W n ω - z • 1)⁻¹ * U n
    let F (n : ℕ) (ω : Ω) (z : ℂ) : ℂ := Matrix.det (1 + T * M n ω z)
    ∀ᵐ ω ∂μ, ∀ K : Set ℂ, IsCompact K → K ⊆ O →
      (∀ᶠ n : ℕ in atTop, Disjoint K (spectrum ℂ (W n ω))) ∧
      TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) => M n ω z)
        (fun z : ℂ => mSC z • (1 : Matrix (Fin d) (Fin d) ℂ)) atTop K ∧
      TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) => F n ω z)
        (fun z : ℂ => Matrix.det (1 + mSC z • T)) atTop K := by
  /- @proof-region region.target-node.session.b4e8b91837f8ff4c begin -/
  classical
  intro Ω _ μ _ eps hMeasurable hIndependent hIdentical hMean hVariance hMoments d T U hU
  intro W O mSC M F
  have hSkew (n : ℕ) (ω : Ω) (a b : Fin n) :
      ((Real.sqrt (n : ℝ))⁻¹ • skewSpikeNoise eps n ω) b a =
        -((Real.sqrt (n : ℝ))⁻¹ • skewSpikeNoise eps n ω) a b := by
    change (Real.sqrt (n : ℝ))⁻¹ * skewSpikeNoise eps n ω b a =
      -((Real.sqrt (n : ℝ))⁻¹ * skewSpikeNoise eps n ω a b)
    dsimp only [skewSpikeNoise]
    by_cases hab : a.val < b.val
    · simp [hab, Nat.not_lt_of_ge (Nat.le_of_lt hab)]
    · by_cases hba : b.val < a.val <;> simp [hab, hba]
  have hW (n : ℕ) (ω : Ω) : (W n ω).IsHermitian :=
    skewSpikeTimesI_isHermitian _ (hSkew n ω)
  have hInt (p : SkewSpikeNoiseIndex) : Integrable (eps p) μ := by
    apply (hMoments p 1 (by decide)).mono (hMeasurable p).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by simp [Real.norm_eq_abs])
  have hFourth (p : SkewSpikeNoiseIndex) : Integrable (fun ω => eps p ω ^ 4) μ := by
    apply (hMoments p 4 (by decide)).congr
    exact Filter.Eventually.of_forall (fun ω => (show Even (4 : ℕ) by decide).pow_abs (eps p ω))
  have hRank : ∀ ω : Ω, ∀ᶠ n : ℕ in atTop,
      (Module.finrank ℂ (LinearMap.range (W n ω - W n ω).mulVecLin) : ℤ) ≤ 0 := by
    intro ω
    exact Filter.Eventually.of_forall (fun n => by simp)
  have hBackground := normalized_spectral_background_58f87722 μ eps hMeasurable
    hIndependent hIdentical hInt hMean hVariance hFourth W hW 0 hRank
  let idx (n : ℕ) (p : PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported.SkewSpikeNoiseIndexAt n) :
      SkewSpikeNoiseIndex := ⟨(p.1.1.val, p.1.2.val), p.2⟩
  have hIdx (n : ℕ) : Function.Injective (idx n) := by
    intro p q hpq
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (congrArg (fun p : SkewSpikeNoiseIndex => p.1.1) hpq)
    · exact Fin.ext (congrArg (fun p : SkewSpikeNoiseIndex => p.1.2) hpq)
  let v (j : Fin d) (n : ℕ) : EuclideanSpace ℂ (Fin n) :=
    if max 1 d ≤ n then WithLp.toLp 2 (fun i => U n i j)
    else if hn : 0 < n then EuclideanSpace.single ⟨0, hn⟩ 1 else 0
  have hv (j : Fin d) (n : ℕ) (hn : 0 < n) : ‖v j n‖ = 1 := by
    by_cases h : max 1 d ≤ n
    · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
      rw [EuclideanSpace.norm_sq_eq]
      have hdiag := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => (A j j).re) (hU n h)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hdiag
      simp only [v, if_pos h]
      change (∑ i : Fin n, ‖U n i j‖ ^ 2) = (1 : ℝ) ^ 2
      simp only [Complex.sq_norm, one_pow]
      have hdiag' : Complex.reCLM (∑ i : Fin n, star (U n i j) * U n i j) =
          (1 : ℂ).re := by simpa only [Matrix.one_apply_eq] using hdiag
      rw [map_sum] at hdiag'
      change (∑ i : Fin n, (star (U n i j) * U n i j).re) = (1 : ℂ).re at hdiag'
      simpa [← Complex.normSq_eq_conj_mul_self] using hdiag'
    · simpa only [v, if_neg h, dif_pos hn, EuclideanSpace.norm_single, norm_one]
  have hWAt (n : ℕ) (ω : Ω) (a b : Fin n) :
      Complex.I * (PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported.skewSpikeNoiseAt
        n (fun p => eps (idx n p)) ω a b : ℂ) / (Real.sqrt (n : ℝ) : ℂ) = W n ω a b := by
    have hNoise : PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported.skewSpikeNoiseAt
        n (fun p => eps (idx n p)) ω a b = skewSpikeNoise eps n ω a b := by
      unfold PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported.skewSpikeNoiseAt skewSpikeNoise
      by_cases hab : a.val < b.val
      · have hab' : a < b := hab
        simp [hab, hab', idx]
      · have hab' : ¬ a < b := hab
        by_cases hba : b.val < a.val
        · have hba' : b < a := hba
          simp [hab, hab', hba, hba', idx]
        · have hba' : ¬ b < a := hba
          simp [hab, hab', hba, hba', idx]
    rw [hNoise]
    change _ = Complex.I * (((Real.sqrt (n : ℝ))⁻¹ * skewSpikeNoise eps n ω a b : ℝ) : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv]
    ring
  have hPoint (z : ℂ) (hz : z ∈ O) : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ => M n ω z) atTop (𝓝 (mSC z • (1 : Matrix (Fin d) (Fin d) ℂ))) := by
    have hIso (i j : Fin d) :=
      PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported.paper_890e1abc5f6f44b08ad0235c42a1ccae
        μ (fun n p => eps (idx n p)) (fun n p => hMeasurable (idx n p))
        (fun n => hIndependent.precomp (hIdx n))
        (fun n m p q => hIdentical (idx n p) (idx m q))
        (fun n p => hMean (idx n p)) (fun n p => hVariance (idx n p))
        (fun n p k => by
          by_cases hk : k = 0
          · subst k
            simp
          · exact hMoments (idx n p) k (Nat.pos_of_ne_zero hk))
        (v j) (v i) (hv j) (hv i) z hz
    filter_upwards [hBackground, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hIso i))] with ω hb hi
    change Filter.Tendsto (fun n => (M n ω z : Fin d → Fin d → ℂ)) atTop
      (𝓝 ((mSC z • (1 : Matrix (Fin d) (Fin d) ℂ)) : Fin d → Fin d → ℂ))
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    let G (n : ℕ) := (W n ω - z • 1)⁻¹
    let m (n : ℕ) := (n : ℂ)⁻¹ * (G n).trace
    let δ := (1 : Matrix (Fin d) (Fin d) ℂ) i j
    have hShift (n : ℕ) : (fun a b => Complex.I *
        (PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported.skewSpikeNoiseAt
          n (fun p => eps (idx n p)) ω a b : ℂ) / (Real.sqrt (n : ℝ) : ℂ)) = W n ω :=
      Matrix.ext (hWAt n ω)
    have hij := hi i j
    simp only [hShift] at hij
    have hm : Tendsto m atTop (𝓝 (mSC z)) := by
      apply (hb.2.2.2.2 z hz).congr'
      filter_upwards [hij.1] with n hn
      have hn' : z ∉ spectrum ℂ (W n ω) := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
        push_neg
        have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
        simpa only [neg_sub] using hu.neg
      change (if z ∈ spectrum ℂ (W n ω) then 0 else m n) = m n
      rw [if_neg hn']
    have hdiff : Tendsto (fun n => M n ω z i j - m n * δ) atTop (𝓝 0) := by
      apply hij.2.congr'
      filter_upwards [eventually_ge_atTop (max 1 d)] with n hn
      simp only [v, if_pos hn]
      change (∑ k : Fin n, star (U n k i) * ((G n).mulVec (fun l => U n l j)) k) -
        m n * (∑ k : Fin n, star (U n k i) * U n k j) = _
      have hδ : (∑ k : Fin n, star (U n k i) * U n k j) = δ := by
        simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using
          congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => A i j) (hU n hn)
      rw [hδ]
      simp only [M, G, Matrix.mul_assoc, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.mulVec, dotProduct]
    have hadd := hdiff.add (hm.mul (tendsto_const_nhds (x := δ)))
    simpa only [sub_add_cancel, zero_add, Matrix.smul_apply, smul_eq_mul, δ] using hadd
  have hO : IsOpen O := by
    exact ((isCompact_Icc.image Complex.continuous_ofReal).isClosed).isOpen_compl
  have hGap (K : Set ℂ) (hK : IsCompact K) (hKO : K ⊆ O) :
      ∃ a : ℝ, 0 < a ∧ ∀ ω : Ω, Tendsto (fun n : ℕ => ‖W n ω‖) atTop (𝓝 (2 : ℝ)) →
        ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, ∀ x ∈ spectrum ℂ (W n ω), a ≤ dist x z := by
    obtain ⟨b, hb, hbo⟩ := hK.exists_thickening_subset_open hO hKO
    refine ⟨b / 2, by positivity, ?_⟩
    intro ω hω
    filter_upwards [Metric.tendsto_nhds.mp hω (b / 2) (by positivity),
      eventually_ge_atTop (1 : ℕ)] with n hn hnpos z hz x hx
    haveI : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
    have hle := spectrum.norm_le_norm_of_mem hx
    have hrange := hx
    rw [(hW n ω).spectrum_eq_image_range] at hrange
    obtain ⟨r, _, rfl⟩ := hrange
    change ‖(r : ℂ)‖ ≤ ‖W n ω‖ at hle
    simp only [Complex.norm_real, Real.norm_eq_abs] at hle
    have hbound : |r| < 2 + b / 2 := by
      rw [Real.dist_eq, abs_lt] at hn
      linarith
    let t := max (-2 : ℝ) (min 2 r)
    have ht : t ∈ Set.Icc (-2 : ℝ) 2 := by
      constructor
      · exact le_max_left _ _
      · exact max_le (by norm_num) (min_le_left _ _)
    have htr : dist (t : ℂ) (r : ℂ) < b / 2 := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      rw [abs_lt] at hbound
      dsimp only [t]
      rcases le_total r (-2) with hr | hr
      · rw [min_eq_right (by linarith : r ≤ 2), max_eq_left hr]
        constructor <;> linarith
      · rcases le_total r 2 with hr' | hr'
        · rw [min_eq_right hr', max_eq_right hr]
          constructor <;> linarith
        · rw [min_eq_left hr', max_eq_right (by norm_num : (-2 : ℝ) ≤ 2)]
          constructor <;> linarith
    by_contra! hbad
    have hadd : dist (t : ℂ) (r : ℂ) + dist (r : ℂ) z < b := by
      calc
        _ < b / 2 + b / 2 := add_lt_add htr hbad
        _ = b := by ring
    have hmem : (t : ℂ) ∈ Metric.thickening b K :=
      Metric.mem_thickening_iff.mpr ⟨z, hz, (dist_triangle _ (r : ℂ) _).trans_lt hadd⟩
    exact hbo hmem ⟨t, ht, rfl⟩
  have hDetUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (hz : z ∉ spectrum ℂ A) :
      IsUnit (A - z • 1).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hz
    simpa only [neg_sub] using hz.neg
  have hIsoNorm {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℂ)
      (hB : B.conjTranspose * B = 1) : ‖B‖ ≤ 1 := by
    have h1 : ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => by simp)
    have hm := Matrix.l2_opNorm_conjTranspose_mul_self B
    rw [hB] at hm
    rw [hm] at h1
    nlinarith [norm_nonneg B]
  have hResolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
      (a : ℝ) (ha : 0 < a) (z : ℂ) (hz : ∀ x ∈ spectrum ℂ A, a ≤ dist x z) :
      ‖(A - z • 1)⁻¹‖ ≤ a⁻¹ := by
    let e := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hA.eigenvectorUnitary
    let s (i : Fin n) : ℂ := (hA.eigenvalues i : ℂ) - z
    have he : e (Matrix.diagonal s) = A - z • 1 := by
      have hd : Matrix.diagonal s = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) - z • 1 := by
        rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
        rfl
      rw [hd, map_sub]
      have hsm : e (z • (1 : Matrix (Fin n) (Fin n) ℂ)) = z • 1 := by simp
      rw [hsm]
      exact congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B - z • 1) hA.spectral_theorem.symm
    have hmem (i : Fin n) : (hA.eigenvalues i : ℂ) ∈ spectrum ℂ A := by
      rw [hA.spectrum_eq_image_range]
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
    have hs (i : Fin n) : a ≤ ‖s i‖ := by
      simpa only [dist_eq_norm, s] using hz _ (hmem i)
    have hz' : z ∉ spectrum ℂ A := by
      intro hz'
      have := hz z hz'
      simp only [dist_self] at this
      exact (not_le_of_gt ha) this
    have hei : (A - z • 1)⁻¹ = e (Matrix.diagonal (fun i => (s i)⁻¹)) := by
      have hmul : Matrix.diagonal s * Matrix.diagonal (fun i => (s i)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext i
        apply mul_inv_cancel₀
        intro hi
        simpa [hi, not_le_of_gt ha] using hs i
      have hmul' := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => e B) hmul
      simp only [map_mul, map_one, he] at hmul'
      calc
        _ = (A - z • 1)⁻¹ * 1 := by simp
        _ = (A - z • 1)⁻¹ * ((A - z • 1) * e (Matrix.diagonal (fun i => (s i)⁻¹))) :=
          congrArg (fun B => (A - z • 1)⁻¹ * B) hmul'.symm
        _ = _ := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ (hDetUnit A z hz'), one_mul]
    let B : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
    let D := Matrix.diagonal (fun i => (s i)⁻¹)
    have hB : ‖B‖ ≤ 1 := hIsoNorm B (Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.property)
    have hBt : ‖star B‖ ≤ 1 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
      exact hB
    have hD : ‖D‖ ≤ a⁻¹ := by
      rw [show D = Matrix.diagonal (fun i => (s i)⁻¹) from rfl, Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      rw [norm_inv]
      exact inv_anti₀ ha (hs i)
    rw [hei]
    change ‖B * D * star B‖ ≤ a⁻¹
    calc
      _ ≤ ‖B * D‖ * ‖star B‖ := norm_mul_le _ _
      _ ≤ ‖B * D‖ * 1 := mul_le_mul_of_nonneg_left hBt (norm_nonneg _)
      _ = ‖B * D‖ := mul_one _
      _ ≤ ‖B‖ * ‖D‖ := norm_mul_le _ _
      _ ≤ 1 * a⁻¹ := mul_le_mul hB hD (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hEqui (ω : Ω) (n : ℕ) (hn : max 1 d ≤ n) (a : ℝ) (ha : 0 < a)
      (z w : ℂ) (hz : ∀ x ∈ spectrum ℂ (W n ω), a ≤ dist x z)
      (hw : ∀ x ∈ spectrum ℂ (W n ω), a ≤ dist x w) :
      dist (M n ω z) (M n ω w) ≤ (a⁻¹ * a⁻¹) * dist z w := by
    let A := W n ω
    let B := U n
    let S (q : ℂ) : Matrix (Fin n) (Fin n) ℂ := A - q • 1
    let G (q : ℂ) := (S q)⁻¹
    have hu (q : ℂ) (hq : ∀ x ∈ spectrum ℂ A, a ≤ dist x q) : IsUnit (S q).det :=
      hDetUnit A q (fun hh => (not_le_of_gt ha) (by simpa using hq q hh))
    have hL : G z * S z = 1 := Matrix.nonsing_inv_mul _ (hu z hz)
    have hR : S w * G w = 1 := Matrix.mul_nonsing_inv _ (hu w hw)
    have hS : S w - S z = (z - w) • 1 := by
      dsimp only [S]
      rw [sub_smul]
      abel
    have hG : G z - G w = (z - w) • (G z * G w) := by
      calc
        _ = G z * (S w - S z) * G w := by
          rw [Matrix.mul_sub, Matrix.sub_mul, mul_assoc (G z) (S w), hR, mul_one, hL, one_mul]
        _ = _ := by rw [hS, Matrix.mul_smul, mul_one, Matrix.smul_mul]
    have hz' : ‖G z‖ ≤ a⁻¹ := hResolvent A (hW n ω) a ha z hz
    have hw' : ‖G w‖ ≤ a⁻¹ := hResolvent A (hW n ω) a ha w hw
    have hg : ‖G z - G w‖ ≤ (a⁻¹ * a⁻¹) * dist z w := by
      rw [hG, norm_smul, dist_eq_norm, mul_comm (a⁻¹ * a⁻¹)]
      exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul hz' hw' (norm_nonneg _) (by positivity))) (norm_nonneg _)
    have hb : ‖B‖ ≤ 1 := hIsoNorm B (hU n hn)
    have hbt : ‖B.conjTranspose‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
    rw [dist_eq_norm]
    change ‖B.conjTranspose * G z * B - B.conjTranspose * G w * B‖ ≤ _
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    calc
      _ ≤ ‖B.conjTranspose * (G z - G w)‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖B.conjTranspose * (G z - G w)‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (norm_nonneg (B.conjTranspose * (G z - G w)))
      _ ≤ ‖B.conjTranspose‖ * ‖G z - G w‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖G z - G w‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hbt (norm_nonneg (G z - G w))
      _ ≤ _ := hg
  let f (z : ℂ) : Matrix (Fin d) (Fin d) ℂ := mSC z • 1
  have hUniformLip (K : Set ℂ) (hK : IsCompact K) (hKO : K ⊆ O) :
      ∃ L : ℝ, 0 < L ∧
        (∀ ω : Ω, Tendsto (fun n : ℕ => ‖W n ω‖) atTop (𝓝 (2 : ℝ)) →
          ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, ∀ w ∈ K,
            dist (M n ω z) (M n ω w) ≤ L * dist z w) ∧
        (∀ z ∈ K, ∀ w ∈ K, dist (f z) (f w) ≤ L * dist z w) := by
    obtain ⟨a, ha, hgap⟩ := hGap K hK hKO
    refine ⟨a⁻¹ * a⁻¹, by positivity, ?_, ?_⟩
    · intro ω hb
      filter_upwards [hgap ω hb, eventually_ge_atTop (max 1 d)] with n hg hn z hz w hw
      exact hEqui ω n hn a ha z w (hg z hz) (hg w hw)
    · intro z hz w hw
      have hev : ∀ᵐ ω ∂μ,
          Tendsto (fun n => M n ω z) atTop (𝓝 (f z)) ∧
          Tendsto (fun n => M n ω w) atTop (𝓝 (f w)) ∧
          Tendsto (fun n : ℕ => ‖W n ω‖) atTop (𝓝 (2 : ℝ)) := by
        filter_upwards [hPoint z (hKO hz), hPoint w (hKO hw), hBackground] with ω h1 h2 hb
        exact ⟨h1, h2, hb.2.2.1⟩
      obtain ⟨ω, hz', hw', hb⟩ := hev.exists
      apply le_of_tendsto (hz'.dist hw')
      filter_upwards [hgap ω hb, eventually_ge_atTop (max 1 d)] with n hg hn
      exact hEqui ω n hn a ha z w (hg z hz) (hg w hw)
  let bulk : Set ℂ := Complex.ofReal '' Set.Icc (-2 : ℝ) 2
  have hbulk : IsClosed bulk := (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  let Kex (k : ℕ) : Set ℂ := Metric.closedBall 0 ((k : ℝ) + 1) ∩
    {z | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist z bulk}
  have hKex (k : ℕ) : IsCompact (Kex k) :=
    (ProperSpace.isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (Metric.continuous_infDist_pt bulk))
  have hKexO (k : ℕ) : Kex k ⊆ O := by
    intro z hz
    change z ∉ bulk
    intro hb
    have hle := Metric.infDist_le_dist_of_mem (x := z) hb
    rw [dist_self] at hle
    have hpos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    exact (not_le_of_gt hpos) (hz.2.trans hle)
  have hExhaust (K : Set ℂ) (hK : IsCompact K) (hKO : K ⊆ O) : ∃ k, K ⊆ Kex k := by
    obtain ⟨b, hb, hbo⟩ := hK.exists_thickening_subset_open hO hKO
    have hdist (z : ℂ) (hz : z ∈ K) : b ≤ Metric.infDist z bulk := by
      have hbne : bulk.Nonempty := ⟨0, ⟨0, by norm_num, by norm_num⟩⟩
      apply (Metric.le_infDist hbne).mpr
      intro w hw
      by_contra! hlt
      exact (hbo (Metric.mem_thickening_iff.mpr ⟨z, hz, by rwa [dist_comm]⟩)) hw
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
    obtain ⟨k, hk⟩ := exists_nat_ge (max R b⁻¹)
    have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hkR : R ≤ (k : ℝ) + 1 := (le_max_left _ _).trans (hk.trans hk1)
    have hkB : b⁻¹ ≤ (k : ℝ) + 1 := (le_max_right _ _).trans (hk.trans hk1)
    refine ⟨k, fun z hz => ⟨?_, ?_⟩⟩
    · exact Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp (hR hz)).trans hkR)
    · exact ((inv_le_comm₀ (by positivity) hb).mpr hkB).trans (hdist z hz)
  have hFixed (K : Set ℂ) (hK : IsCompact K) (hKO : K ⊆ O) :
      ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun n z => M n ω z) f atTop K := by
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense K
    haveI : Countable D := hDc.to_subtype
    have hAE : ∀ᵐ ω ∂μ, ∀ x : D, Tendsto (fun n => M n ω (x : K)) atTop (𝓝 (f (x : K))) :=
      ae_all_iff.mpr (fun x => hPoint (x : K) (hKO (x : K).property))
    obtain ⟨L, hL, heq, hf⟩ := hUniformLip K hK hKO
    filter_upwards [hAE, hBackground] with ω hp hb
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let δ := ε / (3 * L)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let balls (x : D) := Metric.ball ((x : K) : ℂ) δ
    have hcover : K ⊆ ⋃ x : D, balls x := by
      intro z hz
      obtain ⟨y, hy, hyd⟩ := hDd.exists_dist_lt (⟨z, hz⟩ : K) hδ
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball.mpr hyd⟩
    obtain ⟨S, hS⟩ := hK.elim_finite_subcover balls (fun _ => Metric.isOpen_ball) hcover
    have hfin : (S : Set D).Finite := S.finite_toSet
    have hclose : ∀ᶠ n : ℕ in atTop, ∀ x ∈ (S : Set D),
        dist (M n ω (x : K)) (f (x : K)) < ε / 3 :=
      (eventually_all_finite hfin).mpr (fun x _ => Metric.tendsto_nhds.mp (hp x) _ (by positivity))
    filter_upwards [heq ω hb.2.2.1, hclose] with n hn hc z hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hS hz)
    obtain ⟨hxS, hxball⟩ := Set.mem_iUnion.mp hx
    let y : ℂ := (x : K)
    have hy : y ∈ K := (x : K).property
    have hzy : dist z y < δ := Metric.mem_ball.mp hxball
    have hsmall : L * dist z y < ε / 3 := by
      calc
        _ < L * δ := mul_lt_mul_of_pos_left hzy hL
        _ = ε / 3 := by dsimp [δ]; field_simp
    have h₁ := (hf z hz y hy).trans_lt hsmall
    have h₂ : dist (f y) (M n ω y) < ε / 3 := by rw [dist_comm]; exact hc x hxS
    have h₃ : dist (M n ω y) (M n ω z) < ε / 3 := by
      rw [dist_comm]; exact (hn z hz y hy).trans_lt hsmall
    calc
      dist (f z) (M n ω z) ≤ dist (f z) (f y) + dist (f y) (M n ω z) := dist_triangle _ _ _
      _ ≤ dist (f z) (f y) + (dist (f y) (M n ω y) + dist (M n ω y) (M n ω z)) :=
        add_le_add_right (dist_triangle _ _ _) _
      _ < ε := by linarith only [h₁, h₂, h₃]
  have hall := ae_all_iff.mpr (fun k : ℕ => hFixed (Kex k) (hKex k) (hKexO k))
  filter_upwards [hBackground, hall] with ω hb huc
  intro K hK hKO
  obtain ⟨a, ha, hg⟩ := hGap K hK hKO
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hg ω hb.2.2.1] with n hn
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact (not_le_of_gt ha) (by simpa only [dist_self] using hn z hz z hz')
  · obtain ⟨k, hk⟩ := hExhaust K hK hKO
    exact (huc k).mono hk
  · obtain ⟨k, hk⟩ := hExhaust K hK hKO
    have hM : TendstoUniformlyOn (fun n z => M n ω z) f atTop K := (huc k).mono hk
    obtain ⟨L, hL, _, hLip⟩ := hUniformLip K hK hKO
    have hf : ContinuousOn f K :=
      (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL.le⟩) hLip).continuousOn
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin d) (Fin d) ℂ)).mp
      (hK.image_of_continuousOn hf).isBounded
    let B : Set (Matrix (Fin d) (Fin d) ℂ) := Metric.closedBall 0 (R + 1)
    let g (A : Matrix (Fin d) (Fin d) ℂ) : ℂ := (1 + T * A).det
    have hgcont : Continuous g := (continuous_const.add (continuous_const.mul continuous_id)).matrix_det
    have hgunif : UniformContinuousOn g B :=
      (ProperSpace.isCompact_closedBall _ _).uniformContinuousOn_of_continuous hgcont.continuousOn
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hgunif ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hM (min δ 1) (lt_min hδ zero_lt_one)] with n hn z hz
    have hfR : dist (f z) 0 ≤ R := Metric.mem_closedBall.mp (hR (Set.mem_image_of_mem f hz))
    have hfB : f z ∈ B := Metric.mem_closedBall.mpr (hfR.trans (by linarith))
    have hclose := hn z hz
    have hMb : M n ω z ∈ B := by
      apply Metric.mem_closedBall.mpr
      have h1 := hclose.trans_le (min_le_right δ 1)
      have h2 := dist_triangle (M n ω z) (f z) 0
      rw [dist_comm (M n ω z) (f z)] at h2
      linarith only [hfR, h1, h2]
    have hend := hd (f z) hfB (M n ω z) hMb (hclose.trans_le (min_le_left δ 1))
    simpa only [g, f, F, Matrix.mul_smul, mul_one] using hend
  /- @proof-region region.target-node.session.b4e8b91837f8ff4c end -/

end Statlib.Imported

