import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.ProvedNodes.Node_2187348896_615c699c_4daa63b8
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.ProvedNodes.Node_3742506553_5451799f_10b97aa7

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_rational_row_resolvent_a5c713b9 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ) (gamma C : ℝ)
    (hnpos : ∀ k : ℕ, 0 < n k) (hppos : ∀ k : ℕ, 0 < p k)
    (hn : Tendsto n atTop atTop) (hgamma : 0 < gamma) (hC : 0 < C)
    (haspect : Tendsto (fun k : ℕ => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 gamma))
    (Sigma : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ)
    (hSigma : ∀ k : ℕ, (Sigma (p k)).PosSemidef)
    (hSigmaBound : ∀ (k : ℕ) (j : Fin (p k)),
      (hSigma k).isHermitian.eigenvalues j ≤ C)
    (H : ProbabilityMeasure ℝ)
    (hPSD : ridgeWeakConverges (fun k : ℕ => ridgeSpectralMeasure (hSigma k).isHermitian) H)
    (Z X : (r d : ℕ) → Ω → Matrix (Fin r) (Fin d) ℝ)
    (hZmeas : ∀ k : ℕ, Measurable (Z (n k) (p k)))
    (hDesign : ∀ k : ℕ, ∀ᵐ ω ∂μ,
      X (n k) (p k) ω = Z (n k) (p k) ω * (hSigma k).sqrt)
    (hZind : ∀ k : ℕ, iIndepFun
      (fun (a : Fin (n k) × Fin (p k)) (ω : Ω) => Z (n k) (p k) ω a.1 a.2) μ)
    (hZmean : ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
      (∫ ω, Z (n k) (p k) ω i j ∂μ) = 0)
    (hZsecond : ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
      (∫ ω, (Z (n k) (p k) ω i j) ^ (2 : ℕ) ∂μ) = 1)
    (hZtwelfth : ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
      Integrable (fun ω => (Z (n k) (p k) ω i j) ^ (12 : ℕ)) μ ∧
        (∫ ω, (Z (n k) (p k) ω i j) ^ (12 : ℕ) ∂μ) ≤ C),
    let Xk := fun (k : ℕ) (ω : Ω) => X (n k) (p k) ω
    let S := fun (k : ℕ) (ω : Ω) => ridgeSampleCov (Xk k ω)
    let G := fun (k : ℕ) (ω : Ω) => ridgeCompanionSpectral (Xk k ω)
    let Q := fun (k : ℕ) (ω : Ω) (lam : ℝ) =>
      (S k ω + lam • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹
    let a := fun (k : ℕ) (ω : Ω) (lam : ℝ) =>
      (1 + (n k : ℝ)⁻¹ * Matrix.trace (Sigma (p k) * Q k ω lam))⁻¹
    let vNeg := fun (k : ℕ) (ω : Ω) (lam : ℝ) =>
      (ridgeStieltjes (G k ω) (-(lam : ℂ))).re
    ∃ ell : {q : ℚ // 0 < q} → ℝ,
      ∀ᵐ ω ∂μ,
        (∃ B : ℝ, ∀ k : ℕ, (∫ t : ℝ, t ∂(G k ω)) ≤ B) ∧
        (∀ q : {q : ℚ // 0 < q},
          let lam : ℝ := (q.val : ℝ)
          Tendsto (fun k : ℕ => vNeg k ω lam) atTop (𝓝 (ell q)) ∧
          Tendsto (fun k : ℕ => lam * vNeg k ω lam - a k ω lam) atTop (𝓝 (0 : ℝ))) := by
  /- @proof-region region.target-node.session.a99b932b6206e547 begin -/
  intro Ω _ μ _ n p gamma C hnpos hppos hn hgamma hC haspect Sigma hSigma hSigmaBound H hPSD
    Z X hZmeas hDesign hZind hZmean hZsecond hZtwelfth
  dsimp only
  have hDesignAll : ∀ᵐ ω ∂μ, ∀ k, X (n k) (p k) ω = Z (n k) (p k) ω * (hSigma k).sqrt := by
    rw [ae_all_iff]
    exact hDesign
  have hnreal (k : ℕ) : (0 : ℝ) < n k := by exact_mod_cast hnpos k
  have hpreal (k : ℕ) : (0 : ℝ) < p k := by exact_mod_cast hppos k
  let aspect : ℕ → ℝ := fun k => (p k : ℝ) / (n k : ℝ)
  have hAspectLimit : Tendsto aspect atTop (𝓝 gamma) := haspect
  have hHermNorm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
      {b : ℝ} (hb : 0 ≤ b) (he : ∀ j, |hA.eigenvalues j| ≤ b) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A‖ ≤ b := by
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    rcases subsingleton_or_nontrivial (Matrix (Fin d) (Fin d) ℝ) with hempty | hnon
    · letI := hempty
      rw [show A = 0 from Subsingleton.elim _ _, norm_zero]
      exact hb
    · letI := hnon
      let U : ↥(unitary (Matrix (Fin d) (Fin d) ℝ)) := hA.eigenvectorUnitary
      let v : Fin d → ℝ := RCLike.ofReal ∘ hA.eigenvalues
      let D := Matrix.diagonal v
      let W : Matrix (Fin d) (Fin d) ℝ := U
      have hspec : A = W * D * star W :=
        hA.spectral_theorem.trans (Unitary.conjStarAlgAut_apply (S := ℝ) U D)
      letI : NormedRing (Matrix (Fin d) (Fin d) ℝ) := Matrix.instL2OpNormedRing
      letI : CStarRing (Matrix (Fin d) (Fin d) ℝ) := Matrix.instCStarRing
      have hU : ‖W‖ = 1 := CStarRing.norm_coe_unitary U
      have hUs : ‖star W‖ = 1 := CStarRing.norm_of_mem_unitary (Unitary.star_mem U.property)
      have hD : ‖D‖ ≤ b := by
        change ‖Matrix.diagonal v‖ ≤ b
        rw [Matrix.l2_opNorm_diagonal]
        apply (pi_norm_le_iff_of_nonneg hb).2
        intro j
        simpa [v, Real.norm_eq_abs] using he j
      calc
        ‖A‖ = ‖W * D * star W‖ := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => ‖M‖) hspec
        _ ≤ ‖W * D‖ * ‖star W‖ := norm_mul_le (W * D) (star W)
        _ = ‖W * D‖ := by rw [hUs, mul_one]
        _ ≤ ‖W‖ * ‖D‖ := norm_mul_le W D
        _ = ‖D‖ := by rw [hU, one_mul]
        _ ≤ b := hD
  have hPopTrace (k : ℕ) : Matrix.trace (Sigma (p k)) ≤ (p k : ℝ) * C := by
    rw [(hSigma k).isHermitian.trace_eq_sum_eigenvalues]
    calc
      _ ≤ ∑ _j : Fin (p k), C := Finset.sum_le_sum (fun j _ => hSigmaBound k j)
      _ = _ := by simp
  have hpopAE : ∀ᵐ ω ∂μ, Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ i : Fin (n k),
      |(dotProduct (Z (n k) (p k) ω i)
          ((Sigma (p k)).mulVec (Z (n k) (p k) ω i)) - Matrix.trace (Sigma (p k))) /
          (n k : ℝ)|) atTop (𝓝 (0 : ℝ)) := by
    refine ridge_distinct_size_row_average_5451799f μ n p gamma hnpos hppos hn hgamma haspect
      C hC.le Z hZmeas hZind hZmean hZsecond hZtwelfth (fun _ d _ _ => Sigma d) ?_ C hC.le ?_
    · intro k i
      exact ⟨fun _ => Sigma (p k), measurable_const, fun _ => rfl⟩
    · intro k i
      filter_upwards with ω
      change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (p k)) (Sigma (p k))‖ ≤ C
      exact hHermNorm (hSigma k).isHermitian hC.le (fun j => by
        rw [abs_of_nonneg ((hSigma k).eigenvalues_nonneg j)]
        exact hSigmaBound k j)
  classical
  let R (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
    if h : (Sigma d).PosSemidef then h.sqrt else 0
  have hR (k : ℕ) : R (p k) = (hSigma k).sqrt := dif_pos (hSigma k)
  let X₀ (r d : ℕ) (ω : Ω) := Z r d ω * R d
  have hX₀ : ∀ᵐ ω ∂μ, ∀ k, X (n k) (p k) ω = X₀ (n k) (p k) ω := by
    filter_upwards [hDesignAll] with ω hω
    intro k
    simpa only [X₀, hR] using hω k
  let zeroRow {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) (i : Fin r) :=
    Matrix.of (fun (j : Fin r) (l : Fin d) => if j = i then 0 else A j l)
  let Qrow (lam : ℝ) (r d : ℕ) (i : Fin r) (ω : Ω) :=
    (ridgeSampleCov (zeroRow (Z r d ω) i * R d) + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹
  let Bmat (lam : ℝ) (r d : ℕ) (i : Fin r) (ω : Ω) := R d * Qrow lam r d i ω * R d
  let Dmat (lam s : ℝ) (r d : ℕ) (i : Fin r) (ω : Ω) :=
    R d * Qrow lam r d i ω * Sigma d * (lam • 1 + s • Sigma d)⁻¹ * R d
  let err (F : (r d : ℕ) → Fin r → Ω → Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (ω : Ω) :=
    (n k : ℝ)⁻¹ * ∑ i : Fin (n k),
      |(dotProduct (Z (n k) (p k) ω i) ((F (n k) (p k) i ω).mulVec (Z (n k) (p k) ω i)) -
        Matrix.trace (F (n k) (p k) i ω)) / (n k : ℝ)|
  let L (k : ℕ) (ω : Ω) := (n k : ℝ)⁻¹ * Matrix.trace (ridgeCompanionCov (X₀ (n k) (p k) ω))
  let a₀ (lam : ℝ) (k : ℕ) (ω : Ω) :=
    (1 + Matrix.trace (Sigma (p k) *
      (ridgeSampleCov (X₀ (n k) (p k) ω) + lam • 1)⁻¹) / (n k : ℝ))⁻¹
  let v₀ (lam : ℝ) (k : ℕ) (ω : Ω) := (ridgeStieltjes
    (ridgeCompanionSpectral (X₀ (n k) (p k) ω)) (-(lam : ℂ))).re
  let eta (lam : ℝ) (k : ℕ) (ω : Ω) := err (Bmat lam) k ω + C / ((n k : ℝ) * lam)
  let eig (k : ℕ) := (hSigma k).isHermitian.eigenvalues
  have hFinite (lam : ℝ) (hlam : 0 < lam) (k : ℕ) (ω : Ω) :
      a₀ lam k ω ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ i : Fin (n k), ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (p k)) (Bmat lam (n k) (p k) i ω)‖ ≤ C / lam) ∧
      (∀ (i : Fin (n k)) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (p k)) (Dmat lam s (n k) (p k) i ω)‖ ≤ C ^ 2 / lam ^ 2) ∧
      |lam * v₀ lam k ω - a₀ lam k ω| ≤ eta lam k ω ∧
      |1 - a₀ lam k ω - (n k : ℝ)⁻¹ * ∑ j : Fin (p k),
        a₀ lam k ω * eig k j / (lam + a₀ lam k ω * eig k j)| ≤
        err (Dmat lam (a₀ lam k ω)) k ω + C ^ 2 / ((n k : ℝ) * lam ^ 2) +
          aspect k * (C ^ 2 / lam ^ 2) * eta lam k ω ∧
      (∀ (s t : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        |err (Dmat lam s) k ω - err (Dmat lam t) k ω| ≤
          (C ^ 2 / lam ^ 3) * (L k ω + aspect k * C) * |s - t|) := by
    obtain ⟨ha, ha', hb, hd, hv, hres, hlip⟩ := ridge_finite_row_resolvent_bounds_615c699c
      (n k) (p k) (hnpos k) (hppos k) (Z (n k) (p k) ω) (Sigma (p k))
      (hSigma k) C hC (hSigmaBound k) lam hlam
    simpa only [a₀, Bmat, Dmat, Qrow, zeroRow, X₀, hR, v₀, eta, err, aspect, eig, L] using
      (show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨⟨ha.le, ha'⟩, hb, hd, hv, hres, hlip⟩)
  have hEigNonneg (k : ℕ) (j : Fin (p k)) : 0 ≤ eig k j := (hSigma k).eigenvalues_nonneg j
  have hAspectNonneg (k : ℕ) : 0 ≤ aspect k := div_nonneg (hpreal k).le (hnreal k).le
  obtain ⟨Amax, hAmax⟩ := hAspectLimit.cauchySeq.isBounded_range.bddAbove
  have hAspectBound (k : ℕ) : aspect k ≤ Amax := hAmax ⟨k, rfl⟩
  have hSpecIntegral {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
      (f : ℝ → ℝ) : (∫ t, f t ∂(ridgeSpectralMeasure hA)) =
        (d : ℝ)⁻¹ * ∑ j : Fin d, f (hA.eigenvalues j) := by
    rw [ridgeSpectralMeasure, integral_smul_measure, integral_finset_sum_measure]
    · simp [ENNReal.toReal_inv, integral_dirac]
    · intro j _
      exact integrable_dirac (by simp)
  have hCompMoment {r d : ℕ} (Y : Matrix (Fin r) (Fin d) ℝ) :
      (∫ t, t ∂ridgeCompanionSpectral Y) = (r : ℝ)⁻¹ * Matrix.trace (ridgeCompanionCov Y) := by
    let hY : (ridgeCompanionCov Y).PosSemidef :=
      (Matrix.posSemidef_self_mul_conjTranspose Y).smul (inv_nonneg.mpr (Nat.cast_nonneg r))
    change (∫ t, t ∂ridgeSpectralMeasure hY.isHermitian) = _
    rw [hSpecIntegral hY.isHermitian (fun t => t), hY.isHermitian.trace_eq_sum_eigenvalues]
    rfl
  have hOther (F : (r d : ℕ) → Fin r → Ω → Matrix (Fin d) (Fin d) ℝ)
      (lam : ℝ) (M N : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℝ)
      (hF : ∀ r d i ω, F r d i ω = M d * Qrow lam r d i ω * N d) (k : ℕ) (i : Fin (n k)) :
      ∃ f : ({j : Fin (n k) // j ≠ i} → Fin (p k) → ℝ) → Matrix (Fin (p k)) (Fin (p k)) ℝ,
        Measurable f ∧ ∀ ω, F (n k) (p k) i ω = f (fun j l => Z (n k) (p k) ω j.val l) := by
    let extend (z : {j : Fin (n k) // j ≠ i} → Fin (p k) → ℝ) :
        Matrix (Fin (n k)) (Fin (p k)) ℝ :=
      Matrix.of (fun j l => if h : j ≠ i then z ⟨j, h⟩ l else 0)
    have hExt : Continuous extend := by
      apply continuous_pi
      intro j
      apply continuous_pi
      intro l
      change Continuous (fun z : {a : Fin (n k) // a ≠ i} → Fin (p k) → ℝ =>
        if h : j ≠ i then z ⟨j, h⟩ l else 0)
      by_cases hj : j ≠ i
      · rw [show (fun z : {a : Fin (n k) // a ≠ i} → Fin (p k) → ℝ =>
            if h : j ≠ i then z ⟨j, h⟩ l else 0) = (fun z => z ⟨j, hj⟩ l) by
            funext z; rw [dif_pos hj]]
        exact (continuous_apply l).comp (continuous_apply (⟨j, hj⟩ : {a : Fin (n k) // a ≠ i}))
      · simpa only [dif_neg hj] using (continuous_const : Continuous (fun _ :
          {j : Fin (n k) // j ≠ i} → Fin (p k) → ℝ => (0 : ℝ)))
    let Y := fun z => extend z * R (p k)
    have hY : Continuous Y := hExt.matrix_mul continuous_const
    let W := fun z => ridgeSampleCov (Y z) + lam • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)
    have hW : Continuous W := ((hY.matrix_conjTranspose.matrix_mul hY).const_smul
      (n k : ℝ)⁻¹).add continuous_const
    have hInv : Measurable (fun z => (W z)⁻¹) := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv]
      exact hW.matrix_det.measurable.inv.smul hW.matrix_adjugate.measurable
    refine ⟨fun z => M (p k) * (W z)⁻¹ * N (p k), ?_, ?_⟩
    · exact (measurable_const.mul hInv).mul measurable_const
    · intro ω
      have hRow : extend (fun j l => Z (n k) (p k) ω j.val l) = zeroRow (Z (n k) (p k) ω) i := by
        ext j l
        by_cases hj : j = i <;> simp [extend, zeroRow, hj]
      rw [hF]
      simp only [W, Y, hRow, Qrow]
  have hBother (lam : ℝ) (k : ℕ) (i : Fin (n k)) :=
    hOther (Bmat lam) lam R R (fun _ _ _ _ => rfl) k i
  have hDother (lam s : ℝ) (k : ℕ) (i : Fin (n k)) :=
    hOther (Dmat lam s) lam R (fun d => Sigma d * (lam • 1 + s • Sigma d)⁻¹ * R d)
      (fun r d i ω => by simp only [Dmat, mul_assoc]) k i
  have hBAE (lam : ℝ) (hlam : 0 < lam) :
      ∀ᵐ ω ∂μ, Tendsto (fun k => err (Bmat lam) k ω) atTop (𝓝 0) := by
    refine ridge_distinct_size_row_average_5451799f μ n p gamma hnpos hppos hn hgamma haspect
      C hC.le Z hZmeas hZind hZmean hZsecond hZtwelfth (Bmat lam) (hBother lam)
      (C / lam) (div_nonneg hC.le hlam.le) ?_
    intro k i
    filter_upwards with ω
    exact (hFinite lam hlam k ω).2.1 i
  have hDAE (lam : ℝ) (hlam : 0 < lam) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∀ᵐ ω ∂μ, Tendsto (fun k => err (Dmat lam s) k ω) atTop (𝓝 0) := by
    refine ridge_distinct_size_row_average_5451799f μ n p gamma hnpos hppos hn hgamma haspect
      C hC.le Z hZmeas hZind hZmean hZsecond hZtwelfth (Dmat lam s) (hDother lam s)
      (C ^ 2 / lam ^ 2) (by positivity) ?_
    intro k i
    filter_upwards with ω
    exact (hFinite lam hlam k ω).2.2.1 i s hs
  have hRsq (k : ℕ) : R (p k) * (R (p k)).conjTranspose = Sigma (p k) := by
    let U : ↥(unitary (Matrix (Fin (p k)) (Fin (p k)) ℝ)) := (hSigma k).isHermitian.eigenvectorUnitary
    let W : Matrix (Fin (p k)) (Fin (p k)) ℝ := U
    let v : Fin (p k) → ℝ := fun j => Real.sqrt (eig k j)
    let D := Matrix.diagonal v
    have hD : D.conjTranspose = D :=
      (Matrix.PosSemidef.diagonal (show 0 ≤ v from fun j => Real.sqrt_nonneg _)).isHermitian.eq
    have hR' : R (p k) = W * D * star W := by rw [hR k]; rfl
    have hHerm : (R (p k)).conjTranspose = R (p k) := by
      rw [hR', ← Matrix.star_eq_conjTranspose]
      have hs : star D = D := hD
      simp only [star_mul, star_star, hs, mul_assoc]
    have hW : star W * W = 1 := Unitary.coe_star_mul_self U
    have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ eig k) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      exact Real.mul_self_sqrt (hEigNonneg k j)
    rw [hHerm, hR']
    calc
      (W * D * star W) * (W * D * star W) = W * D * ((star W * W) * D) * star W := by noncomm_ring
      _ = W * (D * D) * star W := by rw [hW, one_mul, ← mul_assoc]
      _ = Sigma (p k) := by
        rw [hDD]
        exact ((hSigma k).isHermitian.spectral_theorem.trans
          (Unitary.conjStarAlgAut_apply (S := ℝ) U _)).symm
  have hTraceRows (k : ℕ) (ω : Ω) : L k ω = (n k : ℝ)⁻¹ * ∑ i : Fin (n k),
      dotProduct (Z (n k) (p k) ω i) ((Sigma (p k)).mulVec (Z (n k) (p k) ω i)) / (n k : ℝ) := by
    have hGram : X₀ (n k) (p k) ω * (X₀ (n k) (p k) ω).conjTranspose =
        Z (n k) (p k) ω * Sigma (p k) * (Z (n k) (p k) ω).conjTranspose := by
      simp only [X₀, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (R (p k)), hRsq]
    have hdiag (i : Fin (n k)) :
        (Z (n k) (p k) ω * Sigma (p k) * (Z (n k) (p k) ω).conjTranspose) i i =
          dotProduct (Z (n k) (p k) ω i) ((Sigma (p k)).mulVec (Z (n k) (p k) ω i)) := by
      rw [Matrix.dotProduct_mulVec]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct]
      simp
    unfold L ridgeCompanionCov
    rw [hGram, Matrix.trace_smul]
    change (n k : ℝ)⁻¹ * ((n k : ℝ)⁻¹ * ∑ i : Fin (n k),
      (Z (n k) (p k) ω * Sigma (p k) * (Z (n k) (p k) ω).conjTranspose) i i) = _
    simp only [hdiag, div_eq_mul_inv, ← Finset.sum_mul]
    congr 1
    rw [mul_comm]
  have hLboundAE : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k, L k ω ≤ B := by
    filter_upwards [hpopAE] with ω hω
    obtain ⟨Emax, hEmax⟩ := hω.cauchySeq.isBounded_range.bddAbove
    refine ⟨Emax + Amax * C, fun k => ?_⟩
    let z := Z (n k) (p k) ω
    let P := Sigma (p k)
    have hErr : (n k : ℝ)⁻¹ * ∑ i : Fin (n k),
        |(dotProduct (z i) (P.mulVec (z i)) - P.trace) / (n k : ℝ)| ≤ Emax :=
      hEmax ⟨k, rfl⟩
    have hAvg : (n k : ℝ)⁻¹ * (∑ _i : Fin (n k), P.trace / (n k : ℝ)) = P.trace / (n k : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [(hnreal k).ne']
    have hup : L k ω ≤ Emax + P.trace / (n k : ℝ) := by
      have hs : (n k : ℝ)⁻¹ * (∑ i : Fin (n k),
          (dotProduct (z i) (P.mulVec (z i)) - P.trace) / (n k : ℝ)) ≤ Emax :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => le_abs_self
          ((dotProduct (z i) (P.mulVec (z i)) - P.trace) / (n k : ℝ))))
          (inv_nonneg.mpr (hnreal k).le)).trans hErr
      simp only [sub_div, Finset.sum_sub_distrib, mul_sub, hAvg] at hs
      rw [hTraceRows]
      exact (sub_le_iff_le_add.mp hs)
    refine hup.trans (add_le_add_right ?_ _)
    calc
      P.trace / (n k : ℝ) ≤ ((p k : ℝ) * C) / (n k : ℝ) :=
        div_le_div_of_nonneg_right (hPopTrace k) (hnreal k).le
      _ = aspect k * C := by dsimp [aspect]; ring
      _ ≤ Amax * C := mul_le_mul_of_nonneg_right (hAspectBound k) hC.le
  have hnInv : Tendsto (fun k => (n k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_iff (R := ℝ)).2 hn)
  let Qpos := {q : ℚ // 0 < q}
  let Qunit := {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1}
  let lam (q : Qpos) : ℝ := q.val
  have hLam (q : Qpos) : 0 < lam q := Rat.cast_pos.mpr q.property
  have hBAll : ∀ᵐ ω ∂μ, ∀ q : Qpos,
      Tendsto (fun k => err (Bmat (lam q)) k ω) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro q
    exact hBAE _ (hLam q)
  have hDAll : ∀ᵐ ω ∂μ, ∀ (q : Qpos) (s : Qunit),
      Tendsto (fun k => err (Dmat (lam q) s.val) k ω) atTop (𝓝 0) := by
    simp only [ae_all_iff]
    intro q s
    exact hDAE _ (hLam q) _ s.property
  have hMesh (δ : ℝ) (hδ : 0 < δ) : ∃ J : Finset Qunit, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ t ∈ J, |s - (t.val : ℝ)| < δ := by
    let U (t : Qunit) := Metric.ball (t.val : ℝ) δ
    have hCover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : Qunit, U t := by
      intro s hs
      apply Set.mem_iUnion.mpr
      have hs₀ : 0 ≤ s := hs.1
      have hs₁ : s ≤ 1 := hs.2
      by_cases h : s = 0
      · refine ⟨⟨0, by norm_num⟩, ?_⟩
        simpa [U, h, Metric.mem_ball] using hδ
      · obtain ⟨t, ht, hts⟩ := exists_rat_btwn (show max 0 (s - δ) < s from
          max_lt (lt_of_le_of_ne hs₀ (Ne.symm h)) (by linarith))
        refine ⟨⟨t, ⟨(le_max_left _ _).trans ht.le, hts.le.trans hs₁⟩⟩, ?_⟩
        change dist s (t : ℝ) < δ
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts.le)]
        have ht' := (le_max_right (0 : ℝ) (s - δ)).trans_lt ht
        linarith
    obtain ⟨J, hJ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_finite_subcover U
      (fun _ => Metric.isOpen_ball) hCover
    refine ⟨J, fun s hs => ?_⟩
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hJ hs)
    obtain ⟨htJ, htδ⟩ := Set.mem_iUnion.mp ht
    exact ⟨t, htJ, by simpa only [U, Metric.mem_ball, Real.dist_eq] using htδ⟩
  have hUniform (q : Qpos) (ω : Ω) (B : ℝ) (hB : ∀ k, L k ω ≤ B)
      (hD : ∀ s : Qunit, Tendsto (fun k => err (Dmat (lam q) s.val) k ω) atTop (𝓝 0)) :
      Tendsto (fun k => err (Dmat (lam q) (a₀ (lam q) k ω)) k ω) atTop (𝓝 0) := by
    let K : ℝ := max 1 ((C ^ 2 / lam q ^ 3) * (B + Amax * C))
    have hK : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hLip (k : ℕ) (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        |err (Dmat (lam q) s) k ω - err (Dmat (lam q) t) k ω| ≤ K * |s - t| := by
      apply ((hFinite (lam q) (hLam q) k ω).2.2.2.2.2 s t hs ht).trans
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply le_trans _ (le_max_right _ _)
      exact mul_le_mul_of_nonneg_left
        (add_le_add (hB k) (mul_le_mul_of_nonneg_right (hAspectBound k) hC.le))
        (div_nonneg (sq_nonneg C) (pow_nonneg (hLam q).le _))
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    let δ := ε / (2 * K)
    obtain ⟨J, hJ⟩ := hMesh δ (by dsimp [δ]; positivity)
    have hsmall : ∀ᶠ k in atTop, ∀ t ∈ J, |err (Dmat (lam q) t.val) k ω| < ε / 2 := by
      apply (Filter.eventually_all_finset J).2
      intro t _
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hD t) (ε / 2) (by positivity)
      filter_upwards [eventually_ge_atTop N] with k hk
      simpa only [Real.dist_eq, sub_zero] using hN k hk
    have hev : ∀ᶠ k in atTop, dist (err (Dmat (lam q) (a₀ (lam q) k ω)) k ω) 0 < ε := by
      filter_upwards [hsmall] with k hk
      let s := a₀ (lam q) k ω
      have hs : s ∈ Set.Icc (0 : ℝ) 1 := (hFinite (lam q) (hLam q) k ω).1
      obtain ⟨t, htJ, ht⟩ := hJ s hs
      have hh := hLip k s (t.val : ℝ) hs t.property
      have hm : K * |s - (t.val : ℝ)| < ε / 2 := by
        have hlt := mul_lt_mul_of_pos_left ht hK
        have hEq : K * δ = ε / 2 := by dsimp [δ]; field_simp [hK.ne']
        rwa [hEq] at hlt
      rw [Real.dist_eq, sub_zero]
      change |err (Dmat (lam q) s) k ω| < ε
      have htri := abs_add_le (err (Dmat (lam q) s) k ω - err (Dmat (lam q) t.val) k ω)
        (err (Dmat (lam q) t.val) k ω)
      rw [sub_add_cancel] at htri
      linarith [hk t htJ]
    exact eventually_atTop.1 hev
  let Fk (q : Qpos) (k : ℕ) (s : ℝ) := 1 - s - (n k : ℝ)⁻¹ * ∑ j : Fin (p k),
    s * eig k j / (lam q + s * eig k j)
  have hResidual (q : Qpos) (ω : Ω) (B : ℝ) (hB : ∀ k, L k ω ≤ B)
      (hBr : Tendsto (fun k => err (Bmat (lam q)) k ω) atTop (𝓝 0))
      (hDr : ∀ s : Qunit, Tendsto (fun k => err (Dmat (lam q) s.val) k ω) atTop (𝓝 0)) :
      Tendsto (fun k => Fk q k (a₀ (lam q) k ω)) atTop (𝓝 0) ∧
      Tendsto (fun k => lam q * v₀ (lam q) k ω - a₀ (lam q) k ω) atTop (𝓝 0) := by
    have hScale (x y : ℝ) : Tendsto (fun k => x / ((n k : ℝ) * y)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm, mul_zero] using
        hnInv.const_mul (x * y⁻¹)
    have hEta : Tendsto (fun k => eta (lam q) k ω) atTop (𝓝 0) := by
      simpa only [eta, add_zero] using hBr.add (hScale C (lam q))
    constructor
    · apply (tendsto_zero_iff_abs_tendsto_zero _).2
      refine squeeze_zero (fun k => abs_nonneg _) (fun k => (hFinite _ (hLam q) k ω).2.2.2.2.1) ?_
      have hCoef := hAspectLimit.mul_const (C ^ 2 / lam q ^ 2)
      simpa only [mul_zero, add_zero] using
        ((hUniform q ω B hB hDr).add (hScale (C ^ 2) (lam q ^ 2))).add (hCoef.mul hEta)
    · exact (tendsto_zero_iff_abs_tendsto_zero _).2
        (squeeze_zero (fun k => abs_nonneg _) (fun k => (hFinite _ (hLam q) k ω).2.2.2.1) hEta)
  let clip (t : ℝ) := max 0 (min C t)
  have hClip₀ (t : ℝ) : 0 ≤ clip t := le_max_left _ _
  have hClipC (t : ℝ) : clip t ≤ C := max_le hC.le (min_le_left _ _)
  have hClipEig (k : ℕ) (j : Fin (p k)) : clip (eig k j) = eig k j := by
    exact (congrArg (max (0 : ℝ)) (min_eq_right (hSigmaBound k j))).trans
      (max_eq_right (hEigNonneg k j))
  let kernel (q : Qpos) (s t : ℝ) := s * t / (lam q + s * t)
  have hDen (q : Qpos) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 < lam q + s * t :=
    add_pos_of_pos_of_nonneg (hLam q) (mul_nonneg hs ht)
  let test (q : Qpos) (s : ℝ) (hs : 0 ≤ s) : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => kernel q s (clip t)) (by
      have hc : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
      have hm : Continuous (fun t => s * clip t) := continuous_const.mul hc
      exact hm.div (continuous_const.add hm) (fun t => (hDen q hs (hClip₀ t)).ne')) 1 (by
        intro t
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hs (hClip₀ t))
          (hDen q hs (hClip₀ t)).le)]
        exact (div_le_iff₀ (hDen q hs (hClip₀ t))).2 (by linarith [hLam q]))
  let F (q : Qpos) (s : ℝ) :=
    1 - s - gamma * ∫ t, kernel q s (clip t) ∂(H : Measure ℝ)
  have hPointwise (q : Qpos) (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun k => Fk q k s) atTop (𝓝 (F q s)) := by
    have htest := hPSD (test q s hs)
    have heq (k : ℕ) : (∫ t, test q s hs t ∂(ridgeSpectralMeasure (hSigma k).isHermitian)) =
        (p k : ℝ)⁻¹ * ∑ j : Fin (p k), kernel q s (eig k j) := by
      rw [hSpecIntegral]
      change (p k : ℝ)⁻¹ * (∑ j : Fin (p k), kernel q s (clip (eig k j))) = _
      simp only [hClipEig]
    simp only [heq] at htest
    change Tendsto (fun k => (p k : ℝ)⁻¹ * ∑ j : Fin (p k), kernel q s (eig k j)) atTop
      (𝓝 (∫ t, kernel q s (clip t) ∂(H : Measure ℝ))) at htest
    have h := tendsto_const_nhds (x := (1 : ℝ) - s) |>.sub (hAspectLimit.mul htest)
    change Tendsto _ atTop (𝓝 (F q s)) at h
    convert h using 1
    funext k
    change 1 - s - (n k : ℝ)⁻¹ * (∑ j : Fin (p k), kernel q s (eig k j)) =
      1 - s - ((p k : ℝ) / (n k : ℝ)) *
        ((p k : ℝ)⁻¹ * ∑ j : Fin (p k), kernel q s (eig k j))
    field_simp [(hpreal k).ne', (hnreal k).ne']
  have hKernelSlope (q : Qpos) {s t x : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
      (hx : 0 ≤ x) (hxC : x ≤ C) :
      0 ≤ kernel q t x - kernel q s x ∧
      kernel q t x - kernel q s x ≤ (C / lam q) * (t - s) := by
    have ht := hs.trans hst
    have hsD := hDen q hs hx
    have htD := hDen q ht hx
    have hEq : kernel q t x - kernel q s x =
        (lam q / (lam q + s * x)) * (x / (lam q + t * x)) * (t - s) := by
      change t * x / (lam q + t * x) - s * x / (lam q + s * x) = _
      have hsn : lam q + s * x ≠ 0 := hsD.ne'
      have htn : lam q + t * x ≠ 0 := htD.ne'
      rw [show (lam q / (lam q + s * x)) * (x / (lam q + t * x)) * (t - s) =
          (lam q * x * (t - s)) / ((lam q + s * x) * (lam q + t * x)) by
        simp only [div_eq_mul_inv, mul_inv]; ring]
      apply (eq_div_iff (mul_ne_zero hsn htn)).2
      rw [sub_mul]
      have hs' : (s * x / (lam q + s * x)) * (lam q + s * x) = s * x := by field_simp
      have ht' : (t * x / (lam q + t * x)) * (lam q + t * x) = t * x := by field_simp
      rw [mul_left_comm (t * x / (lam q + t * x)),
        ht', ← mul_assoc (s * x / (lam q + s * x)), hs']
      ring
    rw [hEq]
    have hL : lam q / (lam q + s * x) ≤ 1 := by
      apply (div_le_iff₀ hsD).2
      linarith [mul_nonneg hs hx]
    have hR' : x / (lam q + t * x) ≤ C / lam q := by
      apply (div_le_div_iff₀ htD (hLam q)).2
      have h₁ := mul_le_mul_of_nonneg_right hxC (hLam q).le
      have h₂ := mul_nonneg hC.le (mul_nonneg ht hx)
      nlinarith
    have hR₀ : 0 ≤ x / (lam q + t * x) := div_nonneg hx htD.le
    refine ⟨mul_nonneg (mul_nonneg (div_nonneg (hLam q).le hsD.le) hR₀) (sub_nonneg.mpr hst), ?_⟩
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hst)
    exact (mul_le_mul_of_nonneg_right hL hR₀).trans (by rwa [one_mul])
  have hSlope (q : Qpos) (k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      t - s ≤ Fk q k s - Fk q k t ∧
      Fk q k s - Fk q k t ≤ (1 + Amax * (C / lam q)) * (t - s) := by
    have hEach (j : Fin (p k)) := hKernelSlope q hs hst (hEigNonneg k j) (hSigmaBound k j)
    have hsum₀ : 0 ≤ ∑ j : Fin (p k), (kernel q t (eig k j) - kernel q s (eig k j)) :=
      Finset.sum_nonneg (fun j _ => (hEach j).1)
    have hsum₁ : (∑ j : Fin (p k), (kernel q t (eig k j) - kernel q s (eig k j))) ≤
        (p k : ℝ) * ((C / lam q) * (t - s)) := by
      calc
        _ ≤ ∑ _j : Fin (p k), ((C / lam q) * (t - s)) :=
          Finset.sum_le_sum (fun j _ => (hEach j).2)
        _ = _ := by simp
    have hdiff : Fk q k s - Fk q k t = (t - s) + (n k : ℝ)⁻¹ *
        (∑ j : Fin (p k), (kernel q t (eig k j) - kernel q s (eig k j))) := by
      simp only [Fk, Finset.sum_sub_distrib, kernel]
      ring
    rw [hdiff]
    constructor
    · linarith [mul_nonneg (inv_nonneg.mpr (hnreal k).le) hsum₀]
    · calc
        _ ≤ (t - s) + (n k : ℝ)⁻¹ * ((p k : ℝ) * ((C / lam q) * (t - s))) := by
          gcongr
        _ = (t - s) + aspect k * ((C / lam q) * (t - s)) := by dsimp [aspect]; ring
        _ ≤ (t - s) + Amax * ((C / lam q) * (t - s)) := by
          exact add_le_add_right (mul_le_mul_of_nonneg_right (hAspectBound k)
            (mul_nonneg (div_nonneg hC.le (hLam q).le) (sub_nonneg.mpr hst))) _
        _ = _ := by ring
  have hSlopeLim (q : Qpos) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      t - s ≤ F q s - F q t ∧ F q s - F q t ≤ (1 + Amax * (C / lam q)) * (t - s) := by
    have h := (hPointwise q s hs).sub (hPointwise q t (hs.trans hst))
    exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds h (fun k => (hSlope q k hs hst).1),
      le_of_tendsto_of_tendsto' h tendsto_const_nhds (fun k => (hSlope q k hs hst).2)⟩
  have hRoots (q : Qpos) : ∃ s ∈ Set.Icc (0 : ℝ) 1, F q s = 0 := by
    have hA₀ : 0 ≤ Amax := (hAspectNonneg 0).trans (hAspectBound 0)
    let K := 1 + Amax * (C / lam q)
    have hK : 0 < K :=
      add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hA₀ (div_nonneg hC.le (hLam q).le))
    have hLip (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
        |F q s - F q t| ≤ K * |s - t| := by
      rcases le_total s t with h | h
      · have hh := hSlopeLim q hs h
        rw [abs_of_nonneg ((sub_nonneg.mpr h).trans hh.1), abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
        exact hh.2
      · rw [abs_sub_comm (F q s), abs_sub_comm s]
        have hh := hSlopeLim q ht h
        rw [abs_of_nonneg ((sub_nonneg.mpr h).trans hh.1), abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
        exact hh.2
    have hCont : ContinuousOn (F q) (Set.Icc (0 : ℝ) 1) := by
      apply Metric.continuousOn_iff.mpr
      intro b hb ε hε
      refine ⟨ε / K, div_pos hε hK, fun a ha hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hmul := (lt_div_iff₀ hK).1 hdist
      exact (hLip a b ha.1 hb.1).trans_lt (by rwa [mul_comm])
    have hF0 : F q 0 = 1 := by simp [F, kernel]
    have hF1 : F q 1 ≤ 0 := by
      apply le_of_tendsto_of_tendsto' (hPointwise q 1 zero_le_one) tendsto_const_nhds
      intro k
      have hsum : 0 ≤ ∑ j : Fin (p k), kernel q 1 (eig k j) := by
        apply Finset.sum_nonneg
        intro j _
        exact div_nonneg (mul_nonneg zero_le_one (hEigNonneg k j))
          (hDen q zero_le_one (hEigNonneg k j)).le
      change 1 - 1 - (n k : ℝ)⁻¹ * (∑ j : Fin (p k), kernel q 1 (eig k j)) ≤ 0
      linarith [mul_nonneg (inv_nonneg.mpr (hnreal k).le) hsum]
    exact (intermediate_value_Icc' zero_le_one hCont) ⟨hF1, by rw [hF0]; norm_num⟩
  choose root hRootMem hRoot using hRoots
  refine ⟨fun q => root q / lam q, ?_⟩
  filter_upwards [hLboundAE, hX₀, hBAll, hDAll] with ω hL hx hb hd
  obtain ⟨B, hB⟩ := hL
  constructor
  · refine ⟨B, fun k => ?_⟩
    rw [hx k, hCompMoment]
    exact hB k
  · intro q
    obtain ⟨hRes, hDiff⟩ := hResidual q ω B hB (hb q) (hd q)
    have hRootSeq : Tendsto (fun k => Fk q k (root q)) atTop (𝓝 0) := by
      simpa only [hRoot q] using hPointwise q (root q) (hRootMem q).1
    have hAseq : Tendsto (fun k => a₀ (lam q) k ω) atTop (𝓝 (root q)) := by
      have hh (k : ℕ) : |a₀ (lam q) k ω - root q| ≤
          |Fk q k (a₀ (lam q) k ω) - Fk q k (root q)| := by
        let a := a₀ (lam q) k ω
        have ha : 0 ≤ a := (hFinite _ (hLam q) k ω).1.1
        rcases le_total a (root q) with h | h
        · change |a - root q| ≤ _
          rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
          exact (hSlope q k ha h).1.trans (le_abs_self _)
        · change |a - root q| ≤ _
          rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (Fk q k a)]
          exact (hSlope q k (hRootMem q).1 h).1.trans (le_abs_self _)
      have hbound : Tendsto (fun k => |Fk q k (a₀ (lam q) k ω) - Fk q k (root q)|) atTop (𝓝 0) := by
        simpa only [sub_zero, abs_zero] using (hRes.sub hRootSeq).abs
      have hh₀ := squeeze_zero (fun k => abs_nonneg (a₀ (lam q) k ω - root q)) hh hbound
      have hh₁ := (tendsto_zero_iff_abs_tendsto_zero (fun k => a₀ (lam q) k ω - root q)).2 hh₀
      simpa only [sub_add_cancel, zero_add] using hh₁.add (tendsto_const_nhds (x := root q))
    have hVseq : Tendsto (fun k => v₀ (lam q) k ω) atTop (𝓝 (root q / lam q)) := by
      have ht := (hDiff.add hAseq).const_mul (lam q)⁻¹
      simpa only [sub_add_cancel, inv_mul_cancel_left₀ (hLam q).ne', zero_add, div_eq_inv_mul] using ht
    have hXeq (k : ℕ) : X (n k) (p k) ω = X₀ (n k) (p k) ω := hx k
    constructor
    · simpa only [hXeq, v₀, lam] using hVseq
    · simpa only [hXeq, v₀, a₀, lam, div_eq_inv_mul] using hDiff
  /- @proof-region region.target-node.session.a99b932b6206e547 end -/

end Statlib.Imported

