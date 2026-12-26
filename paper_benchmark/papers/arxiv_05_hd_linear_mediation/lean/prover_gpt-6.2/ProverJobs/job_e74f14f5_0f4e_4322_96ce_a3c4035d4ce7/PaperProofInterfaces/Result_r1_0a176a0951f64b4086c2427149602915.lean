import Lean
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.ExternalNodes.Node_6515c10a3b2a6920f75d
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Vocabulary
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.ProvedNodes
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Base

namespace PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

theorem paper_7e4fa6bee9994a13855d532e82307589 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ)
    (E : (k : ℕ) → Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ)
    (beta theta : (k : ℕ) → Fin (p k) → ℝ)
    (c b t g kappa : ℝ)
    (hn_pos : ∀ k : ℕ, 0 < n k) (hp_pos : ∀ k : ℕ, 0 < p k)
    (hn_lim : Tendsto n atTop atTop)
    (hc : 0 < c)
    (hAspect : Tendsto (fun k : ℕ => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c))
    (hE_meas : ∀ k : ℕ, Measurable (E k))
    (hE_indep : ∀ k : ℕ,
      iIndepFun (fun (ij : Fin (n k) × Fin (p k)) (ω : Ω) => E k ω ij.1 ij.2) μ)
    (hE_law : ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
      Measure.map (fun ω : Ω => E k ω i j) μ = gaussianReal 0 1)
    (hb : 0 < b) (ht : 0 < t)
    (hBeta : Tendsto (fun k : ℕ => dotProduct (beta k) (beta k)) atTop (𝓝 b))
    (hTheta : Tendsto (fun k : ℕ => dotProduct (theta k) (theta k)) atTop (𝓝 t))
    (hInner : Tendsto (fun k : ℕ => dotProduct (beta k) (theta k)) atTop (𝓝 g))
    (hkappa : 0 < kappa) :
    let v := (kappa * GaussianWishartD2.f1 kappa c) ^ 4 *
      GaussianWishartD2.h1 c (-kappa) * (g ^ 2 + b * t)
    
    0 ≤ v ∧ GaussianWishartD2.ConvergesInLaw μ
      (fun (k : ℕ) (ω : Ω) =>
        let A := E k ω
        let G := ((n k : ℝ)⁻¹ • (Aᵀ * A) +
          kappa • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹
        Real.sqrt (p k : ℝ) * (dotProduct (beta k) (G *ᵥ theta k) -
          GaussianWishartD2.finiteF1 (p k) (n k) kappa * dotProduct (beta k) (theta k)))
      ⟨gaussianReal 0 v.toNNReal, inferInstance⟩
:= by
  /- @proof-region region.root.235a7adbb20e begin -/
  let F : ℕ → ℝ := fun k => GaussianWishartD2.finiteF1 (p k) (n k) kappa
  let q : ℕ → ℝ := fun k => kappa * F k
  let qLim := kappa * GaussianWishartD2.f1 kappa c
  have hp_lim : Tendsto p atTop atTop := by
    have ha : ∀ᶠ k in atTop, c / 2 < (p k : ℝ) / (n k : ℝ) :=
      hAspect.eventually (lt_mem_nhds (show c / 2 < c by linarith))
    have hnR : Tendsto (fun k => (n k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn_lim
    refine tendsto_atTop.2 (fun m => ?_)
    filter_upwards [ha, (tendsto_atTop.1 hnR) ((m : ℝ) / (c / 2))] with k hk hm
    have hhalf : 0 < c / 2 := by positivity
    have hnRpos : 0 < (n k : ℝ) := by exact_mod_cast hn_pos k
    have hh : (m : ℝ) ≤ (p k : ℝ) := calc
      (m : ℝ) ≤ (n k : ℝ) * (c / 2) := (div_le_iff₀ hhalf).1 hm
      _ ≤ (p k : ℝ) := by simpa [mul_comm] using ((lt_div_iff₀ hnRpos).1 hk).le
    exact_mod_cast hh
  have hFC := finite_radial_center_03cbf02d kappa hkappa
  have hFspec (k : ℕ) : 0 < F k ∧ F k < kappa⁻¹ := by
    have H := ((hFC.1 (p k) (n k) (hp_pos k) (hn_pos k)).1 (F k)).2 rfl
    exact ⟨H.1, H.2.1⟩
  have hq_bound (k : ℕ) : |q k| ≤ 1 := by
    rw [show q k = kappa * F k from rfl, abs_of_pos (mul_pos hkappa (hFspec k).1)]
    exact le_of_lt (by simpa [mul_inv_cancel₀ hkappa.ne'] using
      mul_lt_mul_of_pos_left (hFspec k).2 hkappa)
  have hq_lim : Tendsto q atTop (𝓝 qLim) :=
    ((hFC.2 c hc).2 p n hp_pos hn_pos hp_lim hAspect).const_mul kappa
  let X : (k : ℕ) → Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ := fun k ω => (E k ω)ᵀ
  have hX_meas (k : ℕ) : Measurable (X k) := by
    dsimp [X]
    fun_prop
  have hX_indep (k : ℕ) :
      iIndepFun (fun (ij : Fin (p k) × Fin (n k)) ω => X k ω ij.1 ij.2) μ :=
    (hE_indep k).precomp (g := Prod.swap) (by intro a d h; simpa using congrArg Prod.swap h)
  have hX_law (k : ℕ) (i : Fin (p k)) (j : Fin (n k)) :
      Measure.map (fun ω => X k ω i j) μ = gaussianReal 0 1 := hE_law k j i
  have hRadial := normalized_gamma_radial_weak_limit_fe50db8e p hp_pos hp_lim
  let s : ℕ → ℝ := fun k => Real.sqrt (dotProduct (beta k) (beta k))
  let u : ℕ → ℝ := fun k => Real.sqrt (dotProduct (theta k) (theta k))
  have hs : Tendsto s atTop (𝓝 (Real.sqrt b)) :=
    (Real.continuous_sqrt.continuousAt).tendsto.comp hBeta
  have hu : Tendsto u atTop (𝓝 (Real.sqrt t)) :=
    (Real.continuous_sqrt.continuousAt).tendsto.comp hTheta
  let d := Real.sqrt b * Real.sqrt t
  have hd : 0 < d := mul_pos (Real.sqrt_pos.2 hb) (Real.sqrt_pos.2 ht)
  have hd2 : d ^ 2 = b * t := by
    dsimp [d]
    rw [mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt ht.le]
  have hsu : Tendsto (fun k => s k * u k) atTop (𝓝 d) := hs.mul hu
  have hpos : ∀ᶠ k in atTop, 0 < s k ∧ 0 < u k := by
    exact (hs.eventually (lt_mem_nhds (Real.sqrt_pos.2 hb))).and
      (hu.eventually (lt_mem_nhds (Real.sqrt_pos.2 ht)))
  let normUnit (k : ℕ) (w : Fin (p k) → ℝ) : Fin (p k) → ℝ :=
    if 0 < dotProduct w w then (Real.sqrt (dotProduct w w))⁻¹ • w
    else fun i => if i = ⟨0, hp_pos k⟩ then 1 else 0
  have hnormUnit (k : ℕ) (w : Fin (p k) → ℝ) :
      dotProduct (normUnit k w) (normUnit k w) = 1 := by
    unfold normUnit
    split_ifs with h
    · rw [smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul]
      rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
    · unfold dotProduct
      simp
  let pi (k : ℕ) (j : Fin 4) :=
    if j.val % 2 = 0 then normUnit k (beta k) else normUnit k (theta k)
  have hUnit (k : ℕ) (j : Fin 4) : dotProduct (pi k j) (pi k j) = 1 := by
    unfold pi
    split <;> apply hnormUnit
  have hnormBeta {k : ℕ} (hk : 0 < s k) : normUnit k (beta k) = (s k)⁻¹ • beta k := by
    have hh : 0 < dotProduct (beta k) (beta k) := Real.sqrt_pos.1 hk
    simp [normUnit, hh, s]
  have hnormTheta {k : ℕ} (hk : 0 < u k) : normUnit k (theta k) = (u k)⁻¹ • theta k := by
    have hh : 0 < dotProduct (theta k) (theta k) := Real.sqrt_pos.1 hk
    simp [normUnit, hh, u]
  have hCross : Tendsto (fun k => dotProduct (normUnit k (beta k)) (normUnit k (theta k)))
      atTop (𝓝 (g / d)) := by
    apply (hInner.div hsu hd.ne').congr'
    filter_upwards [hpos] with k hk
    rw [hnormBeta hk.1, hnormTheta hk.2, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul, Pi.div_apply]
    field_simp [hk.1.ne', hk.2.ne']
  let r (j l : Fin 4) := qLim ^ 2 * (if j.val % 2 = l.val % 2 then 1 else g / d)
  have hr (j l : Fin 4) : Tendsto (fun k => q k ^ 2 * dotProduct (pi k j) (pi k l))
      atTop (𝓝 (r j l)) := by
    apply (hq_lim.pow 2).mul
    by_cases hj : j.val % 2 = 0 <;> by_cases hl : l.val % 2 = 0
    · simp [pi, hj, hl, hnormUnit, tendsto_const_nhds]
    · simpa [pi, hj, hl, Ne.symm hl] using hCross
    · simpa [pi, hj, hl, dotProduct_comm (normUnit _ (theta _)) (normUnit _ (beta _))] using hCross
    · have he : j.val % 2 = l.val % 2 := by omega
      simp [pi, hj, hl, he, hnormUnit, tendsto_const_nhds]
  let B : (k : ℕ) → Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ :=
    fun k ω => (n k : ℝ)⁻¹ • (E k ω)ᵀ * (E k ω)
  have hB_def (k : ℕ) (ω : Ω) : B k ω = (n k : ℝ)⁻¹ • ((E k ω)ᵀ * E k ω) := by
    dsimp [B]
    rw [Matrix.smul_mul]
  let a (k : ℕ) : ℝ := (p k : ℝ) / Real.sqrt ((p k : ℝ) ^ 2 + 2 * (p k : ℝ))
  have ha_pos (k : ℕ) : 0 < a k := by
    have hpR : 0 < (p k : ℝ) := by exact_mod_cast hp_pos k
    dsimp [a]
    positivity
  let R (k : ℕ) (ω : Ω) := (a k • B k ω + kappa • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹
  let R0 (k : ℕ) (ω : Ω) := (B k ω + kappa • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹
  have hB_psd (k : ℕ) (ω : Ω) : (B k ω).PosSemidef := by
    rw [hB_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by positivity)
  have hR (k : ℕ) (ω : Ω) : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (R k ω)‖ ≤ kappa⁻¹ := by
    let M := Matrix (Fin (p k)) (Fin (p k)) ℝ
    let A : M := a k • B k ω
    have hA : A.PosSemidef := (hB_psd k ω).smul (ha_pos k).le
    let U := hA.isHermitian.eigenvectorUnitary
    let e := (Unitary.conjStarAlgAut ℝ M) U
    let v := hA.isHermitian.eigenvalues
    have hv (i : Fin (p k)) : 0 ≤ v i := hA.eigenvalues_nonneg i
    have hdiag : A = e (Matrix.diagonal v) := by
      simpa [e, U, v, M, Function.comp_def] using hA.isHermitian.spectral_theorem
    let w : Fin (p k) → ℝ := fun i => v i + kappa
    have hw (i : Fin (p k)) : 0 < w i := add_pos_of_nonneg_of_pos (hv i) hkappa
    have hD : A + kappa • (1 : M) = e (Matrix.diagonal w) := by
      change A + kappa • (1 : M) = e (Matrix.diagonal (fun i => v i + kappa))
      rw [← Matrix.diagonal_add v (fun _ => kappa), map_add, ← hdiag]
      have heq : (fun _ : Fin (p k) => kappa) = kappa • (fun _ => (1 : ℝ)) := by
        ext i
        change kappa = kappa * 1
        rw [mul_one]
      rw [heq, Matrix.diagonal_smul, Matrix.diagonal_one, map_smul, map_one]
    have hInv : R k ω = e (Matrix.diagonal (fun i => (w i)⁻¹)) := by
      change (A + kappa • (1 : M))⁻¹ = _
      apply Matrix.inv_eq_right_inv
      rw [hD, ← map_mul, Matrix.diagonal_mul_diagonal, ← map_one e]
      congr 1
      rw [← Matrix.diagonal_one]
      congr 1
      funext i
      exact mul_inv_cancel₀ (hw i).ne'
    rw [hInv]
    exact open scoped Matrix.Norms.L2Operator in by
      rw [Statlib.StatFoundation.Convergence.matrix_toEuclideanCLM_norm_eq_l2_opNorm_real]
      change ‖((Unitary.conjStarAlgAut ℝ M) U) (Matrix.diagonal (fun i => (w i)⁻¹))‖ ≤ _
      rw [Unitary.conjStarAlgAut_apply]
      have hone : ‖(1 : M)‖ ≤ 1 := by
        change ‖(1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)‖ ≤ 1
        rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 (fun i => by simp)
      have hUn : ‖(U : M)‖ ≤ 1 := by
        have hsq := Matrix.l2_opNorm_conjTranspose_mul_self (U : M)
        have hprod : (U : M).conjTranspose * (U : M) = 1 :=
          Unitary.star_mul_self_of_mem U.property
        rw [hprod] at hsq
        nlinarith [norm_nonneg (U : M)]
      have hUstar : ‖star (U : M)‖ ≤ 1 := by
        rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
        exact hUn
      let D : M := Matrix.diagonal (fun i => (w i)⁻¹)
      calc
        ‖(U : M) * D * star (U : M)‖ ≤ ‖(U : M) * D‖ * ‖star (U : M)‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖(U : M) * D‖ * 1 := mul_le_mul_of_nonneg_left hUstar (norm_nonneg _)
        _ = ‖(U : M) * D‖ := mul_one _
        _ ≤ ‖(U : M)‖ * ‖D‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * ‖D‖ := mul_le_mul_of_nonneg_right hUn (norm_nonneg _)
        _ = ‖D‖ := one_mul _
        _ ≤ kappa⁻¹ := by
          dsimp [D]
          rw [Matrix.l2_opNorm_diagonal]
          apply (pi_norm_le_iff_of_nonneg (by positivity)).2
          intro i
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hw i))]
          exact inv_le_inv₀ (hw i) hkappa |>.2 (by dsimp [w]; linarith [hv i])
  have hCLT := ext_yin_and_zhou_theorem_2_3_gaussian_identity_6515c10a μ n p
    hn_pos hp_pos hn_lim X hX_meas hX_indep hX_law c (-kappa) hc (neg_lt_zero.mpr hkappa)
    hAspect hRadial pi hUnit r
  have hCLT' := hCLT
    (by intro k ω; simpa only [X, Matrix.transpose_transpose, sub_neg_eq_add,
      neg_smul, abs_neg, abs_of_pos hkappa, sub_neg_eq_add, hB_def, R, a] using hR k ω)
    (by simpa only [neg_neg, q, F] using hq_bound)
    (by simpa only [neg_neg, q, F] using hr)
  have hqdiv (k : ℕ) : kappa * GaussianWishartD2.finiteF1 (p k) (n k) kappa / (-kappa) = -F k := by
    dsimp [F]
    field_simp [hkappa.ne']
  simp only [neg_neg, X, Matrix.transpose_transpose, neg_smul, sub_neg_eq_add,
    ← hB_def, hqdiv, neg_mul, ← sub_eq_add_neg] at hCLT'
  let Z (k : ℕ) (ω : Ω) := Real.sqrt (p k : ℝ) *
    (dotProduct (pi k 0) (R k ω *ᵥ pi k 1) - F k * dotProduct (pi k 0) (pi k 1))
  obtain ⟨ν, hgauss, hint, hmean, hvar, _, _, hM, hMlim⟩ := hCLT'
  let P : ProbabilityMeasure Ω := ⟨μ, inferInstance⟩
  have hf : AEMeasurable (Prod.fst : ℝ × ℝ → ℝ) (ν : Measure (ℝ × ℝ)) :=
    continuous_fst.measurable.aemeasurable
  have hZ (k : ℕ) : AEMeasurable (Z k) μ := continuous_fst.measurable.comp_aemeasurable (hM k)
  have hZlim : Tendsto (fun k => P.map (hZ k)) atTop (𝓝 (ν.map hf)) := by
    have H := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hMlim continuous_fst
    apply H.congr'
    apply Eventually.of_forall
    intro k
    apply ProbabilityMeasure.toMeasure_injective
    ext A hA
    rw [ProbabilityMeasure.map_apply' _ _ hA, ProbabilityMeasure.map_apply' _ _ (continuous_fst.measurable hA),
      ProbabilityMeasure.map_apply' _ _ hA]
    rfl
  let L : (ℝ × ℝ) →L[ℝ] ℝ := d • ContinuousLinearMap.fst ℝ ℝ ℝ
  let v := qLim ^ 4 * GaussianWishartD2.h1 c (-kappa) * (g ^ 2 + b * t)
  have hvarL : variance L (ν : Measure (ℝ × ℝ)) = v := by
    change variance (fun x : ℝ × ℝ => d * x.1) (ν : Measure (ℝ × ℝ)) = v
    rw [variance_const_mul, hvar]
    norm_num [r, v]
    rw [← hd2]
    field_simp [hd.ne']
    <;> ring
  have hv : 0 ≤ v := hvarL ▸ variance_nonneg L (ν : Measure (ℝ × ℝ))
  have hmeanL : (∫ x : ℝ × ℝ, L x ∂(ν : Measure (ℝ × ℝ))) = 0 := by
    rw [← show L 0 = 0 from map_zero L, ← hmean]
    exact L.integral_comp_comm (𝕜 := ℝ) hint
  let target : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v.toNNReal, inferInstance⟩
  have hTarget : ν.map (aemeasurable_const.mul hf : AEMeasurable (fun x : ℝ × ℝ => d * x.1) (ν : Measure (ℝ × ℝ))) = target := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map L (ν : Measure (ℝ × ℝ)) = gaussianReal 0 v.toNNReal
    letI : IsGaussian (ν : Measure (ℝ × ℝ)) := hgauss
    rw [IsGaussian.map_eq_gaussianReal L, hmeanL, hvarL]
  let T (J : (k : ℕ) → Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ) (k : ℕ) (ω : Ω) :=
    Real.sqrt (p k : ℝ) * (dotProduct (beta k) (J k ω *ᵥ theta k) - F k * dotProduct (beta k) (theta k))
  have hT_eq : ∀ᶠ k in atTop, (fun ω => (s k * u k) * Z k ω) = T R k := by
    filter_upwards [hpos] with k hk
    funext ω
    dsimp [Z, T]
    simp only [pi, Fin.val_zero, Nat.zero_mod, if_true]
    have hpi : pi k 1 = normUnit k (theta k) := by norm_num [pi]
    change (s k * u k) * (Real.sqrt (p k : ℝ) *
      (dotProduct (normUnit k (beta k)) (R k ω *ᵥ pi k 1) - F k * dotProduct (normUnit k (beta k)) (pi k 1))) = _
    rw [hpi, hnormBeta hk.1, hnormTheta hk.2, Matrix.mulVec_smul]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp [hk.1.ne', hk.2.ne'] <;> ring
  have hscaleProb : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k => μ {ω : Ω | ε ≤ |s k * u k - d|}) atTop (𝓝 0) := by
    intro ε hε
    have he : ∀ᶠ k in atTop, |s k * u k - d| < ε := by
      have hh : Tendsto (fun k => |s k * u k - d|) atTop (𝓝 0) := by
        simpa using (hsu.sub_const d).abs
      exact hh.eventually (gt_mem_nhds hε)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with k hk
    have hset : {ω : Ω | ε ≤ |s k * u k - d|} = ∅ := by
      ext ω
      simp [not_le.mpr hk]
    rw [hset, measure_empty]
  have hSl := statopia_math_node_424512810_176da973 (Ω := fun _ => Ω) (fun _ => P) ν
    Z (fun k _ => s k * u k) Prod.fst d hZ (fun _ => aemeasurable_const) hf
  have hScaled := (hSl.2 hZlim hscaleProb).2.1
  rw [hTarget] at hScaled
  have hMeasInv (k : ℕ) : Measurable (fun A : Matrix (Fin (p k)) (Fin (p k)) ℝ => A⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (continuous_id.matrix_det.measurable.inv).smul (continuous_id.matrix_adjugate.measurable)
  have hBmeas (k : ℕ) : Measurable (B k) := by
    have hC : Continuous (fun A : Matrix (Fin (n k)) (Fin (p k)) ℝ =>
        (n k : ℝ)⁻¹ • Aᵀ * A) :=
      (continuous_const.smul continuous_id.matrix_transpose).matrix_mul continuous_id
    exact hC.measurable.comp (hE_meas k)
  have hRmeas (k : ℕ) : Measurable (R k) := by
    exact (hMeasInv k).comp ((measurable_const.smul (hBmeas k)).add measurable_const)
  have hR0meas (k : ℕ) : Measurable (R0 k) := by
    exact (hMeasInv k).comp ((hBmeas k).add measurable_const)
  have hTmeas (J : (k : ℕ) → Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ)
      (hJ : ∀ k, Measurable (J k)) (k : ℕ) : AEMeasurable (T J k) μ := by
    have hC : Continuous (fun A : Matrix (Fin (p k)) (Fin (p k)) ℝ =>
        Real.sqrt (p k : ℝ) * (dotProduct (beta k) (A *ᵥ theta k) - F k * dotProduct (beta k) (theta k))) :=
      continuous_const.mul ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).sub continuous_const)
    exact (hC.measurable.comp (hJ k)).aemeasurable
  have hTR : Tendsto (fun k => P.map (hTmeas R hRmeas k)) atTop (𝓝 target) := by
    apply hScaled.congr'
    filter_upwards [hT_eq] with k hk
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [hk]
  have ha_eq (k : ℕ) : a k = (Real.sqrt (1 + 2 / (p k : ℝ)))⁻¹ := by
    have hp' : 0 < (p k : ℝ) := by exact_mod_cast hp_pos k
    have he : (p k : ℝ) ^ 2 + 2 * (p k : ℝ) = (p k : ℝ) ^ 2 * (1 + 2 / (p k : ℝ)) := by
      field_simp
    dsimp [a]
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp'.le]
    have hpos' : 0 < Real.sqrt (1 + 2 / (p k : ℝ)) := by positivity
    field_simp
  let W (k : ℕ) (ω : Ω) := Real.sqrt (p k : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (R0 k ω - R k ω)‖
  have hW : TendstoInMeasure μ W atTop (fun _ => (0 : ℝ)) := by
    have H := wishart_resolvent_rescaling_d64c1da2 μ n p E c kappa hn_pos hp_pos hn_lim hc
      hAspect hE_meas hE_indep hE_law hkappa
    refine TendstoInMeasure.congr (fun k => Eventually.of_forall (fun ω => ?_)) (EventuallyEq.rfl) H
    change Real.sqrt (p k : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (p k))
      (((Real.sqrt (1 + 2 / (p k : ℝ)))⁻¹ • ((n k : ℝ)⁻¹ • ((E k ω)ᵀ * E k ω)) + kappa • 1)⁻¹ -
      (((n k : ℝ)⁻¹ • ((E k ω)ᵀ * E k ω)) + kappa • 1)⁻¹)‖ = W k ω
    rw [← ha_eq, ← hB_def]
    change Real.sqrt (p k : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (R k ω - R0 k ω)‖ = W k ω
    simp only [W, map_sub]
    rw [norm_sub_rev]
  let D (k : ℕ) (ω : Ω) := T R0 k ω - T R k ω
  have hDmeas (k : ℕ) : AEMeasurable (D k) μ := (hTmeas R0 hR0meas k).sub (hTmeas R hRmeas k)
  have hD_bound (k : ℕ) (ω : Ω) : |D k ω| ≤ (s k * u k) * W k ω := by
    let Lk := Matrix.toEuclideanCLM (𝕜 := ℝ) (R0 k ω - R k ω)
    let βk : EuclideanSpace ℝ (Fin (p k)) := WithLp.toLp 2 (beta k)
    let θk : EuclideanSpace ℝ (Fin (p k)) := WithLp.toLp 2 (theta k)
    have hβk : ‖βk‖ = s k := by
      rw [EuclideanSpace.norm_eq]
      simp [βk, s, dotProduct, Real.norm_eq_abs, pow_two]
    have hθk : ‖θk‖ = u k := by
      rw [EuclideanSpace.norm_eq]
      simp [θk, u, dotProduct, Real.norm_eq_abs, pow_two]
    have hi : inner ℝ βk (Lk θk) = dotProduct (beta k) ((R0 k ω - R k ω) *ᵥ theta k) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Lk, θk, βk, star_trivial]
      exact dotProduct_comm _ _
    have hde : D k ω = Real.sqrt (p k : ℝ) * inner ℝ βk (Lk θk) := by
      simp only [D, T, hi, Matrix.sub_mulVec, dotProduct_sub]
      ring
    rw [hde, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt (p k : ℝ) * (‖βk‖ * ‖Lk θk‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (p k : ℝ) * (‖βk‖ * (‖Lk‖ * ‖θk‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Lk.le_opNorm _) (norm_nonneg _)) (Real.sqrt_nonneg _)
      _ = _ := by rw [hβk, hθk]; change _ = (s k * u k) * (Real.sqrt (p k : ℝ) * ‖Lk‖); ring
  have hDprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun k => μ {ω : Ω | ε ≤ |D k ω - 0|}) atTop (𝓝 0) := by
    intro ε hε
    have hdp : 0 < d + 1 := by positivity
    have hTail := (tendstoInMeasure_iff_norm.1 hW) (ε / (d + 1)) (div_pos hε hdp)
    simp only [sub_zero, Real.norm_eq_abs] at hTail ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTail
      (Eventually.of_forall (fun _ => zero_le _)) ?_
    filter_upwards [hsu.eventually (gt_mem_nhds (show d < d + 1 by linarith))] with k hk
    apply measure_mono
    intro ω hω
    change ε ≤ |D k ω| at hω
    change ε / (d + 1) ≤ |W k ω|
    apply (div_le_iff₀ hdp).2
    have hWnonneg : 0 ≤ W k ω := by dsimp [W]; positivity
    rw [abs_of_nonneg hWnonneg, mul_comm]
    exact hω.trans ((hD_bound k ω).trans (mul_le_mul_of_nonneg_right hk.le hWnonneg))
  let hid : AEMeasurable (id : ℝ → ℝ) (target : Measure ℝ) := measurable_id.aemeasurable
  have hId : target.map hid = target := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]
  have hSl0 := statopia_math_node_424512810_176da973 (Ω := fun _ => Ω) (fun _ => P) target
    (T R) D id 0 (hTmeas R hRmeas) hDmeas hid
  have hAdd := (hSl0.2 (hId.symm ▸ hTR) hDprob).1
  have hAddTarget : target.map (hid.add (aemeasurable_const (b := (0 : ℝ)))) = target := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, add_zero, Measure.map_id]
  rw [hAddTarget] at hAdd
  have hTR0 : Tendsto (fun k => P.map (hTmeas R0 hR0meas k)) atTop (𝓝 target) := by
    apply hAdd.congr'
    apply Eventually.of_forall
    intro k
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    apply Measure.map_congr
    apply Eventually.of_forall
    intro ω
    simp [D]
  change 0 ≤ v ∧ GaussianWishartD2.ConvergesInLaw μ _ target
  refine ⟨hv, ?_⟩
  have hEq : T R0 = (fun k ω => Real.sqrt (p k : ℝ) *
      (dotProduct (beta k) (((n k : ℝ)⁻¹ • ((E k ω)ᵀ * E k ω) + kappa • 1)⁻¹ *ᵥ theta k) -
        F k * dotProduct (beta k) (theta k))) := by
    funext k ω
    simp only [T, R0, hB_def]
  have H : GaussianWishartD2.ConvergesInLaw μ (T R0) target := ⟨hTmeas R0 hR0meas, hTR0⟩
  rw [hEq] at H
  exact H
  /- @proof-region region.root.235a7adbb20e end -/

end

end Statlib.Imported

