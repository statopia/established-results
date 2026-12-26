import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base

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
theorem pointwise_to_simultaneous_sup_resolvent_25824a20 : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (H : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℂ)
    (hH_meas : ∀ (n : ℕ), 2 ≤ n → ∀ i j : Fin n,
      Measurable (fun ω : Ω => H n ω i j))
    (hH_herm : ∀ (n : ℕ), 2 ≤ n → ∀ ω : Ω, (H n ω).IsHermitian)
    (v w : (n : ℕ) → Fin n → ℂ)
    (hv : ∀ n : ℕ, 2 ≤ n → ∑ i : Fin n, ‖v n i‖ ^ 2 = (1 : ℝ))
    (hw : ∀ n : ℕ, 2 ≤ n → ∑ i : Fin n, ‖w n i‖ ^ 2 = (1 : ℝ))
    (h_tail : ∀ (ε D : ℝ), 0 < ε → 0 < D → ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ (n : ℕ), N0 ≤ n → ∀ z : ℂ,
        (|z.re| ≤ (19 : ℝ) / 2 ∧
          (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ z.im ∧
          z.im ≤ (19 : ℝ) / 2) →
        μ.real {ω : Ω |
          ((n : ℝ) ^ ε) * ((n : ℝ) ^ (-(1 / 4 : ℝ))) <
            ‖conjInner (w n)
              ((((H n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ -
                (∫ t : ℝ, (((t : ℂ) - z)⁻¹) ∂
                  (Statlib.RandomMatrix.Vocabulary.semicircleMeasure : Measure ℝ)) •
                  (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec (v n)))‖}
          ≤ (n : ℝ) ^ (-D)),
    ∀ᵐ ω ∂μ,
      ∀ᶠ n : ℕ in atTop,
        ∀ z : ℂ,
          (|z.re| ≤ (19 : ℝ) / 2 ∧
            (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ z.im ∧
            z.im ≤ (19 : ℝ) / 2) →
          ‖conjInner (w n)
            ((((H n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ -
              (∫ t : ℝ, (((t : ℂ) - z)⁻¹) ∂
                (Statlib.RandomMatrix.Vocabulary.semicircleMeasure : Measure ℝ)) •
                (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec (v n)))‖
            ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
  /- @proof-region region.target-node.session.7e6d926cb7343fb4 begin -/
  classical
  intro Ω _ μ _ H hH_meas hH_herm v w hv hw h_tail
  haveI hsc_prob : IsProbabilityMeasure
      (Statlib.RandomMatrix.Vocabulary.semicircleMeasure : Measure ℝ) :=
    Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure
  let F : (n : ℕ) → Ω → ℂ → ℂ := fun n ω z =>
    conjInner (w n)
      ((((H n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ -
        (∫ t : ℝ, (((t : ℂ) - z)⁻¹) ∂
          (Statlib.RandomMatrix.Vocabulary.semicircleMeasure : Measure ℝ)) •
          (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec (v n)))
  change ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ z : ℂ,
    (|z.re| ≤ (19 : ℝ) / 2 ∧
      (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ z.im ∧ z.im ≤ (19 : ℝ) / 2) →
    ‖F n ω z‖ ≤ (n : ℝ) ^ (-(1 / 8 : ℝ))
  let Dn : ℕ → Set ℂ := fun n =>
    {z : ℂ | |z.re| ≤ (19 : ℝ) / 2 ∧
      (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ z.im ∧ z.im ≤ (19 : ℝ) / 2}
  let toE : {m : ℕ} → (Fin m → ℂ) → EuclideanSpace ℂ (Fin m) :=
    fun {m} x => (EuclideanSpace.equiv (Fin m) ℂ).symm x
  have htoE_norm_sq : ∀ {m : ℕ} (x : Fin m → ℂ),
      ‖toE x‖ ^ 2 = ∑ i : Fin m, ‖x i‖ ^ 2 := by
    intro m x
    dsimp [toE]
    rw [EuclideanSpace.norm_sq_eq]
  have htoE_inner : ∀ {m : ℕ} (u z : Fin m → ℂ),
      conjInner u z = inner ℂ (toE u) (toE z) := by
    intro m u z
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [conjInner, dotProduct, toE, mul_comm]
  have hconj_sub : ∀ {m : ℕ} (u x y : Fin m → ℂ),
      conjInner u (x - y) = conjInner u x - conjInner u y := by
    intro m u x y
    simp [conjInner, mul_sub, Finset.sum_sub_distrib]
  have hconj_smul : ∀ {m : ℕ} (u x : Fin m → ℂ) (c : ℂ),
      conjInner u (c • x) = c * conjInner u x := by
    intro m u x c
    simp only [conjInner, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have htoE_v_norm : ∀ (n : ℕ), 2 ≤ n → ‖toE (v n)‖ = 1 := by
    intro n hn
    have hsq := htoE_norm_sq (v n)
    rw [hv n hn] at hsq
    nlinarith [norm_nonneg (toE (v n))]
  have htoE_w_norm : ∀ (n : ℕ), 2 ≤ n → ‖toE (w n)‖ = 1 := by
    intro n hn
    have hsq := htoE_norm_sq (w n)
    rw [hw n hn] at hsq
    nlinarith [norm_nonneg (toE (w n))]
  have h_inv_bound : ∀ (n : ℕ), 2 ≤ n → ∀ (ω : Ω), ∀ z : ℂ,
      z ∈ Dn n →
      IsUnit (H n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      ∀ x : Fin n → ℂ,
        ‖toE (((H n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec x)‖
          ≤ z.im⁻¹ * ‖toE x‖ := by
    intro n hn ω z hz
    let A : Matrix (Fin n) (Fin n) ℂ :=
      H n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)
    have hzim_pos : 0 < z.im := by
      have hbase : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
      exact lt_of_lt_of_le hbase hz.2.1
    have hconj_self : ∀ y : Fin n → ℂ,
        conjInner y y = ((∑ i : Fin n, ‖y i‖ ^ 2 : ℝ) : ℂ) := by
      intro y
      rw [conjInner]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_pow]
    have himag : ∀ y : Fin n → ℂ,
        (conjInner y (A.mulVec y)).im =
          -(z.im * ∑ i : Fin n, ‖y i‖ ^ 2) := by
      intro y
      have hHim : (conjInner y ((H n ω).mulVec y)).im = 0 := by
        simpa [conjInner, dotProduct] using
          (hH_herm n hn ω).im_star_dotProduct_mulVec_self y
      have hAvec : A.mulVec y = (H n ω).mulVec y - z • y := by
        dsimp [A]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hlin : conjInner y (A.mulVec y) =
          conjInner y ((H n ω).mulVec y) - z * conjInner y y := by
        rw [hAvec]
        have hsub : conjInner y ((H n ω).mulVec y - z • y) =
            conjInner y ((H n ω).mulVec y) - conjInner y (z • y) := by
          simp [conjInner, mul_sub, Finset.sum_sub_distrib]
        have hsmul : conjInner y (z • y) = z * conjInner y y := by
          simp only [conjInner, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hsub, hsmul]
      rw [hlin, hconj_self, Complex.sub_im, Complex.mul_im, hHim]
      rw [Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hA_zero : ∀ y : Fin n → ℂ, A.mulVec y = 0 → y = 0 := by
      intro y hy
      have hSzero : (∑ i : Fin n, ‖y i‖ ^ 2 : ℝ) = 0 := by
        have him := himag y
        rw [hy] at him
        simp [conjInner] at him
        exact him.resolve_left hzim_pos.ne'
      have hnorm0 : ‖toE y‖ = 0 := by
        have hsq := htoE_norm_sq y
        have h0 : ‖toE y‖ ^ 2 = 0 := by simpa [hSzero] using hsq
        exact sq_eq_zero_iff.mp h0
      have hEy : toE y = 0 := norm_eq_zero.mp hnorm0
      have := congrArg (fun w : EuclideanSpace ℂ (Fin n) => w.ofLp) hEy
      simpa [toE] using this
    have hA_unit : IsUnit A := by
      rw [← Matrix.mulVec_injective_iff_isUnit]
      intro y y' hyy'
      have hsub0 : A.mulVec (y - y') = 0 := by
        simp [Matrix.mulVec_sub, hyy']
      have := hA_zero (y - y') hsub0
      exact sub_eq_zero.mp this
    refine ⟨hA_unit, ?_⟩
    intro x
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
    let y : Fin n → ℂ := A⁻¹.mulVec x
    have hAy : A.mulVec y = x := by
      dsimp [y]
      have h1 : A.mulVec (A⁻¹.mulVec x) = (A * A⁻¹).mulVec x := by
        rw [Matrix.mulVec_mulVec]
      rw [h1, Matrix.mul_nonsing_inv A hdet]
      simp
    have hS_nonneg : 0 ≤ (∑ i : Fin n, ‖y i‖ ^ 2 : ℝ) := by positivity
    have hlower : z.im * (∑ i : Fin n, ‖y i‖ ^ 2) ≤ ‖conjInner y x‖ := by
      have him := himag y
      rw [hAy] at him
      have him' : (conjInner y x).im = -(z.im * ∑ i : Fin n, ‖y i‖ ^ 2) := him
      have habs : |(conjInner y x).im| ≤ ‖conjInner y x‖ :=
        Complex.abs_im_le_norm (conjInner y x)
      rw [him', abs_neg, abs_of_nonneg (mul_nonneg hzim_pos.le hS_nonneg)] at habs
      exact habs
    have hCS : ‖conjInner y x‖ ≤ ‖toE y‖ * ‖toE x‖ := by
      rw [htoE_inner]
      exact norm_inner_le_norm _ _
    have hnorm_sq : ‖toE y‖ ^ 2 = ∑ i : Fin n, ‖y i‖ ^ 2 := htoE_norm_sq y
    have hpoly : z.im * ‖toE y‖ ^ 2 ≤ ‖toE y‖ * ‖toE x‖ := by
      nlinarith [hlower, hCS, hnorm_sq]
    have ha_nonneg : 0 ≤ ‖toE y‖ := norm_nonneg _
    have hmain : z.im * ‖toE y‖ ≤ ‖toE x‖ := by
      by_cases hzero : ‖toE y‖ = 0
      · simp [hzero]
      · have hpos : 0 < ‖toE y‖ := lt_of_le_of_ne ha_nonneg (Ne.symm hzero)
        have hpoly' : (z.im * ‖toE y‖) * ‖toE y‖ ≤ ‖toE x‖ * ‖toE y‖ := by
          nlinarith [hpoly]
        exact le_of_mul_le_mul_right hpoly' hpos
    calc
      ‖toE (A⁻¹.mulVec x)‖ = ‖toE y‖ := by rfl
      _ = z.im⁻¹ * (z.im * ‖toE y‖) := by field_simp [hzim_pos.ne']
      _ ≤ z.im⁻¹ * ‖toE x‖ :=
        mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hzim_pos.le)
  have h_lip : ∀ (n : ℕ), 2 ≤ n → ∀ (ω : Ω), ∀ z z' : ℂ,
      z ∈ Dn n → z' ∈ Dn n →
      ‖F n ω z - F n ω z'‖ ≤ 2 * (n : ℝ) * ‖z - z'‖ := by
    intro n hn ω z z' hz hz'
    have hn_pos_nat : 0 < n := by omega
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn_pos_nat
    have hn_half_pos : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos hn_pos _
    have hzim_pos : 0 < z.im := lt_of_lt_of_le hn_half_pos hz.2.1
    have hzim'_pos : 0 < z'.im := lt_of_lt_of_le hn_half_pos hz'.2.1
    obtain ⟨hA_unit, hinv_z⟩ := h_inv_bound n hn ω z hz
    obtain ⟨hB_unit, hinv_z'⟩ := h_inv_bound n hn ω z' hz'
    have hdetz : IsUnit (H n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hA_unit
    have hdetz' : IsUnit (H n ω - z' • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hB_unit
    let A : Matrix (Fin n) (Fin n) ℂ :=
      H n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)
    let B : Matrix (Fin n) (Fin n) ℂ :=
      H n ω - z' • (1 : Matrix (Fin n) (Fin n) ℂ)
    let Rz : Matrix (Fin n) (Fin n) ℂ := A⁻¹
    let Rz' : Matrix (Fin n) (Fin n) ℂ := B⁻¹
    have hBA : B - A = (z - z') • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      simp [A, B, Matrix.sub_apply, Matrix.smul_apply]
      ring
    have hdiff : Rz - Rz' =
        Rz * ((z - z') • (1 : Matrix (Fin n) (Fin n) ℂ)) * Rz' := by
      have h2 : Rz - Rz' = (Rz * B) * Rz' - (Rz * A) * Rz' := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hdetz', Matrix.mul_one]
        rw [Matrix.nonsing_inv_mul A hdetz, Matrix.one_mul]
      calc
        Rz - Rz' = (Rz * B) * Rz' - (Rz * A) * Rz' := h2
        _ = (Rz * (B - A)) * Rz' := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = Rz * ((z - z') • (1 : Matrix (Fin n) (Fin n) ℂ)) * Rz' := by
          rw [hBA]
    have hvec_eq : (Rz - Rz').mulVec (v n) =
        Rz.mulVec ((z - z') • (Rz'.mulVec (v n))) := by
      rw [hdiff, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have htoE_smul : ∀ (c : ℂ) (x : Fin n → ℂ),
        toE (c • x) = c • toE x := by
      intro c x
      dsimp [toE]
    have hnhalf_sq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
        ((n : ℝ) ^ (-(1 / 2 : ℝ))) = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_add hn_pos]
      norm_num
      rw [Real.rpow_neg hn_pos.le 1, Real.rpow_one]
    have hprod_ge : (n : ℝ)⁻¹ ≤ z.im * z'.im := by
      calc
        (n : ℝ)⁻¹ = ((n : ℝ) ^ (-(1 / 2 : ℝ))) *
            ((n : ℝ) ^ (-(1 / 2 : ℝ))) := hnhalf_sq.symm
        _ ≤ z.im * z'.im := by
          exact mul_le_mul hz.2.1 hz'.2.1 hn_half_pos.le
            (le_trans hn_half_pos.le hz.2.1)
    have hprod_inv_le : (z.im * z'.im)⁻¹ ≤ (n : ℝ) := by
      rw [show (n : ℝ) = ((n : ℝ)⁻¹)⁻¹ by simp]
      gcongr
    have hzinv_prod_le : z.im⁻¹ * z'.im⁻¹ ≤ (n : ℝ) := by
      have : z.im⁻¹ * z'.im⁻¹ = (z.im * z'.im)⁻¹ := by rw [mul_inv]
      rw [this]
      exact hprod_inv_le
    have hres_vec : ‖toE ((Rz - Rz').mulVec (v n))‖ ≤
        (n : ℝ) * ‖z - z'‖ := by
      rw [hvec_eq]
      have h1 := hinv_z ((z - z') • (Rz'.mulVec (v n)))
      have h2 := hinv_z' (v n)
      have hstep1 : ‖toE (Rz.mulVec ((z - z') • (Rz'.mulVec (v n))))‖ ≤
          z.im⁻¹ * (‖z - z'‖ * ‖toE (Rz'.mulVec (v n))‖) := by
        calc
          ‖toE (Rz.mulVec ((z - z') • (Rz'.mulVec (v n))))‖
              ≤ z.im⁻¹ * ‖toE ((z - z') • (Rz'.mulVec (v n)))‖ := h1
          _ = z.im⁻¹ * (‖z - z'‖ * ‖toE (Rz'.mulVec (v n))‖) := by
            rw [htoE_smul, norm_smul]
      have hstep2 : ‖toE (Rz'.mulVec (v n))‖ ≤
          z'.im⁻¹ * ‖toE (v n)‖ := h2
      have hw1 : ‖toE (v n)‖ = 1 := htoE_v_norm n hn
      calc
        ‖toE (Rz.mulVec ((z - z') • (Rz'.mulVec (v n))))‖
            ≤ z.im⁻¹ * (‖z - z'‖ * ‖toE (Rz'.mulVec (v n))‖) := hstep1
        _ ≤ z.im⁻¹ * (‖z - z'‖ * (z'.im⁻¹ * ‖toE (v n)‖)) := by
          gcongr
        _ = (z.im⁻¹ * z'.im⁻¹) * ‖z - z'‖ := by
          rw [hw1]; ring
        _ ≤ (n : ℝ) * ‖z - z'‖ := by
          exact mul_le_mul_of_nonneg_right hzinv_prod_le (norm_nonneg _)
    let mz : ℂ := ∫ t : ℝ, (((t : ℂ) - z)⁻¹) ∂
      (Statlib.RandomMatrix.Vocabulary.semicircleMeasure : Measure ℝ)
    let mz' : ℂ := ∫ t : ℝ, (((t : ℂ) - z')⁻¹) ∂
      (Statlib.RandomMatrix.Vocabulary.semicircleMeasure : Measure ℝ)
    have hnorm_ge_im : ∀ (zz : ℂ), 0 < zz.im → ∀ t : ℝ,
        zz.im ≤ ‖(t : ℂ) - zz‖ := by
      intro zz hzzim t
      have h1 : |((t : ℂ) - zz).im| ≤ ‖(t : ℂ) - zz‖ :=
        Complex.abs_im_le_norm _
      have him : ((t : ℂ) - zz).im = -zz.im := by simp
      rw [him, abs_neg, abs_of_pos hzzim] at h1
      exact h1
    have hInt : ∀ (zz : ℂ), 0 < zz.im →
        Integrable (fun t : ℝ => (((t : ℂ) - zz)⁻¹))
          (Statlib.RandomMatrix.Vocabulary.semicircleMeasure : Measure ℝ) := by
      intro zz hzzim
      apply Integrable.of_bound (C := zz.im⁻¹)
      · have hm : Measurable fun t : ℝ => (((t : ℂ) - zz)⁻¹) := by
          measurability
        exact hm.aestronglyMeasurable
      · filter_upwards with t
        rw [norm_inv]
        gcongr
        exact hnorm_ge_im zz hzzim t
    have hIntz := hInt z hzim_pos
    have hIntz' := hInt z' hzim'_pos
    have hdiff_term : ∀ t : ℝ,
        ‖((((t : ℂ) - z)⁻¹) - (((t : ℂ) - z')⁻¹))‖ ≤
          (n : ℝ) * ‖z - z'‖ := by
      intro t
      let a : ℂ := (t : ℂ) - z
      let b : ℂ := (t : ℂ) - z'
      have ha_pos_norm : 0 < ‖a‖ := by
        have := hnorm_ge_im z hzim_pos t
        exact lt_of_lt_of_le hzim_pos (by simpa [a] using this)
      have hb_pos_norm : 0 < ‖b‖ := by
        have := hnorm_ge_im z' hzim'_pos t
        exact lt_of_lt_of_le hzim'_pos (by simpa [b] using this)
      have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp ha_pos_norm.ne'
      have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp hb_pos_norm.ne'
      have hformula : a⁻¹ - b⁻¹ = (z - z') * (a * b)⁻¹ := by
        field_simp [ha_ne, hb_ne]
        ring
      have hden_ge : z.im * z'.im ≤ ‖a‖ * ‖b‖ := by
        have ha : z.im ≤ ‖a‖ := by simpa [a] using hnorm_ge_im z hzim_pos t
        have hb : z'.im ≤ ‖b‖ := by simpa [b] using hnorm_ge_im z' hzim'_pos t
        exact mul_le_mul ha hb hzim'_pos.le (le_trans hzim_pos.le ha)
      have hden_inv_le : (‖a‖ * ‖b‖)⁻¹ ≤ (z.im * z'.im)⁻¹ := by
        gcongr
      have hden_final : (‖a‖ * ‖b‖)⁻¹ ≤ (n : ℝ) :=
        le_trans hden_inv_le hprod_inv_le
      calc
        ‖a⁻¹ - b⁻¹‖ = ‖(z - z') * (a * b)⁻¹‖ := by rw [hformula]
        _ = ‖z - z'‖ * (‖a‖ * ‖b‖)⁻¹ := by
          rw [norm_mul, norm_inv, norm_mul]
        _ ≤ ‖z - z'‖ * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hden_final (norm_nonneg _)
        _ = (n : ℝ) * ‖z - z'‖ := by ring
    have hm_bound : ‖mz - mz'‖ ≤ (n : ℝ) * ‖z - z'‖ := by
      have hsubint : mz - mz' =
          ∫ t : ℝ, ((((t : ℂ) - z)⁻¹) - (((t : ℂ) - z')⁻¹)) ∂
            (Statlib.RandomMatrix.Vocabulary.semicircleMeasure : Measure ℝ) := by
        dsimp [mz, mz']
        rw [integral_sub hIntz hIntz']
      rw [hsubint]
      have hbound_int := norm_integral_le_integral_norm
        (fun t : ℝ => ((((t : ℂ) - z)⁻¹) - (((t : ℂ) - z')⁻¹)))
        (μ := (Statlib.RandomMatrix.Vocabulary.semicircleMeasure : Measure ℝ))
      refine le_trans hbound_int ?_
      have hnorm_int : Integrable
          (fun t : ℝ => ‖(((t : ℂ) - z)⁻¹) - (((t : ℂ) - z')⁻¹)‖)
          (Statlib.RandomMatrix.Vocabulary.semicircleMeasure : Measure ℝ) :=
        (hIntz.sub hIntz').norm
      have hconst_int : Integrable
          (fun _ : ℝ => (n : ℝ) * ‖z - z'‖)
          (Statlib.RandomMatrix.Vocabulary.semicircleMeasure : Measure ℝ) :=
        integrable_const _
      have hmono := integral_mono hnorm_int hconst_int hdiff_term
      simpa using hmono
    have hconj_w_v_bound : ‖conjInner (w n) (v n)‖ ≤ 1 := by
      have hCS : ‖conjInner (w n) (v n)‖ ≤
          ‖toE (w n)‖ * ‖toE (v n)‖ := by
        rw [htoE_inner]
        exact norm_inner_le_norm _ _
      simpa [htoE_w_norm n hn, htoE_v_norm n hn] using hCS
    have hconj_res_bound : ‖conjInner (w n) ((Rz - Rz').mulVec (v n))‖ ≤
        (n : ℝ) * ‖z - z'‖ := by
      have hCS : ‖conjInner (w n) ((Rz - Rz').mulVec (v n))‖ ≤
          ‖toE (w n)‖ * ‖toE ((Rz - Rz').mulVec (v n))‖ := by
        rw [htoE_inner]
        exact norm_inner_le_norm _ _
      calc
        ‖conjInner (w n) ((Rz - Rz').mulVec (v n))‖
            ≤ ‖toE (w n)‖ * ‖toE ((Rz - Rz').mulVec (v n))‖ := hCS
        _ ≤ 1 * ((n : ℝ) * ‖z - z'‖) := by
          rw [htoE_w_norm n hn]
          exact mul_le_mul_of_nonneg_left hres_vec zero_le_one
        _ = (n : ℝ) * ‖z - z'‖ := by ring
    have hF_eq : F n ω z - F n ω z' =
        conjInner (w n) ((Rz - Rz').mulVec (v n)) -
          (mz - mz') * conjInner (w n) (v n) := by
      have hmat_apply_z : ((Rz - mz • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec (v n)) =
          Rz.mulVec (v n) - mz • (v n) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hmat_apply_z' :
          ((Rz' - mz' • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec (v n)) =
          Rz'.mulVec (v n) - mz' • (v n) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      calc
        F n ω z - F n ω z' =
            (conjInner (w n) (Rz.mulVec (v n)) -
              mz * conjInner (w n) (v n)) -
            (conjInner (w n) (Rz'.mulVec (v n)) -
              mz' * conjInner (w n) (v n)) := by
          dsimp [F, Rz, Rz', A, B]
          rw [hmat_apply_z, hmat_apply_z']
          rw [hconj_sub, hconj_smul, hconj_sub, hconj_smul]
        _ = (conjInner (w n) (Rz.mulVec (v n)) -
              conjInner (w n) (Rz'.mulVec (v n))) -
            (mz - mz') * conjInner (w n) (v n) := by ring
        _ = conjInner (w n) ((Rz - Rz').mulVec (v n)) -
            (mz - mz') * conjInner (w n) (v n) := by
          rw [← hconj_sub, ← Matrix.sub_mulVec]
    rw [hF_eq]
    have hscalar_bound :
        ‖(mz - mz') * conjInner (w n) (v n)‖ ≤ (n : ℝ) * ‖z - z'‖ := by
      rw [norm_mul]
      calc
        ‖mz - mz'‖ * ‖conjInner (w n) (v n)‖
            ≤ ((n : ℝ) * ‖z - z'‖) * 1 := by
          exact mul_le_mul hm_bound hconj_w_v_bound (norm_nonneg _)
            (by positivity)
        _ = (n : ℝ) * ‖z - z'‖ := by ring
    calc
      ‖conjInner (w n) ((Rz - Rz').mulVec (v n)) -
          (mz - mz') * conjInner (w n) (v n)‖
          ≤ ‖conjInner (w n) ((Rz - Rz').mulVec (v n))‖ +
              ‖(mz - mz') * conjInner (w n) (v n)‖ := norm_sub_le _ _
      _ ≤ (n : ℝ) * ‖z - z'‖ + (n : ℝ) * ‖z - z'‖ :=
        add_le_add hconj_res_bound hscalar_bound
      _ = 2 * (n : ℝ) * ‖z - z'‖ := by ring
  have hgrid_exists : ∀ n : ℕ, ∃ Z : Finset ℂ,
      2 ≤ n →
        (∀ z ∈ Z, z ∈ Dn n) ∧
        Z.card ≤ 500 * n ^ 4 ∧
        (∀ z ∈ Dn n, ∃ z' ∈ Z, ‖z - z'‖ ≤ 2 * ((n : ℝ) ^ 2)⁻¹) := by
    intro n
    by_cases hn : 2 ≤ n
    · let δ : ℝ := ((n : ℝ) ^ 2)⁻¹
      let m : ℕ := 20 * n ^ 2 + 2
      let grid : Finset ℂ :=
        ((Finset.range m) ×ˢ (Finset.range m)).image fun p : ℕ × ℕ =>
          (⟨-(19 : ℝ) / 2 + (p.1 : ℝ) * δ,
            (n : ℝ) ^ (-(1 / 2 : ℝ)) + (p.2 : ℝ) * δ⟩ : ℂ)
      let Z : Finset ℂ := grid.filter fun z => z ∈ Dn n
      refine ⟨Z, ?_⟩
      intro _
      have hn_pos_nat : 0 < n := by omega
      have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn_pos_nat
      have hn2_pos : 0 < (n : ℝ) ^ 2 := by positivity
      have hδ_pos : 0 < δ := by
        dsimp [δ]
        positivity
      have hδ_inv : δ = ((n : ℝ) ^ 2)⁻¹ := rfl
      have hmemZ : ∀ z : ℂ, z ∈ Z ↔ z ∈ grid ∧ z ∈ Dn n := by
        intro z
        simp [Z]
      constructor
      · intro z hz
        exact (hmemZ z).mp hz |>.2
      constructor
      · have hZcard : Z.card ≤ grid.card := Finset.card_filter_le _ _
        have hgridcard : grid.card ≤ m * m := by
          dsimp [grid]
          calc
            _ ≤ ((Finset.range m) ×ˢ (Finset.range m)).card :=
              Finset.card_image_le
            _ = m * m := by simp
        have hm_bound : m * m ≤ 500 * n ^ 4 := by
          dsimp [m]
          have h4 : 4 ≤ n ^ 2 := by
            have := Nat.mul_le_mul hn hn
            simpa [pow_two] using this
          have hle : 20 * n ^ 2 + 2 ≤ 21 * n ^ 2 := by omega
          have hsq : (20 * n ^ 2 + 2) * (20 * n ^ 2 + 2) ≤
              (21 * n ^ 2) * (21 * n ^ 2) :=
            Nat.mul_le_mul hle hle
          have hcalc : (21 * n ^ 2) * (21 * n ^ 2) = 441 * n ^ 4 := by
            have hpow : n ^ 4 = n ^ 2 * n ^ 2 := by ring
            rw [hpow]
            ring
          calc
            (20 * n ^ 2 + 2) * (20 * n ^ 2 + 2) ≤
                (21 * n ^ 2) * (21 * n ^ 2) := hsq
            _ = 441 * n ^ 4 := hcalc
            _ ≤ 500 * n ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
        exact le_trans hZcard (le_trans hgridcard hm_bound)
      · intro z hzD
        have hzabs := abs_le.mp hzD.1
        have hz_re_low : -(19 : ℝ) / 2 ≤ z.re := by linarith
        have hz_re_high : z.re ≤ (19 : ℝ) / 2 := hzabs.2
        have hz_im_low : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ z.im := hzD.2.1
        have hz_im_high : z.im ≤ (19 : ℝ) / 2 := hzD.2.2
        have hn_half_nonneg : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_nonneg hn_pos.le _
        let x1 : ℝ := (z.re + (19 : ℝ) / 2) * (n : ℝ) ^ 2
        let k : ℕ := (Int.floor x1).toNat
        have hx1_nonneg : 0 ≤ x1 := by
          dsimp [x1]
          exact mul_nonneg (by linarith) (sq_nonneg _)
        have hk_floor_nonneg : 0 ≤ Int.floor x1 := Int.floor_nonneg.mpr hx1_nonneg
        have hk_cast_int : (k : ℤ) = Int.floor x1 := by
          dsimp [k]
          exact Int.toNat_of_nonneg hk_floor_nonneg
        have hk_cast : (k : ℝ) = (Int.floor x1 : ℝ) := by
          exact_mod_cast hk_cast_int
        have hk_le_x1 : (k : ℝ) ≤ x1 := by
          rw [hk_cast]
          exact Int.floor_le x1
        have hx1_lt_k : x1 < (k : ℝ) + 1 := by
          rw [hk_cast]
          exact Int.lt_floor_add_one x1
        have hkδ_le : (k : ℝ) * δ ≤ z.re + (19 : ℝ) / 2 := by
          have htmp := mul_le_mul_of_nonneg_right hk_le_x1 (le_of_lt hδ_pos)
          have hright : x1 * δ = z.re + (19 : ℝ) / 2 := by
            dsimp [x1, δ]
            field_simp [hn2_pos.ne']
          simpa [hright] using htmp
        have hzkδ_lt : z.re + (19 : ℝ) / 2 < (k : ℝ) * δ + δ := by
          have htmp := mul_lt_mul_of_pos_right hx1_lt_k hδ_pos
          have hright : x1 * δ = z.re + (19 : ℝ) / 2 := by
            dsimp [x1, δ]
            field_simp [hn2_pos.ne']
          have hright2 : ((k : ℝ) + 1) * δ = (k : ℝ) * δ + δ := by ring
          rw [hright, hright2] at htmp
          exact htmp
        have hx1_le : x1 ≤ 19 * (n : ℝ) ^ 2 := by
          dsimp [x1]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have hk_le_real : (k : ℝ) ≤ 19 * (n : ℝ) ^ 2 := le_trans hk_le_x1 hx1_le
        have hk_m : k < m := by
          have hk_le_nat : k ≤ 19 * n ^ 2 := by
            exact_mod_cast hk_le_real
          dsimp [m]
          omega
        let x2 : ℝ := (z.im - (n : ℝ) ^ (-(1 / 2 : ℝ))) * (n : ℝ) ^ 2
        let l : ℕ := (Int.floor x2).toNat
        have hx2_nonneg : 0 ≤ x2 := by
          dsimp [x2]
          exact mul_nonneg (by linarith) (sq_nonneg _)
        have hl_floor_nonneg : 0 ≤ Int.floor x2 := Int.floor_nonneg.mpr hx2_nonneg
        have hl_cast_int : (l : ℤ) = Int.floor x2 := by
          dsimp [l]
          exact Int.toNat_of_nonneg hl_floor_nonneg
        have hl_cast : (l : ℝ) = (Int.floor x2 : ℝ) := by
          exact_mod_cast hl_cast_int
        have hl_le_x2 : (l : ℝ) ≤ x2 := by
          rw [hl_cast]
          exact Int.floor_le x2
        have hx2_lt_l : x2 < (l : ℝ) + 1 := by
          rw [hl_cast]
          exact Int.lt_floor_add_one x2
        have hlδ_le : (l : ℝ) * δ ≤ z.im - (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have htmp := mul_le_mul_of_nonneg_right hl_le_x2 (le_of_lt hδ_pos)
          have hright : x2 * δ = z.im - (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            dsimp [x2, δ]
            field_simp [hn2_pos.ne']
          simpa [hright] using htmp
        have hzlδ_lt : z.im - (n : ℝ) ^ (-(1 / 2 : ℝ)) <
            (l : ℝ) * δ + δ := by
          have htmp := mul_lt_mul_of_pos_right hx2_lt_l hδ_pos
          have hright : x2 * δ = z.im - (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            dsimp [x2, δ]
            field_simp [hn2_pos.ne']
          have hright2 : ((l : ℝ) + 1) * δ = (l : ℝ) * δ + δ := by ring
          rw [hright, hright2] at htmp
          exact htmp
        have hx2_le : x2 ≤ (19 : ℝ) / 2 * (n : ℝ) ^ 2 := by
          dsimp [x2]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have hl_le_real : (l : ℝ) ≤ (19 : ℝ) / 2 * (n : ℝ) ^ 2 :=
          le_trans hl_le_x2 hx2_le
        have hl_m : l < m := by
          have hl_le_nat : l ≤ 19 * n ^ 2 := by
            have hreal : (l : ℝ) ≤ 19 * (n : ℝ) ^ 2 := by
              nlinarith [hl_le_real, sq_nonneg (n : ℝ)]
            exact_mod_cast hreal
          dsimp [m]
          omega
        let z' : ℂ :=
          (⟨-(19 : ℝ) / 2 + (k : ℝ) * δ,
            (n : ℝ) ^ (-(1 / 2 : ℝ)) + (l : ℝ) * δ⟩ : ℂ)
        refine ⟨z', ?_, ?_⟩
        · apply (hmemZ z').mpr
          constructor
          · dsimp [grid]
            apply Finset.mem_image.mpr
            refine ⟨(k, l), ?_, ?_⟩
            · simp [hk_m, hl_m]
            · simp [z']
          · have hz'_re_low : -(19 / 2 : ℝ) ≤ z'.re := by
              dsimp [z']
              have : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
              linarith
            have hz'_re_high : z'.re ≤ (19 : ℝ) / 2 := by
              dsimp [z']
              linarith [hkδ_le, hz_re_high]
            have hz'_im_low : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ z'.im := by
              dsimp [z']
              have : 0 ≤ (l : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ_pos.le
              linarith
            have hz'_im_high : z'.im ≤ (19 : ℝ) / 2 := by
              dsimp [z']
              linarith [hlδ_le, hz_im_high]
            exact ⟨abs_le.mpr ⟨hz'_re_low, hz'_re_high⟩,
              hz'_im_low, hz'_im_high⟩
        · have hre_diff_abs : |(z - z').re| ≤ δ := by
            have hval : (z - z').re = z.re + (19 : ℝ) / 2 - (k : ℝ) * δ := by
              rw [Complex.sub_re]
              dsimp [z']
              ring
            rw [hval]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have him_diff_abs : |(z - z').im| ≤ δ := by
            have hval : (z - z').im =
                z.im - (n : ℝ) ^ (-(1 / 2 : ℝ)) - (l : ℝ) * δ := by
              rw [Complex.sub_im]
              dsimp [z']
              ring
            rw [hval]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          calc
            ‖z - z'‖ ≤ |(z - z').re| + |(z - z').im| :=
              Complex.norm_le_abs_re_add_abs_im _
            _ ≤ δ + δ := add_le_add hre_diff_abs him_diff_abs
            _ = 2 * ((n : ℝ) ^ 2)⁻¹ := by
              dsimp [δ]
              ring
    · exact ⟨∅, fun h => absurd h hn⟩
  choose Z hZ using hgrid_exists
  let τ : ℕ → ℝ := fun n =>
    (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))
  let bad : ℕ → ℂ → Set Ω := fun n z' =>
    {ω : Ω | τ n < ‖F n ω z'‖}
  let S : ℕ → Set Ω := fun n => ⋃ z' ∈ Z n, bad n z'
  obtain ⟨N0, hN0_ge2, hN0⟩ := h_tail (1 / 16) 6 (by norm_num) (by norm_num)
  have hS_real_bound : ∀ n : ℕ, N0 ≤ n →
      μ.real (S n) ≤ 500 * ((n : ℝ) ^ 2)⁻¹ := by
    intro n hn
    have hn2 : 2 ≤ n := le_trans hN0_ge2 hn
    have hn_pos : 0 < (n : ℝ) := by
      exact_mod_cast (show 0 < n by omega)
    obtain ⟨hdom, hcard, hcover⟩ := hZ n hn2
    have hpowid : (n : ℝ) ^ 4 * (n : ℝ) ^ (-(6 : ℝ)) =
        ((n : ℝ) ^ 2)⁻¹ := by
      have h_exp : ((4 : ℕ) : ℝ) + (-(6 : ℝ)) = -(2 : ℝ) := by norm_num
      rw [← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_add hn_pos, h_exp,
        Real.rpow_neg hn_pos.le 2,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      μ.real (S n) = μ.real (⋃ z' ∈ Z n, bad n z') := rfl
      _ ≤ ∑ z' ∈ Z n, μ.real (bad n z') :=
        MeasureTheory.measureReal_biUnion_finset_le (Z n) (bad n)
      _ ≤ ∑ _z' ∈ Z n, (n : ℝ) ^ (-(6 : ℝ)) := by
        apply Finset.sum_le_sum
        intro z' hz'
        have hzD : z' ∈ Dn n := hdom z' hz'
        simpa [bad, τ, F] using hN0 n hn z' hzD
      _ = ((Z n).card : ℝ) * (n : ℝ) ^ (-(6 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (500 * (n : ℝ) ^ 4) * (n : ℝ) ^ (-(6 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (le_of_lt hn_pos) _)
        exact_mod_cast hcard
      _ = 500 * ((n : ℝ) ^ 2)⁻¹ := by
        rw [mul_assoc, hpowid]
  let T : ℕ → Set Ω := fun k => S (k + N0)
  have hT_real_bound : ∀ k : ℕ,
      μ.real (T k) ≤ 500 / (((k + N0 : ℕ) : ℝ) ^ 2) := by
    intro k
    have h := hS_real_bound (k + N0) (Nat.le_add_left N0 k)
    simpa [T, div_eq_mul_inv] using h
  have hr_summable : Summable
      (fun k : ℕ => 500 / (((k + N0 : ℕ) : ℝ) ^ 2)) := by
    have h1 : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have hscaled : Summable (fun m : ℕ => 500 * ((1 : ℝ) / (m : ℝ) ^ 2)) :=
      h1.mul_left 500
    have hshift := (summable_nat_add_iff N0).mpr hscaled
    convert hshift using 1 with k
    field_simp
  have hT_measure_le : ∀ k : ℕ,
      μ (T k) ≤ ENNReal.ofReal (500 / (((k + N0 : ℕ) : ℝ) ^ 2)) := by
    intro k
    have hfin : μ (T k) ≠ ⊤ := by
      have hle1 : μ (T k) ≤ 1 := by
        calc
          μ (T k) ≤ μ Set.univ := measure_mono (Set.subset_univ (T k))
          _ = 1 := measure_univ
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    rw [ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)]
    simpa [Measure.real] using hT_real_bound k
  have hTsum_ne_top : (∑' k : ℕ, μ (T k)) ≠ ⊤ := by
    have hnonneg : ∀ k : ℕ,
        0 ≤ 500 / (((k + N0 : ℕ) : ℝ) ^ 2) := by
      intro k
      positivity
    have hbound : (∑' k : ℕ, μ (T k)) ≤
        ∑' k : ℕ, ENNReal.ofReal (500 / (((k + N0 : ℕ) : ℝ) ^ 2)) :=
      ENNReal.tsum_le_tsum hT_measure_le
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hr_summable] at hbound
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hae := MeasureTheory.ae_eventually_notMem (μ := μ) (s := T) hTsum_ne_top
  have hsmall : ∀ᶠ n : ℕ in atTop,
      τ n + 4 * (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have ht16 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 16 : ℝ)))
        atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
        tendsto_natCast_atTop_atTop
    have hev16 : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (-(1 / 16 : ℝ)) < (1 / 2 : ℝ) :=
      ht16.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have ht78 : Tendsto (fun n : ℕ => 4 * (n : ℝ) ^ (-(7 / 8 : ℝ)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp
        tendsto_natCast_atTop_atTop).const_mul 4
    have hev78 : ∀ᶠ n : ℕ in atTop,
        4 * (n : ℝ) ^ (-(7 / 8 : ℝ)) < (1 / 2 : ℝ) :=
      ht78.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hev16, hev78, eventually_ge_atTop 2] with n h16 h78 hn2
    have hn_pos : 0 < (n : ℝ) := by
      exact_mod_cast (show 0 < n by omega)
    have htau : τ n =
        (n : ℝ) ^ (-(1 / 16 : ℝ)) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
      dsimp [τ]
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1
      norm_num
    have hn8_nonneg : 0 ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_nonneg (le_of_lt hn_pos) _
    have h1 : τ n ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [htau]
      exact mul_le_mul_of_nonneg_right (le_of_lt h16) hn8_nonneg
    have hinv_eq : (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg hn_pos.le 1, Real.rpow_one]
    have h4eq : 4 * (n : ℝ)⁻¹ =
        (4 * (n : ℝ) ^ (-(7 / 8 : ℝ))) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [hinv_eq]
      have hcomb : (n : ℝ) ^ (-(1 : ℝ)) =
          (n : ℝ) ^ (-(7 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        norm_num
      rw [hcomb]
      ring
    have h2 : 4 * (n : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [h4eq]
      exact mul_le_mul_of_nonneg_right (le_of_lt h78) hn8_nonneg
    have hsum : τ n + 4 * (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
      calc
        τ n + 4 * (n : ℝ)⁻¹
            ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) +
                (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 8 : ℝ)) := add_le_add h1 h2
        _ = (n : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
    exact hsum
  filter_upwards [hae] with ω hω
  rw [Filter.eventually_atTop] at hω ⊢
  obtain ⟨K, hK⟩ := hω
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨max (K + N0) K2, ?_⟩
  intro n hn
  have hnN0 : N0 ≤ n := by omega
  have hnK : K ≤ n - N0 := by omega
  have hnK2 : K2 ≤ n := by omega
  have hnotS : ω ∉ S n := by
    have hk : ω ∉ T (n - N0) := hK (n - N0) hnK
    have hsub : n - N0 + N0 = n := Nat.sub_add_cancel hnN0
    simpa [T, hsub] using hk
  intro z hzD
  obtain ⟨hdom, hcard, hcover⟩ := hZ n (le_trans hN0_ge2 hnN0)
  obtain ⟨z', hz'Z, hdist⟩ := hcover z hzD
  have hz'D : z' ∈ Dn n := hdom z' hz'Z
  have hnotbad : ω ∉ bad n z' := by
    intro hmem
    exact hnotS (Set.mem_iUnion₂.mpr ⟨z', hz'Z, hmem⟩)
  have hbound_grid : ‖F n ω z'‖ ≤ τ n := le_of_not_gt hnotbad
  have hn_pos : 0 < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hlip := h_lip n (le_trans hN0_ge2 hnN0) ω z z' hzD hz'D
  have hdist_scale : 2 * (n : ℝ) * ‖z - z'‖ ≤ 4 * (n : ℝ)⁻¹ := by
    calc
      2 * (n : ℝ) * ‖z - z'‖ ≤ 2 * (n : ℝ) * (2 * ((n : ℝ) ^ 2)⁻¹) := by
        gcongr
      _ = 4 * (n : ℝ)⁻¹ := by
        field_simp [hn_pos.ne']
        ring
  have hcont_bound : ‖F n ω z‖ ≤ τ n + 4 * (n : ℝ)⁻¹ := by
    calc
      ‖F n ω z‖ ≤ ‖F n ω z - F n ω z'‖ + ‖F n ω z'‖ := by
        have := norm_add_le (F n ω z - F n ω z') (F n ω z')
        simpa using this
      _ ≤ 2 * (n : ℝ) * ‖z - z'‖ + τ n := add_le_add hlip hbound_grid
      _ ≤ 4 * (n : ℝ)⁻¹ + τ n := by linarith [hdist_scale]
      _ = τ n + 4 * (n : ℝ)⁻¹ := by ring
  exact le_trans hcont_bound (hK2 n hnK2)
  /- @proof-region region.target-node.session.7e6d926cb7343fb4 end -/

end Statlib.Imported

