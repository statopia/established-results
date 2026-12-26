import Lean
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Vocabulary
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Base
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.ProvedNodes.Node_2095096218_0dd9faf4_e6c98891

namespace PaperProofTasks.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem cond_exp_quadratic_form_given_design_cad31acd : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (lam alphaSq : ℝ) (hlam : 0 < lam) (halphaSq : 0 < alphaSq)
    (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ) (w : Ω → Fin p → ℝ)
    (eps : Ω → Fin n → ℝ) (Y : Ω → Fin n → ℝ)
    (hX_meas : Measurable X) (hw_meas : Measurable w)
    (heps_meas : Measurable eps) (hY_meas : Measurable Y)
    (hY_eq : ∀ ω, Y ω = Matrix.mulVec (X ω) (w ω) + eps ω)
    (hX_L2 : ∀ (i : Fin n) (j : Fin p), Integrable (fun ω => (X ω i j) ^ (2 : ℕ)) μ)
    (hw_L2 : ∀ (i : Fin p), Integrable (fun ω => (w ω i) ^ (2 : ℕ)) μ)
    (heps_L2 : ∀ (i : Fin n), Integrable (fun ω => (eps ω i) ^ (2 : ℕ)) μ)
    (hw_mean : ∀ (i : Fin p), ∫ ω, w ω i ∂μ = 0)
    (hw_cov : ∀ (i j : Fin p), ∫ ω, w ω i * w ω j ∂μ = if i = j then alphaSq / (p : ℝ) else 0)
    (heps_mean : ∀ (i : Fin n), ∫ ω, eps ω i ∂μ = 0)
    (heps_cov : ∀ (i j : Fin n), ∫ ω, eps ω i * eps ω j ∂μ = if i = j then (1 : ℝ) else 0)
    (hw_indep : IndepFun w X μ)
    (heps_indep : IndepFun eps (fun ω => (X ω, w ω)) μ),
    let R : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω =>
      (X ω).transpose * X ω + (lam * (n : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)
    let d : Ω → Fin p → ℝ := fun ω i => ridgeWeight (X ω) (Y ω) lam i - w ω i
    MeasureTheory.condExp (MeasurableSpace.comap X inferInstance) μ
        (fun ω => 1 + ∑ i : Fin p, ∑ j : Fin p, d ω i * Sigma i j * d ω j)
      =ᵐ[μ]
        (fun ω => 1 + (lam * (n : ℝ)) ^ (2 : ℕ) * (alphaSq / (p : ℝ)) *
            Matrix.trace (Sigma * ((R ω)⁻¹ * (R ω)⁻¹)) +
          Matrix.trace (Sigma * ((R ω)⁻¹ * (X ω).transpose * X ω * (R ω)⁻¹))) := by
  /- @proof-region region.target-node.session.efd0df98b6cf68d6 begin -/
  intro Ω _ μ _ n p hn hp lam alphaSq hlam halphaSq Sigma X w eps Y
    hX_meas hw_meas heps_meas hY_meas hY_eq hX_L2 hw_L2 heps_L2
    hw_mean hw_cov heps_mean heps_cov hw_indep heps_indep
  dsimp only
  let c : ℝ := lam * (n : ℝ)
  let R : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω =>
    (X ω).transpose * X ω + c • (1 : Matrix (Fin p) (Fin p) ℝ)
  let A : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω => (-c) • (R ω)⁻¹
  let B : Ω → Matrix (Fin p) (Fin n) ℝ := fun ω => (R ω)⁻¹ * (X ω).transpose
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hc_pos : 0 < c := mul_pos hlam hnR
  have hX_coord_meas : ∀ (i : Fin n) (j : Fin p), Measurable (fun ω => X ω i j) := by
    intro i j
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hX_meas)
  have hw_coord_meas : ∀ (i : Fin p), Measurable (fun ω => w ω i) := by
    intro i
    exact (measurable_pi_apply i).comp hw_meas
  have heps_coord_meas : ∀ (i : Fin n), Measurable (fun ω => eps ω i) := by
    intro i
    exact (measurable_pi_apply i).comp heps_meas
  have hX_mem : ∀ (i : Fin n) (j : Fin p), MemLp (fun ω => X ω i j) 2 μ := by
    intro i j
    exact (memLp_two_iff_integrable_sq (hX_coord_meas i j).aestronglyMeasurable).2 (hX_L2 i j)
  have hw_mem : ∀ (i : Fin p), MemLp (fun ω => w ω i) 2 μ := by
    intro i
    exact (memLp_two_iff_integrable_sq (hw_coord_meas i).aestronglyMeasurable).2 (hw_L2 i)
  have heps_mem : ∀ (i : Fin n), MemLp (fun ω => eps ω i) 2 μ := by
    intro i
    exact (memLp_two_iff_integrable_sq (heps_coord_meas i).aestronglyMeasurable).2 (heps_L2 i)
  let F : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ := fun M =>
    M.transpose * M + c • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hF_cont : Continuous F := by
    dsimp only [F]
    exact ((Continuous.matrix_transpose continuous_id).matrix_mul continuous_id).add continuous_const
  have hInvEntry : ∀ (i j : Fin p), Measurable
      (fun M : Matrix (Fin p) (Fin p) ℝ => M⁻¹ i j) := by
    intro i j
    have hdet : Measurable (fun M : Matrix (Fin p) (Fin p) ℝ => M.det) :=
      (Continuous.matrix_det continuous_id).measurable
    have hadj : Measurable (fun M : Matrix (Fin p) (Fin p) ℝ => M.adjugate i j) := by
      have hmat : Continuous (fun M : Matrix (Fin p) (Fin p) ℝ => M.adjugate) :=
        Continuous.matrix_adjugate continuous_id
      exact (((continuous_apply j).comp ((continuous_apply i).comp hmat))).measurable
    have hinvdet : Measurable (fun M : Matrix (Fin p) (Fin p) ℝ => (M.det)⁻¹) :=
      hdet.inv
    simpa [Matrix.inv_def, smul_eq_mul] using hinvdet.mul hadj
  have hRinv_comap : ∀ (i j : Fin p),
      @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance)
        (inferInstance : MeasurableSpace ℝ) (fun ω => (R ω)⁻¹ i j) := by
    intro i j
    have hcomp : Measurable (fun M : Matrix (Fin n) (Fin p) ℝ => (F M)⁻¹ i j) :=
      (hInvEntry i j).comp hF_cont.measurable
    exact hcomp.comp (comap_measurable X)
  have hX_comap : ∀ (k : Fin n) (j : Fin p),
      @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance)
        (inferInstance : MeasurableSpace ℝ) (fun ω => X ω k j) := by
    intro k j
    exact ((measurable_pi_apply j).comp (measurable_pi_apply k)).comp (comap_measurable X)
  have hA_meas_SigmaX : ∀ (i j : Fin p),
      @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance)
        (inferInstance : MeasurableSpace ℝ) (fun ω => A ω i j) := by
    intro i j
    have hconst : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance)
        (inferInstance : MeasurableSpace ℝ) (fun _ : Ω => (-c)) := measurable_const
    have h := hconst.mul (hRinv_comap i j)
    simpa [A, smul_eq_mul] using h
  have hB_meas_SigmaX : ∀ (i : Fin p) (k : Fin n),
      @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance)
        (inferInstance : MeasurableSpace ℝ) (fun ω => B ω i k) := by
    intro i k
    have hsum : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance)
        (inferInstance : MeasurableSpace ℝ)
        (fun ω => ∑ j : Fin p, (R ω)⁻¹ i j * X ω k j) := by
      exact Finset.measurable_sum _ (fun j _ => (hRinv_comap i j).mul (hX_comap k j))
    simpa [B, Matrix.mul_apply, Matrix.transpose_apply] using hsum
  have hpos : ∀ ω, (R ω).PosDef := by
    intro ω
    have hGpsd : ((X ω).transpose * X ω).PosSemidef := by
      simpa using Matrix.posSemidef_conjTranspose_mul_self (X ω)
    have hIpos : (c • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
      (Matrix.PosDef.one (n := Fin p)).smul hc_pos
    exact Matrix.PosDef.posSemidef_add hGpsd hIpos
  have hAB_bound : ∃ C : ℝ,
      (∀ ω i j, |A ω i j| ≤ C) ∧ (∀ ω i k, |B ω i k| ≤ C) := by
    have hQ_symm : ∀ ω, ((R ω)⁻¹).transpose = (R ω)⁻¹ := by
      intro ω
      have hRs : (R ω).transpose = R ω := by
        dsimp only [R]
        simp [Matrix.transpose_mul]
      rw [Matrix.transpose_nonsing_inv, hRs]
    have hQle_psd : ∀ ω,
        (c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) - (R ω)⁻¹).PosSemidef := by
      intro ω
      let M := R ω
      let Q := M⁻¹
      let G := (X ω).transpose * X ω
      have hGpsd : G.PosSemidef := by
        simpa [G] using Matrix.posSemidef_conjTranspose_mul_self (X ω)
      have hGsymm : G.transpose = G := by
        simp [G, Matrix.transpose_mul]
      have hGGpsd : (G * G).PosSemidef := by
        have h := Matrix.posSemidef_conjTranspose_mul_self G
        simpa [Matrix.conjTranspose, hGsymm] using h
      have hcGpsd : (c • G).PosSemidef := hGpsd.smul (le_of_lt hc_pos)
      have hsumpsd : (G * G + c • G).PosSemidef := hGGpsd.add hcGpsd
      have hM2cM_psd : (M * M - c • M).PosSemidef := by
        have heq : M * M - c • M = G * G + c • G := by
          dsimp only [M, G, R]
          rw [add_mul, mul_add, mul_add]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
            Matrix.mul_one, smul_eq_mul]
          rw [smul_add, smul_smul]
          abel
        simpa [heq] using hsumpsd
      have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (hpos ω).isUnit
      have hMQ : M * Q = 1 := by simpa [Q] using Matrix.mul_nonsing_inv M hunit
      have hQs : Q.transpose = Q := by simpa [Q, M] using hQ_symm ω
      have hH_symm : (c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) - Q).transpose =
          c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) - Q := by
        simp [hQs]
      have hH_herm : (c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) - Q).IsHermitian := by
        change (c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) - Q).conjTranspose =
          c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) - Q
        ext i j
        simp [Matrix.conjTranspose, hQs]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH_herm ?_
      intro v
      let u := Q.mulVec v
      have hMu : M.mulVec u = v := by
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, hMQ]
        simp
      have hM2_nonneg := hM2cM_psd.dotProduct_mulVec_nonneg u
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at hM2_nonneg
      have hMs : M.transpose = M := by
        dsimp only [M, R]
        simp [Matrix.transpose_mul]
      have hvv : v ⬝ᵥ v = u ⬝ᵥ (M * M).mulVec u := by
        rw [← hMu, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
          ← Matrix.mulVec_transpose, dotProduct_comm]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMs]
      have hvQv : v ⬝ᵥ (Q.mulVec v) = u ⬝ᵥ M.mulVec u := by
        dsimp only [u]
        rw [dotProduct_comm, hMu]
      have hmain : v ⬝ᵥ (c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) - Q).mulVec v =
          c⁻¹ * (u ⬝ᵥ (M * M).mulVec u - c * (u ⬝ᵥ M.mulVec u)) := by
        have hEq : v ⬝ᵥ (c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) - Q).mulVec v =
            c⁻¹ * (v ⬝ᵥ v) - v ⬝ᵥ (Q.mulVec v) := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
            dotProduct_smul]
          simp [smul_eq_mul]
        rw [hEq, hvv, hvQv, mul_sub, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc_pos), one_mul]
      change 0 ≤ v ⬝ᵥ (c⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) - Q).mulVec v
      rw [hmain]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hc_pos)) hM2_nonneg
    have hQ_bound : ∀ (ω : Ω) (i j : Fin p), |(R ω)⁻¹ i j| ≤ c⁻¹ := by
      intro ω i j
      let Q := (R ω)⁻¹
      have hQpsd : Q.PosSemidef := by simpa [Q] using (hpos ω).inv.posSemidef
      have hQtr : Q.transpose = Q := by simpa [Q] using hQ_symm ω
      have hQtr_entry : ∀ a b : Fin p, Q b a = Q a b := by
        intro a b
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hQtr a) b
      have hdiag_le : ∀ k : Fin p, Q k k ≤ c⁻¹ := by
        intro k
        have hk := (hQle_psd ω).diag_nonneg (i := k)
        have hk' : 0 ≤ c⁻¹ - Q k k := by
          simpa [Q, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hk
        linarith
      let ei : Fin p → ℝ := fun k => if k = i then (1 : ℝ) else 0
      let ej : Fin p → ℝ := fun k => if k = j then (1 : ℝ) else 0
      have hmul_single : ∀ a : Fin p,
          Q.mulVec (fun k => if k = a then (1 : ℝ) else 0) = fun k => Q k a := by
        intro a
        ext k
        change (Q k) ⬝ᵥ (fun j => if j = a then (1 : ℝ) else 0) = Q k a
        rw [dotProduct, Finset.sum_eq_single a]
        · simp
        · intro b _ hb
          simp [hb]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      have hdot_single : ∀ a b : Fin p,
          (fun k => if k = a then (1 : ℝ) else 0) ⬝ᵥ (fun k => Q k b) = Q a b := by
        intro a b
        rw [dotProduct, Finset.sum_eq_single a]
        · simp
        · intro c _ hc
          simp [hc]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      have hQi : Q.mulVec ei = fun k => Q k i := by simpa [ei] using hmul_single i
      have hQj : Q.mulVec ej = fun k => Q k j := by simpa [ej] using hmul_single j
      have hdi : ei ⬝ᵥ (fun k => Q k i) = Q i i := by simpa [ei] using hdot_single i i
      have hdij : ei ⬝ᵥ (fun k => Q k j) = Q i j := by simpa [ei] using hdot_single i j
      have hdji : ej ⬝ᵥ (fun k => Q k i) = Q j i := by simpa [ej] using hdot_single j i
      have hdjj : ej ⬝ᵥ (fun k => Q k j) = Q j j := by simpa [ej] using hdot_single j j
      have hplus_val : (ei + ej) ⬝ᵥ Q.mulVec (ei + ej) =
          Q i i + Q i j + Q j i + Q j j := by
        rw [Matrix.mulVec_add, hQi, hQj, dotProduct_add, add_dotProduct, add_dotProduct,
          hdi, hdji, hdij, hdjj]
        ring
      have hminus_val : (ei - ej) ⬝ᵥ Q.mulVec (ei - ej) =
          Q i i - Q i j - Q j i + Q j j := by
        rw [Matrix.mulVec_sub, hQi, hQj, dotProduct_sub, sub_dotProduct, sub_dotProduct,
          hdi, hdji, hdij, hdjj]
        ring
      have hplus_nonneg : 0 ≤ Q i i + 2 * Q i j + Q j j := by
        have h := hQpsd.dotProduct_mulVec_nonneg (ei + ej)
        simp only [star_trivial] at h
        rw [hplus_val, hQtr_entry i j] at h
        linarith
      have hminus_nonneg : 0 ≤ Q i i - 2 * Q i j + Q j j := by
        have h := hQpsd.dotProduct_mulVec_nonneg (ei - ej)
        simp only [star_trivial] at h
        rw [hminus_val, hQtr_entry i j] at h
        linarith
      have h2abs : |2 * Q i j| ≤ Q i i + Q j j := by
        apply abs_le.mpr
        constructor <;> linarith
      have hsum_le : Q i i + Q j j ≤ 2 * c⁻¹ := by
        have hi := hdiag_le i
        have hj := hdiag_le j
        linarith
      have h2bound : 2 * |Q i j| ≤ 2 * c⁻¹ := by
        calc 2 * |Q i j| = |2 * Q i j| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ Q i i + Q j j := h2abs
          _ ≤ 2 * c⁻¹ := hsum_le
      have hQij := (le_of_mul_le_mul_left h2bound (by norm_num : (0 : ℝ) < 2))
      simpa [Q] using hQij
    have hB_sq_bound : ∀ (ω : Ω) (i : Fin p) (k : Fin n), (B ω i k) ^ 2 ≤ c⁻¹ := by
      intro ω i k
      let M := R ω
      let Q := M⁻¹
      let G := (X ω).transpose * X ω
      have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (hpos ω).isUnit
      have hQM : Q * M = 1 := by simpa [Q] using Matrix.nonsing_inv_mul M hunit
      have hQtr : Q.transpose = Q := by simpa [Q, M] using hQ_symm ω
      have hBmat : B ω * (B ω).transpose = Q * G * Q := by
        dsimp only [B, Q, G, M]
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, hQ_symm ω]
        simp only [Matrix.mul_assoc]
      have hG_eq : G = M - c • (1 : Matrix (Fin p) (Fin p) ℝ) := by
        dsimp only [G, M, R]
        abel
      have hdiff_eq : Q - B ω * (B ω).transpose = c • (Q * Q) := by
        rw [hBmat, hG_eq, mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_mul,
          Matrix.smul_mul, hQM, Matrix.one_mul]
        abel
      have hQ2psd : (Q * Q).PosSemidef := by
        have h := Matrix.posSemidef_conjTranspose_mul_self Q
        simpa [Matrix.conjTranspose, hQtr] using h
      have hdiff_psd : (Q - B ω * (B ω).transpose).PosSemidef := by
        have h := hQ2psd.smul (le_of_lt hc_pos)
        simpa [hdiff_eq] using h
      have hdiag := hdiff_psd.diag_nonneg (i := i)
      have hdiag' : 0 ≤ Q i i - (B ω * (B ω).transpose) i i := by
        simpa [Matrix.sub_apply] using hdiag
      have hBB_le : (B ω * (B ω).transpose) i i ≤ Q i i := by linarith
      have hQii_le : Q i i ≤ c⁻¹ := le_trans (le_abs_self _) (hQ_bound ω i i)
      have hBBdiag : (B ω * (B ω).transpose) i i =
          ∑ l : Fin n, (B ω i l) ^ 2 := by
        simp [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
      have hrow_sum : ∑ l : Fin n, (B ω i l) ^ 2 ≤ c⁻¹ := by
        rw [← hBBdiag]
        exact le_trans hBB_le hQii_le
      have hsingle : (B ω i k) ^ 2 ≤ ∑ l : Fin n, (B ω i l) ^ 2 := by
        exact Finset.single_le_sum (fun l _ => sq_nonneg (B ω i l)) (Finset.mem_univ k)
      exact le_trans hsingle hrow_sum
    refine ⟨1 + c⁻¹, ?_, ?_⟩
    · intro ω i j
      have hq := hQ_bound ω i j
      have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr (le_of_lt hc_pos)
      have hAeq : A ω i j = (-c) * (R ω)⁻¹ i j := by simp [A, smul_eq_mul]
      rw [hAeq, abs_mul, abs_neg, abs_of_pos hc_pos]
      calc c * |(R ω)⁻¹ i j| ≤ c * c⁻¹ := mul_le_mul_of_nonneg_left hq (le_of_lt hc_pos)
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hc_pos)
        _ ≤ 1 + c⁻¹ := by linarith
    · intro ω i k
      have hbi := hB_sq_bound ω i k
      have hci : 0 < c⁻¹ := inv_pos.mpr hc_pos
      have hCnonneg : 0 ≤ 1 + c⁻¹ := by linarith
      have habs_sq : |B ω i k| ^ 2 ≤ (1 + c⁻¹) ^ 2 := by
        rw [sq_abs]
        nlinarith [sq_nonneg c⁻¹]
      exact le_of_sq_le_sq habs_sq hCnonneg
  rcases hAB_bound with ⟨C, hA_bound, hB_bound⟩
  have hcond := cond_exp_quadratic_form_bounded_coeff_0dd9faf4
    μ n p hn hp alphaSq halphaSq Sigma X w eps
    hX_coord_meas hw_coord_meas heps_coord_meas
    hX_mem hw_mem heps_mem hw_mean hw_cov heps_mean heps_cov
    hw_indep heps_indep A B hA_meas_SigmaX hB_meas_SigmaX C hA_bound hB_bound
  have hd : ∀ (ω : Ω) (i : Fin p),
      ridgeWeight (X ω) (Y ω) lam i - w ω i =
        (Matrix.mulVec (A ω) (w ω) + Matrix.mulVec (B ω) (eps ω)) i := by
    intro ω i
    let X0 := X ω
    let M := R ω
    let Q := M⁻¹
    have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (hpos ω).isUnit
    have hQM : Q * M = 1 := by simpa [Q] using Matrix.nonsing_inv_mul M hunit
    have hX0eq : X0.transpose * X0 = M - c • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      dsimp only [X0, M, R]
      abel
    have hQX : Q * (X0.transpose * X0) = 1 - c • Q := by
      rw [hX0eq, mul_sub, Matrix.mul_smul, Matrix.mul_one, hQM]
    have hQw : Q.mulVec ((X0.transpose * X0).mulVec (w ω)) =
        w ω - c • Q.mulVec (w ω) := by
      rw [Matrix.mulVec_mulVec, hQX, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hinner : X0.transpose.mulVec (Y ω) =
        (X0.transpose * X0).mulVec (w ω) + X0.transpose.mulVec (eps ω) := by
      rw [hY_eq ω, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    have hridge : (fun k => ridgeWeight X0 (Y ω) lam k) =
        Q.mulVec (X0.transpose.mulVec (Y ω)) := by
      simp [ridgeWeight, X0, Q, M, R, c]
    have hridge_exp : Q.mulVec (X0.transpose.mulVec (Y ω)) =
        (w ω - c • Q.mulVec (w ω)) + Q.mulVec (X0.transpose.mulVec (eps ω)) := by
      rw [hinner, Matrix.mulVec_add, hQw]
    have hABvec : Matrix.mulVec (A ω) (w ω) + Matrix.mulVec (B ω) (eps ω) =
        (-c • Q.mulVec (w ω)) + Q.mulVec (X0.transpose.mulVec (eps ω)) := by
      simp only [A, B, Q, M, X0, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    have hresvec : (fun k => ridgeWeight X0 (Y ω) lam k) - w ω =
        (-c • Q.mulVec (w ω)) + Q.mulVec (X0.transpose.mulVec (eps ω)) := by
      rw [hridge, hridge_exp]
      ext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hi := congr_fun (hresvec.trans hABvec.symm) i
    simpa [X0] using hi
  have htrace : ∀ ω,
      (alphaSq / (p : ℝ)) * Matrix.trace ((A ω).transpose * Sigma * A ω) +
          Matrix.trace ((B ω).transpose * Sigma * B ω) =
        c ^ 2 * (alphaSq / (p : ℝ)) *
            Matrix.trace (Sigma * ((R ω)⁻¹ * (R ω)⁻¹)) +
          Matrix.trace (Sigma * ((R ω)⁻¹ * (X ω).transpose * X ω * (R ω)⁻¹)) := by
    intro ω
    let Q := (R ω)⁻¹
    have hQtrR : ((R ω)⁻¹).transpose = (R ω)⁻¹ := by
      have hRs : (R ω).transpose = R ω := by
        dsimp only [R]
        simp [Matrix.transpose_mul]
      rw [Matrix.transpose_nonsing_inv, hRs]
    have hQtr : Q.transpose = Q := by simpa [Q] using hQtrR
    have hAtr : (A ω).transpose = (-c) • Q := by
      simp [A, Q, Matrix.transpose_smul, hQtr]
    have hAAt : A ω * (A ω).transpose = c ^ 2 • (Q * Q) := by
      rw [hAtr]
      dsimp only [A, Q]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsc : (-c) * (-c) = c ^ 2 := by ring
      rw [hsc]
    have htraceA : Matrix.trace ((A ω).transpose * Sigma * A ω) =
        c ^ 2 * Matrix.trace (Sigma * (Q * Q)) := by
      calc
        Matrix.trace ((A ω).transpose * Sigma * A ω)
            = Matrix.trace ((A ω).transpose * (Sigma * A ω)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace ((Sigma * A ω) * (A ω).transpose) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Sigma * (A ω * (A ω).transpose)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (Sigma * (c ^ 2 • (Q * Q))) := by rw [hAAt]
        _ = Matrix.trace (c ^ 2 • (Sigma * (Q * Q))) := by rw [Matrix.mul_smul]
        _ = c ^ 2 • Matrix.trace (Sigma * (Q * Q)) := Matrix.trace_smul _ _
        _ = c ^ 2 * Matrix.trace (Sigma * (Q * Q)) := by simp [smul_eq_mul]
    have hBBt : B ω * (B ω).transpose = Q * (X ω).transpose * X ω * Q := by
      dsimp only [B, Q]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hQtrR]
      simp only [Matrix.mul_assoc]
    have htraceB : Matrix.trace ((B ω).transpose * Sigma * B ω) =
        Matrix.trace (Sigma * (Q * (X ω).transpose * X ω * Q)) := by
      calc
        Matrix.trace ((B ω).transpose * Sigma * B ω)
            = Matrix.trace ((B ω).transpose * (Sigma * B ω)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace ((Sigma * B ω) * (B ω).transpose) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Sigma * (B ω * (B ω).transpose)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (Sigma * (Q * (X ω).transpose * X ω * Q)) := by rw [hBBt]
    rw [htraceA, htraceB]
    ring
  let Dfun : Ω → ℝ := fun ω =>
    ∑ i : Fin p, ∑ j : Fin p,
      (ridgeWeight (X ω) (Y ω) lam i - w ω i) * Sigma i j *
        (ridgeWeight (X ω) (Y ω) lam j - w ω j)
  let Qfun : Ω → ℝ := fun ω =>
    ∑ i : Fin p, ∑ j : Fin p,
      (Matrix.mulVec (A ω) (w ω) + Matrix.mulVec (B ω) (eps ω)) i * Sigma i j *
        (Matrix.mulVec (A ω) (w ω) + Matrix.mulVec (B ω) (eps ω)) j
  let R2 : Ω → ℝ := fun ω =>
    c ^ 2 * (alphaSq / (p : ℝ)) *
        Matrix.trace (Sigma * ((R ω)⁻¹ * (R ω)⁻¹)) +
      Matrix.trace (Sigma * ((R ω)⁻¹ * (X ω).transpose * X ω * (R ω)⁻¹))
  have hcond_d : MeasureTheory.condExp (MeasurableSpace.comap X inferInstance) μ Dfun =ᵐ[μ]
      fun ω => (alphaSq / (p : ℝ)) * Matrix.trace ((A ω).transpose * Sigma * A ω) +
        Matrix.trace ((B ω).transpose * Sigma * B ω) := by
    simpa [Dfun, hd] using hcond
  have hcond_r2 : MeasureTheory.condExp (MeasurableSpace.comap X inferInstance) μ Dfun =ᵐ[μ] R2 := by
    simpa [R2, htrace] using hcond_d
  have hQint : Integrable Qfun μ := by
    have hm_le_q : MeasurableSpace.comap X inferInstance ≤
        (inferInstance : MeasurableSpace Ω) := (measurable_iff_comap_le.mp hX_meas)
    have hmem_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → Ω → ℝ),
        (∀ x ∈ s, MemLp (g x) 2 μ) →
        MemLp (fun ω => ∑ x ∈ s, g x ω) 2 μ := by
      intro ι _ s g hg
      revert hg
      refine Finset.induction_on s ?_ ?_
      · intro hg
        simpa using (MeasureTheory.MemLp.zero (μ := μ) (p := (2 : ENNReal)) (ε := ℝ))
      · intro a s ha ih hg
        have hga : MemLp (g a) 2 μ := hg a (Finset.mem_insert_self a s)
        have hgs : ∀ x ∈ s, MemLp (g x) 2 μ := by
          intro x hx
          exact hg x (Finset.mem_insert_of_mem hx)
        have hs := ih hgs
        have hadd := hga.add hs
        simpa [Finset.sum_insert ha, Pi.add_apply] using hadd
    have hint_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → Ω → ℝ),
        (∀ x ∈ s, Integrable (g x) μ) →
        Integrable (fun ω => ∑ x ∈ s, g x ω) μ := by
      intro ι _ s g hg
      revert hg
      refine Finset.induction_on s ?_ ?_
      · intro hg
        simpa using (MeasureTheory.integrable_zero Ω ℝ μ)
      · intro a s ha ih hg
        have hga : Integrable (g a) μ := hg a (Finset.mem_insert_self a s)
        have hgs : ∀ x ∈ s, Integrable (g x) μ := by
          intro x hx
          exact hg x (Finset.mem_insert_of_mem hx)
        have hs := ih hgs
        have hadd := MeasureTheory.Integrable.add hga hs
        simpa [Finset.sum_insert ha, Pi.add_apply] using hadd
    have hA_prod_mem : ∀ (i : Fin p) (j : Fin p),
        MemLp (fun ω => A ω i j * w ω j) 2 μ := by
      intro i j
      have hA_amb : Measurable (fun ω => A ω i j) :=
        (hA_meas_SigmaX i j).mono hm_le_q le_rfl
      have hA_top : MemLp (fun ω => A ω i j) ⊤ μ := by
        refine MeasureTheory.MemLp.of_bound hA_amb.aestronglyMeasurable C ?_
        filter_upwards with ω
        simpa [Real.norm_eq_abs] using hA_bound ω i j
      exact MeasureTheory.MemLp.mul (p := ⊤) (q := (2 : ENNReal)) (r := (2 : ENNReal))
        (hw_mem j) hA_top
    have hB_prod_mem : ∀ (i : Fin p) (k : Fin n),
        MemLp (fun ω => B ω i k * eps ω k) 2 μ := by
      intro i k
      have hB_amb : Measurable (fun ω => B ω i k) :=
        (hB_meas_SigmaX i k).mono hm_le_q le_rfl
      have hB_top : MemLp (fun ω => B ω i k) ⊤ μ := by
        refine MeasureTheory.MemLp.of_bound hB_amb.aestronglyMeasurable C ?_
        filter_upwards with ω
        simpa [Real.norm_eq_abs] using hB_bound ω i k
      exact MeasureTheory.MemLp.mul (p := ⊤) (q := (2 : ENNReal)) (r := (2 : ENNReal))
        (heps_mem k) hB_top
    have hAw_mem : ∀ i : Fin p,
        MemLp (fun ω => Matrix.mulVec (A ω) (w ω) i) 2 μ := by
      intro i
      have hs := hmem_sum Finset.univ (fun j ω => A ω i j * w ω j)
        (fun j _ => hA_prod_mem i j)
      simpa [Matrix.mulVec, dotProduct] using hs
    have hBe_mem : ∀ i : Fin p,
        MemLp (fun ω => Matrix.mulVec (B ω) (eps ω) i) 2 μ := by
      intro i
      have hs := hmem_sum Finset.univ (fun k ω => B ω i k * eps ω k)
        (fun k _ => hB_prod_mem i k)
      simpa [Matrix.mulVec, dotProduct] using hs
    have hU_mem : ∀ i : Fin p,
        MemLp (fun ω => (Matrix.mulVec (A ω) (w ω) + Matrix.mulVec (B ω) (eps ω)) i) 2 μ := by
      intro i
      exact (hAw_mem i).add (hBe_mem i)
    have hterm_int : ∀ (i j : Fin p), Integrable (fun ω =>
        (Matrix.mulVec (A ω) (w ω) + Matrix.mulVec (B ω) (eps ω)) i * Sigma i j *
          (Matrix.mulVec (A ω) (w ω) + Matrix.mulVec (B ω) (eps ω)) j) μ := by
      intro i j
      have hmul := MeasureTheory.MemLp.integrable_mul (hU_mem i) (hU_mem j)
      have hsc := hmul.mul_const (Sigma i j)
      convert hsc using 1
      funext ω
      simp only [Pi.mul_apply]
      ring
    have hinner_int : ∀ i : Fin p, Integrable (fun ω => ∑ j : Fin p,
        (Matrix.mulVec (A ω) (w ω) + Matrix.mulVec (B ω) (eps ω)) i * Sigma i j *
          (Matrix.mulVec (A ω) (w ω) + Matrix.mulVec (B ω) (eps ω)) j) μ := by
      intro i
      have hs := hint_sum Finset.univ
        (fun j ω => (Matrix.mulVec (A ω) (w ω) + Matrix.mulVec (B ω) (eps ω)) i *
          Sigma i j *
          (Matrix.mulVec (A ω) (w ω) + Matrix.mulVec (B ω) (eps ω)) j)
        (fun j _ => hterm_int i j)
      simpa using hs
    have houter_int := hint_sum Finset.univ
      (fun i ω => ∑ j : Fin p,
        (Matrix.mulVec (A ω) (w ω) + Matrix.mulVec (B ω) (eps ω)) i * Sigma i j *
          (Matrix.mulVec (A ω) (w ω) + Matrix.mulVec (B ω) (eps ω)) j)
      (fun i _ => hinner_int i)
    simpa [Qfun] using houter_int
  have hDint : Integrable Dfun μ := by
    simpa [Dfun, Qfun, hd] using hQint
  have hm_le : MeasurableSpace.comap X inferInstance ≤
      (inferInstance : MeasurableSpace Ω) := (measurable_iff_comap_le.mp hX_meas)
  have hconst_int : Integrable (fun _ : Ω => (1 : ℝ)) μ := MeasureTheory.integrable_const 1
  have hconst_cond : MeasureTheory.condExp (MeasurableSpace.comap X inferInstance) μ
      (fun _ : Ω => (1 : ℝ)) = fun _ : Ω => (1 : ℝ) :=
    MeasureTheory.condExp_const hm_le (1 : ℝ)
  have hstep1 : MeasureTheory.condExp (MeasurableSpace.comap X inferInstance) μ
      (fun ω => (1 : ℝ) + Dfun ω) =ᵐ[μ]
      fun ω => (1 : ℝ) + MeasureTheory.condExp (MeasurableSpace.comap X inferInstance) μ Dfun ω := by
    have hadd := MeasureTheory.condExp_add hconst_int hDint
      (MeasurableSpace.comap X inferInstance)
    simpa [hconst_cond] using hadd
  have hstep2 : (fun ω => (1 : ℝ) +
      MeasureTheory.condExp (MeasurableSpace.comap X inferInstance) μ Dfun ω) =ᵐ[μ]
      fun ω => (1 : ℝ) + R2 ω := by
    filter_upwards [hcond_r2] with ω hω
    rw [hω]
  have hmain : MeasureTheory.condExp (MeasurableSpace.comap X inferInstance) μ
      (fun ω => (1 : ℝ) + Dfun ω) =ᵐ[μ] fun ω => (1 : ℝ) + R2 ω :=
    hstep1.trans hstep2
  simpa [Dfun, R2, add_assoc, c] using hmain
  /- @proof-region region.target-node.session.efd0df98b6cf68d6 end -/

end Statlib.Imported

