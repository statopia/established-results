import Lean
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Vocabulary
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Base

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
theorem ridge_weight_diff_measurable_square_integrable_02e6f13b : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (lam : ℝ) (hlam : 0 < lam)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (hX_meas : ∀ i j, Measurable (fun ω => X ω i j))
    (w : Ω → Fin p → ℝ)
    (hw_meas : ∀ j, Measurable (fun ω => w ω j))
    (hw_sq : ∀ j, Integrable (fun ω => (w ω j) ^ (2 : ℕ)) μ)
    (eps : Ω → Fin n → ℝ)
    (heps_meas : ∀ k, Measurable (fun ω => eps ω k))
    (heps_sq : ∀ k, Integrable (fun ω => (eps ω k) ^ (2 : ℕ)) μ)
    (Y : Ω → Fin n → ℝ)
    (hY_eq : ∀ ω, Y ω = Matrix.mulVec (X ω) (w ω) + eps ω)
    (Z : Ω → ((Matrix (Fin n) (Fin p) ℝ × (Fin p → ℝ)) × (Fin n → ℝ)))
    (hZ_eq : ∀ ω, Z ω = ((X ω, w ω), eps ω)),
    let d : Fin p → Ω → ℝ :=
      fun i ω => ridgeWeight (X ω) (Y ω) lam i - w ω i
    (∀ i : Fin p,
        @Measurable Ω ℝ (MeasurableSpace.comap Z inferInstance) inferInstance (d i)) ∧
      (∀ i : Fin p, Integrable (fun ω => (d i ω) ^ (2 : ℕ)) μ) ∧
      (∀ i : Fin p, Integrable (fun ω => d i ω) μ) ∧
      (∀ i j : Fin p, Integrable (fun ω => d i ω * d j ω) μ) := by
  /- @proof-region region.target-node.session.2b05293982a94b71 begin -/
  intro Ω _ μ _ n p hn hp lam hlam X hX_meas w hw_meas hw_sq eps heps_meas heps_sq Y hY_eq Z hZ_eq
  dsimp only
  have hX : Measurable X := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact hX_meas i j
  have hw : Measurable w := measurable_pi_iff.mpr hw_meas
  have heps : Measurable eps := measurable_pi_iff.mpr heps_meas
  let c : ℝ := lam * (n : ℝ)
  have hc : 0 < c := mul_pos hlam (Nat.cast_pos.mpr hn)
  have hdot_nonneg : ∀ {m : ℕ} (v : Fin m → ℝ), 0 ≤ v ⬝ᵥ v := by
    intro m v
    change 0 ≤ ∑ i, v i * v i
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  have hdot_eq_zero : ∀ {m : ℕ} (v : Fin m → ℝ), v ⬝ᵥ v = 0 → v = 0 := by
    intro m v hv
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin m)), v i * v i = 0 := by
      change (∑ i, v i * v i) = 0 at hv
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp hv
    funext i
    exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
  have hyoung_mul : ∀ {m : ℕ} (t : ℝ), 0 < t → ∀ (a b : Fin m → ℝ),
      2 * t * (a ⬝ᵥ b) ≤ t ^ 2 * (a ⬝ᵥ a) + (b ⬝ᵥ b) := by
    intro m t ht a b
    change 2 * t * (∑ i, a i * b i) ≤ t ^ 2 * (∑ i, a i * a i) + ∑ i, b i * b i
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => by
      nlinarith [sq_nonneg (t * a i - b i)])
  let Afun : Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun ω => (X ω).transpose * X ω + c • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hquad : ∀ (ω : Ω) (z : Fin p → ℝ),
      z ⬝ᵥ (Afun ω).mulVec z =
        (X ω).mulVec z ⬝ᵥ (X ω).mulVec z + c * (z ⬝ᵥ z) := by
    intro ω z
    have h1 : ((X ω).transpose * X ω).mulVec z =
        (X ω).transpose.mulVec ((X ω).mulVec z) := by
      rw [← Matrix.mulVec_mulVec z (X ω).transpose (X ω)]
    have h2 : (c • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec z = c • z := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    calc
      z ⬝ᵥ (Afun ω).mulVec z
          = z ⬝ᵥ (((X ω).transpose * X ω).mulVec z +
              (c • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec z) := by
              change z ⬝ᵥ ((X ω).transpose * X ω +
                c • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec z = _
              rw [Matrix.add_mulVec]
      _ = z ⬝ᵥ (((X ω).transpose * X ω).mulVec z) +
            z ⬝ᵥ ((c • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec z) := by
              rw [dotProduct_add]
      _ = z ⬝ᵥ ((X ω).transpose.mulVec ((X ω).mulVec z)) + z ⬝ᵥ (c • z) := by
              rw [h1, h2]
      _ = z ⬝ᵥ ((X ω).transpose.mulVec ((X ω).mulVec z)) + c * (z ⬝ᵥ z) := by
              simp only [dotProduct_smul, smul_eq_mul]
      _ = (X ω).mulVec z ⬝ᵥ (X ω).mulVec z + c * (z ⬝ᵥ z) := by
              congr 1
              rw [Matrix.dotProduct_mulVec,
                ← Matrix.mulVec_transpose (A := (X ω).transpose) (x := z),
                Matrix.transpose_transpose]
  have hAunit : ∀ ω : Ω, IsUnit (Afun ω) := by
    intro ω
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro u v huv
    have hsub : (Afun ω).mulVec (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hquad0 := hquad ω (u - v)
    rw [hsub] at hquad0
    have hzero : (X ω).mulVec (u - v) ⬝ᵥ (X ω).mulVec (u - v) +
        c * ((u - v) ⬝ᵥ (u - v)) = 0 := by
      rw [← hquad0, dotProduct_zero]
    have hq : 0 ≤ (X ω).mulVec (u - v) ⬝ᵥ (X ω).mulVec (u - v) :=
      hdot_nonneg _
    have hs : 0 ≤ (u - v) ⬝ᵥ (u - v) := hdot_nonneg _
    have hcs : 0 ≤ c * ((u - v) ⬝ᵥ (u - v)) := mul_nonneg hc.le hs
    have hsubdot : (u - v) ⬝ᵥ (u - v) = 0 := by nlinarith
    have hz : u - v = 0 := hdot_eq_zero _ hsubdot
    exact sub_eq_zero.mp hz
  have hAinv_bound : ∀ (ω : Ω) (v : Fin p → ℝ),
      c ^ 2 * (((Afun ω)⁻¹.mulVec v) ⬝ᵥ ((Afun ω)⁻¹.mulVec v)) ≤ v ⬝ᵥ v := by
    intro ω v
    let u := (Afun ω)⁻¹.mulVec v
    have hdetunit : IsUnit (Afun ω).det :=
      (Matrix.isUnit_iff_isUnit_det (Afun ω)).mp (hAunit ω)
    have hmul : (Afun ω).mulVec u = v := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec v (Afun ω) ((Afun ω)⁻¹)]
      rw [Matrix.mul_nonsing_inv _ hdetunit, Matrix.one_mulVec]
    have hq := hquad ω u
    rw [hmul] at hq
    have hqu : 0 ≤ (X ω).mulVec u ⬝ᵥ (X ω).mulVec u := hdot_nonneg _
    have hle_u : c * (u ⬝ᵥ u) ≤ u ⬝ᵥ v := by nlinarith
    have hmul_le : 2 * c * (c * (u ⬝ᵥ u)) ≤ 2 * c * (u ⬝ᵥ v) :=
      mul_le_mul_of_nonneg_left hle_u (by nlinarith [hc])
    have hy := hyoung_mul c hc u v
    nlinarith
  have hB_bound : ∀ (ω : Ω) (v : Fin n → ℝ),
      4 * c * (((Afun ω)⁻¹.mulVec ((X ω).transpose.mulVec v)) ⬝ᵥ
        ((Afun ω)⁻¹.mulVec ((X ω).transpose.mulVec v))) ≤ v ⬝ᵥ v := by
    intro ω v
    let u := (Afun ω)⁻¹.mulVec ((X ω).transpose.mulVec v)
    have hdetunit : IsUnit (Afun ω).det :=
      (Matrix.isUnit_iff_isUnit_det (Afun ω)).mp (hAunit ω)
    have hmul : (Afun ω).mulVec u = (X ω).transpose.mulVec v := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec ((X ω).transpose.mulVec v) (Afun ω) ((Afun ω)⁻¹)]
      rw [Matrix.mul_nonsing_inv _ hdetunit, Matrix.one_mulVec]
    have hq := hquad ω u
    rw [hmul] at hq
    have hadj : u ⬝ᵥ (X ω).transpose.mulVec v = (X ω).mulVec u ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose (A := (X ω).transpose) (x := u),
        Matrix.transpose_transpose]
    have hqv : (X ω).mulVec u ⬝ᵥ v =
        (X ω).mulVec u ⬝ᵥ (X ω).mulVec u + c * (u ⬝ᵥ u) := by
      rw [← hadj]
      exact hq
    have hy := hyoung_mul 2 (by norm_num) ((X ω).mulVec u) v
    nlinarith
  have hbase : ∀ ω : Ω,
      (Afun ω)⁻¹.mulVec (((X ω).transpose * X ω).mulVec (w ω)) - w ω =
        (-c) • ((Afun ω)⁻¹.mulVec (w ω)) := by
    intro ω
    have hdetunit : IsUnit (Afun ω).det :=
      (Matrix.isUnit_iff_isUnit_det (Afun ω)).mp (hAunit ω)
    have hleft : (Afun ω)⁻¹ * Afun ω = 1 :=
      Matrix.nonsing_inv_mul _ hdetunit
    have hB : (X ω).transpose * X ω =
        Afun ω - c • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      dsimp only [Afun]
      abel
    calc
      (Afun ω)⁻¹.mulVec (((X ω).transpose * X ω).mulVec (w ω)) - w ω
          = (Afun ω)⁻¹.mulVec ((Afun ω).mulVec (w ω) -
              (c • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec (w ω)) - w ω := by
              rw [hB, Matrix.sub_mulVec]
      _ = (Afun ω)⁻¹.mulVec ((Afun ω).mulVec (w ω) - c • w ω) - w ω := by
              rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = ((Afun ω)⁻¹.mulVec ((Afun ω).mulVec (w ω)) -
            (Afun ω)⁻¹.mulVec (c • w ω)) - w ω := by
              rw [Matrix.mulVec_sub]
      _ = (w ω - c • ((Afun ω)⁻¹.mulVec (w ω))) - w ω := by
              rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec, Matrix.mulVec_smul]
      _ = (-c) • ((Afun ω)⁻¹.mulVec (w ω)) := by
              rw [show (w ω - c • ((Afun ω)⁻¹.mulVec (w ω))) - w ω =
                -(c • ((Afun ω)⁻¹.mulVec (w ω))) by abel]
              exact (neg_smul c ((Afun ω)⁻¹.mulVec (w ω))).symm
  have hd_eq : ∀ ω : Ω,
      (fun j : Fin p => ridgeWeight (X ω) (Y ω) lam j - w ω j) =
        (-c) • ((Afun ω)⁻¹.mulVec (w ω)) +
          (Afun ω)⁻¹.mulVec ((X ω).transpose.mulVec (eps ω)) := by
    intro ω
    have hY : (X ω).transpose.mulVec (Y ω) =
        ((X ω).transpose * X ω).mulVec (w ω) +
          (X ω).transpose.mulVec (eps ω) := by
      rw [hY_eq ω, Matrix.mulVec_add]
      rw [Matrix.mulVec_mulVec (w ω) (X ω).transpose (X ω)]
    calc
      (fun j : Fin p => ridgeWeight (X ω) (Y ω) lam j - w ω j)
          = (Afun ω)⁻¹.mulVec ((X ω).transpose.mulVec (Y ω)) - w ω := by
              rfl
      _ = (Afun ω)⁻¹.mulVec (((X ω).transpose * X ω).mulVec (w ω) +
            (X ω).transpose.mulVec (eps ω)) - w ω := by
              rw [hY]
      _ = ((Afun ω)⁻¹.mulVec (((X ω).transpose * X ω).mulVec (w ω)) +
            (Afun ω)⁻¹.mulVec ((X ω).transpose.mulVec (eps ω))) - w ω := by
              rw [Matrix.mulVec_add]
      _ = ((Afun ω)⁻¹.mulVec (((X ω).transpose * X ω).mulVec (w ω)) - w ω) +
            (Afun ω)⁻¹.mulVec ((X ω).transpose.mulVec (eps ω)) := by
              abel
      _ = (-c) • ((Afun ω)⁻¹.mulVec (w ω)) +
            (Afun ω)⁻¹.mulVec ((X ω).transpose.mulVec (eps ω)) := by
              rw [hbase ω]
  have hcoord_le_dot : ∀ {m : ℕ} (v : Fin m → ℝ) (i : Fin m),
      v i * v i ≤ v ⬝ᵥ v := by
    intro m v i
    change v i * v i ≤ ∑ j, v j * v j
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  have hsq_bound : ∀ (ω : Ω) (i : Fin p),
      (ridgeWeight (X ω) (Y ω) lam i - w ω i) ^ 2 ≤
        2 * (w ω ⬝ᵥ w ω) + (eps ω ⬝ᵥ eps ω) / (2 * c) := by
    intro ω i
    let uw := (Afun ω)⁻¹.mulVec (w ω)
    let ue := (Afun ω)⁻¹.mulVec ((X ω).transpose.mulVec (eps ω))
    have hdi : ridgeWeight (X ω) (Y ω) lam i - w ω i = -c * uw i + ue i := by
      have h := congrFun (hd_eq ω) i
      simpa [uw, ue, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    have hcoordw : uw i * uw i ≤ uw ⬝ᵥ uw := hcoord_le_dot uw i
    have hcoorde : ue i * ue i ≤ ue ⬝ᵥ ue := hcoord_le_dot ue i
    have hAw := hAinv_bound ω (w ω)
    have hBe := hB_bound ω (eps ω)
    have hterm_w : c ^ 2 * (uw i * uw i) ≤ w ω ⬝ᵥ w ω := by
      have hs := mul_le_mul_of_nonneg_left hcoordw (sq_nonneg c)
      linarith
    have h2cpos : 0 < 2 * c := by linarith
    have hdiv : 2 * (ue ⬝ᵥ ue) ≤ (eps ω ⬝ᵥ eps ω) / (2 * c) := by
      rw [le_div_iff₀ h2cpos]
      nlinarith
    have h2e : 2 * (ue i * ue i) ≤ (eps ω ⬝ᵥ eps ω) / (2 * c) := by
      have hs := mul_le_mul_of_nonneg_left hcoorde (by norm_num : (0 : ℝ) ≤ 2)
      exact le_trans hs hdiv
    have hsq : (-c * uw i + ue i) ^ 2 ≤
        2 * (c * uw i) ^ 2 + 2 * (ue i) ^ 2 := by
      nlinarith [sq_nonneg (-(c * uw i) - ue i)]
    rw [hdi]
    nlinarith
  have hwdot_int : Integrable (fun ω => w ω ⬝ᵥ w ω) μ := by
    have h := integrable_finset_sum (μ := μ) (Finset.univ : Finset (Fin p))
      (f := fun (j : Fin p) (ω : Ω) => w ω j * w ω j)
      (fun j _ => by simpa [pow_two] using hw_sq j)
    simpa [dotProduct] using h
  have hepsdot_int : Integrable (fun ω => eps ω ⬝ᵥ eps ω) μ := by
    have h := integrable_finset_sum (μ := μ) (Finset.univ : Finset (Fin n))
      (f := fun (k : Fin n) (ω : Ω) => eps ω k * eps ω k)
      (fun k _ => by simpa [pow_two] using heps_sq k)
    simpa [dotProduct] using h
  have hRHS_int : Integrable (fun ω =>
      2 * (w ω ⬝ᵥ w ω) + (eps ω ⬝ᵥ eps ω) / (2 * c)) μ :=
    (hwdot_int.const_mul 2).add (hepsdot_int.div_const (2 * c))
  have hd_meas : ∀ i : Fin p,
      @Measurable Ω ℝ (MeasurableSpace.comap Z inferInstance) inferInstance
        (fun ω => ridgeWeight (X ω) (Y ω) lam i - w ω i) := by
    intro i
    let C : Type _ := ((Matrix (Fin n) (Fin p) ℝ × (Fin p → ℝ)) × (Fin n → ℝ))
    let mZ : MeasurableSpace Ω := MeasurableSpace.comap Z inferInstance
    have hZc : @Measurable Ω C mZ inferInstance Z :=
      measurable_iff_comap_le.mpr le_rfl
    have hXc : @Measurable Ω (Matrix (Fin n) (Fin p) ℝ) mZ inferInstance (fun ω => X ω) := by
      have hc : Measurable (fun z : C => z.1.1) := (continuous_fst.comp continuous_fst).measurable
      have hcomp := hc.comp hZc
      convert hcomp using 1
      funext ω
      simp [hZ_eq ω]
    have hwc : @Measurable Ω (Fin p → ℝ) mZ inferInstance (fun ω => w ω) := by
      have hc : Measurable (fun z : C => z.1.2) := (continuous_snd.comp continuous_fst).measurable
      have hcomp := hc.comp hZc
      convert hcomp using 1
      funext ω
      simp [hZ_eq ω]
    have hepsc : @Measurable Ω (Fin n → ℝ) mZ inferInstance (fun ω => eps ω) := by
      have hc : Measurable (fun z : C => z.2) := continuous_snd.measurable
      have hcomp := hc.comp hZc
      convert hcomp using 1
      funext ω
      simp [hZ_eq ω]
    have hMW (m k : ℕ) : Continuous (fun q : Matrix (Fin m) (Fin k) ℝ × (Fin k → ℝ) =>
        q.1.mulVec q.2) :=
      Continuous.matrix_mulVec continuous_fst continuous_snd
    have hpairXw : @Measurable Ω (Matrix (Fin n) (Fin p) ℝ × (Fin p → ℝ)) mZ inferInstance
        (fun ω => ((X ω), (w ω))) :=
      Measurable.prod (f := fun ω => ((X ω), (w ω))) (by simpa using hXc) (by simpa using hwc)
    have hXw : @Measurable Ω (Fin n → ℝ) mZ inferInstance
        (fun ω => (X ω).mulVec (w ω)) :=
      (hMW n p).measurable.comp hpairXw
    have hYc : @Measurable Ω (Fin n → ℝ) mZ inferInstance (fun ω => Y ω) := by
      rw [show (fun ω => Y ω) = (fun ω => (X ω).mulVec (w ω) + eps ω) from funext hY_eq]
      exact hXw.add hepsc
    have hXtc : @Measurable Ω (Matrix (Fin p) (Fin n) ℝ) mZ inferInstance
        (fun ω => (X ω).transpose) :=
      (Continuous.matrix_transpose continuous_id).measurable.comp hXc
    let A : Ω → Matrix (Fin p) (Fin p) ℝ :=
      fun ω => (X ω).transpose * X ω + (lam * (n : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)
    have hAcont : Continuous (fun M : Matrix (Fin n) (Fin p) ℝ =>
        M.transpose * M + (lam * (n : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)) :=
      (Continuous.matrix_mul (Continuous.matrix_transpose continuous_id) continuous_id).add
        continuous_const
    have hAc : @Measurable Ω (Matrix (Fin p) (Fin p) ℝ) mZ inferInstance A :=
      hAcont.measurable.comp hXc
    have hdet : @Measurable Ω ℝ mZ inferInstance (fun ω => (A ω).det) :=
      (Continuous.matrix_det continuous_id).measurable.comp hAc
    have hadj : @Measurable Ω (Matrix (Fin p) (Fin p) ℝ) mZ inferInstance
        (fun ω => (A ω).adjugate) :=
      (Continuous.matrix_adjugate continuous_id).measurable.comp hAc
    have hAinv : @Measurable Ω (Matrix (Fin p) (Fin p) ℝ) mZ inferInstance
        (fun ω => (A ω)⁻¹) := by
      have heq : (fun ω => (A ω)⁻¹) = (fun ω => (A ω).det⁻¹ • (A ω).adjugate) := by
        funext ω
        rw [Matrix.inv_def, Ring.inverse_eq_inv]
      rw [heq]
      exact hdet.inv.smul hadj
    have hpairXtY : @Measurable Ω (Matrix (Fin p) (Fin n) ℝ × (Fin n → ℝ)) mZ inferInstance
        (fun ω => ((X ω).transpose, Y ω)) :=
      Measurable.prod (f := fun ω => ((X ω).transpose, Y ω))
        (by simpa using hXtc) (by simpa using hYc)
    have hXtY : @Measurable Ω (Fin p → ℝ) mZ inferInstance
        (fun ω => (X ω).transpose.mulVec (Y ω)) :=
      (hMW p n).measurable.comp hpairXtY
    have hpairInvXtY : @Measurable Ω (Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ)) mZ inferInstance
        (fun ω => ((A ω)⁻¹, (X ω).transpose.mulVec (Y ω))) :=
      Measurable.prod (f := fun ω => ((A ω)⁻¹, (X ω).transpose.mulVec (Y ω)))
        (by simpa using hAinv) (by simpa using hXtY)
    have hwhat : @Measurable Ω (Fin p → ℝ) mZ inferInstance
        (fun ω => (A ω)⁻¹.mulVec ((X ω).transpose.mulVec (Y ω))) :=
      (hMW p p).measurable.comp hpairInvXtY
    have hcoord : @Measurable Ω ℝ mZ inferInstance
        (fun ω => ((A ω)⁻¹.mulVec ((X ω).transpose.mulVec (Y ω))) i) :=
      (continuous_apply i).measurable.comp hwhat
    have hwi : @Measurable Ω ℝ mZ inferInstance (fun ω => w ω i) :=
      (continuous_apply i).measurable.comp hwc
    simpa [ridgeWeight, A] using hcoord.sub hwi
  have hXw_amb : Measurable fun ω => ((X ω), (w ω)) :=
    Measurable.prod (f := fun ω => ((X ω), (w ω))) (by simpa using hX) (by simpa using hw)
  have hZpair : Measurable fun ω => (((X ω), (w ω)), eps ω) :=
    Measurable.prod (f := fun ω => (((X ω), (w ω)), eps ω))
      (by simpa using hXw_amb) (by simpa using heps)
  have hZ_amb : Measurable Z := by
    convert hZpair using 1
    funext ω
    simp [hZ_eq ω]
  have hd_amb : ∀ i : Fin p, Measurable
      (fun ω => ridgeWeight (X ω) (Y ω) lam i - w ω i) := by
    intro i
    exact (hd_meas i).mono (measurable_iff_comap_le.mp hZ_amb) le_rfl
  have hd_sq_int : ∀ i : Fin p,
      Integrable (fun ω => (ridgeWeight (X ω) (Y ω) lam i - w ω i) ^ (2 : ℕ)) μ := by
    intro i
    have hmeas_sq : Measurable
        (fun ω => (ridgeWeight (X ω) (Y ω) lam i - w ω i) ^ (2 : ℕ)) := by
      simpa [pow_two] using (hd_amb i).mul (hd_amb i)
    have hae : AEStronglyMeasurable
        (fun ω => (ridgeWeight (X ω) (Y ω) lam i - w ω i) ^ (2 : ℕ)) μ :=
      hmeas_sq.stronglyMeasurable.aestronglyMeasurable
    refine hRHS_int.mono' hae ?_
    exact Filter.Eventually.of_forall (fun ω => by
      have hnonneg :
          0 ≤ (ridgeWeight (X ω) (Y ω) lam i - w ω i) ^ (2 : ℕ) := sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact hsq_bound ω i)
  have hd_int : ∀ i : Fin p,
      Integrable (fun ω => ridgeWeight (X ω) (Y ω) lam i - w ω i) μ := by
    intro i
    let f : Ω → ℝ := fun ω => ridgeWeight (X ω) (Y ω) lam i - w ω i
    have hg : Integrable (fun ω => (1 + f ω ^ (2 : ℕ)) / 2) μ := by
      have h := (MeasureTheory.integrable_const (μ := μ) (1 : ℝ)).add (hd_sq_int i)
      simpa [f] using h.div_const 2
    have hae : AEStronglyMeasurable f μ :=
      (hd_amb i).stronglyMeasurable.aestronglyMeasurable
    refine hg.mono' hae ?_
    exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (f ω - 1), sq_nonneg (f ω + 1)])
  have hprod_int : ∀ i j : Fin p,
      Integrable (fun ω =>
        (ridgeWeight (X ω) (Y ω) lam i - w ω i) *
          (ridgeWeight (X ω) (Y ω) lam j - w ω j)) μ := by
    intro i j
    have hg : Integrable (fun ω =>
        ((ridgeWeight (X ω) (Y ω) lam i - w ω i) ^ (2 : ℕ) +
          (ridgeWeight (X ω) (Y ω) lam j - w ω j) ^ (2 : ℕ)) / 2) μ := by
      have h := (hd_sq_int i).add (hd_sq_int j)
      simpa using h.div_const 2
    have hmeas_prod : Measurable (fun ω =>
        (ridgeWeight (X ω) (Y ω) lam i - w ω i) *
          (ridgeWeight (X ω) (Y ω) lam j - w ω j)) :=
      (hd_amb i).mul (hd_amb j)
    have hae : AEStronglyMeasurable (fun ω =>
        (ridgeWeight (X ω) (Y ω) lam i - w ω i) *
          (ridgeWeight (X ω) (Y ω) lam j - w ω j)) μ :=
      hmeas_prod.stronglyMeasurable.aestronglyMeasurable
    refine hg.mono' hae ?_
    exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg
        (|ridgeWeight (X ω) (Y ω) lam i - w ω i| -
          |ridgeWeight (X ω) (Y ω) lam j - w ω j|),
        sq_abs (ridgeWeight (X ω) (Y ω) lam i - w ω i),
        sq_abs (ridgeWeight (X ω) (Y ω) lam j - w ω j)])
  exact ⟨hd_meas, hd_sq_int, hd_int, hprod_int⟩
  /- @proof-region region.target-node.session.2b05293982a94b71 end -/

end Statlib.Imported

