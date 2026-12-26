import Statlib.HighDim.MatrixCompletion.TangentRankoneVectorization
import Lean
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Vocabulary
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Base

namespace PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianWishartD2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianWishartD2))
open _root_.PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.GaussianWishartD2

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

set_option autoImplicit false in
theorem wishart_resolvent_rescaling_d64c1da2 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ)
    (E : (k : ℕ) → Ω → Matrix (Fin (n k)) (Fin (p k)) ℝ)
    (c kappa : ℝ)
    (hn_pos : ∀ k : ℕ, 0 < n k)
    (hp_pos : ∀ k : ℕ, 0 < p k)
    (hn_lim : Tendsto n atTop atTop)
    (hc : 0 < c)
    (hAspect : Tendsto (fun k : ℕ => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 c))
    (hE_meas : ∀ k : ℕ, Measurable (E k))
    (hE_indep : ∀ k : ℕ,
      iIndepFun (fun (ij : Fin (n k) × Fin (p k)) (ω : Ω) => E k ω ij.1 ij.2) μ)
    (hE_law : ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
      Measure.map (fun ω : Ω => E k ω i j) μ = gaussianReal 0 1)
    (hkappa : 0 < kappa),
    TendstoInMeasure μ
      (fun (k : ℕ) (ω : Ω) =>
        let A := E k ω
        let S0 := (n k : ℝ)⁻¹ • (Aᵀ * A)
        let a := (Real.sqrt (1 + 2 / (p k : ℝ)))⁻¹
        let S := a • S0
        let ridge := kappa • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)
        Real.sqrt (p k : ℝ) *
          ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (p k)))
            ((S + ridge)⁻¹ - (S0 + ridge)⁻¹)‖)
      atTop (fun _ : Ω => (0 : ℝ)) := by
  /- @proof-region region.target-node.session.2f0f6632685ad856 begin -/
  intro Ω _ μ _ n p E c kappa hn_pos hp_pos hn_lim hc hAspect hE_meas hE_indep hE_law hkappa
  have hscale (x : ℝ) (hx : 0 < x) :
      0 < (Real.sqrt (1 + 2 / x))⁻¹ ∧
      0 ≤ 1 - (Real.sqrt (1 + 2 / x))⁻¹ ∧
      1 - (Real.sqrt (1 + 2 / x))⁻¹ ≤ x⁻¹ := by
    let t := Real.sqrt (1 + 2 / x)
    have ht : 0 < t := by dsimp [t]; positivity
    have ht2 : t ^ 2 = 1 + 2 / x := by
      dsimp [t]
      exact Real.sq_sqrt (by positivity)
    have ht1 : 1 ≤ t := by
      have h := div_pos (show (0 : ℝ) < 2 by norm_num) hx
      nlinarith
    refine ⟨inv_pos.mpr ht, sub_nonneg.mpr ((inv_le_one₀ ht).mpr ht1), ?_⟩
    have hrel : (1 - t⁻¹) * (t * (t + 1)) = 2 / x := by
      calc
        (1 - t⁻¹) * (t * (t + 1)) = t ^ 2 - 1 := by field_simp; ring
        _ = 2 / x := by linarith
    have hlarge : 2 ≤ t * (t + 1) := by nlinarith
    have hd : 0 ≤ 1 - t⁻¹ := sub_nonneg.mpr ((inv_le_one₀ ht).mpr ht1)
    have h := mul_le_mul_of_nonneg_left hlarge hd
    rw [hrel] at h
    change 1 - t⁻¹ ≤ x⁻¹
    rw [div_eq_mul_inv] at h
    linarith only [h]
  have hnR : Tendsto (fun k => (n k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn_lim
  have hpR : Tendsto (fun k => (p k : ℝ)) atTop atTop := by
    have hhalf : 0 < c / 2 := by positivity
    have ha : ∀ᶠ k in atTop, c / 2 < (p k : ℝ) / (n k : ℝ) :=
      hAspect.eventually (lt_mem_nhds (by linarith : c / 2 < c))
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [ha, (tendsto_atTop.1 hnR) (b / (c / 2))] with k hk hb
    have hn' : (0 : ℝ) < n k := by exact_mod_cast hn_pos k
    exact ((div_le_iff₀ hhalf).mp hb).trans (by
      rw [mul_comm]
      exact ((lt_div_iff₀ hn').mp hk).le)
  have hscalar (a x : ℝ) (ha : 0 < a) (hd : 0 ≤ 1 - a) (hx : 0 ≤ x) :
      |(a * x + kappa)⁻¹ - (x + kappa)⁻¹| ≤ (1 - a) * kappa⁻¹ := by
    have hu : 0 < a * x + kappa := by positivity
    have hv : 0 < x + kappa := by positivity
    have hrel : (a * x + kappa)⁻¹ - (x + kappa)⁻¹ =
        ((1 - a) * (a * x + kappa)⁻¹) * (x / (x + kappa)) := by
      field_simp
      <;> ring
    have hfrac : x / (x + kappa) ≤ 1 := (div_le_one hv).2 (by linarith)
    rw [hrel, abs_of_nonneg (by positivity)]
    calc
      _ ≤ ((1 - a) * (a * x + kappa)⁻¹) * 1 :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ ≤ (1 - a) * kappa⁻¹ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ hkappa (le_add_of_nonneg_left (mul_nonneg ha.le hx))) hd
  have hmatrix (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosSemidef)
      (a : ℝ) (ha : 0 < a) (hd : 0 ≤ 1 - a) :
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d))
        ((a • B + kappa • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ -
          (B + kappa • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹)‖ ≤ (1 - a) * kappa⁻¹ := by
    let M := Matrix (Fin d) (Fin d) ℝ
    let U := hB.isHermitian.eigenvectorUnitary
    let e := (Unitary.conjStarAlgAut ℝ M) U
    let vals := hB.isHermitian.eigenvalues
    have hvals (i : Fin d) : 0 ≤ vals i := hB.eigenvalues_nonneg i
    have hdiag : B = e (Matrix.diagonal vals) := by
      simpa [e, U, vals, M, Function.comp_def] using hB.isHermitian.spectral_theorem
    have hres (b : ℝ) (hb : 0 ≤ b) :
        (b • B + kappa • (1 : M))⁻¹ =
          e (Matrix.diagonal (fun i => (b * vals i + kappa)⁻¹)) := by
      apply Matrix.inv_eq_right_inv
      have hdiag' : b • B + kappa • (1 : M) =
          e (Matrix.diagonal (fun i => b * vals i + kappa)) := by
        rw [← Matrix.diagonal_add (fun i => b * vals i) (fun _ => kappa), map_add]
        congr 1
        · have heq : (fun i => b * vals i) = b • vals := rfl
          rw [heq, Matrix.diagonal_smul, map_smul, ← hdiag]
        · have heq : (fun _ : Fin d => kappa) = kappa • (fun _ : Fin d => (1 : ℝ)) := by
            ext i
            change kappa = kappa * 1
            rw [mul_one]
          rw [heq, Matrix.diagonal_smul, Matrix.diagonal_one, map_smul, map_one]
      rw [hdiag', ← map_mul, Matrix.diagonal_mul_diagonal, ← map_one e]
      congr 1
      rw [← Matrix.diagonal_one]
      congr 1
      funext i
      have hpos : 0 < b * vals i + kappa := add_pos_of_nonneg_of_pos (mul_nonneg hb (hvals i)) hkappa
      field_simp
    have hres₁ : (B + kappa • (1 : M))⁻¹ =
        e (Matrix.diagonal (fun i => (vals i + kappa)⁻¹)) := by
      simpa using hres 1 (by norm_num)
    rw [hres a ha.le, hres₁, ← map_sub, Matrix.diagonal_sub]
    exact open scoped Matrix.Norms.L2Operator in by
      let v : Fin d → ℝ := fun i => (a * vals i + kappa)⁻¹ - (vals i + kappa)⁻¹
      change ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) (e (Matrix.diagonal v))‖ ≤ _
      rw [Statlib.StatFoundation.Convergence.matrix_toEuclideanCLM_norm_eq_l2_opNorm_real]
      change ‖((Unitary.conjStarAlgAut ℝ M) U) (Matrix.diagonal v)‖ ≤ _
      rw [Unitary.conjStarAlgAut_apply]
      have hU : (U : M) ∈ unitary M := U.property
      have hone : ‖(1 : M)‖ ≤ 1 := by
        change ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1
        rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 (fun i => by simp)
      have hUn : ‖(U : M)‖ ≤ 1 := by
        have hsq := Matrix.l2_opNorm_conjTranspose_mul_self (U : M)
        have hprod : (U : M).conjTranspose * (U : M) = 1 :=
          Unitary.star_mul_self_of_mem hU
        rw [hprod] at hsq
        nlinarith [norm_nonneg (U : M)]
      have hUstar : ‖star (U : M)‖ ≤ 1 := by
        rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
        exact hUn
      refine (show ‖(U : M) * Matrix.diagonal v * star (U : M)‖ ≤ ‖Matrix.diagonal v‖ from ?_).trans ?_
      · calc
          _ ≤ ‖(U : M) * Matrix.diagonal v‖ * ‖star (U : M)‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ ‖(U : M) * Matrix.diagonal v‖ * 1 :=
            mul_le_mul_of_nonneg_left hUstar (norm_nonneg _)
          _ = ‖(U : M) * Matrix.diagonal v‖ := mul_one _
          _ ≤ ‖(U : M)‖ * ‖Matrix.diagonal v‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ 1 * ‖Matrix.diagonal v‖ := mul_le_mul_of_nonneg_right hUn (norm_nonneg _)
          _ = _ := one_mul _
      rw [Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      rw [Real.norm_eq_abs]
      exact hscalar a (vals i) ha hd (hvals i)
  have hlim : Tendsto (fun k => (Real.sqrt (p k : ℝ))⁻¹ * kappa⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (Real.tendsto_sqrt_atTop.comp hpR)
    simpa [Function.comp_def] using h.mul_const kappa⁻¹
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk
  have hp' : (0 : ℝ) < p k := by exact_mod_cast hp_pos k
  have hs := hscale (p k : ℝ) hp'
  have hsq : Real.sqrt (p k : ℝ) * (p k : ℝ)⁻¹ = (Real.sqrt (p k : ℝ))⁻¹ := by
    have hpos : 0 < Real.sqrt (p k : ℝ) := Real.sqrt_pos.2 hp'
    field_simp
    nlinarith [Real.sq_sqrt hp'.le]
  have hempty : {ω : Ω | ε ≤ ‖(let A := E k ω
      let S0 := (n k : ℝ)⁻¹ • (Aᵀ * A)
      let a := (Real.sqrt (1 + 2 / (p k : ℝ)))⁻¹
      let S := a • S0
      let ridge := kappa • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)
      Real.sqrt (p k : ℝ) * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin (p k)))
        ((S + ridge)⁻¹ - (S0 + ridge)⁻¹)‖) - 0‖} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω
    dsimp only [Set.mem_setOf_eq]
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply not_le.mpr
    refine lt_of_le_of_lt ?_ hk
    let B := (n k : ℝ)⁻¹ • ((E k ω)ᵀ * E k ω)
    have hB : B.PosSemidef := by
      have hgram : ((E k ω)ᵀ * E k ω).PosSemidef := by
        simpa using Matrix.posSemidef_conjTranspose_mul_self (E k ω)
      exact hgram.smul (by positivity : 0 ≤ (n k : ℝ)⁻¹)
    calc
      _ ≤ Real.sqrt (p k : ℝ) *
          ((1 - (Real.sqrt (1 + 2 / (p k : ℝ)))⁻¹) * kappa⁻¹) :=
        mul_le_mul_of_nonneg_left (hmatrix _ B hB _ hs.1 hs.2.1) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (p k : ℝ) * ((p k : ℝ)⁻¹ * kappa⁻¹) := by gcongr; exact hs.2.2
      _ = _ := by rw [← mul_assoc, hsq]
  rw [hempty, measure_empty]
  /- @proof-region region.target-node.session.2f0f6632685ad856 end -/

end

end Statlib.Imported

