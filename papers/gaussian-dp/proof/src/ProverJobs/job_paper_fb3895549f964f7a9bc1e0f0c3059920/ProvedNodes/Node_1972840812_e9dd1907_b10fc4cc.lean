import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem gaussian_trade_off_interior_identity_e9dd1907 : ∀ (mu alpha : ℝ) (hmu : 0 ≤ mu) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (z : ℝ) (hz : Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF z = 1 - alpha),
    tradeOff (ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.gaussianReal mu 1) alpha
      = Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF (z - mu) := by
  /- @proof-region region.target-node.session.ce6189728e9d2060 begin -/
  intro mu alpha hmu halpha0 halpha1 z hz
  unfold Statlib.StatFoundation.RandomVariable.Gaussian.standardGaussianCDF at hz ⊢
  let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let Q : Measure ℝ := ProbabilityTheory.gaussianReal mu 1
  change P.real (Set.Iic z) = 1 - alpha at hz
  change tradeOff P Q alpha = P.real (Set.Iic (z - mu))
  haveI : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  haveI : IsProbabilityMeasure Q := by
    dsimp [Q]
    infer_instance
  let ψ : ℝ → ℝ := fun x => if z < x then 1 else 0
  have hψ_eq_ind : ψ = (Set.Ioi z).indicator (fun _ : ℝ => (1 : ℝ)) := by
    funext x
    simp [ψ, Set.indicator]
  have hψ_meas : Measurable ψ := by
    rw [hψ_eq_ind]
    exact measurable_const.indicator measurableSet_Ioi
  have hψ_bound : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := by
    intro x
    dsimp [ψ]
    split_ifs <;> norm_num
  have hP_real_univ : P.real Set.univ = 1 := by
    simp [Measure.real]
  have hcompl_Ioi_Iic : ∀ t : ℝ, Set.Ioi t = (Set.Iic t)ᶜ := by
    intro t
    ext x
    simp [Set.mem_Ioi, Set.mem_Iic]
  have hP_real_Ioi : P.real (Set.Ioi z) = alpha := by
    rw [hcompl_Ioi_Iic z, MeasureTheory.measureReal_compl measurableSet_Iic]
    rw [hP_real_univ, hz]
    ring
  have hψ_int_P : ∫ x, ψ x ∂P = alpha := by
    rw [hψ_eq_ind, MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Ioi]
    simp [hP_real_Ioi]
  have hQ_eq_map : Q = Measure.map (fun x : ℝ => x + mu) P := by
    dsimp [Q, P]
    simpa using
      (ProbabilityTheory.gaussianReal_map_add_const (μ := (0 : ℝ)) (v := (1 : NNReal)) mu).symm
  have hpre_add : (fun x : ℝ => x + mu) ⁻¹' Set.Ioi z = Set.Ioi (z - mu) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have hQ_measure_Ioi : Q (Set.Ioi z) = P (Set.Ioi (z - mu)) := by
    rw [hQ_eq_map]
    have hmeas_add : Measurable (fun x : ℝ => x + mu) := measurable_id.add_const mu
    rw [MeasureTheory.Measure.map_apply hmeas_add measurableSet_Ioi, hpre_add]
  have hQ_real_Ioi : Q.real (Set.Ioi z) = 1 - P.real (Set.Iic (z - mu)) := by
    change (Q (Set.Ioi z)).toReal = 1 - (P (Set.Iic (z - mu))).toReal
    rw [hQ_measure_Ioi]
    change P.real (Set.Ioi (z - mu)) = 1 - P.real (Set.Iic (z - mu))
    rw [hcompl_Ioi_Iic (z - mu), MeasureTheory.measureReal_compl measurableSet_Iic]
    rw [hP_real_univ]
  have hψ_int_Q : ∫ x, ψ x ∂Q = Q.real (Set.Ioi z) := by
    rw [hψ_eq_ind, MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Ioi]
    simp
  have hψ_error : 1 - ∫ x, ψ x ∂Q = P.real (Set.Iic (z - mu)) := by
    rw [hψ_int_Q, hQ_real_Ioi]
    ring
  let a : ℝ := (1 : ℝ)⁻¹ * (mu - 0)
  let L : ℝ → ℝ := fun x => Real.exp (a * (x - 0) - 2⁻¹ * a * (mu - 0))
  let fden : ℝ → ENNReal := fun x => ENNReal.ofReal (L x)
  have hshift :=
    Statlib.StatFoundation.RandomVariable.Gaussian.gaussianReal_shift_density_moments
      (1 : ℝ) zero_lt_one 0 mu
  rcases hshift with ⟨hfden_meas0, hQdens0, hden_lintegral0, -⟩
  have hfden_meas : Measurable fden := by
    simpa [fden, L, a] using hfden_meas0
  have hQdens : Q = P.withDensity fden := by
    dsimp [Q, P, fden, L, a]
    simpa using hQdens0
  have hden_lintegral : ∫⁻ x, fden x ∂P = 1 := by
    dsimp [P, fden, L, a]
    simpa using hden_lintegral0
  have hden_ne_top : ∫⁻ x, fden x ∂P ≠ ⊤ := by
    rw [hden_lintegral]
    exact ENNReal.one_ne_top
  have hden_lt_top : ∀ᵐ x ∂P, fden x < ⊤ := by
    exact Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hL_meas : Measurable L := by
    have hlin : Continuous (fun x : ℝ => a * (x - 0) - 2⁻¹ * a * (mu - 0)) := by
      have h1 : Continuous (fun x : ℝ => a * (x - 0)) :=
        continuous_const.mul (continuous_id.sub continuous_const)
      exact h1.sub continuous_const
    have hL_cont : Continuous L := by
      dsimp [L]
      exact Real.continuous_exp.comp hlin
    exact hL_cont.measurable
  have hL_int : Integrable L P := by
    have hL_nn : 0 ≤ᶠ[ae P] L :=
      Filter.Eventually.of_forall fun x => (Real.exp_pos _).le
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hL_meas.aestronglyMeasurable hL_nn).mp (by simpa [fden] using hden_ne_top)
  have ha_nonneg : 0 ≤ a := by
    simpa [a] using hmu
  have hL_mono : Monotone L := by
    intro x y hxy
    dsimp [L]
    apply Real.exp_le_exp.mpr
    have hmul : a * (x - 0) ≤ a * (y - 0) :=
      mul_le_mul_of_nonneg_left (by linarith) ha_nonneg
    linarith
  have hQ_integral : ∀ g : ℝ → ℝ, ∫ x, g x ∂Q = ∫ x, L x * g x ∂P := by
    intro g
    rw [hQdens, integral_withDensity_eq_integral_toReal_smul
      hfden_meas hden_lt_top]
    simp_rw [show ∀ x, (fden x).toReal = L x from
      fun x => ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  let S : Set ℝ :=
    { y : ℝ | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∫ x, φ x ∂P) ≤ alpha ∧ y = 1 - ∫ x, φ x ∂Q }
  have hS_nonempty : S.Nonempty := by
    refine ⟨1 - ∫ x, ψ x ∂Q, ?_⟩
    exact ⟨ψ, hψ_meas, hψ_bound, le_of_eq hψ_int_P, rfl⟩
  have hS_lower : ∀ y ∈ S, P.real (Set.Iic (z - mu)) ≤ y := by
    intro y hy
    rcases hy with ⟨φ, hφ_meas, hφ_bound, hφ_Ple, hy_eq⟩
    have hφ_int_P : Integrable φ P := by
      refine MeasureTheory.Integrable.of_bound hφ_meas.aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bound x).1]
        exact (hφ_bound x).2
    have hψ_int_P_int : Integrable ψ P := by
      refine MeasureTheory.Integrable.of_bound hψ_meas.aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ_bound x).1]
        exact (hψ_bound x).2
    have hL_nn : ∀ x, 0 ≤ L x := fun x => (Real.exp_pos _).le
    have hLφ_int : Integrable (fun x => L x * φ x) P := by
      refine MeasureTheory.Integrable.mono hL_int (hL_meas.mul hφ_meas).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hL_nn x) (hφ_bound x).1),
          abs_of_nonneg (hL_nn x)]
        exact mul_le_mul_of_nonneg_left (hφ_bound x).2 (hL_nn x) |> fun h => by simpa using h
    have hLψ_int : Integrable (fun x => L x * ψ x) P := by
      refine MeasureTheory.Integrable.mono hL_int (hL_meas.mul hψ_meas).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hL_nn x) (hψ_bound x).1),
          abs_of_nonneg (hL_nn x)]
        exact mul_le_mul_of_nonneg_left (hψ_bound x).2 (hL_nn x) |> fun h => by simpa using h
    have hpoint : ∀ x, L x * φ x - L x * ψ x ≤ L z * (φ x - ψ x) := by
      intro x
      by_cases hx : z < x
      · have hψx : ψ x = 1 := by simp [ψ, hx]
        have hLx_ge : L z ≤ L x := hL_mono hx.le
        have hprod : (φ x - 1) * (L x - L z) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [(hφ_bound x).2]) (by linarith)
        rw [hψx]
        nlinarith [hprod]
      · have hxz : x ≤ z := le_of_not_gt hx
        have hψx : ψ x = 0 := by simp [ψ, hx]
        have hLx_le : L x ≤ L z := hL_mono hxz
        have hprod : φ x * (L x - L z) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hφ_bound x).1 (by linarith)
        rw [hψx]
        nlinarith [hprod]
    have hdiffP : ∫ x, φ x ∂P - ∫ x, ψ x ∂P ≤ 0 := by
      linarith [hφ_Ple, hψ_int_P]
    have hLz_nonneg : 0 ≤ L z := hL_nn z
    have hright_nonpos : L z * (∫ x, φ x ∂P - ∫ x, ψ x ∂P) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hLz_nonneg hdiffP
    have hφ_ψ_le : ∫ x, φ x ∂Q ≤ ∫ x, ψ x ∂Q := by
      have h_int :
          ∫ x, (L x * φ x - L x * ψ x) ∂P ≤
            ∫ x, (L z * (φ x - ψ x)) ∂P := by
        refine MeasureTheory.integral_mono_ae ?_ ?_ ?_
        · exact hLφ_int.sub hLψ_int
        · exact (hφ_int_P.sub hψ_int_P_int).const_mul (L z)
        · exact Filter.Eventually.of_forall hpoint
      rw [MeasureTheory.integral_sub hLφ_int hLψ_int,
        MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub hφ_int_P hψ_int_P_int,
        ← hQ_integral φ, ← hQ_integral ψ] at h_int
      linarith
    rw [hy_eq, ← hψ_error]
    linarith [hφ_ψ_le]
  have hS_bdd : BddBelow S :=
    ⟨P.real (Set.Iic (z - mu)), fun y hy => hS_lower y hy⟩
  have htrade : tradeOff P Q alpha = P.real (Set.Iic (z - mu)) := by
    change sInf S = P.real (Set.Iic (z - mu))
    apply le_antisymm
    · apply csInf_le hS_bdd
      refine ⟨ψ, hψ_meas, hψ_bound, le_of_eq hψ_int_P, ?_⟩
      rw [hψ_error]
    · apply le_csInf hS_nonempty
      intro y hy
      exact hS_lower y hy
  exact htrade
  /- @proof-region region.target-node.session.ce6189728e9d2060 end -/

end Statlib.Imported

