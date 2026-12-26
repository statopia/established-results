import Lean
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Vocabulary
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Base
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ExternalNodes.Node_f9016d0889b0c03e9436

namespace PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open Classical

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem det_ratio_rouche_hermitian_disk_count_261082ab : ∀ (n : ℕ) (A W : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (c : ℝ) (η : ℝ) (hη : 0 < η) (k : ℕ) (F : ℂ → ℂ)
    (hF_analytic : ∀ z : ℂ, ‖z - (c : ℂ)‖ ≤ η → AnalyticAt ℂ F z)
    (hW_det : ∀ z : ℂ, ‖z - (c : ℂ)‖ ≤ η →
      (W - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0)
    (h_boundary : ∀ z : ℂ, ‖z - (c : ℂ)‖ = η →
      ‖(A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det /
          (W - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det - F z‖ < ‖F z‖)
    (hF_nonzero : ∀ z : ℂ, ‖z - (c : ℂ)‖ ≤ η → z ≠ (c : ℂ) → F z ≠ 0)
    (hF_order : analyticOrderAt F (c : ℂ) = (k : ℕ∞)),
    (A.charpoly.roots.filter
      (fun z : ℂ => z.im = 0 ∧ c - η < z.re ∧ z.re < c + η)).card = k := by
  /- @proof-region region.target-node.session.45c84bdf8a521e70 begin -/
  intro n A W hA c η hη k F hF_analytic hW_det h_boundary hF_nonzero hF_order
  let Ω : Set ℂ := Metric.ball (c : ℂ) η
  let P : ℂ → ℂ := fun z => (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det
  let Q : ℂ → ℂ := fun z => (W - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det
  let U : Set ℂ := {z | AnalyticAt ℂ F z ∧ Q z ≠ 0}
  let R : ℂ → ℂ := fun z => P z / Q z
  have hΩ_ne : Ω.Nonempty := by
    refine ⟨(c : ℂ), ?_⟩
    simpa [Ω, Metric.mem_ball, dist_self] using hη
  have hΩ_bdd : Bornology.IsBounded Ω := by
    simpa [Ω] using (Metric.isBounded_ball (x := (c : ℂ)) (r := η))
  have hΩ_open : IsOpen Ω := by
    simpa [Ω] using (Metric.isOpen_ball (x := (c : ℂ)) (ε := η))
  have hQ_cont : Continuous Q := by
    dsimp only [Q]
    exact (continuous_const.sub (continuous_id.smul continuous_const : Continuous (fun z : ℂ => z • (1 : Matrix (Fin n) (Fin n) ℂ)))).matrix_det
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | AnalyticAt ℂ F z} := isOpen_analyticAt ℂ F
    have h2 : IsOpen {z : ℂ | Q z ≠ 0} := by
      simpa using ((isOpen_ne (x := (0 : ℂ))).preimage hQ_cont)
    simpa [U] using h1.inter h2
  have hclosure_sub : closure Ω ⊆ U := by
    intro z hz
    have hz_closed : z ∈ Metric.closedBall (c : ℂ) η :=
      Metric.closure_ball_subset_closedBall hz
    have hnorm : ‖z - (c : ℂ)‖ ≤ η := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz_closed
    refine ⟨hF_analytic z hnorm, ?_⟩
    simpa [Q] using hW_det z hnorm
  have hbd_pwC1 : ContDiffOn ℝ 1 (id : ℂ → ℂ) (frontier Ω) := by
    exact contDiff_id.contDiffOn
  have hbd_inj : Set.InjOn (id : ℂ → ℂ) (frontier Ω) := by
    exact Set.injOn_id _
  have hbd_closed : IsClosed (frontier Ω) := by
    exact isClosed_frontier
  have hF_an_U : AnalyticOnNhd ℂ F U := by
    intro z hz
    exact hz.1
  have hPeval : ∀ z : ℂ, P z = (-1 : ℂ) ^ n * Polynomial.eval z A.charpoly := by
    intro z
    have hscalar : z • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.scalar (Fin n) z := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    have hneg : A - Matrix.scalar (Fin n) z = -(Matrix.scalar (Fin n) z - A) := by
      exact (neg_sub (Matrix.scalar (Fin n) z) A).symm
    dsimp only [P]
    rw [hscalar, hneg, Matrix.det_neg, ← Matrix.eval_charpoly]
    simp [Fintype.card_fin]
  have hQeval : ∀ z : ℂ, Q z = (-1 : ℂ) ^ n * Polynomial.eval z W.charpoly := by
    intro z
    have hscalar : z • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.scalar (Fin n) z := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    have hneg : W - Matrix.scalar (Fin n) z = -(Matrix.scalar (Fin n) z - W) := by
      exact (neg_sub (Matrix.scalar (Fin n) z) W).symm
    dsimp only [Q]
    rw [hscalar, hneg, Matrix.det_neg, ← Matrix.eval_charpoly]
    simp [Fintype.card_fin]
  have hPat : ∀ z : ℂ, AnalyticAt ℂ P z := by
    intro z
    have hdiff : Differentiable ℂ
        (fun x : ℂ => (-1 : ℂ) ^ n * Polynomial.eval x A.charpoly) :=
      (Polynomial.differentiable A.charpoly).const_mul ((-1 : ℂ) ^ n)
    have hEq : P = fun x : ℂ => (-1 : ℂ) ^ n * Polynomial.eval x A.charpoly := by
      funext x
      exact hPeval x
    rw [hEq]
    exact hdiff.analyticAt z
  have hQat : ∀ z : ℂ, AnalyticAt ℂ Q z := by
    intro z
    have hdiff : Differentiable ℂ
        (fun x : ℂ => (-1 : ℂ) ^ n * Polynomial.eval x W.charpoly) :=
      (Polynomial.differentiable W.charpoly).const_mul ((-1 : ℂ) ^ n)
    have hEq : Q = fun x : ℂ => (-1 : ℂ) ^ n * Polynomial.eval x W.charpoly := by
      funext x
      exact hQeval x
    rw [hEq]
    exact hdiff.analyticAt z
  have hR_an_U : AnalyticOnNhd ℂ R U := by
    intro z hz
    simpa [R] using (hPat z).div (hQat z) hz.2
  have hP_an_Ω : AnalyticOnNhd ℂ P Ω := by
    intro z hz
    exact hPat z
  have hQ_an_Ω : AnalyticOnNhd ℂ Q Ω := by
    intro z hz
    exact hQat z
  have hQ_ne_Ω : ∀ z ∈ Ω, Q z ≠ 0 := by
    intro z hz
    exact (hclosure_sub (subset_closure hz)).2
  have hg_an_U : AnalyticOnNhd ℂ (fun z => R z - F z) U := by
    intro z hz
    exact (hR_an_U z hz).sub (hF_an_U z hz)
  have hineq : ∀ z ∈ frontier Ω, ‖R z - F z‖ < ‖F z‖ := by
    intro z hz
    have hz_ball : z ∈ frontier (Metric.ball (c : ℂ) η) := by
      simpa [Ω] using hz
    have hsphere : z ∈ Metric.sphere (c : ℂ) η :=
      Metric.frontier_ball_subset_sphere hz_ball
    have hnorm : ‖z - (c : ℂ)‖ = η := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hsphere
    simpa [R, P, Q] using h_boundary z hnorm
  have hrouche := ext_rouche_s_theorem_f9016d08 Ω U hΩ_ne hΩ_bdd hΩ_open hU_open
    hclosure_sub hbd_pwC1 hbd_inj hbd_closed F (fun z => R z - F z) hF_an_U hg_an_U hineq
  have hsum_raw : (∑ᶠ z, (MeromorphicOn.divisor F Ω z : ℝ)) =
      (∑ᶠ z, (MeromorphicOn.divisor (F + fun z => R z - F z) Ω z : ℝ)) := hrouche.2.2
  have hfun : (F + fun z => R z - F z) = R := by
    funext z
    dsimp only [Pi.add_apply]
    ring
  have hsum : (∑ᶠ z, (MeromorphicOn.divisor F Ω z : ℝ)) =
      (∑ᶠ z, (MeromorphicOn.divisor R Ω z : ℝ)) := by
    rwa [hfun] at hsum_raw
  have hroots_herm := hA.roots_charpoly_eq_eigenvalues
  have hF_an_Ω : AnalyticOnNhd ℂ F Ω := by
    intro z hz
    have hlt : ‖z - (c : ℂ)‖ < η := by
      simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz
    exact hF_analytic z (le_of_lt hlt)
  have hR_an_Ω : AnalyticOnNhd ℂ R Ω := by
    intro z hz
    exact hR_an_U z (hclosure_sub (subset_closure hz))
  have hF_mer : MeromorphicOn F Ω := hF_an_Ω.meromorphicOn
  have hcΩ : (c : ℂ) ∈ Ω := by
    simp [Ω, Metric.mem_ball, dist_self, hη]
  have hdivF_c : MeromorphicOn.divisor F Ω (c : ℂ) = (k : ℤ) := by
    rw [MeromorphicOn.divisor_apply hF_mer hcΩ,
      (hF_an_Ω (c : ℂ) hcΩ).meromorphicOrderAt_eq, hF_order]
    simp
  have hdivF_eq_zero : ∀ z ∈ Ω, z ≠ (c : ℂ) → MeromorphicOn.divisor F Ω z = 0 := by
    intro z hz hzc
    have hlt : ‖z - (c : ℂ)‖ < η := by
      simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz
    have hnz : F z ≠ 0 := hF_nonzero z (le_of_lt hlt) hzc
    have hord : analyticOrderAt F z = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hnz)
    rw [MeromorphicOn.divisor_apply hF_mer hz,
      (hF_an_Ω z hz).meromorphicOrderAt_eq, hord]
    simp
  have hdivF_zero : ∀ z : ℂ, z ≠ (c : ℂ) → MeromorphicOn.divisor F Ω z = 0 := by
    intro z hzc
    by_cases hz : z ∈ Ω
    · exact hdivF_eq_zero z hz hzc
    · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem
        (MeromorphicOn.divisor F Ω) hz
  have hsuppF : Function.support (fun z : ℂ => (MeromorphicOn.divisor F Ω z : ℝ)) ⊆
      ↑({(c : ℂ)} : Finset ℂ) := by
    intro z hz
    have hne_real : (MeromorphicOn.divisor F Ω z : ℝ) ≠ 0 := hz
    have hne_int : MeromorphicOn.divisor F Ω z ≠ 0 := by
      exact_mod_cast hne_real
    by_contra hmem
    have hzc : z ≠ (c : ℂ) := by simpa using hmem
    exact hne_int (hdivF_zero z hzc)
  have hsumF : (∑ᶠ z, (MeromorphicOn.divisor F Ω z : ℝ)) = (k : ℝ) := by
    rw [finsum_eq_sum_of_support_subset _ hsuppF]
    simp [hdivF_c]
  have hp_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hP_order : ∀ z : ℂ, analyticOrderAt P z =
      (Polynomial.rootMultiplicity z A.charpoly : ℕ∞) := by
    intro z
    let p : Polynomial ℂ := A.charpoly
    let m : ℕ := Polynomial.rootMultiplicity z p
    let fac : Polynomial ℂ := (Polynomial.X - Polynomial.C z) ^ m
    let q : Polynomial ℂ := p /ₘ fac
    have hfac_monic : fac.Monic := (Polynomial.monic_X_sub_C z).pow m
    have hmod : p %ₘ fac = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hfac_monic).mpr
        (Polynomial.pow_rootMultiplicity_dvd p z)
    have hp_eq : p = fac * q := by
      simpa [fac, q, m, p] using
        (Polynomial.pow_mul_divByMonic_rootMultiplicity_eq p z).symm
    have hqz : Polynomial.eval z q ≠ 0 := by
      simpa [q, fac, m, p] using
        (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero z hp_ne)
    have hPfactor : P = fun w : ℂ =>
        ((-1 : ℂ) ^ n * (w - z) ^ m) * Polynomial.eval w q := by
      funext w
      have hp_eqA : A.charpoly = fac * q := by
        simpa [p] using hp_eq
      rw [hPeval w, hp_eqA]
      simp [fac, Polynomial.eval_mul, Polynomial.eval_pow, mul_assoc]
    have hlin_an : AnalyticAt ℂ (fun w : ℂ => w - z) z := by
      simpa using analyticAt_id.sub (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => z) z)
    have hlin_order : analyticOrderAt (fun w : ℂ => w - z) z = 1 := by
      have h := (analyticAt_id (𝕜 := ℂ) (z := z)).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
        (f := id) (x := z) (by simp)
      simpa using h
    have hpow_an : AnalyticAt ℂ (fun w : ℂ => (w - z) ^ m) z := hlin_an.pow m
    have hpow_order : analyticOrderAt (fun w : ℂ => (w - z) ^ m) z = (m : ℕ∞) := by
      change analyticOrderAt ((fun w : ℂ => w - z) ^ m) z = (m : ℕ∞)
      rw [analyticOrderAt_pow hlin_an, hlin_order]
      simp
    have hconst_an : AnalyticAt ℂ (fun _ : ℂ => (-1 : ℂ) ^ n) z := analyticAt_const
    have hconst_order : analyticOrderAt (fun _ : ℂ => (-1 : ℂ) ^ n) z = 0 := by
      apply analyticOrderAt_eq_zero.mpr
      exact Or.inr (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0))
    have hcp_an : AnalyticAt ℂ (fun w : ℂ => (-1 : ℂ) ^ n * (w - z) ^ m) z :=
      hconst_an.mul hpow_an
    have hcp_order : analyticOrderAt (fun w : ℂ => (-1 : ℂ) ^ n * (w - z) ^ m) z =
        (m : ℕ∞) := by
      change analyticOrderAt
        ((fun _ : ℂ => (-1 : ℂ) ^ n) * (fun w : ℂ => (w - z) ^ m)) z = (m : ℕ∞)
      rw [analyticOrderAt_mul hconst_an hpow_an, hconst_order, hpow_order]
      simp
    have hq_an : AnalyticAt ℂ (fun w : ℂ => Polynomial.eval w q) z :=
      (Polynomial.differentiable q).analyticAt z
    have hq_order : analyticOrderAt (fun w : ℂ => Polynomial.eval w q) z = 0 := by
      exact analyticOrderAt_eq_zero.mpr (Or.inr hqz)
    have htotal_order : analyticOrderAt
        (fun w : ℂ => ((-1 : ℂ) ^ n * (w - z) ^ m) * Polynomial.eval w q) z =
        (m : ℕ∞) := by
      change analyticOrderAt
        ((fun w : ℂ => (-1 : ℂ) ^ n * (w - z) ^ m) *
          (fun w : ℂ => Polynomial.eval w q)) z = (m : ℕ∞)
      rw [analyticOrderAt_mul hcp_an hq_an, hcp_order, hq_order]
      simp
    rw [analyticOrderAt_congr (Filter.EventuallyEq.of_eq hPfactor)]
    exact htotal_order
  have hP_mer : MeromorphicOn P Ω := hP_an_Ω.meromorphicOn
  have hQinv_an_Ω : AnalyticOnNhd ℂ Q⁻¹ Ω := by
    intro z hz
    exact (hQ_an_Ω z hz).inv (hQ_ne_Ω z hz)
  have hQinv_mer : MeromorphicOn Q⁻¹ Ω := hQinv_an_Ω.meromorphicOn
  have hP_mord_ne_top : ∀ z ∈ Ω, meromorphicOrderAt P z ≠ ⊤ := by
    intro z hz
    rw [(hP_an_Ω z hz).meromorphicOrderAt_eq, hP_order z]
    simp
  have hQinv_mord_ne_top : ∀ z ∈ Ω, meromorphicOrderAt Q⁻¹ z ≠ ⊤ := by
    intro z hz
    have hzan : AnalyticAt ℂ Q⁻¹ z := hQinv_an_Ω z hz
    have hval : Q⁻¹ z ≠ 0 := by
      change (Q z)⁻¹ ≠ 0
      exact inv_ne_zero (hQ_ne_Ω z hz)
    have hord : analyticOrderAt Q⁻¹ z = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hval)
    rw [hzan.meromorphicOrderAt_eq, hord]
    simp
  have hR_mul : R = P * Q⁻¹ := by
    funext z
    exact div_eq_mul_inv (P z) (Q z)
  have hdivRmul : MeromorphicOn.divisor R Ω =
      MeromorphicOn.divisor P Ω + MeromorphicOn.divisor Q⁻¹ Ω := by
    rw [hR_mul]
    exact MeromorphicOn.divisor_mul hP_mer hQinv_mer hP_mord_ne_top hQinv_mord_ne_top
  have hdivQinv_zero : MeromorphicOn.divisor Q⁻¹ Ω = 0 := by
    apply Function.locallyFinsuppWithin.ext
    intro z
    by_cases hz : z ∈ Ω
    · have hzan : AnalyticAt ℂ Q⁻¹ z := hQinv_an_Ω z hz
      have hval : Q⁻¹ z ≠ 0 := by
        change (Q z)⁻¹ ≠ 0
        exact inv_ne_zero (hQ_ne_Ω z hz)
      have hord : analyticOrderAt Q⁻¹ z = 0 :=
        analyticOrderAt_eq_zero.mpr (Or.inr hval)
      rw [MeromorphicOn.divisor_apply hQinv_mer hz, hzan.meromorphicOrderAt_eq, hord]
      simp
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem
        (MeromorphicOn.divisor Q⁻¹ Ω) hz]
      simp
  have hdivR_eq_divP : MeromorphicOn.divisor R Ω =
      MeromorphicOn.divisor P Ω := by
    rw [hdivRmul, hdivQinv_zero, add_zero]
  have hdivP_eq (z : ℂ) (hz : z ∈ Ω) :
      MeromorphicOn.divisor P Ω z =
        (Polynomial.rootMultiplicity z A.charpoly : ℤ) := by
    rw [MeromorphicOn.divisor_apply hP_mer hz,
      (hP_an_Ω z hz).meromorphicOrderAt_eq, hP_order z]
    simp
  have hsumR_P : (∑ᶠ z, (MeromorphicOn.divisor R Ω z : ℝ)) =
      (∑ᶠ z, (MeromorphicOn.divisor P Ω z : ℝ)) := by
    rw [hdivR_eq_divP]
  let pred : ℂ → Prop := fun z => z.im = 0 ∧ c - η < z.re ∧ z.re < c + η
  have hmemΩ_iff : ∀ z : ℂ, z.im = 0 →
      (z ∈ Ω ↔ c - η < z.re ∧ z.re < c + η) := by
    intro z hzim
    have hzreal : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzim])
    have hdist : dist z (c : ℂ) = |z.re - c| := by
      calc
        dist z (c : ℂ) = dist (z.re : ℂ) (c : ℂ) :=
          congrArg (fun w : ℂ => dist w (c : ℂ)) hzreal
        _ = ‖(z.re : ℂ) - (c : ℂ)‖ := dist_eq_norm _ _
        _ = |z.re - c| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    change (dist z (c : ℂ) < η ↔ c - η < z.re ∧ z.re < c + η)
    rw [hdist, abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  let S : Finset ℂ := (A.charpoly.roots.filter pred).toFinset
  have hsuppP : Function.support (fun z : ℂ => (MeromorphicOn.divisor P Ω z : ℝ)) ⊆ ↑S := by
    intro z hz
    have hne_real : (MeromorphicOn.divisor P Ω z : ℝ) ≠ 0 := hz
    have hne_int : MeromorphicOn.divisor P Ω z ≠ 0 := by
      exact_mod_cast hne_real
    have hzΩ : z ∈ Ω := by
      by_contra hnot
      exact hne_int (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem
        (MeromorphicOn.divisor P Ω) hnot)
    have hm_ne : Polynomial.rootMultiplicity z A.charpoly ≠ 0 := by
      intro hm0
      apply hne_int
      rw [hdivP_eq z hzΩ, hm0]
      simp
    have hroot : A.charpoly.IsRoot z := by
      by_contra hnr
      have himp : A.charpoly.IsRoot z → A.charpoly = 0 := fun h => absurd h hnr
      have hm0 : Polynomial.rootMultiplicity z A.charpoly = 0 :=
        (Polynomial.rootMultiplicity_eq_zero_iff (p := A.charpoly) (x := z)).mpr himp
      exact hm_ne hm0
    have hzroots : z ∈ A.charpoly.roots :=
      (Polynomial.mem_roots hp_ne).mpr hroot
    have hzim : z.im = 0 := by
      have hmem := hzroots
      rw [hroots_herm] at hmem
      rcases (Multiset.mem_map.mp hmem) with ⟨i, hi, hEq⟩
      rw [← hEq]
      simp
    have hzpred : pred z :=
      ⟨hzim, (hmemΩ_iff z hzim).mp hzΩ⟩
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hzroots, hzpred⟩)
  have hsumP_multi :
      (∑ᶠ z, (MeromorphicOn.divisor P Ω z : ℝ)) =
        ∑ z ∈ S, (Polynomial.rootMultiplicity z A.charpoly : ℝ) := by
    rw [finsum_eq_sum_of_support_subset _ hsuppP]
    apply Finset.sum_congr rfl
    intro z hzS
    have hz_filter : z ∈ A.charpoly.roots.filter pred := Multiset.mem_toFinset.mp hzS
    have hzpred : pred z := (Multiset.mem_filter.mp hz_filter).2
    have hzΩ : z ∈ Ω := (hmemΩ_iff z hzpred.1).mpr hzpred.2
    rw [hdivP_eq z hzΩ]
    simp
  have hcount (z : ℂ) (hzS : z ∈ S) :
      Polynomial.rootMultiplicity z A.charpoly =
        Multiset.count z (A.charpoly.roots.filter pred) := by
    have hz_filter : z ∈ A.charpoly.roots.filter pred := Multiset.mem_toFinset.mp hzS
    have hzpred : pred z := (Multiset.mem_filter.mp hz_filter).2
    rw [Multiset.count_filter, if_pos hzpred, Polynomial.count_roots]
  have hcard_nat : (∑ z ∈ S, Polynomial.rootMultiplicity z A.charpoly) =
      (A.charpoly.roots.filter pred).card := by
    calc
      ∑ z ∈ S, Polynomial.rootMultiplicity z A.charpoly
          = ∑ z ∈ S, Multiset.count z (A.charpoly.roots.filter pred) := by
        apply Finset.sum_congr rfl
        intro z hz
        exact hcount z hz
      _ = (A.charpoly.roots.filter pred).card := by
        apply Multiset.sum_count_eq_card
        intro z hz
        exact Multiset.mem_toFinset.mpr hz
  have hsumP_card :
      (∑ᶠ z, (MeromorphicOn.divisor P Ω z : ℝ)) =
        ((A.charpoly.roots.filter pred).card : ℝ) := by
    rw [hsumP_multi]
    calc
      ∑ z ∈ S, (Polynomial.rootMultiplicity z A.charpoly : ℝ)
          = ((∑ z ∈ S, Polynomial.rootMultiplicity z A.charpoly : ℕ) : ℝ) := by
        push_cast
        rfl
      _ = ((A.charpoly.roots.filter pred).card : ℝ) := by
        rw [hcard_nat]
  have hcard_real : ((A.charpoly.roots.filter pred).card : ℝ) = (k : ℝ) := by
    rw [← hsumP_card, ← hsumR_P, ← hsum, hsumF]
  simpa [pred] using (Nat.cast_injective (R := ℝ) hcard_real)
  /- @proof-region region.target-node.session.45c84bdf8a521e70 end -/

end Statlib.Imported

