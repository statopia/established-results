import Lean
import ProverJobs.job_paper_7bcf31a902b74a24a90ce3ff5051125f.Vocabulary
import ProverJobs.job_paper_7bcf31a902b74a24a90ce3ff5051125f.Base

namespace PaperProofTasks.job_paper_7bcf31a902b74a24a90ce3ff5051125f

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_7bcf31a902b74a24a90ce3ff5051125f.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_7bcf31a902b74a24a90ce3ff5051125f.Statlib

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_7bcf31a902b74a24a90ce3ff5051125f.Statlib

set_option autoImplicit false in
theorem finite_resolvent_trace_analytic_bound_c46da00d : ∀ (p : ℕ) (hp : 0 < p)
    (C : ℝ) (hC : 0 < C)
    (lam : ℝ) (hlam : 0 < lam)
    (r : ℝ) (hr_pos : 0 < r) (hr_lt : r < lam / 2)
    (Sigma S : Matrix (Fin p) (Fin p) ℝ)
    (hSigma_psd : Sigma.PosSemidef)
    (hS_psd : S.PosSemidef)
    (hSigma_bound : ∀ i : Fin p, hSigma_psd.isHermitian.eigenvalues i ≤ C),
    let U : Set ℂ := {z : ℂ | ‖z - (lam : ℂ)‖ < r}
    let F : ℂ → ℂ := fun z =>
      (p : ℂ)⁻¹ * Matrix.trace
        (Sigma.map (fun x : ℝ => (x : ℂ)) *
          (S.map (fun x : ℝ => (x : ℂ)) +
            z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹)
    (∀ z ∈ U,
      IsUnit (S.map (fun x : ℝ => (x : ℂ)) +
        z • (1 : Matrix (Fin p) (Fin p) ℂ))) ∧
    (∀ z ∈ U, DifferentiableAt ℂ F z) ∧
    (∀ z ∈ U, ‖F z‖ ≤ 2 * C / lam) ∧
    deriv F (lam : ℂ) = -((ridgeSigmaTrace Sigma S lam : ℝ) : ℂ) := by
  /- @proof-region region.target-node.session.44ec12ceeba3e4ea begin -/
  intro p hp C hC lam hlam r hr_pos hr_lt Sigma S hSigma_psd hS_psd hSigma_bound
  have hx_pos : ∀ z : ℂ, ‖z - (lam : ℂ)‖ < r → lam / 2 < z.re := by
    intro z hz
    have hre : |z.re - lam| < r := by
      calc
        |z.re - lam| = |(z - (lam : ℂ)).re| := by simp
        _ ≤ ‖z - (lam : ℂ)‖ := Complex.abs_re_le_norm _
        _ < r := hz
    have hlow : lam - z.re ≤ |z.re - lam| := by
      simpa using neg_le_abs (z.re - lam)
    linarith
  let hSh := hS_psd.isHermitian
  let V : Matrix (Fin p) (Fin p) ℝ :=
    (star hSh.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hVSV : V * S * star V =
      Matrix.diagonal (fun i => hSh.eigenvalues i) := by
    have h := Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary hSh
    simpa [V, Unitary.conjStarAlgAut_apply] using h
  have hVVa : V * star V = 1 := by
    simpa [V] using Matrix.UnitaryGroup.star_mul_self (hSh.eigenvectorUnitary)
  have hVaV : star V * V = 1 := by
    simpa [V] using Matrix.UnitaryGroup.star_mul_self (star hSh.eigenvectorUnitary)
  let Sc : Matrix (Fin p) (Fin p) ℂ := S.map (fun x : ℝ => (x : ℂ))
  let Sic : Matrix (Fin p) (Fin p) ℂ := Sigma.map (fun x : ℝ => (x : ℂ))
  let Vc : Matrix (Fin p) (Fin p) ℂ := V.map (fun x : ℝ => (x : ℂ))
  have hmap_mul : ∀ A Bm : Matrix (Fin p) (Fin p) ℝ,
      (A * Bm).map (fun x : ℝ => (x : ℂ)) =
        A.map (fun x : ℝ => (x : ℂ)) * Bm.map (fun x : ℝ => (x : ℂ)) := by
    intro A Bm
    ext i j
    simp [Matrix.mul_apply]
  have hmap_star : ∀ A : Matrix (Fin p) (Fin p) ℝ,
      star (A.map (fun x : ℝ => (x : ℂ))) =
        (star A).map (fun x : ℝ => (x : ℂ)) := by
    intro A
    ext i j
    simp
  have hVcS : Vc * Sc * star Vc =
      Matrix.diagonal (fun i => (hSh.eigenvalues i : ℂ)) := by
    calc
      Vc * Sc * star Vc =
          ((V * S * star V).map (fun x : ℝ => (x : ℂ))) := by
            dsimp only [Vc, Sc]
            rw [hmap_star, ← hmap_mul, ← hmap_mul]
      _ = (Matrix.diagonal (fun i => hSh.eigenvalues i)).map
              (fun x : ℝ => (x : ℂ)) := by rw [hVSV]
      _ = Matrix.diagonal (fun i => (hSh.eigenvalues i : ℂ)) := by
            ext i j
            by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hVc_star : Vc * star Vc = 1 := by
    calc
      Vc * star Vc = ((V * star V).map (fun x : ℝ => (x : ℂ))) := by
        dsimp only [Vc]
        rw [hmap_star, ← hmap_mul]
      _ = (1 : Matrix (Fin p) (Fin p) ℝ).map (fun x : ℝ => (x : ℂ)) := by rw [hVVa]
      _ = 1 := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hstar_Vc : star Vc * Vc = 1 := by
    calc
      star Vc * Vc = ((star V * V).map (fun x : ℝ => (x : ℂ))) := by
        dsimp only [Vc]
        rw [hmap_star, ← hmap_mul]
      _ = (1 : Matrix (Fin p) (Fin p) ℝ).map (fun x : ℝ => (x : ℂ)) := by rw [hVaV]
      _ = 1 := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hd_nonneg : ∀ i : Fin p, 0 ≤ hSh.eigenvalues i := by
    intro i
    exact hS_psd.eigenvalues_nonneg i
  let Q : ℂ → Fin p → ℂ := fun z i => (hSh.eigenvalues i : ℂ) + z
  have hQ_re_gt : ∀ z : ℂ, lam / 2 < z.re → ∀ i : Fin p, lam / 2 < (Q z i).re := by
    intro z hz i
    dsimp [Q]
    linarith [hd_nonneg i, hz]
  have hQ_norm : ∀ z : ℂ, z ∈ {w : ℂ | ‖w - (lam : ℂ)‖ < r} →
      ∀ i : Fin p, lam / 2 < ‖Q z i‖ := by
    intro z hz i
    have hgt := hQ_re_gt z (hx_pos z hz) i
    have hpos : 0 < (Q z i).re := lt_trans (half_pos hlam) hgt
    calc
      lam / 2 < (Q z i).re := hgt
      _ = |(Q z i).re| := (abs_of_pos hpos).symm
      _ ≤ ‖Q z i‖ := Complex.abs_re_le_norm _
  have hQ_ne : ∀ z : ℂ, z ∈ {w : ℂ | ‖w - (lam : ℂ)‖ < r} →
      ∀ i : Fin p, Q z i ≠ 0 := by
    intro z hz i hzero
    have hn := hQ_norm z hz i
    rw [hzero, norm_zero] at hn
    linarith
  have hdiag_data : ∀ q : Fin p → ℂ, (∀ i : Fin p, q i ≠ 0) →
      (Matrix.diagonal q * Matrix.diagonal (fun i => (q i)⁻¹) = 1) ∧
      ((Matrix.diagonal q)⁻¹ = Matrix.diagonal (fun i => (q i)⁻¹)) ∧
      IsUnit (Matrix.diagonal q) := by
    intro q hq
    have hright : Matrix.diagonal q * Matrix.diagonal (fun i => (q i)⁻¹) = 1 := by
      ext i j
      rw [Matrix.diagonal_mul]
      by_cases hij : i = j
      · subst j
        simp [Matrix.diagonal, hq i]
      · simp [Matrix.diagonal, hij]
    have hinv : (Matrix.diagonal q)⁻¹ = Matrix.diagonal (fun i => (q i)⁻¹) :=
      Matrix.inv_eq_right_inv hright
    refine ⟨hright, hinv, ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => hq i))
  have hVcAz : ∀ z : ℂ,
      Vc * (Sc + z • (1 : Matrix (Fin p) (Fin p) ℂ)) * star Vc =
        Matrix.diagonal (Q z) := by
    intro z
    calc
      Vc * (Sc + z • (1 : Matrix (Fin p) (Fin p) ℂ)) * star Vc
          = Vc * Sc * star Vc + z • (Vc * star Vc) := by
              simp [Matrix.mul_add, Matrix.add_mul, Algebra.mul_smul_comm,
                Algebra.smul_mul_assoc, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hSh.eigenvalues i : ℂ)) + z • 1 := by
              rw [hVcS, hVc_star]
      _ = Matrix.diagonal (Q z) := by
              ext i j
              by_cases hij : i = j <;> simp [Q, Matrix.diagonal, Matrix.one_apply, hij]
  have hVc_unit : IsUnit Vc :=
    ⟨⟨Vc, star Vc, hVc_star, hstar_Vc⟩, rfl⟩
  have hstarVc_unit : IsUnit (star Vc) :=
    ⟨⟨star Vc, Vc, hstar_Vc, hVc_star⟩, rfl⟩
  have hAeq : ∀ z : ℂ,
      Sc + z • (1 : Matrix (Fin p) (Fin p) ℂ) =
        star Vc * Matrix.diagonal (Q z) * Vc := by
    intro z
    calc
      Sc + z • (1 : Matrix (Fin p) (Fin p) ℂ)
          = 1 * (Sc + z • (1 : Matrix (Fin p) (Fin p) ℂ)) * 1 := by simp
      _ = (star Vc * Vc) * (Sc + z • (1 : Matrix (Fin p) (Fin p) ℂ)) *
            (star Vc * Vc) := by rw [hstar_Vc]
      _ = star Vc * (Vc * (Sc + z • (1 : Matrix (Fin p) (Fin p) ℂ)) * star Vc) * Vc := by
            simp only [Matrix.mul_assoc]
      _ = star Vc * Matrix.diagonal (Q z) * Vc := by rw [hVcAz z]
  have h_unit : ∀ z : ℂ, z ∈ {w : ℂ | ‖w - (lam : ℂ)‖ < r} →
      IsUnit (S.map (fun x : ℝ => (x : ℂ)) +
        z • (1 : Matrix (Fin p) (Fin p) ℂ)) := by
    intro z hz
    change IsUnit (Sc + z • (1 : Matrix (Fin p) (Fin p) ℂ))
    have hq := hQ_ne z hz
    have hDunit := (hdiag_data (Q z) hq).2.2
    rw [hAeq z]
    simpa only [Matrix.mul_assoc] using hstarVc_unit.mul (hDunit.mul hVc_unit)
  have hAinv : ∀ z : ℂ, z ∈ {w : ℂ | ‖w - (lam : ℂ)‖ < r} →
      (Sc + z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹ =
        star Vc * Matrix.diagonal (fun i => (Q z i)⁻¹) * Vc := by
    intro z hz
    have hq := hQ_ne z hz
    rcases hdiag_data (Q z) hq with ⟨hDDi, hDinv, -⟩
    refine Matrix.inv_eq_right_inv ?_
    rw [hAeq z]
    calc
      (star Vc * Matrix.diagonal (Q z) * Vc) *
          (star Vc * Matrix.diagonal (fun i => (Q z i)⁻¹) * Vc)
          = star Vc * Matrix.diagonal (Q z) *
              (Vc * star Vc) * Matrix.diagonal (fun i => (Q z i)⁻¹) * Vc := by
                simp [Matrix.mul_assoc]
      _ = star Vc * Matrix.diagonal (Q z) * 1 *
              Matrix.diagonal (fun i => (Q z i)⁻¹) * Vc := by rw [hVc_star]
      _ = star Vc * (Matrix.diagonal (Q z) *
              Matrix.diagonal (fun i => (Q z i)⁻¹)) * Vc := by
                simp [Matrix.mul_assoc]
      _ = star Vc * 1 * Vc := by rw [hDDi]
      _ = 1 := by simp [hstar_Vc]
  let Br : Matrix (Fin p) (Fin p) ℝ := V * Sigma * star V
  let Bc : Matrix (Fin p) (Fin p) ℂ := Vc * Sic * star Vc
  have hBc_eq : Bc = Br.map (fun x : ℝ => (x : ℂ)) := by
    dsimp only [Bc, Br, Vc, Sic]
    rw [hmap_star, ← hmap_mul, ← hmap_mul]
  have hBr_nonneg : ∀ i : Fin p, 0 ≤ Br i i := by
    intro i
    have hnon := hSigma_psd.re_dotProduct_nonneg (fun j : Fin p => V i j)
    simpa [Br, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm] using hnon
  have htrace_Br : Br.trace = Sigma.trace := by
    calc
      Br.trace = (V * (Sigma * star V)).trace := by
        dsimp [Br]
        rw [Matrix.mul_assoc]
      _ = ((Sigma * star V) * V).trace := Matrix.trace_mul_comm V (Sigma * star V)
      _ = (Sigma * (star V * V)).trace := by rw [Matrix.mul_assoc]
      _ = Sigma.trace := by rw [hVaV, Matrix.mul_one]
  have htrace_Sigma_le : Sigma.trace ≤ (p : ℝ) * C := by
    calc
      Sigma.trace = ∑ i, hSigma_psd.isHermitian.eigenvalues i := by
        simpa using hSigma_psd.isHermitian.trace_eq_sum_eigenvalues
      _ ≤ ∑ i : Fin p, C := Finset.sum_le_sum (fun i _ => hSigma_bound i)
      _ = (p : ℝ) * C := by simp
  have hsum_b : ∑ i : Fin p, Br i i ≤ (p : ℝ) * C := by
    calc
      ∑ i : Fin p, Br i i = Br.trace := rfl
      _ = Sigma.trace := htrace_Br
      _ ≤ (p : ℝ) * C := htrace_Sigma_le
  have hF_formula : ∀ z : ℂ, z ∈ {w : ℂ | ‖w - (lam : ℂ)‖ < r} →
      (p : ℂ)⁻¹ * Matrix.trace (Sic * (Sc + z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹) =
        (p : ℂ)⁻¹ * ∑ i : Fin p, (Br i i : ℂ) * (Q z i)⁻¹ := by
    intro z hz
    congr 1
    let Dm : Matrix (Fin p) (Fin p) ℂ := Matrix.diagonal (fun i => (Q z i)⁻¹)
    have htrace : (Sic * (Sc + z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹).trace =
        (Bc * Dm).trace := by
      rw [hAinv z hz]
      calc
        (Sic * (star Vc * Dm * Vc)).trace =
            ((Sic * star Vc * Dm) * Vc).trace := by simp only [Matrix.mul_assoc]
        _ = (Vc * (Sic * star Vc * Dm)).trace :=
              Matrix.trace_mul_comm (Sic * star Vc * Dm) Vc
        _ = ((Vc * Sic * star Vc) * Dm).trace := by simp only [Matrix.mul_assoc]
        _ = (Bc * Dm).trace := by rfl
    calc
      (Sic * (Sc + z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹).trace
          = (Bc * Dm).trace := htrace
      _ = ∑ i : Fin p, Bc i i * (Q z i)⁻¹ := by
            calc
              (Bc * Dm).trace = ∑ i : Fin p, (Bc * Dm) i i := rfl
              _ = ∑ i : Fin p, Bc i i * (Q z i)⁻¹ := by
                    apply Finset.sum_congr rfl
                    intro i _
                    rw [Matrix.mul_diagonal]
      _ = ∑ i : Fin p, (Br i i : ℂ) * (Q z i)⁻¹ := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hBc_eq]
            simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h_unit
  · intro z hz
    change DifferentiableAt ℂ
      (fun w : ℂ => (p : ℂ)⁻¹ * Matrix.trace (Sic * (Sc + w • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹)) z
    let G : ℂ → ℂ := fun w =>
      (p : ℂ)⁻¹ * ∑ i : Fin p, (Br i i : ℂ) * (Q w i)⁻¹
    have hrec : ∀ i : Fin p, DifferentiableAt ℂ (fun w : ℂ => (Q w i)⁻¹) z := by
      intro i
      have hlin : DifferentiableAt ℂ (fun w : ℂ => (hSh.eigenvalues i : ℂ) + w) z :=
        (differentiableAt_const _).add differentiableAt_id
      simpa [Q] using hlin.inv (hQ_ne z hz i)
    have hsum_diff : DifferentiableAt ℂ
        (fun w : ℂ => ∑ i : Fin p, (Br i i : ℂ) * (Q w i)⁻¹) z := by
      have h := DifferentiableAt.sum (u := Finset.univ)
        (A := fun i w => (Br i i : ℂ) * (Q w i)⁻¹)
        (fun i _ => (hrec i).const_mul (Br i i : ℂ))
      have hfun : (∑ i : Fin p, (fun w : ℂ => (Br i i : ℂ) * (Q w i)⁻¹)) =
          (fun w : ℂ => ∑ i : Fin p, (Br i i : ℂ) * (Q w i)⁻¹) := by
        funext w
        simp [Finset.sum_apply]
      simpa only [hfun] using h
    have hGdiff : DifferentiableAt ℂ G z := by
      dsimp only [G]
      exact hsum_diff.const_mul (p : ℂ)⁻¹
    have hUopen : IsOpen {w : ℂ | ‖w - (lam : ℂ)‖ < r} := by
      simpa only [Metric.ball, Set.mem_setOf_eq, dist_eq_norm] using
        (Metric.isOpen_ball (x := (lam : ℂ)) (ε := r))
    have hU_mem : {w : ℂ | ‖w - (lam : ℂ)‖ < r} ∈ 𝓝 z := hUopen.mem_nhds hz
    have hev : (fun w : ℂ =>
        (p : ℂ)⁻¹ * Matrix.trace (Sic * (Sc + w • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹)) =ᶠ[𝓝 z] G := by
      filter_upwards [hU_mem] with w hw
      exact hF_formula w hw
    exact hGdiff.congr_of_eventuallyEq hev
  · intro z hz
    change ‖(p : ℂ)⁻¹ * Matrix.trace (Sic * (Sc + z • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹)‖ ≤
      2 * C / lam
    rw [hF_formula z hz]
    have hqinv_norm : ∀ i : Fin p, ‖(Q z i)⁻¹‖ ≤ 2 / lam := by
      intro i
      have hn := hQ_norm z hz i
      have hpos : 0 < ‖Q z i‖ := lt_trans (half_pos hlam) hn
      calc
        ‖(Q z i)⁻¹‖ = (‖Q z i‖)⁻¹ := norm_inv _
        _ ≤ (lam / 2)⁻¹ := (inv_le_inv₀ hpos (half_pos hlam)).mpr (le_of_lt hn)
        _ = 2 / lam := by field_simp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hpinv : ‖(p : ℂ)⁻¹‖ = (p : ℝ)⁻¹ := by
      rw [norm_inv]
      congr 1
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by exact_mod_cast rfl]
      rw [Complex.norm_real]
      exact abs_of_nonneg (le_of_lt hpR)
    have hterm : ∀ i : Fin p,
        ‖(Br i i : ℂ) * (Q z i)⁻¹‖ ≤ Br i i * (2 / lam) := by
      intro i
      have hb : ‖(Br i i : ℂ)‖ = Br i i := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hBr_nonneg i)]
      rw [norm_mul, hb]
      exact mul_le_mul_of_nonneg_left (hqinv_norm i) (hBr_nonneg i)
    have hsum_le : ∑ i : Fin p, ‖(Br i i : ℂ) * (Q z i)⁻¹‖ ≤
        (p : ℝ) * C * (2 / lam) := by
      calc
        ∑ i : Fin p, ‖(Br i i : ℂ) * (Q z i)⁻¹‖
            ≤ ∑ i : Fin p, Br i i * (2 / lam) := Finset.sum_le_sum (fun i _ => hterm i)
        _ = (∑ i : Fin p, Br i i) * (2 / lam) := by rw [Finset.sum_mul]
        _ ≤ ((p : ℝ) * C) * (2 / lam) := by
              exact mul_le_mul_of_nonneg_right hsum_b (by positivity)
    calc
      ‖(p : ℂ)⁻¹ * ∑ i : Fin p, (Br i i : ℂ) * (Q z i)⁻¹‖
          = ‖(p : ℂ)⁻¹‖ * ‖∑ i : Fin p, (Br i i : ℂ) * (Q z i)⁻¹‖ := norm_mul _ _
      _ ≤ (p : ℝ)⁻¹ * ∑ i : Fin p, ‖(Br i i : ℂ) * (Q z i)⁻¹‖ := by
            rw [hpinv]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (le_of_lt (inv_pos.mpr hpR))
      _ ≤ (p : ℝ)⁻¹ * ((p : ℝ) * C * (2 / lam)) := by
            exact mul_le_mul_of_nonneg_left hsum_le (le_of_lt (inv_pos.mpr hpR))
      _ = 2 * C / lam := by
            field_simp [ne_of_gt hpR]
  · change deriv (fun w : ℂ =>
        (p : ℂ)⁻¹ * Matrix.trace (Sic * (Sc + w • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹))
        (lam : ℂ) = -((ridgeSigmaTrace Sigma S lam : ℝ) : ℂ)
    let G : ℂ → ℂ := fun w =>
      (p : ℂ)⁻¹ * ∑ i : Fin p, (Br i i : ℂ) * (Q w i)⁻¹
    have hlamU : (lam : ℂ) ∈ {w : ℂ | ‖w - (lam : ℂ)‖ < r} := by
      simpa using hr_pos
    have hrec : ∀ i : Fin p, HasDerivAt (fun w : ℂ => (Q w i)⁻¹)
        (-(1 : ℂ) / (Q (lam : ℂ) i) ^ 2) (lam : ℂ) := by
      intro i
      have hlin : HasDerivAt (fun w : ℂ => (hSh.eigenvalues i : ℂ) + w) 1 (lam : ℂ) := by
        simpa using (hasDerivAt_const (lam : ℂ) (hSh.eigenvalues i : ℂ)).add
          (hasDerivAt_id (lam : ℂ))
      simpa [Q] using hlin.inv (hQ_ne (lam : ℂ) hlamU i)
    have hsum_deriv : HasDerivAt
        (fun w : ℂ => ∑ i : Fin p, (Br i i : ℂ) * (Q w i)⁻¹)
        (∑ i : Fin p, (Br i i : ℂ) * (-(1 : ℂ) / (Q (lam : ℂ) i) ^ 2))
        (lam : ℂ) := by
      have h := HasDerivAt.sum (u := Finset.univ)
        (A := fun i w => (Br i i : ℂ) * (Q w i)⁻¹)
        (A' := fun i => (Br i i : ℂ) * (-(1 : ℂ) / (Q (lam : ℂ) i) ^ 2))
        (fun i _ => (hrec i).const_mul (Br i i : ℂ))
      have hfun : (∑ i : Fin p, (fun w : ℂ => (Br i i : ℂ) * (Q w i)⁻¹)) =
          (fun w : ℂ => ∑ i : Fin p, (Br i i : ℂ) * (Q w i)⁻¹) := by
        funext w
        simp [Finset.sum_apply]
      simpa only [hfun] using h
    have hG_deriv := hsum_deriv.const_mul (p : ℂ)⁻¹
    have hUopen : IsOpen {w : ℂ | ‖w - (lam : ℂ)‖ < r} := by
      simpa only [Metric.ball, Set.mem_setOf_eq, dist_eq_norm] using
        (Metric.isOpen_ball (x := (lam : ℂ)) (ε := r))
    have hU_mem : {w : ℂ | ‖w - (lam : ℂ)‖ < r} ∈ 𝓝 (lam : ℂ) :=
      hUopen.mem_nhds hlamU
    have hev : (fun w : ℂ =>
        (p : ℂ)⁻¹ * Matrix.trace (Sic * (Sc + w • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹)) =ᶠ[𝓝 (lam : ℂ)] G := by
      filter_upwards [hU_mem] with w hw
      exact hF_formula w hw
    have hF_deriv : HasDerivAt (fun w : ℂ =>
        (p : ℂ)⁻¹ * Matrix.trace (Sic * (Sc + w • (1 : Matrix (Fin p) (Fin p) ℂ))⁻¹))
        ((p : ℂ)⁻¹ * ∑ i : Fin p, (Br i i : ℂ) * (-(1 : ℂ) / (Q (lam : ℂ) i) ^ 2))
        (lam : ℂ) := hG_deriv.congr_of_eventuallyEq hev
    have hderivF := hF_deriv.deriv
    have hDsum_eq :
        (p : ℂ)⁻¹ * ∑ i : Fin p, (Br i i : ℂ) * (-(1 : ℂ) / (Q (lam : ℂ) i) ^ 2) =
          -((ridgeSigmaTrace Sigma S lam : ℝ) : ℂ) := by
      let qR : Fin p → ℝ := fun i => hSh.eigenvalues i + lam
      have hqR_ne : ∀ i : Fin p, qR i ≠ 0 := by
        intro i
        have hpos : 0 < qR i := by
          dsimp [qR]
          linarith [hd_nonneg i, hlam]
        exact ne_of_gt hpos
      have hV_T : V * (S + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) * star V =
          Matrix.diagonal qR := by
        calc
          V * (S + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) * star V
              = V * S * star V + lam • (V * star V) := by
                  simp [Matrix.mul_add, Matrix.add_mul, Algebra.mul_smul_comm,
                    Algebra.smul_mul_assoc, Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i => hSh.eigenvalues i) + lam • 1 := by
                  rw [hVSV, hVVa]
          _ = Matrix.diagonal qR := by
                  ext i j
                  by_cases hij : i = j <;> simp [qR, Matrix.diagonal, hij]
      let L : Matrix (Fin p) (Fin p) ℝ :=
        Matrix.diagonal (fun i => (qR i)⁻¹)
      have hDRprod : Matrix.diagonal qR * L = 1 := by
        dsimp only [L]
        ext i j
        rw [Matrix.diagonal_mul]
        by_cases hij : i = j
        · subst j
          simp [Matrix.diagonal, hqR_ne i]
        · simp [Matrix.diagonal, hij]
      have hTeq : S + lam • (1 : Matrix (Fin p) (Fin p) ℝ) =
          star V * Matrix.diagonal qR * V := by
        calc
          S + lam • (1 : Matrix (Fin p) (Fin p) ℝ)
              = 1 * (S + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) * 1 := by simp
          _ = (star V * V) * (S + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) *
                (star V * V) := by rw [hVaV]
          _ = star V * (V * (S + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) * star V) * V := by
                simp only [Matrix.mul_assoc]
          _ = star V * Matrix.diagonal qR * V := by rw [hV_T]
      have hTin : (S + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
          star V * L * V := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hTeq]
        calc
          (star V * Matrix.diagonal qR * V) * (star V * L * V)
              = star V * Matrix.diagonal qR * (V * star V) * L * V := by
                    simp [Matrix.mul_assoc]
          _ = star V * Matrix.diagonal qR * 1 * L * V := by rw [hVVa]
          _ = star V * (Matrix.diagonal qR * L) * V := by
                    simp [Matrix.mul_assoc]
          _ = star V * 1 * V := by rw [hDRprod]
          _ = 1 := by simp [hVaV]
      have hLLdiag : L * L =
          Matrix.diagonal (fun i => (qR i)⁻¹ * (qR i)⁻¹) := by
        dsimp only [L]
        ext i j
        rw [Matrix.diagonal_mul]
        by_cases hij : i = j
        · subst j
          simp [Matrix.diagonal]
        · simp [Matrix.diagonal, hij]
      have hridge_eq : ridgeSigmaTrace Sigma S lam =
          (p : ℝ)⁻¹ * ∑ i : Fin p, Br i i * (qR i)⁻¹ * (qR i)⁻¹ := by
        unfold ridgeSigmaTrace
        congr 1
        rw [hTin]
        calc
          (Sigma * (star V * L * V) * (star V * L * V)).trace
              = (Sigma * (star V * (L * L) * V)).trace := by
                  have hRR : (star V * L * V) * (star V * L * V) =
                      star V * (L * L) * V := by
                    calc
                      (star V * L * V) * (star V * L * V)
                          = star V * L * (V * star V) * L * V := by
                                simp [Matrix.mul_assoc]
                      _ = star V * L * 1 * L * V := by rw [hVVa]
                      _ = star V * (L * L) * V := by simp [Matrix.mul_assoc]
                  rw [Matrix.mul_assoc Sigma (star V * L * V) (star V * L * V), hRR]
          _ = (Br * (L * L)).trace := by
                  calc
                    (Sigma * (star V * (L * L) * V)).trace
                        = ((Sigma * star V * (L * L)) * V).trace := by
                              simp only [Matrix.mul_assoc]
                    _ = (V * (Sigma * star V * (L * L))).trace :=
                          Matrix.trace_mul_comm (Sigma * star V * (L * L)) V
                    _ = ((V * Sigma * star V) * (L * L)).trace := by
                              simp only [Matrix.mul_assoc]
                    _ = (Br * (L * L)).trace := by rfl
          _ = ∑ i : Fin p, Br i i * (qR i)⁻¹ * (qR i)⁻¹ := by
                  rw [hLLdiag]
                  calc
                    (Br * Matrix.diagonal (fun i => (qR i)⁻¹ * (qR i)⁻¹)).trace
                        = ∑ i : Fin p,
                            (Br * Matrix.diagonal (fun j => (qR j)⁻¹ * (qR j)⁻¹)) i i := rfl
                    _ = ∑ i : Fin p, Br i i * ((qR i)⁻¹ * (qR i)⁻¹) := by
                          apply Finset.sum_congr rfl
                          intro i _
                          rw [Matrix.mul_diagonal]
                    _ = ∑ i : Fin p, Br i i * (qR i)⁻¹ * (qR i)⁻¹ := by
                          apply Finset.sum_congr rfl
                          intro i _
                          ring
      have hQ_lam : ∀ i : Fin p, Q (lam : ℂ) i = ((qR i : ℝ) : ℂ) := by
        intro i
        simp [Q, qR]
      have hterm : ∀ i : Fin p,
          (Br i i : ℂ) * (-(1 : ℂ) / (Q (lam : ℂ) i) ^ 2) =
            -((Br i i * (qR i)⁻¹ * (qR i)⁻¹ : ℝ) : ℂ) := by
        intro i
        rw [hQ_lam i]
        push_cast
        rw [div_eq_mul_inv, ← inv_pow]
        ring
      have hsum_eq : ∑ i : Fin p, (Br i i : ℂ) * (-(1 : ℂ) / (Q (lam : ℂ) i) ^ 2) =
          -(((∑ i : Fin p, Br i i * (qR i)⁻¹ * (qR i)⁻¹ : ℝ)) : ℂ) := by
        calc
          ∑ i : Fin p, (Br i i : ℂ) * (-(1 : ℂ) / (Q (lam : ℂ) i) ^ 2)
              = ∑ i : Fin p, -((Br i i * (qR i)⁻¹ * (qR i)⁻¹ : ℝ) : ℂ) := by
                    apply Finset.sum_congr rfl
                    intro i _
                    exact hterm i
          _ = -∑ i : Fin p, ((Br i i * (qR i)⁻¹ * (qR i)⁻¹ : ℝ) : ℂ) := by
                    rw [Finset.sum_neg_distrib]
          _ = -(((∑ i : Fin p, Br i i * (qR i)⁻¹ * (qR i)⁻¹ : ℝ)) : ℂ) := by
                    rw [Complex.ofReal_sum]
      calc
        (p : ℂ)⁻¹ * ∑ i : Fin p, (Br i i : ℂ) * (-(1 : ℂ) / (Q (lam : ℂ) i) ^ 2)
            = (p : ℂ)⁻¹ *
                -(((∑ i : Fin p, Br i i * (qR i)⁻¹ * (qR i)⁻¹ : ℝ)) : ℂ) := by rw [hsum_eq]
        _ = -((ridgeSigmaTrace Sigma S lam : ℝ) : ℂ) := by
                rw [hridge_eq]
                push_cast
                ring
    rw [hderivF, hDsum_eq]
  /- @proof-region region.target-node.session.44ec12ceeba3e4ea end -/

end Statlib.Imported
-- Main formalization revision c955f80795fc0524d44c0691

