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
theorem hermitian_resolvent_circle_fluctuation_lipschitz_f4858c48 : ∀ (n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hEig : ∀ lam : ℝ,
      (A - (lam : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 →
        (-3 : ℝ) < lam ∧ lam < 3)
    (v w : Fin n → ℂ)
    (hv : ∑ i : Fin n, ‖v i‖ ^ 2 = (1 : ℝ))
    (hw : ∑ i : Fin n, ‖w i‖ ^ 2 = (1 : ℝ))
    (z z' : ℂ) (hz : ‖z‖ = 6) (hz' : ‖z'‖ = 6),
    IsUnit (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
    IsUnit (A - z' • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
    ‖(conjInner w (((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v)
        - ((n : ℂ)⁻¹ * Matrix.trace ((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)) *
            conjInner w v)
      - (conjInner w (((A - z' • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v)
        - ((n : ℂ)⁻¹ * Matrix.trace ((A - z' • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)) *
            conjInner w v)‖
      ≤ (2 / 9 : ℝ) * ‖z - z'‖ := by
  /- @proof-region region.target-node.session.7d37107a176c3597 begin -/
  intro n hn A hA hEig v w hv hw z z' hz hz'
  let U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU : U * star U = 1 := by
    simpa [U] using (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2)
  have hstarU : star U * U = 1 := by
    exact mul_eq_one_comm.mp hU
  have hA_diag : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hscalar (ζ : ℂ) :
      U * (ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) * star U = ζ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  have hB_eq (ζ : ℂ) :
      A - ζ • (1 : Matrix (Fin n) (Fin n) ℂ) =
        U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) - ζ) * star U := by
    calc
      A - ζ • (1 : Matrix (Fin n) (Fin n) ℂ)
          = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U
              - ζ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
                exact congrArg (fun X => X - ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) hA_diag
      _ = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U
              - U * (ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) * star U := by
                rw [hscalar]
      _ = U * (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
              - ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) * star U := by
                simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ) - ζ) * star U := by
                congr 2
                ext i j
                by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hlam_mem (i : Fin n) : (-3 : ℝ) < hA.eigenvalues i ∧ hA.eigenvalues i < 3 := by
    apply hEig (hA.eigenvalues i)
    rw [hB_eq]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hzero : (fun j : Fin n => (hA.eigenvalues j : ℂ) - (hA.eigenvalues i : ℂ)) i = 0 := by
      simp
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    simp
  let d : ℂ → Fin n → ℂ := fun ζ i => (hA.eigenvalues i : ℂ) - ζ
  have hlam_norm (i : Fin n) : ‖(hA.eigenvalues i : ℂ)‖ < 3 := by
    rw [Complex.norm_real]
    exact abs_lt.mpr (hlam_mem i)
  have hcurve (ζ : ℂ) (hζ : ‖ζ‖ = 6) :
      (∀ i, d ζ i ≠ 0) ∧
      IsUnit (A - ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      (A - ζ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
        U * Matrix.diagonal (fun i => (d ζ i)⁻¹) * star U := by
    have hd_gt (i : Fin n) : 3 < ‖d ζ i‖ := by
      have hrev := norm_sub_norm_le ζ ((hA.eigenvalues i : ℂ))
      have hswap : ‖ζ - (hA.eigenvalues i : ℂ)‖ = ‖d ζ i‖ := by
        dsimp [d]
        exact norm_sub_rev ζ ((hA.eigenvalues i : ℂ))
      rw [hswap] at hrev
      nlinarith [hrev, hζ, hlam_norm i]
    have hd_ne : ∀ i, d ζ i ≠ 0 := by
      intro i h0
      have hzero : ‖d ζ i‖ = 0 := by rw [h0, norm_zero]
      linarith [hd_gt i]
    let C : Matrix (Fin n) (Fin n) ℂ :=
      U * Matrix.diagonal (fun i => (d ζ i)⁻¹) * star U
    have hDiag : Matrix.diagonal (d ζ) * Matrix.diagonal (fun i => (d ζ i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin n => d ζ i * (d ζ i)⁻¹) = fun _ => (1 : ℂ) := by
        funext i
        exact mul_inv_cancel₀ (hd_ne i)
      rw [h1, Matrix.diagonal_one]
    have hBC : (A - ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) * C = 1 := by
      calc
        (A - ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) * C
            = (U * Matrix.diagonal (d ζ) * star U) * C := by
                exact congrArg (fun X => X * C) (hB_eq ζ)
        _ = (U * Matrix.diagonal (d ζ) * star U) *
              (U * Matrix.diagonal (fun i => (d ζ i)⁻¹) * star U) := by
                rfl
        _ = U * Matrix.diagonal (d ζ) * (star U * U) *
              Matrix.diagonal (fun i => (d ζ i)⁻¹) * star U := by
                noncomm_ring
        _ = 1 := by
                rw [hstarU]
                simp only [Matrix.mul_one]
                rw [Matrix.mul_assoc U (Matrix.diagonal (d ζ))
                  (Matrix.diagonal (fun i => (d ζ i)⁻¹)), hDiag]
                simp [hU]
    exact ⟨hd_ne, isUnit_iff_exists_inv.mpr ⟨C, hBC⟩, Matrix.inv_eq_right_inv hBC⟩
  have hInnerU (x y : Fin n → ℂ) :
      conjInner (U.mulVec x) (U.mulVec y) = conjInner x y := by
    have hdot : star (U.mulVec x) ⬝ᵥ (U.mulVec y) = conjInner x y := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.star_eq_conjTranspose U, hstarU]
      simp [conjInner]
      rfl
    exact hdot
  have hself (x : Fin n → ℂ) :
      conjInner x x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [conjInner]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    change (starRingEnd ℂ) (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : ℂ)
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  let u : Fin n → ℂ := (star U).mulVec v
  let t : Fin n → ℂ := (star U).mulVec w
  have hUu : U.mulVec u = v := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, hU]
    simp
  have hUt : U.mulVec t = w := by
    dsimp [t]
    rw [Matrix.mulVec_mulVec, hU]
    simp
  have hu_sum : ∑ i, ‖u i‖ ^ 2 = (1 : ℝ) := by
    have hvu : conjInner v v = conjInner u u := by
      rw [← hUu, hInnerU u u]
    have hcu : conjInner u u = (1 : ℂ) := by
      rw [← hvu, hself v, hv]
      norm_num
    apply Complex.ofReal_injective
    rw [← hself u, hcu]
    norm_num
  have ht_sum : ∑ i, ‖t i‖ ^ 2 = (1 : ℝ) := by
    have hwt : conjInner w w = conjInner t t := by
      rw [← hUt, hInnerU t t]
    have hct : conjInner t t = (1 : ℂ) := by
      rw [← hwt, hself w, hw]
      norm_num
    apply Complex.ofReal_injective
    rw [← hself t, hct]
    norm_num
  have hcs_le_one (x y : Fin n → ℂ)
      (hx : ∑ i, ‖x i‖ ^ 2 = 1) (hy : ∑ i, ‖y i‖ ^ 2 = 1) :
      ∑ i, ‖x i‖ * ‖y i‖ ≤ 1 := by
    let S : ℝ := ∑ i, ‖x i‖ * ‖y i‖
    have hcs : S ^ 2 ≤ 1 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun i => ‖x i‖) (fun i => ‖y i‖)
      simpa [S, hx, hy] using h
    have hS0 : 0 ≤ S := by
      dsimp [S]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [hcs, hS0, sq_nonneg (S - 1)]
  have hsum_vw : ∑ i, ‖w i‖ * ‖v i‖ ≤ 1 := hcs_le_one w v hw hv
  have hsum_ut : ∑ i, ‖t i‖ * ‖u i‖ ≤ 1 := hcs_le_one t u ht_sum hu_sum
  have hconj_vw_le : ‖conjInner w v‖ ≤ 1 := by
    calc
      ‖conjInner w v‖ = ‖∑ i, star (w i) * v i‖ := rfl
      _ ≤ ∑ i, ‖star (w i) * v i‖ := by
            simpa using norm_sum_le (Finset.univ : Finset (Fin n))
              (fun i => star (w i) * v i)
      _ = ∑ i, ‖w i‖ * ‖v i‖ := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [norm_mul, norm_star]
      _ ≤ 1 := hsum_vw
  let g : ℂ → Fin n → ℂ := fun ζ i => (d ζ i)⁻¹
  have hdiag_mulVec (a x : Fin n → ℂ) :
      (Matrix.diagonal a).mulVec x = fun i => a i * x i := by
    ext i
    simp [dotProduct, Matrix.mulVec, Matrix.diagonal]
  have hG_mulVec (ζ : ℂ) (hζ : ‖ζ‖ = 6) (x : Fin n → ℂ) :
      (((A - ζ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec x) =
        U.mulVec ((Matrix.diagonal (g ζ)).mulVec ((star U).mulVec x)) := by
    rw [(hcurve ζ hζ).2.2]
    rw [← Matrix.mulVec_mulVec x (U * Matrix.diagonal (g ζ)) (star U)]
    rw [← Matrix.mulVec_mulVec ((star U).mulVec x) U (Matrix.diagonal (g ζ))]
  have hG_inner (ζ : ℂ) (hζ : ‖ζ‖ = 6) :
      conjInner w (((A - ζ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v) =
        ∑ i, star (t i) * (g ζ i * u i) := by
    rw [← hUt, hG_mulVec ζ hζ v]
    change conjInner (U.mulVec t)
      (U.mulVec ((Matrix.diagonal (g ζ)).mulVec u)) = _
    rw [hInnerU t ((Matrix.diagonal (g ζ)).mulVec u)]
    simp [conjInner, hdiag_mulVec]
  have htrace (ζ : ℂ) (hζ : ‖ζ‖ = 6) :
      (((A - ζ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).trace = ∑ i, g ζ i := by
    rw [(hcurve ζ hζ).2.2]
    calc
      (U * Matrix.diagonal (g ζ) * star U).trace
          = (star U * U * Matrix.diagonal (g ζ)).trace :=
              Matrix.trace_mul_cycle U (Matrix.diagonal (g ζ)) (star U)
      _ = ∑ i, g ζ i := by
            rw [hstarU]
            simp [Matrix.trace_diagonal]
  have hd_gt2 (ζ : ℂ) (hζ : ‖ζ‖ = 6) (i : Fin n) : 3 < ‖d ζ i‖ := by
    have hrev := norm_sub_norm_le ζ ((hA.eigenvalues i : ℂ))
    have hswap : ‖ζ - (hA.eigenvalues i : ℂ)‖ = ‖d ζ i‖ := by
      dsimp [d]
      exact norm_sub_rev ζ ((hA.eigenvalues i : ℂ))
    rw [hswap] at hrev
    nlinarith [hrev, hζ, hlam_norm i]
  have hg_norm_le (ζ : ℂ) (hζ : ‖ζ‖ = 6) (i : Fin n) : ‖g ζ i‖ ≤ (1 / 3 : ℝ) := by
    have hgt := hd_gt2 ζ hζ i
    have hpos : 0 < ‖d ζ i‖ := by linarith
    change ‖(d ζ i)⁻¹‖ ≤ (1 / 3 : ℝ)
    rw [norm_inv]
    have hinvpos : 0 < ‖d ζ i‖⁻¹ := inv_pos.mpr hpos
    have hmul : 3 * ‖d ζ i‖⁻¹ < 1 := by
      calc
        3 * ‖d ζ i‖⁻¹ < ‖d ζ i‖ * ‖d ζ i‖⁻¹ :=
            mul_lt_mul_of_pos_right hgt hinvpos
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
    nlinarith
  have hg_diff (i : Fin n) : ‖g z i - g z' i‖ ≤ ‖z - z'‖ / 9 := by
    have hdzne : d z i ≠ 0 := (hcurve z hz).1 i
    have hdz'ne : d z' i ≠ 0 := (hcurve z' hz').1 i
    have hident : g z i - g z' i =
        (z - z') * ((d z i)⁻¹ * (d z' i)⁻¹) := by
      dsimp [g]
      field_simp [hdzne, hdz'ne]
      ring
    rw [hident, norm_mul, norm_mul]
    have hbz := hg_norm_le z hz i
    have hbz' := hg_norm_le z' hz' i
    have hprod : ‖(d z i)⁻¹‖ * ‖(d z' i)⁻¹‖ ≤ (1 / 3) * (1 / 3) := by
      exact mul_le_mul hbz hbz' (norm_nonneg _) (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hprod (norm_nonneg (z - z'))
    nlinarith [hm]
  have hB_eqdiff :
      conjInner w ((((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v))
        - conjInner w ((((A - z' • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v))
      = ∑ i, star (t i) * ((g z i - g z' i) * u i) := by
    rw [hG_inner z hz, hG_inner z' hz', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have hB_bound :
      ‖conjInner w ((((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v))
        - conjInner w ((((A - z' • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v))‖
        ≤ ‖z - z'‖ / 9 := by
    rw [hB_eqdiff]
    calc
      ‖∑ i, star (t i) * ((g z i - g z' i) * u i)‖
          ≤ ∑ i, ‖star (t i) * ((g z i - g z' i) * u i)‖ := by
              simpa using norm_sum_le (Finset.univ : Finset (Fin n))
                (fun i => star (t i) * ((g z i - g z' i) * u i))
      _ = ∑ i, (‖t i‖ * ‖g z i - g z' i‖) * ‖u i‖ := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [norm_mul, norm_mul, norm_star]
              ring
      _ ≤ ∑ i, (‖t i‖ * (‖z - z'‖ / 9)) * ‖u i‖ := by
              refine Finset.sum_le_sum ?_
              intro i _
              have h1 := mul_le_mul_of_nonneg_left (hg_diff i) (norm_nonneg (t i))
              exact mul_le_mul_of_nonneg_right h1 (norm_nonneg (u i))
      _ = (‖z - z'‖ / 9) * ∑ i, ‖t i‖ * ‖u i‖ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro i _
              ring
      _ ≤ (‖z - z'‖ / 9) * 1 := by
              exact mul_le_mul_of_nonneg_left hsum_ut (by positivity)
      _ = ‖z - z'‖ / 9 := by ring
  have hnorm_nat : ‖(n : ℂ)‖ = (n : ℝ) := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  have hnpos : (0 : ℝ) < n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnorm_inv_n : ‖(n : ℂ)⁻¹‖ = (n : ℝ)⁻¹ := by
    rw [norm_inv, hnorm_nat]
  have hsum_gdiff :
      ‖∑ i, (g z i - g z' i)‖ ≤ (n : ℝ) * (‖z - z'‖ / 9) := by
    calc
      ‖∑ i, (g z i - g z' i)‖ ≤ ∑ i, ‖g z i - g z' i‖ := by
            simpa using norm_sum_le (Finset.univ : Finset (Fin n))
              (fun i => g z i - g z' i)
      _ ≤ ∑ i, (‖z - z'‖ / 9) := by
            exact Finset.sum_le_sum (fun i _ => hg_diff i)
      _ = (n : ℝ) * (‖z - z'‖ / 9) := by simp
  have htrace_bound :
      ‖((n : ℂ)⁻¹ * (((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).trace)
        - ((n : ℂ)⁻¹ * (((A - z' • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).trace)‖
        ≤ ‖z - z'‖ / 9 := by
    rw [htrace z hz, htrace z' hz']
    have hfactor :
        (n : ℂ)⁻¹ * (∑ i, g z i) - (n : ℂ)⁻¹ * (∑ i, g z' i)
          = (n : ℂ)⁻¹ * (∑ i, (g z i - g z' i)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hfactor, norm_mul, hnorm_inv_n]
    calc
      (n : ℝ)⁻¹ * ‖∑ i, (g z i - g z' i)‖
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (‖z - z'‖ / 9)) := by
              exact mul_le_mul_of_nonneg_left hsum_gdiff
                (inv_nonneg.mpr (le_of_lt hnpos))
      _ = ‖z - z'‖ / 9 := by
              field_simp [ne_of_gt hnpos]
  have hfinal_bound :
      ‖(conjInner w ((((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v))
          - ((n : ℂ)⁻¹ * (((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).trace) *
              conjInner w v)
        - (conjInner w ((((A - z' • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v))
          - ((n : ℂ)⁻¹ * (((A - z' • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).trace) *
              conjInner w v)‖
        ≤ (2 / 9 : ℝ) * ‖z - z'‖ := by
    let Bz : ℂ := conjInner w ((((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v))
    let Bz' : ℂ := conjInner w ((((A - z' • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v))
    let Tz : ℂ := (n : ℂ)⁻¹ * (((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).trace
    let Tz' : ℂ := (n : ℂ)⁻¹ * (((A - z' • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).trace
    let c : ℂ := conjInner w v
    have hE : (Bz - Tz * c) - (Bz' - Tz' * c) = (Bz - Bz') - (Tz - Tz') * c := by
      ring
    rw [show (conjInner w ((((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v))
          - ((n : ℂ)⁻¹ * (((A - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).trace) *
              conjInner w v)
        - (conjInner w ((((A - z' • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹).mulVec v))
          - ((n : ℂ)⁻¹ * (((A - z' • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).trace) *
              conjInner w v) = (Bz - Bz') - (Tz - Tz') * c from hE]
    calc
      ‖(Bz - Bz') - (Tz - Tz') * c‖
          ≤ ‖Bz - Bz'‖ + ‖(Tz - Tz') * c‖ := norm_sub_le _ _
      _ = ‖Bz - Bz'‖ + ‖Tz - Tz'‖ * ‖c‖ := by rw [norm_mul]
      _ ≤ ‖z - z'‖ / 9 + (‖z - z'‖ / 9) * 1 := by
            refine add_le_add hB_bound ?_
            exact mul_le_mul htrace_bound hconj_vw_le (norm_nonneg _) (by positivity)
      _ = (2 / 9 : ℝ) * ‖z - z'‖ := by ring
  exact ⟨(hcurve z hz).2.1, (hcurve z' hz').2.1, hfinal_bound⟩
  /- @proof-region region.target-node.session.7d37107a176c3597 end -/

end Statlib.Imported

