import Lean
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Vocabulary
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Base

namespace PaperProofTasks.job_4f45153e_ad9c_406b_b04c_192af0c12dcc

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Statlib.Imported
open scoped BigOperators ComplexOrder

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder

set_option autoImplicit false in
theorem width_density_differences_5e3241fb : ∀ {d : ℕ} (hd : 0 < d)
    (H : WidthMatrix d) (hH : H.IsHermitian),
    (∃ rho : WidthMatrix d, rho ∈ widthDensityStates d ∧
      ∃ sigma : WidthMatrix d, sigma ∈ widthDensityStates d ∧ rho - sigma = H) ↔
    Matrix.trace H = (0 : ℂ) ∧ (∑ i : Fin d, |hH.eigenvalues i|) ≤ (2 : ℝ) := by
  /- @proof-region region.target-node.session.e2554fb816531ae4 begin -/
  classical
  intro d hd H hH
  let V := hH.eigenvectorUnitary
  let U : WidthMatrix d := V
  let diag (f : Fin d → ℝ) : WidthMatrix d := Matrix.diagonal (fun i => (f i : ℂ))
  let C (A : WidthMatrix d) := U * A * star U
  let D (A : WidthMatrix d) := star U * A * U
  have hU : star U * U = 1 := Unitary.coe_star_mul_self V
  have hU' : U * star U = 1 := by
    simpa only [U, Unitary.coe_star] using Unitary.coe_mul_star_self V
  have hC : C (diag hH.eigenvalues) = H := by
    have hs := hH.spectral_theorem.symm
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hD : D H = diag hH.eigenvalues := by
    have hs := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at hs
    exact hs
  have trace_rot (A B X : WidthMatrix d) (hBA : B * A = 1) :
      Matrix.trace (A * X * B) = Matrix.trace X := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hBA, one_mul]
  have sub_rot (A B X Y : WidthMatrix d) :
      A * X * B - A * Y * B = A * (X - Y) * B := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have trace_diag (f : Fin d → ℝ) : Matrix.trace (diag f) = ((∑ i, f i : ℝ) : ℂ) := by
    unfold diag
    rw [Matrix.trace_diagonal]
    exact (map_sum Complex.ofRealHom f Finset.univ).symm
  constructor
  · rintro ⟨rho, ⟨hr, htr⟩, sigma, ⟨hs, hts⟩, heq⟩
    refine ⟨by rw [← heq, Matrix.trace_sub, htr, hts, sub_self], ?_⟩
    have hDr : (D rho).PosSemidef := by
      simpa only [D, Matrix.star_eq_conjTranspose] using hr.conjTranspose_mul_mul_same U
    have hDs : (D sigma).PosSemidef := by
      simpa only [D, Matrix.star_eq_conjTranspose] using hs.conjTranspose_mul_mul_same U
    have hdiff : D rho - D sigma = diag hH.eigenvalues := by
      calc
        D rho - D sigma = D (rho - sigma) := sub_rot (star U) U rho sigma
        _ = D H := congrArg D heq
        _ = _ := hD
    have htrD : Matrix.trace (D rho) = 1 := (trace_rot (star U) U rho hU').trans htr
    have htsD : Matrix.trace (D sigma) = 1 := (trace_rot (star U) U sigma hU').trans hts
    have sum_re (A : WidthMatrix d) : (∑ i, (A i i).re) = (Matrix.trace A).re := by
      simp [Matrix.trace]
    calc
      (∑ i, |hH.eigenvalues i|) ≤ ∑ i, ((D rho i i).re + (D sigma i i).re) := by
        apply Finset.sum_le_sum
        intro i _
        have ha := (Complex.nonneg_iff.mp (hDr.diag_nonneg (i := i))).1
        have hb := (Complex.nonneg_iff.mp (hDs.diag_nonneg (i := i))).1
        have hi := congrArg (fun A : WidthMatrix d => (A i i).re) hdiff
        change (((D rho) i i - (D sigma) i i).re) = ((diag hH.eigenvalues) i i).re at hi
        rw [show (diag hH.eigenvalues) i i = (hH.eigenvalues i : ℂ) from
          Matrix.diagonal_apply_eq _ _] at hi
        simp only [Complex.sub_re, Complex.ofReal_re] at hi
        rw [← hi, abs_le]
        constructor <;> linarith
      _ = 2 := by rw [Finset.sum_add_distrib, sum_re, sum_re, htrD, htsD]; norm_num
  · rintro ⟨ht, habs⟩
    let p (i : Fin d) := max (hH.eigenvalues i) 0
    let n (i : Fin d) := max (-hH.eigenvalues i) 0
    have hsplit (i : Fin d) : p i - n i = hH.eigenvalues i ∧
        p i + n i = |hH.eigenvalues i| := by
      dsimp [p, n]
      rcases le_total 0 (hH.eigenvalues i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (by linarith : -hH.eigenvalues i ≤ 0), abs_of_nonneg hi]
        simp
      · rw [max_eq_right hi, max_eq_left (by linarith : 0 ≤ -hH.eigenvalues i), abs_of_nonpos hi]
        simp
    have hsum0 : (∑ i, hH.eigenvalues i) = 0 := by
      have hc : (((∑ i, hH.eigenvalues i) : ℝ) : ℂ) = 0 :=
        (trace_diag _).symm.trans ((congrArg Matrix.trace hD).symm.trans
          ((trace_rot (star U) U H hU').trans ht))
      simpa using congrArg Complex.re hc
    have hequal : (∑ i, p i) = ∑ i, n i := by
      apply sub_eq_zero.mp
      rw [← Finset.sum_sub_distrib]
      simpa only [hsplit _ |>.1] using hsum0
    have htotal : (∑ i, p i) + (∑ i, n i) ≤ 2 := by
      rw [← Finset.sum_add_distrib]
      simpa only [hsplit _ |>.2] using habs
    have hp1 : (∑ i, p i) ≤ 1 := by linarith
    let c : ℝ := (1 - ∑ i, p i) / d
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr hp1) hdR.le
    have hcsum : (∑ _i : Fin d, c) = 1 - ∑ i, p i := by
      simp [Finset.sum_const, c, nsmul_eq_mul, div_eq_mul_inv, ne_of_gt hdR, mul_comm]
    have density (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i) (hsum : (∑ i, f i) = 1) :
        C (diag f) ∈ widthDensityStates d := by
      refine ⟨?_, ?_⟩
      · have hp : (diag f).PosSemidef := Matrix.PosSemidef.diagonal (by
          intro i
          exact Complex.nonneg_iff.mpr ⟨hf i, by simp⟩)
        simpa only [C, Matrix.star_eq_conjTranspose] using hp.mul_mul_conjTranspose_same U
      · change Matrix.trace (U * diag f * star U) = 1
        rw [trace_rot U (star U) _ hU, trace_diag, hsum]
        norm_num
    let f (i : Fin d) := p i + c
    let g (i : Fin d) := n i + c
    have hf : (∑ i, f i) = 1 := by
      simp only [f, Finset.sum_add_distrib, hcsum]
      ring
    have hg : (∑ i, g i) = 1 := by
      simp only [g, Finset.sum_add_distrib, hcsum, ← hequal]
      ring
    refine ⟨C (diag f), density f (fun i => add_nonneg (le_max_right _ _) hc0) hf,
      C (diag g), density g (fun i => add_nonneg (le_max_right _ _) hc0) hg, ?_⟩
    have hfg : diag f - diag g = diag hH.eigenvalues := by
      unfold diag
      rw [Matrix.diagonal_sub]
      congr 1
      funext i
      change (↑(p i + c) : ℂ) - ↑(n i + c) = ↑(hH.eigenvalues i)
      have hi : p i + c - (n i + c) = hH.eigenvalues i := by linarith [(hsplit i).1]
      exact_mod_cast hi
    calc
      C (diag f) - C (diag g) = C (diag f - diag g) := sub_rot U (star U) _ _
      _ = H := by rw [hfg, hC]
  /- @proof-region region.target-node.session.e2554fb816531ae4 end -/

end Statlib.Imported

