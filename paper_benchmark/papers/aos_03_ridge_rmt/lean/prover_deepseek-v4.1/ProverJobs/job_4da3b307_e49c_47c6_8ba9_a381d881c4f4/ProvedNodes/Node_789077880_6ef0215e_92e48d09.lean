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
theorem moving_resolvent_trace_limit_6ef0215e : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℕ → ℕ) (h_p_pos : ∀ k, 0 < p k)
    (t0 C : ℝ) (h_t0_pos : 0 < t0) (h_C : 0 < C)
    (kappa0 : ℝ)
    (lam : ℕ → ℝ) (h_lam_pos : ∀ k, 0 < lam k)
    (h_lam_tendsto : Tendsto lam atTop (𝓝 t0))
    (S : (k : ℕ) → Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (hS_meas : ∀ k i j, Measurable (fun ω => S k ω i j))
    (hS_psd : ∀ k ω, (S k ω).PosSemidef)
    (Sigma : (k : ℕ) → Ω → Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (hSigma_meas : ∀ k i j, Measurable (fun ω => Sigma k ω i j))
    (hSigma_psd : ∀ k ω, (Sigma k ω).PosSemidef)
    (hSigma_bound : ∀ k ω (i : Fin (p k)),
      (hSigma_psd k ω).isHermitian.eigenvalues i ≤ C)
    (h_conv :
      ∀ᵐ ω ∂μ, Tendsto
        (fun k : ℕ =>
          (1 / (p k : ℝ)) * Matrix.trace
            (Sigma k ω *
              (S k ω + t0 • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹))
        atTop (𝓝 kappa0)),
    ∀ᵐ ω ∂μ, Tendsto
      (fun k : ℕ =>
        (1 / (p k : ℝ)) * Matrix.trace
          (Sigma k ω *
            (S k ω + lam k • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹))
      atTop (𝓝 kappa0) := by
  /- @proof-region region.target-node.session.ecb16a4073754793 begin -/
  intro Ω _ μ _ p h_p_pos t0 C h_t0_pos h_C kappa0 lam h_lam_pos h_lam_tendsto
    S hS_meas hS_psd Sigma hSigma_meas hSigma_psd hSigma_bound h_conv
  have h_bound : ∀ (k : ℕ) (ω : Ω) (t s : ℝ), 0 < t → 0 < s →
      |(1 / (p k : ℝ)) * Matrix.trace
            (Sigma k ω *
              (S k ω + t • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹) -
        (1 / (p k : ℝ)) * Matrix.trace
            (Sigma k ω *
              (S k ω + s • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹)| ≤
        C * |t - s| / (t * s) := by
    intro k ω t s ht hs
    have h_nonempty : Nonempty (Fin (p k)) := ⟨⟨0, h_p_pos k⟩⟩
    let U := (hS_psd k ω).isHermitian.eigenvectorUnitary
    have hU1 : star (U : Matrix (Fin (p k)) (Fin (p k)) ℝ) * U = 1 :=
      Matrix.UnitaryGroup.star_mul_self U
    have hU2 : (U : Matrix (Fin (p k)) (Fin (p k)) ℝ) * star U = 1 :=
      (Matrix.mul_eq_one_comm_of_card_eq (Fin (p k)) (Fin (p k)) ℝ rfl).mp hU1
    have hSspec : S k ω =
        U * Matrix.diagonal (fun i => (hS_psd k ω).isHermitian.eigenvalues i) * star U := by
      simpa [U, Function.comp_def, Unitary.conjStarAlgAut_apply] using
        (hS_psd k ω).isHermitian.spectral_theorem
    let B : Matrix (Fin (p k)) (Fin (p k)) ℝ := star U * Sigma k ω * U
    have hBpsd : B.PosSemidef := by
      simpa [B, Matrix.star_eq_conjTranspose] using
        (hSigma_psd k ω).conjTranspose_mul_mul_same (U : Matrix (Fin (p k)) (Fin (p k)) ℝ)
    let H := (hSigma_psd k ω).isHermitian
    let V := H.eigenvectorUnitary
    have hCIminusSigma :
        (C • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) - Sigma k ω).PosSemidef := by
      let φ := (Unitary.conjStarAlgAut ℝ (Matrix (Fin (p k)) (Fin (p k)) ℝ)) V
      have hdiag : (Matrix.diagonal fun i => C - H.eigenvalues i).PosSemidef :=
        Matrix.PosSemidef.diagonal fun i => sub_nonneg.mpr (hSigma_bound k ω i)
      have hSigma_spec :
          Sigma k ω = φ (Matrix.diagonal fun i => H.eigenvalues i) := by
        simpa [H, V, φ, Function.comp_def, Unitary.conjStarAlgAut_apply] using
          H.spectral_theorem
      have hdiag_eq :
          Matrix.diagonal (fun i => C - H.eigenvalues i) =
            C • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) -
              Matrix.diagonal (fun i => H.eigenvalues i) := by
        rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      have hφC : φ (C • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)) =
          C • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) := by
        simp [φ, map_smul, Unitary.conjStarAlgAut_apply]
      have heqV :
          (V : Matrix (Fin (p k)) (Fin (p k)) ℝ) *
              Matrix.diagonal (fun i => C - H.eigenvalues i) * star V =
            C • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) - Sigma k ω := by
        change φ (Matrix.diagonal (fun i => C - H.eigenvalues i)) = _
        rw [hdiag_eq, map_sub, hφC, ← hSigma_spec]
      have hconj := hdiag.conjTranspose_mul_mul_same
        (star V : Matrix (Fin (p k)) (Fin (p k)) ℝ)
      have hconjV :
          ((V : Matrix (Fin (p k)) (Fin (p k)) ℝ) *
              Matrix.diagonal (fun i => C - H.eigenvalues i) * star V).PosSemidef := by
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using hconj
      rw [heqV] at hconjV
      exact hconjV
    have hU1T :
        (U : Matrix (Fin (p k)) (Fin (p k)) ℝ).transpose * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using hU1
    have hCminusB : (C • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) - B).PosSemidef := by
      have hconj := hCIminusSigma.conjTranspose_mul_mul_same
        (U : Matrix (Fin (p k)) (Fin (p k)) ℝ)
      have heqU :
          (U : Matrix (Fin (p k)) (Fin (p k)) ℝ).transpose *
              (C • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) - Sigma k ω) * U =
            C • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) - B := by
        simp [B, Matrix.star_eq_conjTranspose, mul_add, add_mul, sub_eq_add_neg,
          Matrix.mul_assoc, hU1T]
      have hconjT :
          ((U : Matrix (Fin (p k)) (Fin (p k)) ℝ).transpose *
              (C • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) - Sigma k ω) * U).PosSemidef := by
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using hconj
      rw [heqU] at hconjT
      exact hconjT
    let eigS : Fin (p k) → ℝ := fun i => (hS_psd k ω).isHermitian.eigenvalues i
    have hSspec' : S k ω =
        U * Matrix.diagonal eigS * star U := by
      simpa [eigS] using hSspec
    have h_trace_formula : ∀ r : ℝ, 0 < r →
        (Sigma k ω * (S k ω + r • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹).trace =
          ∑ i, B i i * (eigS i + r)⁻¹ := by
      intro r hr
      let Dr : Matrix (Fin (p k)) (Fin (p k)) ℝ :=
        Matrix.diagonal (fun i => eigS i + r)
      let Dinv : Matrix (Fin (p k)) (Fin (p k)) ℝ :=
        Matrix.diagonal (fun i => (eigS i + r)⁻¹)
      have heig_nonneg : ∀ i, 0 ≤ eigS i := fun i =>
        Matrix.PosSemidef.eigenvalues_nonneg (hS_psd k ω) i
      have hne : ∀ i, eigS i + r ≠ 0 := fun i => by
        have := heig_nonneg i
        linarith
      have hDprod : Dr * Dinv = 1 := by
        ext i j
        change (Matrix.diagonal (fun l => eigS l + r) *
          Matrix.diagonal (fun l => (eigS l + r)⁻¹)) i j =
            (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) i j
        rw [Matrix.mul_diagonal]
        by_cases hij : i = j
        · subst hij
          simp [Matrix.diagonal, hne]
        · simp [Matrix.diagonal, hij, Matrix.one_apply]
      have hDinv_eq : Dr⁻¹ = Dinv := Matrix.inv_eq_right_inv hDprod
      have hMfac : S k ω + r • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) =
          U * Dr * star U := by
        have hdiag : Dr = Matrix.diagonal eigS + r • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) := by
          rw [Matrix.smul_one_eq_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [Dr, Matrix.diagonal]
          · simp [Dr, Matrix.diagonal, hij]
        rw [hdiag, hSspec']
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hU2]
      have hMright :
          (S k ω + r • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)) *
              (U * Dinv * star U) = 1 := by
        let Um : Matrix (Fin (p k)) (Fin (p k)) ℝ := U
        have hmid : star Um * (Um * Dinv * star Um) = Dinv * star Um := by
          calc
            star Um * (Um * Dinv * star Um)
                = (star Um * Um) * (Dinv * star Um) := by
                    simp only [Matrix.mul_assoc]
            _ = Dinv * star Um := by rw [show star Um * Um = 1 from hU1]; simp
        rw [hMfac]
        calc
          (Um * Dr * star Um) * (Um * Dinv * star Um)
              = (Um * Dr) * (star Um * (Um * Dinv * star Um)) := by
                  rw [← Matrix.mul_assoc (Um * Dr) (star Um) (Um * Dinv * star Um)]
          _ = (Um * Dr) * (Dinv * star Um) := by rw [hmid]
          _ = Um * (Dr * Dinv) * star Um := by simp [Matrix.mul_assoc]
          _ = Um * star Um := by rw [hDprod]; simp
          _ = 1 := by simpa [Um] using hU2
      have hMinv :
          (S k ω + r • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹ =
            U * Dinv * star U :=
        Matrix.inv_eq_right_inv hMright
      calc
        (Sigma k ω * (S k ω + r • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹).trace
            = (Sigma k ω * (U * Dinv * star U)).trace := by rw [hMinv]
        _ = ((Sigma k ω * U) * (Dinv * star U)).trace := by simp [Matrix.mul_assoc]
        _ = ((Dinv * star U) * (Sigma k ω * U)).trace := Matrix.trace_mul_comm _ _
        _ = (Dinv * B).trace := by simp [B, Matrix.mul_assoc]
        _ = ∑ i, (eigS i + r)⁻¹ * B i i := by
          simp [Matrix.trace, Dinv, Matrix.diagonal_mul]
        _ = ∑ i, B i i * (eigS i + r)⁻¹ := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    have hb0 : ∀ i, 0 ≤ B i i := fun i => hBpsd.diag_nonneg
    have hbC : ∀ i, B i i ≤ C := by
      intro i
      have h := hCminusB.diag_nonneg (i := i)
      have h' : 0 ≤ C - B i i := by simpa using h
      linarith
    have heig0 : ∀ i, 0 ≤ eigS i := fun i =>
      Matrix.PosSemidef.eigenvalues_nonneg (hS_psd k ω) i
    have hterm : ∀ i : Fin (p k),
        |B i i * (eigS i + t)⁻¹ - B i i * (eigS i + s)⁻¹| ≤
          C * |t - s| / (t * s) := by
      intro i
      let x := eigS i
      let b := B i i
      have hx0 : 0 ≤ x := heig0 i
      have hb0i : 0 ≤ b := hb0 i
      have hbiC : b ≤ C := hbC i
      have hdt : 0 < x + t := by linarith
      have hds : 0 < x + s := by linarith
      have hprod : 0 < (x + t) * (x + s) := mul_pos hdt hds
      have hts : 0 < t * s := mul_pos ht hs
      have hident : b * (x + t)⁻¹ - b * (x + s)⁻¹ =
          b * (s - t) / ((x + t) * (x + s)) := by
        field_simp [ne_of_gt hdt, ne_of_gt hds]
        ring
      have hden_ge : t * s ≤ (x + t) * (x + s) := by
        nlinarith [hx0, ht, hs]
      have hbdiv : b / ((x + t) * (x + s)) ≤ C / (t * s) := by
        rw [div_le_div_iff₀ hprod hts]
        have h1 : b * (t * s) ≤ C * (t * s) :=
          mul_le_mul_of_nonneg_right hbiC (le_of_lt hts)
        have h2 : C * (t * s) ≤ C * ((x + t) * (x + s)) :=
          mul_le_mul_of_nonneg_left hden_ge (le_of_lt h_C)
        linarith
      rw [hident, abs_div, abs_mul, abs_of_nonneg hb0i, abs_of_pos hprod,
        abs_sub_comm s t]
      calc
        b * |t - s| / ((x + t) * (x + s))
            = (b / ((x + t) * (x + s))) * |t - s| := by ring
        _ ≤ (C / (t * s)) * |t - s| :=
          mul_le_mul_of_nonneg_right hbdiv (abs_nonneg (t - s))
        _ = C * |t - s| / (t * s) := by ring
    let d : Fin (p k) → ℝ := fun i =>
      B i i * (eigS i + t)⁻¹ - B i i * (eigS i + s)⁻¹
    have hsum_abs : |∑ i, d i| ≤
        (p k : ℝ) * (C * |t - s| / (t * s)) := by
      calc
        |∑ i, d i| ≤ ∑ i, |d i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (p k), C * |t - s| / (t * s) :=
          Finset.sum_le_sum fun i _ => hterm i
        _ = (p k : ℝ) * (C * |t - s| / (t * s)) := by simp
    have hdiff_eq :
        (1 / (p k : ℝ)) * Matrix.trace
              (Sigma k ω *
                (S k ω + t • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹) -
            (1 / (p k : ℝ)) * Matrix.trace
              (Sigma k ω *
                (S k ω + s • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹) =
          (1 / (p k : ℝ)) * ∑ i, d i := by
      rw [← mul_sub, h_trace_formula t ht, h_trace_formula s hs,
        ← Finset.sum_sub_distrib]
    have hn : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast h_p_pos k
    have hinv_nonneg : 0 ≤ 1 / (p k : ℝ) := by positivity
    rw [hdiff_eq, abs_mul, abs_of_nonneg hinv_nonneg]
    calc
      (1 / (p k : ℝ)) * |∑ i, d i|
          ≤ (1 / (p k : ℝ)) * ((p k : ℝ) * (C * |t - s| / (t * s))) :=
            mul_le_mul_of_nonneg_left hsum_abs hinv_nonneg
      _ = C * |t - s| / (t * s) := by
        field_simp [ne_of_gt hn]
  let a : ℝ := t0 / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have h_ev_lam : ∀ᶠ k in atTop, a ≤ lam k :=
    h_lam_tendsto.eventually (Ici_mem_nhds (by dsimp [a]; linarith : a < t0))
  have h_abs_lam : Tendsto (fun k : ℕ => |lam k - t0|) atTop (𝓝 0) := by
    have h0 := tendsto_iff_norm_sub_tendsto_zero.mp h_lam_tendsto
    simpa [Real.norm_eq_abs] using h0
  have h_g_tendsto : Tendsto (fun k : ℕ => C * |lam k - t0| / (a * a)) atTop (𝓝 0) := by
    have h1 := (h_abs_lam.const_mul C).div_const (a * a)
    simpa using h1
  filter_upwards [h_conv] with ω hω
  let A : ℕ → ℝ → ℝ := fun k r =>
    (1 / (p k : ℝ)) * Matrix.trace
      (Sigma k ω *
        (S k ω + r • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹)
  have hωA : Tendsto (fun k : ℕ => A k t0) atTop (𝓝 kappa0) := by
    simpa [A] using hω
  have h_eventually_le : ∀ᶠ k in atTop,
      |A k (lam k) - A k t0| ≤ C * |lam k - t0| / (a * a) := by
    filter_upwards [h_ev_lam] with k hk
    have hbk := h_bound k ω (lam k) t0 (h_lam_pos k) h_t0_pos
    have hprod_ge : a * a ≤ lam k * t0 := by
      have h1 : a ≤ lam k := hk
      have h2 : a ≤ t0 := by dsimp [a]; linarith
      exact mul_le_mul h1 h2 (le_of_lt ha) (le_trans (le_of_lt ha) h1)
    have hnum_nonneg : 0 ≤ C * |lam k - t0| :=
      mul_nonneg (le_of_lt h_C) (abs_nonneg _)
    have hden1 : 0 < lam k * t0 := mul_pos (h_lam_pos k) h_t0_pos
    have hden2 : 0 < a * a := mul_pos ha ha
    have hratio : C * |lam k - t0| / (lam k * t0) ≤
        C * |lam k - t0| / (a * a) := by
      rw [div_le_div_iff₀ hden1 hden2]
      exact mul_le_mul_of_nonneg_left hprod_ge hnum_nonneg
    exact hbk.trans hratio
  have h_norm_diff : Tendsto (fun k : ℕ => |A k (lam k) - A k t0|) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      h_eventually_le h_g_tendsto
  have h_diff : Tendsto (fun k : ℕ => A k (lam k) - A k t0) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using h_norm_diff
  have h_final := h_diff.add hωA
  have h_final' : Tendsto (fun k : ℕ => A k (lam k)) atTop (𝓝 kappa0) := by
    simpa [sub_add_cancel] using h_final
  simpa [A] using h_final'
  /- @proof-region region.target-node.session.ecb16a4073754793 end -/

end Statlib.Imported

