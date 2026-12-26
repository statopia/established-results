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
theorem uniform_resolvent_trace_derivative_bounds_b10ea5f8 : ∀ (d : ℕ) (hd : 0 < d) (C : ℝ) (hC : 0 < C)
    (S Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosSemidef) (hSigma : Sigma.PosSemidef)
    (hSigma_bound : ∀ i, hSigma.isHermitian.eigenvalues i ≤ C),
    let T : ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun lam => (S + lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹
    let A : ℝ → ℝ :=
      fun lam => (1 / (d : ℝ)) * (Sigma * T lam).trace
    let B : ℝ → ℝ :=
      fun lam => (1 / (d : ℝ)) * (Sigma * (T lam * T lam)).trace
    DifferentiableOn ℝ A (Set.Ioi (0 : ℝ)) ∧
      DifferentiableOn ℝ B (Set.Ioi (0 : ℝ)) ∧
      ∀ lam : ℝ, 0 < lam →
        |deriv A lam| ≤ C / lam ^ (2 : ℕ) ∧
        |deriv B lam| ≤ (2 : ℝ) * C / lam ^ (3 : ℕ) := by
  /- @proof-region region.target-node.session.0eec7e8f4c312fd3 begin -/
  intro d hd C hC S Sigma hS hSigma hSigma_bound
  let U : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun lam => S + lam • (1 : Matrix (Fin d) (Fin d) ℝ)
  let T : ℝ → Matrix (Fin d) (Fin d) ℝ := fun lam => (U lam)⁻¹
  let A : ℝ → ℝ := fun lam => (1 / (d : ℝ)) * (Sigma * T lam).trace
  let B : ℝ → ℝ := fun lam => (1 / (d : ℝ)) * (Sigma * (T lam * T lam)).trace
  change DifferentiableOn ℝ A (Set.Ioi (0 : ℝ)) ∧
    DifferentiableOn ℝ B (Set.Ioi (0 : ℝ)) ∧
    ∀ lam : ℝ, 0 < lam →
      |deriv A lam| ≤ C / lam ^ (2 : ℕ) ∧
      |deriv B lam| ≤ (2 : ℝ) * C / lam ^ (3 : ℕ)
  have hU_diff : Differentiable ℝ U := by
    simp only [U]
    fun_prop
  have hU_pos : ∀ lam : ℝ, 0 < lam → (U lam).PosDef := by
    intro lam hlam
    exact Matrix.PosDef.posSemidef_add hS (Matrix.PosDef.smul Matrix.PosDef.one hlam)
  have hT_at : ∀ lam : ℝ, 0 < lam → DifferentiableAt ℝ T lam := by
    intro lam hlam
    have hInv : DifferentiableAt ℝ Ring.inverse (U lam) :=
      differentiableAt_inverse (hU_pos lam hlam).isUnit
    have hComp : DifferentiableAt ℝ (fun x => Ring.inverse (U x)) lam :=
      hInv.comp lam (hU_diff lam)
    simpa [T, Matrix.nonsing_inv_eq_ringInverse] using hComp
  have hT_diff : DifferentiableOn ℝ T (Set.Ioi (0 : ℝ)) :=
    fun lam hlam => (hT_at lam hlam).differentiableWithinAt
  have hTrace_diff : Differentiable ℝ
      (fun M : Matrix (Fin d) (Fin d) ℝ => M.trace) := by
    simpa [Matrix.traceLinearMap_apply] using
      (ContinuousLinearMap.differentiable
        (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap)
  have hA_diff : DifferentiableOn ℝ A (Set.Ioi (0 : ℝ)) := by
    intro lam hlam
    have hTAt : DifferentiableAt ℝ T lam := hT_at lam hlam
    have hProd : DifferentiableAt ℝ (fun x => Sigma * T x) lam :=
      (differentiableAt_const Sigma).mul hTAt
    have hTr : DifferentiableAt ℝ (fun x => (Sigma * T x).trace) lam :=
      hTrace_diff.differentiableAt.comp lam hProd
    have hScalar : DifferentiableAt ℝ
        (fun x => (1 / (d : ℝ)) * (Sigma * T x).trace) lam :=
      (differentiableAt_const (1 / (d : ℝ))).mul hTr
    simpa [A] using hScalar.differentiableWithinAt
  have hB_diff : DifferentiableOn ℝ B (Set.Ioi (0 : ℝ)) := by
    intro lam hlam
    have hTAt : DifferentiableAt ℝ T lam := hT_at lam hlam
    have hSq : DifferentiableAt ℝ (fun x => T x * T x) lam := hTAt.mul hTAt
    have hProd : DifferentiableAt ℝ (fun x => Sigma * (T x * T x)) lam :=
      (differentiableAt_const Sigma).mul hSq
    have hTr : DifferentiableAt ℝ (fun x => (Sigma * (T x * T x)).trace) lam :=
      hTrace_diff.differentiableAt.comp lam hProd
    have hScalar : DifferentiableAt ℝ
        (fun x => (1 / (d : ℝ)) * (Sigma * (T x * T x)).trace) lam :=
      (differentiableAt_const (1 / (d : ℝ))).mul hTr
    simpa [B] using hScalar.differentiableWithinAt
  have hTrace_bound : ∀ (M : Matrix (Fin d) (Fin d) ℝ), M.PosSemidef →
      0 ≤ (Sigma * M).trace ∧ (Sigma * M).trace ≤ C * M.trace := by
    intro M hM
    let hSigh : Sigma.IsHermitian := hSigma.isHermitian
    let V : Matrix (Fin d) (Fin d) ℝ := ↑hSigh.eigenvectorUnitary
    have hVstar : V * star V = 1 := by simp [V]
    have hstarV : star V * V = 1 := by simp [V]
    have hVunit : IsUnit V := ⟨⟨V, star V, hVstar, hstarV⟩, rfl⟩
    let φ : Matrix (Fin d) (Fin d) ℝ ≃⋆ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ)
        (star hSigh.eigenvectorUnitary)
    have hφ_apply : ∀ X : Matrix (Fin d) (Fin d) ℝ, φ X = star V * X * V := by
      intro X
      simp [φ, V, Unitary.conjStarAlgAut_apply]
    have hφSigma : φ Sigma = Matrix.diagonal hSigh.eigenvalues := by
      simpa [φ] using hSigh.conjStarAlgAut_star_eigenvectorUnitary
    let N : Matrix (Fin d) (Fin d) ℝ := φ M
    have hN : N.PosSemidef := by
      change (φ M).PosSemidef
      rw [hφ_apply M]
      exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hVunit).mpr hM
    have htraceφ : ∀ X : Matrix (Fin d) (Fin d) ℝ, (φ X).trace = X.trace := by
      intro X
      rw [hφ_apply X]
      calc
        (star V * X * V).trace = (V * (star V * X)).trace := by
          rw [Matrix.trace_mul_comm (star V * X) V]
        _ = ((V * star V) * X).trace := by rw [mul_assoc]
        _ = X.trace := by rw [hVstar, one_mul]
    have hEqTrace : (Sigma * M).trace = (Matrix.diagonal hSigh.eigenvalues * N).trace := by
      calc
        (Sigma * M).trace = (φ (Sigma * M)).trace := (htraceφ (Sigma * M)).symm
        _ = (φ Sigma * φ M).trace := by rw [map_mul]
        _ = (Matrix.diagonal hSigh.eigenvalues * N).trace := by rw [hφSigma]
    have hDiagTrace : (Matrix.diagonal hSigh.eigenvalues * N).trace =
        ∑ i : Fin d, hSigh.eigenvalues i * N i i := by
      simp [Matrix.trace, Matrix.diagonal, Matrix.mul_apply]
    have hNdiag : ∀ i : Fin d, 0 ≤ N i i := by
      intro i
      have hdot := hN.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hdot
    have hNtrace : N.trace = M.trace := by
      simpa [N] using htraceφ M
    refine ⟨?_, ?_⟩
    · rw [hEqTrace, hDiagTrace]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (hSigma.eigenvalues_nonneg i) (hNdiag i)
    · rw [hEqTrace, hDiagTrace]
      have hsum_le : (∑ i : Fin d, hSigh.eigenvalues i * N i i) ≤
          ∑ i : Fin d, C * N i i := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (hSigma_bound i) (hNdiag i)
      calc
        (∑ i : Fin d, hSigh.eigenvalues i * N i i) ≤ ∑ i : Fin d, C * N i i := hsum_le
        _ = C * ∑ i : Fin d, N i i := by rw [Finset.mul_sum]
        _ = C * N.trace := by simp [Matrix.trace]
        _ = C * M.trace := by rw [hNtrace]
  refine ⟨hA_diff, hB_diff, ?_⟩
  · intro lam hlam
    have hU_deriv : ∀ x : ℝ, HasDerivAt U (1 : Matrix (Fin d) (Fin d) ℝ) x := by
      intro x
      have hsmul : HasDerivAt (fun y : ℝ => y • (1 : Matrix (Fin d) (Fin d) ℝ))
          (1 : Matrix (Fin d) (Fin d) ℝ) x := by
        simpa using (hasDerivAt_id (𝕜 := ℝ) x).smul_const
          (1 : Matrix (Fin d) (Fin d) ℝ)
      simpa [U] using hsmul.const_add S
    let dT : Matrix (Fin d) (Fin d) ℝ := deriv T lam
    have hTAt : DifferentiableAt ℝ T lam := hT_at lam hlam
    have hTH : HasDerivAt T dT lam := hTAt.hasDerivAt
    have hprod : HasDerivAt (fun x => U x * T x)
        ((1 : Matrix (Fin d) (Fin d) ℝ) * T lam + U lam * dT) lam :=
      (hU_deriv lam).mul hTH
    have hev : (fun x => U x * T x) =ᶠ[𝓝 lam]
        fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hlam] with x hx
      have hxu : IsUnit (U x) := (hU_pos x hx).isUnit
      simpa [T, Matrix.nonsing_inv_eq_ringInverse] using
        Ring.mul_inverse_cancel (U x) hxu
    have hconst : HasDerivAt (fun x => U x * T x)
        (0 : Matrix (Fin d) (Fin d) ℝ) lam :=
      (hasDerivAt_const (x := lam) (c := (1 : Matrix (Fin d) (Fin d) ℝ))).congr_of_eventuallyEq hev
    have hEq0 : T lam + U lam * dT = (0 : Matrix (Fin d) (Fin d) ℝ) := by
      simpa using hprod.unique hconst
    have hTU : T lam * U lam = 1 := by
      have hxu : IsUnit (U lam) := (hU_pos lam hlam).isUnit
      simpa [T, Matrix.nonsing_inv_eq_ringInverse] using
        Ring.inverse_mul_cancel (U lam) hxu
    have hsumProd : T lam * (U lam * dT) = dT := by
      rw [← mul_assoc, hTU, one_mul]
    have hmulEq0 : T lam * (T lam + U lam * dT) = (0 : Matrix (Fin d) (Fin d) ℝ) := by
      simpa using congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => T lam * M) hEq0
    have hcalc : T lam * T lam + dT = (0 : Matrix (Fin d) (Fin d) ℝ) := by
      calc
        T lam * T lam + dT = T lam * T lam + T lam * (U lam * dT) := by
          rw [hsumProd]
        _ = T lam * (T lam + U lam * dT) := by rw [mul_add]
        _ = 0 := hmulEq0
    have hdT : dT = -(T lam * T lam) := by
      calc
        dT = (T lam * T lam + dT) - T lam * T lam := by abel
        _ = 0 - T lam * T lam := by rw [hcalc]
        _ = -(T lam * T lam) := by simp
    rw [hdT] at hTH
    have hT_deriv : HasDerivAt T (-(T lam * T lam)) lam := hTH
    let trCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
      (Matrix.traceLinearMap (Fin d) ℝ ℝ).toContinuousLinearMap
    have hSigmaT_deriv : HasDerivAt (fun x => Sigma * T x)
        (Sigma * (-(T lam * T lam))) lam :=
      hT_deriv.const_mul Sigma
    have htrFD : HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ => M.trace)
        trCLM (Sigma * T lam) := by
      simpa [trCLM, Matrix.traceLinearMap_apply] using trCLM.hasFDerivAt
    have htr_deriv : HasDerivAt (fun x => (Sigma * T x).trace)
        (trCLM (Sigma * (-(T lam * T lam)))) lam := by
      simpa using htrFD.comp_hasDerivAt lam hSigmaT_deriv
    have hA_has : HasDerivAt A
        ((1 / (d : ℝ)) * trCLM (Sigma * (-(T lam * T lam)))) lam := by
      simpa [A] using htr_deriv.const_mul (1 / (d : ℝ))
    have hA_deriv : deriv A lam = -B lam := by
      rw [hA_has.deriv]
      simp [B, trCLM, Matrix.traceLinearMap_apply, mul_neg, Matrix.trace_neg]
    have hSq_deriv : HasDerivAt (fun x => T x * T x)
        (-(T lam * T lam * T lam + T lam * T lam * T lam)) lam := by
      have hm := hT_deriv.mul hT_deriv
      convert hm using 1
      simp only [neg_mul, mul_neg, mul_assoc]
      abel
    have hSigmaSq_deriv : HasDerivAt (fun x => Sigma * (T x * T x))
        (Sigma * (-(T lam * T lam * T lam + T lam * T lam * T lam))) lam :=
      hSq_deriv.const_mul Sigma
    have htrSqFD : HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ => M.trace)
        trCLM (Sigma * (T lam * T lam)) := by
      simpa [trCLM, Matrix.traceLinearMap_apply] using trCLM.hasFDerivAt
    have htrSq_deriv : HasDerivAt (fun x => (Sigma * (T x * T x)).trace)
        (trCLM (Sigma * (-(T lam * T lam * T lam + T lam * T lam * T lam)))) lam := by
      simpa using htrSqFD.comp_hasDerivAt lam hSigmaSq_deriv
    have hB_has : HasDerivAt B
        ((1 / (d : ℝ)) *
          trCLM (Sigma * (-(T lam * T lam * T lam + T lam * T lam * T lam)))) lam := by
      simpa [B] using htrSq_deriv.const_mul (1 / (d : ℝ))
    let D : ℝ := (1 / (d : ℝ)) * (Sigma * (T lam * T lam * T lam)).trace
    have hB_deriv : deriv B lam = -(2 : ℝ) * D := by
      rw [hB_has.deriv]
      let M : Matrix (Fin d) (Fin d) ℝ := T lam * T lam * T lam
      have hMatrix : Sigma * (-(M + M)) = -(Sigma * M + Sigma * M) := by
        rw [mul_neg, mul_add]
      rw [show T lam * T lam * T lam + T lam * T lam * T lam = M + M from rfl, hMatrix]
      simp [D, M, trCLM, Matrix.traceLinearMap_apply, Matrix.trace_neg,
        Matrix.trace_add]
      ring
    have hT_psd : (T lam).PosSemidef := by
      have h := (hU_pos lam hlam).posSemidef
      simpa [T] using h.inv
    have htrace_pow_le : ∀ m : ℕ, (T lam ^ m).trace ≤ (d : ℝ) / lam ^ m := by
      intro m
      let hSh : S.IsHermitian := hS.isHermitian
      let Vs : Matrix (Fin d) (Fin d) ℝ := ↑hSh.eigenvectorUnitary
      have hVsstar : Vs * star Vs = 1 := by simp [Vs]
      have hstarVs : star Vs * Vs = 1 := by simp [Vs]
      let φs : Matrix (Fin d) (Fin d) ℝ ≃⋆ₐ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
        Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ)
          (star hSh.eigenvectorUnitary)
      have hφs_apply : ∀ X : Matrix (Fin d) (Fin d) ℝ, φs X = star Vs * X * Vs := by
        intro X
        simp [φs, Vs, Unitary.conjStarAlgAut_apply]
      have hφs_S : φs S = Matrix.diagonal hSh.eigenvalues := by
        simpa [φs] using hSh.conjStarAlgAut_star_eigenvectorUnitary
      have htraceφs : ∀ X : Matrix (Fin d) (Fin d) ℝ, (φs X).trace = X.trace := by
        intro X
        rw [hφs_apply X]
        calc
          (star Vs * X * Vs).trace = (Vs * (star Vs * X)).trace := by
            rw [Matrix.trace_mul_comm (star Vs * X) Vs]
          _ = ((Vs * star Vs) * X).trace := by rw [mul_assoc]
          _ = X.trace := by rw [hVsstar, one_mul]
      let g : Fin d → ℝ := fun i => hSh.eigenvalues i + lam
      let f : Fin d → ℝ := fun i => (g i)⁻¹
      have hφs_U : φs (U lam) = Matrix.diagonal g := by
        calc
          φs (U lam) = φs S + lam • φs (1 : Matrix (Fin d) (Fin d) ℝ) := by
            simp [U, map_add, map_smul]
          _ = Matrix.diagonal hSh.eigenvalues +
              lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by
            rw [hφs_S, map_one]
          _ = Matrix.diagonal g := by
            ext i j
            by_cases hij : i = j <;> simp [g, Matrix.diagonal, hij]
      have hgpos : ∀ i : Fin d, 0 < g i := by
        intro i
        have hsi : 0 ≤ hSh.eigenvalues i := hS.eigenvalues_nonneg i
        simp [g]
        linarith
      have hf_nonneg : ∀ i : Fin d, 0 ≤ f i := by
        intro i
        exact inv_nonneg.mpr (le_of_lt (hgpos i))
      have hf_le : ∀ i : Fin d, f i ≤ lam⁻¹ := by
        intro i
        have hge : lam ≤ g i := by
          have hsi : 0 ≤ hSh.eigenvalues i := hS.eigenvalues_nonneg i
          simp [g]
          linarith
        simpa [f, one_div] using one_div_le_one_div_of_le hlam hge
      have hDiagInvLeft : Matrix.diagonal f * Matrix.diagonal g = 1 := by
        ext i j
        rw [Matrix.diagonal_mul]
        by_cases hij : i = j
        · subst j
          simp [Matrix.one_apply, f, inv_mul_cancel₀ (ne_of_gt (hgpos i))]
        · simp [Matrix.diagonal, Matrix.one_apply, hij]
      have hφs_T_left : φs (T lam) * Matrix.diagonal g = 1 := by
        calc
          φs (T lam) * Matrix.diagonal g =
              φs (T lam) * φs (U lam) := by rw [hφs_U]
          _ = φs (T lam * U lam) := by rw [map_mul]
          _ = φs 1 := by rw [hTU]
          _ = 1 := by rw [map_one]
      have hInvDiag1 : (Matrix.diagonal g)⁻¹ = Matrix.diagonal f :=
        Matrix.inv_eq_left_inv hDiagInvLeft
      have hInvDiag2 : (Matrix.diagonal g)⁻¹ = φs (T lam) :=
        Matrix.inv_eq_left_inv hφs_T_left
      have hφs_T : φs (T lam) = Matrix.diagonal f := hInvDiag2.symm.trans hInvDiag1
      have hφs_Tpow : φs (T lam ^ m) = Matrix.diagonal (f ^ m) := by
        rw [map_pow, hφs_T, Matrix.diagonal_pow]
      have htrace_Tpow_eq : (T lam ^ m).trace = ∑ i : Fin d, f i ^ m := by
        calc
          (T lam ^ m).trace = (φs (T lam ^ m)).trace := (htraceφs (T lam ^ m)).symm
          _ = (Matrix.diagonal (f ^ m)).trace := by rw [hφs_Tpow]
          _ = ∑ i : Fin d, f i ^ m := by simp [Matrix.trace]
      rw [htrace_Tpow_eq]
      calc
        (∑ i : Fin d, f i ^ m) ≤ ∑ _i : Fin d, (lam⁻¹) ^ m := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact pow_le_pow_left₀ (hf_nonneg i) (hf_le i) m
        _ = (d : ℝ) / lam ^ m := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, inv_pow,
            div_eq_mul_inv]
    let M2 : Matrix (Fin d) (Fin d) ℝ := T lam * T lam
    let M3 : Matrix (Fin d) (Fin d) ℝ := T lam * T lam * T lam
    have hM2_psd : M2.PosSemidef := by
      change (T lam * T lam).PosSemidef
      simpa [pow_two] using hT_psd.pow 2
    have hM3_psd : M3.PosSemidef := by
      change (T lam * T lam * T lam).PosSemidef
      simpa [pow_succ, pow_two] using hT_psd.pow 3
    have hTrM2 := hTrace_bound M2 hM2_psd
    have hTrM3 := hTrace_bound M3 hM3_psd
    have hTraceT2_le : M2.trace ≤ (d : ℝ) / lam ^ (2 : ℕ) := by
      simpa [M2, pow_two] using htrace_pow_le 2
    have hTraceT3_le : M3.trace ≤ (d : ℝ) / lam ^ (3 : ℕ) := by
      simpa [M3, pow_succ, pow_two] using htrace_pow_le 3
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hcoef_nonneg : 0 ≤ 1 / (d : ℝ) := one_div_nonneg.mpr (le_of_lt hdR)
    have hB_nonneg : 0 ≤ B lam := by
      have h := mul_nonneg hcoef_nonneg hTrM2.1
      simpa [B, M2] using h
    have hB_le : B lam ≤ C / lam ^ (2 : ℕ) := by
      have h1 : (Sigma * M2).trace ≤ C * M2.trace := hTrM2.2
      have h2 : C * M2.trace ≤ C * ((d : ℝ) / lam ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left hTraceT2_le (le_of_lt hC)
      have h3 : (1 / (d : ℝ)) * (Sigma * M2).trace ≤
          (1 / (d : ℝ)) * (C * ((d : ℝ) / lam ^ (2 : ℕ))) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) hcoef_nonneg
      calc
        B lam = (1 / (d : ℝ)) * (Sigma * M2).trace := by simp [B, M2]
        _ ≤ (1 / (d : ℝ)) * (C * ((d : ℝ) / lam ^ (2 : ℕ))) := h3
        _ = C / lam ^ (2 : ℕ) := by field_simp [ne_of_gt hdR]
    have hD_nonneg : 0 ≤ D := by
      have h := mul_nonneg hcoef_nonneg hTrM3.1
      simpa [D, M3] using h
    have hD_le : D ≤ C / lam ^ (3 : ℕ) := by
      have h1 : (Sigma * M3).trace ≤ C * M3.trace := hTrM3.2
      have h2 : C * M3.trace ≤ C * ((d : ℝ) / lam ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_left hTraceT3_le (le_of_lt hC)
      have h3 : (1 / (d : ℝ)) * (Sigma * M3).trace ≤
          (1 / (d : ℝ)) * (C * ((d : ℝ) / lam ^ (3 : ℕ))) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) hcoef_nonneg
      calc
        D = (1 / (d : ℝ)) * (Sigma * M3).trace := by simp [D, M3]
        _ ≤ (1 / (d : ℝ)) * (C * ((d : ℝ) / lam ^ (3 : ℕ))) := h3
        _ = C / lam ^ (3 : ℕ) := by field_simp [ne_of_gt hdR]
    refine ⟨?_, ?_⟩
    · rw [hA_deriv, abs_neg, abs_of_nonneg hB_nonneg]
      exact hB_le
    · have hB_deriv' : deriv B lam = -((2 : ℝ) * D) := by
        rw [hB_deriv]
        ring
      rw [hB_deriv', abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hD_nonneg)]
      have h2le : (2 : ℝ) * D ≤ (2 : ℝ) * (C / lam ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_left hD_le (by norm_num)
      calc
        (2 : ℝ) * D ≤ (2 : ℝ) * (C / lam ^ (3 : ℕ)) := h2le
        _ = (2 : ℝ) * C / lam ^ (3 : ℕ) := by ring
  /- @proof-region region.target-node.session.0eec7e8f4c312fd3 end -/

end Statlib.Imported

