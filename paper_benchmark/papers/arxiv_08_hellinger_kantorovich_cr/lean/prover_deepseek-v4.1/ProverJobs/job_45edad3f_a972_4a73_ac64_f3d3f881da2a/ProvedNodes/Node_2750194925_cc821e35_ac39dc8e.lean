import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2121539077_21459f33_cd0a9884

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem mollify_compact_support_vector_approx_cc821e35 : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ν : Measure (Fin n → DataSpace d))
    (hnu_fin : IsFiniteMeasure ν)
    (hnu_ac : ν ≪ (volume : Measure (Fin n → DataSpace d)))
    (K : (Fin n → DataSpace d) → ℝ)
    (hK_lip : LocallyLipschitz K)
    (hK_cs : HasCompactSupport K)
    (DK : (Fin n → DataSpace d) → Fin n → DataSpace d)
    (hDK : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)),
      ∀ i : Fin n, ∀ a : Fin d,
        DK x i a =
          fderiv ℝ (fun y : DataSpace d => K (Function.update x i y)) (x i)
            (Pi.single a (1 : ℝ) : DataSpace d))
    (eta : ℝ) (heta : 0 < eta),
    ∃ φ : (Fin n → DataSpace d) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
      HasCompactSupport φ ∧
      MeasureTheory.lintegral ν
        (fun x => ENNReal.ofReal
          (lam * (K x - φ x) ^ 2 +
           (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
             (DK x i a -
               fderiv ℝ (fun y : DataSpace d => φ (Function.update x i y)) (x i)
                 (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2))
        < ENNReal.ofReal eta := by
  /- @proof-region region.target-node.session.47010b45c3af9e2f begin -/
  intro d n hn lam hlam0 hlam1 ν hnu_fin hnu_ac K hK_lip hK_cs DK hDK eta heta
  classical
  by_cases hd : d = 0
  · subst d
    refine ⟨K, ?_, hK_cs, ?_⟩
    · have hKconst : K = fun _ : Fin n → DataSpace 0 => K 0 := by
        funext x
        congr 1
        funext i
        funext a
        exact Fin.elim0 a
      rw [hKconst]
      exact contDiff_const
    · have hzero :
          (fun x : Fin n → DataSpace 0 =>
            ENNReal.ofReal
              (lam * (K x - K x) ^ 2 +
               (1 - lam) * ∑ i : Fin n, ∑ a : Fin 0,
                 (DK x i a -
                   fderiv ℝ (fun y : DataSpace 0 => K (Function.update x i y)) (x i)
                     (Pi.single a (1 : ℝ) : DataSpace 0)) ^ 2)) = fun _ => 0 := by
        funext x
        simp
      rw [hzero]
      simpa using (ENNReal.ofReal_pos.mpr heta)
  · obtain ⟨φs, hφs_smooth, hφs_cp, hφs_conv, hφs_dconv, hφs_bound, hφs_dbounds⟩ :=
      smooth_compact_sequence_approx_slice_derivatives_21459f33
        (d := d) (n := n) hn K hK_lip hK_cs DK (by simpa [pderiv] using hDK)
    rcases hφs_bound with ⟨B, hB0, hφ_bound_vol⟩
    choose Bia hBia using hφs_dbounds
    have hν_of_vol {p : (Fin n → DataSpace d) → Prop}
        (hp : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)), p x) :
        ∀ᵐ x ∂ν, p x := by
      exact Filter.Eventually.filter_mono
        (Measure.ae_le_iff_absolutelyContinuous.mpr hnu_ac) hp
    have hconv_val_ν :
        ∀ᵐ x ∂ν, Tendsto (fun m : ℕ => φs m x) atTop (nhds (K x)) :=
      hν_of_vol hφs_conv
    have hboundφ_ν :
        ∀ᵐ x ∂ν, ∀ m : ℕ, |φs m x| ≤ B :=
      hν_of_vol hφ_bound_vol
    have hboundK_ν : ∀ᵐ x ∂ν, |K x| ≤ B := by
      filter_upwards [hconv_val_ν, hboundφ_ν] with x hlim hb
      exact le_of_tendsto' hlim.abs hb
    let Dφ : ℕ → (Fin n → DataSpace d) → Fin n → Fin d → ℝ :=
      fun m x i a =>
        pderiv (fun y : DataSpace d => φs m (Function.update x i y)) (x i) a
    have hconv_der_ν (i : Fin n) (a : Fin d) :
        ∀ᵐ x ∂ν, Tendsto (fun m : ℕ => Dφ m x i a) atTop (nhds (DK x i a)) := by
      simpa [Dφ] using hν_of_vol (hφs_dconv i a)
    have hboundder_ν (i : Fin n) (a : Fin d) :
        ∀ᵐ x ∂ν, ∀ m : ℕ, |Dφ m x i a| ≤ Bia i a := by
      simpa [Dφ] using hν_of_vol ((hBia i a).2)
    have hboundDK_ν :
        ∀ᵐ x ∂ν, ∀ i : Fin n, ∀ a : Fin d, |DK x i a| ≤ Bia i a := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro a
      filter_upwards [hconv_der_ν i a, hboundder_ν i a] with x hlim hb
      exact le_of_tendsto' hlim.abs hb
    have hboundDφ_ν :
        ∀ᵐ x ∂ν, ∀ i : Fin n, ∀ a : Fin d, ∀ m : ℕ,
          |Dφ m x i a| ≤ Bia i a := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro a
      exact hboundder_ν i a
    have hder_conv_all :
        ∀ᵐ x ∂ν, ∀ i : Fin n, ∀ a : Fin d,
          Tendsto (fun m : ℕ => Dφ m x i a) atTop (nhds (DK x i a)) := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro a
      exact hconv_der_ν i a
    let F : ℕ → (Fin n → DataSpace d) → ℝ :=
      fun m x =>
        lam * (K x - φs m x) ^ 2 +
          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
            (DK x i a - Dφ m x i a) ^ 2
    let C : ℝ :=
      (2 * B) ^ 2 + ∑ i : Fin n, ∑ a : Fin d, (2 * Bia i a) ^ 2
    have hF_bound : ∀ m : ℕ, ∀ᵐ x ∂ν, ‖F m x‖ ≤ C := by
      intro m
      filter_upwards [hboundK_ν, hboundφ_ν, hboundDK_ν, hboundDφ_ν] with
        x hK hφ hDKb hDφ
      have hlamR : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
      have hval_sq_le : (K x - φs m x) ^ 2 ≤ (2 * B) ^ 2 := by
        have habs : |K x - φs m x| ≤ 2 * B := by
          calc
            |K x - φs m x| ≤ |K x| + |φs m x| := abs_sub _ _
            _ ≤ B + B := add_le_add hK (hφ m)
            _ = 2 * B := by ring
        calc
          (K x - φs m x) ^ 2 = |K x - φs m x| ^ 2 := by rw [sq_abs]
          _ ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hder_sq_le (i : Fin n) (a : Fin d) :
          (DK x i a - Dφ m x i a) ^ 2 ≤ (2 * Bia i a) ^ 2 := by
        have habs : |DK x i a - Dφ m x i a| ≤ 2 * Bia i a := by
          calc
            |DK x i a - Dφ m x i a| ≤ |DK x i a| + |Dφ m x i a| := abs_sub _ _
            _ ≤ Bia i a + Bia i a := add_le_add (hDKb i a) (hDφ i a m)
            _ = 2 * Bia i a := by ring
        calc
          (DK x i a - Dφ m x i a) ^ 2 = |DK x i a - Dφ m x i a| ^ 2 := by rw [sq_abs]
          _ ≤ (2 * Bia i a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsum_sq_le :
          (∑ i : Fin n, ∑ a : Fin d, (DK x i a - Dφ m x i a) ^ 2) ≤
            ∑ i : Fin n, ∑ a : Fin d, (2 * Bia i a) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro a _
        exact hder_sq_le i a
      have hsum_nonneg :
          0 ≤ ∑ i : Fin n, ∑ a : Fin d, (DK x i a - Dφ m x i a) ^ 2 := by
        positivity
      have hF_nonneg : 0 ≤ F m x := by
        dsimp [F]
        exact add_nonneg (mul_nonneg hlam0 (sq_nonneg _))
          (mul_nonneg hlamR hsum_nonneg)
      have hF_le : F m x ≤ C := by
        dsimp [F, C]
        have h1 : lam * (K x - φs m x) ^ 2 ≤ (2 * B) ^ 2 := by
          calc
            lam * (K x - φs m x) ^ 2 ≤ 1 * (K x - φs m x) ^ 2 :=
              mul_le_mul_of_nonneg_right hlam1 (sq_nonneg _)
            _ = (K x - φs m x) ^ 2 := one_mul _
            _ ≤ (2 * B) ^ 2 := hval_sq_le
        have h2 :
            (1 - lam) * (∑ i : Fin n, ∑ a : Fin d,
                (DK x i a - Dφ m x i a) ^ 2) ≤
              ∑ i : Fin n, ∑ a : Fin d, (2 * Bia i a) ^ 2 := by
          calc
            (1 - lam) * (∑ i : Fin n, ∑ a : Fin d,
                (DK x i a - Dφ m x i a) ^ 2)
                ≤ 1 * (∑ i : Fin n, ∑ a : Fin d,
                    (DK x i a - Dφ m x i a) ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg
            _ = (∑ i : Fin n, ∑ a : Fin d,
                    (DK x i a - Dφ m x i a) ^ 2) := one_mul _
            _ ≤ ∑ i : Fin n, ∑ a : Fin d, (2 * Bia i a) ^ 2 := hsum_sq_le
        exact add_le_add h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg hF_nonneg]
      exact hF_le
    have hF_conv :
        ∀ᵐ x ∂ν, Tendsto (fun m : ℕ => F m x) atTop (nhds 0) := by
      filter_upwards [hconv_val_ν, hder_conv_all] with x hval hder
      have hval_sq :
          Tendsto (fun m : ℕ => (K x - φs m x) ^ 2) atTop (nhds 0) := by
        have h := ((tendsto_const_nhds (x := K x)).sub hval).pow 2
        simpa using h
      have hinner (i : Fin n) :
          Tendsto (fun m : ℕ =>
            ∑ a : Fin d, (DK x i a - Dφ m x i a) ^ 2) atTop (nhds 0) := by
        have hterm (a : Fin d) :
            Tendsto (fun m : ℕ =>
              (DK x i a - Dφ m x i a) ^ 2) atTop (nhds 0) := by
          have h := ((tendsto_const_nhds (x := DK x i a)).sub (hder i a)).pow 2
          simpa using h
        have h := tendsto_finset_sum (Finset.univ : Finset (Fin d))
          (fun a _ => hterm a)
        simpa using h
      have hsum :
          Tendsto (fun m : ℕ =>
            ∑ i : Fin n, ∑ a : Fin d,
              (DK x i a - Dφ m x i a) ^ 2) atTop (nhds 0) := by
        have h := tendsto_finset_sum (Finset.univ : Finset (Fin n))
          (fun i _ => hinner i)
        simpa using h
      have h := (tendsto_const_nhds (x := lam)).mul hval_sq
      have h' := (tendsto_const_nhds (x := 1 - lam)).mul hsum
      have htotal := h.add h'
      simpa [F] using htotal
    let Li : Fin n → (DataSpace d →L[ℝ] (Fin n → DataSpace d)) :=
      fun i => ContinuousLinearMap.pi
        (Pi.single i (ContinuousLinearMap.id ℝ (DataSpace d)))
    let dir : Fin n → Fin d → (Fin n → DataSpace d) :=
      fun i a => Li i (Pi.single a (1 : ℝ))
    have hDφ_eq (m : ℕ) (x : Fin n → DataSpace d) (i : Fin n) (a : Fin d) :
        Dφ m x i a = fderiv ℝ (φs m) x (dir i a) := by
      have hupd :
          HasFDerivAt (fun y : DataSpace d => Function.update x i y) (Li i) (x i) := by
        simpa [Li] using hasFDerivAt_update (𝕜 := ℝ) x (i := i) (x i)
      have hφdiff : DifferentiableAt ℝ (φs m) x :=
        ((hφs_smooth m).differentiable (by simp)).differentiableAt
      have hφfd : HasFDerivAt (φs m) (fderiv ℝ (φs m) x) x :=
        hφdiff.hasFDerivAt
      have hφfd' :
          HasFDerivAt (φs m) (fderiv ℝ (φs m) x) (Function.update x i (x i)) := by
        simpa [Function.update_eq_self] using hφfd
      have hcomp := hφfd'.comp (x i) hupd
      have hcompderiv := congrArg
        (fun T : DataSpace d →L[ℝ] ℝ => T (Pi.single a (1 : ℝ))) hcomp.fderiv
      simpa [Dφ, pderiv, dir, ContinuousLinearMap.comp_apply] using hcompderiv
    have hDφ_cont (m : ℕ) (i : Fin n) (a : Fin d) :
        Continuous (fun x : Fin n → DataSpace d => Dφ m x i a) := by
      have hfdcont :
          ContDiff ℝ (0 : WithTop ℕ∞)
            (fun p : (Fin n → DataSpace d) × (Fin n → DataSpace d) =>
              fderiv ℝ (φs m) p.1 p.2) :=
        (hφs_smooth m).contDiff_fderiv_apply (by simp)
      have hbase : Continuous
          (fun x : Fin n → DataSpace d => fderiv ℝ (φs m) x (dir i a)) := by
        exact hfdcont.continuous.comp
          (Continuous.prodMk continuous_id continuous_const)
      refine hbase.congr ?_
      intro x
      exact (hDφ_eq m x i a).symm
    have hDφ_meas (m : ℕ) (i : Fin n) (a : Fin d) :
        AEStronglyMeasurable (fun x : Fin n → DataSpace d => Dφ m x i a) ν :=
      (hDφ_cont m i a).aestronglyMeasurable
    have hK_meas : AEStronglyMeasurable K ν :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun m => (hφs_smooth m).continuous.aestronglyMeasurable)
        hconv_val_ν
    have hDK_meas (i : Fin n) (a : Fin d) :
        AEStronglyMeasurable (fun x : Fin n → DataSpace d => DK x i a) ν :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun m => hDφ_meas m i a)
        (hconv_der_ν i a)
    have hF_meas (m : ℕ) : AEStronglyMeasurable (F m) ν := by
      dsimp [F]
      have hval :
          AEStronglyMeasurable (fun x : Fin n → DataSpace d => K x - φs m x) ν :=
        hK_meas.sub (hφs_smooth m).continuous.aestronglyMeasurable
      have hder (i : Fin n) (a : Fin d) :
          AEStronglyMeasurable
            (fun x : Fin n → DataSpace d =>
              (DK x i a - Dφ m x i a) ^ 2) ν :=
        ((hDK_meas i a).sub (hDφ_meas m i a)).pow 2
      have hsum_i (i : Fin n) :
          AEStronglyMeasurable
            (fun x : Fin n → DataSpace d =>
              ∑ a : Fin d, (DK x i a - Dφ m x i a) ^ 2) ν := by
        have h := Finset.aestronglyMeasurable_sum (μ := ν)
          (f := fun a (x : Fin n → DataSpace d) =>
            (DK x i a - Dφ m x i a) ^ 2)
          (Finset.univ : Finset (Fin d)) (fun a _ => hder i a)
        have hfun :
            (∑ a : Fin d, fun x : Fin n → DataSpace d =>
              (DK x i a - Dφ m x i a) ^ 2) =
              fun x : Fin n → DataSpace d =>
                ∑ a : Fin d, (DK x i a - Dφ m x i a) ^ 2 := by
          funext x
          simp
        rw [hfun] at h
        exact h
      have hsum_all :
          AEStronglyMeasurable
            (fun x : Fin n → DataSpace d =>
              ∑ i : Fin n, ∑ a : Fin d,
                (DK x i a - Dφ m x i a) ^ 2) ν := by
        have h := Finset.aestronglyMeasurable_sum (μ := ν)
          (f := fun i (x : Fin n → DataSpace d) =>
            ∑ a : Fin d, (DK x i a - Dφ m x i a) ^ 2)
          (Finset.univ : Finset (Fin n)) (fun i _ => hsum_i i)
        have hfun :
            (∑ i : Fin n, fun x : Fin n → DataSpace d =>
              ∑ a : Fin d, (DK x i a - Dφ m x i a) ^ 2) =
              fun x : Fin n → DataSpace d =>
                ∑ i : Fin n, ∑ a : Fin d,
                  (DK x i a - Dφ m x i a) ^ 2 := by
          funext x
          simp
        rw [hfun] at h
        exact h
      exact ((hval.pow 2).const_mul lam).add (hsum_all.const_mul (1 - lam))
    haveI : IsFiniteMeasure ν := hnu_fin
    have hF_integrable (m : ℕ) : Integrable (F m) ν :=
      MeasureTheory.Integrable.mono'
        (MeasureTheory.integrable_const (μ := ν) C) (hF_meas m) (hF_bound m)
    have hF_integral_tendsto :
        Tendsto (fun m : ℕ => ∫ x, F m x ∂ν) atTop (nhds 0) := by
      have h := MeasureTheory.tendsto_integral_of_dominated_convergence
        (F := F) (f := fun _ : Fin n → DataSpace d => (0 : ℝ))
        (bound := fun _ : Fin n → DataSpace d => C)
        hF_meas (MeasureTheory.integrable_const (μ := ν) C)
        hF_bound hF_conv
      simpa using h
    have hF_lintegral (m : ℕ) :
        ENNReal.ofReal (∫ x, F m x ∂ν) =
          ∫⁻ x, ENNReal.ofReal (F m x) ∂ν := by
      apply MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hF_integrable m)
      filter_upwards with x
      have hlamR : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
      have hsum_nonneg :
          0 ≤ ∑ i : Fin n, ∑ a : Fin d,
            (DK x i a - Dφ m x i a) ^ 2 := by
        positivity
      dsimp [F]
      exact add_nonneg (mul_nonneg hlam0 (sq_nonneg _))
        (mul_nonneg hlamR hsum_nonneg)
    have h_event : ∀ᶠ m : ℕ in atTop, (∫ x, F m x ∂ν) < eta :=
      hF_integral_tendsto.eventually
        (isOpen_Iio.mem_nhds (by simpa using heta))
    obtain ⟨m, hm⟩ := h_event.exists
    refine ⟨φs m, hφs_smooth m, hφs_cp m, ?_⟩
    calc
      MeasureTheory.lintegral ν
          (fun x : Fin n → DataSpace d =>
            ENNReal.ofReal
              (lam * (K x - φs m x) ^ 2 +
               (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                 (DK x i a -
                   fderiv ℝ (fun y : DataSpace d => φs m (Function.update x i y))
                     (x i) (Pi.single a (1 : ℝ) : DataSpace d)) ^ 2))
          = ∫⁻ x, ENNReal.ofReal (F m x) ∂ν := by
              simp [F, Dφ, pderiv]
      _ = ENNReal.ofReal (∫ x, F m x ∂ν) := (hF_lintegral m).symm
      _ < ENNReal.ofReal eta := (ENNReal.ofReal_lt_ofReal_iff heta).mpr hm
  /- @proof-region region.target-node.session.47010b45c3af9e2f end -/

end Statlib.Imported

