import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_43381348_9e607e1b_32f2f28f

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
theorem lipschitz_compact_support_integration_by_parts_4435a63f : ∀ (d n : ℕ)
    (K : (Fin n → DataSpace d) → ℝ)
    (hK_lip : LocallyLipschitz K)
    (hK_cs : HasCompactSupport K)
    (DK : (Fin n → DataSpace d) → (Fin n → DataSpace d))
    (hDK : ∀ᵐ z ∂(Measure.pi (fun _ : Fin n => (volume : Measure (DataSpace d)))),
      ∀ i : Fin n, ∀ a : Fin d,
        DK z i a =
          pderiv (fun y : DataSpace d => K (Function.update z i y)) (z i) a)
    (g : (Fin n → DataSpace d) → ℝ)
    (hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hg_cs : HasCompactSupport g)
    (i : Fin n) (a : Fin d),
    ∫ z, K z * fderiv ℝ g z (Pi.single i (Pi.single a (1 : ℝ) : DataSpace d))
        ∂(Measure.pi (fun _ : Fin n => (volume : Measure (DataSpace d)))) =
      -(∫ z, DK z i a * g z
          ∂(Measure.pi (fun _ : Fin n => (volume : Measure (DataSpace d))))) := by
  /- @proof-region region.target-node.session.be98230279f54882 begin -/
  intro d n K hK_lip hK_cs DK hDK g hg_smooth hg_cs i a
  rcases n with _ | m
  · exact i.elim0
  rcases d with _ | e
  · exact a.elim0
  have hK_cont : Continuous K := hK_lip.continuous
  have hg_cont : Continuous g := hg_smooth.continuous
  have hK_integrable : Integrable K (Measure.pi fun _ : Fin (m + 1) => (volume : Measure (DataSpace (e + 1)))) :=
    hK_cont.integrable_of_hasCompactSupport hK_cs
  have hg_integrable : Integrable g (Measure.pi fun _ : Fin (m + 1) => (volume : Measure (DataSpace (e + 1)))) :=
    hg_cont.integrable_of_hasCompactSupport hg_cs
  let eOut := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => DataSpace (e + 1)) i
  let eIn := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (e + 1) => ℝ) a
  have hOut : MeasurePreserving eOut
      (Measure.pi fun _ : Fin (m + 1) => (volume : Measure (DataSpace (e + 1))))
      ((volume : Measure (DataSpace (e + 1))).prod
        (Measure.pi fun _ : Fin m => (volume : Measure (DataSpace (e + 1))))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure (DataSpace (e + 1)))) i
  have hIn : MeasurePreserving eIn
      (volume : Measure (DataSpace (e + 1)))
      ((volume : Measure ℝ).prod
        (Measure.pi fun _ : Fin e => (volume : Measure ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (e + 1) => (volume : Measure ℝ)) a
  have hfderiv_cs : HasCompactSupport (fderiv ℝ g) := hg_cs.fderiv ℝ
  let E : Fin (m + 1) → DataSpace (e + 1) :=
    Pi.single i (Pi.single a (1 : ℝ) : DataSpace (e + 1))
  let zOf (v : Fin m → DataSpace (e + 1)) (w : Fin e → ℝ) (t : ℝ) :
      Fin (m + 1) → DataSpace (e + 1) :=
    eOut.symm (eIn.symm (t, w), v)
  let F1 : (Fin (m + 1) → DataSpace (e + 1)) → ℝ :=
    fun z => K z * fderiv ℝ g z E
  let F2 : (Fin (m + 1) → DataSpace (e + 1)) → ℝ :=
    fun z => DK z i a * g z
  let G1 (v : Fin m → DataSpace (e + 1)) (w : Fin e → ℝ) (t : ℝ) : ℝ :=
    F1 (zOf v w t)
  let G2 (v : Fin m → DataSpace (e + 1)) (w : Fin e → ℝ) (t : ℝ) : ℝ :=
    F2 (zOf v w t)
  have hInt1 : Integrable F1 (Measure.pi fun _ : Fin (m + 1) => (volume : Measure (DataSpace (e + 1)))) := by
    have hFderiv_cont : Continuous (fderiv ℝ g) := hg_smooth.continuous_fderiv (by simp)
    have hE_cont : Continuous (fun z : Fin (m + 1) → DataSpace (e + 1) => fderiv ℝ g z E) :=
      hFderiv_cont.clm_apply continuous_const
    have hF1_cont : Continuous F1 := hK_cont.mul hE_cont
    have hF1_cs : HasCompactSupport F1 := hK_cs.mul_right
    exact hF1_cont.integrable_of_hasCompactSupport hF1_cs
  let T : Set (Fin (m + 1) → DataSpace (e + 1)) := tsupport K
  let S : Set (Fin (m + 1) → DataSpace (e + 1)) := Metric.cthickening (1 : ℝ) T
  let U : Set (Fin (m + 1) → DataSpace (e + 1)) := Metric.thickening (1 : ℝ) T
  have hT_compact : IsCompact T := hK_cs
  have hS_compact : IsCompact S := hT_compact.cthickening
  obtain ⟨CK, hCK⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS_compact
      (hK_lip.locallyLipschitzOn (s := S))
  obtain ⟨F, hF_lip, hKF_S⟩ := hCK.extend_real
  have hU_sub_S : U ⊆ S := Metric.thickening_subset_cthickening 1 T
  have hKF_U : Set.EqOn K F U := hKF_S.mono hU_sub_S
  obtain ⟨sR, hsR_count, hsR_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Fin (m + 1) → DataSpace (e + 1))
  have hsphere : Metric.sphere (0 : Fin (m + 1) → DataSpace (e + 1)) 1 ⊆ closure sR := by
    rw [hsR_dense.closure_eq]
    exact Set.subset_univ _
  have hF_lip_ae : ∀ᵐ z ∂(Measure.pi fun _ : Fin (m + 1) =>
      (volume : Measure (DataSpace (e + 1)))),
      ∃ L : (Fin (m + 1) → DataSpace (e + 1)) →L[ℝ] ℝ,
        ∀ v ∈ sR, HasLineDerivAt ℝ F (L v) z v :=
    hF_lip.ae_exists_fderiv_of_countable (μ := Measure.pi fun _ : Fin (m + 1) =>
      (volume : Measure (DataSpace (e + 1)))) (s := sR) hsR_count
  have hF_ae_diff : ∀ᵐ z ∂(Measure.pi fun _ : Fin (m + 1) =>
      (volume : Measure (DataSpace (e + 1)))), HasFDerivAt F (fderiv ℝ F z) z := by
    filter_upwards [hF_lip_ae] with z hz
    rcases hz with ⟨L, hL⟩
    have hFd : HasFDerivAt F L z :=
      hF_lip.hasFDerivAt_of_hasLineDerivAt_of_closure hsphere hL
    simpa [hFd.fderiv] using hFd
  have hK_ae_diff : ∀ᵐ z ∂(Measure.pi fun _ : Fin (m + 1) =>
      (volume : Measure (DataSpace (e + 1)))), HasFDerivAt K (fderiv ℝ K z) z := by
    filter_upwards [hF_ae_diff] with z hzF
    by_cases hzU : z ∈ U
    · have hEq : K =ᶠ[nhds z] F := by
        filter_upwards [Metric.isOpen_thickening.mem_nhds hzU] with y hy
        exact hKF_U hy
      have hKdF : HasFDerivAt K (fderiv ℝ F z) z := hzF.congr_of_eventuallyEq hEq
      simpa [hKdF.fderiv] using hKdF
    · have hK_eq_zero : K =ᶠ[nhds z] (fun _ => (0 : ℝ)) := by
        filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
        by_contra hyK
        have hyT : y ∈ T := subset_closure (by simpa [Function.mem_support] using hyK)
        have hdist_ge : (1 : ℝ) ≤ dist z y := by
          by_contra hlt
          apply hzU
          change z ∈ Metric.thickening (1 : ℝ) T
          rw [Metric.mem_thickening_iff]
          exact ⟨y, hyT, lt_of_not_ge hlt⟩
        have hdist_lt : dist y z < (1 / 2 : ℝ) := Metric.mem_ball.mp hy
        rw [dist_comm] at hdist_lt
        linarith
      have hKd0 : HasFDerivAt K (0 : (Fin (m + 1) → DataSpace (e + 1)) →L[ℝ] ℝ) z :=
        (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hK_eq_zero
      simpa [hKd0.fderiv] using hKd0
  let blockLin : DataSpace (e + 1) →ₗ[ℝ] (Fin (m + 1) → DataSpace (e + 1)) :=
    { toFun := fun y => Function.update (0 : Fin (m + 1) → DataSpace (e + 1)) i y
      map_add' := by
        intro y₁ y₂
        ext j
        by_cases hj : j = i <;> simp [Function.update, hj]
      map_smul' := by
        intro c y
        ext j
        by_cases hj : j = i <;> simp [Function.update, hj] }
  let blockCLM : DataSpace (e + 1) →L[ℝ] (Fin (m + 1) → DataSpace (e + 1)) :=
    LinearMap.toContinuousLinearMap blockLin
  have hins_deriv : ∀ z : Fin (m + 1) → DataSpace (e + 1),
      HasFDerivAt (fun y : DataSpace (e + 1) => Function.update z i y) blockCLM (z i) := by
    intro z
    have hlin : HasFDerivAt (fun y : DataSpace (e + 1) => blockCLM (y - z i)) blockCLM (z i) :=
      blockCLM.hasFDerivAt.comp (z i) ((hasFDerivAt_id (z i)).sub_const (z i))
    have hlin' : HasFDerivAt
        (fun y : DataSpace (e + 1) => z + blockCLM (y - z i)) blockCLM (z i) :=
      hlin.const_add z
    convert hlin' using 1
    ext y j
    by_cases hj : j = i
    · subst hj
      simp [blockCLM, blockLin, Function.update]
    · simp [blockCLM, blockLin, Function.update, hj]
  have hblock_single : blockCLM (Pi.single a (1 : ℝ) : DataSpace (e + 1)) = E := by
    ext j
    by_cases hj : j = i <;> simp [E, blockCLM, blockLin, Function.update, Pi.single, hj]
  have hpderiv_eq : ∀ (z : Fin (m + 1) → DataSpace (e + 1))
      (L : (Fin (m + 1) → DataSpace (e + 1)) →L[ℝ] ℝ), HasFDerivAt K L z →
      pderiv (fun y : DataSpace (e + 1) => K (Function.update z i y)) (z i) a = L E := by
    intro z L hL
    have hL' : HasFDerivAt K L (Function.update z i (z i)) := by simpa using hL
    have hslice : HasFDerivAt (fun y : DataSpace (e + 1) => K (Function.update z i y))
        (L.comp blockCLM) (z i) :=
      hL'.comp (z i) (hins_deriv z)
    have hp : pderiv (fun y : DataSpace (e + 1) => K (Function.update z i y)) (z i) a =
        (L.comp blockCLM) (Pi.single a (1 : ℝ) : DataSpace (e + 1)) := by
      show fderiv ℝ (fun y : DataSpace (e + 1) => K (Function.update z i y)) (z i)
        (Pi.single a (1 : ℝ) : DataSpace (e + 1)) = _
      rw [hslice.fderiv]
    rw [hp, ContinuousLinearMap.comp_apply, hblock_single]
  have hDK_ae_fderiv : ∀ᵐ z ∂(Measure.pi fun _ : Fin (m + 1) =>
      (volume : Measure (DataSpace (e + 1)))),
      DK z i a = fderiv ℝ K z E := by
    filter_upwards [hDK, hK_ae_diff] with z hzDK hzK
    rw [hzDK i a]
    exact hpderiv_eq z (fderiv ℝ K z) hzK
  let μV : Measure (Fin m → DataSpace (e + 1)) :=
    Measure.pi fun _ : Fin m => (volume : Measure (DataSpace (e + 1)))
  let μW : Measure (Fin e → ℝ) :=
    Measure.pi fun _ : Fin e => (volume : Measure ℝ)
  have hInt2 : Integrable F2 (Measure.pi fun _ : Fin (m + 1) => (volume : Measure (DataSpace (e + 1)))) := by
    have hfderiv_K_bound : ∀ z : Fin (m + 1) → DataSpace (e + 1),
        ‖fderiv ℝ K z E‖ ≤ (CK : ℝ) * ‖E‖ := by
      intro z
      have hnorm : ‖fderiv ℝ K z‖ ≤ (CK : ℝ) := by
        by_cases hzU : z ∈ U
        · have hEq : K =ᶠ[nhds z] F := by
            filter_upwards [Metric.isOpen_thickening.mem_nhds hzU] with y hy
            exact hKF_U hy
          rw [hEq.fderiv_eq]
          exact norm_fderiv_le_of_lipschitz ℝ hF_lip
        · have hK_eq_zero : K =ᶠ[nhds z] (fun _ => (0 : ℝ)) := by
            filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
            by_contra hyK
            have hyT : y ∈ T := subset_closure (by simpa [Function.mem_support] using hyK)
            have hdist_ge : (1 : ℝ) ≤ dist z y := by
              by_contra hlt
              apply hzU
              change z ∈ Metric.thickening (1 : ℝ) T
              rw [Metric.mem_thickening_iff]
              exact ⟨y, hyT, lt_of_not_ge hlt⟩
            have hdist_lt : dist y z < (1 / 2 : ℝ) := Metric.mem_ball.mp hy
            rw [dist_comm] at hdist_lt
            linarith
          have hfd : fderiv ℝ K z = 0 := by
            rw [hK_eq_zero.fderiv_eq]
            simp
          rw [hfd]
          simp
      calc ‖fderiv ℝ K z E‖ ≤ ‖fderiv ℝ K z‖ * ‖E‖ :=
            ContinuousLinearMap.le_opNorm (fderiv ℝ K z) E
        _ ≤ (CK : ℝ) * ‖E‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg E)
    let F2' : (Fin (m + 1) → DataSpace (e + 1)) → ℝ := fun z => fderiv ℝ K z E * g z
    have hF2'_int : Integrable F2' (Measure.pi fun _ : Fin (m + 1) =>
        (volume : Measure (DataSpace (e + 1)))) := by
      have hF2'_meas : AEStronglyMeasurable F2' (Measure.pi fun _ : Fin (m + 1) =>
          (volume : Measure (DataSpace (e + 1)))) := by
        have hmeas_fd : Measurable (fun z : Fin (m + 1) → DataSpace (e + 1) =>
            fderiv ℝ K z E) :=
          (ContinuousLinearMap.apply ℝ ℝ E).continuous.measurable.comp (measurable_fderiv ℝ K)
        have hmeas_mul : Measurable F2' := by
          simpa [F2'] using hmeas_fd.mul hg_cont.measurable
        exact hmeas_mul.aestronglyMeasurable
      have hF2'_bound : ∀ᵐ z ∂(Measure.pi fun _ : Fin (m + 1) =>
          (volume : Measure (DataSpace (e + 1)))),
          ‖F2' z‖ ≤ ((CK : ℝ) * ‖E‖) * ‖g z‖ := by
        filter_upwards with z
        rw [show F2' z = fderiv ℝ K z E * g z by rfl, norm_mul]
        exact mul_le_mul_of_nonneg_right (hfderiv_K_bound z) (norm_nonneg _)
      have hdom : Integrable (fun z : Fin (m + 1) → DataSpace (e + 1) =>
          ((CK : ℝ) * ‖E‖) * ‖g z‖) (Measure.pi fun _ : Fin (m + 1) =>
            (volume : Measure (DataSpace (e + 1)))) :=
        hg_integrable.norm.const_mul ((CK : ℝ) * ‖E‖)
      exact Integrable.mono' hdom hF2'_meas hF2'_bound
    have hF2_eq : F2 =ᵐ[Measure.pi fun _ : Fin (m + 1) =>
        (volume : Measure (DataSpace (e + 1)))] F2' := by
      filter_upwards [hDK_ae_fderiv] with z hz
      simp [F2, F2', hz]
    exact hF2'_int.congr hF2_eq.symm
  have hIter1 :
      ∫ z, F1 z ∂(Measure.pi fun _ : Fin (m + 1) => (volume : Measure (DataSpace (e + 1)))) =
        ∫ v, (∫ w, (∫ t, G1 v w t ∂(volume : Measure ℝ)) ∂μW) ∂μV := by
    let μX : Measure (Fin (m + 1) → DataSpace (e + 1)) :=
      Measure.pi fun _ : Fin (m + 1) => (volume : Measure (DataSpace (e + 1)))
    let F1o : DataSpace (e + 1) × (Fin m → DataSpace (e + 1)) → ℝ :=
      fun p => F1 (eOut.symm p)
    have hF1o_int : Integrable F1o ((volume : Measure (DataSpace (e + 1))).prod μV) := by
      have h := (hOut.symm.integrable_comp (g := F1) hInt1.aestronglyMeasurable).mpr hInt1
      simpa [F1o, μV] using h
    have hOut_eq : (∫ z, F1 z ∂μX) =
        ∫ p : DataSpace (e + 1) × (Fin m → DataSpace (e + 1)), F1o p
          ∂((volume : Measure (DataSpace (e + 1))).prod μV) := by
      have h := hOut.integral_comp' F1o
      simpa [F1o, μX, μV] using h
    calc
      (∫ z, F1 z ∂μX) =
          ∫ p : DataSpace (e + 1) × (Fin m → DataSpace (e + 1)), F1o p
            ∂((volume : Measure (DataSpace (e + 1))).prod μV) := hOut_eq
      _ = ∫ v : Fin m → DataSpace (e + 1),
            (∫ u : DataSpace (e + 1), F1o (u, v) ∂(volume : Measure (DataSpace (e + 1))))
            ∂μV := integral_prod_symm F1o hF1o_int
      _ = ∫ v : Fin m → DataSpace (e + 1),
            (∫ w, (∫ t, G1 v w t ∂(volume : Measure ℝ)) ∂μW) ∂μV := by
        apply integral_congr_ae
        filter_upwards [Integrable.prod_left_ae hF1o_int] with v hv
        let H : ℝ × (Fin e → ℝ) → ℝ := fun p =>
          F1 (eOut.symm (eIn.symm p, v))
        have hfun_meas : AEStronglyMeasurable
            (fun u : DataSpace (e + 1) => F1o (u, v))
            (volume : Measure (DataSpace (e + 1))) := hv.aestronglyMeasurable
        have hH_meas : AEStronglyMeasurable H ((volume : Measure ℝ).prod μW) := by
          have h := hfun_meas.comp_measurePreserving hIn.symm
          simpa [H, F1o, Function.comp_def] using h
        have hH_int : Integrable H ((volume : Measure ℝ).prod μW) := by
          have h := (hIn.symm.integrable_comp (g := fun u : DataSpace (e + 1) =>
              F1o (u, v)) hfun_meas).mpr hv
          simpa [H, F1o, Function.comp_def] using h
        calc
          (∫ u : DataSpace (e + 1), F1o (u, v) ∂(volume : Measure (DataSpace (e + 1)))) =
              ∫ p : ℝ × (Fin e → ℝ), H p
                ∂((volume : Measure ℝ).prod μW) := by
            have h := hIn.integral_comp' (fun p : ℝ × (Fin e → ℝ) =>
              F1 (eOut.symm (eIn.symm p, v)))
            simpa [H, F1o] using h
          _ = ∫ w : Fin e → ℝ,
                (∫ t : ℝ, G1 v w t ∂(volume : Measure ℝ)) ∂μW := by
            have h := integral_prod_symm H hH_int
            simpa [H, G1, zOf] using h
  have hIter2 :
      ∫ z, F2 z ∂(Measure.pi fun _ : Fin (m + 1) => (volume : Measure (DataSpace (e + 1)))) =
        ∫ v, (∫ w, (∫ t, G2 v w t ∂(volume : Measure ℝ)) ∂μW) ∂μV := by
    let μX : Measure (Fin (m + 1) → DataSpace (e + 1)) :=
      Measure.pi fun _ : Fin (m + 1) => (volume : Measure (DataSpace (e + 1)))
    let F2o : DataSpace (e + 1) × (Fin m → DataSpace (e + 1)) → ℝ :=
      fun p => F2 (eOut.symm p)
    have hF2o_int : Integrable F2o ((volume : Measure (DataSpace (e + 1))).prod μV) := by
      have h := (hOut.symm.integrable_comp (g := F2) hInt2.aestronglyMeasurable).mpr hInt2
      simpa [F2o, μV] using h
    have hOut_eq : (∫ z, F2 z ∂μX) =
        ∫ p : DataSpace (e + 1) × (Fin m → DataSpace (e + 1)), F2o p
          ∂((volume : Measure (DataSpace (e + 1))).prod μV) := by
      have h := hOut.integral_comp' F2o
      simpa [F2o, μX, μV] using h
    calc
      (∫ z, F2 z ∂μX) =
          ∫ p : DataSpace (e + 1) × (Fin m → DataSpace (e + 1)), F2o p
            ∂((volume : Measure (DataSpace (e + 1))).prod μV) := hOut_eq
      _ = ∫ v : Fin m → DataSpace (e + 1),
            (∫ u : DataSpace (e + 1), F2o (u, v) ∂(volume : Measure (DataSpace (e + 1))))
            ∂μV := integral_prod_symm F2o hF2o_int
      _ = ∫ v : Fin m → DataSpace (e + 1),
            (∫ w, (∫ t, G2 v w t ∂(volume : Measure ℝ)) ∂μW) ∂μV := by
        apply integral_congr_ae
        filter_upwards [Integrable.prod_left_ae hF2o_int] with v hv
        let H : ℝ × (Fin e → ℝ) → ℝ := fun p =>
          F2 (eOut.symm (eIn.symm p, v))
        have hfun_meas : AEStronglyMeasurable
            (fun u : DataSpace (e + 1) => F2o (u, v))
            (volume : Measure (DataSpace (e + 1))) := hv.aestronglyMeasurable
        have hH_meas : AEStronglyMeasurable H ((volume : Measure ℝ).prod μW) := by
          have h := hfun_meas.comp_measurePreserving hIn.symm
          simpa [H, F2o, Function.comp_def] using h
        have hH_int : Integrable H ((volume : Measure ℝ).prod μW) := by
          have h := (hIn.symm.integrable_comp (g := fun u : DataSpace (e + 1) =>
              F2o (u, v)) hfun_meas).mpr hv
          simpa [H, F2o, Function.comp_def] using h
        calc
          (∫ u : DataSpace (e + 1), F2o (u, v) ∂(volume : Measure (DataSpace (e + 1)))) =
              ∫ p : ℝ × (Fin e → ℝ), H p
                ∂((volume : Measure ℝ).prod μW) := by
            have h := hIn.integral_comp' (fun p : ℝ × (Fin e → ℝ) =>
              F2 (eOut.symm (eIn.symm p, v)))
            simpa [H, F2o] using h
          _ = ∫ w : Fin e → ℝ,
                (∫ t : ℝ, G2 v w t ∂(volume : Measure ℝ)) ∂μW := by
            have h := integral_prod_symm H hH_int
            simpa [H, G2, zOf] using h
  have hzOf_affine : ∀ (v : Fin m → DataSpace (e + 1)) (w : Fin e → ℝ) (t s : ℝ),
      zOf v w s = zOf v w t + (s - t) • E := by
    intro v w t s
    funext j b
    by_cases hj : j = i
    · subst hj
      by_cases hb : b = a
      · subst hb
        simp [zOf, eOut, eIn, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, Fin.insertNth, Function.update, Pi.single, E]
      · rcases Fin.exists_succAbove_eq hb with ⟨k, hk⟩
        rw [← hk]
        simp [zOf, eOut, eIn, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove,
          Function.update, Pi.single, E]
    · rcases Fin.exists_succAbove_eq hj with ⟨k, hk⟩
      rw [← hk]
      simp [zOf, eOut, eIn, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove,
        Function.update, Pi.single, E]
  have hzOf_coord : ∀ (v : Fin m → DataSpace (e + 1)) (w : Fin e → ℝ) (t : ℝ),
      zOf v w t i a = t := by
    intro v w t
    have h := congrArg (fun z : Fin (m + 1) → DataSpace (e + 1) => z i a) (hzOf_affine v w 0 t)
    simpa [zOf, eOut, eIn, E, Pi.single, Function.update,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same] using h
  have hzOf_contdiff_top : ∀ (v : Fin m → DataSpace (e + 1)) (w : Fin e → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => zOf v w s) := by
    intro v w
    have hEq : (fun s : ℝ => zOf v w s) = (fun s : ℝ => zOf v w 0 + s • E) := by
      funext s
      simpa using hzOf_affine v w 0 s
    rw [hEq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hzOf_loc : ∀ (v : Fin m → DataSpace (e + 1)) (w : Fin e → ℝ),
      LocallyLipschitz (fun s : ℝ => zOf v w s) := by
    intro v w
    have hEq : (fun s : ℝ => zOf v w s) = (fun s : ℝ => zOf v w 0 + s • E) := by
      funext s
      simpa using hzOf_affine v w 0 s
    rw [hEq]
    have hConstE : ContDiff ℝ (1 : WithTop ℕ∞) (fun _ : ℝ => E) := contDiff_const
    have hId : ContDiff ℝ (1 : WithTop ℕ∞) (fun s : ℝ => s) := contDiff_id
    have hConstZ : ContDiff ℝ (1 : WithTop ℕ∞) (fun _ : ℝ => zOf v w 0) := contDiff_const
    exact (hConstZ.add (hId.smul hConstE)).locallyLipschitz
  have hSlice_cs : ∀ (f : (Fin (m + 1) → DataSpace (e + 1)) → ℝ), HasCompactSupport f →
      ∀ (v : Fin m → DataSpace (e + 1)) (w : Fin e → ℝ),
        HasCompactSupport (fun t : ℝ => f (zOf v w t)) := by
    intro f hf v w
    have hf_comp : IsCompact (tsupport f) := hf
    obtain ⟨C, hC⟩ := hf_comp.isBounded.exists_norm_le
    have hsupp_sub : Function.support (fun t : ℝ => f (zOf v w t)) ⊆
        Metric.closedBall (0 : ℝ) C := by
      intro t ht
      have hfz : f (zOf v w t) ≠ 0 := by simpa [Function.mem_support] using ht
      have hzT : zOf v w t ∈ tsupport f :=
        subset_closure (by simpa [Function.mem_support] using hfz)
      have hznorm : ‖zOf v w t‖ ≤ C := hC _ hzT
      have h1 : ‖zOf v w t i‖ ≤ ‖zOf v w t‖ := norm_le_pi_norm _ i
      have h2 : ‖zOf v w t i a‖ ≤ ‖zOf v w t i‖ := norm_le_pi_norm _ a
      have h3 : ‖zOf v w t i a‖ = |t| := by
        rw [hzOf_coord v w t]
        exact Real.norm_eq_abs t
      have habs : |t| ≤ C := by
        rw [← h3]
        exact le_trans h2 (le_trans h1 hznorm)
      rw [Metric.mem_closedBall]
      simpa [Real.dist_eq] using habs
    have htsupp_sub : tsupport (fun t : ℝ => f (zOf v w t)) ⊆
        Metric.closedBall (0 : ℝ) C :=
      closure_minimal hsupp_sub Metric.isClosed_closedBall
    exact IsCompact.of_isClosed_subset (ProperSpace.isCompact_closedBall (0 : ℝ) C)
      isClosed_closure htsupp_sub
  have hzOf_deriv : ∀ (v : Fin m → DataSpace (e + 1)) (w : Fin e → ℝ) (t : ℝ),
      HasDerivAt (fun s => zOf v w s) E t := by
    intro v w t
    have hlin0 : HasDerivAt (fun s : ℝ => (s - t) • E) (1 • E) t := by
      simpa using ((hasDerivAt_id t).sub_const t).smul_const E
    have hlin : HasDerivAt (fun s : ℝ => zOf v w t + (s - t) • E) E t := by
      simpa using hlin0.const_add (zOf v w t)
    have hEq : (fun s => zOf v w s) = (fun s => zOf v w t + (s - t) • E) := by
      funext s
      exact hzOf_affine v w t s
    rw [hEq]
    exact hlin
  have hG1_eq : ∀ (v : Fin m → DataSpace (e + 1)) (w : Fin e → ℝ) (t : ℝ),
      G1 v w t = K (zOf v w t) * deriv (fun s => g (zOf v w s)) t := by
    intro v w t
    have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by simp)
    have hg_has : HasFDerivAt g (fderiv ℝ g (zOf v w t)) (zOf v w t) :=
      (hg_diff (zOf v w t)).hasFDerivAt
    have hcomp : HasDerivAt (fun s => g (zOf v w s))
        (fderiv ℝ g (zOf v w t) E) t :=
      hg_has.comp_hasDerivAt t (hzOf_deriv v w t)
    simp [G1, F1, hcomp.deriv]
  have hChild : ∀ᵐ v ∂μV, ∀ᵐ w ∂μW,
      (∫ t, G1 v w t ∂(volume : Measure ℝ)) =
        -(∫ t, G2 v w t ∂(volume : Measure ℝ)) := by
    have hP_ae : ∀ᵐ z ∂(Measure.pi fun _ : Fin (m + 1) =>
        (volume : Measure (DataSpace (e + 1)))),
        HasFDerivAt K (fderiv ℝ K z) z ∧ DK z i a = fderiv ℝ K z E := by
      filter_upwards [hK_ae_diff, hDK_ae_fderiv] with z hz1 hz2
      exact ⟨hz1, hz2⟩
    have hP_out : ∀ᵐ p ∂((volume : Measure (DataSpace (e + 1))).prod μV),
        HasFDerivAt K (fderiv ℝ K (eOut.symm p)) (eOut.symm p) ∧
          DK (eOut.symm p) i a = fderiv ℝ K (eOut.symm p) E :=
      hOut.symm.quasiMeasurePreserving.ae hP_ae
    have hswapOut := (Measure.measurePreserving_swap (μ := μV)
      (ν := (volume : Measure (DataSpace (e + 1)))))
    have hP_out_swap : ∀ᵐ q ∂(μV.prod (volume : Measure (DataSpace (e + 1)))),
        HasFDerivAt K (fderiv ℝ K (eOut.symm (q.2, q.1))) (eOut.symm (q.2, q.1)) ∧
          DK (eOut.symm (q.2, q.1)) i a =
            fderiv ℝ K (eOut.symm (q.2, q.1)) E := by
      simpa [Function.comp_def] using hswapOut.quasiMeasurePreserving.ae hP_out
    have hP_v : ∀ᵐ v ∂μV, ∀ᵐ u ∂(volume : Measure (DataSpace (e + 1))),
        HasFDerivAt K (fderiv ℝ K (eOut.symm (u, v))) (eOut.symm (u, v)) ∧
          DK (eOut.symm (u, v)) i a =
            fderiv ℝ K (eOut.symm (u, v)) E := by
      exact Measure.ae_ae_of_ae_prod hP_out_swap
    filter_upwards [hP_v] with v hv
    have hP_in : ∀ᵐ p ∂((volume : Measure ℝ).prod μW),
        HasFDerivAt K (fderiv ℝ K (eOut.symm (eIn.symm p, v)))
            (eOut.symm (eIn.symm p, v)) ∧
          DK (eOut.symm (eIn.symm p, v)) i a =
            fderiv ℝ K (eOut.symm (eIn.symm p, v)) E :=
      hIn.symm.quasiMeasurePreserving.ae hv
    have hswapW := (Measure.measurePreserving_swap (μ := μW)
      (ν := (volume : Measure ℝ)))
    have hP_in_swap : ∀ᵐ q ∂(μW.prod (volume : Measure ℝ)),
        HasFDerivAt K (fderiv ℝ K (eOut.symm (eIn.symm (q.2, q.1), v)))
            (eOut.symm (eIn.symm (q.2, q.1), v)) ∧
          DK (eOut.symm (eIn.symm (q.2, q.1), v)) i a =
            fderiv ℝ K (eOut.symm (eIn.symm (q.2, q.1), v)) E := by
      simpa [Function.comp_def] using hswapW.quasiMeasurePreserving.ae hP_in
    have hP_wt : ∀ᵐ w ∂μW, ∀ᵐ t ∂(volume : Measure ℝ),
        HasFDerivAt K (fderiv ℝ K (eOut.symm (eIn.symm (t, w), v)))
            (eOut.symm (eIn.symm (t, w), v)) ∧
          DK (eOut.symm (eIn.symm (t, w), v)) i a =
            fderiv ℝ K (eOut.symm (eIn.symm (t, w), v)) E :=
      Measure.ae_ae_of_ae_prod hP_in_swap
    filter_upwards [hP_wt] with w hw
    let sliceK : ℝ → ℝ := fun t => K (zOf v w t)
    let sliceDK : ℝ → ℝ := fun t => DK (zOf v w t) i a
    let sliceG : ℝ → ℝ := fun t => g (zOf v w t)
    have hh_lip : LocallyLipschitz sliceK := hK_lip.comp (hzOf_loc v w)
    have hh_cs : HasCompactSupport sliceK := hSlice_cs K hK_cs v w
    have hφ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) sliceG :=
      hg_smooth.comp (hzOf_contdiff_top v w)
    have hφ_cs : HasCompactSupport sliceG := hSlice_cs g hg_cs v w
    have hderiv : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt sliceK (sliceDK t) t := by
      filter_upwards [hw] with t ht
      rcases ht with ⟨hKd, hDKd⟩
      have hcomp := hKd.comp_hasDerivAt t (hzOf_deriv v w t)
      have hcomp' : HasDerivAt sliceK (fderiv ℝ K (zOf v w t) E) t := by
        simpa [sliceK] using hcomp
      change HasDerivAt sliceK (DK (eOut.symm (eIn.symm (t, w), v)) i a) t
      rw [hDKd]
      exact hcomp'
    have hline := one_dim_lipschitz_ibp_9e607e1b sliceK sliceDK sliceG
      hh_lip hh_cs hφ_smooth hφ_cs hderiv
    rcases hline with ⟨_, _, _, _, _, hEqLine⟩
    have hG1_fun : (fun t : ℝ => G1 v w t) =
        (fun t : ℝ => sliceK t * deriv sliceG t) := by
      funext t
      simpa [sliceK, sliceG] using hG1_eq v w t
    have hG2_fun : (fun t : ℝ => G2 v w t) =
        (fun t : ℝ => sliceDK t * sliceG t) := by
      funext t
      rfl
    rw [hG1_fun, hG2_fun]
    exact hEqLine
  have hFinalIter :
      (∫ v, (∫ w, (∫ t, G1 v w t ∂(volume : Measure ℝ)) ∂μW) ∂μV) =
        -(∫ v, (∫ w, (∫ t, G2 v w t ∂(volume : Measure ℝ)) ∂μW) ∂μV) := by
    have hv : ∀ᵐ v ∂μV,
        (∫ w, (∫ t, G1 v w t ∂(volume : Measure ℝ)) ∂μW) =
          -(∫ w, (∫ t, G2 v w t ∂(volume : Measure ℝ)) ∂μW) := by
      filter_upwards [hChild] with v hv
      calc
        (∫ w, (∫ t, G1 v w t ∂(volume : Measure ℝ)) ∂μW) =
            ∫ w, -(∫ t, G2 v w t ∂(volume : Measure ℝ)) ∂μW := by
          exact integral_congr_ae hv
        _ = -(∫ w, (∫ t, G2 v w t ∂(volume : Measure ℝ)) ∂μW) := by
          exact integral_neg (fun w => (∫ t, G2 v w t ∂(volume : Measure ℝ)))
    calc
      (∫ v, (∫ w, (∫ t, G1 v w t ∂(volume : Measure ℝ)) ∂μW) ∂μV) =
          ∫ v, -(∫ w, (∫ t, G2 v w t ∂(volume : Measure ℝ)) ∂μW) ∂μV := by
        exact integral_congr_ae hv
      _ = -(∫ v, (∫ w, (∫ t, G2 v w t ∂(volume : Measure ℝ)) ∂μW) ∂μV) := by
        exact integral_neg (fun v => (∫ w, (∫ t, G2 v w t ∂(volume : Measure ℝ)) ∂μW))
  change (∫ z, F1 z ∂(Measure.pi fun _ : Fin (m + 1) =>
      (volume : Measure (DataSpace (e + 1))))) =
    -(∫ z, F2 z ∂(Measure.pi fun _ : Fin (m + 1) =>
      (volume : Measure (DataSpace (e + 1)))))
  calc
    (∫ z, F1 z ∂(Measure.pi fun _ : Fin (m + 1) =>
        (volume : Measure (DataSpace (e + 1))))) =
      ∫ v, (∫ w, (∫ t, G1 v w t ∂(volume : Measure ℝ)) ∂μW) ∂μV := hIter1
    _ = -(∫ v, (∫ w, (∫ t, G2 v w t ∂(volume : Measure ℝ)) ∂μW) ∂μV) := hFinalIter
    _ = -(∫ z, F2 z ∂(Measure.pi fun _ : Fin (m + 1) =>
        (volume : Measure (DataSpace (e + 1))))) := by rw [hIter2]
  /- @proof-region region.target-node.session.be98230279f54882 end -/

end Statlib.Imported

