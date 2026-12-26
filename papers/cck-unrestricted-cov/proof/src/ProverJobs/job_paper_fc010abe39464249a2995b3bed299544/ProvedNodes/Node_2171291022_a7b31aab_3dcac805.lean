import Statlib.HighDim.MatrixCompletion.TangentRankoneVectorization
import Lean
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Vocabulary
import ProverJobs.job_paper_fc010abe39464249a2995b3bed299544.Base

namespace PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PairedDerivatives then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PairedDerivatives))
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives
open scoped Matrix.Norms.Elementwise

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
open _root_.PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives in

set_option autoImplicit false in
theorem trace_weight_conditional_gaussian_average_a7b31aab : ∀ {Ω : Type*} [mOmega : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (r : ℕ) (hr : 1 ≤ r)
    (H A : MeasurableSpace Ω) (hH : H ≤ mOmega) (hA : A ≤ mOmega)
    (V G : Ω → Support r)
    (hV : @Measurable Ω (Support r) H inferInstance V)
    (hG : @Measurable Ω (Support r) mOmega inferInstance G)
    (hIndep : @Indep Ω (H ⊔ A) (MeasurableSpace.comap G inferInstance) mOmega P)
    (hCond : ∀ (Y : Ω → ℝ), @Measurable Ω ℝ A inferInstance Y →
      Integrable Y P →
      condExp (H ⊔ MeasurableSpace.comap G inferInstance) P Y =ᵐ[P] condExp H P Y)
    (B : Ω → Matrix (Fin r) (Fin r) ℝ)
    (hB : @Measurable Ω (Matrix (Fin r) (Fin r) ℝ) A inferInstance B)
    (hBint : Integrable B P)
    (D : Support r → Matrix (Fin r) (Fin r) ℝ)
    (hD : Measurable D)
    (hDint : Integrable D (@Measure.map Ω (Support r) mOmega inferInstance G P))
    (w : Support r × Support r → ℝ) (hw : Measurable w)
    (hw_bound : ∀ z : Support r × Support r, |w z| ≤ 1),
    let gamma : Measure (Support r) := @Measure.map Ω (Support r) mOmega inferInstance G P
    let B_H : Ω → Matrix (Fin r) (Fin r) ℝ := fun omega u v =>
      condExp H P (fun sample => B sample u v) omega
    let K : Support r → Matrix (Fin r) (Fin r) ℝ := fun x =>
      ∫ g, w (x, g) • D g ∂gamma
    let T : Ω → ℝ := fun omega =>
      w (V omega, G omega) * Matrix.trace (D (G omega) * B omega)
    let S : Ω → ℝ := fun omega => Matrix.trace (B_H omega * K (V omega))
    Measurable K ∧
      (∀ x : Support r, ‖K x‖ ≤ ∫ g, ‖D g‖ ∂gamma) ∧
      Integrable T P ∧ Integrable S P ∧
      (∫ omega, T omega ∂P) = (∫ omega, S omega ∂P) ∧
      (∫ omega, |S omega| ∂P) ≤ (∫ omega, |T omega| ∂P) := by
  /- @proof-region region.target-node.session.3c0444c875d2a02d begin -/
  classical
  intro Ω mΩ P hP r hr H A hH hA V G hV hG hIndep hCond B hB hBint D hD hDint w hw hw_bound
  intro γ BH K T S
  let R : MeasurableSpace Ω := MeasurableSpace.comap G inferInstance
  let J : MeasurableSpace Ω := H ⊔ R
  letI : MeasurableSpace Ω := mΩ
  have hR : R ≤ mΩ := hG.comap_le
  have hJ : J ≤ mΩ := sup_le hH hR
  have hG_R : @Measurable Ω (Support r) R inferInstance G := comap_measurable G
  letI : IsProbabilityMeasure γ := by
    dsimp [γ]
    exact Measure.isProbabilityMeasure_map hG.aemeasurable
  let F : Support r × Support r → Matrix (Fin r) (Fin r) ℝ :=
    fun z => w z • D z.2
  have hF : Measurable F := hw.smul (hD.comp measurable_snd)
  have hFs : StronglyMeasurable F := by
    change StronglyMeasurable (fun z : Support r × Support r => (F z : Fin r → Fin r → ℝ))
    exact Measurable.stronglyMeasurable (β := Fin r → Fin r → ℝ) hF
  have hFi (x : Support r) : Integrable (fun g => F (x, g)) γ := by
    apply hDint.mono
    · exact (hFs.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · filter_upwards [] with g
      have he := norm_smul (β := Fin r → Fin r → ℝ) (w (x, g)) (D g)
      rw [Real.norm_eq_abs] at he
      calc
        _ = |w (x, g)| * @norm _ (Matrix.normedAddCommGroup (m := Fin r) (n := Fin r) (α := ℝ)).toNorm (D g) := he
        _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (hw_bound (x, g))
  have hK : Measurable K := by
    change Measurable (fun x : Support r => (K x : Fin r → Fin r → ℝ))
    exact (StronglyMeasurable.integral_prod_right (ν := γ)
      (f := fun x g => (F (x, g) : Fin r → Fin r → ℝ)) hFs).measurable
  let L₀ : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] (Support r →L[ℝ] Support r) :=
    Matrix.toEuclideanCLM.toAlgEquiv.toLinearEquiv.toLinearMap
  let L : (Fin r → Fin r → ℝ) →L[ℝ] (Support r →L[ℝ] Support r) :=
    LinearMap.toContinuousLinearMap L₀
  have hop (M : Matrix (Fin r) (Fin r) ℝ) :
      @norm _ (Statlib.HighDim.MatrixAnalysis.matrixNormedRing r).toNorm M = ‖L M‖ := by
    rfl
  have hKn (x : Support r) : @norm _ (Statlib.HighDim.MatrixAnalysis.matrixNormedRing r).toNorm (K x) ≤
      ∫ g, @norm _ (Statlib.HighDim.MatrixAnalysis.matrixNormedRing r).toNorm (D g) ∂γ := by
    simp only [hop]
    have hLi : Integrable (fun g => L (D g)) γ := L.integrable_comp hDint
    have hLFi : Integrable (fun g => L (F (x, g))) γ := L.integrable_comp (hFi x)
    have hcomm : (∫ g, L (F (x, g)) ∂γ) = L (K x) := L.integral_comp_comm (hFi x)
    rw [← hcomm]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hLFi.norm hLi.norm ?_)
    intro g
    change ‖L (w (x, g) • D g)‖ ≤ ‖L (D g)‖
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw_bound (x, g))
  refine ⟨hK, hKn, ?_⟩
  have hind (Y : Ω → ℝ) (hY : @Measurable Ω ℝ (H ⊔ A) _ Y)
      (d : Support r → ℝ) (hd : Measurable d) : IndepFun Y (d ∘ G) P := by
    change @Indep Ω (MeasurableSpace.comap Y _) (MeasurableSpace.comap (d ∘ G) _) mΩ P
    have hdG := hd.comp hG_R
    exact indep_of_indep_of_le_left (m₂ := MeasurableSpace.comap (d ∘ G) inferInstance)
      (by
        apply ProbabilityTheory.indep_of_indep_of_le_right hIndep
        exact hdG.comap_le) hY.comap_le
  let be (i j : Fin r) : Ω → ℝ := fun ω => B ω i j
  let ce (i j : Fin r) : Ω → ℝ := fun ω => BH ω i j
  let de (i j : Fin r) : Support r → ℝ := fun g => D g i j
  let fe (i j : Fin r) : Support r × Support r → ℝ := fun z => F z i j
  let ke (i j : Fin r) : Support r → ℝ := fun x => K x i j
  let e (i j : Fin r) : (Fin r → Fin r → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℝ) i)
  have hbe (i j : Fin r) : @Measurable Ω ℝ A _ (be i j) := by
    have hm : @Measurable Ω (Fin r → Fin r → ℝ) A _ B := hB
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm)
  have hbei (i j : Fin r) : Integrable (be i j) P := (e i j).integrable_comp hBint
  have hce (i j : Fin r) : @Measurable Ω ℝ H _ (ce i j) := stronglyMeasurable_condExp.measurable
  have hcei (i j : Fin r) : Integrable (ce i j) P := integrable_condExp
  have hde (i j : Fin r) : Measurable (de i j) := by
    have hm : Measurable (fun g => (D g : Fin r → Fin r → ℝ)) := hD
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm)
  have hdei (i j : Fin r) : Integrable (de i j) γ := (e i j).integrable_comp hDint
  have hfe (i j : Fin r) : Measurable (fe i j) := hw.mul ((hde i j).comp measurable_snd)
  have hke (i j : Fin r) (x : Support r) : (∫ g, fe i j (x, g) ∂γ) = ke i j x :=
    (e i j).integral_comp_comm (hFi x)
  have hfeb (i j : Fin r) (x g : Support r) : ‖fe i j (x, g)‖ ≤ ‖de i j g‖ := by
    change ‖w (x, g) * de i j g‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (w (x, g))]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw_bound (x, g))
  have hVG_J : @Measurable Ω (Support r × Support r) J _ (fun ω => (V ω, G ω)) :=
    (hV.mono le_sup_left le_rfl).prodMk (hG_R.mono le_sup_right le_rfl)
  have hterm (i j : Fin r) (Y : Ω → ℝ) (hY : @Measurable Ω ℝ (H ⊔ A) _ Y)
      (hYi : Integrable Y P) : Integrable (fun ω => fe i j (V ω, G ω) * Y ω) P := by
    have hdGi : Integrable (de i j ∘ G) P := (hdei i j).comp_measurable hG
    have hdom := (hind Y hY (de i j) (hde i j)).integrable_mul hYi hdGi
    refine hdom.mono (((hfe i j).comp (hVG_J.mono hJ le_rfl)).mul
      (hY.mono (sup_le hH hA) le_rfl)).aestronglyMeasurable ?_
    filter_upwards [] with ω
    change ‖fe i j (V ω, G ω) * Y ω‖ ≤ ‖Y ω * de i j (G ω)‖
    rw [norm_mul, norm_mul, mul_comm ‖Y ω‖]
    exact mul_le_mul_of_nonneg_right (hfeb i j (V ω) (G ω)) (norm_nonneg _)
  have hpush (i j : Fin r) (Y : Ω → ℝ) (hY : @Measurable Ω ℝ H _ Y)
      (hYi : Integrable Y P) :
      Integrable (fun ω => ke i j (V ω) * Y ω) P ∧
        (∫ ω, fe i j (V ω, G ω) * Y ω ∂P) = ∫ ω, ke i j (V ω) * Y ω ∂P := by
    let U : Ω → Support r × ℝ := fun ω => (V ω, Y ω)
    have hU : @Measurable Ω (Support r × ℝ) H _ U := hV.prodMk hY
    have hUa : @Measurable Ω (Support r × ℝ) mΩ _ U := hU.mono hH le_rfl
    letI : IsProbabilityMeasure (Measure.map U P) := Measure.isProbabilityMeasure_map hUa.aemeasurable
    have hUG : IndepFun U G P := by
      change @Indep Ω (MeasurableSpace.comap U _) R mΩ P
      exact indep_of_indep_of_le_left hIndep (hU.comap_le.trans le_sup_left)
    have hmap : Measure.map (fun ω => (U ω, G ω)) P = (Measure.map U P).prod γ :=
      (indepFun_iff_map_prod_eq_prod_map_map (μ := P) hUa.aemeasurable hG.aemeasurable).mp hUG
    let f : ((Support r × ℝ) × Support r) → ℝ := fun z => fe i j (z.1.1, z.2) * z.1.2
    have hf : Measurable f := ((hfe i j).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (measurable_snd.comp measurable_fst)
    have hfm : Integrable f (Measure.map (fun ω => (U ω, G ω)) P) :=
      (integrable_map_measure hf.aestronglyMeasurable (hUa.prodMk hG).aemeasurable).mpr
        (hterm i j Y (hY.mono le_sup_left le_rfl) hYi)
    have hfp : Integrable f ((Measure.map U P).prod γ) := by
      rw [← hmap]
      exact hfm
    let k : Support r × ℝ → ℝ := fun z => ke i j z.1 * z.2
    have hk_eq (z : Support r × ℝ) : (∫ g, f (z, g) ∂γ) = k z := by
      change (∫ g, fe i j (z.1, g) * z.2 ∂γ) = _
      rw [integral_mul_const, hke]
    have hki : Integrable k (Measure.map U P) := by
      simpa only [hk_eq] using hfp.integral_prod_left
    refine ⟨hki.comp_measurable hUa, ?_⟩
    calc
      _ = ∫ z, f z ∂Measure.map (fun ω => (U ω, G ω)) P :=
        (integral_map (hUa.prodMk hG).aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ z, f z ∂(Measure.map U P).prod γ := by rw [hmap]
      _ = ∫ z, k z ∂Measure.map U P := by rw [integral_prod f hfp]; simp only [hk_eq]
      _ = _ := integral_map hUa.aemeasurable hki.aestronglyMeasurable
  let t (i j : Fin r) : Ω → ℝ := fun ω => fe i j (V ω, G ω) * be j i ω
  let u (i j : Fin r) : Ω → ℝ := fun ω => fe i j (V ω, G ω) * ce j i ω
  let s (i j : Fin r) : Ω → ℝ := fun ω => ke i j (V ω) * ce j i ω
  have hti (i j : Fin r) : Integrable (t i j) P :=
    hterm i j (be j i) ((hbe j i).mono le_sup_right le_rfl) (hbei j i)
  have hsi (i j : Fin r) : Integrable (s i j) P :=
    (hpush i j (ce j i) (hce j i) (hcei j i)).1
  have htu (i j : Fin r) : condExp J P (t i j) =ᵐ[P] u i j := by
    have hfm : @Measurable Ω ℝ J _ (fun ω => fe i j (V ω, G ω)) := (hfe i j).comp hVG_J
    have hp := condExp_mul_of_stronglyMeasurable_left (m := J)
      hfm.stronglyMeasurable (hti i j) (hbei j i)
    refine hp.trans ?_
    filter_upwards [hCond (be j i) (hbe j i) (hbei j i)] with ω hω
    exact congrArg (fun a : ℝ => fe i j (V ω, G ω) * a) hω
  have hst (i j : Fin r) (C : Set Ω) (hC : @MeasurableSet Ω H C) :
      (∫ ω in C, s i j ω ∂P) = ∫ ω in C, t i j ω ∂P := by
    let Y : Ω → ℝ := C.indicator (ce j i)
    have hCY : @Measurable Ω ℝ H _ Y := (hce j i).indicator hC
    have hCa : @MeasurableSet Ω mΩ C := hH C hC
    have hCYi : Integrable Y P := (hcei j i).indicator hCa
    have h := (hpush i j Y hCY hCYi).2
    have h1 : (fun ω => fe i j (V ω, G ω) * Y ω) = C.indicator (u i j) := by
      funext ω
      by_cases hω : ω ∈ C <;> simp [Y, u, hω]
    have h2 : (fun ω => ke i j (V ω) * Y ω) = C.indicator (s i j) := by
      funext ω
      by_cases hω : ω ∈ C <;> simp [Y, s, hω]
    have hus : (∫ ω in C, u i j ω ∂P) = ∫ ω in C, s i j ω ∂P := by
      rw [h1, h2, integral_indicator hCa, integral_indicator hCa] at h
      exact h
    calc
      _ = ∫ ω in C, u i j ω ∂P := hus.symm
      _ = ∫ ω in C, condExp J P (t i j) ω ∂P :=
        integral_congr_ae (ae_restrict_of_ae (htu i j).symm)
      _ = _ := setIntegral_condExp hJ (hti i j) ((le_sup_left : H ≤ J) C hC)
  have hTeq : T = fun ω => ∑ i : Fin r, ∑ j : Fin r, t i j ω := by
    funext ω
    simp only [T, t, fe, F, be, Matrix.trace, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change w (V ω, G ω) * (D (G ω) * B ω) i i = _
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change w (V ω, G ω) * (D (G ω) i j * B ω j i) = (w (V ω, G ω) * D (G ω) i j) * B ω j i
    exact (mul_assoc _ _ _).symm
  have hSeq : S = fun ω => ∑ i : Fin r, ∑ j : Fin r, s i j ω := by
    funext ω
    change Matrix.trace (BH ω * K (V ω)) = _
    rw [Matrix.trace_mul_comm]
    rfl
  have hTi : Integrable T P := by
    rw [hTeq]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hti i j
  have hSi : Integrable S P := by
    rw [hSeq]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hsi i j
  have hSmeas : @Measurable Ω ℝ H _ S := by
    have hkm (i j : Fin r) : Measurable (ke i j) := by
      have hm : Measurable (fun x => (K x : Fin r → Fin r → ℝ)) := hK
      exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm)
    have hs (i j : Fin r) : @Measurable Ω ℝ H _ (s i j) :=
      ((hkm i j).comp hV).mul (hce j i)
    rw [hSeq]
    letI : MeasurableSpace Ω := H
    exact Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hs i j))
  have hset (C : Set Ω) (hC : @MeasurableSet Ω H C) :
      (∫ ω in C, S ω ∂P) = ∫ ω in C, T ω ∂P := by
    have hres (a : Fin r → Fin r → Ω → ℝ) (ha : ∀ i j, Integrable (a i j) P) :
        (∫ ω in C, ∑ i : Fin r, ∑ j : Fin r, a i j ω ∂P) =
          ∑ i : Fin r, ∑ j : Fin r, ∫ ω in C, a i j ω ∂P := by
      rw [integral_finset_sum _ (fun i _ =>
        integrable_finset_sum _ (fun j _ => (ha i j).integrableOn))]
      exact Finset.sum_congr rfl (fun i _ => integral_finset_sum _ (fun j _ => (ha i j).integrableOn))
    rw [hSeq, hTeq, hres s hsi, hres t hti]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hst i j C hC
  have hae : S =ᵐ[P] condExp H P T :=
    ae_eq_condExp_of_forall_setIntegral_eq hH hTi (fun _ _ _ => hSi.integrableOn)
      (fun C hC _ => hset C hC) hSmeas.stronglyMeasurable.aestronglyMeasurable
  refine ⟨hTi, hSi, ?_, ?_⟩
  · exact (integral_condExp (f := T) hH).symm.trans (integral_congr_ae hae.symm)
  · calc
      (∫ ω, |S ω| ∂P) = ∫ ω, |condExp H P T ω| ∂P :=
        integral_congr_ae (hae.fun_comp abs)
      _ ≤ ∫ ω, |T ω| ∂P := integral_abs_condExp_le (m := H) T
  /- @proof-region region.target-node.session.3c0444c875d2a02d end -/

end

end Statlib.Imported

