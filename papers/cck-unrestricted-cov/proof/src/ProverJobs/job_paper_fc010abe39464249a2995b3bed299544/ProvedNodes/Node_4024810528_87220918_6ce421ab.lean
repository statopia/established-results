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
theorem conditional_gaussian_fields_87220918 : ∀ {Ω : Type*} [mOmega : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (H A R : MeasurableSpace Ω)
    (hH : H ≤ mOmega) (hA : A ≤ mOmega) (hR : R ≤ mOmega)
    (hIndep : @Indep Ω H R mOmega P)
    (hCondIndep : @condIndepFields Ω mOmega P H A R),
    @Indep Ω (H ⊔ A) R mOmega P ∧
      (∀ (Y : Ω → ℝ), @Measurable Ω ℝ A inferInstance Y → Integrable Y P →
        condExp (H ⊔ R) P Y =ᵐ[P] condExp H P Y) := by
  /- @proof-region region.target-node.session.04ba974dcf502a79 begin -/
  intro Ω mOmega P hP H A R hH hA hR hIndep hCondIndep
  let oneS (S : Set Ω) : Ω → ℝ := S.indicator (fun _ => 1)
  have intS (S : Set Ω) (hS : @MeasurableSet Ω mOmega S) : Integrable (oneS S) P := by
    exact (integrable_const (1 : ℝ)).indicator hS
  have probS (S : Set Ω) (hS : @MeasurableSet Ω mOmega S) :
      (∫ x, oneS S x ∂P) = P.real S := by
    change (∫ x, S.indicator (fun _ : Ω => (1 : ℝ)) x ∂P) = _
    rw [integral_indicator hS, setIntegral_const]
    simp
  have ceR (T : Set Ω) (hT : @MeasurableSet Ω R T) :
      condExp H P (oneS T) =ᵐ[P] (fun _ => P.real T) := by
    have hs : @StronglyMeasurable Ω ℝ _ R (oneS T) := by
      have hm : @Measurable Ω ℝ R _ (fun _ : Ω => (1 : ℝ)) := measurable_const
      exact (hm.indicator hT).stronglyMeasurable
    rw [← probS T (hR T hT)]
    exact condExp_indep_eq hR hH hs hIndep.symm
  have test (C S T : Set Ω) (hC : @MeasurableSet Ω H C)
      (hS : @MeasurableSet Ω A S) (hT : @MeasurableSet Ω R T) :
      (∫ x in C, oneS (S ∩ T) x ∂P) = (∫ x in C, oneS S x ∂P) * P.real T := by
    have hce : condExp H P (oneS (S ∩ T)) =ᵐ[P]
        (fun x => condExp H P (oneS S) x * P.real T) := by
      filter_upwards [hCondIndep S T hS hT, ceR T hT] with x hx hxT
      change condExp H P (oneS (S ∩ T)) x =
        condExp H P (oneS S) x * condExp H P (oneS T) x at hx
      change condExp H P (oneS T) x = P.real T at hxT
      change condExp H P (oneS (S ∩ T)) x = condExp H P (oneS S) x * P.real T
      rw [hx, hxT]
    calc
      _ = ∫ x in C, condExp H P (oneS (S ∩ T)) x ∂P :=
        (setIntegral_condExp hH (intS _ ((hA S hS).inter (hR T hT))) hC).symm
      _ = ∫ x in C, condExp H P (oneS S) x * P.real T ∂P :=
        integral_congr_ae (ae_restrict_of_ae hce)
      _ = _ := by
        rw [integral_mul_const, setIntegral_condExp hH (intS _ (hA S hS)) hC]
  have setProb (C S : Set Ω) (hS : @MeasurableSet Ω mOmega S) :
      (∫ x in C, oneS S x ∂P) = P.real (C ∩ S) := by
    change (∫ x in C, S.indicator (fun _ : Ω => (1 : ℝ)) x ∂P) = _
    rw [setIntegral_indicator hS, setIntegral_const]
    simp
  let gen (B : MeasurableSpace Ω) : Set (Set Ω) := {D | ∃ C S, @MeasurableSet Ω H C ∧
    @MeasurableSet Ω B S ∧ D = C ∩ S}
  have piGen (B : MeasurableSpace Ω) : IsPiSystem (gen B) := by
    rintro _ ⟨C, S, hC, hS, rfl⟩ _ ⟨D, T, hD, hT, rfl⟩ _
    exact ⟨C ∩ D, S ∩ T, hC.inter hD, hS.inter hT, Set.inter_inter_inter_comm ..⟩
  have genEq (B : MeasurableSpace Ω) : H ⊔ B = MeasurableSpace.generateFrom (gen B) := by
    apply le_antisymm
    · apply sup_le
      · intro C hC
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨C, Set.univ, hC, MeasurableSet.univ, (Set.inter_univ C).symm⟩
      · intro S hS
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨Set.univ, S, MeasurableSet.univ, hS, (Set.univ_inter S).symm⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨C, S, hC, hS, rfl⟩
      have hl : H ≤ H ⊔ B := le_sup_left
      have hr : B ≤ H ⊔ B := le_sup_right
      exact (hl C hC).inter (hr S hS)
  have hj : @Indep Ω (H ⊔ A) R mOmega P := by
    refine IndepSets.indep (sup_le hH hA) hR (piGen A) ?_ (genEq A)
      (@MeasurableSpace.generateFrom_measurableSet Ω R).symm ?_
    · intro S hS T hT _
      exact hS.inter hT
    · apply (IndepSets_iff _ _ P).2
      rintro _ T ⟨C, S, hC, hS, rfl⟩ hT
      change @MeasurableSet Ω R T at hT
      have he := test C S T hC hS hT
      rw [setProb _ _ ((hA S hS).inter (hR T hT)), setProb _ _ (hA S hS),
        ← Set.inter_assoc] at he
      change (P ((C ∩ S) ∩ T)).toReal = (P (C ∩ S)).toReal * (P T).toReal at he
      rw [← ENNReal.toReal_mul] at he
      rcases (ENNReal.toReal_eq_toReal_iff _ _).mp he with h | h | h
      · exact h
      · exact False.elim ((ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)) h.2)
      · exact False.elim (measure_ne_top P _ h.1)
  refine ⟨hj, ?_⟩
  intro Y hY hYi
  have hHA : H ≤ H ⊔ A := le_sup_left
  have hAA : A ≤ H ⊔ A := le_sup_right
  have hHR : H ≤ H ⊔ R := le_sup_left
  have hJ : H ⊔ R ≤ mOmega := sup_le hH hR
  have fact (f : Ω → ℝ) (hf : @Measurable Ω ℝ (H ⊔ A) _ f) (hfi : Integrable f P)
      (C T : Set Ω) (hC : @MeasurableSet Ω H C) (hT : @MeasurableSet Ω R T) :
      (∫ x in C ∩ T, f x ∂P) = (∫ x in C, f x ∂P) * P.real T := by
    have hm : @Measurable Ω ℝ R _ (oneS T) := by
      exact measurable_const.indicator hT
    have hc : @Measurable Ω ℝ (H ⊔ A) _ (C.indicator f) := hf.indicator (hHA C hC)
    have hi : IndepFun (C.indicator f) (oneS T) P := by
      apply (IndepFun_iff_Indep _ _ P).2
      apply (Indep_iff _ _ P).2
      intro U V hU hV
      exact (Indep_iff _ _ P).1 hj U V
        ((measurable_iff_comap_le.1 hc) U hU) ((measurable_iff_comap_le.1 hm) V hV)
    have he := hi.integral_mul (hfi.indicator (hH C hC)).aestronglyMeasurable
      ((intS T (hR T hT)).aestronglyMeasurable)
    have heq : C.indicator f * oneS T = (C ∩ T).indicator f := by
      funext x
      by_cases hx : x ∈ C <;> by_cases ht : x ∈ T <;> simp [oneS, hx, ht]
    rw [heq, integral_indicator ((hH C hC).inter (hR T hT)),
      integral_indicator (hH C hC), probS T (hR T hT)] at he
    exact he
  let Z := condExp H P Y
  have hmZ : @StronglyMeasurable Ω ℝ _ H Z := stronglyMeasurable_condExp
  have hiZ : Integrable Z P := integrable_condExp
  have htGen (C T : Set Ω) (hC : @MeasurableSet Ω H C) (hT : @MeasurableSet Ω R T) :
      (∫ x in C ∩ T, Z x ∂P) = ∫ x in C ∩ T, Y x ∂P := by
    rw [fact Z (hmZ.measurable.mono hHA le_rfl) hiZ C T hC hT,
      fact Y (hY.mono hAA le_rfl) hYi C T hC hT]
    change (∫ x in C, condExp H P Y x ∂P) * P.real T = _
    rw [setIntegral_condExp hH hYi hC]
  have htAll (D : Set Ω) (hD : @MeasurableSet Ω (H ⊔ R) D) :
      (∫ x in D, Z x ∂P) = ∫ x in D, Y x ∂P := by
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ => (∫ x in s, Z x ∂P) = ∫ x in s, Y x ∂P)
      (genEq R) (piGen R) ?_ ?_ ?_ ?_ D hD
    · simp
    · rintro _ ⟨C, T, hC, hT, rfl⟩
      exact htGen C T hC hT
    · intro s hs he
      rw [setIntegral_compl (hJ s hs) hiZ, setIntegral_compl (hJ s hs) hYi, he]
      change (∫ x, condExp H P Y x ∂P) - _ = _
      rw [integral_condExp hH]
    · intro f hd hm he
      have hm' (n : ℕ) : @MeasurableSet Ω mOmega (f n) := hJ _ (hm n)
      rw [integral_iUnion hm' hd hiZ.integrableOn, integral_iUnion hm' hd hYi.integrableOn]
      simp only [he]
  exact (ae_eq_condExp_of_forall_setIntegral_eq hJ hYi
    (fun _ _ _ => hiZ.integrableOn) (fun D hD _ => htAll D hD)
    ((hmZ.measurable.mono hHR le_rfl).stronglyMeasurable.aestronglyMeasurable)).symm
  /- @proof-region region.target-node.session.04ba974dcf502a79 end -/

end

end Statlib.Imported

