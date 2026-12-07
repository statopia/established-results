import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2999280617_3e56af24 : ∀ {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {𝒳' : Type*} [MeasurableSpace 𝒳']
    (Y : Ω → ι → ℝ) (X : Ω → ι → 𝒳') (σ : Ω → ι → ℝ)
    (hY_meas : ∀ p : ι, Measurable (fun ω => Y ω p))
    (hX_meas : ∀ p : ι, Measurable (fun ω => X ω p))
    (hσ_meas : Measurable σ)
    (hYX_ind : Indep
      (MeasurableSpace.comap (fun ω => fun p => Y ω p) (inferInstance : MeasurableSpace (ι → ℝ)))
      (MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳'))) μ)
    (hσYX_ind : Indep
      (MeasurableSpace.comap (fun ω => fun p => σ ω p) (inferInstance : MeasurableSpace (ι → ℝ)))
      (MeasurableSpace.comap (fun ω => fun p => (Y ω p, X ω p))
        (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳')))) μ),
    Measure.map (fun ω => ((fun p => (σ ω p, X ω p)), (fun p => Y ω p))) μ
      = (Measure.map (fun ω => fun p => (σ ω p, X ω p)) μ).prod
          (Measure.map (fun ω => fun p => Y ω p) μ) := by
  /- @proof-region region.target-node.session.00076ac41604bc65 begin -/
  intro ι _ Ω _ μ _ 𝒳' _ Y X σ hY_meas hX_meas hσ_meas hYX_ind hσYX_ind
  have hYf_meas : Measurable (fun ω => fun p => Y ω p) := measurable_pi_iff.mpr hY_meas
  have hXf_meas : Measurable (fun ω => fun p => X ω p) := measurable_pi_iff.mpr hX_meas
  have hσX_meas : Measurable (fun ω => fun p => (σ ω p, X ω p)) := by
    refine measurable_pi_iff.mpr (fun p => ?_)
    exact Measurable.prodMk ((measurable_pi_apply p).comp hσ_meas)
      ((measurable_pi_apply p).comp hXf_meas)
  have hind : Indep
      (MeasurableSpace.comap (fun ω => fun p => (σ ω p, X ω p))
        (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳'))))
      (MeasurableSpace.comap (fun ω => fun p => Y ω p)
        (inferInstance : MeasurableSpace (ι → ℝ))) μ := by
    have hYXmap : @Measurable Ω (ι → ℝ × 𝒳')
        (MeasurableSpace.comap (fun ω : Ω => fun p : ι => (Y ω p, X ω p))
          (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳'))))
        (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳'))) (fun ω => fun p => (Y ω p, X ω p)) :=
      measurable_iff_comap_le.mpr le_rfl
    have hprojY : @Measurable (ι → ℝ × 𝒳') (ι → ℝ)
        (inferInstance : MeasurableSpace (ι → ℝ × 𝒳')) (inferInstance : MeasurableSpace (ι → ℝ))
        (fun q => fun p => (q p).1) := by
      refine measurable_pi_iff.mpr (fun p => ?_)
      exact measurable_fst.comp (measurable_pi_apply p)
    have hprojX : @Measurable (ι → ℝ × 𝒳') (ι → 𝒳')
        (inferInstance : MeasurableSpace (ι → ℝ × 𝒳')) (inferInstance : MeasurableSpace (ι → 𝒳'))
        (fun q => fun p => (q p).2) := by
      refine measurable_pi_iff.mpr (fun p => ?_)
      exact measurable_snd.comp (measurable_pi_apply p)
    have hB_D : MeasurableSpace.comap (fun ω : Ω => fun p : ι => Y ω p)
        (inferInstance : MeasurableSpace (ι → ℝ))
        ≤ MeasurableSpace.comap (fun ω : Ω => fun p : ι => (Y ω p, X ω p))
          (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳'))) :=
      measurable_iff_comap_le.mp (hprojY.comp hYXmap)
    have hC_D : MeasurableSpace.comap (fun ω : Ω => fun p : ι => X ω p)
        (inferInstance : MeasurableSpace (ι → 𝒳'))
        ≤ MeasurableSpace.comap (fun ω : Ω => fun p : ι => (Y ω p, X ω p))
          (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳'))) :=
      measurable_iff_comap_le.mp (hprojX.comp hYXmap)
    have hBC_D : MeasurableSpace.comap (fun ω : Ω => fun p : ι => Y ω p)
          (inferInstance : MeasurableSpace (ι → ℝ))
        ⊔ MeasurableSpace.comap (fun ω : Ω => fun p : ι => X ω p)
          (inferInstance : MeasurableSpace (ι → 𝒳'))
        ≤ MeasurableSpace.comap (fun ω : Ω => fun p : ι => (Y ω p, X ω p))
          (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳'))) := sup_le hB_D hC_D
    have hA_amb : MeasurableSpace.comap (fun ω : Ω => fun p : ι => σ ω p)
        (inferInstance : MeasurableSpace (ι → ℝ)) ≤ (inferInstance : MeasurableSpace Ω) :=
      measurable_iff_comap_le.mp hσ_meas
    have hB_amb : MeasurableSpace.comap (fun ω : Ω => fun p : ι => Y ω p)
        (inferInstance : MeasurableSpace (ι → ℝ)) ≤ (inferInstance : MeasurableSpace Ω) :=
      measurable_iff_comap_le.mp hYf_meas
    have hC_amb : MeasurableSpace.comap (fun ω : Ω => fun p : ι => X ω p)
        (inferInstance : MeasurableSpace (ι → 𝒳')) ≤ (inferInstance : MeasurableSpace Ω) :=
      measurable_iff_comap_le.mp hXf_meas
    let p1 : Set (Set Ω) :=
      {s | ∃ a c : Set Ω,
        MeasurableSet[MeasurableSpace.comap (fun ω : Ω => fun p : ι => σ ω p)
          (inferInstance : MeasurableSpace (ι → ℝ))] a ∧
        MeasurableSet[MeasurableSpace.comap (fun ω : Ω => fun p : ι => X ω p)
          (inferInstance : MeasurableSpace (ι → 𝒳'))] c ∧
        s = a ∩ c}
    let p2 : Set (Set Ω) :=
      {t | MeasurableSet[MeasurableSpace.comap (fun ω : Ω => fun p : ι => Y ω p)
        (inferInstance : MeasurableSpace (ι → ℝ))] t}
    have hB_gen : MeasurableSpace.comap (fun ω : Ω => fun p : ι => Y ω p)
        (inferInstance : MeasurableSpace (ι → ℝ)) ≤ MeasurableSpace.generateFrom p2 := by
      intro s hs
      exact MeasurableSpace.measurableSet_generateFrom (s := p2) (t := s) hs
    have hA_gen : MeasurableSpace.comap (fun ω : Ω => fun p : ι => σ ω p)
        (inferInstance : MeasurableSpace (ι → ℝ)) ≤ MeasurableSpace.generateFrom p1 := by
      intro s hs
      have h := MeasurableSpace.measurableSet_generateFrom (s := p1) (t := s ∩ Set.univ)
        (show s ∩ Set.univ ∈ p1 from ⟨s, Set.univ, hs, MeasurableSet.univ, rfl⟩)
      simpa using h
    have hC_gen : MeasurableSpace.comap (fun ω : Ω => fun p : ι => X ω p)
        (inferInstance : MeasurableSpace (ι → 𝒳')) ≤ MeasurableSpace.generateFrom p1 := by
      intro s hs
      have h := MeasurableSpace.measurableSet_generateFrom (s := p1) (t := Set.univ ∩ s)
        (show Set.univ ∩ s ∈ p1 from ⟨Set.univ, s, MeasurableSet.univ, hs, rfl⟩)
      simpa using h
    have hpi1 : IsPiSystem p1 := by
      intro s hs t ht hne
      obtain ⟨a, c, ha, hc, rfl⟩ := hs
      obtain ⟨a', c', ha', hc', rfl⟩ := ht
      exact ⟨a ∩ a', c ∩ c', MeasurableSet.inter ha ha', MeasurableSet.inter hc hc',
        by ext x; simp only [Set.mem_inter_iff]; tauto⟩
    have hpi2 : IsPiSystem p2 := by
      intro s hs t ht hne
      exact @MeasurableSet.inter Ω (MeasurableSpace.comap (fun ω : Ω => fun p : ι => Y ω p)
        (inferInstance : MeasurableSpace (ι → ℝ))) s t hs ht
    have hgen1_le : MeasurableSpace.generateFrom p1 ≤ (inferInstance : MeasurableSpace Ω) := by
      refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨a, c, ha, hc, rfl⟩
      exact MeasurableSet.inter (hA_amb a ha) (hC_amb c hc)
    have hgen2_le : MeasurableSpace.generateFrom p2 ≤ (inferInstance : MeasurableSpace Ω) := by
      refine MeasurableSpace.generateFrom_le ?_
      intro s hs
      exact hB_amb s hs
    have hp1p2 : IndepSets p1 p2 μ := by
      intro s t hs ht
      obtain ⟨a, c, ha, hc, rfl⟩ := hs
      have hle_sup_Y : MeasurableSpace.comap (fun ω : Ω => fun p : ι => Y ω p)
            (inferInstance : MeasurableSpace (ι → ℝ))
          ≤ MeasurableSpace.comap (fun ω : Ω => fun p : ι => Y ω p)
              (inferInstance : MeasurableSpace (ι → ℝ))
            ⊔ MeasurableSpace.comap (fun ω : Ω => fun p : ι => X ω p)
              (inferInstance : MeasurableSpace (ι → 𝒳')) := le_sup_left
      have hle_sup_X : MeasurableSpace.comap (fun ω : Ω => fun p : ι => X ω p)
            (inferInstance : MeasurableSpace (ι → 𝒳'))
          ≤ MeasurableSpace.comap (fun ω : Ω => fun p : ι => Y ω p)
              (inferInstance : MeasurableSpace (ι → ℝ))
            ⊔ MeasurableSpace.comap (fun ω : Ω => fun p : ι => X ω p)
              (inferInstance : MeasurableSpace (ι → 𝒳')) := le_sup_right
      have hc_sup : MeasurableSet[MeasurableSpace.comap (fun ω : Ω => fun p : ι => Y ω p)
              (inferInstance : MeasurableSpace (ι → ℝ))
            ⊔ MeasurableSpace.comap (fun ω : Ω => fun p : ι => X ω p)
              (inferInstance : MeasurableSpace (ι → 𝒳'))] c := hle_sup_X c hc
      have ht_sup : MeasurableSet[MeasurableSpace.comap (fun ω : Ω => fun p : ι => Y ω p)
              (inferInstance : MeasurableSpace (ι → ℝ))
            ⊔ MeasurableSpace.comap (fun ω : Ω => fun p : ι => X ω p)
              (inferInstance : MeasurableSpace (ι → 𝒳'))] t := hle_sup_Y t ht
      have hct_D : MeasurableSet[MeasurableSpace.comap (fun ω : Ω => fun p : ι => (Y ω p, X ω p))
          (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳')))] (c ∩ t) :=
        hBC_D (c ∩ t) (MeasurableSet.inter hc_sup ht_sup)
      have hc_D : MeasurableSet[MeasurableSpace.comap (fun ω : Ω => fun p : ι => (Y ω p, X ω p))
          (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳')))] c := hBC_D c hc_sup
      have h1 : μ (a ∩ (c ∩ t)) = μ a * μ (c ∩ t) := by
        simpa using hσYX_ind a (c ∩ t) ha hct_D
      have h2 : μ (c ∩ t) = μ c * μ t := by
        have h2' : μ (t ∩ c) = μ t * μ c := by simpa using hYX_ind t c ht hc
        rw [Set.inter_comm c t, h2', mul_comm]
      have h3 : μ (a ∩ c) = μ a * μ c := by
        simpa using hσYX_ind a c ha hc_D
      have hkey : μ ((a ∩ c) ∩ t) = μ (a ∩ c) * μ t := by
        calc μ ((a ∩ c) ∩ t) = μ (a ∩ (c ∩ t)) := by rw [Set.inter_assoc]
          _ = μ a * μ (c ∩ t) := h1
          _ = μ a * (μ c * μ t) := by rw [h2]
          _ = μ a * μ c * μ t := by rw [mul_assoc]
          _ = μ (a ∩ c) * μ t := by rw [h3]
      simpa using hkey
    have hmain : Indep (MeasurableSpace.generateFrom p1) (MeasurableSpace.generateFrom p2) μ :=
      IndepSets.indep hgen1_le hgen2_le hpi1 hpi2 rfl rfl hp1p2
    have hE_gen : MeasurableSpace.comap (fun ω : Ω => fun p : ι => (σ ω p, X ω p))
        (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳')))
        ≤ MeasurableSpace.generateFrom p1 := by
      rw [← measurable_iff_comap_le]
      letI m : MeasurableSpace Ω := MeasurableSpace.generateFrom p1
      refine measurable_pi_iff.mpr (fun p => ?_)
      refine Measurable.prodMk ?_ ?_
      · exact (show @Measurable (ι → ℝ) ℝ (inferInstance : MeasurableSpace (ι → ℝ))
            (inferInstance : MeasurableSpace ℝ) (fun f => f p) from measurable_pi_apply p).comp
          (measurable_iff_comap_le.mpr (show MeasurableSpace.comap (fun ω : Ω => fun p : ι => σ ω p)
            (inferInstance : MeasurableSpace (ι → ℝ)) ≤ MeasurableSpace.generateFrom p1 from hA_gen))
      · exact (show @Measurable (ι → 𝒳') 𝒳' (inferInstance : MeasurableSpace (ι → 𝒳'))
            (inferInstance : MeasurableSpace 𝒳') (fun f => f p) from measurable_pi_apply p).comp
          (measurable_iff_comap_le.mpr (show MeasurableSpace.comap (fun ω : Ω => fun p : ι => X ω p)
            (inferInstance : MeasurableSpace (ι → 𝒳')) ≤ MeasurableSpace.generateFrom p1 from hC_gen))
    exact indepSets_of_indepSets_of_le_right
      (indepSets_of_indepSets_of_le_left hmain (fun s hs => hE_gen s hs))
      (fun t ht => MeasurableSpace.measurableSet_generateFrom (s := p2) (t := t) ht)
  exact (indepFun_iff_map_prod_eq_prod_map_map hσX_meas.aemeasurable hYf_meas.aemeasurable).mp
    ((IndepFun_iff_Indep (fun ω => fun p => (σ ω p, X ω p)) (fun ω => fun p => Y ω p) μ).mpr hind)
  /- @proof-region region.target-node.session.00076ac41604bc65 end -/

end
end Statlib.Imported

