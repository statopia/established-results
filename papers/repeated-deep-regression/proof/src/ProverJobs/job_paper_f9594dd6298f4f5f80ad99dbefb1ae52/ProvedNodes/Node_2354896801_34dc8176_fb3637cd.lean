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
theorem statopia_math_node_2354896801_34dc8176 : ∀ {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω]
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ι → ℝ) (X : Ω → ι → 𝒳) (sigma : Ω → ι → ℝ)
    (hY_meas : ∀ p : ι, Measurable fun ω => Y ω p)
    (hX_meas : ∀ p : ι, Measurable fun ω => X ω p)
    (hsigma_meas : Measurable sigma)
    (hYX_ind :
      Indep (MeasurableSpace.comap (fun ω => fun p => Y ω p)
              (inferInstance : MeasurableSpace (ι → ℝ)))
            (MeasurableSpace.comap (fun ω => fun p => X ω p)
              (inferInstance : MeasurableSpace (ι → 𝒳))) μ)
    (hsigmaYX_ind :
      Indep (MeasurableSpace.comap (fun ω => fun p => sigma ω p)
              (inferInstance : MeasurableSpace (ι → ℝ)))
            (MeasurableSpace.comap (fun ω => fun p => (Y ω p, X ω p))
              (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳)))) μ),
    Indep (MeasurableSpace.comap (fun ω => fun p => (sigma ω p, X ω p))
            (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳))))
          (MeasurableSpace.comap (fun ω => fun p => Y ω p)
            (inferInstance : MeasurableSpace (ι → ℝ))) μ := by
  /- @proof-region region.target-node.session.9a15e119814f7a9a begin -/
  intro ι _ Ω _ 𝒳 _ μ _ Y X sigma hY_meas hX_meas hsigma_meas hYX_ind hsigmaYX_ind
  classical
  have comap_pair : ∀ (f : Ω → ι → ℝ) (g : Ω → ι → 𝒳),
      MeasurableSpace.comap (fun ω => fun p => (f ω p, g ω p))
          (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳)))
        = MeasurableSpace.comap f (inferInstance : MeasurableSpace (ι → ℝ))
          ⊔ MeasurableSpace.comap g (inferInstance : MeasurableSpace (ι → 𝒳)) := by
    intro f g
    let e : (ι → ℝ × 𝒳) ≃ᵐ (ι → ℝ) × (ι → 𝒳) :=
      MeasurableEquiv.arrowProdEquivProdArrow ℝ 𝒳 ι
    have hcomp : (fun ω => fun p => (f ω p, g ω p)) = ⇑e.symm ∘ (fun ω => (f ω, g ω)) := by
      funext ω p
      rfl
    have hcomap_e : MeasurableSpace.comap (⇑e.symm) (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳)))
        = (inferInstance : MeasurableSpace ((ι → ℝ) × (ι → 𝒳))) := by
      refine le_antisymm e.symm.measurable.comap_le ?_
      intro s hs
      rw [MeasurableSpace.measurableSet_comap]
      exact ⟨⇑e ⁻¹' s, e.measurable hs, by simp⟩
    rw [hcomp, ← MeasurableSpace.comap_comp, hcomap_e]
    exact MeasurableSpace.comap_prodMk f g
  have hP_eq :
      MeasurableSpace.comap (fun ω => fun p => (Y ω p, X ω p))
          (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳)))
        = MeasurableSpace.comap (fun ω => fun p => Y ω p) (inferInstance : MeasurableSpace (ι → ℝ))
          ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳)) :=
    comap_pair (fun ω => fun p => Y ω p) (fun ω => fun p => X ω p)
  have hQ_eq :
      MeasurableSpace.comap (fun ω => fun p => (sigma ω p, X ω p))
          (inferInstance : MeasurableSpace (ι → (ℝ × 𝒳)))
        = MeasurableSpace.comap (fun ω => fun p => sigma ω p) (inferInstance : MeasurableSpace (ι → ℝ))
          ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳)) :=
    comap_pair (fun ω => fun p => sigma ω p) (fun ω => fun p => X ω p)
  have hA3 :
      Indep (MeasurableSpace.comap (fun ω => fun p => Y ω p) (inferInstance : MeasurableSpace (ι → ℝ)))
        (MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳))) μ :=
    hYX_ind
  have hA4 :
      Indep (MeasurableSpace.comap (fun ω => fun p => sigma ω p) (inferInstance : MeasurableSpace (ι → ℝ)))
        (MeasurableSpace.comap (fun ω => fun p => Y ω p) (inferInstance : MeasurableSpace (ι → ℝ))
          ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳))) μ := by
    rw [← hP_eq]
    exact hsigmaYX_ind
  have hYf_meas : Measurable (fun ω => fun p => Y ω p) := measurable_pi_iff.mpr hY_meas
  have hXf_meas : Measurable (fun ω => fun p => X ω p) := measurable_pi_iff.mpr hX_meas
  have hA_le :
      MeasurableSpace.comap (fun ω => fun p => sigma ω p) (inferInstance : MeasurableSpace (ι → ℝ))
        ≤ ‹MeasurableSpace Ω› := hsigma_meas.comap_le
  have hB_le :
      MeasurableSpace.comap (fun ω => fun p => Y ω p) (inferInstance : MeasurableSpace (ι → ℝ))
        ≤ ‹MeasurableSpace Ω› := hYf_meas.comap_le
  have hC_le :
      MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳))
        ≤ ‹MeasurableSpace Ω› := hXf_meas.comap_le
  set p1 : Set (Set Ω) :=
    {x | ∃ d c : Set Ω,
      MeasurableSet[MeasurableSpace.comap (fun ω => fun p => sigma ω p)
        (inferInstance : MeasurableSpace (ι → ℝ))] d ∧
      MeasurableSet[MeasurableSpace.comap (fun ω => fun p => X ω p)
        (inferInstance : MeasurableSpace (ι → 𝒳))] c ∧
      x = d ∩ c} with hp1
  set p2 : Set (Set Ω) :=
    {t | MeasurableSet[MeasurableSpace.comap (fun ω => fun p => Y ω p)
      (inferInstance : MeasurableSpace (ι → ℝ))] t} with hp2
  have hpi1 : IsPiSystem p1 := by
    intro x hx y hy hne
    obtain ⟨d₁, c₁, hd₁, hc₁, rfl⟩ := hx
    obtain ⟨d₂, c₂, hd₂, hc₂, rfl⟩ := hy
    exact ⟨d₁ ∩ d₂, c₁ ∩ c₂, MeasurableSet.inter hd₁ hd₂, MeasurableSet.inter hc₁ hc₂, by
      ext z
      simp only [Set.mem_inter_iff]
      tauto⟩
  have hpi2 : IsPiSystem p2 := by
    intro x hx y hy hne
    simp only [hp2, Set.mem_setOf_eq] at hx hy ⊢
    exact MeasurableSet.inter hx hy
  have hgen1 :
      (MeasurableSpace.comap (fun ω => fun p => sigma ω p) (inferInstance : MeasurableSpace (ι → ℝ))
          ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳)))
        = MeasurableSpace.generateFrom p1 := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · intro s hs
        have hmem : s ∩ Set.univ ∈ p1 := ⟨s, Set.univ, hs, MeasurableSet.univ, rfl⟩
        simpa using MeasurableSpace.measurableSet_generateFrom hmem
      · intro s hs
        have hmem : Set.univ ∩ s ∈ p1 := ⟨Set.univ, s, MeasurableSet.univ, hs, rfl⟩
        simpa using MeasurableSpace.measurableSet_generateFrom hmem
    · refine MeasurableSpace.generateFrom_le ?_
      intro x hx
      obtain ⟨d, c, hd, hc, rfl⟩ := hx
      have h1 :
          MeasurableSpace.comap (fun ω => fun p => sigma ω p) (inferInstance : MeasurableSpace (ι → ℝ))
            ≤ MeasurableSpace.comap (fun ω => fun p => sigma ω p) (inferInstance : MeasurableSpace (ι → ℝ))
              ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳)) :=
        le_sup_left
      have h2 :
          MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳))
            ≤ MeasurableSpace.comap (fun ω => fun p => sigma ω p) (inferInstance : MeasurableSpace (ι → ℝ))
              ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳)) :=
        le_sup_right
      exact MeasurableSet.inter (h1 d hd) (h2 c hc)
  have hgen2 :
      MeasurableSpace.comap (fun ω => fun p => Y ω p) (inferInstance : MeasurableSpace (ι → ℝ))
        = MeasurableSpace.generateFrom p2 := by
    refine le_antisymm ?_ ?_
    · intro s hs
      exact MeasurableSpace.measurableSet_generateFrom hs
    · refine MeasurableSpace.generateFrom_le ?_
      intro x hx
      exact hx
  have hA4pt : ∀ (t₁ t₂ : Set Ω),
      t₁ ∈ {s : Set Ω | MeasurableSet[MeasurableSpace.comap (fun ω => fun p => sigma ω p)
        (inferInstance : MeasurableSpace (ι → ℝ))] s} →
      t₂ ∈ {s : Set Ω | MeasurableSet[MeasurableSpace.comap (fun ω => fun p => Y ω p)
          (inferInstance : MeasurableSpace (ι → ℝ))
        ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p)
          (inferInstance : MeasurableSpace (ι → 𝒳))] s} →
      μ (t₁ ∩ t₂) = μ t₁ * μ t₂ := by
    intro t₁ t₂ h₁ h₂
    exact (IndepSets_iff
      {s : Set Ω | MeasurableSet[MeasurableSpace.comap (fun ω => fun p => sigma ω p)
        (inferInstance : MeasurableSpace (ι → ℝ))] s}
      {s : Set Ω | MeasurableSet[MeasurableSpace.comap (fun ω => fun p => Y ω p)
          (inferInstance : MeasurableSpace (ι → ℝ))
        ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p)
          (inferInstance : MeasurableSpace (ι → 𝒳))] s} μ).mp hA4 t₁ t₂ h₁ h₂
  have hA3pt : ∀ (t₁ t₂ : Set Ω),
      t₁ ∈ {s : Set Ω | MeasurableSet[MeasurableSpace.comap (fun ω => fun p => X ω p)
        (inferInstance : MeasurableSpace (ι → 𝒳))] s} →
      t₂ ∈ {s : Set Ω | MeasurableSet[MeasurableSpace.comap (fun ω => fun p => Y ω p)
        (inferInstance : MeasurableSpace (ι → ℝ))] s} →
      μ (t₁ ∩ t₂) = μ t₁ * μ t₂ := by
    intro t₁ t₂ h₁ h₂
    exact (IndepSets_iff
      {s : Set Ω | MeasurableSet[MeasurableSpace.comap (fun ω => fun p => X ω p)
        (inferInstance : MeasurableSpace (ι → 𝒳))] s}
      {s : Set Ω | MeasurableSet[MeasurableSpace.comap (fun ω => fun p => Y ω p)
        (inferInstance : MeasurableSpace (ι → ℝ))] s} μ).mp (Indep.symm hA3) t₁ t₂ h₁ h₂
  have hsets : IndepSets p1 p2 μ := by
    rw [IndepSets_iff]
    intro x t hx ht
    obtain ⟨d, c, hd, hc, rfl⟩ := hx
    have hCB :
        MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳))
          ≤ MeasurableSpace.comap (fun ω => fun p => Y ω p) (inferInstance : MeasurableSpace (ι → ℝ))
            ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳)) :=
      le_sup_right
    have hBB :
        MeasurableSpace.comap (fun ω => fun p => Y ω p) (inferInstance : MeasurableSpace (ι → ℝ))
          ≤ MeasurableSpace.comap (fun ω => fun p => Y ω p) (inferInstance : MeasurableSpace (ι → ℝ))
            ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳)) :=
      le_sup_left
    have hct :
        MeasurableSet[MeasurableSpace.comap (fun ω => fun p => Y ω p)
            (inferInstance : MeasurableSpace (ι → ℝ))
          ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p)
            (inferInstance : MeasurableSpace (ι → 𝒳))] (c ∩ t) :=
      MeasurableSet.inter (hCB c hc) (hBB t ht)
    have hc' :
        MeasurableSet[MeasurableSpace.comap (fun ω => fun p => Y ω p)
            (inferInstance : MeasurableSpace (ι → ℝ))
          ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p)
            (inferInstance : MeasurableSpace (ι → 𝒳))] c := hCB c hc
    have e1 : μ (d ∩ (c ∩ t)) = μ d * μ (c ∩ t) := hA4pt d (c ∩ t) hd hct
    have e2 : μ (d ∩ c) = μ d * μ c := hA4pt d c hd hc'
    have e3 : μ (c ∩ t) = μ c * μ t := hA3pt c t hc ht
    calc μ ((d ∩ c) ∩ t) = μ (d ∩ (c ∩ t)) := by rw [Set.inter_assoc]
      _ = μ d * μ (c ∩ t) := e1
      _ = μ d * (μ c * μ t) := by rw [e3]
      _ = μ d * μ c * μ t := by rw [mul_assoc]
      _ = μ (d ∩ c) * μ t := by rw [e2]
  have hAC :
      (MeasurableSpace.comap (fun ω => fun p => sigma ω p) (inferInstance : MeasurableSpace (ι → ℝ))
          ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳)))
        ≤ ‹MeasurableSpace Ω› := sup_le hA_le hC_le
  have hmain :
      Indep (MeasurableSpace.comap (fun ω => fun p => sigma ω p) (inferInstance : MeasurableSpace (ι → ℝ))
          ⊔ MeasurableSpace.comap (fun ω => fun p => X ω p) (inferInstance : MeasurableSpace (ι → 𝒳)))
        (MeasurableSpace.comap (fun ω => fun p => Y ω p) (inferInstance : MeasurableSpace (ι → ℝ))) μ :=
    IndepSets.indep hAC hB_le hpi1 hpi2 hgen1 hgen2 hsets
  rw [hQ_eq]
  exact hmain
  /- @proof-region region.target-node.session.9a15e119814f7a9a end -/

end
end Statlib.Imported

