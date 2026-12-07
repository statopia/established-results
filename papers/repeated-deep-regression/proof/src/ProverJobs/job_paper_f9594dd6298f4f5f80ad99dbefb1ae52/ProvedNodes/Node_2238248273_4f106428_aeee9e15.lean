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
theorem statopia_math_node_2238248273_4f106428 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Ωp : Type*} [MeasurableSpace Ωp] {μ : Measure Ωp} [IsProbabilityMeasure μ]
    {n m : ℕ} (X : Ωp → Fin n → Fin m → 𝒳) (ε : Ωp → Fin n → Fin m → ℝ)
    (hX_meas : ∀ i j, Measurable fun ω => X ω i j)
    (hε_meas : ∀ i j, Measurable fun ω => ε ω i j)
    (hX_indep : iIndepFun (fun p : Fin n × Fin m => fun ω : Ωp => X ω p.1 p.2) μ)
    (hε_indep : iIndepFun (fun p : Fin n × Fin m => fun ω : Ωp => ε ω p.1 p.2) μ)
    (h_indep : Indep (designBlock X) (noiseBlock ε) μ),
    iIndepFun (fun p : Fin n × Fin m => fun ω : Ωp => (X ω p.1 p.2, ε ω p.1 p.2)) μ := by
  /- @proof-region region.target-node.session.36f248022b0c4133 begin -/
  intro 𝒳 _ Ωp _ μ _ n m X ε hX_meas hε_meas hX_indep hε_indep h_indep
  refine (iIndepFun_iff_iIndep (fun _ => (inferInstance : MeasurableSpace (𝒳 × ℝ)))
    (fun (p : Fin n × Fin m) (ω : Ωp) => (X ω p.1 p.2, ε ω p.1 p.2)) μ).mpr ?_
  have hm : (fun p : Fin n × Fin m => MeasurableSpace.comap (fun ω => (X ω p.1 p.2, ε ω p.1 p.2)) (inferInstance : MeasurableSpace (𝒳 × ℝ)))
      = (fun p : Fin n × Fin m => MeasurableSpace.comap (fun ω => X ω p.1 p.2) (inferInstance : MeasurableSpace 𝒳) ⊔ MeasurableSpace.comap (fun ω => ε ω p.1 p.2) (inferInstance : MeasurableSpace ℝ)) := by
    funext p
    exact MeasurableSpace.comap_prodMk (fun ω => X ω p.1 p.2) (fun ω => ε ω p.1 p.2)
  rw [hm]
  let mfam : Fin n × Fin m → MeasurableSpace Ωp := fun p =>
    MeasurableSpace.comap (fun ω => X ω p.1 p.2) (inferInstance : MeasurableSpace 𝒳) ⊔
    MeasurableSpace.comap (fun ω => ε ω p.1 p.2) (inferInstance : MeasurableSpace ℝ)
  change iIndep mfam μ
  let π : Fin n × Fin m → Set (Set Ωp) := fun p =>
    {A | ∃ (E : Set 𝒳) (F : Set ℝ), MeasurableSet E ∧ MeasurableSet F ∧
      A = (fun ω => X ω p.1 p.2) ⁻¹' E ∩ (fun ω => ε ω p.1 p.2) ⁻¹' F}
  have hm_le : ∀ i, mfam i ≤ (inferInstance : MeasurableSpace Ωp) := by
    intro i
    exact sup_le (measurable_iff_comap_le.mp (hX_meas i.1 i.2))
      (measurable_iff_comap_le.mp (hε_meas i.1 i.2))
  have hpi : ∀ i, IsPiSystem (π i) := by
    intro i
    rintro a ⟨E, F, hE, hF, rfl⟩ b ⟨E', F', hE', hF', rfl⟩ -
    refine ⟨E ∩ E', F ∩ F', hE.inter hE', hF.inter hF', ?_⟩
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    tauto
  have hgen : ∀ i, mfam i = MeasurableSpace.generateFrom (π i) := by
    intro i
    change MeasurableSpace.comap (fun ω => X ω i.1 i.2) (inferInstance : MeasurableSpace 𝒳) ⊔
        MeasurableSpace.comap (fun ω => ε ω i.1 i.2) (inferInstance : MeasurableSpace ℝ)
      = MeasurableSpace.generateFrom (π i)
    have hXeq : MeasurableSpace.comap (fun ω => X ω i.1 i.2) (inferInstance : MeasurableSpace 𝒳)
        = MeasurableSpace.generateFrom {t : Set Ωp | ∃ E : Set 𝒳, MeasurableSet E ∧ (fun ω => X ω i.1 i.2) ⁻¹' E = t} :=
      MeasurableSpace.comap_eq_generateFrom _ _
    have hEeq : MeasurableSpace.comap (fun ω => ε ω i.1 i.2) (inferInstance : MeasurableSpace ℝ)
        = MeasurableSpace.generateFrom {t : Set Ωp | ∃ F : Set ℝ, MeasurableSet F ∧ (fun ω => ε ω i.1 i.2) ⁻¹' F = t} :=
      MeasurableSpace.comap_eq_generateFrom _ _
    rw [hXeq, hEeq, MeasurableSpace.generateFrom_sup_generateFrom]
    apply le_antisymm
    · apply MeasurableSpace.generateFrom_le
      intro t ht
      apply MeasurableSpace.measurableSet_generateFrom
      rcases ht with ⟨E, hE, rfl⟩ | ⟨F, hF, rfl⟩
      · exact ⟨E, Set.univ, hE, MeasurableSet.univ, by rw [Set.preimage_univ, Set.inter_univ]⟩
      · exact ⟨Set.univ, F, MeasurableSet.univ, hF, by rw [Set.preimage_univ, Set.univ_inter]⟩
    · apply MeasurableSpace.generateFrom_le
      rintro t ⟨E, F, hE, hF, rfl⟩
      exact MeasurableSet.inter
        (MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨E, hE, rfl⟩))
        (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨F, hF, rfl⟩))
  have hsets : iIndepSets π μ := by
    rw [ProbabilityTheory.iIndepSets_iff]
    intro s f hf
    classical
    let E : Fin n × Fin m → Set 𝒳 := fun i => if h : i ∈ s then (hf i h).choose else ∅
    let F : Fin n × Fin m → Set ℝ := fun i => if h : i ∈ s then (hf i h).choose_spec.choose else ∅
    have hE : ∀ (i : Fin n × Fin m), i ∈ s → MeasurableSet (E i) := by
      intro i hi
      have hEi : E i = (hf i hi).choose := by simp only [E]; exact dif_pos hi
      rw [hEi]; exact (hf i hi).choose_spec.choose_spec.1
    have hF : ∀ (i : Fin n × Fin m), i ∈ s → MeasurableSet (F i) := by
      intro i hi
      have hFi : F i = (hf i hi).choose_spec.choose := by simp only [F]; exact dif_pos hi
      rw [hFi]; exact (hf i hi).choose_spec.choose_spec.2.1
    have hf_eq : ∀ (i : Fin n × Fin m), i ∈ s →
        f i = (fun ω => X ω i.1 i.2) ⁻¹' E i ∩ (fun ω => ε ω i.1 i.2) ⁻¹' F i := by
      intro i hi
      have hEi : E i = (hf i hi).choose := by simp only [E]; exact dif_pos hi
      have hFi : F i = (hf i hi).choose_spec.choose := by simp only [F]; exact dif_pos hi
      rw [hEi, hFi]; exact (hf i hi).choose_spec.choose_spec.2.2
    have hXle : ∀ (i : Fin n × Fin m), MeasurableSpace.comap (fun ω => X ω i.1 i.2) (inferInstance : MeasurableSpace 𝒳) ≤ designBlock X :=
      fun i => MeasurableSpace.comap_le_comap_pi (g := fun (p : Fin n × Fin m) (ω : Ωp) => X ω p.1 p.2) i
    have hEle : ∀ (i : Fin n × Fin m), MeasurableSpace.comap (fun ω => ε ω i.1 i.2) (inferInstance : MeasurableSpace ℝ) ≤ noiseBlock ε :=
      fun i => MeasurableSpace.comap_le_comap_pi (g := fun (p : Fin n × Fin m) (ω : Ωp) => ε ω p.1 p.2) i
    have hXmeas : ∀ (i : Fin n × Fin m) (_ : i ∈ s), MeasurableSet[designBlock X] ((fun ω => X ω i.1 i.2) ⁻¹' E i) := by
      intro i hi
      apply MeasurableSpace.le_def.mp (hXle i)
      exact MeasurableSpace.measurableSet_comap.mpr ⟨E i, hE i hi, rfl⟩
    have hEmeas : ∀ (i : Fin n × Fin m) (_ : i ∈ s), MeasurableSet[noiseBlock ε] ((fun ω => ε ω i.1 i.2) ⁻¹' F i) := by
      intro i hi
      apply MeasurableSpace.le_def.mp (hEle i)
      exact MeasurableSpace.measurableSet_comap.mpr ⟨F i, hF i hi, rfl⟩
    have hDX : MeasurableSet[designBlock X] (⋂ i ∈ s, (fun ω => X ω i.1 i.2) ⁻¹' E i) :=
      Finset.measurableSet_biInter s hXmeas
    have hNE : MeasurableSet[noiseBlock ε] (⋂ i ∈ s, (fun ω => ε ω i.1 i.2) ⁻¹' F i) :=
      Finset.measurableSet_biInter s hEmeas
    have hset : (⋂ i ∈ s, f i)
        = (⋂ i ∈ s, (fun ω => X ω i.1 i.2) ⁻¹' E i) ∩ (⋂ i ∈ s, (fun ω => ε ω i.1 i.2) ⁻¹' F i) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h
        exact ⟨fun i hi => ((hf_eq i hi) ▸ h i hi).1, fun i hi => ((hf_eq i hi) ▸ h i hi).2⟩
      · rintro ⟨h1, h2⟩ i hi
        rw [hf_eq i hi]
        exact ⟨h1 i hi, h2 i hi⟩
    have hI : μ ((⋂ i ∈ s, (fun ω => X ω i.1 i.2) ⁻¹' E i) ∩ (⋂ i ∈ s, (fun ω => ε ω i.1 i.2) ⁻¹' F i))
        = μ (⋂ i ∈ s, (fun ω => X ω i.1 i.2) ⁻¹' E i) * μ (⋂ i ∈ s, (fun ω => ε ω i.1 i.2) ⁻¹' F i) :=
      (h_indep.indepSet_of_measurableSet hDX hNE).measure_inter_eq_mul
    have hXprod : μ (⋂ i ∈ s, (fun ω => X ω i.1 i.2) ⁻¹' E i) = ∏ i ∈ s, μ ((fun ω => X ω i.1 i.2) ⁻¹' E i) :=
      ((iIndep_iff (fun i => MeasurableSpace.comap (fun ω => X ω i.1 i.2) (inferInstance : MeasurableSpace 𝒳)) μ).mp hX_indep.iIndep)
        s (f := fun i => (fun ω => X ω i.1 i.2) ⁻¹' E i)
        (fun i hi => MeasurableSpace.measurableSet_comap.mpr ⟨E i, hE i hi, rfl⟩)
    have hEprod : μ (⋂ i ∈ s, (fun ω => ε ω i.1 i.2) ⁻¹' F i) = ∏ i ∈ s, μ ((fun ω => ε ω i.1 i.2) ⁻¹' F i) :=
      ((iIndep_iff (fun i => MeasurableSpace.comap (fun ω => ε ω i.1 i.2) (inferInstance : MeasurableSpace ℝ)) μ).mp hε_indep.iIndep)
        s (f := fun i => (fun ω => ε ω i.1 i.2) ⁻¹' F i)
        (fun i hi => MeasurableSpace.measurableSet_comap.mpr ⟨F i, hF i hi, rfl⟩)
    have hsingle : ∀ i ∈ s, μ (f i) = μ ((fun ω => X ω i.1 i.2) ⁻¹' E i) * μ ((fun ω => ε ω i.1 i.2) ⁻¹' F i) := by
      intro i hi
      rw [hf_eq i hi]
      exact (h_indep.indepSet_of_measurableSet (hXmeas i hi) (hEmeas i hi)).measure_inter_eq_mul
    rw [hset, hI, hXprod, hEprod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    exact (hsingle i hi).symm
  exact iIndepSets.iIndep hm_le π hpi hgen hsets
  /- @proof-region region.target-node.session.36f248022b0c4133 end -/

end
end Statlib.Imported

