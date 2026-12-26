import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base

namespace PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem product_coupling_independent_pairs_00b2659f : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (X Y : Fin n → Ω → Fin d → ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindX : iIndepFun X μ) (hindY : iIndepFun Y μ),
    iIndepFun (fun i (p : Ω × Ω) => (X i p.1, Y i p.2)) (μ.prod μ) ∧
    ∀ f : (Fin d → ℝ) → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      ∫ p : Ω × Ω,
          (f (sumVec (fun i (p : Ω × Ω) => X i p.1) p)
            - f (sumVec (fun i (p : Ω × Ω) => Y i p.2) p)) ∂(μ.prod μ) =
        ∫ ω : Ω,
          (f (sumVec X ω) - f (sumVec Y ω)) ∂μ := by
  /- @proof-region region.target-node.session.7e985e53585aee2e begin -/
  intro Ω _ μ _ n d hn hd X Y hX hY hindX hindY
  constructor
  · have hZ : ∀ i, Measurable (fun p : Ω × Ω => (X i p.1, Y i p.2)) := by
      intro i
      measurability
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hZ i).aemeasurable)]
    have hmapX : Measure.map (fun ω (i : Fin n) => X i ω) μ =
        Measure.pi (fun i => Measure.map (X i) μ) :=
      (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).mp hindX
    have hmapY : Measure.map (fun ω (i : Fin n) => Y i ω) μ =
        Measure.pi (fun i => Measure.map (Y i) μ) :=
      (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hY i).aemeasurable)).mp hindY
    let ΨX : Ω → (Fin n → (Fin d → ℝ)) := fun ω i => X i ω
    let ΨY : Ω → (Fin n → (Fin d → ℝ)) := fun ω i => Y i ω
    have hΨX_meas : Measurable ΨX := measurable_pi_iff.mpr fun i => hX i
    have hΨY_meas : Measurable ΨY := measurable_pi_iff.mpr fun i => hY i
    have hdist : (Measure.map ΨX μ).prod (Measure.map ΨY μ) =
        Measure.map (Prod.map ΨX ΨY) (μ.prod μ) :=
      Measure.map_prod_map μ μ hΨX_meas hΨY_meas
    let eFun : ((Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ))) →
        (Fin n → ((Fin d → ℝ) × (Fin d → ℝ))) :=
      fun u i => (u.1 i, u.2 i)
    have heFun_meas : Measurable eFun := by
      apply measurable_pi_iff.mpr
      intro i
      measurability
    have hmarg : (fun i : Fin n =>
          Measure.map (fun p : Ω × Ω => (X i p.1, Y i p.2)) (μ.prod μ)) =
        (fun i : Fin n =>
          (Measure.map (X i) μ).prod (Measure.map (Y i) μ)) := by
      funext i
      exact (Measure.map_prod_map μ μ (hX i) (hY i)).symm
    rw [hmarg]
    have hdist' : (Measure.pi fun i => Measure.map (X i) μ).prod
          (Measure.pi fun i => Measure.map (Y i) μ) =
        Measure.map (Prod.map ΨX ΨY) (μ.prod μ) := by
      simpa [ΨX, ΨY, hmapX, hmapY] using hdist
    have hpi_pair : Measure.pi (fun i =>
          (Measure.map (X i) μ).prod (Measure.map (Y i) μ)) =
        Measure.map eFun ((Measure.pi fun i => Measure.map (X i) μ).prod
          (Measure.pi fun i => Measure.map (Y i) μ)) := by
      let A := Fin d → ℝ
      let C : Set (Set (A × A)) :=
        {s | ∃ u v : Set A, MeasurableSet u ∧ MeasurableSet v ∧ s = u ×ˢ v}
      have hC_pi : IsPiSystem C := by
        rintro s ⟨u, v, hu, hv, rfl⟩ t ⟨u', v', hu', hv', rfl⟩ _
        refine ⟨u ∩ u', v ∩ v', hu.inter hu', hv.inter hv', ?_⟩
        ext p
        simp only [Set.mem_inter_iff, Set.mem_prod]
        constructor
        · intro h; exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
        · intro h; exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
      have hC_gen : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace (A × A)) := by
        apply le_antisymm
        · apply MeasurableSpace.generateFrom_le
          rintro s ⟨u, v, hu, hv, rfl⟩
          exact measurableSet_prod.mpr (Or.inl ⟨hu, hv⟩)
        · change MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace A) ⊔
              MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace A) ≤
            MeasurableSpace.generateFrom C
          apply sup_le
          · rw [MeasurableSpace.comap_eq_generateFrom]
            apply MeasurableSpace.generateFrom_le
            rintro t ⟨s, hs, rfl⟩
            apply MeasurableSpace.measurableSet_generateFrom
            refine ⟨s, Set.univ, hs, MeasurableSet.univ, ?_⟩
            ext p
            simp
          · rw [MeasurableSpace.comap_eq_generateFrom]
            apply MeasurableSpace.generateFrom_le
            rintro t ⟨s, hs, rfl⟩
            apply MeasurableSpace.measurableSet_generateFrom
            refine ⟨Set.univ, s, MeasurableSet.univ, hs, ?_⟩
            ext p
            simp
      refine Measure.pi_eq_generateFrom
        (μ := fun i : Fin n =>
          (Measure.map (X i) μ).prod (Measure.map (Y i) μ))
        (C := fun _ : Fin n => C) ?_ ?_ ?_ ?_
      · intro i
        exact hC_gen
      · intro i
        exact hC_pi
      · intro i
        refine
          { set := fun _ => Set.univ ×ˢ Set.univ
            set_mem := ?_
            finite := ?_
            spanning := ?_ }
        · intro k
          exact ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, rfl⟩
        · intro k
          simp [Measure.prod_prod]
        · ext p
          simp
      · intro u hu
        classical
        choose a b ha hb heq using hu
        have hbox : Set.univ.pi u = Set.univ.pi (fun i => a i ×ˢ b i) := by
          ext p
          rw [Set.mem_univ_pi, Set.mem_univ_pi]
          constructor
          · intro h i
            rw [← heq i]
            exact h i
          · intro h i
            rw [heq i]
            exact h i
        have hmeas_box : MeasurableSet (Set.univ.pi u) := by
          apply MeasurableSet.univ_pi
          intro i
          rw [heq i]
          exact measurableSet_prod.mpr (Or.inl ⟨ha i, hb i⟩)
        rw [Measure.map_apply heFun_meas hmeas_box]
        rw [hbox]
        simp only [heq]
        have hpre : eFun ⁻¹' (Set.univ.pi fun i => a i ×ˢ b i) =
            (Set.univ.pi a) ×ˢ (Set.univ.pi b) := by
          ext p
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, eFun]
          exact forall_and
        rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
        simp_rw [Measure.prod_prod]
        rw [Finset.prod_mul_distrib]
    calc
      Measure.map (fun (p : Ω × Ω) (i : Fin n) => (X i p.1, Y i p.2)) (μ.prod μ)
          = Measure.map (eFun ∘ Prod.map ΨX ΨY) (μ.prod μ) := by
              congr 1
      _ = Measure.map eFun (Measure.map (Prod.map ΨX ΨY) (μ.prod μ)) := by
              rw [Measure.map_map heFun_meas]
              measurability
      _ = Measure.map eFun ((Measure.pi fun i => Measure.map (X i) μ).prod
            (Measure.pi fun i => Measure.map (Y i) μ)) := by
              rw [← hdist']
      _ = Measure.pi (fun i =>
            (Measure.map (X i) μ).prod (Measure.map (Y i) μ)) := hpi_pair.symm
  · intro f hf hb
    let g : Ω → ℝ := fun ω => f (sumVec X ω)
    let h : Ω → ℝ := fun ω => f (sumVec Y ω)
    have hsumX : Measurable (fun ω => sumVec X ω) := by
      unfold sumVec
      exact Finset.measurable_sum Finset.univ (fun i _ => hX i)
    have hsumY : Measurable (fun ω => sumVec Y ω) := by
      unfold sumVec
      exact Finset.measurable_sum Finset.univ (fun i _ => hY i)
    have hg : Measurable g := hf.comp hsumX
    have hh : Measurable h := hf.comp hsumY
    rcases hb with ⟨C, hC⟩
    have hg_int : Integrable g μ :=
      Integrable.of_bound hg.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun x => by
          simpa [g, Real.norm_eq_abs] using hC (sumVec X x))
    have hh_int : Integrable h μ :=
      Integrable.of_bound hh.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun x => by
          simpa [h, Real.norm_eq_abs] using hC (sumVec Y x))
    let G : Ω × Ω → ℝ := fun p => g p.1
    let H : Ω × Ω → ℝ := fun p => h p.2
    have hG_meas : Measurable G := hg.comp measurable_fst
    have hH_meas : Measurable H := hh.comp measurable_snd
    have hG_int : Integrable G (μ.prod μ) :=
      Integrable.of_bound hG_meas.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p => by
          simpa [G, Real.norm_eq_abs] using hC (sumVec X p.1))
    have hH_int : Integrable H (μ.prod μ) :=
      Integrable.of_bound hH_meas.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p => by
          simpa [H, Real.norm_eq_abs] using hC (sumVec Y p.2))
    have hprodG : ∫ p : Ω × Ω, G p ∂(μ.prod μ) = ∫ ω : Ω, g ω ∂μ := by
      rw [MeasureTheory.integral_prod G hG_int]
      simp [G]
    have hprodH : ∫ p : Ω × Ω, H p ∂(μ.prod μ) = ∫ ω : Ω, h ω ∂μ := by
      rw [MeasureTheory.integral_prod H hH_int]
      simp [H]
    change ∫ p : Ω × Ω, (f (sumVec X p.1) - f (sumVec Y p.2)) ∂(μ.prod μ) =
      ∫ ω : Ω, (g ω - h ω) ∂μ
    calc
      ∫ p : Ω × Ω, (f (sumVec X p.1) - f (sumVec Y p.2)) ∂(μ.prod μ)
          = ∫ p : Ω × Ω, (G p - H p) ∂(μ.prod μ) := rfl
      _ = ∫ p : Ω × Ω, G p ∂(μ.prod μ) - ∫ p : Ω × Ω, H p ∂(μ.prod μ) :=
        MeasureTheory.integral_sub hG_int hH_int
      _ = ∫ ω : Ω, g ω ∂μ - ∫ ω : Ω, h ω ∂μ := by rw [hprodG, hprodH]
      _ = ∫ ω : Ω, (g ω - h ω) ∂μ :=
        (MeasureTheory.integral_sub hg_int hh_int).symm
  /- @proof-region region.target-node.session.7e985e53585aee2e end -/

end Statlib.Imported

