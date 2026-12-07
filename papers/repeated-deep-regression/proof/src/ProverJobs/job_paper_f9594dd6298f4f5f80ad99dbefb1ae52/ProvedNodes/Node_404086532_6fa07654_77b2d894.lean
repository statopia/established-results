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
theorem statopia_math_node_404086532_6fa07654 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Ωp : Type*} [MeasurableSpace Ωp]
    (n m : ℕ) (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (Y : Ωp → Fin n → Fin m → ℝ) (Z : Ωp → Fin n → Fin m → 𝒳)
    (hY_meas : ∀ p : Fin n × Fin m, Measurable (fun ω => Y ω p.1 p.2))
    (hZ_meas : ∀ p : Fin n × Fin m, Measurable (fun ω => Z ω p.1 p.2))
    (hpair_ind : μ.map (fun ω => fun p : Fin n × Fin m => (Y ω p.1 p.2, Z ω p.1 p.2))
      = Measure.pi (fun p : Fin n × Fin m =>
          μ.map (fun ω => (Y ω p.1 p.2, Z ω p.1 p.2))))
    (hpair_prod : ∀ p : Fin n × Fin m,
      μ.map (fun ω => (Y ω p.1 p.2, Z ω p.1 p.2))
        = Measure.prod (μ.map (fun ω => Y ω p.1 p.2))
            (μ.map (fun ω => Z ω p.1 p.2))),
    Indep (noiseBlock Y) (designBlock Z) μ := by
  /- @proof-region region.target-node.session.a76f315a3f200817 begin -/
  intro 𝒳 inst𝒳 Ωp instΩp n m μ instμ Y Z hY_meas hZ_meas hpair_ind hpair_prod
  let U : Ωp → (Fin n × Fin m → ℝ) := fun ω p => Y ω p.1 p.2
  let V : Ωp → (Fin n × Fin m → 𝒳) := fun ω p => Z ω p.1 p.2
  let P : Ωp → (Fin n × Fin m → ℝ × 𝒳) := fun ω p => (Y ω p.1 p.2, Z ω p.1 p.2)
  let Q : Fin n × Fin m → Measure ℝ := fun p => μ.map (fun ω => Y ω p.1 p.2)
  let R : Fin n × Fin m → Measure 𝒳 := fun p => μ.map (fun ω => Z ω p.1 p.2)
  let Φ : (Fin n × Fin m → ℝ × 𝒳) → (Fin n × Fin m → ℝ) × (Fin n × Fin m → 𝒳) :=
    fun g => (fun p => (g p).1, fun p => (g p).2)
  let boxR : Set (Set (Fin n × Fin m → ℝ)) :=
    Set.univ.pi '' Set.univ.pi (fun _ => {s : Set ℝ | MeasurableSet s})
  let boxX : Set (Set (Fin n × Fin m → 𝒳)) :=
    Set.univ.pi '' Set.univ.pi (fun _ => {s : Set 𝒳 | MeasurableSet s})
  have hU : Measurable U := measurable_pi_iff.mpr hY_meas
  have hV : Measurable V := measurable_pi_iff.mpr hZ_meas
  have hP : Measurable P := measurable_pi_iff.mpr (fun p => (hY_meas p).prodMk (hZ_meas p))
  have hprod_meas : ∀ {s : Set ℝ} {t : Set 𝒳}, MeasurableSet s → MeasurableSet t →
      MeasurableSet (s ×ˢ t) := by
    intro s t hs ht
    rw [show s ×ˢ t = Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t from by ext x; simp [Set.mem_prod]]
    exact (measurable_fst hs).inter (measurable_snd ht)
  have hproj : ∀ p : Fin n × Fin m, Measurable (fun g : Fin n × Fin m → ℝ × 𝒳 => g p) :=
    measurable_pi_iff.mp measurable_id
  have hΦ : Measurable Φ :=
    Measurable.prodMk
      (measurable_pi_iff.mpr (fun p => measurable_fst.comp (hproj p)))
      (measurable_pi_iff.mpr (fun p => measurable_snd.comp (hproj p)))
  have hQ1 : ∀ p, Q p Set.univ = 1 := by
    intro p
    show (μ.map (fun ω => Y ω p.1 p.2)) Set.univ = 1
    rw [Measure.map_apply (hY_meas p) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hR1 : ∀ p, R p Set.univ = 1 := by
    intro p
    show (μ.map (fun ω => Z ω p.1 p.2)) Set.univ = 1
    rw [Measure.map_apply (hZ_meas p) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hpair_law : Measure.map P μ = Measure.pi (fun p => (Q p).prod (R p)) := by
    have hkey : (fun p : Fin n × Fin m => μ.map (fun ω => (Y ω p.1 p.2, Z ω p.1 p.2)))
        = (fun p => (Q p).prod (R p)) := by
      funext p
      exact hpair_prod p
    rw [show Measure.map P μ = Measure.pi (fun p : Fin n × Fin m =>
      μ.map (fun ω => (Y ω p.1 p.2, Z ω p.1 p.2))) from hpair_ind, hkey]
  have hgenR : MeasurableSpace.generateFrom boxR
      = (inferInstance : MeasurableSpace (Fin n × Fin m → ℝ)) := by
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le
        (m := (inferInstance : MeasurableSpace (Fin n × Fin m → ℝ))) ?_
      intro t ht
      obtain ⟨s, hs, rfl⟩ := ht
      exact MeasurableSet.univ_pi (fun i => hs i (Set.mem_univ i))
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le
        (m := MeasurableSpace.generateFrom (Set.univ.pi '' Set.univ.pi
          (fun _ : Fin n × Fin m => {s : Set ℝ | MeasurableSet s}))) ?_
      intro t ht
      obtain ⟨i, A, hA, rfl⟩ := ht
      have hmems : (fun j : Fin n × Fin m => if j = i then A else (Set.univ : Set ℝ))
          ∈ Set.univ.pi (fun _ : Fin n × Fin m => {s : Set ℝ | MeasurableSet s}) := by
        simp only [Set.mem_univ_pi]
        intro j
        by_cases h : j = i
        · subst h
          simpa using hA
        · simp [h]
      have heq : Function.eval i ⁻¹' A
          = Set.univ.pi (fun j : Fin n × Fin m => if j = i then A else (Set.univ : Set ℝ)) := by
        ext f
        simp only [Set.mem_preimage, Set.mem_univ_pi]
        constructor
        · intro hf j
          by_cases h : j = i
          · subst h
            simpa using hf
          · simp [h]
        · intro hf
          show f i ∈ A
          simpa using hf i
      rw [heq]
      exact MeasurableSpace.measurableSet_generateFrom ⟨_, hmems, rfl⟩
  have hgenX : MeasurableSpace.generateFrom boxX
      = (inferInstance : MeasurableSpace (Fin n × Fin m → 𝒳)) := by
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le
        (m := (inferInstance : MeasurableSpace (Fin n × Fin m → 𝒳))) ?_
      intro t ht
      obtain ⟨s, hs, rfl⟩ := ht
      exact MeasurableSet.univ_pi (fun i => hs i (Set.mem_univ i))
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le
        (m := MeasurableSpace.generateFrom (Set.univ.pi '' Set.univ.pi
          (fun _ : Fin n × Fin m => {s : Set 𝒳 | MeasurableSet s}))) ?_
      intro t ht
      obtain ⟨i, A, hA, rfl⟩ := ht
      have hmems : (fun j : Fin n × Fin m => if j = i then A else (Set.univ : Set 𝒳))
          ∈ Set.univ.pi (fun _ : Fin n × Fin m => {s : Set 𝒳 | MeasurableSet s}) := by
        simp only [Set.mem_univ_pi]
        intro j
        by_cases h : j = i
        · subst h
          simpa using hA
        · simp [h]
      have heq : Function.eval i ⁻¹' A
          = Set.univ.pi (fun j : Fin n × Fin m => if j = i then A else (Set.univ : Set 𝒳)) := by
        ext f
        simp only [Set.mem_preimage, Set.mem_univ_pi]
        constructor
        · intro hf j
          by_cases h : j = i
          · subst h
            simpa using hf
          · simp [h]
        · intro hf
          show f i ∈ A
          simpa using hf i
      rw [heq]
      exact MeasurableSpace.measurableSet_generateFrom ⟨_, hmems, rfl⟩
  have hboxR_pi : IsPiSystem boxR := isPiSystem_pi
  have hboxX_pi : IsPiSystem boxX := isPiSystem_pi
  have hfinR : (Measure.pi Q).FiniteSpanningSetsIn boxR :=
    Measure.FiniteSpanningSetsIn.pi (fun p => Measure.toFiniteSpanningSetsIn (Q p))
  have hfinX : (Measure.pi R).FiniteSpanningSetsIn boxX :=
    Measure.FiniteSpanningSetsIn.pi (fun p => Measure.toFiniteSpanningSetsIn (R p))
  have hrearr : Measure.map Φ (Measure.pi (fun p => (Q p).prod (R p)))
      = (Measure.pi Q).prod (Measure.pi R) := by
    have hbox : ∀ s ∈ boxR, ∀ t ∈ boxX,
        (Measure.map Φ (Measure.pi (fun p => (Q p).prod (R p)))) (s ×ˢ t)
          = (Measure.pi Q) s * (Measure.pi R) t := by
      intro s hs t ht
      obtain ⟨A, hA, rfl⟩ := hs
      obtain ⟨B, hB, rfl⟩ := ht
      have hAp : ∀ p, MeasurableSet (A p) := fun p => hA p (Set.mem_univ p)
      have hBp : ∀ p, MeasurableSet (B p) := fun p => hB p (Set.mem_univ p)
      rw [Measure.map_apply hΦ (by
        rw [show Set.univ.pi A ×ˢ Set.univ.pi B
            = Prod.fst ⁻¹' Set.univ.pi A ∩ Prod.snd ⁻¹' Set.univ.pi B from by
          ext x; simp [Set.mem_prod]]
        exact (measurable_fst (MeasurableSet.univ_pi hAp)).inter
          (measurable_snd (MeasurableSet.univ_pi hBp)))]
      have hpre : Φ ⁻¹' (Set.univ.pi A ×ˢ Set.univ.pi B)
          = Set.univ.pi (fun p => A p ×ˢ B p) := by
        ext g
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Φ]
        exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
      rw [hpre, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun p _ => Measure.prod_prod (A p) (B p))
    exact (Measure.prod_eq_generateFrom (C := boxR) (D := boxX) hgenR hgenX
      hboxR_pi hboxX_pi hfinR hfinX hbox).symm
  have hUlaw : Measure.map U μ = Measure.pi Q := by
    refine (Measure.pi_eq (μ := Q) (μ' := Measure.map U μ) ?_).symm
    intro A hA
    rw [Measure.map_apply hU (MeasurableSet.univ_pi hA)]
    have hpre : U ⁻¹' Set.univ.pi A
        = P ⁻¹' Set.univ.pi (fun p => A p ×ˢ (Set.univ : Set 𝒳)) := by
      ext ω
      simp [U, P, Set.mem_univ_pi]
    rw [hpre, ← Measure.map_apply hP (MeasurableSet.univ_pi (fun p => hprod_meas (hA p) MeasurableSet.univ)),
      hpair_law, Measure.pi_pi]
    exact Finset.prod_congr rfl (fun p _ => by rw [Measure.prod_prod, hR1 p, mul_one])
  have hVlaw : Measure.map V μ = Measure.pi R := by
    refine (Measure.pi_eq (μ := R) (μ' := Measure.map V μ) ?_).symm
    intro B hB
    rw [Measure.map_apply hV (MeasurableSet.univ_pi hB)]
    have hpre : V ⁻¹' Set.univ.pi B
        = P ⁻¹' Set.univ.pi (fun p => (Set.univ : Set ℝ) ×ˢ B p) := by
      ext ω
      simp [V, P, Set.mem_univ_pi]
    rw [hpre, ← Measure.map_apply hP (MeasurableSet.univ_pi (fun p => hprod_meas MeasurableSet.univ (hB p))),
      hpair_law, Measure.pi_pi]
    exact Finset.prod_congr rfl (fun p _ => by rw [Measure.prod_prod, hQ1 p, one_mul])
  have hjoint : Measure.map (fun ω => (U ω, V ω)) μ
      = (Measure.map U μ).prod (Measure.map V μ) := by
    have step1 : Measure.map (fun ω => (U ω, V ω)) μ = Measure.map Φ (Measure.map P μ) := by
      rw [Measure.map_map hΦ hP]
      congr 1
    rw [step1, hpair_law, hrearr, hUlaw, hVlaw]
  have key : IndepFun U V μ :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mpr hjoint
  exact key
  /- @proof-region region.target-node.session.a76f315a3f200817 end -/

end
end Statlib.Imported

