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
theorem statopia_math_node_1980288874_66bbae27 : ∀ (ι : Type*) [Fintype ι] [DecidableEq ι]
    (𝒳 : Type*) [MeasurableSpace 𝒳]
    (α : ι → Measure ℝ) (ξ : ι → Measure 𝒳)
    (hα : ∀ p, IsProbabilityMeasure (α p)) (hξ : ∀ p, IsProbabilityMeasure (ξ p)),
    let ρ : Measure (ι → (ℝ × 𝒳) × (ℝ × 𝒳)) :=
      Measure.pi (fun p => ((α p).prod (ξ p)).prod ((α p).prod (ξ p)));
    let D : (ι → (ℝ × 𝒳) × (ℝ × 𝒳)) → (ι → ℝ) × (ι → 𝒳) :=
      (fun q => ((fun p => (q p).1.1 - (q p).2.1), (fun p => (q p).1.2)));
    let Ds : (ι → Bool) → (ι → (ℝ × 𝒳) × (ℝ × 𝒳)) → (ι → ℝ) × (ι → 𝒳) :=
      (fun σ q => ((fun p => (if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1)),
        (fun p => (q p).1.2)));
    (∀ σ : ι → Bool, ρ.map (Ds σ) = ρ.map D) ∧
      (∀ (Φ : (ι → ℝ) → (ι → 𝒳) → ℝ), Measurable (Function.uncurry Φ) →
        (∀ v y, 0 ≤ Φ v y) →
          ∀ σ : ι → Bool,
            (∫⁻ q, ENNReal.ofReal
                (Φ (fun p => (q p).1.1 - (q p).2.1) (fun p => (q p).1.2)) ∂ρ) =
              ∫⁻ q, ENNReal.ofReal
                (Φ (fun p => (if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1))
                  (fun p => (q p).1.2)) ∂ρ) ∧
      (∀ (Φ : (ι → ℝ) → (ι → 𝒳) → ℝ), Measurable (Function.uncurry Φ) →
        (∃ M : ℝ, ∀ v y, |Φ v y| ≤ M) →
          ∀ σ : ι → Bool,
            (∫ q, Φ (fun p => (q p).1.1 - (q p).2.1) (fun p => (q p).1.2) ∂ρ) =
              ∫ q, Φ (fun p => (if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1))
                (fun p => (q p).1.2) ∂ρ) ∧
      (∀ (Φ : (ι → ℝ) → (ι → 𝒳) → ℝ), Measurable (Function.uncurry Φ) →
        (∀ v y, 0 ≤ Φ v y) →
          (∫⁻ q, ENNReal.ofReal
              (Φ (fun p => (q p).1.1 - (q p).2.1) (fun p => (q p).1.2)) ∂ρ) =
            ∫⁻ q, ((Fintype.card (ι → Bool) : ℝ≥0∞))⁻¹ *
              (∑ σ : ι → Bool, ENNReal.ofReal
                (Φ (fun p => (if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1))
                  (fun p => (q p).1.2))) ∂ρ) ∧
      (∀ (Φ : (ι → ℝ) → (ι → 𝒳) → ℝ), Measurable (Function.uncurry Φ) →
        (∃ M : ℝ, ∀ v y, |Φ v y| ≤ M) →
          (∫ q, Φ (fun p => (q p).1.1 - (q p).2.1) (fun p => (q p).1.2) ∂ρ) =
            ∫ q, ((Fintype.card (ι → Bool) : ℝ))⁻¹ *
              (∑ σ : ι → Bool,
                Φ (fun p => (if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1))
                  (fun p => (q p).1.2)) ∂ρ) := by
  /- @proof-region region.target-node.session.c61f676361dac07e begin -/
  intro ι _ _ 𝒳 _ α ξ hα hξ
  classical
  dsimp only
  set ρ : Measure (ι → (ℝ × 𝒳) × (ℝ × 𝒳)) :=
    Measure.pi (fun p => ((α p).prod (ξ p)).prod ((α p).prod (ξ p))) with hρ
  set D : (ι → (ℝ × 𝒳) × (ℝ × 𝒳)) → (ι → ℝ) × (ι → 𝒳) :=
    (fun q => ((fun p => (q p).1.1 - (q p).2.1), (fun p => (q p).1.2))) with hD
  set Ds : (ι → Bool) → (ι → (ℝ × 𝒳) × (ℝ × 𝒳)) → (ι → ℝ) × (ι → 𝒳) :=
    (fun σ q => ((fun p => (if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1)),
      (fun p => (q p).1.2))) with hDs
  have hDm : Measurable D := by rw [hD]; fun_prop
  have hDsm : ∀ σ : ι → Bool, Measurable (Ds σ) := by intro σ; rw [hDs]; fun_prop
  have hflip : ∀ (p : ι) (s : ℝ), (s = 1 ∨ s = -1) →
      (((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
          (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (s * (z.1.1 - z.2.1), z.1.2))
        = (((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
          (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (z.1.1 - z.2.1, z.1.2)) := by
    intro p s hs
    have hκm : Measurable (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => ((z.1.1, z.2.1), z.1.2)) := by
      fun_prop
    have hFm : Measurable (Prod.map (fun d : ℝ => s * d) (id : 𝒳 → 𝒳)) := by fun_prop
    have hgm : Measurable (fun w : ℝ × ℝ => w.1 - w.2) := by fun_prop
    have hrearr : (((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
        (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => ((z.1.1, z.2.1), z.1.2))
        = ((α p).prod (α p)).prod (ξ p) := by
      have hinner : ∀ (t : Set 𝒳), MeasurableSet t → ∀ (u : Set (ℝ × ℝ)), MeasurableSet u →
          ((((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
            (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => ((z.1.1, z.2.1), z.1.2))) (u ×ˢ t)
          = (((α p).prod (α p)).prod (ξ p)) (u ×ˢ t) := by
        intro t ht u hu
        have hkey : ((((((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
              (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => ((z.1.1, z.2.1), z.1.2))).restrict
                (Set.univ ×ˢ t)).map Prod.fst)
            = (((((α p).prod (α p)).prod (ξ p)).restrict (Set.univ ×ˢ t)).map Prod.fst) := by
          haveI : IsFiniteMeasure ((((((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
              (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => ((z.1.1, z.2.1), z.1.2))).restrict
                (Set.univ ×ˢ t)).map Prod.fst) :=
            ⟨by
              rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
              exact measure_lt_top _ _⟩
          refine Measure.ext_prod (fun {A B} hA hB => ?_)
          have hset : Prod.fst ⁻¹' (A ×ˢ B) ∩ ((Set.univ : Set (ℝ × ℝ)) ×ˢ t)
              = (A ×ˢ B) ×ˢ t := by
            ext z
            simp [Set.mem_prod]
          have hpre : (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => ((z.1.1, z.2.1), z.1.2)) ⁻¹'
              ((A ×ˢ B) ×ˢ t) = (A ×ˢ t) ×ˢ (B ×ˢ (Set.univ : Set 𝒳)) := by
            ext z
            simp [Set.mem_prod]
            tauto
          rw [Measure.map_apply measurable_fst (hA.prod hB),
            Measure.map_apply measurable_fst (hA.prod hB),
            Measure.restrict_apply ((hA.prod hB).preimage measurable_fst),
            Measure.restrict_apply ((hA.prod hB).preimage measurable_fst), hset,
            Measure.map_apply hκm ((hA.prod hB).prod ht), hpre]
          simp only [Measure.prod_prod, (hξ p).measure_univ, mul_one]
          rw [mul_right_comm]
        have h' : ((Measure.map (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => ((z.1.1, z.2.1), z.1.2))
              (((α p).prod (ξ p)).prod ((α p).prod (ξ p)))).restrict (Set.univ ×ˢ t) |>.map
                Prod.fst) u
            = (((((α p).prod (α p)).prod (ξ p)).restrict (Set.univ ×ˢ t)).map Prod.fst) u := by
          rw [hkey]
        rw [Measure.map_apply measurable_fst hu, Measure.map_apply measurable_fst hu,
          Measure.restrict_apply (hu.preimage measurable_fst),
          Measure.restrict_apply (hu.preimage measurable_fst)] at h'
        have hset1 : Prod.fst ⁻¹' u ∩ ((Set.univ : Set (ℝ × ℝ)) ×ˢ t) = u ×ˢ t := by
          ext z
          simp [Set.mem_prod]
        rw [hset1] at h'
        exact h'
      haveI : IsFiniteMeasure ((((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
          (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => ((z.1.1, z.2.1), z.1.2))) :=
        ⟨by
          rw [Measure.map_apply hκm MeasurableSet.univ, Set.preimage_univ]
          exact measure_lt_top _ _⟩
      refine Measure.ext_prod (fun {A B} hA hB => ?_)
      exact hinner B hB A hA
    have hdiff : (((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
        (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (z.1.1 - z.2.1, z.1.2))
        = (((α p).prod (α p)).map (fun w : ℝ × ℝ => w.1 - w.2)).prod (ξ p) := by
      have hfac : (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (z.1.1 - z.2.1, z.1.2))
          = (Prod.map (fun w : ℝ × ℝ => w.1 - w.2) (id : 𝒳 → 𝒳)) ∘
            (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => ((z.1.1, z.2.1), z.1.2)) := by
        funext z
        rfl
      have hstep : (((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
          ((Prod.map (fun w : ℝ × ℝ => w.1 - w.2) (id : 𝒳 → 𝒳)) ∘
            (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => ((z.1.1, z.2.1), z.1.2)))
          = ((((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
              (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => ((z.1.1, z.2.1), z.1.2))).map
              (Prod.map (fun w : ℝ × ℝ => w.1 - w.2) (id : 𝒳 → 𝒳)) :=
        (Measure.map_map (μ := ((α p).prod (ξ p)).prod ((α p).prod (ξ p)))
          (f := fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => ((z.1.1, z.2.1), z.1.2))
          (g := Prod.map (fun w : ℝ × ℝ => w.1 - w.2) (id : 𝒳 → 𝒳))
          (by fun_prop) hκm).symm
      rw [hfac, hstep, hrearr,
        (Measure.map_prod_map ((α p).prod (α p)) (ξ p)
          (f := fun w : ℝ × ℝ => w.1 - w.2) (g := id) (by fun_prop) measurable_id).symm,
        Measure.map_id]
    have hsmul : (((α p).prod (α p)).map (fun w : ℝ × ℝ => w.1 - w.2)).map
        (fun d : ℝ => s * d) = ((α p).prod (α p)).map (fun w : ℝ × ℝ => w.1 - w.2) := by
      have hcases : ((fun d : ℝ => s * d) = id) ∨ ((fun d : ℝ => s * d) = fun d => -d) := by
        rcases hs with h | h
        · left; funext d; simp [h]
        · right; funext d; simp [h]
      rcases hcases with h | h
      · rw [h, Measure.map_id]
      · rw [h]
        have hneg : (((α p).prod (α p)).map (fun w : ℝ × ℝ => w.1 - w.2)).map (fun d : ℝ => -d)
            = ((α p).prod (α p)).map (fun w : ℝ × ℝ => w.2 - w.1) := by
          rw [Measure.map_map (μ := (α p).prod (α p))
            (f := fun w : ℝ × ℝ => w.1 - w.2) (g := fun d : ℝ => -d)
            (by fun_prop) (by fun_prop)]
          congr 1
          funext w
          simp
        rw [hneg]
        have hsw : ((α p).prod (α p)).map (fun w : ℝ × ℝ => w.2 - w.1)
            = (((α p).prod (α p)).map Prod.swap).map (fun w : ℝ × ℝ => w.1 - w.2) :=
          (Measure.map_map (μ := (α p).prod (α p))
            (f := Prod.swap) (g := fun w : ℝ × ℝ => w.1 - w.2)
            (by fun_prop) (by fun_prop)).symm
        rw [hsw, Measure.prod_swap]
    have hfs : (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (s * (z.1.1 - z.2.1), z.1.2))
        = (Prod.map (fun d : ℝ => s * d) (id : 𝒳 → 𝒳)) ∘
          (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (z.1.1 - z.2.1, z.1.2)) := by
      funext z
      rfl
    have hstep2 : (((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
        ((Prod.map (fun d : ℝ => s * d) (id : 𝒳 → 𝒳)) ∘
          (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (z.1.1 - z.2.1, z.1.2)))
        = ((((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
            (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (z.1.1 - z.2.1, z.1.2))).map
            (Prod.map (fun d : ℝ => s * d) (id : 𝒳 → 𝒳)) :=
      (Measure.map_map (μ := ((α p).prod (ξ p)).prod ((α p).prod (ξ p)))
        (f := fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (z.1.1 - z.2.1, z.1.2))
        (g := Prod.map (fun d : ℝ => s * d) (id : 𝒳 → 𝒳))
        (by fun_prop) (by fun_prop)).symm
    calc (((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
          (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (s * (z.1.1 - z.2.1), z.1.2))
        = (((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
            ((Prod.map (fun d : ℝ => s * d) (id : 𝒳 → 𝒳)) ∘
              (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (z.1.1 - z.2.1, z.1.2))) := by rw [hfs]
      _ = ((((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
            (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (z.1.1 - z.2.1, z.1.2))).map
            (Prod.map (fun d : ℝ => s * d) (id : 𝒳 → 𝒳)) := hstep2
      _ = (((((α p).prod (α p)).map (fun w : ℝ × ℝ => w.1 - w.2))).prod (ξ p)).map
            (Prod.map (fun d : ℝ => s * d) (id : 𝒳 → 𝒳)) := by rw [hdiff]
      _ = (((((α p).prod (α p)).map (fun w : ℝ × ℝ => w.1 - w.2))).map (fun d : ℝ => s * d)).prod
            ((ξ p).map (id : 𝒳 → 𝒳)) :=
          (Measure.map_prod_map (((α p).prod (α p)).map (fun w : ℝ × ℝ => w.1 - w.2)) (ξ p)
            (f := fun d : ℝ => s * d) (g := id) (by fun_prop) measurable_id).symm
      _ = (((α p).prod (α p)).map (fun w : ℝ × ℝ => w.1 - w.2)).prod (ξ p) := by
          rw [hsmul, Measure.map_id]
      _ = (((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
            (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (z.1.1 - z.2.1, z.1.2)) := hdiff.symm
  have hmain : ∀ σ : ι → Bool, ρ.map (Ds σ) = ρ.map D := by
    intro σ
    have key : ρ.map (fun q : ι → (ℝ × 𝒳) × (ℝ × 𝒳) => fun p => ((q p).1.1 - (q p).2.1, (q p).1.2))
        = ρ.map (fun q : ι → (ℝ × 𝒳) × (ℝ × 𝒳) =>
            fun p => ((if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1), (q p).1.2)) := by
      rw [hρ]
      have h1 : (Measure.pi (fun p => ((α p).prod (ξ p)).prod ((α p).prod (ξ p)))).map
          (fun q => fun p => ((q p).1.1 - (q p).2.1, (q p).1.2))
          = Measure.pi (fun p => (((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
              (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => (z.1.1 - z.2.1, z.1.2))) :=
        Measure.pi_map_pi (μ := fun p => ((α p).prod (ξ p)).prod ((α p).prod (ξ p)))
          (f := fun p (z : (ℝ × 𝒳) × (ℝ × 𝒳)) => (z.1.1 - z.2.1, z.1.2))
          (fun p => by fun_prop)
      have h2 : (Measure.pi (fun p => ((α p).prod (ξ p)).prod ((α p).prod (ξ p)))).map
          (fun q => fun p => ((if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1), (q p).1.2))
          = Measure.pi (fun p => (((α p).prod (ξ p)).prod ((α p).prod (ξ p))).map
              (fun z : (ℝ × 𝒳) × (ℝ × 𝒳) => ((if σ p then (1 : ℝ) else -1) * (z.1.1 - z.2.1), z.1.2))) :=
        Measure.pi_map_pi (μ := fun p => ((α p).prod (ξ p)).prod ((α p).prod (ξ p)))
          (f := fun p (z : (ℝ × 𝒳) × (ℝ × 𝒳)) => ((if σ p then (1 : ℝ) else -1) * (z.1.1 - z.2.1), z.1.2))
          (fun p => by fun_prop)
      rw [h1, h2]
      congr 1
      funext p
      exact (hflip p _ (by cases hp : σ p <;> simp)).symm
    have hmapD : ρ.map D = (ρ.map (fun q : ι → (ℝ × 𝒳) × (ℝ × 𝒳) =>
        fun p => ((q p).1.1 - (q p).2.1, (q p).1.2))).map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ 𝒳 ι) := by
      rw [hD]
      exact (Measure.map_map (μ := ρ) (f := fun q : ι → (ℝ × 𝒳) × (ℝ × 𝒳) =>
          fun p => ((q p).1.1 - (q p).2.1, (q p).1.2))
        (g := MeasurableEquiv.arrowProdEquivProdArrow ℝ 𝒳 ι)
        (MeasurableEquiv.measurable _) (by fun_prop)).symm
    have hmapDs : ρ.map (Ds σ) = (ρ.map (fun q : ι → (ℝ × 𝒳) × (ℝ × 𝒳) =>
        fun p => ((if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1), (q p).1.2))).map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ 𝒳 ι) := by
      rw [hDs]
      exact (Measure.map_map (μ := ρ) (f := fun q : ι → (ℝ × 𝒳) × (ℝ × 𝒳) =>
          fun p => ((if σ p then (1 : ℝ) else -1) * ((q p).1.1 - (q p).2.1), (q p).1.2))
        (g := MeasurableEquiv.arrowProdEquivProdArrow ℝ 𝒳 ι)
        (MeasurableEquiv.measurable _) (by fun_prop)).symm
    rw [hmapDs, hmapD, key]
  refine ⟨hmain, ?_, ?_, ?_, ?_⟩
  · intro Φ hΦ h0 σ
    show (∫⁻ q, (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (D q) ∂ρ)
        = ∫⁻ q, (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (Ds σ q) ∂ρ
    have hf : Measurable (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) :=
      hΦ.ennreal_ofReal
    have h1 : (∫⁻ q, (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (D q) ∂ρ)
        = ∫⁻ w : (ι → ℝ) × (ι → 𝒳), ENNReal.ofReal (Φ w.1 w.2) ∂(ρ.map D) :=
      (lintegral_map (μ := ρ) (g := D) (f := fun w => ENNReal.ofReal (Φ w.1 w.2)) hf hDm).symm
    have h2 : (∫⁻ q, (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (Ds σ q) ∂ρ)
        = ∫⁻ w : (ι → ℝ) × (ι → 𝒳), ENNReal.ofReal (Φ w.1 w.2) ∂(ρ.map (Ds σ)) :=
      (lintegral_map (μ := ρ) (g := Ds σ) (f := fun w => ENNReal.ofReal (Φ w.1 w.2)) hf (hDsm σ)).symm
    rw [h1, h2, hmain σ]
  · intro Φ hΦ hb σ
    show (∫ q, (Function.uncurry Φ) (D q) ∂ρ) = ∫ q, (Function.uncurry Φ) (Ds σ q) ∂ρ
    have hf : Measurable (Function.uncurry Φ) := hΦ
    have h1 : (∫ q, (Function.uncurry Φ) (D q) ∂ρ)
        = ∫ w : (ι → ℝ) × (ι → 𝒳), (Function.uncurry Φ) w ∂(ρ.map D) :=
      (integral_map (φ := D) (f := Function.uncurry Φ) hDm.aemeasurable
        hf.aestronglyMeasurable).symm
    have h2 : (∫ q, (Function.uncurry Φ) (Ds σ q) ∂ρ)
        = ∫ w : (ι → ℝ) × (ι → 𝒳), (Function.uncurry Φ) w ∂(ρ.map (Ds σ)) :=
      (integral_map (φ := Ds σ) (f := Function.uncurry Φ) (hDsm σ).aemeasurable
        hf.aestronglyMeasurable).symm
    rw [h1, h2, hmain σ]
  · intro Φ hΦ h0
    show (∫⁻ q, (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (D q) ∂ρ)
        = ∫⁻ q, ((Fintype.card (ι → Bool) : ℝ≥0∞))⁻¹ *
            (∑ σ : ι → Bool, (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (Ds σ q)) ∂ρ
    have hf : Measurable (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) :=
      hΦ.ennreal_ofReal
    have htc : ((Fintype.card (ι → Bool) : ℝ≥0∞)) ≠ ⊤ := ENNReal.coe_ne_top
    have h0c : ((Fintype.card (ι → Bool) : ℝ≥0∞)) ≠ 0 := by
      haveI : Nonempty (ι → Bool) := ⟨fun _ => true⟩
      have hk : (Fintype.card (ι → Bool) : ℝ≥0) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact ENNReal.coe_ne_zero.mpr hk
    have hX : (∫⁻ q, (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (D q) ∂ρ)
        = ∫⁻ w : (ι → ℝ) × (ι → 𝒳), ENNReal.ofReal (Φ w.1 w.2) ∂(ρ.map D) :=
      (lintegral_map (μ := ρ) (g := D) (f := fun w => ENNReal.ofReal (Φ w.1 w.2)) hf hDm).symm
    have hterm : ∀ σ : ι → Bool,
        (∫⁻ q, (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (Ds σ q) ∂ρ)
        = ∫⁻ w : (ι → ℝ) × (ι → 𝒳), ENNReal.ofReal (Φ w.1 w.2) ∂(ρ.map D) := by
      intro σ
      have h1 : (∫⁻ q, (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (Ds σ q) ∂ρ)
          = ∫⁻ w : (ι → ℝ) × (ι → 𝒳), ENNReal.ofReal (Φ w.1 w.2) ∂(ρ.map (Ds σ)) :=
        (lintegral_map (μ := ρ) (g := Ds σ) (f := fun w => ENNReal.ofReal (Φ w.1 w.2)) hf (hDsm σ)).symm
      rw [h1, hmain σ]
    have hconst : (∫⁻ q, ((Fintype.card (ι → Bool) : ℝ≥0∞))⁻¹ *
          (∑ σ : ι → Bool, (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (Ds σ q)) ∂ρ)
        = ((Fintype.card (ι → Bool) : ℝ≥0∞))⁻¹ *
          (∫⁻ q, (∑ σ : ι → Bool,
            (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (Ds σ q)) ∂ρ) :=
      lintegral_const_mul _ (Finset.measurable_sum Finset.univ (fun σ _ => hf.comp (hDsm σ)))
    have hsum : (∫⁻ q, (∑ σ : ι → Bool,
          (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (Ds σ q)) ∂ρ)
        = ∑ σ : ι → Bool,
          (∫⁻ q, (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (Ds σ q) ∂ρ) :=
      lintegral_finset_sum Finset.univ (fun σ _ => hf.comp (hDsm σ))
    have hfin : ((Fintype.card (ι → Bool) : ℝ≥0∞))⁻¹ *
          (∑ σ : ι → Bool,
            (∫⁻ w : (ι → ℝ) × (ι → 𝒳), ENNReal.ofReal (Φ w.1 w.2) ∂(ρ.map D)))
        = ∫⁻ w : (ι → ℝ) × (ι → 𝒳), ENNReal.ofReal (Φ w.1 w.2) ∂(ρ.map D) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc,
        ENNReal.inv_mul_cancel h0c htc, one_mul]
    rw [hX, hconst, hsum]
    rw [show (∑ σ : ι → Bool,
          (∫⁻ q, (fun w : (ι → ℝ) × (ι → 𝒳) => ENNReal.ofReal (Φ w.1 w.2)) (Ds σ q) ∂ρ))
        = ∑ σ : ι → Bool,
          (∫⁻ w : (ι → ℝ) × (ι → 𝒳), ENNReal.ofReal (Φ w.1 w.2) ∂(ρ.map D)) from
      Finset.sum_congr rfl (fun σ _ => hterm σ)]
    exact hfin.symm
  · intro Φ hΦ hb
    show (∫ q, (Function.uncurry Φ) (D q) ∂ρ)
        = ∫ q, ((Fintype.card (ι → Bool) : ℝ))⁻¹ *
            (∑ σ : ι → Bool, (Function.uncurry Φ) (Ds σ q)) ∂ρ
    obtain ⟨M, hM⟩ := hb
    have hFm : Measurable (Function.uncurry Φ) := hΦ
    haveI hρfin : IsFiniteMeasure ρ := by
      constructor
      rw [hρ, Measure.pi_univ]
      have hone : ∀ p : ι, ((α p).prod (ξ p)).prod ((α p).prod (ξ p)) Set.univ = 1 := by
        intro p
        have hu1 : (Set.univ : Set (ℝ × 𝒳)) = Set.univ ×ˢ Set.univ := by
          ext x
          simp
        have h1 : ((α p).prod (ξ p)) Set.univ = 1 := by
          rw [hu1, Measure.prod_prod, (hα p).measure_univ, (hξ p).measure_univ, mul_one]
        have hu2 : (Set.univ : Set ((ℝ × 𝒳) × (ℝ × 𝒳))) = Set.univ ×ˢ Set.univ := by
          ext x
          simp
        rw [hu2, Measure.prod_prod, h1, mul_one]
      rw [Finset.prod_congr rfl (fun p _ => hone p), Finset.prod_const_one]
      exact ENNReal.one_lt_top
    have hint : ∀ σ : ι → Bool, Integrable (fun q => (Function.uncurry Φ) (Ds σ q)) ρ := by
      intro σ
      refine Integrable.of_bound (f := fun q => (Function.uncurry Φ) (Ds σ q)) (C := M)
        (hFm.comp (hDsm σ)).aestronglyMeasurable ?_
      filter_upwards with q
      simpa using hM (Ds σ q).1 (Ds σ q).2
    have hX : (∫ q, (Function.uncurry Φ) (D q) ∂ρ)
        = ∫ w : (ι → ℝ) × (ι → 𝒳), (Function.uncurry Φ) w ∂(ρ.map D) :=
      (integral_map (φ := D) (f := Function.uncurry Φ) hDm.aemeasurable
        hFm.aestronglyMeasurable).symm
    have hterm : ∀ σ : ι → Bool, (∫ q, (Function.uncurry Φ) (Ds σ q) ∂ρ)
        = ∫ w : (ι → ℝ) × (ι → 𝒳), (Function.uncurry Φ) w ∂(ρ.map D) := by
      intro σ
      have h1 : (∫ q, (Function.uncurry Φ) (Ds σ q) ∂ρ)
          = ∫ w : (ι → ℝ) × (ι → 𝒳), (Function.uncurry Φ) w ∂(ρ.map (Ds σ)) :=
        (integral_map (φ := Ds σ) (f := Function.uncurry Φ) (hDsm σ).aemeasurable
          hFm.aestronglyMeasurable).symm
      rw [h1, hmain σ]
    have hconst : (∫ q, ((Fintype.card (ι → Bool) : ℝ))⁻¹ *
          (∑ σ : ι → Bool, (Function.uncurry Φ) (Ds σ q)) ∂ρ)
        = ((Fintype.card (ι → Bool) : ℝ))⁻¹ *
          (∫ q, (∑ σ : ι → Bool, (Function.uncurry Φ) (Ds σ q)) ∂ρ) :=
      integral_const_mul _ _
    have hsum : (∫ q, (∑ σ : ι → Bool, (Function.uncurry Φ) (Ds σ q)) ∂ρ)
        = ∑ σ : ι → Bool, (∫ q, (Function.uncurry Φ) (Ds σ q) ∂ρ) :=
      integral_finset_sum Finset.univ (fun σ _ => hint σ)
    have hcard0 : ((Fintype.card (ι → Bool) : ℝ)) ≠ 0 := by
      haveI : Nonempty (ι → Bool) := ⟨fun _ => true⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hfin : ((Fintype.card (ι → Bool) : ℝ))⁻¹ *
          (∑ σ : ι → Bool,
            (∫ w : (ι → ℝ) × (ι → 𝒳), (Function.uncurry Φ) w ∂(ρ.map D)))
        = ∫ w : (ι → ℝ) × (ι → 𝒳), (Function.uncurry Φ) w ∂(ρ.map D) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc,
        inv_mul_cancel₀ hcard0, one_mul]
    rw [hX, hconst, hsum]
    rw [show (∑ σ : ι → Bool, (∫ q, (Function.uncurry Φ) (Ds σ q) ∂ρ))
        = ∑ σ : ι → Bool,
          (∫ w : (ι → ℝ) × (ι → 𝒳), (Function.uncurry Φ) w ∂(ρ.map D)) from
      Finset.sum_congr rfl (fun σ _ => hterm σ)]
    exact hfin.symm
  /- @proof-region region.target-node.session.c61f676361dac07e end -/

end
end Statlib.Imported

