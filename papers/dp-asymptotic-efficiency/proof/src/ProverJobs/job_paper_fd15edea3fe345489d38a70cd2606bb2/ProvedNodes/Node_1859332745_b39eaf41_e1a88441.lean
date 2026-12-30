import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

set_option autoImplicit false in
theorem positive_partition_of_finite_label_condexp_b39eaf41 : ∀ {X A : Type*} [mX : MeasurableSpace X] [Finite A]
    (P : Measure X) [IsProbabilityMeasure P]
    (L : X → A) (hL : @Measurable X A mX (⊤ : MeasurableSpace A) L)
    {d : ℕ} (s : X → Vec d) (hs : Measurable s) (hsL2 : MemLp s 2 P),
    ∃ part : PositivePartition P,
      (fun x : X => (cellProb part (part.label x))⁻¹ •
        (∫ y in part.label ⁻¹' {part.label x}, s y ∂P))
        =ᵐ[P]
      ((condExpL2 (Vec d) ℝ (μ := P) hL.comap_le (hsL2.toLp s)).val : Lp (Vec d) 2 P) := by
  /- @proof-region region.target-node.session.02831028ec6091dc begin -/
  intro X A mX _ P _ L hL d s hs hsL2
  classical
  let F : A → Set X := fun a => L ⁻¹' {a}
  let B := {a : A // P (F a) ≠ 0}
  have hgood : ∀ᵐ x ∂P, P (F (L x)) ≠ 0 := by
    rw [ae_iff]
    have hnull : P (⋃ a : A, if P (F a) = 0 then F a else ∅) = 0 := by
      apply measure_iUnion_null
      intro a
      by_cases h : P (F a) = 0 <;> simp [h]
    have heq : {x | ¬ P (F (L x)) ≠ 0} =
        (⋃ a : A, if P (F a) = 0 then F a else ∅) := by
      ext x
      simp only [Set.mem_setOf_eq, not_ne_iff, Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨L x, by simp [h, F]⟩
      · rintro ⟨a, ha⟩
        by_cases h : P (F a) = 0
        · have hx : L x = a := by simpa [h, F] using ha
          simpa [hx] using h
        · simp [h] at ha
    rw [heq, hnull]
  have hex : ∃ x, P (F (L x)) ≠ 0 := by
    by_contra! h
    have hf : ∀ᵐ x ∂P, False := hgood.mono fun x hx => hx (h x)
    simp [ae_iff] at hf
  obtain ⟨x₀, hx₀⟩ := hex
  let b₀ : B := ⟨L x₀, hx₀⟩
  let r : A → B := fun a => if h : P (F a) ≠ 0 then ⟨a, h⟩ else b₀
  letI : Fintype B := Fintype.ofFinite B
  let e := Fintype.equivFin B
  let lab : X → Fin (Fintype.card B) := fun x => e (r (L x))
  have hlabG : @Measurable X _ (MeasurableSpace.comap L (⊤ : MeasurableSpace A)) _ lab := by
    intro t ht
    apply MeasurableSpace.measurableSet_comap.mpr
    exact ⟨(fun a => e (r a)) ⁻¹' t, by trivial, rfl⟩
  have hlab : Measurable lab := fun t ht => hL.comap_le _ (hlabG ht)
  have hcell (j : Fin (Fintype.card B)) : lab ⁻¹' {j} =ᶠ[ae P] F (e.symm j).val := by
    filter_upwards [hgood] with x hx
    change (lab x = j) = (L x = (e.symm j).val)
    change (e (r (L x)) = j) = (L x = (e.symm j).val)
    rw [show r (L x) = ⟨L x, hx⟩ from dif_pos hx]
    apply propext
    constructor
    · intro h
      exact congrArg Subtype.val (e.injective (h.trans (e.apply_symm_apply j).symm))
    · intro h
      exact (congrArg e (Subtype.ext h)).trans (e.apply_symm_apply j)
  let part : PositivePartition P :=
    { size := Fintype.card B
      label := lab
      measurable_label := hlab
      positive := by
        intro j
        change 0 < (P (lab ⁻¹' {j})).toReal
        rw [measure_congr (hcell j)]
        exact ENNReal.toReal_pos (e.symm j).property (measure_ne_top P _) }
  let G := MeasurableSpace.comap L (⊤ : MeasurableSpace A)
  have hm : G ≤ mX := hL.comap_le
  let c := MeasureTheory.condExp G P s
  have hc : @Measurable X (Vec d) G _ c := stronglyMeasurable_condExp.measurable
  have hc_eq {x y : X} (hxy : L x = L y) : c x = c y := by
    have hpre : @MeasurableSet X G (c ⁻¹' {c y}) := hc (MeasurableSet.singleton (c y))
    obtain ⟨t, _, ht⟩ := MeasurableSpace.measurableSet_comap.mp hpre
    have hy : L y ∈ t := by
      change y ∈ L ⁻¹' t
      rw [ht]
      simp
    have hx : x ∈ c ⁻¹' {c y} := by
      rw [← ht]
      change L x ∈ t
      simpa only [hxy] using hy
    simpa using hx
  have hF (a : A) : @MeasurableSet X G (F a) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨{a}, by trivial, rfl⟩
  have hsint : Integrable s P := hsL2.integrable (by norm_num)
  have hFint (x : X) : (∫ y in F (L x), s y ∂P) = P.real (F (L x)) • c x := by
    calc
      (∫ y in F (L x), s y ∂P) = ∫ y in F (L x), c y ∂P :=
        (setIntegral_condExp hm hsint (hF (L x))).symm
      _ = ∫ _ in F (L x), c x ∂P := by
        apply setIntegral_congr_ae (hm _ (hF (L x)))
        exact Filter.Eventually.of_forall fun y hy => hc_eq hy
      _ = P.real (F (L x)) • c x := setIntegral_const _
  have hL2 : ((condExpL2 (Vec d) ℝ (μ := P) hm (hsL2.toLp s)).val : Lp (Vec d) 2 P)
      =ᵐ[P] c := hsL2.condExpL2_ae_eq_condExp hm
  refine ⟨part, EventuallyEq.trans ?_ hL2.symm⟩
  filter_upwards [hgood] with x hx
  have hj : (e.symm (lab x)).val = L x := by
    simp [lab, r, hx]
  have hC : lab ⁻¹' {lab x} =ᶠ[ae P] F (L x) := by
    simpa only [hj] using hcell (lab x)
  change (P.real (lab ⁻¹' {lab x}))⁻¹ • (∫ y in lab ⁻¹' {lab x}, s y ∂P) = c x
  have hmass : P.real (lab ⁻¹' {lab x}) = P.real (F (L x)) :=
    congrArg ENNReal.toReal (measure_congr hC)
  rw [hmass, Measure.restrict_congr_set hC, hFint, smul_smul, inv_mul_cancel₀, one_smul]
  exact (ENNReal.toReal_pos hx (measure_ne_top P _)).ne'
  /- @proof-region region.target-node.session.02831028ec6091dc end -/

end Statlib.Imported

