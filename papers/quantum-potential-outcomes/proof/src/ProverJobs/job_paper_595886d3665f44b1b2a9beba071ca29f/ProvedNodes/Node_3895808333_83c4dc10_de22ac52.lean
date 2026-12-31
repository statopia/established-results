import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Vocabulary
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base

namespace PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
noncomputable section

set_option autoImplicit false in
theorem trial_fiber_laws_83c4dc10 : ∀ {S R Ω : Type*} [DecidableEq S] [DecidableEq R] [MeasurableSpace Ω]
    {arms : Finset (S × R)} {Y : R → Type*} [∀ r : R, Fintype (Y r)] {n : ℕ}
    (trial : ATETrial arms Y n Ω) (size : ATEArm arms → ℕ)
    (hsizePos : ∀ g : ATEArm arms, 0 < size g)
    (hsizeSum : (∑ g : ATEArm arms, size g) = n)
    (hcomplete : trial.completeRandomization size)
    (hconsistent : trial.quantumConsistency)
    (hrandomized : trial.randomizedAssignment)
    (hindep : trial.conditionallyIndependent)
    (b : (g : ATEArm arms) → Y g.val.2 → ℝ),
    let Allocation := Fin n → ATEArm arms
    let Record := Σ g : ATEArm arms, Y g.val.2
    letI : MeasurableSpace Allocation := ⊤
    letI : MeasurableSpace Record := ⊤
    let P := trial.law.toMeasure
    let A : Measure Allocation := Measure.map trial.alloc P
    let valid := fun gamma : Allocation =>
      ∀ g : ATEArm arms, (ATETrial.assigned gamma g).card = size g
    let admissible : Finset Allocation := @Finset.filter Allocation valid
      (Classical.decPred valid) Finset.univ
    let fiber := fun gamma : Allocation => ProbabilityTheory.cond P (trial.allocEvent gamma)
    let p := fun (i : Fin n) (g : ATEArm arms) (y : Y g.val.2) =>
      P.real (trial.potentialEvent i g y)
    let mu := fun (i : Fin n) (g : ATEArm arms) => ateWeightedMean (p i g) (b g)
    let v := fun (i : Fin n) (g : ATEArm arms) => ateWeightedVar (p i g) (b g)
    let W := fun (i : Fin n) (ω : Ω) => trial.score b ω i
    (∀ gamma : Allocation, 0 < A.real {gamma} ↔ gamma ∈ admissible) ∧
    (∑ gamma ∈ admissible, A.real {gamma}) = 1 ∧
    P = ∑ gamma ∈ admissible, A {gamma} • fiber gamma ∧
    (∀ gamma : Allocation, gamma ∈ admissible →
      IsProbabilityMeasure (fiber gamma) ∧
      fiber gamma (trial.allocEvent gamma) = 1 ∧
      (∀ (i : Fin n) (y : Y (gamma i).val.2),
        (fiber gamma).real {ω : Ω | trial.record ω i = (⟨gamma i, y⟩ : Record)} =
          p i (gamma i) y) ∧
      iIndepFun (fun (i : Fin n) (ω : Ω) => (trial.record ω i : Record)) (fiber gamma) ∧
      iIndepFun W (fiber gamma) ∧
      (∀ i : Fin n, (∫ ω, W i ω ∂(fiber gamma)) = mu i (gamma i) ∧
        ProbabilityTheory.variance (W i) (fiber gamma) = v i (gamma i))) ∧
    (∀ B : ℝ, 0 ≤ B →
      (∀ (i : Fin n) (g : ATEArm arms),
        ∀ᵐ ω ∂P, |b g (trial.potential i g ω)| ≤ B) →
      (∀ (gamma : Allocation), gamma ∈ admissible → ∀ i : Fin n,
        ∀ᵐ ω ∂(fiber gamma), |W i ω| ≤ B) ∧
      (∀ (i : Fin n) (g : ATEArm arms), |mu i g| ≤ B ∧ 0 ≤ v i g ∧ v i g ≤ B ^ (2 : ℕ))) ∧
    (∀ F : Ω → ℝ, Integrable F P →
      (∫ ω, F ω ∂P) = ∑ gamma ∈ admissible, A.real {gamma} * (∫ ω, F ω ∂(fiber gamma))) ∧
    (∀ F : Ω → ℂ, Integrable F P →
      (∫ ω, F ω ∂P) = ∑ gamma ∈ admissible, A.real {gamma} • (∫ ω, F ω ∂(fiber gamma))) := by
  /- @proof-region region.target-node.session.11b741cccdc38e68 begin -/
  classical
  intro S R Ω _ _ _ arms Y _ n trial size hsizePos hsizeSum hcomplete hconsistent
    hrandomized hindep b Allocation Record P A valid admissible fiber p mu v W
  unfold ATETrial.completeRandomization at hcomplete
  unfold ATETrial.quantumConsistency at hconsistent
  unfold ATETrial.randomizedAssignment at hrandomized
  unfold ATETrial.conditionallyIndependent at hindep
  have hP : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  have hmem (gamma : Allocation) : gamma ∈ admissible ↔ valid gamma := by
    simp [admissible]
  have hrecord (i : Fin n) : @Measurable Ω Record _ ⊤ (fun ω => trial.record ω i) := by
    have he : @Measurable (Fin n → Record) Record ⊤ ⊤ (fun r => r i) :=
      fun _ _ => MeasurableSpace.measurableSet_top
    exact he.comp trial.measurableRecord
  have halloc : @Measurable Ω Allocation _ ⊤ trial.alloc := by
    have he : @Measurable (Fin n → Record) Allocation ⊤ ⊤ (fun r i => (r i).1) :=
      fun _ _ => MeasurableSpace.measurableSet_top
    exact he.comp trial.measurableRecord
  have hEvent (gamma : Allocation) : MeasurableSet (trial.allocEvent gamma) := by
    change MeasurableSet (trial.alloc ⁻¹' {gamma})
    exact halloc (by simp)
  have hA (gamma : Allocation) : A {gamma} = P (trial.allocEvent gamma) := by
    exact Measure.map_apply halloc (by simp)
  have hmass (gamma : Allocation) : P.real (trial.allocEvent gamma) =
      if valid gamma then (admissible.card : ℝ)⁻¹ else 0 := by
    have he := hcomplete gamma
    dsimp only at he
    have hs : ∀ (d : DecidablePred valid), @Finset.filter Allocation valid d Finset.univ = admissible := by
      intro d
      ext γ
      simp [admissible]
    by_cases h : valid gamma
    · rw [if_pos h]
      change P.real (trial.allocEvent gamma) = _ at he
      split_ifs at he with hh
      · convert he using 2
        exact congrArg (fun s : Finset Allocation => (s.card : ℝ)) (hs _).symm
      · exact (hh h).elim
    · rw [if_neg h]
      split_ifs at he with hh
      · exact (h hh).elim
      · exact he
  have hposP (gamma : Allocation) : 0 < P.real (trial.allocEvent gamma) ↔ gamma ∈ admissible := by
    rw [hmass]
    split_ifs with h
    · have hm := (hmem gamma).mpr h
      have hc : 0 < admissible.card := Finset.card_pos.mpr ⟨gamma, hm⟩
      simp [hm, inv_pos.mpr (by exact_mod_cast hc : 0 < (admissible.card : ℝ))]
    · simp [hmem, h]
  have hposA (gamma : Allocation) : 0 < A.real {gamma} ↔ gamma ∈ admissible := by
    simpa only [measureReal_def, hA] using hposP gamma
  have hne (gamma : Allocation) (hg : gamma ∈ admissible) : P (trial.allocEvent gamma) ≠ 0 := by
    intro hz
    have hp := (hposP gamma).mpr hg
    simp [measureReal_def, hz] at hp
  have hzero (gamma : Allocation) (hg : gamma ∉ admissible) : P (trial.allocEvent gamma) = 0 := by
    by_contra hn
    exact hg ((hposP gamma).mp (ENNReal.toReal_pos hn (measure_ne_top P _)))
  have hpartition (s : Set Ω) (hs : MeasurableSet s) :
      P s = ∑ gamma ∈ admissible, P (s ∩ trial.allocEvent gamma) := by
    have hu : (⋃ gamma ∈ (Finset.univ : Finset Allocation), s ∩ trial.allocEvent gamma) = s := by
      ext ω
      simp only [Finset.mem_univ, Set.mem_iUnion, exists_const, Set.mem_inter_iff]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨trial.alloc ω, h, rfl⟩⟩
    have hsub : (∑ γ ∈ admissible, P (s ∩ trial.allocEvent γ)) =
        ∑ γ : Allocation, P (s ∩ trial.allocEvent γ) :=
      Finset.sum_subset (Finset.subset_univ admissible) (fun γ _ hg =>
        measure_mono_null Set.inter_subset_right (hzero γ hg))
    rw [hsub]
    conv_lhs => rw [← hu]
    apply measure_biUnion_finset (f := fun γ : Allocation => s ∩ trial.allocEvent γ)
    · intro γ _ δ _ hgd
      refine Set.disjoint_left.mpr (fun ω hγ hδ => hgd ?_)
      have hγ' : trial.alloc ω = γ := hγ.2
      have hδ' : trial.alloc ω = δ := hδ.2
      exact hγ'.symm.trans hδ'
    · exact fun γ _ => hs.inter (hEvent γ)
  have hweight : (∑ gamma ∈ admissible, A.real {gamma}) = 1 := by
    simp only [measureReal_def, hA]
    rw [← ENNReal.toReal_sum (f := fun γ => P (trial.allocEvent γ)) (fun γ _ => measure_ne_top P _)]
    have he := hpartition Set.univ MeasurableSet.univ
    simp only [Set.univ_inter, hP.measure_univ] at he
    rw [← he]
    rfl
  have hscale (gamma : Allocation) (hg : gamma ∈ admissible) :
      A {gamma} • fiber gamma = P.restrict (trial.allocEvent gamma) := by
    change A {gamma} • ((P (trial.allocEvent gamma))⁻¹ • P.restrict (trial.allocEvent gamma)) = _
    rw [hA, smul_smul, ENNReal.mul_inv_cancel (hne gamma hg) (measure_ne_top P _), one_smul]
  have hmix : P = ∑ gamma ∈ admissible, A {gamma} • fiber gamma := by
    ext s hs
    rw [Measure.finset_sum_apply, hpartition s hs]
    exact Finset.sum_congr rfl (fun γ hg => by rw [hscale γ hg, Measure.restrict_apply hs])
  have hIntR (F : Ω → ℝ) (hF : Integrable F P) :
      (∫ ω, F ω ∂P) = ∑ gamma ∈ admissible, A.real {gamma} * (∫ ω, F ω ∂(fiber gamma)) := by
    conv_lhs => rw [hmix]
    rw [integral_finset_sum_measure (fun γ hg => by
      rw [hscale γ hg]
      exact hF.mono_measure Measure.restrict_le_self)]
    exact Finset.sum_congr rfl (fun γ _ => integral_smul_measure F (A {γ}))
  have hIntC (F : Ω → ℂ) (hF : Integrable F P) :
      (∫ ω, F ω ∂P) = ∑ gamma ∈ admissible, A.real {gamma} • (∫ ω, F ω ∂(fiber gamma)) := by
    conv_lhs => rw [hmix]
    rw [integral_finset_sum_measure (fun γ hg => by
      rw [hscale γ hg]
      exact hF.mono_measure Measure.restrict_le_self)]
    exact Finset.sum_congr rfl (fun γ _ => integral_smul_measure F (A {γ}))
  letI : MeasurableSpace Record := ⊤
  have hfprob (γ : Allocation) (hg : γ ∈ admissible) : IsProbabilityMeasure (fiber γ) :=
    cond_isProbabilityMeasure (hne γ hg)
  have hself (γ : Allocation) (hg : γ ∈ admissible) : fiber γ (trial.allocEvent γ) = 1 :=
    cond_apply_self (hne γ hg) (measure_ne_top P _)
  have hfr (γ : Allocation) (s : Set Ω) : (fiber γ).real s =
      P.real (trial.allocEvent γ ∩ s) / P.real (trial.allocEvent γ) := by
    change (P[|trial.allocEvent γ]).real s = _
    rw [measureReal_def, cond_apply (hEvent γ), ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp only [measureReal_def, div_eq_mul_inv, mul_comm]
  have htag (γ : Allocation) (hg : γ ∈ admissible) (i : Fin n) (y : Y (γ i).val.2) :
      (fiber γ).real {ω : Ω | trial.record ω i = (⟨γ i, y⟩ : Record)} = p i (γ i) y := by
    have hp := (hposP γ).mpr hg
    have he := hconsistent γ hp i y
    unfold ATETrial.condProb at he
    rw [hfr, Set.inter_comm (trial.allocEvent γ), he, Set.inter_comm, hrandomized]
    change (P.real (trial.allocEvent γ) * p i (γ i) y) / P.real (trial.allocEvent γ) = _
    field_simp
  have hind (γ : Allocation) (hg : γ ∈ admissible) :
      iIndepFun (fun (i : Fin n) (ω : Ω) => (trial.record ω i : Record)) (fiber γ) := by
    letI : IsProbabilityMeasure (fiber γ) := hfprob γ hg
    let f : Fin n → Ω → Record := fun i ω => trial.record ω i
    have hf (i : Fin n) : Measurable (f i) := hrecord i
    have hj : Measurable (fun ω i => f i ω) := measurable_pi_lambda _ hf
    letI (i : Fin n) : IsProbabilityMeasure (Measure.map (f i) (fiber γ)) :=
      Measure.isProbabilityMeasure_map (hf i).aemeasurable
    letI : IsProbabilityMeasure (Measure.map (fun ω i => f i ω) (fiber γ)) :=
      Measure.isProbabilityMeasure_map hj.aemeasurable
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable)).mpr
    apply ext_iff_measureReal_singleton.mpr
    intro y
    have he := hindep γ ((hposP γ).mpr hg) y
    unfold ATETrial.condProb at he
    have hjoint : (fun ω i => f i ω) ⁻¹' {y} = {ω | ∀ i, trial.record ω i = y i} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      exact ⟨fun h i => congrFun h i, funext⟩
    simp only [measureReal_def, Measure.map_apply hj (measurableSet_singleton y), hjoint,
      Measure.pi_singleton, ENNReal.toReal_prod,
      Measure.map_apply (hf _) (measurableSet_singleton _)]
    simp only [← measureReal_def, hfr]
    simpa only [Set.inter_comm] using he
  have hscore : W = fun (i : Fin n) (ω : Ω) => b (trial.record ω i).1 (trial.record ω i).2 := by
    rfl
  have hindW (γ : Allocation) (hg : γ ∈ admissible) : iIndepFun W (fiber γ) := by
    rw [hscore]
    exact (hind γ hg).comp (fun _ (r : Record) => b r.1 r.2)
      (fun _ _ _ => MeasurableSpace.measurableSet_top)
  have hAE (γ : Allocation) (hg : γ ∈ admissible) :
      ∀ᵐ ω ∂(fiber γ), trial.alloc ω = γ := by
    letI : IsProbabilityMeasure (fiber γ) := hfprob γ hg
    rw [ae_iff]
    change fiber γ (trial.allocEvent γ)ᶜ = 0
    rw [measure_compl (hEvent γ) (measure_ne_top _ _), hself γ hg,
      IsProbabilityMeasure.measure_univ, tsub_self]
  have hmuW (i : Fin n) : Measurable (W i) := by
    rw [hscore]
    have hf : Measurable (fun r : Record => b r.1 r.2) :=
      fun _ _ => MeasurableSpace.measurableSet_top
    exact hf.comp (hrecord i)
  have htagMeas (i : Fin n) (g : ATEArm arms) :
      Measurable (fun ω => (⟨g, trial.potential i g ω⟩ : Record)) := by
    letI : MeasurableSpace (Y g.val.2) := ⊤
    have ht : Measurable (fun y : Y g.val.2 => (⟨g, y⟩ : Record)) :=
      fun _ _ => MeasurableSpace.measurableSet_top
    exact ht.comp (trial.measurablePotential i g)
  have htransport (γ : Allocation) (hg : γ ∈ admissible) (i : Fin n) :
      Measure.map (fun ω => trial.record ω i) (fiber γ) =
        Measure.map (fun ω => (⟨γ i, trial.potential i (γ i) ω⟩ : Record)) P := by
    have hm := htagMeas i (γ i)
    letI : IsProbabilityMeasure (fiber γ) := hfprob γ hg
    letI : IsProbabilityMeasure (Measure.map (fun ω => trial.record ω i) (fiber γ)) :=
      Measure.isProbabilityMeasure_map (hrecord i).aemeasurable
    letI : IsProbabilityMeasure (Measure.map (fun ω => (⟨γ i, trial.potential i (γ i) ω⟩ : Record)) P) :=
      Measure.isProbabilityMeasure_map hm.aemeasurable
    apply ext_iff_measureReal_singleton.mpr
    rintro ⟨g, y⟩
    rw [measureReal_def, measureReal_def, Measure.map_apply (hrecord i) (measurableSet_singleton _),
      Measure.map_apply hm (measurableSet_singleton _)]
    by_cases h : g = γ i
    · subst g
      have hset : (fun ω => (⟨γ i, trial.potential i (γ i) ω⟩ : Record)) ⁻¹' {⟨γ i, y⟩} =
          trial.potentialEvent i (γ i) y := by
        ext ω
        simp [ATETrial.potentialEvent]
      rw [hset]
      exact htag γ hg i y
    · have hr : (fiber γ) ((fun ω => trial.record ω i) ⁻¹' {⟨g, y⟩}) = 0 := by
        apply measure_mono_null _ (ae_iff.mp (hAE γ hg))
        intro ω hw he
        have htag' : trial.record ω i = (⟨g, y⟩ : Record) := hw
        exact h ((congrArg Sigma.fst htag').symm.trans (congrFun he i))
      have ht : (fun ω => (⟨γ i, trial.potential i (γ i) ω⟩ : Record)) ⁻¹' {⟨g, y⟩} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hw
        have he : (⟨γ i, trial.potential i (γ i) ω⟩ : Record) = ⟨g, y⟩ := hw
        exact h (congrArg Sigma.fst he).symm
      simp [hr, ht]
  have htransInt (γ : Allocation) (hg : γ ∈ admissible) (i : Fin n) (f : ℝ → ℝ) :
      (∫ ω, f (W i ω) ∂(fiber γ)) = ∫ ω, f (b (γ i) (trial.potential i (γ i) ω)) ∂P := by
    let k : Record → ℝ := fun r => f (b r.1 r.2)
    have hk : Measurable k := fun _ _ => MeasurableSpace.measurableSet_top
    have hm := htagMeas i (γ i)
    calc
      _ = ∫ r, k r ∂(Measure.map (fun ω => trial.record ω i) (fiber γ)) :=
        (integral_map (hrecord i).aemeasurable hk.aestronglyMeasurable).symm
      _ = ∫ r, k r ∂(Measure.map (fun ω => (⟨γ i, trial.potential i (γ i) ω⟩ : Record)) P) := by
        rw [htransport γ hg i]
      _ = _ := integral_map hm.aemeasurable hk.aestronglyMeasurable
  have hpotInt (i : Fin n) (g : ATEArm arms) (f : Y g.val.2 → ℝ) :
      (∫ ω, f (trial.potential i g ω) ∂P) = ∑ y, p i g y * f y := by
    letI : MeasurableSpace (Y g.val.2) := ⊤
    let Q : Measure (Y g.val.2) := Measure.map (trial.potential i g) P
    have hm : Measurable f := fun _ _ => MeasurableSpace.measurableSet_top
    have hp := trial.measurablePotential i g
    letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hp.aemeasurable
    have hI : Integrable f Q := by
      apply Integrable.of_bound hm.aestronglyMeasurable (∑ y, ‖f y‖)
      exact Filter.Eventually.of_forall (fun y => Finset.single_le_sum (fun z _ => norm_nonneg (f z)) (Finset.mem_univ y))
    calc
      _ = ∫ y, f y ∂Q := (integral_map hp.aemeasurable hm.aestronglyMeasurable).symm
      _ = _ := by
        rw [integral_fintype f hI]
        apply Finset.sum_congr rfl
        intro y _
        rw [measureReal_def, Measure.map_apply hp (measurableSet_singleton y)]
        rfl
  have hpotMeas (i : Fin n) (g : ATEArm arms) : Measurable (fun ω => b g (trial.potential i g ω)) := by
    have hm : @Measurable (Y g.val.2) ℝ ⊤ _ (b g) := fun _ _ => MeasurableSpace.measurableSet_top
    exact hm.comp (trial.measurablePotential i g)
  have hpotMean (i : Fin n) (g : ATEArm arms) :
      (∫ ω, b g (trial.potential i g ω) ∂P) = mu i g := by
    rw [hpotInt]
    simp [mu, ateWeightedMean, mul_comm]
  have hpotVar (i : Fin n) (g : ATEArm arms) :
      variance (fun ω => b g (trial.potential i g ω)) P = v i g := by
    rw [variance_eq_integral (hpotMeas i g).aemeasurable, hpotMean]
    rw [hpotInt i g (fun y => (b g y - mu i g) ^ 2)]
    simp [v, mu, ateWeightedVar, mul_comm]
  refine ⟨hposA, hweight, hmix, ?_, ?_, hIntR, hIntC⟩
  · intro γ hg
    refine ⟨hfprob γ hg, hself γ hg, htag γ hg, hind γ hg, hindW γ hg, fun i => ?_⟩
    have hMean : (∫ ω, W i ω ∂(fiber γ)) = mu i (γ i) :=
      (htransInt γ hg i id).trans (hpotMean i (γ i))
    refine ⟨hMean, ?_⟩
    rw [variance_eq_integral (hmuW i).aemeasurable, hMean]
    rw [htransInt γ hg i (fun x => (x - mu i (γ i)) ^ 2)]
    rw [← hpotVar i (γ i), variance_eq_integral (hpotMeas i (γ i)).aemeasurable, hpotMean]
  · intro B hB hbound
    constructor
    · intro γ hg i
      rw [ae_iff]
      let t : Set Record := {r | ¬ |b r.1 r.2| ≤ B}
      have ht : MeasurableSet t := MeasurableSpace.measurableSet_top
      calc
        _ = (Measure.map (fun ω => trial.record ω i) (fiber γ)) t :=
          (Measure.map_apply (hrecord i) ht).symm
        _ = (Measure.map (fun ω => (⟨γ i, trial.potential i (γ i) ω⟩ : Record)) P) t := by
          rw [htransport γ hg i]
        _ = 0 := (Measure.map_apply (htagMeas i (γ i)) ht).trans (ae_iff.mp (hbound i (γ i)))
    · intro i g
      let X : Ω → ℝ := fun ω => b g (trial.potential i g ω)
      have hm : Measurable X := hpotMeas i g
      have hb : ∀ᵐ ω ∂P, |X ω| ≤ B := hbound i g
      rw [← hpotMean i g, ← hpotVar i g]
      refine ⟨?_, variance_nonneg _ _, ?_⟩
      · have hi : Integrable (fun ω => |X ω|) P := by
          apply Integrable.of_bound (hm.abs.aestronglyMeasurable) B
          filter_upwards [hb] with ω hω
          simpa using hω
        calc
          _ ≤ ∫ ω, |X ω| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _ : Ω, B ∂P := integral_mono_ae hi (integrable_const B) hb
          _ = B := by simp
      · have hIcc : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (-B) B := by
          filter_upwards [hb] with ω hω
          exact abs_le.mp hω
        convert variance_le_sq_of_bounded hIcc hm.aemeasurable using 1 <;> ring
  /- @proof-region region.target-node.session.11b741cccdc38e68 end -/

end

end Statlib.Imported

