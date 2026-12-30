import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base

namespace PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CLTTrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CLTTrial))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem allocated_score_law_c5c11145 : ∀ {S R : Type*} {Y : R → Type*} {arms : Finset (S × R)}
    {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (trial : CLTTrial arms Y n Ω)
    (rho : Fin n → S → CLTMatrix d)
    (hrho : ∀ (i : Fin n) (a : S), Matrix.trace (rho i a) = 1)
    (M : (r : R) → Y r → CLTMatrix d)
    (hMSum : ∀ r : R, HasSum (M r) (1 : CLTMatrix d))
    (b : (g : CLTArm arms) → Y g.val.2 → ℝ)
    (hborn : ∀ (i : Fin n) (g : CLTArm arms) (y : Y g.val.2),
      trial.law.toMeasure.real (trial.potentialEvent i g y) =
        cltBorn (M g.val.2 y) (rho i g.val.1))
    (hconsistent : trial.quantumConsistency)
    (hrandomized : trial.randomizedAssignment)
    (hindep : trial.conditionallyIndependent)
    (B : ℝ) (hB : 0 < B)
    (hbounded : ∀ (i : Fin n) (g : CLTArm arms),
      ∀ᵐ ω ∂trial.law.toMeasure, |b g (trial.potential i g ω)| ≤ B),
    let p := fun (i : Fin n) (g : CLTArm arms) (y : Y g.val.2) =>
      cltBorn (M g.val.2 y) (rho i g.val.1)
    let L := fun (i : Fin n) (g : CLTArm arms) =>
      Measure.map (fun ω : Ω => b g (trial.potential i g ω)) trial.law.toMeasure
    (∀ (i : Fin n) (g : CLTArm arms),
      L i g (Set.Icc (-B) B) = 1 ∧
      (∫ x, x ∂(L i g)) = cltWeightedMean (p i g) (b g) ∧
      ProbabilityTheory.variance (id : ℝ → ℝ) (L i g) =
        cltWeightedVar (p i g) (b g)) ∧
    (∀ γ : Fin n → CLTArm arms, 0 < trial.law.toMeasure.real (trial.allocEvent γ) →
      Measure.map (trial.score b) (ProbabilityTheory.cond trial.law.toMeasure (trial.allocEvent γ)) =
        Measure.pi (α := fun _ : Fin n => ℝ) (fun i : Fin n => L i (γ i))) := by
  /- @proof-region region.target-node.session.86dd469b643a735f begin -/
  classical
  intro S R Y arms d n Ω mΩ trial rho hrho M hMSum b hborn hconsistent hrandomized hindep B hB hbounded
  dsimp only
  let μ := trial.law.toMeasure
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure trial.law.toMeasure)
  let p (i : Fin n) (g : CLTArm arms) (y : Y g.val.2) := cltBorn (M g.val.2 y) (rho i g.val.1)
  let L (i : Fin n) (g : CLTArm arms) := Measure.map (fun ω => b g (trial.potential i g ω)) μ
  change (∀ i g, L i g (Icc (-B) B) = 1 ∧ (∫ x, x ∂L i g) = cltWeightedMean (p i g) (b g) ∧
      variance (id : ℝ → ℝ) (L i g) = cltWeightedVar (p i g) (b g)) ∧
    (∀ γ, 0 < μ.real (trial.allocEvent γ) →
      Measure.map (trial.score b) (cond μ (trial.allocEvent γ)) = Measure.pi (fun i => L i (γ i)))
  have hp_nonneg (i : Fin n) (g : CLTArm arms) (y : Y g.val.2) : 0 ≤ p i g y := by
    rw [show p i g y = μ.real (trial.potentialEvent i g y) from (hborn i g y).symm]
    exact measureReal_nonneg
  have hp_sum (i : Fin n) (g : CLTArm arms) : HasSum (p i g) 1 := by
    let φ : CLTMatrix d →+ ℝ := Complex.reCLM.toLinearMap.toAddMonoidHom.comp
      ((Matrix.traceAddMonoidHom (Fin d) ℂ).comp
        { toFun := fun A => A * rho i g.val.1
          map_zero' := by simp
          map_add' := fun A C => Matrix.add_mul A C _ })
    have hφ : Continuous φ := by
      change Continuous (fun A : CLTMatrix d => (Matrix.trace (A * rho i g.val.1)).re)
      have htr : Continuous (fun A : CLTMatrix d => Matrix.trace (A * rho i g.val.1)) := by
        change Continuous (fun A : CLTMatrix d => ∑ j : Fin d, ∑ k : Fin d, A j k * rho i g.val.1 k j)
        fun_prop
      exact Complex.continuous_re.comp htr
    have hs := (hMSum g.val.2).map φ hφ
    change HasSum (p i g) ((Matrix.trace ((1 : CLTMatrix d) * rho i g.val.1)).re) at hs
    simpa [hrho] using hs
  have hpotM (i : Fin n) (g : CLTArm arms) : Measurable (fun ω => b g (trial.potential i g ω)) := by
    letI : MeasurableSpace (Y g.val.2) := ⊤
    letI : DiscreteMeasurableSpace (Y g.val.2) := ⟨fun _ => trivial⟩
    exact (Measurable.of_discrete (f := b g)).comp (trial.measurablePotential i g)
  have hsupport (i : Fin n) (g : CLTArm arms) : L i g (Icc (-B) B) = 1 := by
    rw [show L i g = Measure.map (fun ω => b g (trial.potential i g ω)) μ from rfl,
      Measure.map_apply (hpotM i g) measurableSet_Icc]
    have h : ∀ᵐ ω ∂μ, ω ∈ (fun ω => b g (trial.potential i g ω)) ⁻¹' Icc (-B) B :=
      (hbounded i g).mono fun ω hw => abs_le.mp hw
    exact (ae_iff_prob_eq_one (measurableSet_setOf.mp ((hpotM i g) measurableSet_Icc))).mp h
  have atomLaw {A : Type u_3} [MeasurableSpace A] [MeasurableSingletonClass A]
      (ν : Measure A) [IsProbabilityMeasure ν]
      (w : A → ENNReal) (hw : (∑' a, w a) = 1) (ha : ∀ a, ν {a} = w a) :
      Measure.sum (fun a => w a • Measure.dirac a) = ν := by
    let ξ := Measure.sum (fun a => w a • Measure.dirac a)
    have hξ : ξ univ = 1 := by
      change Measure.sum (fun a => w a • Measure.dirac a) univ = 1
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simpa [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _)] using hw
    letI : IsProbabilityMeasure ξ := ⟨hξ⟩
    apply Measure.eq_of_le_of_measure_univ_eq (μ := ξ)
    · rw [Measure.le_iff]
      intro s hs
      change Measure.sum (fun a => w a • Measure.dirac a) s ≤ ν s
      rw [Measure.sum_apply _ hs, ENNReal.tsum_eq_iSup_sum]
      apply iSup_le
      intro t
      let F (a : A) : Set A := if a ∈ s then {a} else ∅
      have hF : (↑t : Set A).PairwiseDisjoint F := by
        intro a _ c _ hac
        change Disjoint (F a) (F c)
        by_cases h₁ : a ∈ s <;> by_cases h₂ : c ∈ s <;> simp [F, h₁, h₂, hac]
      have hFm : ∀ a ∈ t, MeasurableSet (F a) := by
        intro a _
        by_cases h : a ∈ s <;> simp [F, h]
      calc
        _ = ∑ a ∈ t, ν (F a) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases h : a ∈ s <;> simp [Measure.smul_apply, Measure.dirac_apply, F, h, ha]
        _ = ν (⋃ a ∈ t, F a) := (measure_biUnion_finset hF hFm).symm
        _ ≤ ν s := by
          apply measure_mono
          intro a ha'
          simp only [mem_iUnion] at ha'
          obtain ⟨c, _, hc⟩ := ha'
          by_cases h : c ∈ s
          · have he : a = c := by simpa [F, h] using hc
            simpa [he] using h
          · simp [F, h] at hc
    · simpa using hξ
  letI recSpace (g : CLTArm arms) : MeasurableSpace (Y g.val.2) := ⊤
  letI recDiscrete (g : CLTArm arms) : DiscreteMeasurableSpace (Y g.val.2) := ⟨fun _ => trivial⟩
  let P (i : Fin n) (g : CLTArm arms) := Measure.map (trial.potential i g) μ
  let w (i : Fin n) (g : CLTArm arms) (y : Y g.val.2) := ENNReal.ofReal (p i g y)
  have hw_sum (i : Fin n) (g : CLTArm arms) : (∑' y, w i g y) = 1 := by
    simp only [w, ← ENNReal.ofReal_tsum_of_nonneg (hp_nonneg i g) (hp_sum i g).summable,
      (hp_sum i g).tsum_eq, ENNReal.ofReal_one]
  letI probP (i : Fin n) (g : CLTArm arms) : IsProbabilityMeasure (P i g) :=
    Measure.isProbabilityMeasure_map (trial.measurablePotential i g).aemeasurable
  have hP (i : Fin n) (g : CLTArm arms) (y : Y g.val.2) : P i g {y} = w i g y := by
    rw [show P i g = Measure.map (trial.potential i g) μ from rfl,
      Measure.map_apply (trial.measurablePotential i g) (measurableSet_singleton y)]
    change μ (trial.potentialEvent i g y) = ENNReal.ofReal (p i g y)
    rw [← show μ.real (trial.potentialEvent i g y) = p i g y from hborn i g y,
      measureReal_def, ENNReal.ofReal_toReal (measure_lt_top μ _).ne]
  have hLp (i : Fin n) (g : CLTArm arms) : Measure.map (b g) (P i g) = L i g :=
    Measure.map_map Measurable.of_discrete (trial.measurablePotential i g)
  letI probL (i : Fin n) (g : CLTArm arms) : IsProbabilityMeasure (L i g) :=
    Measure.isProbabilityMeasure_map (hpotM i g).aemeasurable
  constructor
  · intro i g
    have hL : L i g = Measure.sum (fun y => w i g y • Measure.dirac (b g y)) := by
      have hb : Measurable (b g) := Measurable.of_discrete
      rw [← hLp i g, ← atomLaw (P i g) (w i g) (hw_sum i g) (hP i g),
        Measure.map_sum hb.aemeasurable]
      simp only [Measure.map_smul, Measure.map_dirac hb]
    have hInt (f : ℝ → ℝ) (hf : Integrable f (L i g)) :
        (∫ x, f x ∂L i g) = ∑' y, f (b g y) * p i g y := by
      rw [hL] at hf ⊢
      rw [integral_sum_measure hf]
      simp only [integral_smul_measure, integral_dirac, w, ENNReal.toReal_ofReal (hp_nonneg i g _), smul_eq_mul]
      apply tsum_congr
      intro y
      exact mul_comm _ _
    have hAE : ∀ᵐ x ∂L i g, x ∈ Icc (-B) B :=
      (ae_iff_prob_eq_one (measurableSet_setOf.mp measurableSet_Icc)).mpr (hsupport i g)
    have hmean : (∫ x, x ∂L i g) = cltWeightedMean (p i g) (b g) := by
      apply hInt (fun x => x)
      apply Integrable.of_bound measurable_id.aestronglyMeasurable B
      exact hAE.mono (fun x hx => by simpa [Real.norm_eq_abs] using abs_le.mpr hx)
    refine ⟨hsupport i g, hmean, ?_⟩
    rw [variance_eq_integral measurable_id.aemeasurable]
    change (∫ x, (x - ∫ z, z ∂L i g) ^ 2 ∂L i g) = _
    rw [hmean]
    let c := cltWeightedMean (p i g) (b g)
    apply hInt (fun x => (x - c) ^ 2)
    have hf : Continuous (fun x : ℝ => (x - c) ^ 2) := by fun_prop
    apply Integrable.of_bound hf.aestronglyMeasurable ((B + |c|) ^ 2)
    filter_upwards [hAE] with x hx
    have hx' : |x - c| ≤ B + |c| := le_trans (abs_sub_le x 0 c) (by simpa using add_le_add_right (abs_le.mpr hx) |c|)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (x - c)]
    nlinarith [abs_nonneg (x - c), abs_nonneg c]
  · intro γ hγ
    let E := trial.allocEvent γ
    let ν := cond μ E
    have hEpos : μ E ≠ 0 := by
      intro hz
      change 0 < (μ E).toReal at hγ
      rw [hz, ENNReal.toReal_zero] at hγ
      exact (lt_irrefl 0) hγ
    letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure hEpos
    let A := Σ g : CLTArm arms, Y g.val.2
    let X := (i : Fin n) → Y (γ i).val.2
    letI recordSpace : MeasurableSpace (Fin n → A) := ⊤
    letI : DiscreteMeasurableSpace (Fin n → A) := ⟨fun _ => trivial⟩
    have hrec : Measurable trial.record := trial.measurableRecord
    have hE : MeasurableSet E := by
      change MeasurableSet (trial.record ⁻¹' {z | (fun i => (z i).1) = γ})
      exact hrec trivial
    have hνreal (s : Set Ω) : ν.real s = trial.condProb s E := by
      change (cond μ E).real s = μ.real (s ∩ E) / μ.real E
      rw [measureReal_def, cond_apply hE, ENNReal.toReal_mul, ENNReal.toReal_inv,
        measureReal_def, measureReal_def, inter_comm E s, div_eq_mul_inv, mul_comm]
    have hmatched (i : Fin n) (y : Y (γ i).val.2) :
        trial.condProb {ω | trial.record ω i = ⟨γ i, y⟩} E = p i (γ i) y := by
      rw [hconsistent γ hγ i y]
      change μ.real (trial.potentialEvent i (γ i) y ∩ E) / μ.real E = p i (γ i) y
      rw [inter_comm, hrandomized i (γ i) y γ]
      change μ.real E * μ.real (trial.potentialEvent i (γ i) y) / μ.real E = p i (γ i) y
      rw [show μ.real (trial.potentialEvent i (γ i) y) = p i (γ i) y from hborn i (γ i) y]
      have hne : μ.real E ≠ 0 := ne_of_gt hγ
      rw [mul_comm, mul_div_cancel_right₀ _ hne]
    let ω₀ := Classical.choice (nonempty_of_isProbabilityMeasure μ)
    let decode (i : Fin n) (r : A) : Y (γ i).val.2 :=
      if h : r.1 = γ i then h ▸ r.2 else trial.potential i (γ i) ω₀
    let Z (ω : Ω) : X := fun i => decode i (trial.record ω i)
    have hZ : Measurable Z :=
      (Measurable.of_discrete (f := fun z : Fin n → A => fun i => decode i (z i))).comp hrec
    have htag (i : Fin n) (r : A) (h : r.1 = γ i) : (⟨γ i, decode i r⟩ : A) = r := by
      obtain ⟨g, y⟩ := r
      change g = γ i at h
      subst g
      simp [decode]
    have htagAE : ∀ᵐ ω ∂ν, ∀ i, (⟨γ i, Z ω i⟩ : A) = trial.record ω i :=
      (ae_cond_mem hE).mono fun ω hw i => htag i (trial.record ω i) (congrFun hw i)
    let Q := Measure.map Z ν
    let T : (i : Fin n) → Measure (Y (γ i).val.2) := fun i => P i (γ i)
    letI (i : Fin n) : IsProbabilityMeasure (T i) := probP i (γ i)
    letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hZ.aemeasurable
    have hQ (x : X) : Q {x} = ∏ i, w i (γ i) (x i) := by
      rw [show Q = Measure.map Z ν from rfl, Measure.map_apply hZ (measurableSet_singleton x)]
      let s : Set Ω := {ω | ∀ i, trial.record ω i = (⟨γ i, x i⟩ : A)}
      have hpre : Z ⁻¹' {x} =ᵐ[ν] s := by
        filter_upwards [htagAE] with ω hw
        apply propext
        change (Z ω = x) ↔ ∀ i, trial.record ω i = (⟨γ i, x i⟩ : A)
        constructor
        · intro hz i
          rw [← hw i, hz]
        · intro hz
          funext i
          have he := (hw i).trans (hz i)
          simpa using he
      rw [measure_congr hpre]
      have hreal : ν.real s = ∏ i, p i (γ i) (x i) := by
        rw [hνreal, hindep γ hγ (fun i => ⟨γ i, x i⟩)]
        exact Finset.prod_congr rfl (fun i _ => hmatched i (x i))
      apply (ENNReal.toReal_eq_toReal (measure_lt_top ν s).ne
        (ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top))).mp
      rw [ENNReal.toReal_prod, ← measureReal_def, hreal]
      exact Finset.prod_congr rfl (fun i _ => (ENNReal.toReal_ofReal (hp_nonneg i (γ i) (x i))).symm)
    have hT (x : X) : (Measure.pi T) {x} = ∏ i, w i (γ i) (x i) := by
      rw [Measure.pi_singleton T x]
      exact Finset.prod_congr rfl (fun i _ => hP i (γ i) (x i))
    have prodMass (k : ℕ) (U : Fin k → Type u_3) (v : (i : Fin k) → U i → ENNReal)
        (hv : ∀ i, (∑' a, v i a) = 1) : (∑' z : (i : Fin k) → U i, ∏ i, v i (z i)) = 1 := by
      induction k with
      | zero =>
        let z : (i : Fin 0) → U i := fun i => Fin.elim0 i
        rw [tsum_eq_single z]
        · simp
        · intro z' hne
          exact (hne (funext fun i => Fin.elim0 i)).elim
      | succ k ih =>
        let e : (U 0 × ((i : Fin k) → U i.succ)) ≃ ((i : Fin (k + 1)) → U i) :=
          { toFun := fun q => Fin.cons q.1 q.2
            invFun := fun z => ⟨z 0, fun i => z i.succ⟩
            left_inv := by intro q; simp
            right_inv := by
              intro z
              funext i
              refine Fin.cases ?_ (fun j => ?_) i <;> simp }
        rw [← e.tsum_eq, ENNReal.tsum_prod']
        simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          ENNReal.tsum_mul_left, ih (fun i => U i.succ) (fun i => v i.succ) (fun i => hv i.succ),
          mul_one, hv 0]
    have hmass : (∑' x : X, ∏ i, w i (γ i) (x i)) = 1 :=
      prodMass n (fun i => Y (γ i).val.2) (fun i => w i (γ i)) (fun i => hw_sum i (γ i))
    have hQT : Q = Measure.pi T :=
      (atomLaw Q _ hmass hQ).symm.trans (atomLaw (Measure.pi T) _ hmass hT)
    let f (x : X) (i : Fin n) : ℝ := b (γ i) (x i)
    have hf : Measurable f := measurable_pi_iff.mpr fun i =>
      (Measurable.of_discrete (f := b (γ i))).comp (measurable_pi_iff.mp measurable_id i)
    have hscore : trial.score b =ᵐ[ν] f ∘ Z := by
      filter_upwards [htagAE] with ω hw
      funext i
      exact (congrArg (fun r : A => b r.1 r.2) (hw i)).symm
    letI (i : Fin n) : IsProbabilityMeasure (Measure.map (b (γ i)) (T i)) :=
      Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
    calc
      _ = Measure.map (f ∘ Z) ν := Measure.map_congr hscore
      _ = Measure.map f Q := (Measure.map_map hf hZ).symm
      _ = Measure.map f (Measure.pi T) := by rw [hQT]
      _ = Measure.pi (fun i => Measure.map (b (γ i)) (T i)) :=
        Measure.pi_map_pi (fun _ => Measurable.of_discrete.aemeasurable)
      _ = _ := congrArg Measure.pi (funext fun i => hLp i (γ i))
  /- @proof-region region.target-node.session.86dd469b643a735f end -/

end

end Statlib.Imported

