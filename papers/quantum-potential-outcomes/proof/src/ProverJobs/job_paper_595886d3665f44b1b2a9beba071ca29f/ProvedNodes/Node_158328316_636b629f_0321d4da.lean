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
theorem ate_allocation_inclusion_moments_636b629f : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    {arms : Finset (S × R)} {Y : R → Type*} [∀ r : R, Fintype (Y r)]
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (trial : ATETrial arms Y N Ω) (m : ATEArm arms → ℕ)
    (hN : 2 ≤ N) (hmPos : ∀ g : ATEArm arms, 0 < m g)
    (hmSum : (∑ g : ATEArm arms, m g) = N)
    (hcomplete : trial.completeRandomization m),
    letI : MeasurableSpace (Fin N → ATEArm arms) := ⊤
    let P : Measure Ω := trial.law.toMeasure
    let A : Measure (Fin N → ATEArm arms) := Measure.map trial.alloc P
    let Z (i : Fin N) (g : ATEArm arms) (γ : Fin N → ATEArm arms) : ℝ :=
      if γ i = g then 1 else 0
    (∀ᵐ γ ∂A, ∀ g : ATEArm arms, (ATETrial.assigned γ g).card = m g) ∧
    (∀ (i : Fin N) (g : ATEArm arms),
      (∫ γ, Z i g γ ∂A) = (m g : ℝ) / (N : ℝ)) ∧
    (∀ (i j : Fin N), i ≠ j → ∀ (g h : ATEArm arms),
      (∫ γ, Z i g γ * Z j h γ ∂A) =
        (m g : ℝ) * ((m h : ℝ) - (if g = h then 1 else 0)) /
          ((N : ℝ) * ((N : ℝ) - 1))) := by
  /- @proof-region region.target-node.session.7bedb03dfacbe7f2 begin -/
  classical
  intro S R _ _ arms Y _ Ω _ N trial m hN hmPos hmSum hcomplete
  dsimp only
  let Γ := Fin N → ATEArm arms
  letI : MeasurableSpace Γ := ⊤
  let P : Measure Ω := trial.law.toMeasure
  let A : Measure Γ := Measure.map trial.alloc P
  let Z (i : Fin N) (g : ATEArm arms) (γ : Γ) : ℝ := if γ i = g then 1 else 0
  let Good (γ : Γ) := ∀ g : ATEArm arms, (ATETrial.assigned γ g).card = m g
  change (∀ᵐ γ ∂A, Good γ) ∧ (∀ i g, (∫ γ, Z i g γ ∂A) = (m g : ℝ) / N) ∧ _
  unfold ATETrial.completeRandomization at hcomplete
  have hmeas : Measurable (trial.alloc : Ω → Γ) := by
    refine Measurable.comp (g := fun x => fun i => (x i).1) ?_ trial.measurableRecord
    intro s hs
    exact MeasurableSpace.measurableSet_top
  letI : IsProbabilityMeasure A := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have hmass (γ : Γ) : A.real {γ} =
      if Good γ then ((Finset.univ.filter Good).card : ℝ)⁻¹ else 0 := by
    rw [measureReal_def, show A {γ} = P (trial.alloc ⁻¹' {γ}) from
      Measure.map_apply hmeas MeasurableSpace.measurableSet_top]
    exact hcomplete γ
  have hsupport : ∀ᵐ γ ∂A, Good γ := by
    rw [ae_iff]
    have hunion : {γ | ¬ Good γ} = ⋃ γ : {γ : Γ // ¬ Good γ}, ({γ.val} : Set Γ) := by
      ext γ
      constructor
      · intro h
        exact Set.mem_iUnion.mpr ⟨⟨γ, h⟩, rfl⟩
      · intro h
        obtain ⟨δ, hδ⟩ := Set.mem_iUnion.mp h
        have he : γ = δ.val := hδ
        exact he ▸ δ.property
    rw [hunion]
    apply measure_iUnion_null
    intro γ
    have hz := hmass γ.val
    rw [if_neg γ.property, measureReal_def] at hz
    rcases (ENNReal.toReal_eq_toReal_iff (A {γ.val}) 0).mp (by simpa using hz) with h | h | h
    · exact h
    · exact h.1
    · exact (measure_ne_top A _ h.1).elim
  letI : MeasurableSingletonClass Γ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hcount (γ : Γ) (g : ATEArm arms) :
      ∑ i, Z i g γ = ((ATETrial.assigned γ g).card : ℝ) := by
    unfold Z ATETrial.assigned
    exact Finset.sum_boole _ _
  have hperm (σ : Equiv.Perm (Fin N)) (f : Γ → ℝ) :
      (∫ γ, f (γ ∘ σ) ∂A) = ∫ γ, f γ ∂A := by
    let e : Γ ≃ Γ :=
      { toFun := fun γ => γ ∘ σ
        invFun := fun γ => γ ∘ σ.symm
        left_inv := by intro γ; funext i; simp [Function.comp_def]
        right_inv := by intro γ; funext i; simp [Function.comp_def] }
    have he : Measurable e := fun _ _ => MeasurableSpace.measurableSet_top
    have hgood (γ : Γ) : Good (e γ) ↔ Good γ := by
      have hcard (g : ATEArm arms) :
          (ATETrial.assigned (e γ) g).card = (ATETrial.assigned γ g).card := by
        have h : (∑ i, Z i g (e γ)) = ∑ i, Z i g γ :=
          Equiv.sum_comp σ (fun i => Z i g γ)
        rw [hcount, hcount] at h
        exact_mod_cast h
      simp only [Good, hcard]
    letI : IsProbabilityMeasure (Measure.map e A) := Measure.isProbabilityMeasure_map he.aemeasurable
    have hmap : Measure.map e A = A := by
      apply ext_iff_measureReal_singleton.mpr
      intro γ
      have hpre : e ⁻¹' {γ} = {e.symm γ} := by
        ext δ
        change e δ = γ ↔ δ = e.symm γ
        constructor
        · intro h
          simpa using congrArg e.symm h
        · rintro rfl
          exact e.apply_symm_apply γ
      rw [measureReal_def, Measure.map_apply he MeasurableSpace.measurableSet_top, hpre,
        ← measureReal_def, hmass, hmass]
      have hg := hgood (e.symm γ)
      rw [e.apply_symm_apply] at hg
      by_cases hγ : Good γ
      · rw [if_pos hγ, if_pos (hg.mp hγ)]
      · rw [if_neg hγ, if_neg (fun h => hγ (hg.mpr h))]
    exact (show MeasurePreserving e A A from ⟨he, hmap⟩).integral_comp
      ⟨e.injective, he, fun _ _ => MeasurableSpace.measurableSet_top⟩ f
  have hfirst (i k : Fin N) (g : ATEArm arms) :
      (∫ γ, Z k g γ ∂A) = ∫ γ, Z i g γ ∂A := by
    simpa only [Z, Function.comp_apply, Equiv.swap_apply_left] using
      hperm (Equiv.swap i k) (Z i g)
  have hsecond (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l) (g h : ATEArm arms) :
      (∫ γ, Z k g γ * Z l h γ ∂A) = ∫ γ, Z i g γ * Z j h γ ∂A := by
    let s := Equiv.swap i k
    have hi : s i = k := Equiv.swap_apply_left i k
    have hj : s j ≠ k := fun h => hij (s.injective (hi.trans h.symm))
    let σ := s.trans (Equiv.swap (s j) l)
    have hσi : σ i = k := by
      rw [show σ i = Equiv.swap (s j) l (s i) from rfl, hi]
      exact Equiv.swap_apply_of_ne_of_ne hj.symm hkl
    have hσj : σ j = l := Equiv.swap_apply_left (s j) l
    simpa only [Z, Function.comp_apply, hσi, hσj] using
      hperm σ (fun γ => Z i g γ * Z j h γ)
  have hlin (s : Finset (Fin N)) (f : Fin N → Γ → ℝ) :
      (∫ γ, ∑ i ∈ s, f i γ ∂A) = ∑ i ∈ s, ∫ γ, f i γ ∂A :=
    integral_finset_sum s (fun _ _ => Integrable.of_finite)
  have hconst (c : ℝ) : (∫ _ : Γ, c ∂A) = c := by
    simp [integral_const, measureReal_univ_eq_one]
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNz : (N : ℝ) ≠ 0 := by linarith
  have hNsub : (N : ℝ) - 1 ≠ 0 := by linarith
  have hcardErase (i : Fin N) : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ N)]
    norm_num
  refine ⟨hsupport, ?_, ?_⟩
  · intro i g
    apply (eq_div_iff hNz).mpr
    calc
      (∫ γ, Z i g γ ∂A) * (N : ℝ) = ∑ k : Fin N, ∫ γ, Z i g γ ∂A := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ = ∑ k : Fin N, ∫ γ, Z k g γ ∂A := by
        exact Finset.sum_congr rfl (fun k _ => (hfirst i k g).symm)
      _ = ∫ γ, ∑ k : Fin N, Z k g γ ∂A := (hlin _ _).symm
      _ = ∫ _ : Γ, (m g : ℝ) ∂A := by
        apply integral_congr_ae
        filter_upwards [hsupport] with γ hγ
        rw [hcount, hγ g]
      _ = (m g : ℝ) := hconst _
  · intro i j hij g h
    let b : ℝ := ∫ γ, Z i g γ * Z j h γ ∂A
    let c : ℝ := if g = h then 1 else 0
    change b = (m g : ℝ) * ((m h : ℝ) - c) / ((N : ℝ) * ((N : ℝ) - 1))
    have hpoint (γ : Γ) (hγ : Good γ) :
        (∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Z k g γ * Z l h γ) =
          (m g : ℝ) * ((m h : ℝ) - c) := by
      have hdiag (k : Fin N) : Z k g γ * Z k h γ = Z k g γ * c := by
        by_cases hg : γ k = g
        · subst g
          by_cases hh : γ k = h <;> simp [Z, c, hh]
        · simp [Z, hg]
      have hrow (k : Fin N) :
          (∑ l ∈ Finset.univ.erase k, Z k g γ * Z l h γ) + Z k g γ * c =
            Z k g γ * (m h : ℝ) := by
        rw [← hdiag, Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.mul_sum,
          hcount, hγ h]
      calc
        (∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Z k g γ * Z l h γ) =
            ∑ k : Fin N, (Z k g γ * (m h : ℝ) - Z k g γ * c) := by
          exact Finset.sum_congr rfl (fun k _ => by linarith only [hrow k])
        _ = ∑ k : Fin N, Z k g γ * ((m h : ℝ) - c) := by
          simp only [mul_sub]
        _ = (m g : ℝ) * ((m h : ℝ) - c) := by
          rw [← Finset.sum_mul, hcount, hγ g]
    have hrows (k : Fin N) :
        (∫ γ, ∑ l ∈ Finset.univ.erase k, Z k g γ * Z l h γ ∂A) = ((N : ℝ) - 1) * b := by
      rw [hlin]
      calc
        (∑ l ∈ Finset.univ.erase k, ∫ γ, Z k g γ * Z l h γ ∂A) =
            ∑ l ∈ Finset.univ.erase k, b := by
          apply Finset.sum_congr rfl
          intro l hl
          exact hsecond i j k l hij (Finset.mem_erase.mp hl).1.symm g h
        _ = ((N : ℝ) - 1) * b := by rw [Finset.sum_const, nsmul_eq_mul, hcardErase]
    apply (eq_div_iff (mul_ne_zero hNz hNsub)).mpr
    calc
      b * ((N : ℝ) * ((N : ℝ) - 1)) = ∑ k : Fin N, ((N : ℝ) - 1) * b := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ = ∑ k : Fin N, ∫ γ, ∑ l ∈ Finset.univ.erase k, Z k g γ * Z l h γ ∂A := by
        exact Finset.sum_congr rfl (fun k _ => (hrows k).symm)
      _ = ∫ γ, ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, Z k g γ * Z l h γ ∂A :=
        (hlin _ _).symm
      _ = ∫ _ : Γ, (m g : ℝ) * ((m h : ℝ) - c) ∂A := by
        apply integral_congr_ae
        filter_upwards [hsupport] with γ hγ using hpoint γ hγ
      _ = (m g : ℝ) * ((m h : ℝ) - c) := hconst _
  /- @proof-region region.target-node.session.7bedb03dfacbe7f2 end -/

end

end Statlib.Imported

