import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base

namespace PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported
universe u

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem uniform_conditioned_permutations_space_e4b1e863 : ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 1 ≤ n),
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (μ' : @Measure Ω' m'),
      @IsProbabilityMeasure Ω' m' μ' ∧
      ∃ (p : Ω' → Ω),
        @Measurable Ω' Ω m' _ p ∧
        @Measure.map Ω' Ω m' _ p μ' = μ ∧
        ∃ (π : Fin n → Fin n → Ω' → Equiv.Perm (Fin n)),
          (∀ r i, ∀ s : Set (Equiv.Perm (Fin n)),
            @MeasurableSet Ω' m' ((π r i) ⁻¹' s)) ∧
          (∀ r i ω', (π r i ω') r = i) ∧
          (∀ r i (ρ : Equiv.Perm (Fin n)),
            μ' {ω' | π r i ω' = ρ} =
              if ρ r = i then ENNReal.ofReal (1 / (Nat.factorial (n - 1) : ℝ)) else 0) ∧
          (∀ r i (ρ : Equiv.Perm (Fin n)) (B : Set Ω), MeasurableSet B →
            μ' {ω' | π r i ω' = ρ ∧ p ω' ∈ B} =
              μ' {ω' | π r i ω' = ρ} * μ B) := by
  /- @proof-region region.target-node.session.c7640150bd902d0b begin -/
  intro Ω _ μ _ n hn
  classical
  cases n with
  | zero => omega
  | succ m =>
    let S := Equiv.Perm (Fin (m + 1))
    letI : MeasurableSpace S := ⊤
    haveI : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
    let ν : Measure S := (Nat.factorial (m + 1) : ℝ≥0∞)⁻¹ • Measure.count
    have hcardS : Fintype.card S = Nat.factorial (m + 1) := by
      dsimp [S]
      rw [Fintype.card_perm, Fintype.card_fin]
    have hcount_univ : Measure.count (Set.univ : Set S) = (Nat.factorial (m + 1) : ℝ≥0∞) := by
      rw [Measure.count_apply_finite _ Set.finite_univ]
      simp [hcardS]
    have hν_univ : ν Set.univ = 1 := by
      have h0 : (Nat.factorial (m + 1) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (m + 1)
      have htop : (Nat.factorial (m + 1) : ℝ≥0∞) ≠ ⊤ := by simp
      simp only [ν, Measure.smul_apply, smul_eq_mul, hcount_univ]
      exact ENNReal.inv_mul_cancel h0 htop
    haveI : IsProbabilityMeasure ν := ⟨hν_univ⟩
    let m' : MeasurableSpace (Ω × S) := inferInstance
    letI : MeasurableSpace (Ω × S) := m'
    let μ' : Measure (Ω × S) := μ.prod ν
    have hμ'_univ : μ' Set.univ = 1 := by
      calc
        μ' Set.univ = (μ.prod ν) (Set.univ ×ˢ Set.univ) := by simp [μ']
        _ = μ Set.univ * ν Set.univ := Measure.prod_prod _ _
        _ = 1 := by rw [measure_univ, hν_univ, mul_one]
    have hμ'_prob : @IsProbabilityMeasure (Ω × S) m' μ' := ⟨hμ'_univ⟩
    let p : Ω × S → Ω := Prod.fst
    let π : Fin (m + 1) → Fin (m + 1) → Ω × S → Equiv.Perm (Fin (m + 1)) :=
      fun r i x => x.2.trans (Equiv.swap (x.2 r) i)
    have hπ_meas : ∀ r i, Measurable (π r i) := by
      intro r i
      have hg : Measurable (fun τ : S => τ.trans (Equiv.swap (τ r) i)) :=
        measurable_of_finite _
      exact hg.comp measurable_snd
    have hsingle_mass : ∀ (r i : Fin (m + 1)) (ρ : Equiv.Perm (Fin (m + 1))),
        μ' {x : Ω × S | π r i x = ρ} =
          ν {τ : S | τ.trans (Equiv.swap (τ r) i) = ρ} := by
      intro r i ρ
      have hset : {x : Ω × S | π r i x = ρ} =
          Set.univ ×ˢ {τ : S | τ.trans (Equiv.swap (τ r) i) = ρ} := by
        ext x
        simp [π]
      rw [hset]
      calc
        μ' (Set.univ ×ˢ {τ : S | τ.trans (Equiv.swap (τ r) i) = ρ}) =
            (μ.prod ν) (Set.univ ×ˢ {τ : S | τ.trans (Equiv.swap (τ r) i) = ρ}) := rfl
        _ = μ Set.univ * ν {τ : S | τ.trans (Equiv.swap (τ r) i) = ρ} :=
            Measure.prod_prod _ _
        _ = ν {τ : S | τ.trans (Equiv.swap (τ r) i) = ρ} := by
            rw [measure_univ, one_mul]
    refine ⟨Ω × S, m', μ', hμ'_prob, p, ?_, ?_, π, ?_, ?_, ?_, ?_⟩
    · simpa [p] using measurable_fst
    · simpa [p, μ', hν_univ] using (Measure.map_fst_prod (μ := μ) (ν := ν))
    · intro r i s
      exact hπ_meas r i (t := s) (by trivial)
    · intro r i x
      simp [π, Equiv.trans_apply]
    · intro r i ρ
      let E : Set S := {τ | τ.trans (Equiv.swap (τ r) i) = ρ}
      rw [hsingle_mass r i ρ]
      change ν E = _
      by_cases hri : ρ r = i
      · rw [if_pos hri]
        have hcardE : Fintype.card E = m + 1 := by
          let e : Fin (m + 1) ≃ E :=
            { toFun := fun j =>
                ⟨ρ.trans (Equiv.swap (j : Fin (m + 1)) i), by
                  dsimp [E]
                  apply Equiv.ext
                  intro s
                  have hsw : ∀ x : Fin (m + 1),
                      Equiv.swap (j : Fin (m + 1)) i
                        (Equiv.swap (j : Fin (m + 1)) i x) = x := by
                    intro x
                    have hh := congrArg
                      (fun f : Equiv.Perm (Fin (m + 1)) => f x)
                      (Equiv.swap_swap (j : Fin (m + 1)) i)
                    simpa [Equiv.trans_apply] using hh
                  have hτr : (Equiv.trans ρ (Equiv.swap (j : Fin (m + 1)) i)) r = j := by
                    rw [Equiv.trans_apply, hri, Equiv.swap_apply_right]
                  simp only [Equiv.trans_apply]
                  rw [hτr]
                  exact hsw (ρ s)⟩
              invFun := fun τ => τ.1 r
              left_inv := by
                intro j
                dsimp
                rw [Equiv.trans_apply, hri, Equiv.swap_apply_right]
              right_inv := by
                intro τ
                apply Subtype.ext
                apply Equiv.ext
                intro s
                have hτ : τ.1.trans (Equiv.swap (τ.1 r) i) = ρ := τ.2
                have hs := congrArg
                  (fun f : Equiv.Perm (Fin (m + 1)) => f s) hτ
                simp only [Equiv.trans_apply] at hs
                have hsw : ∀ x : Fin (m + 1),
                    Equiv.swap (τ.1 r) i (Equiv.swap (τ.1 r) i x) = x := by
                  intro x
                  have hh := congrArg
                    (fun f : Equiv.Perm (Fin (m + 1)) => f x)
                    (Equiv.swap_swap (τ.1 r) i)
                  simpa [Equiv.trans_apply] using hh
                simp only [Equiv.trans_apply]
                rw [← hs]
                exact hsw (τ.1 s) }
          have hc := Fintype.card_congr e
          simpa using hc.symm
        have hcountE : Measure.count E = (m + 1 : ℝ≥0∞) := by
          rw [Measure.count_apply_finite E (Set.toFinite E)]
          rw [Set.toFinite_toFinset E, Set.toFinset_card, hcardE]
          simp
        have hνE : ν E = (Nat.factorial (m + 1) : ℝ≥0∞)⁻¹ * (m + 1 : ℝ≥0∞) := by
          simp [ν, hcountE]
        have hfac : (Nat.factorial (m + 1) : ℝ≥0∞) =
            (m + 1 : ℝ≥0∞) * (Nat.factorial m : ℝ≥0∞) := by
          rw [Nat.factorial_succ]
          norm_cast
        have harith : (Nat.factorial (m + 1) : ℝ≥0∞)⁻¹ * (m + 1 : ℝ≥0∞) =
            (Nat.factorial m : ℝ≥0∞)⁻¹ := by
          rw [hfac]
          have hm0 : (m + 1 : ℝ≥0∞) ≠ 0 := by simp
          have hmtop : (m + 1 : ℝ≥0∞) ≠ ⊤ := by simp
          have hf0 : (Nat.factorial m : ℝ≥0∞) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero m
          have hftop : (Nat.factorial m : ℝ≥0∞) ≠ ⊤ := by simp
          rw [ENNReal.mul_inv (Or.inl hm0) (Or.inl hmtop), mul_right_comm,
            ENNReal.inv_mul_cancel hm0 hmtop, one_mul]
        rw [hνE, harith]
        have hpos : (0 : ℝ) < (Nat.factorial m : ℝ) := by
          exact_mod_cast Nat.factorial_pos m
        have hr : ENNReal.ofReal ((Nat.factorial m : ℝ)⁻¹) =
            (Nat.factorial m : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos hpos]
          simp
        rw [show m + 1 - 1 = m by omega, one_div]
        exact hr.symm
      · rw [if_neg hri]
        have hEempty : E = ∅ := by
          ext τ
          simp only [E, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro hτ
          have hEq := congrArg
            (fun f : Equiv.Perm (Fin (m + 1)) => f r) hτ
          simp [Equiv.trans_apply] at hEq
          exact hri hEq.symm
        rw [hEempty]
        simp
    · intro r i ρ B hB
      let E : Set S := {τ | τ.trans (Equiv.swap (τ r) i) = ρ}
      have hset : {x : Ω × S | π r i x = ρ ∧ p x ∈ B} = B ×ˢ E := by
        ext x
        simp [π, E, p, and_comm]
      rw [hset, hsingle_mass r i ρ]
      calc
        μ' (B ×ˢ E) = (μ.prod ν) (B ×ˢ E) := rfl
        _ = μ B * ν E := Measure.prod_prod _ _
        _ = ν E * μ B := mul_comm _ _
  /- @proof-region region.target-node.session.c7640150bd902d0b end -/

end Statlib.Imported

