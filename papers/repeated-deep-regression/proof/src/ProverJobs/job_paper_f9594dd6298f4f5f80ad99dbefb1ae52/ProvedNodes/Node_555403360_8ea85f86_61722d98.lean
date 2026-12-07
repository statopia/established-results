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
theorem statopia_math_node_555403360_8ea85f86 : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Type*} [Fintype J] [Nonempty J]
    (M : ℝ) (hM : 0 ≤ M) (β : ι → ℝ) (hβ : ∀ p : ι, |β p| ≤ M)
    (γ : ι → J → ℝ),
    (∑ σ : ι → Bool,
        (Finset.univ : Finset J).sup' Finset.univ_nonempty
          (fun j : J =>
            |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * β p * γ p j)|))
      ≤ M * (∑ σ : ι → Bool,
        (Finset.univ : Finset J).sup' Finset.univ_nonempty
          (fun j : J =>
            |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * γ p j)|)) := by
  /- @proof-region region.target-node.session.5e8f370a0b340e1d begin -/
  classical
  intro ι iFι iDι J iFJ iNJ M hM β hβ γ
  set Φ : (ι → ℝ) → ℝ := fun b => ∑ σ : ι → Bool,
      (Finset.univ : Finset J).sup' Finset.univ_nonempty
        (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * b p * γ p j)|) with hΦ
  set Ψ : ℝ := ∑ σ : ι → Bool,
      (Finset.univ : Finset J).sup' Finset.univ_nonempty
        (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * γ p j)|) with hΨ
  have habs_combo : ∀ (lam x y : ℝ), 0 ≤ lam → lam ≤ 1 →
      |lam * x + (1 - lam) * y| ≤ lam * |x| + (1 - lam) * |y| := by
    intro lam x y h0 h1
    have h2 : 0 ≤ 1 - lam := by linarith
    have h3 : lam * x ≤ lam * |x| := mul_le_mul_of_nonneg_left (le_abs_self x) h0
    have h4 : (1 - lam) * y ≤ (1 - lam) * |y| := mul_le_mul_of_nonneg_left (le_abs_self y) h2
    have h5 : -(lam * |x|) ≤ lam * x := by
      have hh := mul_le_mul_of_nonneg_left (neg_abs_le x) h0
      calc -(lam * |x|) = lam * -|x| := by ring
        _ ≤ lam * x := hh
    have h6 : -((1 - lam) * |y|) ≤ (1 - lam) * y := by
      have hh := mul_le_mul_of_nonneg_left (neg_abs_le y) h2
      calc -((1 - lam) * |y|) = (1 - lam) * -|y| := by ring
        _ ≤ (1 - lam) * y := hh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlam : ∀ t : ℝ, |t| ≤ M → ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ lam * M + (1 - lam) * (-M) = t := by
    intro t ht
    refine ⟨(t + M) / (2 * M), ?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le hM with h0 | hpos
      · simp [← h0]
      · have h1 : -M ≤ t := (abs_le.mp ht).1
        apply div_nonneg
        · linarith
        · linarith
    · rcases eq_or_lt_of_le hM with h0 | hpos
      · simp [← h0]
      · have h1 : t ≤ M := (abs_le.mp ht).2
        rw [div_le_one (by linarith : (0 : ℝ) < 2 * M)]
        linarith
    · rcases eq_or_lt_of_le hM with h0 | hpos
      · have ht0 : t = 0 := by
          have hle : |t| = 0 := le_antisymm (by simpa [h0] using ht) (abs_nonneg t)
          exact abs_eq_zero.mp hle
        rw [ht0]
        simp [← h0]
      · have hMne : (2 : ℝ) * M ≠ 0 := by positivity
        field_simp [hMne]
        ring
  have hstep : ∀ (b : ι → ℝ) (p₀ : ι) (lam : ℝ), 0 ≤ lam → lam ≤ 1 →
      lam * M + (1 - lam) * (-M) = b p₀ →
      Φ b ≤ lam * Φ (Function.update b p₀ M) + (1 - lam) * Φ (Function.update b p₀ (-M)) := by
    intro b p₀ lam h0 h1 hc
    have h2 : 0 ≤ 1 - lam := by linarith
    have hkey : ∀ σ : ι → Bool,
        (Finset.univ : Finset J).sup' Finset.univ_nonempty
          (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * b p * γ p j)|)
        ≤ lam * (Finset.univ : Finset J).sup' Finset.univ_nonempty
          (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (Function.update b p₀ M) p * γ p j)|)
        + (1 - lam) * (Finset.univ : Finset J).sup' Finset.univ_nonempty
          (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (Function.update b p₀ (-M)) p * γ p j)|) := by
      intro σ
      apply Finset.sup'_le
      intro j _
      have hS : (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * b p * γ p j)
          = lam * (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (Function.update b p₀ M) p * γ p j)
            + (1 - lam) * (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (Function.update b p₀ (-M)) p * γ p j) := by
        rw [Finset.mul_sum]
        rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : p = p₀
        · subst hp
          rw [Function.update_self, Function.update_self, ← hc]
          ring
        · rw [Function.update_of_ne hp, Function.update_of_ne hp]
          ring
      rw [hS]
      refine le_trans (habs_combo lam _ _ h0 h1) ?_
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (Function.update b p₀ M) p * γ p j)|) (Finset.mem_univ j)) h0
      · exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (Function.update b p₀ (-M)) p * γ p j)|) (Finset.mem_univ j)) h2
    calc Φ b = ∑ σ : ι → Bool, (Finset.univ : Finset J).sup' Finset.univ_nonempty (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * b p * γ p j)|) := by simp only [hΦ]
      _ ≤ ∑ σ : ι → Bool, (lam * (Finset.univ : Finset J).sup' Finset.univ_nonempty (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (Function.update b p₀ M) p * γ p j)|) + (1 - lam) * (Finset.univ : Finset J).sup' Finset.univ_nonempty (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (Function.update b p₀ (-M)) p * γ p j)|)) := Finset.sum_le_sum (fun σ _ => hkey σ)
      _ = lam * Φ (Function.update b p₀ M) + (1 - lam) * Φ (Function.update b p₀ (-M)) := by
          simp only [hΦ, Finset.sum_add_distrib, Finset.mul_sum]
  have hvertex : ∀ b : ι → ℝ, (∀ p : ι, b p = M ∨ b p = -M) → Φ b ≤ M * Ψ := by
    intro b hb
    have hs_exists : ∃ s : ι → Bool, ∀ p : ι, b p = M * repeatedMeasuresRademacherSign (s p) := by
      refine ⟨fun p => if b p = M then true else false, fun p => ?_⟩
      by_cases h : b p = M
      · simp [h, repeatedMeasuresRademacherSign]
      · simp only [if_neg h]
        rcases hb p with h' | h'
        · exact absurd h' h
        · rw [h']
          simp [repeatedMeasuresRademacherSign]
    obtain ⟨s, hs⟩ := hs_exists
    let fl : (ι → Bool) → (ι → Bool) := fun σ p => if s p then σ p else !(σ p)
    have hfl_inv : ∀ σ : ι → Bool, fl (fl σ) = σ := by
      intro σ
      funext p
      by_cases h : s p = true
      · simp [fl, h]
      · simp [fl, h]
    have hsign_flip : ∀ (σ : ι → Bool) (p : ι), repeatedMeasuresRademacherSign (fl σ p) = repeatedMeasuresRademacherSign (σ p) * repeatedMeasuresRademacherSign (s p) := by
      intro σ p
      cases h1 : s p <;> cases h2 : σ p <;> simp [fl, h1, h2, repeatedMeasuresRademacherSign]
    have hinner : ∀ (σ : ι → Bool) (j : J), (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * b p * γ p j) = M * (∑ p : ι, repeatedMeasuresRademacherSign (fl σ p) * γ p j) := by
      intro σ j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [hs p, hsign_flip σ p]
      ring
    have hG : ∀ σ : ι → Bool,
        (Finset.univ : Finset J).sup' Finset.univ_nonempty (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * b p * γ p j)|)
        ≤ M * (Finset.univ : Finset J).sup' Finset.univ_nonempty (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (fl σ p) * γ p j)|) := by
      intro σ
      have hfun : (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * b p * γ p j)|)
          = (fun j : J => |M * (∑ p : ι, repeatedMeasuresRademacherSign (fl σ p) * γ p j)|) := by
        funext j
        rw [hinner σ j]
      rw [hfun]
      apply Finset.sup'_le
      intro j _
      rw [abs_mul, abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (fl σ p) * γ p j)|) (Finset.mem_univ j)) hM
    have hreindex : (∑ σ : ι → Bool, (Finset.univ : Finset J).sup' Finset.univ_nonempty (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (fl σ p) * γ p j)|))
        = ∑ σ : ι → Bool, (Finset.univ : Finset J).sup' Finset.univ_nonempty (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * γ p j)|) := by
      let G : (ι → Bool) → ℝ := fun τ => (Finset.univ : Finset J).sup' Finset.univ_nonempty (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (τ p) * γ p j)|)
      have hsum : (∑ σ : ι → Bool, G (fl σ)) = ∑ σ : ι → Bool, G σ :=
        Equiv.sum_comp (⟨fl, fl, hfl_inv, hfl_inv⟩ : (ι → Bool) ≃ (ι → Bool)) G
      simpa only [G] using hsum
    calc Φ b = ∑ σ : ι → Bool, (Finset.univ : Finset J).sup' Finset.univ_nonempty (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * b p * γ p j)|) := by simp only [hΦ]
      _ ≤ ∑ σ : ι → Bool, M * (Finset.univ : Finset J).sup' Finset.univ_nonempty (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (fl σ p) * γ p j)|) := Finset.sum_le_sum (fun σ _ => hG σ)
      _ = M * ∑ σ : ι → Bool, (Finset.univ : Finset J).sup' Finset.univ_nonempty (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (fl σ p) * γ p j)|) := by rw [Finset.mul_sum]
      _ = M * ∑ σ : ι → Bool, (Finset.univ : Finset J).sup' Finset.univ_nonempty (fun j : J => |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * γ p j)|) := by rw [hreindex]
      _ = M * Ψ := by simp only [hΨ]
  have key : ∀ W : Finset ι, ∀ b : ι → ℝ, (∀ p : ι, |b p| ≤ M) →
      (∀ p : ι, p ∉ W → b p = M ∨ b p = -M) → Φ b ≤ M * Ψ := by
    intro W
    induction W using Finset.induction_on with
    | empty =>
        intro b hb hv
        exact hvertex b (fun p => hv p (by simp))
    | insert p₀ W hp₀ ih =>
        intro b hb hv
        obtain ⟨lam, h0, h1, hc⟩ := hlam (b p₀) (hb p₀)
        have hb1 : ∀ p : ι, |(Function.update b p₀ M) p| ≤ M := by
          intro p
          by_cases hp : p = p₀
          · subst hp
            rw [Function.update_self, abs_of_nonneg hM]
          · rw [Function.update_of_ne hp]
            exact hb p
        have hb2 : ∀ p : ι, |(Function.update b p₀ (-M)) p| ≤ M := by
          intro p
          by_cases hp : p = p₀
          · subst hp
            rw [Function.update_self, abs_neg, abs_of_nonneg hM]
          · rw [Function.update_of_ne hp]
            exact hb p
        have hv1 : ∀ p : ι, p ∉ W → (Function.update b p₀ M) p = M ∨ (Function.update b p₀ M) p = -M := by
          intro p hp
          by_cases hpp : p = p₀
          · subst hpp
            rw [Function.update_self]
            exact Or.inl rfl
          · rw [Function.update_of_ne hpp]
            refine hv p (fun hmem => ?_)
            rcases Finset.mem_insert.mp hmem with h | h
            · exact hpp h
            · exact hp h
        have hv2 : ∀ p : ι, p ∉ W → (Function.update b p₀ (-M)) p = M ∨ (Function.update b p₀ (-M)) p = -M := by
          intro p hp
          by_cases hpp : p = p₀
          · subst hpp
            rw [Function.update_self]
            exact Or.inr rfl
          · rw [Function.update_of_ne hpp]
            refine hv p (fun hmem => ?_)
            rcases Finset.mem_insert.mp hmem with h | h
            · exact hpp h
            · exact hp h
        have h1' := ih (Function.update b p₀ M) hb1 hv1
        have h2' := ih (Function.update b p₀ (-M)) hb2 hv2
        calc Φ b ≤ lam * Φ (Function.update b p₀ M) + (1 - lam) * Φ (Function.update b p₀ (-M)) := hstep b p₀ lam h0 h1 hc
          _ ≤ lam * (M * Ψ) + (1 - lam) * (M * Ψ) := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_left h1' h0
              · exact mul_le_mul_of_nonneg_left h2' (by linarith)
          _ = M * Ψ := by ring
  have hfin : Φ β ≤ M * Ψ := key Finset.univ β hβ (fun p hp => (hp (Finset.mem_univ p)).elim)
  exact hfin
  /- @proof-region region.target-node.session.5e8f370a0b340e1d end -/

end
end Statlib.Imported

