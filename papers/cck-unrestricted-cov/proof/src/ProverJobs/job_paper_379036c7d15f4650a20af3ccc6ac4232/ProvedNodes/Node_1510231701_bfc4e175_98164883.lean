import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base

namespace PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold
open GaussianThreshold

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold

set_option autoImplicit false in
theorem outward_regions_disjoint_shell_bfc4e175 : ∀ (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (u : Fin m → Support r) (hu : ∀ a : Fin m, ‖u a‖ = 1)
    (R : Support r → ℝ) (hR_lip : LipschitzWith 1 R)
    (hR_lower : ∀ x : Support r, 1 ≤ R x) (b : Fin m → ℝ),
    let labels : Set (Finset (Fin m)) := {I | I.card = 1 ∨ I.card = 2}
    let E : Finset (Fin m) → Set (Support r) := fun I =>
      {g | ∃ (x y : Support r) (t : Fin m → ℝ),
        g = x + y ∧
        (∀ i : Fin m, i ∈ I → Inner.inner ℝ (u i) x = b i) ∧
        (∀ a : Fin m, a ∉ I → Inner.inner ℝ (u a) x < b a) ∧
        y = (∑ i ∈ I, t i • u i) ∧
        (∀ i : Fin m, i ∈ I → 0 < t i) ∧
        0 < ‖y‖ ∧ ‖y‖ < 1 / (4 * R x)}
    labels.Pairwise (fun I J => Disjoint (E I) (E J)) ∧
      (⋃ I ∈ labels, E I) ⊆ {g : Support r | g ∈ region u b (1 / R g) \ region u b 0} := by
  /- @proof-region region.target-node.session.e5d17d7b25e18ac7 begin -/
  intro m r hm hr u hu R hR_lip hR_lower b labels E
  classical
  have feasible {I : Finset (Fin m)} {x : Support r}
      (hx : ∀ i ∈ I, Inner.inner ℝ (u i) x = b i)
      (hx' : ∀ i ∉ I, Inner.inner ℝ (u i) x < b i) :
      ∀ i, Inner.inner ℝ (u i) x ≤ b i := by
    intro i
    by_cases hi : i ∈ I
    · exact (hx i hi).le
    · exact (hx' i hi).le
  have cone {I : Finset (Fin m)} {x y w : Support r} {t : Fin m → ℝ}
      (hx : ∀ i ∈ I, Inner.inner ℝ (u i) x = b i)
      (hy : y = ∑ i ∈ I, t i • u i) (ht : ∀ i ∈ I, 0 < t i)
      (hw : ∀ i, Inner.inner ℝ (u i) w ≤ b i) :
      Inner.inner ℝ y (w - x) ≤ 0 := by
    rw [hy, sum_inner]
    apply Finset.sum_nonpos
    intro i hi
    rw [real_inner_smul_left, inner_sub_right, hx i hi]
    exact mul_nonpos_of_nonneg_of_nonpos (ht i hi).le (sub_nonpos.mpr (hw i))
  constructor
  · intro I hI J hJ hIJ
    apply Set.disjoint_left.mpr
    intro g hgI hgJ
    simp only [E, Set.mem_setOf_eq] at hgI hgJ
    obtain ⟨x, y, t, hg, hx, hx', hy, ht, _, _⟩ := hgI
    obtain ⟨w, z, s, hg', hw, hw', hz, hs, _, _⟩ := hgJ
    have h₁ := cone hx hy ht (feasible hw hw')
    have h₂ := cone hw hz hs (feasible hx hx')
    have hneg : x - w = -(w - x) := by abel
    rw [hneg, inner_neg_right] at h₂
    have hy' : y = g - x := by rw [hg, add_sub_cancel_left]
    have hz' : z = g - w := by rw [hg', add_sub_cancel_left]
    have hsub : y - z = w - x := by rw [hy', hz']; abel
    have hsq : ‖w - x‖ ^ 2 ≤ 0 := by
      calc
        ‖w - x‖ ^ 2 = Inner.inner ℝ (w - x) (w - x) :=
          (real_inner_self_eq_norm_sq _).symm
        _ = Inner.inner ℝ y (w - x) - Inner.inner ℝ z (w - x) := by
          rw [← hsub, inner_sub_left, hsub]
        _ ≤ 0 := by linarith
    have heq : x = w := by
      by_contra hne
      have hp : 0 < ‖w - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
      exact (not_lt_of_ge hsq) (sq_pos_of_pos hp)
    subst w
    apply hIJ
    apply Finset.ext
    intro i
    constructor
    · intro hi
      by_contra hj
      exact (ne_of_lt (hw' i hj)) (hx i hi)
    · intro hj
      by_contra hi
      exact (ne_of_lt (hx' i hi)) (hw i hj)
  · intro g hg
    rcases Set.mem_iUnion.mp hg with ⟨I, hg⟩
    rcases Set.mem_iUnion.mp hg with ⟨hI, hg⟩
    simp only [E, Set.mem_setOf_eq] at hg
    obtain ⟨x, y, t, hxy, hx, hx', hy, ht, hypos, hysmall⟩ := hg
    have hdiff : g - x = y := by rw [hxy, add_sub_cancel_left]
    have hRx : 1 ≤ R x := hR_lower x
    have hRg : 0 < R g := by linarith [hR_lower g]
    have h4 : 0 < 4 * R x := by linarith
    have hrec : 1 / (4 * R x) ≤ 1 := by
      apply (div_le_iff₀ h4).mpr
      linarith
    have hdist := hR_lip.dist_le_mul g x
    rw [Real.dist_eq, dist_eq_norm g x, hdiff] at hdist
    have habs : |R g - R x| ≤ ‖y‖ := by simpa using hdist
    have hRdiff := (le_abs_self (R g - R x)).trans habs
    have hRbound : R g ≤ 4 * R x := by linarith
    have hybound : ‖y‖ ≤ 1 / R g :=
      hysmall.le.trans (one_div_le_one_div_of_le hRg hRbound)
    change g ∈ region u b (1 / R g) ∧ g ∉ region u b 0
    constructor
    · change ∀ i, Inner.inner ℝ (u i) g ≤ b i + 1 / R g
      intro i
      have hc := real_inner_le_norm (u i) y
      rw [hu i, one_mul] at hc
      calc
        Inner.inner ℝ (u i) g = Inner.inner ℝ (u i) x + Inner.inner ℝ (u i) y := by
          rw [hxy, inner_add_right]
        _ ≤ b i + 1 / R g := add_le_add (feasible hx hx' i) (hc.trans hybound)
    · intro hg0
      change ∀ i, Inner.inner ℝ (u i) g ≤ b i + 0 at hg0
      have hgfeas (i : Fin m) : Inner.inner ℝ (u i) g ≤ b i := by
        simpa only [add_zero] using hg0 i
      have hc := cone hx hy ht hgfeas
      rw [hdiff, real_inner_self_eq_norm_sq] at hc
      exact (not_lt_of_ge hc) (sq_pos_of_pos hypos)
  /- @proof-region region.target-node.session.e5d17d7b25e18ac7 end -/

end

end Statlib.Imported

