import Lean
import ProverJobs.job_paper_33dfce6398b44bebb59676e6705fdbb9.Vocabulary
import ProverJobs.job_paper_33dfce6398b44bebb59676e6705fdbb9.Base

namespace PaperProofTasks.job_paper_33dfce6398b44bebb59676e6705fdbb9

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33dfce6398b44bebb59676e6705fdbb9.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem padded_ramp_edge_0a6f2775 : ∀ (m : ℕ) (hm : 0 < m) (p q : Fin m → ℝ)
    (b : ℝ) (hb : 0 < b) (hSlope : ∀ alpha : Fin m, |p alpha| ≤ b)
    (alphaMinus alphaPlus : Fin m)
    (hMinus : ∀ beta : Fin m, beta ≠ alphaMinus →
      p beta * (-1 : ℝ) + q beta < p alphaMinus * (-1 : ℝ) + q alphaMinus)
    (hPlus : ∀ beta : Fin m, beta ≠ alphaPlus →
      p beta * (1 : ℝ) + q beta < p alphaPlus * (1 : ℝ) + q alphaPlus)
    (t h : ℝ) (hh : 0 ≤ h),
    let f : ℝ → ℝ := fun u => ⨆ alpha : Fin m, (p alpha * u + q alpha)
    let fMinus : ℝ := f (-1)
    let fPlus : ℝ := f 1
    let dMinus : ℝ := p alphaMinus
    let dPlus : ℝ := p alphaPlus
    let H : ℝ := h + 8 * b
    let c : ℝ := t - 6 * b
    let psi : ℝ → ℝ := fun y => min 1 (max 0 ((y - c) / H))
    let I : ℝ → ℝ := fun y => if t ≤ y ∧ y ≤ t + h then 1 else 0
    (I fPlus * dPlus ^ 2 + I fMinus * dMinus ^ 2) / 2 ≤
      H * ((psi fPlus * dPlus - psi fMinus * dMinus) / 2) := by
  /- @proof-region region.target-node.session.828b66a1e5f627fd begin -/
  intro m hm p q b hb hSlope alphaMinus alphaPlus hMinus hPlus t h hh
    f fMinus fPlus dMinus dPlus H c psi I
  have hH : 0 < H := by
    dsimp [H]
    linarith
  have branch (u : ℝ) (a : Fin m) : p a * u + q a ≤ f u :=
    le_ciSup (Finite.bddAbove_range (fun i : Fin m => p i * u + q i)) a
  have endpoint (u : ℝ) (a : Fin m)
      (ha : ∀ i, i ≠ a → p i * u + q i < p a * u + q a) :
      f u = p a * u + q a := by
    letI : Nonempty (Fin m) := ⟨a⟩
    refine le_antisymm (ciSup_le (fun i => ?_)) (branch u a)
    by_cases hi : i = a
    · subst i
      exact le_rfl
    · exact (ha i hi).le
  have eMinus : fMinus = p alphaMinus * (-1 : ℝ) + q alphaMinus :=
    endpoint (-1) alphaMinus hMinus
  have ePlus : fPlus = p alphaPlus * (1 : ℝ) + q alphaPlus :=
    endpoint 1 alphaPlus hPlus
  let s : ℝ := (fPlus - fMinus) / 2
  have ds : fPlus - fMinus = 2 * s := by dsimp [s]; ring
  have hms : dMinus ≤ s := by
    have ha : p alphaMinus * (1 : ℝ) + q alphaMinus ≤ fPlus := branch 1 alphaMinus
    change p alphaMinus ≤ s
    linarith only [ha, eMinus, ds]
  have hsp : s ≤ dPlus := by
    have ha : p alphaPlus * (-1 : ℝ) + q alphaPlus ≤ fMinus := branch (-1) alphaPlus
    change s ≤ p alphaPlus
    linarith only [ha, ePlus, ds]
  have hmb : -b ≤ dMinus := (abs_le.mp (hSlope alphaMinus)).1
  have hpb : dPlus ≤ b := (abs_le.mp (hSlope alphaPlus)).2
  have hv : 0 ≤ dPlus - dMinus := by linarith only [hms, hsp]
  have psi_nonneg (y : ℝ) : 0 ≤ psi y := by
    change 0 ≤ min 1 (max 0 ((y - c) / H))
    exact le_min (by norm_num) (le_max_iff.mpr (Or.inl le_rfl))
  have psi_mono : Monotone psi := by
    intro x y hxy
    change min 1 (max 0 ((x - c) / H)) ≤ min 1 (max 0 ((y - c) / H))
    exact min_le_min_left _ (max_le_max_left _ (div_le_div_of_nonneg_right
      (by linarith only [hxy]) hH.le))
  by_cases hin : (t ≤ fPlus ∧ fPlus ≤ t + h) ∨ (t ≤ fMinus ∧ fMinus ≤ t + h)
  · have bounds : (t - 2 * b ≤ fPlus ∧ fPlus ≤ t + h + 2 * b) ∧
        (t - 2 * b ≤ fMinus ∧ fMinus ≤ t + h + 2 * b) := by
      rcases hin with hp | hm'
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · linarith only [hp.1, hb]
        · linarith only [hp.2, hb]
        · linarith only [hp.1, ds, hsp, hpb]
        · linarith only [hp.2, ds, hms, hmb]
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · linarith only [hm'.1, ds, hms, hmb]
        · linarith only [hm'.2, ds, hsp, hpb]
        · linarith only [hm'.1, hb]
        · linarith only [hm'.2, hb]
    have scaled (y : ℝ) (hy : t - 2 * b ≤ y ∧ y ≤ t + h + 2 * b) :
        H * psi y = y - c := by
      have hlo : 0 ≤ (y - c) / H := div_nonneg (by dsimp [c]; linarith only [hy.1, hb]) hH.le
      have hhi : (y - c) / H ≤ 1 := (div_le_iff₀ hH).2 (by
        dsimp [H, c]
        linarith only [hy.2])
      change H * min 1 (max 0 ((y - c) / H)) = y - c
      rw [max_def, if_pos hlo, min_eq_right hhi, mul_div_cancel₀ _ hH.ne']
    let E : ℝ := (fPlus - c) * dPlus - (fMinus - c) * dMinus
    have ep : E = 2 * s * dPlus + (fMinus - c) * (dPlus - dMinus) := by
      calc
        E = (fPlus - fMinus) * dPlus + (fMinus - c) * (dPlus - dMinus) := by
          dsimp [E]; ring
        _ = _ := by rw [ds]
    have em : E = 2 * s * dMinus + (fPlus - c) * (dPlus - dMinus) := by
      calc
        E = (fPlus - fMinus) * dMinus + (fPlus - c) * (dPlus - dMinus) := by
          dsimp [E]; ring
        _ = _ := by rw [ds]
    have hp2 : 2 * dPlus ^ 2 ≤ E := by
      have h1 : 0 ≤ (dPlus - s) * (b - dPlus) :=
        mul_nonneg (by linarith only [hsp]) (by linarith only [hpb])
      have h2 : 0 ≤ b * (s - dMinus) := mul_nonneg hb.le (by linarith only [hms])
      have h3 : 0 ≤ (fMinus - c - 2 * b) * (dPlus - dMinus) :=
        mul_nonneg (by dsimp [c]; linarith only [bounds.2.1, hb]) hv
      nlinarith only [ep, h1, h2, h3]
    have hm2 : 2 * dMinus ^ 2 ≤ E := by
      have h1 : 0 ≤ (s - dMinus) * (dMinus + b) :=
        mul_nonneg (by linarith only [hms]) (by linarith only [hmb])
      have h2 : 0 ≤ b * (dPlus - s) := mul_nonneg hb.le (by linarith only [hsp])
      have h3 : 0 ≤ (fPlus - c - 2 * b) * (dPlus - dMinus) :=
        mul_nonneg (by dsimp [c]; linarith only [bounds.1.1, hb]) hv
      nlinarith only [em, h1, h2, h3]
    have hI (y d : ℝ) : I y * d ^ 2 ≤ d ^ 2 := by
      by_cases hy : t ≤ y ∧ y ≤ t + h <;> simp [I, hy, sq_nonneg]
    have hE : H * ((psi fPlus * dPlus - psi fMinus * dMinus) / 2) = E / 2 := by
      calc
        _ = ((H * psi fPlus) * dPlus - (H * psi fMinus) * dMinus) / 2 := by ring
        _ = E / 2 := by rw [scaled fPlus bounds.1, scaled fMinus bounds.2]
    rw [hE]
    linarith only [hI fPlus dPlus, hI fMinus dMinus, hp2, hm2]
  · have hp : ¬ (t ≤ fPlus ∧ fPlus ≤ t + h) := fun hp => hin (Or.inl hp)
    have hm' : ¬ (t ≤ fMinus ∧ fMinus ≤ t + h) := fun hm' => hin (Or.inr hm')
    have hd : 0 ≤ psi fPlus * dPlus - psi fMinus * dMinus := by
      by_cases hs : 0 ≤ s
      · have hp' : 0 ≤ dPlus := by linarith only [hs, hsp]
        have hf : fMinus ≤ fPlus := by linarith only [hs, ds]
        have h1 := mul_nonneg (show 0 ≤ psi fPlus - psi fMinus by
          linarith only [psi_mono hf]) hp'
        have h2 := mul_nonneg (psi_nonneg fMinus) hv
        linarith only [h1, h2]
      · have hs' : s ≤ 0 := by linarith only [hs]
        have hm'' : 0 ≤ -dMinus := by linarith only [hs', hms]
        have hf : fPlus ≤ fMinus := by linarith only [hs', ds]
        have h1 := mul_nonneg (show 0 ≤ psi fMinus - psi fPlus by
          linarith only [psi_mono hf]) hm''
        have h2 := mul_nonneg (psi_nonneg fPlus) hv
        linarith only [h1, h2]
    simpa [I, hp, hm'] using mul_nonneg hH.le (show
      0 ≤ (psi fPlus * dPlus - psi fMinus * dMinus) / 2 by linarith only [hd])
  /- @proof-region region.target-node.session.828b66a1e5f627fd end -/

end Statlib.Imported

