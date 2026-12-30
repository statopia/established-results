import Lean
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Vocabulary
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Base

namespace PaperProofTasks.job_4f45153e_ad9c_406b_b04c_192af0c12dcc

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Statlib.Imported
open scoped BigOperators ComplexOrder

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder

set_option autoImplicit false in
theorem width_fibers_to_pairs_14a88f11 : ∀ {d m : ℕ} (hd : 0 < d)
    (E : Fin m → WidthMatrix d) (F : WidthMatrix d),
    IsLUB
      {w : ℝ | ∃ rho sigma : WidthMatrix d,
        rho ∈ widthDensityStates d ∧ sigma ∈ widthDensityStates d ∧
        widthMeasurementMap E rho = widthMeasurementMap E sigma ∧
        w = |widthTracePairing F (rho - sigma)|}
      (worstCaseIdentifiedWidth E F) := by
  /- @proof-region region.target-node.session.03b6ca7c00afecb8 begin -/
  intro d m hd E F
  let P : Set ℝ := {w | ∃ rho sigma : WidthMatrix d,
    rho ∈ widthDensityStates d ∧ sigma ∈ widthDensityStates d ∧
    widthMeasurementMap E rho = widthMeasurementMap E sigma ∧
    w = |widthTracePairing F (rho - sigma)|}
  let W : Set ℝ := (fun p : Fin m → ℝ => widthUpperEndpoint E F p -
    widthLowerEndpoint E F p) '' (widthMeasurementMap E '' widthDensityStates d)
  change IsLUB P (sSup W)
  have hD : (widthDensityStates d).Nonempty := by
    let i : Fin d := ⟨0, hd⟩
    let v : Fin d → ℂ := fun j => if j = i then 1 else 0
    refine ⟨Matrix.diagonal v, Matrix.PosSemidef.diagonal ?_, ?_⟩
    · intro j
      change (0 : ℂ) ≤ (if j = i then 1 else 0)
      split <;> simp
    · simp [v, Matrix.trace_diagonal, Finset.sum_ite_eq']
  have hbound : ∃ C : ℝ, ∀ rho ∈ widthDensityStates d, |widthTracePairing F rho| ≤ C := by
    refine ⟨∑ i : Fin d, ∑ j : Fin d, ‖F i j‖ * (d : ℝ), ?_⟩
    intro rho hr
    change rho.PosSemidef ∧ Matrix.trace rho = (1 : ℂ) at hr
    obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hr.1
    have hterm (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
      change ((starRingEnd ℂ) z * z).re = ‖z‖ ^ 2
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hsum : (∑ i : Fin d, ∑ k : Fin d, ‖B k i‖ ^ 2) = (1 : ℝ) := by
      have ht := congrArg Complex.re hr.2
      simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.one_re, hterm] using ht
    have hB (k i : Fin d) : ‖B k i‖ ≤ 1 := by
      have h1 : ‖B k i‖ ^ 2 ≤ ∑ l : Fin d, ‖B l i‖ ^ 2 :=
        Finset.single_le_sum (f := fun l : Fin d => ‖B l i‖ ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ k)
      have h2 : (∑ l : Fin d, ‖B l i‖ ^ 2) ≤ ∑ j : Fin d, ∑ l : Fin d, ‖B l j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin d => ∑ l : Fin d, ‖B l j‖ ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ i)
      rw [hsum] at h2
      have h3 := h1.trans h2
      nlinarith only [h3, sq_nonneg (‖B k i‖ - 1)]
    have hentry (i j : Fin d) : ‖(B.conjTranspose * B) i j‖ ≤ (d : ℝ) := by
      rw [Matrix.mul_apply, show (d : ℝ) = ∑ _ : Fin d, (1 : ℝ) by simp]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro k _
      rw [Matrix.conjTranspose_apply, norm_mul]
      change ‖(starRingEnd ℂ) (B k i)‖ * ‖B k j‖ ≤ 1
      rw [Complex.norm_conj]
      calc
        ‖B k i‖ * ‖B k j‖ ≤ 1 * 1 := by gcongr <;> apply hB
        _ = 1 := by norm_num
    unfold widthTracePairing
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold Matrix.trace
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    rw [norm_mul]
    gcongr
    exact hentry j i
  obtain ⟨C, hC⟩ := hbound
  have hsub (rho sigma : WidthMatrix d) :
      widthTracePairing F (rho - sigma) = widthTracePairing F rho - widthTracePairing F sigma := by
    simp only [widthTracePairing, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hP : 2 * C ∈ upperBounds P := by
    rintro w ⟨rho, sigma, hr, hs, _, rfl⟩
    rw [hsub, abs_le]
    have hr' := abs_le.mp (hC rho hr)
    have hs' := abs_le.mp (hC sigma hs)
    constructor <;> linarith only [hr'.1, hr'.2, hs'.1, hs'.2]
  have hWne : W.Nonempty := by
    obtain ⟨rho, hr⟩ := hD
    exact ⟨_, ⟨widthMeasurementMap E rho, ⟨rho, hr, rfl⟩, rfl⟩⟩
  have hfiber (p : Fin m → ℝ) (hp : p ∈ widthMeasurementMap E '' widthDensityStates d) :
      (widthTracePairing F '' widthCompatibleStates E p).Nonempty := by
    obtain ⟨rho, hr, hpr⟩ := hp
    exact ⟨_, ⟨rho, ⟨hr, hpr⟩, rfl⟩⟩
  have htop (p : Fin m → ℝ) : BddAbove (widthTracePairing F '' widthCompatibleStates E p) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨rho, hr, rfl⟩
    exact (abs_le.mp (hC rho hr.1)).2
  have hbot (p : Fin m → ℝ) : BddBelow (widthTracePairing F '' widthCompatibleStates E p) := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨rho, hr, rfl⟩
    exact (abs_le.mp (hC rho hr.1)).1
  have hupper {u : ℝ} (hu : u ∈ upperBounds P) : u ∈ upperBounds W := by
    rintro _ ⟨p, hp, rfl⟩
    let S := widthTracePairing F '' widthCompatibleStates E p
    change sSup S - sInf S ≤ u
    have hne : S.Nonempty := hfiber p hp
    have hab (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) : a - b ≤ u := by
      obtain ⟨rho, ⟨hr, hpr⟩, rfl⟩ := ha
      obtain ⟨sigma, ⟨hs, hps⟩, rfl⟩ := hb
      have hh : |widthTracePairing F (rho - sigma)| ≤ u :=
        hu ⟨rho, sigma, hr, hs, hpr.trans hps.symm, rfl⟩
      rw [hsub] at hh
      exact (abs_le.mp hh).2
    apply sub_le_iff_le_add.mpr
    apply csSup_le hne
    intro a ha
    have hai : a - u ≤ sInf S := by
      apply le_csInf hne
      intro b hb
      linarith only [hab a b ha hb]
    linarith only [hai]
  have hWL : IsLUB W (sSup W) := isLUB_csSup hWne ⟨2 * C, hupper hP⟩
  refine ⟨?_, fun _ hu => hWL.2 (hupper hu)⟩
  rintro _ ⟨rho, sigma, hr, hs, heq, rfl⟩
  let p := widthMeasurementMap E rho
  have hp : p ∈ widthMeasurementMap E '' widthDensityStates d := ⟨rho, hr, rfl⟩
  have hWle : widthUpperEndpoint E F p - widthLowerEndpoint E F p ≤ sSup W :=
    hWL.1 ⟨p, hp, rfl⟩
  have hmemr : widthTracePairing F rho ∈ widthTracePairing F '' widthCompatibleStates E p :=
    ⟨rho, ⟨hr, rfl⟩, rfl⟩
  have hmems : widthTracePairing F sigma ∈ widthTracePairing F '' widthCompatibleStates E p :=
    ⟨sigma, ⟨hs, heq.symm⟩, rfl⟩
  have hru : widthTracePairing F rho ≤ widthUpperEndpoint E F p := le_csSup (htop p) hmemr
  have hsu : widthTracePairing F sigma ≤ widthUpperEndpoint E F p := le_csSup (htop p) hmems
  have hrl : widthLowerEndpoint E F p ≤ widthTracePairing F rho := csInf_le (hbot p) hmemr
  have hsl : widthLowerEndpoint E F p ≤ widthTracePairing F sigma := csInf_le (hbot p) hmems
  change |widthTracePairing F (rho - sigma)| ≤ sSup W
  rw [hsub, abs_le]
  constructor <;> linarith only [hru, hsu, hrl, hsl, hWle]
  /- @proof-region region.target-node.session.03b6ca7c00afecb8 end -/

end Statlib.Imported

