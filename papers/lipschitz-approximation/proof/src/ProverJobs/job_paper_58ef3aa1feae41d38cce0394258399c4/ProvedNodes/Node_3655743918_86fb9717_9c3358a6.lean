import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2262281171_7440bac5_ce7afa82
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_788868173_d3fce9fe_c0b1e79b

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3655743918_86fb9717 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f)
    (w : Fin d → ℕ)
    (hw : ((∑ j : Fin d, w j : ℕ) : ℝ) + 2 ≤ (holderOrder s : ℝ))
    (k : Fin d) (t : ℝ) (ht : |t| ≤ 1)
    (y : Fin d → ℝ) (hy : y ∈ unitCube d)
    (hyminus : (fun j : Fin d => if j = k then y j - t else y j) ∈ unitCube d)
    (hyplus : (fun j : Fin d => if j = k then y j + t else y j) ∈ unitCube d),
    |partialDeriv w f y -
          (1 / 2) * partialDeriv w f (fun j : Fin d => if j = k then y j - t else y j) -
        (1 / 2) * partialDeriv w f (fun j : Fin d => if j = k then y j + t else y j)| ≤
      |t| ^ 2 := by
  /- @proof-region region.target-node.session.d5b5f51859b8b786 begin -/
  intro d hd s hs f hf w hw k t ht y hy hyminus hyplus
  set g : (Fin d → ℝ) → ℝ := partialDeriv w f with hg
  set a : ℝ := |t| with ha
  have ha0 : 0 ≤ a := by rw [ha]; exact abs_nonneg t
  have ha1 : a ≤ 1 := by rw [ha]; exact ht
  set phi : ℝ → ℝ := fun tau => g (fun j : Fin d => if j = k then y j + tau else y j) with hphi
  have hminus : y k - t ∈ Set.Icc (0 : ℝ) 1 := by simpa using hyminus k
  have hplus : y k + t ∈ Set.Icc (0 : ℝ) 1 := by simpa using hyplus k
  have hkIcc : ∀ τ : ℝ, |τ| ≤ a → (y k + τ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro τ hτ
    have hτa : |τ| ≤ |t| := by rw [ha] at hτ; exact hτ
    by_cases ht0 : 0 ≤ t
    · rw [abs_of_nonneg ht0] at hτa
      have hb := abs_le.1 hτa
      constructor <;> linarith [hminus.1, hplus.2, hb.1, hb.2]
    · have ht0' : t < 0 := lt_of_not_ge ht0
      rw [abs_of_neg ht0'] at hτa
      have hb := abs_le.1 hτa
      constructor <;> linarith [hplus.1, hminus.2, hb.1, hb.2]
  have hcube : ∀ τ : ℝ, |τ| ≤ a →
      (fun j : Fin d => if j = k then y j + τ else y j) ∈ unitCube d := by
    intro τ hτ j
    by_cases hj : j = k
    · have hjk : (fun j : Fin d => if j = k then y j + τ else y j) j = y k + τ := by
        simp [hj]
      rw [hjk]
      exact hkIcc τ hτ
    · have hjk : (fun j : Fin d => if j = k then y j + τ else y j) j = y j := by
        simp [hj]
      rw [hjk]
      exact hy j
  have hgamma : ∀ x : ℝ,
      HasDerivAt (fun τ : ℝ => fun j : Fin d => if j = k then y j + τ else y j)
        (Pi.single k (1 : ℝ)) x := by
    intro x
    refine hasDerivAtFilter_pi.mpr ?_
    intro j
    by_cases hj : j = k
    · have hfun : (fun τ : ℝ => (if j = k then y j + τ else y j)) = fun τ : ℝ => y j + τ := by
        funext τ
        rw [if_pos hj]
      rw [hfun]
      have hsingle : (Pi.single k (1 : ℝ) : Fin d → ℝ) j = 1 := by
        rw [← hj]
        simp
      rw [hsingle]
      exact (hasDerivAt_id x).const_add (y j)
    · have hfun : (fun τ : ℝ => (if j = k then y j + τ else y j)) = fun _ => y j := by
        funext τ
        rw [if_neg hj]
      rw [hfun]
      have hsingle : (Pi.single k (1 : ℝ) : Fin d → ℝ) j = 0 := by
        simp [Pi.single_apply, hj]
      rw [hsingle]
      exact hasDerivAt_const x (y j)
  have hgwithin : ∀ z : Fin d → ℝ, z ∈ unitCube d →
      HasFDerivWithinAt g (fderivWithin ℝ g (unitCube d) z) (unitCube d) z := by
    intro z hz
    have hdiffg : DifferentiableWithinAt ℝ g (unitCube d) z := by
      rw [hg]
      have h2 : ((∑ j : Fin d, w j : ℕ) : ℝ) < (holderOrder s : ℝ) := by linarith
      have h3 : (∑ j : Fin d, w j) < holderOrder s := by exact_mod_cast h2
      exact (hf.1 w h3) z hz
    exact hdiffg.hasFDerivWithinAt
  have hcont : ContinuousOn phi (Set.Icc (-a) a) := by
    intro x hx
    have hxcube : (fun j : Fin d => if j = k then y j + x else y j) ∈ unitCube d :=
      hcube x (by rw [abs_le]; exact ⟨hx.1, hx.2⟩)
    have hmaps : Set.MapsTo (fun τ : ℝ => fun j : Fin d => if j = k then y j + τ else y j)
        (Set.Icc (-a) a) (unitCube d) := by
      intro τ hτ
      exact hcube τ (by rw [abs_le]; exact ⟨hτ.1, hτ.2⟩)
    have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt x (hgwithin _ hxcube)
      (hgamma x).hasDerivWithinAt hmaps
    exact hcomp.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (-a) a, DifferentiableAt ℝ phi x := by
    intro x hx
    have hxabs : |x| < a := by rw [abs_lt]; exact hx
    have hxcube : (fun j : Fin d => if j = k then y j + x else y j) ∈ unitCube d :=
      hcube x (le_of_lt hxabs)
    have hevent : ∀ᶠ x' : ℝ in nhds x,
        (fun j : Fin d => if j = k then y j + x' else y j) ∈ unitCube d := by
      have hpos : 0 < a - |x| := by linarith
      filter_upwards [Metric.ball_mem_nhds x hpos] with x' hx'
      rw [Metric.mem_ball, Real.dist_eq] at hx'
      have hb := abs_lt.1 hx'
      have hx'abs : |x'| < a := by
        rw [abs_lt]
        constructor <;> linarith [le_abs_self x, neg_le_abs x]
      exact hcube x' (le_of_lt hx'abs)
    have hcomp := HasFDerivWithinAt.comp_hasDerivAt x (hgwithin _ hxcube) (hgamma x) hevent
    exact hcomp.differentiableAt
  have hidx : (∑ j : Fin d, w j) + 2 ≤ holderOrder s := by
    have h2 : ((∑ j : Fin d, w j : ℕ) : ℝ) + 2 ≤ (holderOrder s : ℝ) := hw
    have h3 : (((∑ j : Fin d, w j) + 2 : ℕ) : ℝ) ≤ (holderOrder s : ℝ) := by
      push_cast
      push_cast at h2
      linarith
    exact_mod_cast h3
  have hchild : ∀ x' ∈ Set.Ioo (-a) a,
      DifferentiableWithinAt ℝ (coordDerivWithin k (partialDeriv w f)) (unitCube d)
          (fun j : Fin d => if j = k then y j + x' else y j) ∧
        |fderivWithin ℝ (coordDerivWithin k (partialDeriv w f)) (unitCube d)
            (fun j : Fin d => if j = k then y j + x' else y j) (Pi.single k (1 : ℝ))| ≤ 1 := by
    intro x' hx'
    have hx'abs : |x'| < a := by rw [abs_lt]; exact hx'
    exact statopia_math_node_2262281171_7440bac5 d hd (holderOrder s) f hf.1 hf.2.1 w k hidx
      (fun j : Fin d => if j = k then y j + x' else y j) (hcube x' (le_of_lt hx'abs))
  have hcube_event : ∀ x' ∈ Set.Ioo (-a) a, ∀ᶠ τ : ℝ in nhds x',
      (fun j : Fin d => if j = k then y j + τ else y j) ∈ unitCube d := by
    intro x' hx'
    have hx'abs : |x'| < a := by rw [abs_lt]; exact hx'
    have hpos : 0 < a - |x'| := by linarith
    filter_upwards [Metric.ball_mem_nhds x' hpos] with τ hτ
    rw [Metric.mem_ball, Real.dist_eq] at hτ
    have hb := abs_lt.1 hτ
    have hτabs : |τ| < a := by
      rw [abs_lt]
      constructor <;> linarith [le_abs_self x', neg_le_abs x']
    exact hcube τ (le_of_lt hτabs)
  have hPsi_deriv : ∀ x ∈ Set.Ioo (-a) a,
      HasDerivAt (fun τ : ℝ => coordDerivWithin k (partialDeriv w f)
          (fun j : Fin d => if j = k then y j + τ else y j))
        (fderivWithin ℝ (coordDerivWithin k (partialDeriv w f)) (unitCube d)
          (fun j : Fin d => if j = k then y j + x else y j) (Pi.single k (1 : ℝ))) x := by
    intro x hx
    exact HasFDerivWithinAt.comp_hasDerivAt x (hchild x hx).1.hasFDerivWithinAt
      (hgamma x) (hcube_event x hx)
  have hphi_deriv : ∀ x' ∈ Set.Ioo (-a) a, deriv phi x' =
      coordDerivWithin k (partialDeriv w f)
        (fun j : Fin d => if j = k then y j + x' else y j) := by
    intro x' hx'
    have hx'abs : |x'| < a := by rw [abs_lt]; exact hx'
    have hd := HasFDerivWithinAt.comp_hasDerivAt x'
      (hgwithin _ (hcube x' (le_of_lt hx'abs))) (hgamma x') (hcube_event x' hx')
    simpa [hphi, hg, coordDerivWithin] using hd.deriv
  have hderiv2 : ∀ x ∈ Set.Ioo (-a) a,
      HasDerivAt (deriv phi)
        (fderivWithin ℝ (coordDerivWithin k (partialDeriv w f)) (unitCube d)
          (fun j : Fin d => if j = k then y j + x else y j) (Pi.single k (1 : ℝ))) x := by
    intro x hx
    have heq : deriv phi =ᶠ[nhds x] (fun τ : ℝ => coordDerivWithin k (partialDeriv w f)
        (fun j : Fin d => if j = k then y j + τ else y j)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with τ hτ
      exact hphi_deriv τ hτ
    exact (hPsi_deriv x hx).congr_of_eventuallyEq heq
  have hdiff2 : ∀ x ∈ Set.Ioo (-a) a, DifferentiableAt ℝ (deriv phi) x := by
    intro x hx
    exact (hderiv2 x hx).differentiableAt
  have hbound : ∀ x ∈ Set.Ioo (-a) a, |deriv (deriv phi) x| ≤ 1 := by
    intro x hx
    rw [(hderiv2 x hx).deriv]
    exact (hchild x hx).2
  have hst := statopia_math_node_788868173_d3fce9fe phi a 1 ha0 zero_le_one hcont hdiff hdiff2 hbound
  have hsq : 1 * a ^ 2 / 2 ≤ |t| ^ 2 := by
    rw [ha]
    nlinarith [sq_nonneg (|t|)]
  have hmain : |phi 0 - (1 / 2) * phi (-a) - (1 / 2) * phi a| ≤ |t| ^ 2 :=
    le_trans hst.2 hsq
  have hgoal : |partialDeriv w f y -
        (1 / 2) * partialDeriv w f (fun j : Fin d => if j = k then y j - t else y j) -
      (1 / 2) * partialDeriv w f (fun j : Fin d => if j = k then y j + t else y j)|
      = |phi 0 - (1 / 2) * phi (-a) - (1 / 2) * phi a| := by
    have h0 : phi 0 = partialDeriv w f y := by
      simp only [hphi, hg]
      congr 1
      funext j
      by_cases hj : j = k <;> simp [hj]
    by_cases ht0 : 0 ≤ t
    · have hae : a = t := by rw [ha, abs_of_nonneg ht0]
      have hm : phi (-a) =
          partialDeriv w f (fun j : Fin d => if j = k then y j - t else y j) := by
        simp only [hphi, hg]
        congr 1
        funext j
        by_cases hj : j = k <;> simp [hj, hae, sub_eq_add_neg]
      have hp : phi a =
          partialDeriv w f (fun j : Fin d => if j = k then y j + t else y j) := by
        simp only [hphi, hg]
        congr 1
        funext j
        by_cases hj : j = k <;> simp [hj, hae, sub_eq_add_neg]
      rw [h0, hm, hp]
    · have ht0' : t < 0 := lt_of_not_ge ht0
      have hae : a = -t := by rw [ha, abs_of_neg ht0']
      have hm : phi (-a) =
          partialDeriv w f (fun j : Fin d => if j = k then y j + t else y j) := by
        simp only [hphi, hg]
        congr 1
        funext j
        by_cases hj : j = k <;> simp [hj, hae, sub_eq_add_neg]
      have hp : phi a =
          partialDeriv w f (fun j : Fin d => if j = k then y j - t else y j) := by
        simp only [hphi, hg]
        congr 1
        funext j
        by_cases hj : j = k <;> simp [hj, hae, sub_eq_add_neg]
      rw [h0, hm, hp]
      congr 1
      ring
  rw [hgoal]
  exact hmain
  /- @proof-region region.target-node.session.d5b5f51859b8b786 end -/

end
end Statlib.Imported

