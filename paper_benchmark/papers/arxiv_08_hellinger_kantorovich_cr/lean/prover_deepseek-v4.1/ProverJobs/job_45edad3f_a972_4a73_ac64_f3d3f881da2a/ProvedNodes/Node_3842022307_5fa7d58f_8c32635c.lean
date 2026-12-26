import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3693843623_f879a3ab_0fee2425
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3990374534_658fef7a_5e78352f
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_826612841_74274c9e_5a903c0e

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem multivariate_c1_polynomial_approximation_on_box_5fa7d58f : ∀ {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (A B : ι → ℝ) (hAB : ∀ i : ι, A i < B i)
    (f : (ι → ℝ) → ℝ)
    (hf_slice : ∀ (i : ι) (x : ι → ℝ),
      DifferentiableAt ℝ
        (fun t : ℝ => f (x + t • (Pi.single i (1 : ℝ) : ι → ℝ))) (0 : ℝ))
    (hf_cont : ∀ i : ι,
      Continuous (fun x : ι → ℝ =>
        deriv (fun t : ℝ => f (x + t • (Pi.single i (1 : ℝ) : ι → ℝ))) 0))
    (η : ℝ) (hη : 0 < η),
    ∃ P : MvPolynomial ι ℝ,
      ∀ x : ι → ℝ, (∀ i : ι, A i ≤ x i ∧ x i ≤ B i) →
        |MvPolynomial.eval x P - f x| ≤ η ∧
        ∀ i : ι,
          |deriv (fun t : ℝ =>
              MvPolynomial.eval (x + t • (Pi.single i (1 : ℝ) : ι → ℝ)) P) 0 -
            deriv (fun t : ℝ =>
              f (x + t • (Pi.single i (1 : ℝ) : ι → ℝ))) 0| ≤ η := by
  /- @proof-region region.target-node.session.1622fa5a7c052b08 begin -/
  intro ι _ _ _ A B hAB f hf_slice hf_cont η hη
  have hf_continuous : Continuous f :=
    continuous_of_continuous_coordinate_directional_658fef7a
      f (fun i x => deriv (fun t : ℝ => f (x + t • (Pi.single i (1 : ℝ) : ι → ℝ))) 0)
      (fun i x => (hf_slice i x).hasDerivAt)
      hf_cont
  have hpoly_diff : ∀ (d : ℕ) (P : MvPolynomial (Fin d) ℝ),
      Differentiable ℝ (fun z : Fin d → ℝ => MvPolynomial.eval z P) := by
    intro d P
    induction P using MvPolynomial.induction_on with
    | C a =>
        simpa using (differentiable_const a : Differentiable ℝ fun _ : Fin d → ℝ => a)
    | add p q hp hq =>
        have h_eq : (fun z : Fin d → ℝ => MvPolynomial.eval z (p + q))
            = fun z => MvPolynomial.eval z p + MvPolynomial.eval z q := by
          funext z
          simp
        rw [h_eq]
        exact hp.add hq
    | mul_X p i hp =>
        have h_eq : (fun z : Fin d → ℝ => MvPolynomial.eval z (p * MvPolynomial.X i))
            = fun z => MvPolynomial.eval z p * z i := by
          funext z
          simp
        rw [h_eq]
        exact hp.mul (differentiable_apply i)
  have hderiv_eq_pderiv :
      ∀ (d : ℕ) (P : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) (i : Fin d),
        deriv (fun t : ℝ =>
          MvPolynomial.eval (x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ)) P) 0 =
          pderiv (fun z : Fin d → ℝ => MvPolynomial.eval z P) x i := by
    intro d P x i
    have hline : HasDerivAt
        (fun t : ℝ => x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ))
        (Pi.single i (1 : ℝ) : Fin d → ℝ) 0 := by
      have hconst : HasDerivAt (fun t : ℝ => x) 0 0 := hasDerivAt_const 0 x
      have hlin : HasDerivAt
          (fun t : ℝ => t • (Pi.single i (1 : ℝ) : Fin d → ℝ))
          (Pi.single i (1 : ℝ) : Fin d → ℝ) 0 := by
        simpa using ((hasDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const
          (Pi.single i (1 : ℝ) : Fin d → ℝ))
      simpa only [Pi.add_apply, zero_add] using hconst.add hlin
    have hF : HasFDerivAt (fun z : Fin d → ℝ => MvPolynomial.eval z P)
        (fderiv ℝ (fun z : Fin d → ℝ => MvPolynomial.eval z P) x)
        (x + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin d → ℝ)) := by
      simpa using (hpoly_diff d P x).hasFDerivAt
    have hcomp := hF.comp_hasDerivAt (0 : ℝ) hline
    change deriv ((fun z : Fin d → ℝ => MvPolynomial.eval z P) ∘
      (fun t : ℝ => x + t • (Pi.single i (1 : ℝ) : Fin d → ℝ))) 0 =
      (fderiv ℝ (fun z : Fin d → ℝ => MvPolynomial.eval z P) x)
        (Pi.single i (1 : ℝ) : Fin d → ℝ)
    rw [hcomp.deriv]
  let H : ℕ → Prop := fun n =>
    ∀ (A B : DataSpace n), (∀ i : Fin n, A i < B i) →
      ∀ (g : DataSpace n → ℝ) (D : Fin n → DataSpace n → ℝ),
        (∀ (i : Fin n) (x : DataSpace n),
          HasDerivAt
            (fun t : ℝ => g (x + t • (Pi.single i (1 : ℝ) : DataSpace n)))
            (D i x) 0) →
        (∀ i : Fin n, Continuous (D i)) →
        ∀ η : ℝ, 0 < η →
          ∃ P : MvPolynomial (Fin n) ℝ,
            ∀ x : DataSpace n,
              (∀ i : Fin n, A i ≤ x i ∧ x i ≤ B i) →
                |MvPolynomial.eval x P - g x| ≤ η ∧
                  ∀ i : Fin n,
                    |pderiv (fun z : DataSpace n => MvPolynomial.eval z P) x i -
                      D i x| ≤ η
  have hbase : H 0 := by
    intro A B hAB g D hD hDc η hη
    refine ⟨MvPolynomial.C (g 0), ?_⟩
    intro x hx
    have hx0 : x = 0 := by
      funext i
      exact Fin.elim0 i
    constructor
    · simp [hx0, le_of_lt hη]
    · intro i
      exact Fin.elim0 i
  have hH : ∀ n : ℕ, H n := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih =>
        exact mv_polynomial_induction_step_fin_succ_f879a3ab n ih
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let φ : DataSpace n → (ι → ℝ) := fun y i => y (e i)
  let A' : DataSpace n := fun j => A (e.symm j)
  let B' : DataSpace n := fun j => B (e.symm j)
  have hAB' : ∀ j : Fin n, A' j < B' j := fun j => hAB (e.symm j)
  let g : DataSpace n → ℝ := fun y => f (φ y)
  let D' : Fin n → DataSpace n → ℝ := fun j y =>
    deriv (fun t : ℝ =>
      f (φ y + t • (Pi.single (e.symm j) (1 : ℝ) : ι → ℝ))) 0
  have hφ_line : ∀ (y : DataSpace n) (j : Fin n) (t : ℝ),
      φ (y + t • (Pi.single j (1 : ℝ) : DataSpace n)) =
        φ y + t • (Pi.single (e.symm j) (1 : ℝ) : ι → ℝ) := by
    intro y j t
    funext i
    by_cases h : i = e.symm j
    · subst h
      simp [φ, Pi.single_apply]
    · have h' : e i ≠ j := by
        intro he
        apply h
        rw [← he]
        exact (e.symm_apply_apply i).symm
      simp [φ, Pi.single_apply, h, h']
  have hD' : ∀ (j : Fin n) (y : DataSpace n),
      HasDerivAt
        (fun t : ℝ => g (y + t • (Pi.single j (1 : ℝ) : DataSpace n)))
        (D' j y) 0 := by
    intro j y
    have hslice : (fun t : ℝ =>
        g (y + t • (Pi.single j (1 : ℝ) : DataSpace n))) =
        (fun t : ℝ =>
          f (φ y + t • (Pi.single (e.symm j) (1 : ℝ) : ι → ℝ))) := by
      funext t
      simp only [g]
      rw [hφ_line y j t]
    rw [hslice]
    exact (hf_slice (e.symm j) (φ y)).hasDerivAt
  have hφcontinuous : Continuous (fun y : DataSpace n => φ y) := by
    apply continuous_pi
    intro i
    exact continuous_apply (e i)
  have hD'cont : ∀ j : Fin n, Continuous (D' j) := by
    intro j
    exact (hf_cont (e.symm j)).comp hφcontinuous
  obtain ⟨P', hP'⟩ := hH n A' B' hAB' g D' hD' hD'cont η hη
  let P : MvPolynomial ι ℝ := MvPolynomial.rename (fun j : Fin n => e.symm j) P'
  refine ⟨P, ?_⟩
  intro x hx
  let y : DataSpace n := fun j => x (e.symm j)
  have hybox : ∀ j : Fin n, A' j ≤ y j ∧ y j ≤ B' j := by
    intro j
    simpa [A', B', y] using hx (e.symm j)
  have hφy : φ y = x := by
    funext i
    simp [φ, y]
  have hevalP : MvPolynomial.eval x P = MvPolynomial.eval y P' := by
    simp only [P, MvPolynomial.eval_rename]
    congr 1
  obtain ⟨hval, hderivbound⟩ := hP' y hybox
  constructor
  · simpa [hevalP, g, hφy] using hval
  · intro i
    have hcoords : ∀ t : ℝ,
        (fun j : Fin n =>
          (x + t • (Pi.single i (1 : ℝ) : ι → ℝ)) (e.symm j)) =
          y + t • (Pi.single (e i) (1 : ℝ) : DataSpace n) := by
      intro t
      funext j
      by_cases hj : j = e i
      · subst hj
        simp [y]
      · have hsym : e.symm j ≠ i := by
          intro h
          apply hj
          have h' := congrArg e h
          simpa using h'
        simp [y, Pi.single, hj, hsym]
    have hlinefun :
        (fun t : ℝ =>
          MvPolynomial.eval
            (x + t • (Pi.single i (1 : ℝ) : ι → ℝ)) P) =
        (fun t : ℝ =>
          MvPolynomial.eval
            (y + t • (Pi.single (e i) (1 : ℝ) : DataSpace n)) P') := by
      funext t
      simp only [P, MvPolynomial.eval_rename]
      change MvPolynomial.eval
          (fun j : Fin n =>
            (x + t • (Pi.single i (1 : ℝ) : ι → ℝ)) (e.symm j)) P' =
        MvPolynomial.eval
          (y + t • (Pi.single (e i) (1 : ℝ) : DataSpace n)) P'
      rw [hcoords t]
    have hderivP :
        deriv (fun t : ℝ =>
          MvPolynomial.eval
            (x + t • (Pi.single i (1 : ℝ) : ι → ℝ)) P) 0 =
        pderiv (fun z : DataSpace n => MvPolynomial.eval z P') y (e i) := by
      rw [hlinefun]
      exact hderiv_eq_pderiv n P' y (e i)
    have hD'eq :
        D' (e i) y =
          deriv (fun t : ℝ =>
            f (x + t • (Pi.single i (1 : ℝ) : ι → ℝ))) 0 := by
      simp [D', hφy]
    simpa [hderivP, hD'eq] using hderivbound (e i)
  /- @proof-region region.target-node.session.1622fa5a7c052b08 end -/

end Statlib.Imported

