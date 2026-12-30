import Lean
import ProverJobs.job_577d4d6e_0c65_48f7_852e_66550ba78e91.ExternalNodes.Node_d430408e223140178b85
import ProverJobs.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Vocabulary
import ProverJobs.job_577d4d6e_0c65_48f7_852e_66550ba78e91.ProvedNodes
import ProverJobs.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Base

namespace PaperProofTasks.job_577d4d6e_0c65_48f7_852e_66550ba78e91

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumInterior then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumInterior))
open _root_.PaperProofTasks.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Statlib.Imported.QuantumInterior

theorem thm_interior {d m : ℕ} {S R : Type*} [Fintype S] [Fintype R]
    {Y : R → Type*} [∀ r : R, Fintype (Y r)]
    (G : Set (S × R)) (s : S) (hs : (settings G s).Nonempty)
    (M : (r : R) → POVM d (Y r))
    (E : Fin m → Square d) (hE : ∀ j : Fin m, E j ∈ availableEffects G s M)
    (hIndependent : LinearIndependent ℝ (withIdentity E))
    (hSpan : Submodule.span ℝ (Set.range (withIdentity E)) = measurementSpan G s M)
    (F : Square d) (hF : F.IsHermitian)
    (p : Fin m → ℝ) (hp : p ∈ measurementMap E '' densityStates d)
    (hPos : ∃ rho0 : Square d, rho0 ∈ compatibleStates E p ∧ rho0.PosDef) :
    lowerBound E F p = upperBound E F p ↔ F ∈ measurementSpan G s M
:= by
  /- @proof-region region.root.9bfb87889d37 begin -/
  classical
  have hV : ∀ A : Square d, A ∈ measurementSpan G s M → A.IsHermitian := by
    intro A hA
    change A ∈ Submodule.span ℝ (availableEffects G s M) at hA
    induction hA using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨r, y, _, rfl⟩ := hB
      exact ((M r).positive y).isHermitian
    | zero => exact Matrix.isHermitian_zero
    | add B C hB hC ihB ihC => exact ihB.add ihC
    | smul a B hB ihB =>
      change (a • B).conjTranspose = a • B
      rw [Matrix.conjTranspose_smul, show B.conjTranspose = B from ihB]
      simp
  have htrace (H : Square d) (hH : H.IsHermitian) : (H.trace).im = 0 := by
    change (∑ i : Fin d, H i i).im = 0
    rw [Complex.im_sum]
    have hd (i : Fin d) : (H i i).im = 0 := Complex.conj_eq_iff_im.mp (hH.apply i i)
    simp [hd]
  have hann (H : Square d) (hH : H.IsHermitian) :
      (∀ A : Square d, A ∈ measurementSpan G s M → response A H = 0) ↔
        H.trace = 0 ∧ measurementMap E H = 0 := by
    have hgen (i : Option (Fin m)) : withIdentity E i ∈ measurementSpan G s M := by
      rw [← hSpan]
      exact Submodule.subset_span ⟨i, rfl⟩
    constructor
    · intro h
      have hI : response (1 : Square d) H = 0 := h _ (hgen none)
      refine ⟨Complex.ext ?_ ((htrace H hH).trans Complex.zero_im.symm), ?_⟩
      · simpa [response] using hI
      · funext j
        exact h _ (hgen (some j))
    · rintro ⟨ht, he⟩ A hA
      rw [← hSpan] at hA
      induction hA using Submodule.span_induction with
      | mem B hB =>
        obtain ⟨i, rfl⟩ := hB
        cases i with
        | none => simp [withIdentity, response, ht]
        | some j => exact congrFun he j
      | zero => simp [response]
      | add B C hB hC ihB ihC =>
        simpa only [response, Matrix.add_mul, Matrix.trace_add, Complex.add_re, zero_add] using
          congrArg₂ (· + ·) ihB ihC
      | smul a B hB ihB =>
        simpa only [response, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_zero] using
          congrArg (a • ·) ihB
  let D : Set (Square d) := {H | ∃ rho1 : Square d,
    rho1 ∈ compatibleStates E p ∧ ∃ rho2 : Square d,
      rho2 ∈ compatibleStates E p ∧ H = rho1 - rho2}
  have hD := compatible_difference_span_20fe5239 E p hPos
  change (↑(Submodule.span ℝ D) : Set (Square d)) =
    {H | H.IsHermitian ∧ H.trace = (0 : ℂ) ∧ measurementMap E H = 0} at hD
  have hpoint : lowerBound E F p = upperBound E F p ↔
      ∀ H : Square d, H ∈ Submodule.span ℝ D → response F H = 0 := by
    let M' : (r : R) → PaperProofTasks.job_paper_3f9958a560764a4d9e6b23ad90f922ac.Statlib.Imported.QuantumInterior.POVM d (Y r) :=
      fun r => ⟨(M r).effect, (M r).positive, (M r).complete⟩
    have hpair : lowerBound E F p = upperBound E F p ↔
        ∀ rho1 rho2 : Square d, rho1 ∈ compatibleStates E p →
          rho2 ∈ compatibleStates E p → response F (rho1 - rho2) = 0 :=
      (PaperProofTasks.job_paper_3f9958a560764a4d9e6b23ad90f922ac.Statlib.Imported.paper_3f9958a560764a4d9e6b23ad90f922ac
        G s hs M' E hE hIndependent hSpan F hF p hp).2
    apply hpair.trans
    constructor
    · intro hz H hH
      induction hH using Submodule.span_induction with
      | mem B hB =>
        obtain ⟨rho1, h1, rho2, h2, rfl⟩ := hB
        exact hz rho1 rho2 h1 h2
      | zero => simp [response]
      | add B C hB hC ihB ihC =>
        simpa only [response, Matrix.mul_add, Matrix.trace_add, Complex.add_re, zero_add] using
          congrArg₂ (· + ·) ihB ihC
      | smul a B hB ihB =>
        simpa only [response, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_zero] using
          congrArg (a • ·) ihB
    · intro hz rho1 rho2 h1 h2
      exact hz _ (Submodule.subset_span (s := D) ⟨rho1, h1, rho2, h2, rfl⟩)
  rw [hpoint, hermitian_trace_double_annihilator_60e28670 _ hV F hF]
  constructor
  · intro hz H hH hAnn
    apply hz H
    change H ∈ (↑(Submodule.span ℝ D) : Set (Square d))
    rw [hD]
    exact ⟨hH, (hann H hH).mp hAnn⟩
  · intro hz H hH
    change H ∈ (↑(Submodule.span ℝ D) : Set (Square d)) at hH
    rw [hD] at hH
    exact hz H hH.1 ((hann H hH.1).mpr hH.2)
  /- @proof-region region.root.9bfb87889d37 end -/

end Statlib.Imported

