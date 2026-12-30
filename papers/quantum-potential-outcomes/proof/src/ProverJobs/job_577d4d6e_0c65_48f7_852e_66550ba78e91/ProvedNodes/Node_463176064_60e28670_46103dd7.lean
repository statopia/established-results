import Lean
import ProverJobs.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Vocabulary
import ProverJobs.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Base

namespace PaperProofTasks.job_577d4d6e_0c65_48f7_852e_66550ba78e91

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumInterior then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumInterior))
open _root_.PaperProofTasks.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Statlib.Imported.QuantumInterior
open QuantumInterior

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

set_option autoImplicit false in
theorem hermitian_trace_double_annihilator_60e28670 : ∀ {d : ℕ}
    (U : Submodule ℝ (Square d))
    (hU : ∀ A : Square d, A ∈ U → A.IsHermitian)
    (F : Square d) (hF : F.IsHermitian),
    F ∈ U ↔ ∀ H : Square d, H.IsHermitian →
      (∀ A : Square d, A ∈ U → response A H = 0) → response F H = 0 := by
  /- @proof-region region.target-node.session.2c0aee51290b9295 begin -/
  classical
  intro d U hU F hF
  constructor
  · intro h H _ hzero
    exact hzero F h
  intro h
  let K : Submodule ℝ (Square d) :=
    { carrier := {A | A.IsHermitian}
      zero_mem' := by change (0 : Square d).conjTranspose = 0; simp
      add_mem' := fun ha hb => Matrix.IsHermitian.add ha hb
      smul_mem' := by
        intro r A ha
        change A.conjTranspose = A at ha
        change (r • A).conjTranspose = r • A
        rw [Matrix.conjTranspose_smul, ha]
        rfl }
  let W : Submodule ℝ K := U.comap K.subtype
  let f : K := ⟨F, hF⟩
  have add_left (A B H : Square d) : response (A + B) H = response A H + response B H := by
    unfold response
    rw [add_mul, Matrix.trace_add]
    rfl
  have smul_left (r : ℝ) (A H : Square d) : response (r • A) H = r • response A H := by
    unfold response
    rw [smul_mul_assoc, Matrix.trace_smul]
    simp
  have symm (A H : Square d) : response A H = response H A := by
    unfold response
    rw [Matrix.trace_mul_comm]
  let B : LinearMap.BilinForm ℝ K :=
    { toFun := fun A =>
        { toFun := fun H => response A.val H.val
          map_add' := fun H J => by
            change response A.val (H.val + J.val) = _
            rw [symm A.val, add_left, symm H.val, symm J.val]
          map_smul' := fun r H => by
            change response A.val (r • H.val) = _
            rw [symm A.val, smul_left, symm H.val]
            rfl }
      map_add' := fun A C => by
        ext H
        exact add_left A.val C.val H.val
      map_smul' := fun r A => by
        ext H
        exact smul_left r A.val H.val }
  have hs : B.IsSymm := by
    constructor
    intro A H
    exact symm A.val H.val
  have hsum (A : Square d) (hA : A.IsHermitian) :
      response A A = ∑ i, ∑ j, Complex.normSq (A i j) := by
    have hentry (i j : Fin d) : (starRingEnd ℂ) (A i j) = A j i :=
      congrArg (fun M : Square d => M j i) hA
    change (∑ i, (A * A) i i).re = _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hentry i j, Complex.mul_conj, Complex.ofReal_re]
  have self_zero (A : Square d) (hA : A.IsHermitian) (hz : response A A = 0) : A = 0 := by
    rw [hsum A hA] at hz
    have hrow (i : Fin d) : ∑ j, Complex.normSq (A i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A k j))).mp hz i (Finset.mem_univ i)
    ext i j
    change A i j = 0
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (A i j))).mp
        (hrow i) j (Finset.mem_univ j))
  have hnd : (B.restrict W).Nondegenerate := by
    intro x hx
    apply Subtype.ext
    apply Subtype.ext
    exact self_zero x.val.val x.val.property (hx x)
  have hc := B.isCompl_orthogonal_of_restrict_nondegenerate hs.isRefl hnd
  obtain ⟨u, v, huv, _⟩ := Submodule.existsUnique_add_of_isCompl hc f
  have hv (A : K) (hA : A ∈ W) : response A.val v.val.val = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.mp v.property A hA
  have hz : response F v.val.val = 0 := by
    refine h v.val.val v.val.property ?_
    intro A hA
    exact hv ⟨A, hU A hA⟩ hA
  have heq : u.val.val + v.val.val = F := congrArg Subtype.val huv
  have hv0 : v.val.val = 0 := by
    apply self_zero _ v.val.property
    rw [← heq, add_left, hv u.val u.property, zero_add] at hz
    exact hz
  have hu : u.val.val ∈ U := u.property
  rw [hv0, add_zero] at heq
  exact heq ▸ hu
  /- @proof-region region.target-node.session.2c0aee51290b9295 end -/

end Statlib.Imported

