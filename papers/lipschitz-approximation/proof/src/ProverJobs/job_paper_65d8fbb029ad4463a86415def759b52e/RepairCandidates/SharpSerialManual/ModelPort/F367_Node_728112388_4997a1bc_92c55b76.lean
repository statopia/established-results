import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_387de9b3c1e94973a7f5
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
namespace Statlib.Imported.SharpSerialManual
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SharpSerialManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SharpSerialManual))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem sharp_statopia_math_node_728112388_4997a1bc : ∀ {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (Jset : Set (Finset n)),
    (∀ I : Finset m, ∀ J : Finset n,
        PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n)) ≤ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm A) ∧
      (∀ I : Finset m, ∀ J : Finset n, (I = ∅ ∨ J = ∅) →
        A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n) = 0 ∧
          PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n)) = 0) ∧

      BddAbove {r : ℝ | ∃ I ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota A b, ∃ J ∈ Jset,
        r = PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n))} ∧
      (∀ r : ℝ, (∃ I ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota A b, ∃ J ∈ Jset,
          r = PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n))) →
        r ≤ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm A) ∧
      (∀ I ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota A b, ∀ J ∈ Jset,
        PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n))
          ≤ ssnp A b Jset) := by
  /- @proof-region region.native.F367_Node_728112388_4997a1bc_92c55b76 begin -/
  intro m n _ _ _ _ A b Jset
  have hmain : ∀ (I : Finset m) (J : Finset n),
      PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n)) ≤ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm A := by
    intro I J
    have hsubI : ∀ (F : m → ℝ), (∑ i : ↥I, F i.val) = ∑ x ∈ I, F x :=
      fun F => (Finset.sum_subtype I (fun x => Iff.rfl) F).symm
    have hfltI : ∀ (F : m → ℝ), (∑ x ∈ I, F x) = ∑ x : m, (if x ∈ I then F x else 0) := by
      intro F
      have hf : (Finset.univ.filter (fun x : m => x ∈ I)) = I := by
        ext x
        simp
      rw [← Finset.sum_filter]
      rw [hf]
    have hsubJ : ∀ (G : n → ℝ), (∑ j : ↥J, G j) = ∑ x ∈ J, G x :=
      fun G => (Finset.sum_subtype J (fun x => Iff.rfl) G).symm
    have hfltJ : ∀ (G : n → ℝ), (∑ x ∈ J, G x) = ∑ x : n, (if x ∈ J then G x else 0) := by
      intro G
      have hf : (Finset.univ.filter (fun x : n => x ∈ J)) = J := by
        ext x
        simp
      rw [← Finset.sum_filter]
      rw [hf]
    have hrestr : ∀ y : EuclideanSpace ℝ m,
        ‖WithLp.toLp 2 (fun i : ↥I => y.ofLp i.val)‖ ≤ ‖y‖ := by
      intro y
      have hsq : ‖WithLp.toLp 2 (fun i : ↥I => y.ofLp i.val)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp]
        calc ∑ i : ↥I, ‖y.ofLp i.val‖ ^ 2
            = ∑ x ∈ I, ‖y.ofLp x‖ ^ 2 := hsubI (fun x => ‖y.ofLp x‖ ^ 2)
          _ = ∑ x : m, (if x ∈ I then ‖y.ofLp x‖ ^ 2 else 0) :=
              hfltI (fun x => ‖y.ofLp x‖ ^ 2)
          _ ≤ ∑ x : m, ‖y.ofLp x‖ ^ 2 := by
              refine Finset.sum_le_sum ?_
              intro x _
              by_cases hx : x ∈ I
              · simp [hx]
              · simp [hx]
                positivity
      calc ‖WithLp.toLp 2 (fun i : ↥I => y.ofLp i.val)‖
          = Real.sqrt (‖WithLp.toLp 2 (fun i : ↥I => y.ofLp i.val)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖y‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖y‖ := Real.sqrt_sq (norm_nonneg y)
    have hext : ∀ v : EuclideanSpace ℝ ↥J,
        ‖WithLp.toLp 2 (fun x : n => if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0)‖ = ‖v‖ := by
      intro v
      have hsq :
          ‖WithLp.toLp 2 (fun x : n => if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0)‖ ^ 2 = ‖v‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp]
        calc ∑ x : n, ‖(if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0)‖ ^ 2
            = ∑ x : n, (if x ∈ J then
                ‖(if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0)‖ ^ 2 else 0) := by
                refine Finset.sum_congr rfl ?_
                intro x _
                by_cases hx : x ∈ J
                · simp [hx]
                · simp [hx]
          _ = ∑ x ∈ J, ‖(if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0)‖ ^ 2 :=
                (hfltJ (fun x => ‖(if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0)‖ ^ 2)).symm
          _ = ∑ j : ↥J, ‖(if h : j.val ∈ J then v.ofLp ⟨j.val, h⟩ else 0)‖ ^ 2 :=
                (hsubJ (fun x => ‖(if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0)‖ ^ 2)).symm
          _ = ∑ j : ↥J, ‖v.ofLp j‖ ^ 2 := by
                refine Finset.sum_congr rfl ?_
                intro j _
                simp [j.2]
      calc ‖WithLp.toLp 2 (fun x : n => if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0)‖
          = Real.sqrt (‖WithLp.toLp 2 (fun x : n => if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt (‖v‖ ^ 2) := by rw [hsq]
        _ = ‖v‖ := Real.sqrt_sq (norm_nonneg v)
    have hgoal : ‖LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n)))‖
        ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := by
      rw [ContinuousLinearMap.opNorm_le_iff (ContinuousLinearMap.opNorm_nonneg _)]
      intro v
      simp only [LinearMap.coe_toContinuousLinearMap]
      have hcoord : Matrix.toEuclideanLin (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n)) v
          = WithLp.toLp 2 (fun i : ↥I =>
              ((Matrix.toEuclideanLin A)
                (WithLp.toLp 2 (fun x : n => if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0))).ofLp i.val) := by
        have hstep : (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n)).mulVec v.ofLp
            = fun i : ↥I =>
              ((Matrix.toEuclideanLin A)
                (WithLp.toLp 2 (fun x : n => if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0))).ofLp i.val := by
          funext i
          rw [Matrix.ofLp_toEuclideanLin_apply]
          simp only [WithLp.ofLp_toLp]
          have h1 : ((A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n)).mulVec v.ofLp) i
              = ∑ j : ↥J, (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n)) i j * v.ofLp j := rfl
          have h3 : (∑ j : ↥J, (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n)) i j * v.ofLp j)
              = ∑ j : ↥J, A i.val j.val * v.ofLp j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            simp [Matrix.submatrix]
          have h2 : (A.mulVec (fun x : n => if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0)) i.val
              = ∑ x : n, A i.val x * (if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0) := rfl
          have hbridge : (∑ x : n, A i.val x * (if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0))
              = ∑ j : ↥J, A i.val j.val * v.ofLp j := by
            calc ∑ x : n, A i.val x * (if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0)
                = ∑ x : n, (if x ∈ J then
                    A i.val x * (if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0) else 0) := by
                    refine Finset.sum_congr rfl ?_
                    intro x _
                    by_cases hx : x ∈ J <;> simp [hx]
              _ = ∑ x ∈ J, A i.val x * (if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0) :=
                    (hfltJ (fun x => A i.val x * (if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0))).symm
              _ = ∑ j : ↥J, A i.val j.val * (if h : j.val ∈ J then v.ofLp ⟨j.val, h⟩ else 0) :=
                    (hsubJ (fun x => A i.val x * (if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0))).symm
              _ = ∑ j : ↥J, A i.val j.val * v.ofLp j := by
                    refine Finset.sum_congr rfl ?_
                    intro j _
                    simp [j.2]
          rw [h1, h3, h2, hbridge]
        rw [Matrix.toEuclideanLin_apply, hstep]
      have hle : ‖(Matrix.toEuclideanLin A)
            (WithLp.toLp 2 (fun x : n => if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0))‖
          ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ *
            ‖WithLp.toLp 2 (fun x : n => if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0)‖ := by
        have h := ContinuousLinearMap.le_opNorm
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
          (WithLp.toLp 2 (fun x : n => if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0))
        simpa only [LinearMap.coe_toContinuousLinearMap] using h
      calc ‖Matrix.toEuclideanLin (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n)) v‖
          = ‖WithLp.toLp 2 (fun i : ↥I =>
              ((Matrix.toEuclideanLin A)
                (WithLp.toLp 2 (fun x : n => if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0))).ofLp i.val)‖ := by
            rw [hcoord]
        _ ≤ ‖(Matrix.toEuclideanLin A)
              (WithLp.toLp 2 (fun x : n => if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0))‖ := hrestr _
        _ ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ *
              ‖WithLp.toLp 2 (fun x : n => if h : x ∈ J then v.ofLp ⟨x, h⟩ else 0)‖ := hle
        _ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ * ‖v‖ := by rw [hext v]
    exact hgoal
  have hS : BddAbove {r : ℝ | ∃ I ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota A b, ∃ J ∈ Jset,
      r = PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n))} := by
    refine ⟨PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm A, ?_⟩
    rintro r ⟨I, _, J, _, rfl⟩
    exact hmain I J
  refine ⟨hmain, ?_, hS, ?_, ?_⟩
  · intro I J hIJ
    have hzero : A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n) = 0 := by
      rcases hIJ with hI | hJ
      · haveI : IsEmpty ↥I := ⟨fun i => by simpa [hI] using i.2⟩
        funext i
        exact (IsEmpty.false i).elim
      · haveI : IsEmpty ↥J := ⟨fun j => by simpa [hJ] using j.2⟩
        funext i j
        exact (IsEmpty.false j).elim
    refine ⟨hzero, ?_⟩
    rw [hzero]
    show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (0 : Matrix ↥I ↥J ℝ))‖ = 0
    rw [show Matrix.toEuclideanLin (0 : Matrix ↥I ↥J ℝ) = 0 by simp]
    have hle : ‖LinearMap.toContinuousLinearMap
        (0 : EuclideanSpace ℝ ↥J →ₗ[ℝ] EuclideanSpace ℝ ↥I)‖ ≤ 0 := by
      rw [ContinuousLinearMap.opNorm_le_iff le_rfl]
      intro x
      simp
    exact le_antisymm hle (ContinuousLinearMap.opNorm_nonneg _)
  · intro r hr
    obtain ⟨I, _, J, _, rfl⟩ := hr
    exact hmain I J
  · intro I hI J hJ
    exact le_csSup hS ⟨I, hI, J, hJ, rfl⟩
  /- @proof-region region.native.F367_Node_728112388_4997a1bc_92c55b76 end -/

#print axioms sharp_statopia_math_node_728112388_4997a1bc
end
end Statlib.Imported.SharpSerialManual

