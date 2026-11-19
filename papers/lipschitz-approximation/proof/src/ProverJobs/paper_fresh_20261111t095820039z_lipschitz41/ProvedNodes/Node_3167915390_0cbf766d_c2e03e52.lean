import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_941bf1ae4dae4d2c9a97

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3167915390_0cbf766d : ∀ (m n : ℕ) (W : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)),
    LNN.FNNRep.subOpNorm W I J =
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.subOpNorm W I J := by
  /- @proof-region region.target-node.session.8c2be6c8c9fe093f begin -/
  intro m n W I J
  show ‖(Matrix.toEuclideanLin
        (W.submatrix (fun i : ↥I => (i : Fin m)) (fun j : ↥J => (j : Fin n)))).toContinuousLinearMap‖
      = sSup ((fun x : Fin n → ℝ => Real.sqrt (∑ i ∈ I, ((W.mulVec x) i) ^ 2)) ''
          {x : Fin n → ℝ | (∑ j ∈ J, x j ^ 2) ≤ 1 ∧ ∀ j, j ∉ J → x j = 0})
  set S := (fun x : Fin n → ℝ => Real.sqrt (∑ i ∈ I, ((W.mulVec x) i) ^ 2)) ''
      {x : Fin n → ℝ | (∑ j ∈ J, x j ^ 2) ≤ 1 ∧ ∀ j, j ∉ J → x j = 0} with hS
  set A := W.submatrix (fun i : ↥I => (i : Fin m)) (fun j : ↥J => (j : Fin n)) with hAm
  set f := (Matrix.toEuclideanLin A).toContinuousLinearMap with hf
  have sum_subtype_eq : ∀ {α : Type} [DecidableEq α] (s : Finset α) (g : α → ℝ),
      (∑ j : ↥s, g ↑j) = ∑ j ∈ s, g j := by
    intro α _ s g
    have hatt : s.attach = (Finset.univ : Finset ↥s) := by
      ext j
      simp
    rw [← hatt]
    exact Finset.sum_attach s g
  have hS0 : (0 : ℝ) ∈ S := by
    rw [hS]
    refine ⟨0, ⟨by simp, by simp⟩, ?_⟩
    simp [Matrix.mulVec]
  have hSbdd : BddAbove S := by
    rw [hS]
    refine ⟨Real.sqrt (∑ i ∈ I, (∑ j ∈ J, |W i j|) ^ 2), ?_⟩
    rintro a ⟨x, ⟨hx1, hx0⟩, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hxn : ∀ j ∈ J, |x j| ≤ 1 := by
      intro j hj
      have hxj : x j ^ 2 ≤ 1 := by
        have h := Finset.single_le_sum (s := J) (f := fun i => x i ^ 2)
          (fun i _ => sq_nonneg (x i)) hj
        linarith
      refine abs_le.mpr ⟨?_, ?_⟩
      · nlinarith [sq_nonneg (x j + 1)]
      · nlinarith [sq_nonneg (x j - 1)]
    have hcoord : |(W.mulVec x) i| ≤ ∑ j ∈ J, |W i j| := by
      have hW : (W.mulVec x) i = ∑ j ∈ J, W i j * x j := by
        rw [show (W.mulVec x) i = ∑ j, W i j * x j from rfl]
        exact (Finset.sum_subset (Finset.subset_univ J)
          (fun j _ hj => by rw [hx0 j hj, mul_zero])).symm
      rw [hW]
      refine le_trans (Finset.abs_sum_le_sum_abs (s := J) (f := fun j => W i j * x j)) ?_
      refine Finset.sum_le_sum (fun j hj => ?_)
      rw [abs_mul]
      calc |W i j| * |x j| ≤ |W i j| * 1 := mul_le_mul_of_nonneg_left (hxn j hj) (abs_nonneg _)
        _ = |W i j| := mul_one _
    calc (W.mulVec x) i ^ 2 = |(W.mulVec x) i| ^ 2 := (sq_abs _).symm
      _ = |(W.mulVec x) i| * |(W.mulVec x) i| := sq _
      _ ≤ (∑ j ∈ J, |W i j|) * (∑ j ∈ J, |W i j|) :=
          mul_self_le_mul_self (abs_nonneg _) hcoord
      _ = (∑ j ∈ J, |W i j|) ^ 2 := (sq _).symm
  have hcoordW : ∀ (x : Fin n → ℝ) (v : ↥J → ℝ), (∀ j, j ∉ J → x j = 0) →
      (∀ j : ↥J, v j = x ↑j) → ∀ i : ↥I, (A.mulVec v) i = (W.mulVec x) ↑i := by
    intro x v hx0 hv i
    have hW : (W.mulVec x) (i : Fin m) = ∑ j ∈ J, W (i : Fin m) j * x j := by
      rw [show (W.mulVec x) (i : Fin m) = ∑ j, W (i : Fin m) j * x j from rfl]
      exact (Finset.sum_subset (Finset.subset_univ J)
        (fun j _ hj => by rw [hx0 j hj, mul_zero])).symm
    have hAv : (A.mulVec v) i = ∑ j ∈ J, W (i : Fin m) j * x j := by
      rw [hAm]
      rw [show ((W.submatrix (fun i : ↥I => (i : Fin m)) (fun j : ↥J => (j : Fin n))).mulVec v) i
          = ∑ j : ↥J, W (i : Fin m) (j : Fin n) * v j from rfl]
      rw [← sum_subtype_eq J (fun j => W (i : Fin m) j * x j)]
      exact Finset.sum_congr rfl (fun j _ => by rw [hv j])
    rw [hW, hAv]
  have hnorm : ∀ v : EuclideanSpace ℝ ↥J,
      ‖f v‖ = Real.sqrt (∑ i : ↥I, ((A.mulVec v.ofLp) i) ^ 2) := by
    intro v
    have hv : f v = WithLp.toLp 2 (A.mulVec v.ofLp) := by
      rw [hf]
      exact Matrix.toEuclideanLin_apply A v
    rw [hv, EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by simp [Real.norm_eq_abs, sq_abs])
  have hval : ∀ (x : Fin n → ℝ) (v : EuclideanSpace ℝ ↥J),
      (∀ j, j ∉ J → x j = 0) → (∀ j : ↥J, v.ofLp j = x ↑j) →
      ‖f v‖ = Real.sqrt (∑ i ∈ I, ((W.mulVec x) i) ^ 2) := by
    intro x v hx0 hv
    rw [hnorm v]
    congr 1
    calc (∑ i : ↥I, ((A.mulVec v.ofLp) i) ^ 2)
        = ∑ i : ↥I, ((W.mulVec x) ↑i) ^ 2 :=
          Finset.sum_congr rfl (fun i _ => by rw [hcoordW x v.ofLp hx0 hv i])
      _ = ∑ i ∈ I, ((W.mulVec x) i) ^ 2 := sum_subtype_eq I (fun i => ((W.mulVec x) i) ^ 2)
  have hL := Real.isLUB_sSup (s := S) ⟨0, hS0⟩ hSbdd
  have hL1 : ∀ b ∈ S, b ≤ sSup S := hL.1
  have hL2 : ∀ a, (∀ b ∈ S, b ≤ a) → sSup S ≤ a := hL.2
  have hsup_nonneg : (0 : ℝ) ≤ sSup S := hL1 0 hS0
  have hdir1 : ‖f‖ ≤ sSup S := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (f := f) (C := sSup S) hsup_nonneg ?_
    intro y hy
    have hy1 : (∑ j : ↥J, y.ofLp j ^ 2) = 1 := by
      have h := EuclideanSpace.norm_sq_eq y
      rw [hy, one_pow] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    let x : Fin n → ℝ := fun j => if h : j ∈ J then y.ofLp ⟨j, h⟩ else 0
    have hxdef : x = fun j => if h : j ∈ J then y.ofLp ⟨j, h⟩ else 0 := rfl
    have hx0 : ∀ j, j ∉ J → x j = 0 := by
      intro j hj
      rw [hxdef]
      exact dif_neg hj
    have hxof : ∀ j : ↥J, y.ofLp j = x ↑j := by
      intro j
      show y.ofLp j = (if h : (j : Fin n) ∈ J then y.ofLp ⟨(j : Fin n), h⟩ else 0)
      rw [dif_pos j.2]
    have hx1 : (∑ j ∈ J, x j ^ 2) ≤ 1 := by
      have h1 : (∑ j ∈ J, x j ^ 2) = ∑ j : ↥J, x ↑j ^ 2 :=
        (sum_subtype_eq J (fun j => x j ^ 2)).symm
      rw [h1]
      have h2 : (∑ j : ↥J, x ↑j ^ 2) = ∑ j : ↥J, y.ofLp j ^ 2 :=
        Finset.sum_congr rfl (fun j _ => by rw [hxof j])
      rw [h2, hy1]
    have hmem : ‖f y‖ ∈ S := by
      rw [hS]
      exact ⟨x, ⟨hx1, hx0⟩, (hval x y hx0 hxof).symm⟩
    exact hL1 _ hmem
  have hdir2 : sSup S ≤ ‖f‖ := by
    refine hL2 ‖f‖ ?_
    intro a ha
    rw [hS] at ha
    obtain ⟨x, ⟨hx1, hx0⟩, hxa⟩ := ha
    let yv : EuclideanSpace ℝ ↥J := WithLp.toLp 2 (fun j : ↥J => x ↑j)
    have hyof : ∀ j : ↥J, yv.ofLp j = x ↑j := fun j => rfl
    have hnorm_yv : ‖yv‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : (∑ j : ↥J, ‖yv.ofLp j‖ ^ 2) = ∑ j ∈ J, x j ^ 2 := by
        rw [show (∑ j : ↥J, ‖yv.ofLp j‖ ^ 2) = ∑ j : ↥J, x ↑j ^ 2 from
          Finset.sum_congr rfl (fun j _ => by rw [hyof j, Real.norm_eq_abs, sq_abs])]
        exact sum_subtype_eq J (fun j => x j ^ 2)
      rw [hsum]
      calc Real.sqrt (∑ j ∈ J, x j ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx1
        _ = 1 := Real.sqrt_one
    have hle : ‖f yv‖ ≤ ‖f‖ := ContinuousLinearMap.unit_le_opNorm f yv hnorm_yv
    calc a = (fun x => Real.sqrt (∑ i ∈ I, ((W.mulVec x) i) ^ 2)) x := hxa.symm
      _ = ‖f yv‖ := (hval x yv hx0 hyof).symm
      _ ≤ ‖f‖ := hle
  exact le_antisymm hdir1 hdir2
  /- @proof-region region.target-node.session.8c2be6c8c9fe093f end -/

end Statlib.Imported

