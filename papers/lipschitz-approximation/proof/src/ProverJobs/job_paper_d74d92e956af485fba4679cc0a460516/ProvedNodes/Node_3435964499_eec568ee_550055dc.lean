import Lean
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Vocabulary
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Base

namespace PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet
open ReLUNet

open scoped BigOperators
namespace Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
namespace Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet

set_option autoImplicit false in
theorem statopia_math_node_3435964499_eec568ee : ∀ (c d1 d0 : ℕ) (A : Matrix (Fin d1) (Fin d0) ℝ) (M0 : ℝ) (hM0 : 0 ≤ M0)
    (I : Finset (Fin (c * d1))) (J : Finset (Fin (c * d0)))
    (h : ∀ p : Fin c,
      matOpNorm (A.submatrix
        (fun i : {i // i ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (p, k) ∈ I)} => i.1)
        (fun j : {j // j ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (p, k) ∈ J)} => j.1))
        ≤ M0),
      matOpNorm (Matrix.submatrix
        (fun (i : Fin (c * d1)) (j : Fin (c * d0)) =>
          if ((finProdFinEquiv (m := c) (n := d1)).symm i).1
              = ((finProdFinEquiv (m := c) (n := d0)).symm j).1
          then A ((finProdFinEquiv (m := c) (n := d1)).symm i).2
                 ((finProdFinEquiv (m := c) (n := d0)).symm j).2
          else 0)
        (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∈ J} => j.1)) ≤ M0 := by
  /- @proof-region region.target-node.session.6b49f69899cd5439 begin -/
  intro c d1 d0 A M0 hM0 I J h
  let B : Matrix (Fin (c * d1)) (Fin (c * d0)) ℝ := fun i j =>
    if ((finProdFinEquiv (m := c) (n := d1)).symm i).1 = ((finProdFinEquiv (m := c) (n := d0)).symm j).1
    then A ((finProdFinEquiv (m := c) (n := d1)).symm i).2 ((finProdFinEquiv (m := c) (n := d0)).symm j).2
    else 0
  let Bs : Matrix {i // i ∈ I} {j // j ∈ J} ℝ := B.submatrix (fun i => i.1) (fun j => j.1)
  change matOpNorm Bs ≤ M0
  rw [matOpNorm]
  have memI : ∀ (p : Fin c) (a : Fin d1),
      a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I) →
      finProdFinEquiv (m := c) (n := d1) (p, a) ∈ I := by
    intro p a ha
    rw [Finset.mem_filter] at ha
    exact ha.2
  have memI' : ∀ (p : Fin c) (a : Fin d1),
      finProdFinEquiv (m := c) (n := d1) (p, a) ∈ I →
      a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I) := by
    intro p a ha
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ha⟩
  have memJ : ∀ (p : Fin c) (b : Fin d0),
      b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J) →
      finProdFinEquiv (m := c) (n := d0) (p, b) ∈ J := by
    intro p b hb
    rw [Finset.mem_filter] at hb
    exact hb.2
  have memJ' : ∀ (p : Fin c) (b : Fin d0),
      finProdFinEquiv (m := c) (n := d0) (p, b) ∈ J →
      b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J) := by
    intro p b hb
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hb⟩
  let Ap : (p : Fin c) → Matrix
      {i // i ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)}
      {j // j ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)} ℝ :=
    fun p => A.submatrix (fun i => i.1) (fun j => j.1)
  have hA : ∀ p : Fin c, matOpNorm (Ap p) ≤ M0 := by
    intro p
    have key : (Finset.Subtype.fintype (Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)) :
        Fintype {j // j ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)}) =
        (Subtype.fintype fun j => j ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)) :=
      Subsingleton.elim _ _
    rw [key]
    exact h p
  let eIA : {i : Fin (c * d1) // i ∈ I} ≃
      {x : Fin c × Fin d1 //
        x.2 ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (x.1, k) ∈ I)} :=
    { toFun := fun i => ⟨(finProdFinEquiv (m := c) (n := d1)).symm i.1,
        memI' _ _ (by rw [Prod.mk.eta, Equiv.apply_symm_apply]; exact i.2)⟩
      invFun := fun x => ⟨finProdFinEquiv (m := c) (n := d1) (x.1.1, x.1.2), memI _ _ x.2⟩
      left_inv := by
        intro i
        apply Subtype.ext
        simp only [Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := by
        intro x
        apply Subtype.ext
        simp only [Prod.mk.eta, Equiv.symm_apply_apply] }
  let eIB : {x : Fin c × Fin d1 //
      x.2 ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (x.1, k) ∈ I)} ≃
      (Σ p : Fin c,
        {a : Fin d1 // a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)}) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun pa => ⟨(pa.1, pa.2.1), pa.2.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp only [Prod.mk.eta]
      right_inv := by
        rintro ⟨p, a, ha⟩
        rfl }
  let eI : {i : Fin (c * d1) // i ∈ I} ≃
      (Σ p : Fin c,
        {a : Fin d1 // a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)}) :=
    eIA.trans eIB
  let eJA : {j : Fin (c * d0) // j ∈ J} ≃
      {x : Fin c × Fin d0 //
        x.2 ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (x.1, k) ∈ J)} :=
    { toFun := fun j => ⟨(finProdFinEquiv (m := c) (n := d0)).symm j.1,
        memJ' _ _ (by rw [Prod.mk.eta, Equiv.apply_symm_apply]; exact j.2)⟩
      invFun := fun x => ⟨finProdFinEquiv (m := c) (n := d0) (x.1.1, x.1.2), memJ _ _ x.2⟩
      left_inv := by
        intro j
        apply Subtype.ext
        simp only [Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := by
        intro x
        apply Subtype.ext
        simp only [Prod.mk.eta, Equiv.symm_apply_apply] }
  let eJB : {x : Fin c × Fin d0 //
      x.2 ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (x.1, k) ∈ J)} ≃
      (Σ p : Fin c,
        {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)}) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun pa => ⟨(pa.1, pa.2.1), pa.2.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp only [Prod.mk.eta]
      right_inv := by
        rintro ⟨p, b, hb⟩
        rfl }
  let eJ : {j : Fin (c * d0) // j ∈ J} ≃
      (Σ p : Fin c,
        {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)}) :=
    eJA.trans eJB
  have splitI : ∀ (φ : {i // i ∈ I} → ℝ),
      (∑ i : {i // i ∈ I}, φ i)
        = ∑ p : Fin c,
          ∑ a : {a : Fin d1 // a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)},
            φ ⟨finProdFinEquiv (m := c) (n := d1) (p, a.1), memI p a.1 a.2⟩ := by
    intro φ
    have h1 : (∑ i : {i // i ∈ I}, φ i)
        = ∑ x : {x : Fin c × Fin d1 //
            x.2 ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (x.1, k) ∈ I)},
          φ ⟨finProdFinEquiv (m := c) (n := d1) (x.1.1, x.1.2), memI x.1.1 x.1.2 x.2⟩ :=
      Fintype.sum_equiv eIA φ
        (fun x : {x : Fin c × Fin d1 //
            x.2 ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (x.1, k) ∈ I)} =>
          φ ⟨finProdFinEquiv (m := c) (n := d1) (x.1.1, x.1.2), memI x.1.1 x.1.2 x.2⟩)
        (fun i => by
          refine congrArg φ ?_
          apply Subtype.ext
          show ↑i = finProdFinEquiv (m := c) (n := d1) (((finProdFinEquiv (m := c) (n := d1)).symm ↑i).1, ((finProdFinEquiv (m := c) (n := d1)).symm ↑i).2)
          simp only [Prod.mk.eta, Equiv.apply_symm_apply])
    have h2 : (∑ x : {x : Fin c × Fin d1 //
            x.2 ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (x.1, k) ∈ I)},
          φ ⟨finProdFinEquiv (m := c) (n := d1) (x.1.1, x.1.2), memI x.1.1 x.1.2 x.2⟩)
        = ∑ pa : (Σ p : Fin c,
            {a : Fin d1 // a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)}),
          φ ⟨finProdFinEquiv (m := c) (n := d1) (pa.1, pa.2.1), memI pa.1 pa.2.1 pa.2.2⟩ :=
      Fintype.sum_equiv eIB
        (fun x : {x : Fin c × Fin d1 //
            x.2 ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (x.1, k) ∈ I)} =>
          φ ⟨finProdFinEquiv (m := c) (n := d1) (x.1.1, x.1.2), memI x.1.1 x.1.2 x.2⟩)
        (fun pa : (Σ p : Fin c,
            {a : Fin d1 // a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)}) =>
          φ ⟨finProdFinEquiv (m := c) (n := d1) (pa.1, pa.2.1), memI pa.1 pa.2.1 pa.2.2⟩)
        (fun x => rfl)
    have h3 : (∑ pa : (Σ p : Fin c,
            {a : Fin d1 // a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)}),
          φ ⟨finProdFinEquiv (m := c) (n := d1) (pa.1, pa.2.1), memI pa.1 pa.2.1 pa.2.2⟩)
        = ∑ p : Fin c,
          ∑ a : {a : Fin d1 // a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)},
            φ ⟨finProdFinEquiv (m := c) (n := d1) (p, a.1), memI p a.1 a.2⟩ :=
      Fintype.sum_sigma (α := fun p : Fin c =>
        {a : Fin d1 // a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)})
        (fun pa => φ ⟨finProdFinEquiv (m := c) (n := d1) (pa.1, pa.2.1), memI pa.1 pa.2.1 pa.2.2⟩)
    exact h1.trans (h2.trans h3)
  have splitJ : ∀ (φ : {j // j ∈ J} → ℝ),
      (∑ j : {j // j ∈ J}, φ j)
        = ∑ p : Fin c,
          ∑ b : {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)},
            φ ⟨finProdFinEquiv (m := c) (n := d0) (p, b.1), memJ p b.1 b.2⟩ := by
    intro φ
    have h1 : (∑ j : {j // j ∈ J}, φ j)
        = ∑ x : {x : Fin c × Fin d0 //
            x.2 ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (x.1, k) ∈ J)},
          φ ⟨finProdFinEquiv (m := c) (n := d0) (x.1.1, x.1.2), memJ x.1.1 x.1.2 x.2⟩ :=
      Fintype.sum_equiv eJA φ
        (fun x : {x : Fin c × Fin d0 //
            x.2 ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (x.1, k) ∈ J)} =>
          φ ⟨finProdFinEquiv (m := c) (n := d0) (x.1.1, x.1.2), memJ x.1.1 x.1.2 x.2⟩)
        (fun j => by
          refine congrArg φ ?_
          apply Subtype.ext
          show (↑j : Fin (c * d0)) = finProdFinEquiv (m := c) (n := d0) ((finProdFinEquiv (m := c) (n := d0)).symm ↑j)
          rw [Equiv.apply_symm_apply])
    have h2 : (∑ x : {x : Fin c × Fin d0 //
            x.2 ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (x.1, k) ∈ J)},
          φ ⟨finProdFinEquiv (m := c) (n := d0) (x.1.1, x.1.2), memJ x.1.1 x.1.2 x.2⟩)
        = ∑ pa : (Σ p : Fin c,
            {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)}),
          φ ⟨finProdFinEquiv (m := c) (n := d0) (pa.1, pa.2.1), memJ pa.1 pa.2.1 pa.2.2⟩ :=
      Fintype.sum_equiv eJB
        (fun x : {x : Fin c × Fin d0 //
            x.2 ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (x.1, k) ∈ J)} =>
          φ ⟨finProdFinEquiv (m := c) (n := d0) (x.1.1, x.1.2), memJ x.1.1 x.1.2 x.2⟩)
        (fun pa : (Σ p : Fin c,
            {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)}) =>
          φ ⟨finProdFinEquiv (m := c) (n := d0) (pa.1, pa.2.1), memJ pa.1 pa.2.1 pa.2.2⟩)
        (fun x => rfl)
    have h3 : (∑ pa : (Σ p : Fin c,
            {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)}),
          φ ⟨finProdFinEquiv (m := c) (n := d0) (pa.1, pa.2.1), memJ pa.1 pa.2.1 pa.2.2⟩)
        = ∑ p : Fin c,
          ∑ b : {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)},
            φ ⟨finProdFinEquiv (m := c) (n := d0) (p, b.1), memJ p b.1 b.2⟩ :=
      Fintype.sum_sigma (α := fun p : Fin c =>
        {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)})
        (fun pa => φ ⟨finProdFinEquiv (m := c) (n := d0) (pa.1, pa.2.1), memJ pa.1 pa.2.1 pa.2.2⟩)
    exact h1.trans (h2.trans h3)
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 (fun x => ?_)
  have hmain : ∀ (y : {j // j ∈ J} → ℝ),
      ∑ i : {i // i ∈ I}, ((Bs.mulVec y) i) ^ 2 ≤ M0 ^ 2 * ∑ j : {j // j ∈ J}, (y j) ^ 2 := by
    intro y
    let yp : (p : Fin c) →
        {k // k ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)} → ℝ :=
      fun p k => y ⟨finProdFinEquiv (m := c) (n := d0) (p, k.1), memJ p k.1 k.2⟩
    have hentry : ∀ (p : Fin c)
        (a : {a : Fin d1 // a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)})
        (h : finProdFinEquiv (m := c) (n := d1) (p, a.1) ∈ I),
        (Bs.mulVec y) ⟨finProdFinEquiv (m := c) (n := d1) (p, a.1), h⟩ = ((Ap p).mulVec (yp p)) a := by
      rintro p ⟨a, ha⟩ hh
      have hrow : (Bs.mulVec y) ⟨finProdFinEquiv (m := c) (n := d1) (p, a), hh⟩
          = ∑ j : {j // j ∈ J}, B (finProdFinEquiv (m := c) (n := d1) (p, a)) j.1 * y j := rfl
      rw [hrow]
      rw [splitJ (fun j => B (finProdFinEquiv (m := c) (n := d1) (p, a)) j.1 * y j)]
      have hstep : ∀ (q : Fin c)
          (b : {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (q, k) ∈ J)}),
          B (finProdFinEquiv (m := c) (n := d1) (p, a)) (eJ.symm ⟨q, b⟩).1 * y (eJ.symm ⟨q, b⟩)
            = if p = q then A a b.1 * yp q b else 0 := by
        rintro q ⟨b, hb⟩
        have h1 : (eJ.symm ⟨q, ⟨b, hb⟩⟩).1 = finProdFinEquiv (m := c) (n := d0) (q, b) := rfl
        have h2 : y (eJ.symm ⟨q, ⟨b, hb⟩⟩)
            = y ⟨finProdFinEquiv (m := c) (n := d0) (q, b), memJ q b hb⟩ := rfl
        rw [h1, h2]
        have h3 : B (finProdFinEquiv (m := c) (n := d1) (p, a)) (finProdFinEquiv (m := c) (n := d0) (q, b))
            = if p = q then A a b else 0 := by
          have k1 : (finProdFinEquiv (m := c) (n := d1)).symm (finProdFinEquiv (m := c) (n := d1) (p, a)) = (p, a) :=
            Equiv.symm_apply_apply _ _
          have k2 : (finProdFinEquiv (m := c) (n := d0)).symm (finProdFinEquiv (m := c) (n := d0) (q, b)) = (q, b) :=
            Equiv.symm_apply_apply _ _
          show (if ((finProdFinEquiv (m := c) (n := d1)).symm (finProdFinEquiv (m := c) (n := d1) (p, a))).1
                  = ((finProdFinEquiv (m := c) (n := d0)).symm (finProdFinEquiv (m := c) (n := d0) (q, b))).1
                then A ((finProdFinEquiv (m := c) (n := d1)).symm (finProdFinEquiv (m := c) (n := d1) (p, a))).2
                       ((finProdFinEquiv (m := c) (n := d0)).symm (finProdFinEquiv (m := c) (n := d0) (q, b))).2
                else 0) = if p = q then A a b else 0
          rw [k1, k2]
        rw [h3]
        by_cases hq : p = q
        · simp [hq, yp]
        · simp [hq]
      have hpull : ∀ q : Fin c,
          (∑ b : {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (q, k) ∈ J)},
              (if p = q then A a b.1 * yp q b else 0))
            = if p = q then (∑ b : {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (q, k) ∈ J)},
                A a b.1 * yp q b) else 0 := by
        intro q
        by_cases hq : p = q <;> simp [hq]
      have hsingle : (∑ q : Fin c, (if p = q then (∑ b : {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (q, k) ∈ J)},
                A a b.1 * yp q b) else 0))
          = ∑ b : {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)},
              A a b.1 * yp p b := by
        simp
      have hsum : (∑ q : Fin c,
            ∑ b : {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (q, k) ∈ J)},
              B (finProdFinEquiv (m := c) (n := d1) (p, a)) (eJ.symm ⟨q, b⟩).1 * y (eJ.symm ⟨q, b⟩))
          = ∑ q : Fin c,
            ∑ b : {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (q, k) ∈ J)},
              (if p = q then A a b.1 * yp q b else 0) :=
        Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun b _ => hstep q b))
      have hmid : (∑ q : Fin c,
            ∑ b : {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (q, k) ∈ J)},
              (if p = q then A a b.1 * yp q b else 0))
          = ∑ q : Fin c, (if p = q then (∑ b : {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (q, k) ∈ J)},
                A a b.1 * yp q b) else 0) :=
        Finset.sum_congr rfl (fun q _ => hpull q)
      refine hsum.trans ?_
      rw [show ((Ap p).mulVec (yp p)) ⟨a, ha⟩
          = ∑ b : {b : Fin d0 // b ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)},
              A a b.1 * yp p b from rfl]
      exact hmid.trans hsingle
    have hsplit : ∑ i : {i // i ∈ I}, ((Bs.mulVec y) i) ^ 2
        = ∑ p : Fin c,
          ∑ a : {a : Fin d1 // a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)},
            (((Ap p).mulVec (yp p)) a) ^ 2 := by
      rw [splitI (fun i => ((Bs.mulVec y) i) ^ 2)]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun a _ => ?_))
      exact congrArg (fun r => r ^ 2) (hentry p a (memI p a.1 a.2))
    have hblock : ∀ p : Fin c,
        ∑ a : {a : Fin d1 // a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)},
            (((Ap p).mulVec (yp p)) a) ^ 2
          ≤ M0 ^ 2 * ∑ k : {k : Fin d0 // k ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)},
              ((yp p) k) ^ 2 := by
      intro p
      have hnorm : ‖(Matrix.toEuclideanLin (Ap p)) (WithLp.toLp 2 (yp p))‖ ^ 2
          = ∑ a : {a : Fin d1 // a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)},
              (((Ap p).mulVec (yp p)) a) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp
      have hnorm2 : ‖WithLp.toLp 2 (yp p)‖ ^ 2
          = ∑ k : {k : Fin d0 // k ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)},
              ((yp p) k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp
      have hle : ‖(Matrix.toEuclideanLin (Ap p)) (WithLp.toLp 2 (yp p))‖
          ≤ M0 * ‖WithLp.toLp 2 (yp p)‖ := by
        have h1 := ContinuousLinearMap.le_opNorm
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Ap p))) (WithLp.toLp 2 (yp p))
        exact h1.trans (mul_le_mul_of_nonneg_right (hA p) (norm_nonneg _))
      have h2 : ‖(Matrix.toEuclideanLin (Ap p)) (WithLp.toLp 2 (yp p))‖ ^ 2
          ≤ (M0 * ‖WithLp.toLp 2 (yp p)‖) ^ 2 := by
        have h0 : (0 : ℝ) ≤ ‖(Matrix.toEuclideanLin (Ap p)) (WithLp.toLp 2 (yp p))‖ := norm_nonneg _
        have h0' : (0 : ℝ) ≤ M0 * ‖WithLp.toLp 2 (yp p)‖ := mul_nonneg hM0 (norm_nonneg _)
        nlinarith [hle, h0, h0', mul_nonneg h0 h0']
      rw [← hnorm, ← hnorm2]
      simpa [mul_pow] using h2
    have hcol : ∑ p : Fin c,
          ∑ k : {k : Fin d0 // k ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)},
            ((yp p) k) ^ 2
        = ∑ j : {j // j ∈ J}, (y j) ^ 2 := by
      rw [splitJ (fun j => (y j) ^ 2)]
    calc ∑ i : {i // i ∈ I}, ((Bs.mulVec y) i) ^ 2
        = ∑ p : Fin c,
          ∑ a : {a : Fin d1 // a ∈ Finset.univ.filter (fun k : Fin d1 => finProdFinEquiv (m := c) (n := d1) (p, k) ∈ I)},
            (((Ap p).mulVec (yp p)) a) ^ 2 := hsplit
      _ ≤ ∑ p : Fin c, M0 ^ 2 *
          ∑ k : {k : Fin d0 // k ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)},
            ((yp p) k) ^ 2 := Finset.sum_le_sum (fun p _ => hblock p)
      _ = M0 ^ 2 * ∑ p : Fin c,
          ∑ k : {k : Fin d0 // k ∈ Finset.univ.filter (fun k : Fin d0 => finProdFinEquiv (m := c) (n := d0) (p, k) ∈ J)},
            ((yp p) k) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = M0 ^ 2 * ∑ j : {j // j ∈ J}, (y j) ^ 2 := by rw [hcol]
  have hL : ‖(Matrix.toEuclideanLin Bs) x‖ ^ 2
      = ∑ i : {i // i ∈ I}, ((Bs.mulVec x.ofLp) i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hR : ‖x‖ ^ 2 = ∑ j : {j // j ∈ J}, (x.ofLp j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have h2 : ‖(Matrix.toEuclideanLin Bs) x‖ ^ 2 ≤ (M0 * ‖x‖) ^ 2 := by
    rw [hL, mul_pow, hR]
    exact hmain x.ofLp
  calc ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Bs)) x‖
      = ‖(Matrix.toEuclideanLin Bs) x‖ := rfl
    _ = Real.sqrt (‖(Matrix.toEuclideanLin Bs) x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((M0 * ‖x‖) ^ 2) := Real.sqrt_le_sqrt h2
    _ = M0 * ‖x‖ := Real.sqrt_sq (mul_nonneg hM0 (norm_nonneg x))

  /- @proof-region region.target-node.session.6b49f69899cd5439 end -/

end Imported
end Statlib

