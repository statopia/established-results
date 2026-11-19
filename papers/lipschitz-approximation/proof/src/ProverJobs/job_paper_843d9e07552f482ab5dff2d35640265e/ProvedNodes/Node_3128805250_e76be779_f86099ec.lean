import Lean
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.Vocabulary
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.Base
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ProvedNodes.Node_1111840291_a70f31f2_67ff2ae0
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ProvedNodes.Node_219354168_3ab6ea96_dbadd678
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ProvedNodes.Node_2209811966_b8a0d1f5_c89429e9
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ProvedNodes.Node_3213321852_18b94f0d_f18fbe77
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ProvedNodes.Node_3701650223_92a711f9_7cb9638a
import ProverJobs.job_paper_843d9e07552f482ab5dff2d35640265e.ProvedNodes.Node_3935696611_e0840b5e_6f2ff8a0

namespace PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e


open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e.Statlib.Imported.FNN

open scoped BigOperators
open Finset
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
attribute [local instance] Classical.propDecidable

set_option autoImplicit false in
theorem statopia_math_node_3128805250_e76be779 : ∀ (d : ℕ) (hd : 2 ≤ d) (c t h : ℝ)
    (M β : Idx d → ℝ),
    let Ms : ℝ := MStar c M
    let V : Matrix (Fin (2 * d + 2)) (Fin (d + 1)) ℝ := fun i j =>
      if i.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
      else if i.1 = 1 then (if j.1 = 1 then (1 : ℝ) else 0)
      else if i.1 ≤ d then (if j.1 = i.1 then (1 : ℝ) else 0)
      else if i.1 = d + 1 then (if j.1 = 1 then Ms else 0)
      else if i.1 = d + 2 then (if j.1 = 1 then -Ms else 0)
      else (if j.1 = i.1 - (d + 1) then -Ms else 0)
    let bV : Fin (2 * d + 2) → ℝ := fun i =>
      if i.1 = d + 1 then -Ms * t
      else if i.1 = d + 2 then Ms * t
      else if hlate : d + 2 < i.1 then
        (by
          have hlt : i.1 - (d + 1) < d + 1 := by omega
          have hge : 2 ≤ i.1 - (d + 1) := by omega
          exact Ms * β ⟨⟨i.1 - (d + 1), hlt⟩, hge⟩)
      else 0
    let A : Matrix (Fin (d + 2)) (Fin (2 * d + 2)) ℝ := fun r j =>
      if r.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
      else if r.1 = 1 then
        ((if j.1 = d + 1 then -(c / Ms) else 0) + (if j.1 = d + 2 then -(c / Ms) else 0)
          + ∑ k : Idx d, (if j.1 = d + 1 + k.1.1 then -(M k / Ms) else 0))
      else if r.1 = 2 then (if j.1 = 1 then (1 : ℝ) else 0)
      else (if j.1 = r.1 - 1 then (1 : ℝ) else 0)
    let dM : Fin (d + 2) → ℝ := fun r => if r.1 = 1 then c * h / 2 else 0
    let sq2 : ℝ := Real.sqrt 2
    let P : Matrix (Fin (d + 4)) (Fin (d + 2)) ℝ := fun r j =>
      if r.1 = 0 then ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then 1 / sq2 else 0))
      else if r.1 = 1 then -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then 1 / sq2 else 0))
      else if r.1 = 2 then ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
      else if r.1 = 3 then -((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0))
      else (if j.1 = r.1 - 2 then (1 : ℝ) else 0)
    let W2 : Matrix (Fin (d + 1)) (Fin (d + 4)) ℝ := fun i j =>
      if i.1 = 0 then
        ((if j.1 = 0 then 1 / sq2 else 0) + (if j.1 = 1 then -(1 / sq2) else 0)
          + (if j.1 = 2 then 1 / sq2 else 0) + (if j.1 = 3 then 1 / sq2 else 0))
      else (if j.1 = i.1 + 3 then (1 : ℝ) else 0)
    let p : ℕ → ℕ := fun m =>
      if m = 0 then d + 1 else if m = 1 then 2 * d + 2 else if m = 2 then d + 4 else d + 1
    let net : FNN 2 p :=
      { W := fun m => match m with
          | ⟨0, _⟩ => V
          | ⟨1, _⟩ => P * A
          | ⟨2, _⟩ => W2
        b := fun m => match m with
          | ⟨0, _⟩ => bV
          | ⟨1, _⟩ => P.mulVec dM
          | ⟨2, _⟩ => fun _ => (0 : ℝ) }
    net.ssnProd ≤ Real.sqrt (1 + (MStar c M) ^ 2) := by
  /- @proof-region region.target-node.session.f2530b027e087d65 begin -/
  intro d hd c t h M β Ms V bV A dM sq2 P W2 p net
  have hprod : net.ssnProd = net.splitNorm 0 * net.splitNorm 1 * net.splitNorm 2 := by
    have e : net.ssnProd = ∏ m : Fin 3, net.splitNorm m := rfl
    rw [e, Fin.prod_univ_three]
  have hnormE : ∀ {k : Type} [Fintype k] (x : EuclideanSpace ℝ k),
      ‖x‖ = Real.sqrt (∑ i, (x.ofLp i) ^ 2) := by
    intro k _ x
    rw [EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have key : ∀ {m n n' : Type} [Fintype m] [Fintype n] [Fintype n'] [DecidableEq n]
      [DecidableEq n'] (B : Matrix m n ℝ) (e : n' ≃ n),
      opNormMat (B.submatrix id (e : n' → n)) ≤ opNormMat B := by
    intro m n n' _ _ _ _ _ B e
    have hmv : ∀ x : n' → ℝ,
        (B.submatrix id (e : n' → n)).mulVec x = B.mulVec (fun j => x (e.symm j)) := by
      intro x
      funext i
      show (∑ j : n', B i (e j) * x j) = ∑ j : n, B i j * x (e.symm j)
      rw [← Equiv.sum_comp e (fun j => B i j * x (e.symm j))]
      simp
    have hsum : ∀ x : n' → ℝ, ∑ j : n, (x (e.symm j)) ^ 2 = ∑ j : n', (x j) ^ 2 := by
      intro x
      rw [← Equiv.sum_comp e (fun j => (x (e.symm j)) ^ 2)]
      simp
    have hnn : ∀ {k : Type} [Fintype k] (w : k → ℝ),
        ‖(WithLp.toLp 2 w : EuclideanSpace ℝ k)‖ = Real.sqrt (∑ i, (w i) ^ 2) := by
      intro k _ w
      rw [hnormE]
    simp only [opNormMat]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have hv : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B.submatrix id (e : n' → n)))) v
        = WithLp.toLp 2 ((B.submatrix id (e : n' → n)).mulVec v.ofLp) :=
      Matrix.toEuclideanLin_apply _ v
    rw [hv, hmv v.ofLp]
    have hB : ‖(WithLp.toLp 2 (B.mulVec (fun j => v.ofLp (e.symm j))) : EuclideanSpace ℝ m)‖
        = ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B))
            (WithLp.toLp 2 (fun j : n => v.ofLp (e.symm j)))‖ := by
      change ‖(WithLp.toLp 2 (B.mulVec (fun j => v.ofLp (e.symm j))) : EuclideanSpace ℝ m)‖
        = ‖(Matrix.toEuclideanLin B) (WithLp.toLp 2 (fun j : n => v.ofLp (e.symm j)))‖
      rw [Matrix.toEuclideanLin_apply]
    rw [hB]
    have hw : ‖(WithLp.toLp 2 (fun j : n => v.ofLp (e.symm j)) : EuclideanSpace ℝ n)‖ = ‖v‖ := by
      rw [hnn, hnormE, hsum v.ofLp]
    calc ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B))
            (WithLp.toLp 2 (fun j : n => v.ofLp (e.symm j)))‖
        ≤ ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B))‖ *
            ‖(WithLp.toLp 2 (fun j : n => v.ofLp (e.symm j)) : EuclideanSpace ℝ n)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B))‖ * ‖v‖ := by rw [hw]
  have h0 : net.splitNorm 0 ≤ Real.sqrt (1 + Ms ^ 2) := by
    rw [splitNorm]
    refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro r ⟨I, J, hI, hJ, rfl⟩
    have hrow : net.rowFam (0 : Fin (2 + 1))
        = {K : Finset (Fin (2 * d + 2)) | net.RowAdm (0 : Fin (2 + 1)) K} := by
      rw [rowFam]
      exact dif_neg (by decide)
    have hIadm : net.RowAdm (0 : Fin (2 + 1)) I := by
      rw [hrow] at hI
      simpa using hI
    have hJuniv : J = Finset.univ := by
      have hcol : net.colFam (0 : Fin (2 + 1)) = {Finset.univ} := rfl
      rw [hcol] at hJ
      simpa using hJ
    subst hJuniv
    have hW0 : net.W (0 : Fin (2 + 1)) = V := rfl
    have hb0 : net.b (0 : Fin (2 + 1)) = bV := rfl
    have hHyp : (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        ((V i, bV i) : (Fin (d + 1) → ℝ) × ℝ) ≠ -(V j, bV j)) := by
      simpa only [RowAdm, hW0, hb0] using hIadm
    have hdep := statopia_math_node_2209811966_b8a0d1f5 d hd c t β M I hHyp
    let e : {j : Fin (d + 1) // j ∈ (Finset.univ : Finset (Fin (d + 1)))} ≃ Fin (d + 1) :=
      { toFun := fun j => j.1
        invFun := fun j => ⟨j, Finset.mem_univ j⟩
        left_inv := fun j => rfl
        right_inv := fun j => rfl }
    have hk := key (m := {i : Fin (2 * d + 2) // i ∈ I}) (n := Fin (d + 1))
      (n' := {j : Fin (d + 1) // j ∈ (Finset.univ : Finset (Fin (d + 1)))})
      (V.submatrix (fun i : {i // i ∈ I} => i.1) (fun j => j)) e
    have hk' : opNormMat (V.submatrix (fun i : {i // i ∈ I} => i.1)
          (fun j : {j : Fin (d + 1) // j ∈ (Finset.univ : Finset (Fin (d + 1)))} => j.1))
        ≤ opNormMat (V.submatrix (fun i : {i // i ∈ I} => i.1) (fun j => j)) := hk
    rw [hW0]
    exact le_trans hk' hdep
  have hW1 : net.W (1 : Fin (2 + 1)) = P * A := rfl
  have hW2 : net.W (2 : Fin (2 + 1)) = W2 := rfl
  have hb1 : net.b (1 : Fin (2 + 1)) = P.mulVec dM := rfl
  have hrowFam1 : net.rowFam (1 : Fin (2 + 1))
      = {K : Finset (Fin (d + 4)) | net.RowAdm (1 : Fin (2 + 1)) K} := by
    rw [rowFam]
    exact dif_neg (by decide)
  have hrowFam2 : net.rowFam (2 : Fin (2 + 1)) = {Finset.univ} := by
    rw [rowFam]
    exact dif_pos (by decide)
  have hcolFam1 : net.colFam (1 : Fin (2 + 1))
      = {K : Finset (Fin (2 * d + 2)) | net.RowAdm (0 : Fin (2 + 1)) K} := rfl
  have hcolFam2 : net.colFam (2 : Fin (2 + 1))
      = {K : Finset (Fin (d + 4)) | net.RowAdm (1 : Fin (2 + 1)) K} := rfl
  have opNorm_mul_le : ∀ {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
      [DecidableEq b] [DecidableEq c] (M : Matrix a b ℝ) (N : Matrix b c ℝ),
      opNormMat (M * N) ≤ opNormMat M * opNormMat N := by
    intro a b c _ _ _ _ _ M N
    have hcomp : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (M * N)))
        = (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)).comp
            (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin N)) := by
      refine ContinuousLinearMap.ext fun x => ?_
      show (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (M * N))) x
        = (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M))
            ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin N)) x)
      have h1 : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (M * N))) x
          = WithLp.toLp 2 ((M * N).mulVec x.ofLp) := Matrix.toEuclideanLin_apply _ x
      have h2 : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin N)) x
          = WithLp.toLp 2 (N.mulVec x.ofLp) := Matrix.toEuclideanLin_apply _ x
      have h3 : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M))
            (WithLp.toLp 2 (N.mulVec x.ofLp))
          = WithLp.toLp 2 (M.mulVec (N.mulVec x.ofLp)) := Matrix.toEuclideanLin_apply _ _
      rw [h1, h2, h3, Matrix.mulVec_mulVec]
    show ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (M * N)))‖
      ≤ ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M))‖ *
        ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin N))‖
    rw [hcomp]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have hPAsub : ∀ (I : Finset (Fin (d + 4))) (J : Finset (Fin (2 * d + 2))),
      (P * A).submatrix (fun i : {i // i ∈ I} => i.1) (fun j : {j // j ∈ J} => j.1)
        = (P.submatrix (fun i : {i // i ∈ I} => i.1) id)
          * (A.submatrix id (fun j : {j // j ∈ J} => j.1)) := by
    intro I J
    exact Matrix.submatrix_mul P A _ id _ Function.bijective_id
  have hadm1 : ∀ K : Finset (Fin (d + 4)), net.RowAdm (1 : Fin (2 + 1)) K →
      (∀ i ∈ K, ∀ j ∈ K, i ≠ j →
        (((P * A) i, (P.mulVec dM) i) : (Fin (2 * d + 2) → ℝ) × ℝ)
          ≠ -((P * A) j, (P.mulVec dM) j)) := by
    intro K hK
    simpa only [RowAdm, hW1, hb1] using hK
  have hsingle_sum : ∀ {α : Type} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ),
      (∑ j : α, (if j = a then f j else 0)) = f a := by
    intro α _ _ a f
    have hins : (Finset.univ : Finset α) = insert a (Finset.univ.erase a) :=
      (Finset.insert_erase (Finset.mem_univ a)).symm
    rw [hins, Finset.sum_insert (fun h => (Finset.mem_erase.1 h).1 rfl)]
    have hz : (∑ x ∈ Finset.univ.erase a, (if x = a then f x else 0)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro x hx
      exact if_neg (Finset.mem_erase.1 hx).1
    rw [if_pos rfl, hz, add_zero]
  have hidxpick : ∀ (c : ℕ) (f : Idx d → ℝ),
      (∑ k : Idx d, (if (k.1.1 : ℕ) = c then f k else 0))
        = if h : 2 ≤ c ∧ c < d + 1 then f ⟨⟨c, h.2⟩, h.1⟩ else 0 := by
    intro c f
    by_cases hc : 2 ≤ c ∧ c < d + 1
    · rw [dif_pos hc]
      have hpt : ∀ k : Idx d, (if (k.1.1 : ℕ) = c then f k else 0)
          = (if k = ⟨⟨c, hc.2⟩, hc.1⟩ then f k else 0) := by
        intro k
        by_cases hk : k = ⟨⟨c, hc.2⟩, hc.1⟩
        · have hv : (k.1.1 : ℕ) = c := by rw [hk]
          rw [if_pos hk, if_pos hv]
        · have hne : (k.1.1 : ℕ) ≠ c := by
            intro hh
            exact hk (Subtype.ext (Fin.ext hh))
          rw [if_neg hne, if_neg hk]
      simp only [hpt]
      exact hsingle_sum ⟨⟨c, hc.2⟩, hc.1⟩ f
    · rw [dif_neg hc]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : (k.1.1 : ℕ) ≠ c := by
        intro hh
        exact hc ⟨by rw [← hh]; exact k.2, by rw [← hh]; exact k.1.2⟩
      rw [if_neg hne]
  have hAhinge : ∀ (j : Fin (2 * d + 2)),
      (∑ k : Idx d, (if (j.1 : ℕ) = d + 1 + k.1.1 then -(M k / Ms) else 0))
        = ∑ k : Idx d,
            (if (k.1.1 : ℕ) = j.1 - (d + 1) then -(M k / Ms) else 0) := by
    intro j
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : (j.1 : ℕ) = d + 1 + k.1.1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]


  have hPAsub_le : ∀ (I : Finset (Fin (d + 4))) (J : Finset (Fin (2 * d + 2))),
      opNormMat ((P * A).submatrix (fun i : {i // i ∈ I} => i.1)
          (fun j : {j // j ∈ J} => j.1))
        ≤ opNormMat (P.submatrix (fun i : {i // i ∈ I} => i.1) id)
          * opNormMat (A.submatrix id (fun j : {j // j ∈ J} => j.1)) := by
    intro I J
    rw [hPAsub I J]
    exact opNorm_mul_le _ _

  have hAval0 : ∀ (r : Fin (d + 2)), r.1 = 0 →
      ∀ j : Fin (2 * d + 2), A r j = (if (j.1 : ℕ) = 0 then (1 : ℝ) else 0) := by
    intro r hr j
    simp only [A, if_pos hr]
  have hAval2 : ∀ (r : Fin (d + 2)), r.1 = 2 →
      ∀ j : Fin (2 * d + 2), A r j = (if (j.1 : ℕ) = 1 then (1 : ℝ) else 0) := by
    intro r hr j
    have h0 : r.1 ≠ 0 := by omega
    have h1 : r.1 ≠ 1 := by omega
    simp only [A, if_neg h0, if_neg h1, if_pos hr]
  have hAvalge : ∀ (r : Fin (d + 2)), 3 ≤ r.1 →
      ∀ j : Fin (2 * d + 2), A r j = (if (j.1 : ℕ) = r.1 - 1 then (1 : ℝ) else 0) := by
    intro r hr j
    have h0 : r.1 ≠ 0 := by omega
    have h1 : r.1 ≠ 1 := by omega
    have h2 : r.1 ≠ 2 := by omega
    simp only [A, if_neg h0, if_neg h1, if_neg h2]
  have h1red : ∀ (I : Finset (Fin (d + 4))) (J : Finset (Fin (2 * d + 2))),
      opNormMat (P.submatrix (fun i : {i // i ∈ I} => i.1) id) ≤ 1 →
      opNormMat (A.submatrix id (fun j : {j // j ∈ J} => j.1)) ≤ 1 →
      opNormMat ((P * A).submatrix (fun i : {i // i ∈ I} => i.1)
        (fun j : {j // j ∈ J} => j.1)) ≤ 1 := by
    intro I J hP hA
    refine le_trans (hPAsub_le I J) ?_
    have hAn : (0 : ℝ) ≤ opNormMat (A.submatrix id (fun j : {j // j ∈ J} => j.1)) := by
      simp only [opNormMat]
      exact norm_nonneg _
    refine le_trans (mul_le_mul hP hA hAn zero_le_one) ?_
    norm_num
  have hPv0 : ((0 : Fin (d + 4)) : ℕ) = 0 := by
    show (0 : ℕ) % (d + 4) = 0
    rw [Nat.mod_eq_of_lt (by omega)]
  have hPv1 : ((1 : Fin (d + 4)) : ℕ) = 1 := by
    show (1 : ℕ) % (d + 4) = 1
    rw [Nat.mod_eq_of_lt (by omega)]
  have hPv2 : ((2 : Fin (d + 4)) : ℕ) = 2 := by
    show (2 : ℕ) % (d + 4) = 2
    rw [Nat.mod_eq_of_lt (by omega)]
  have hPv3 : ((3 : Fin (d + 4)) : ℕ) = 3 := by
    show (3 : ℕ) % (d + 4) = 3
    rw [Nat.mod_eq_of_lt (by omega)]


  have hPbound : ∀ (I : Finset (Fin (d + 4))), net.RowAdm (1 : Fin (2 + 1)) I →
      opNormMat (P.submatrix (fun i : {i // i ∈ I} => i.1) id) ≤ 1 := by
    intro I hIadm
    exact statopia_math_node_1111840291_a70f31f2 d hd c h M I (hadm1 I hIadm)

  have hbpt : ∀ i : Fin (2 * d + 2), bV i =
      (if i.1 ≤ d then 0
       else if i.1 = d + 1 then - (MStar c M * t)
       else if i.1 = d + 2 then MStar c M * t
       else if h2 : 2 ≤ i.1 - (d + 1) then
         (if h3 : i.1 - (d + 1) < d + 1 then
           MStar c M * β ⟨⟨i.1 - (d + 1), h3⟩, h2⟩
          else 0)
       else 0) := by
    intro i
    by_cases h1 : (i.1 : ℕ) ≤ d
    · have e1 : (i.1 : ℕ) ≠ d + 1 := by omega
      have e2 : (i.1 : ℕ) ≠ d + 2 := by omega
      have e3 : ¬ (d + 2 < i.1) := by omega
      have e4 : ¬ (2 ≤ i.1 - (d + 1)) := by omega
      simp only [bV, if_neg e1, if_neg e2, dif_neg e3, if_pos h1, dif_neg e4]
      try rfl
    · by_cases h2 : (i.1 : ℕ) = d + 1
      · have e3 : ¬ (d + 2 < i.1) := by omega
        have e4 : ¬ (2 ≤ i.1 - (d + 1)) := by omega
        simp only [bV, if_neg h1, if_pos h2, dif_neg e4, neg_mul]
        try rfl
      · by_cases h3 : (i.1 : ℕ) = d + 2
        · have e3 : ¬ (d + 2 < i.1) := by omega
          have e4 : ¬ (2 ≤ i.1 - (d + 1)) := by omega
          simp only [bV, if_neg h1, if_neg h2, if_pos h3, dif_neg e4]
          try rfl
        · have e3 : d + 2 < i.1 := by omega
          have e4 : 2 ≤ i.1 - (d + 1) := by omega
          have e5 : i.1 - (d + 1) < d + 1 := by omega
          simp only [bV, if_neg h1, if_neg h2, if_neg h3, dif_pos e3, dif_pos e4, dif_pos e5]
          try rfl
  have hApt : ∀ (r : Fin (d + 2)) (j : Fin (2 * d + 2)), A r j =
      (if r.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
       else if r.1 = 1 then
         (if j.1 = d + 1 then - (c / MStar c M)
          else if j.1 = d + 2 then - (c / MStar c M)
          else if h2 : 2 ≤ j.1 - (d + 1) then
            (if h3 : j.1 - (d + 1) < d + 1 then
              - (M ⟨⟨j.1 - (d + 1), h3⟩, h2⟩ / MStar c M)
             else 0)
          else 0)
       else if r.1 = 2 then (if j.1 = 1 then (1 : ℝ) else 0)
       else (if j.1 = r.1 - 1 then (1 : ℝ) else 0)) := by
    intro r j
    by_cases hr0 : (r.1 : ℕ) = 0
    · rw [hAval0 r hr0 j, if_pos hr0]
    · by_cases hr1 : (r.1 : ℕ) = 1
      · simp only [A, if_neg hr0, if_pos hr1]
        by_cases hj1 : (j.1 : ℕ) = d + 1
        · have hsub : j.1 - (d + 1) = 0 := by omega
          have hz : (∑ k : Idx d,
              (if (j.1 : ℕ) = d + 1 + k.1.1 then -(M k / Ms) else 0)) = 0 := by
            rw [hAhinge j, hsub, hidxpick 0 (fun k => -(M k / Ms))]
            simp
          simp only [if_pos hj1, if_neg (by omega : ¬ ((j.1 : ℕ) = d + 2)), hz, add_zero]
          try rfl
        · by_cases hj2 : (j.1 : ℕ) = d + 2
          · have hsub : j.1 - (d + 1) = 1 := by omega
            have hz : (∑ k : Idx d,
                (if (j.1 : ℕ) = d + 1 + k.1.1 then -(M k / Ms) else 0)) = 0 := by
              rw [hAhinge j, hsub, hidxpick 1 (fun k => -(M k / Ms))]
              simp
            simp only [if_neg hj1, if_pos hj2, hz, add_zero, zero_add]
            try rfl
          · have hS : (∑ k : Idx d,
                (if (j.1 : ℕ) = d + 1 + k.1.1 then -(M k / Ms) else 0))
                = if h : 2 ≤ j.1 - (d + 1) ∧ j.1 - (d + 1) < d + 1 then
                    -(M ⟨⟨j.1 - (d + 1), h.2⟩, h.1⟩ / Ms) else 0 := by
              rw [hAhinge j]
              exact hidxpick (j.1 - (d + 1)) (fun k => -(M k / Ms))
            simp only [if_neg hj1, if_neg hj2, zero_add, hS]
            by_cases hP : 2 ≤ j.1 - (d + 1)
            · by_cases hQ : j.1 - (d + 1) < d + 1
              · simp only [dif_pos (show 2 ≤ j.1 - (d + 1) ∧ j.1 - (d + 1) < d + 1
                  from ⟨hP, hQ⟩), dif_pos hP, dif_pos hQ]
                try rfl
              · simp only [dif_neg (show ¬ (2 ≤ j.1 - (d + 1) ∧ j.1 - (d + 1) < d + 1)
                  from fun hh => hQ hh.2), dif_pos hP, dif_neg hQ]
                try rfl
            · simp only [dif_neg (show ¬ (2 ≤ j.1 - (d + 1) ∧ j.1 - (d + 1) < d + 1)
                from fun hh => hP hh.1), dif_neg hP]
              try rfl
      · by_cases hr2 : (r.1 : ℕ) = 2
        · rw [hAval2 r hr2 j, if_neg hr0, if_neg hr1, if_pos hr2]
        · rw [hAvalge r (by omega) j, if_neg hr0, if_neg hr1, if_neg hr2]
  have hAc : ∀ r : Fin (d + 2), (r.1 : ℕ) - 1 < 2 * d + 2 := by
    intro r
    omega
  have hAboundPos : Ms ≠ 0 → ∀ (J : Finset (Fin (2 * d + 2))),
      net.RowAdm (0 : Fin (2 + 1)) J →
      opNormMat (A.submatrix id (fun j : {j : Fin (2 * d + 2) // j ∈ J} => j.1)) ≤ 1 := by
    intro hM0 J hJadm
    have hpos : 0 < MStar c M := by
      have hnn : 0 ≤ Ms := by
        show (0 : ℝ) ≤ Real.sqrt (c ^ 2 + ∑ k : Idx d, (M k) ^ 2)
        exact Real.sqrt_nonneg _
      exact lt_of_le_of_ne hnn (Ne.symm hM0)
    let bD : Fin (2 * d + 2) → ℝ := fun i =>
      if i.1 ≤ d then 0
      else if i.1 = d + 1 then - (MStar c M * t)
      else if i.1 = d + 2 then MStar c M * t
      else if h2 : 2 ≤ i.1 - (d + 1) then
        (if h3 : i.1 - (d + 1) < d + 1 then
          MStar c M * β ⟨⟨i.1 - (d + 1), h3⟩, h2⟩
         else 0)
      else 0
    let AD : Matrix (Fin (d + 2)) (Fin (2 * d + 2)) ℝ := fun r j =>
      if r.1 = 0 then (if j.1 = 0 then (1 : ℝ) else 0)
      else if r.1 = 1 then
        (if j.1 = d + 1 then - (c / MStar c M)
         else if j.1 = d + 2 then - (c / MStar c M)
         else if h2 : 2 ≤ j.1 - (d + 1) then
           (if h3 : j.1 - (d + 1) < d + 1 then
             - (M ⟨⟨j.1 - (d + 1), h3⟩, h2⟩ / MStar c M)
            else 0)
         else 0)
      else if r.1 = 2 then (if j.1 = 1 then (1 : ℝ) else 0)
      else (if j.1 = r.1 - 1 then (1 : ℝ) else 0)
    have hbD : bD = bV := by
      funext i
      exact (hbpt i).symm
    have hAD : A = AD := by
      funext r j
      exact hApt r j
    have hW0 : net.W (0 : Fin (2 + 1)) = V := rfl
    have hb0 : net.b (0 : Fin (2 + 1)) = bV := rfl
    have hHyp : (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        ((V i, bV i) : (Fin (d + 1) → ℝ) × ℝ) ≠ -(V j, bV j)) := by
      simpa only [RowAdm, hW0, hb0] using hJadm
    have hHypD : (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        ((V i, bD i) : (Fin (d + 1) → ℝ) × ℝ) ≠ -(V j, bD j)) := by
      intro i hi j hj hij hcon
      exact hHyp i hi j hj hij (by simpa only [hbD] using hcon)
    have hdep := statopia_math_node_3701650223_92a711f9 d hd c t M β hpos J hHypD
    rw [hAD]
    exact hdep
  have hAboundZero : Ms = 0 → ∀ (J : Finset (Fin (2 * d + 2))),
      net.RowAdm (0 : Fin (2 + 1)) J →
      opNormMat (A.submatrix id (fun j : {j : Fin (2 * d + 2) // j ∈ J} => j.1)) ≤ 1 := by
    intro hM0 J _
    exact statopia_math_node_3935696611_e0840b5e d hd c M hM0 J



  have hAbound : ∀ (J : Finset (Fin (2 * d + 2))), net.RowAdm (0 : Fin (2 + 1)) J →
      opNormMat (A.submatrix id (fun j : {j : Fin (2 * d + 2) // j ∈ J} => j.1)) ≤ 1 := by
    intro J hJadm
    by_cases hM0 : Ms = 0
    · exact hAboundZero hM0 J hJadm
    · exact hAboundPos hM0 J hJadm

  have h1 : net.splitNorm 1 ≤ 1 := by
    rw [splitNorm]
    refine Real.sSup_le ?_ zero_le_one
    rintro r ⟨I, J, hI, hJ, rfl⟩
    have hIadm : net.RowAdm (1 : Fin (2 + 1)) I := by
      rw [hrowFam1] at hI
      simpa using hI
    have hJadm : net.RowAdm (0 : Fin (2 + 1)) J := by
      rw [hcolFam1] at hJ
      simpa using hJ
    rw [hW1]
    exact h1red I J (hPbound I hIadm) (hAbound J hJadm)


  have h2 : net.splitNorm 2 ≤ 1 :=
    statopia_math_node_219354168_3ab6ea96 d hd c t h M β


  have hnn : ∀ m : Fin (2 + 1), 0 ≤ net.splitNorm m := by
    intro m
    rw [splitNorm]
    exact Real.sSup_nonneg fun r hr => by
      obtain ⟨I, J, -, -, rfl⟩ := hr
      exact norm_nonneg _
  have hS : (0 : ℝ) ≤ Real.sqrt (1 + Ms ^ 2) := Real.sqrt_nonneg _
  have hmul1 : net.splitNorm 0 * net.splitNorm 1 ≤ Real.sqrt (1 + Ms ^ 2) := by
    calc net.splitNorm 0 * net.splitNorm 1 ≤ Real.sqrt (1 + Ms ^ 2) * 1 :=
        mul_le_mul h0 h1 (hnn 1) hS
      _ = Real.sqrt (1 + Ms ^ 2) := by rw [mul_one]
  have hmul2 : net.splitNorm 0 * net.splitNorm 1 * net.splitNorm 2 ≤ Real.sqrt (1 + Ms ^ 2) := by
    calc net.splitNorm 0 * net.splitNorm 1 * net.splitNorm 2
        ≤ Real.sqrt (1 + Ms ^ 2) * 1 := mul_le_mul hmul1 h2 (hnn 2) hS
      _ = Real.sqrt (1 + Ms ^ 2) := by rw [mul_one]
  calc net.ssnProd
      = net.splitNorm 0 * net.splitNorm 1 * net.splitNorm 2 := hprod
    _ ≤ Real.sqrt (1 + (MStar c M) ^ 2) := hmul2
  /- @proof-region region.target-node.session.f2530b027e087d65 end -/

end

end Statlib.Imported

