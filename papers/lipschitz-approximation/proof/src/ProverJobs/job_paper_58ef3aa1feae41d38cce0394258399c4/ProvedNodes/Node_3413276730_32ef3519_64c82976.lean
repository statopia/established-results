import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_345257967_9aa4331d_52025744
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3874049028_3571afe4_9bde2ee6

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
theorem statopia_math_node_3413276730_32ef3519 : ∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
    (hR : (∑ k : Fin n, (B / (β k - α k)) ^ 2) ≠ 0),
    (let R : Fin n → ℝ := fun k => B / (β k - α k)
     let Rs : ℝ := Real.sqrt (∑ k : Fin n, R k ^ 2)
     let s : ℝ := Real.sqrt (1 / 2)
     let Hrow : Fin (n + 1) → ℝ := fun q => if q = 0 then (1 : ℝ) else 0
     let Zrow : Fin n → Fin (n + 1) → ℝ := fun k q => if q = Fin.succ k then (1 : ℝ) else 0
     let Crow : Fin n → Fin (n + 1) → ℝ := fun k q => if q = Fin.succ k then -Rs else 0
     let Cb : Fin n → ℝ := fun k => Rs * β k
     let W0 : Matrix (Fin (n + n + 1)) (Fin (n + 1)) ℝ := Fin.cons Hrow (Fin.append Zrow Crow)
     let b0 : Fin (n + n + 1) → ℝ := Fin.cons 0 (Fin.append (fun _ : Fin n => (0 : ℝ)) Cb)
     let mrow : ℝ → (Fin n → ℝ) → Fin (n + n + 1) → ℝ :=
       fun a c => Fin.cons a (Fin.append (fun _ : Fin n => (0 : ℝ)) c)
     let M1 : Fin (n + n + 1) → ℝ := mrow s (fun k => s * (R k / Rs))
     let M2 : Fin (n + n + 1) → ℝ := mrow s (fun k => -(s * (R k / Rs)))
     let M3 : Fin (n + n + 1) → ℝ := fun q => -(M2 q)
     let carry : Fin n → Fin (n + n + 1) → ℝ :=
       fun k q => if q = Fin.succ (Fin.castAdd n k) then (1 : ℝ) else 0
     let W1 : Matrix (Fin (3 + n)) (Fin (n + n + 1)) ℝ :=
       Fin.append (fun i : Fin 3 => if i = 0 then M1 else if i = 1 then M2 else M3) carry
     let b1 : Fin (3 + n) → ℝ := fun _ => 0
     let Orow : Fin (3 + n) → ℝ := fun q =>
       s * (if q = Fin.castAdd n (0 : Fin 3) then (1 : ℝ) else 0) +
       (-s) * (if q = Fin.castAdd n (1 : Fin 3) then (1 : ℝ) else 0) +
       (-s) * (if q = Fin.castAdd n (2 : Fin 3) then (1 : ℝ) else 0)
     let W2 : Matrix (Fin (n + 1)) (Fin (3 + n)) ℝ :=
       Fin.cons Orow (fun k q => if q = Fin.natAdd 3 k then (1 : ℝ) else 0)
     let b2 : Fin (n + 1) → ℝ := fun _ => 0
     let dimF : ℕ → ℕ := fun j =>
       match j with
       | 0 => n + 1
       | 1 => n + n + 1
       | 2 => 3 + n
       | _ + 3 => n + 1
     let wF : (j : ℕ) → Matrix (Fin (dimF (j + 1))) (Fin (dimF j)) ℝ := fun j =>
       match j with
       | 0 => W0
       | 1 => W1
       | 2 => W2
       | _ + 3 => 0
     let bF : (j : ℕ) → Fin (dimF (j + 1)) → ℝ := fun j =>
       match j with
       | 0 => b0
       | 1 => b1
       | 2 => b2
       | _ + 3 => 0
     splitNormProduct { depth := 2, dim := dimF, weight := wF, bias := bF } ≤
       Real.sqrt (1 + ∑ k : Fin n, (B / (β k - α k)) ^ 2)) := by
  /- @proof-region region.target-node.session.72d52b58ede09e47 begin -/
  intro n B α β hR
  intro R Rs s Hrow Zrow Crow Cb W0 b0 mrow M1 M2 M3 carry W1 b1 Orow W2 b2 dimF wF bF
  have key_op : ∀ {p q : Type} [Fintype p] [Fintype q] [DecidableEq q]
      (A : Matrix p q ℝ) {C : ℝ}, 0 ≤ C →
      (∀ x : q → ℝ, ∑ i, (∑ j, A i j * x j) ^ 2 ≤ C ^ 2 * ∑ j, (x j) ^ 2) →
      matOpNorm A ≤ C := by
    intro p q _ _ _ A C hC h
    rw [matOpNorm]
    refine ContinuousLinearMap.opNorm_le_bound
      (f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) hC (fun x => ?_)
    have hx : ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x).ofLp
        = A.mulVec x.ofLp := by
      simp [Matrix.toEuclideanLin_apply]
    rw [EuclideanSpace.norm_eq, hx, EuclideanSpace.norm_eq]
    have hS : (∑ i : p, ‖(A.mulVec x.ofLp) i‖ ^ 2) ≤ C ^ 2 * ∑ j : q, ‖x.ofLp j‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct] using h x.ofLp
    calc √(∑ i : p, ‖(A.mulVec x.ofLp) i‖ ^ 2)
        ≤ √(C ^ 2 * ∑ j : q, ‖x.ofLp j‖ ^ 2) := Real.sqrt_le_sqrt hS
      _ = C * √(∑ j : q, ‖x.ofLp j‖ ^ 2) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
  have bridge : ∀ {p : ℕ} (s : Finset (Fin p)) (G : Fin p → ℝ),
      (∑ k : ↥s, G k.1) = ∑ k ∈ s, G k := by
    intro p s G
    rw [Finset.univ_eq_attach s]
    exact Finset.sum_attach s G
  have key_sub : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
      (J : Finset (Fin q)) {C : ℝ}, 0 ≤ C →
      (∀ y : Fin q → ℝ, ∑ i ∈ I, (∑ j, W i j * y j) ^ 2 ≤ C ^ 2 * ∑ j, (y j) ^ 2) →
      submatrixNorm W I J ≤ C := by
    intro p q W I J C hC h
    by_cases hIJ : I.Nonempty ∧ J.Nonempty
    · rw [submatrixNorm, if_pos hIJ]
      refine key_op (A := fun (i : ↥I) (j : ↥J) => W i.1 j.1) hC (fun x => ?_)
      set y : Fin q → ℝ := fun j => if hj : j ∈ J then x ⟨j, hj⟩ else 0 with hy
      have hcol : ∀ i : ↥I, (∑ j : ↥J, W i.1 j.1 * x j) = ∑ j : Fin q, W i.1 j * y j := by
        intro i
        have h1 : (∑ j : ↥J, W i.1 j.1 * x j)
            = ∑ j : ↥J, (fun k : Fin q => W i.1 k * y k) j.1 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp [hy]
        rw [h1, bridge J (fun k => W i.1 k * y k)]
        exact Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by simp [hy, hj])
      have hxn : (∑ j : ↥J, x j ^ 2) = ∑ j : Fin q, (y j) ^ 2 := by
        have h1 : (∑ j : ↥J, x j ^ 2) = ∑ j : ↥J, (fun k : Fin q => (y k) ^ 2) j.1 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp [hy]
        rw [h1, bridge J (fun k => (y k) ^ 2)]
        exact Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by simp [hy, hj])
      have hrow : (∑ i : ↥I, (∑ j : ↥J, W i.1 j.1 * x j) ^ 2)
          = ∑ i ∈ I, (∑ j, W i j * y j) ^ 2 := by
        have h1 : (∑ i : ↥I, (∑ j : ↥J, W i.1 j.1 * x j) ^ 2)
            = ∑ i : ↥I, (fun k : Fin p => (∑ j, W k j * y j) ^ 2) i.1 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hcol i]
        rw [h1, bridge I (fun k => (∑ j, W k j * y j) ^ 2)]
      calc ∑ i : ↥I, (∑ j : ↥J, W i.1 j.1 * x j) ^ 2
          = ∑ i ∈ I, (∑ j, W i j * y j) ^ 2 := hrow
        _ ≤ C ^ 2 * ∑ j : Fin q, (y j) ^ 2 := h y
        _ = C ^ 2 * ∑ j : ↥J, x j ^ 2 := by rw [← hxn]
    · rw [submatrixNorm, if_neg hIJ]
      exact hC
  let Θ : SSNN := { depth := 2, dim := dimF, weight := wF, bias := bF }
  have hd : Θ.depth = 2 := rfl
  change splitNormProduct Θ ≤ Real.sqrt (1 + ∑ k : Fin n, R k ^ 2)
  have hprod : splitNormProduct Θ =
      ssnpFactor Θ 0 * ssnpFactor Θ 1 * ssnpFactor Θ 2 := by
    rw [splitNormProduct, hd]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    ring
  have hsub : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
      (J : Finset (Fin q)), 0 ≤ submatrixNorm W I J := by
    intro p q W I J
    rw [submatrixNorm]
    by_cases hIJ : I.Nonempty ∧ J.Nonempty
    · rw [if_pos hIJ, matOpNorm]; positivity
    · rw [if_neg hIJ]
  have key_subR : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
      (J : Finset (Fin q)) {C : ℝ}, 0 ≤ C →
      (∀ y : Fin q → ℝ, ∑ i ∈ I, (∑ j ∈ J, W i j * y j) ^ 2 ≤ C ^ 2 * ∑ j ∈ J, (y j) ^ 2) →
      submatrixNorm W I J ≤ C := by
    intro p q W I J C hC h
    by_cases hIJ : I.Nonempty ∧ J.Nonempty
    · rw [submatrixNorm, if_pos hIJ]
      refine key_op (A := fun (i : ↥I) (j : ↥J) => W i.1 j.1) hC (fun x => ?_)
      set y : Fin q → ℝ := fun j => if hj : j ∈ J then x ⟨j, hj⟩ else 0 with hy
      have hcol : ∀ i : ↥I, (∑ j : ↥J, W i.1 j.1 * x j) = ∑ j ∈ J, W i.1 j * y j := by
        intro i
        have h1 : (∑ j : ↥J, W i.1 j.1 * x j)
            = ∑ j : ↥J, (fun k : Fin q => W i.1 k * y k) j.1 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp [hy]
        rw [h1, bridge J (fun k => W i.1 k * y k)]
      have hxn : (∑ j : ↥J, x j ^ 2) = ∑ j ∈ J, (y j) ^ 2 := by
        have h1 : (∑ j : ↥J, x j ^ 2) = ∑ j : ↥J, (fun k : Fin q => (y k) ^ 2) j.1 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp [hy]
        rw [h1, bridge J (fun k => (y k) ^ 2)]
      have hrow : (∑ i : ↥I, (∑ j : ↥J, W i.1 j.1 * x j) ^ 2)
          = ∑ i ∈ I, (∑ j ∈ J, W i j * y j) ^ 2 := by
        have h1 : (∑ i : ↥I, (∑ j : ↥J, W i.1 j.1 * x j) ^ 2)
            = ∑ i : ↥I, (fun k : Fin p => (∑ j ∈ J, W k j * y j) ^ 2) i.1 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hcol i]
        rw [h1, bridge I (fun k => (∑ j ∈ J, W k j * y j) ^ 2)]
      calc ∑ i : ↥I, (∑ j : ↥J, W i.1 j.1 * x j) ^ 2
          = ∑ i ∈ I, (∑ j ∈ J, W i j * y j) ^ 2 := hrow
        _ ≤ C ^ 2 * ∑ j ∈ J, (y j) ^ 2 := h y
        _ = C ^ 2 * ∑ j : ↥J, x j ^ 2 := by rw [← hxn]
    · rw [submatrixNorm, if_neg hIJ]
      exact hC
  have hnn0 : 0 ≤ ssnpFactor Θ 0 := by
    refine Real.sSup_nonneg' ⟨submatrixNorm (Θ.weight 0) ∅ Finset.univ,
      ⟨∅, Finset.univ, ?_, ?_, rfl⟩, hsub (Θ.weight 0) ∅ Finset.univ⟩
    · simp [admSet, hd]
    · simp [admSet]
  have hnn1 : 0 ≤ ssnpFactor Θ 1 := by
    refine Real.sSup_nonneg' ⟨submatrixNorm (Θ.weight 1) ∅ ∅,
      ⟨∅, ∅, ?_, ?_, rfl⟩, hsub (Θ.weight 1) ∅ ∅⟩
    · simp [admSet, hd]
    · simp [admSet, hd]
  have hnn2 : 0 ≤ ssnpFactor Θ 2 := by
    refine Real.sSup_nonneg' ⟨submatrixNorm (Θ.weight 2) Finset.univ ∅,
      ⟨Finset.univ, ∅, ?_, ?_, rfl⟩, hsub (Θ.weight 2) Finset.univ ∅⟩
    · simp [admSet, hd]
    · simp [admSet, hd]
  have hfac0 : ssnpFactor Θ 0 ≤ Real.sqrt (1 + ∑ k : Fin n, R k ^ 2) := by
    have hRs2 : Rs ^ 2 = ∑ k : Fin n, R k ^ 2 := by
      show Real.sqrt (∑ k : Fin n, R k ^ 2) ^ 2 = ∑ k : Fin n, R k ^ 2
      exact Real.sq_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg (R k)))
    refine Real.sSup_le ?_ (by positivity)
    rintro c ⟨I, J, hI, hJ, rfl⟩
    have hJ' : J = Finset.univ := by simpa [admSet] using hJ
    subst hJ'
    refine key_sub W0 I Finset.univ (by positivity) (fun x => ?_)
    have hCsq : (Real.sqrt (1 + ∑ k : Fin n, R k ^ 2)) ^ 2 = 1 + Rs ^ 2 := by
      have hnn : (0 : ℝ) ≤ 1 + ∑ k : Fin n, R k ^ 2 := by
        have h1 : (0 : ℝ) ≤ ∑ k : Fin n, R k ^ 2 :=
          Finset.sum_nonneg (fun k _ => sq_nonneg (R k))
        linarith
      rw [Real.sq_sqrt hnn, hRs2]
    rw [hCsq]
    have hr0 : (∑ j : Fin (n + 1), W0 0 j * x j) = x 0 := by
      simp [W0, Hrow]
    have hrZ : ∀ k : Fin n,
        (∑ j : Fin (n + 1), W0 (Fin.succ (Fin.castAdd n k)) j * x j) = x (Fin.succ k) := by
      intro k
      simp [W0, Zrow, Fin.append_left]
    have hrC : ∀ k : Fin n,
        (∑ j : Fin (n + 1), W0 (Fin.succ (Fin.natAdd n k)) j * x j)
          = -Rs * x (Fin.succ k) := by
      intro k
      have hrow : W0 (Fin.succ (Fin.natAdd n k)) = Crow k := by
        show Fin.append Zrow Crow (Fin.natAdd n k) = Crow k
        exact Fin.append_right Zrow Crow k
      rw [hrow]
      simp [Crow]
    have hfull : (∑ i : Fin (n + n + 1), (∑ j : Fin (n + 1), W0 i j * x j) ^ 2)
        = x 0 ^ 2 + ∑ k : Fin n, (x (Fin.succ k) ^ 2 + (-Rs * x (Fin.succ k)) ^ 2) := by
      rw [Fin.sum_univ_succ]
      simp only [hr0]
      congr 1
      rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by rw [hrZ k, hrC k])
    have hbound : (∑ i : Fin (n + n + 1), (∑ j : Fin (n + 1), W0 i j * x j) ^ 2)
        ≤ (1 + Rs ^ 2) * ∑ j : Fin (n + 1), x j ^ 2 := by
      rw [hfull]
      have hT : (∑ j : Fin (n + 1), x j ^ 2) = x 0 ^ 2 + ∑ k : Fin n, x (Fin.succ k) ^ 2 := by
        rw [Fin.sum_univ_succ]
      rw [hT]
      have hkey : (∑ k : Fin n, (x (Fin.succ k) ^ 2 + (-Rs * x (Fin.succ k)) ^ 2))
          = (1 + Rs ^ 2) * ∑ k : Fin n, x (Fin.succ k) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [hkey]
      nlinarith [sq_nonneg (x 0), sq_nonneg Rs]
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ => sq_nonneg _))
      hbound
  have hfac1 : ssnpFactor Θ 1 ≤ 1 := by
    refine Real.sSup_le ?_ zero_le_one
    rintro c ⟨I, J, hI, hJ, rfl⟩
    have hIadm : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → rowPair Θ 1 i ≠ -rowPair Θ 1 j := by
      simpa [admSet, hd] using hI
    refine key_sub W1 I J zero_le_one (fun x => ?_)
    have hadm : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → W1 i ≠ -W1 j := by
      intro i hi j hj hij h
      refine hIadm i hi j hj hij ?_
      have hw : (fun q => Θ.weight 1 i q) = -(fun q => Θ.weight 1 j q) := by
        rw [show (fun q => Θ.weight 1 i q) = W1 i from rfl,
          show (fun q => Θ.weight 1 j q) = W1 j from rfl, h]
      have hb : Θ.bias 1 i = -Θ.bias 1 j := by
        show (0 : ℝ) = -(0 : ℝ)
        ring
      rw [rowPair]
      exact Prod.ext hw hb
    have hch := statopia_math_node_345257967_9aa4331d n B α β hR I x hadm
    simpa only [one_pow, one_mul] using hch
  have hfac2 : ssnpFactor Θ 2 ≤ 1 := by
    refine Real.sSup_le ?_ zero_le_one
    rintro c ⟨I, J, hI, hJ, rfl⟩
    have hIu : I = Finset.univ := by simpa [admSet, hd] using hI
    have hJadm : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → rowPair Θ 1 i ≠ -rowPair Θ 1 j := by
      simpa [admSet, hd] using hJ
    have hm : M3 = -M2 := rfl
    have hW1 : W1 (Fin.castAdd n (1 : Fin 3)) = M2 := by
      show Fin.append (fun i : Fin 3 => if i = 0 then M1 else if i = 1 then M2 else M3) carry
        (Fin.castAdd n (1 : Fin 3)) = M2
      rw [Fin.append_left]
      simp
    have hW2 : W1 (Fin.castAdd n (2 : Fin 3)) = M3 := by
      show Fin.append (fun i : Fin 3 => if i = 0 then M1 else if i = 1 then M2 else M3) carry
        (Fin.castAdd n (2 : Fin 3)) = M3
      rw [Fin.append_left]
      simp
    have hp : rowPair Θ 1 (Fin.castAdd n (1 : Fin 3))
        = -rowPair Θ 1 (Fin.castAdd n (2 : Fin 3)) := by
      have e1 : rowPair Θ 1 (Fin.castAdd n (1 : Fin 3)) = (M2, (0 : ℝ)) := by
        rw [rowPair]
        exact Prod.ext hW1 rfl
      have e2 : rowPair Θ 1 (Fin.castAdd n (2 : Fin 3)) = (M3, (0 : ℝ)) := by
        rw [rowPair]
        exact Prod.ext hW2 rfl
      rw [e1, e2, hm]
      simp
    have hadm : Fin.castAdd n (1 : Fin 3) ∈ J → Fin.castAdd n (2 : Fin 3) ∈ J → False := by
      intro h1 h2
      refine hJadm _ h1 _ h2 ?_ hp
      intro h
      have hv : (1 : ℕ) = 2 := by simpa using congrArg Fin.val h
      exact absurd hv (by norm_num)
    rw [hIu]
    refine key_subR W2 Finset.univ J zero_le_one (fun x => ?_)
    have hch := statopia_math_node_3874049028_3571afe4 n J x hadm
    simpa only [one_pow, one_mul] using hch
  have h12 : ssnpFactor Θ 1 * ssnpFactor Θ 2 ≤ 1 := by
    have h := mul_le_mul hfac1 hfac2 hnn2 (by norm_num : (0:ℝ) ≤ 1)
    simpa only [mul_one] using h
  have hstep : ssnpFactor Θ 0 * (ssnpFactor Θ 1 * ssnpFactor Θ 2) ≤ ssnpFactor Θ 0 * 1 :=
    mul_le_mul_of_nonneg_left h12 hnn0
  calc splitNormProduct Θ = ssnpFactor Θ 0 * ssnpFactor Θ 1 * ssnpFactor Θ 2 := hprod
    _ = ssnpFactor Θ 0 * (ssnpFactor Θ 1 * ssnpFactor Θ 2) := by ring
    _ ≤ ssnpFactor Θ 0 * 1 := hstep
    _ = ssnpFactor Θ 0 := by ring
    _ ≤ Real.sqrt (1 + ∑ k : Fin n, R k ^ 2) := hfac0
  /- @proof-region region.target-node.session.72d52b58ede09e47 end -/

end
end Statlib.Imported

