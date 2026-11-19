import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2800177813_2d5ba7f3_eb58a701
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_284792745_c5faf215_f6cdc291

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_1336765289_e1aef849 : ∀ (P c n : ℕ) (sz : Fin P → ℕ) (m' : ℕ)
    (col : (p : Fin P) → Fin (sz p) → Fin n)
    (W : (p : Fin P) → Matrix (Fin m') (Fin (sz p)) ℝ)
    (b : (p : Fin P) → Fin m' → ℝ)
    (Lext : Matrix (Fin c) (Fin n) ℝ)
    (bext : Fin c → ℝ)
    (beta : ℝ) (hbeta : 0 < beta) (hm' : 0 < m')
    (hcol : ∀ p : Fin P, Function.Injective (col p))
    (hdisj : ∀ p p' : Fin P, p ≠ p' →
      Disjoint (col p '' (Finset.univ : Finset (Fin (sz p))))
        (col p' '' (Finset.univ : Finset (Fin (sz p')))))
    (hoff : ∀ (e : Fin c) (p : Fin P) (i' : Fin (sz p)), Lext e (col p i') = 0),
    let row : Fin P → Fin m' → Fin (P * m' + c) := fun p i =>
      ⟨(p : ℕ) * m' + (i : ℕ), by
        have h1 : (p : ℕ) * m' + (i : ℕ) < (p : ℕ) * m' + m' :=
          Nat.add_lt_add_left i.isLt _
        have h2 : (p : ℕ) * m' + m' = ((p : ℕ) + 1) * m' :=
          (Nat.succ_mul (p : ℕ) m').symm
        have h3 : ((p : ℕ) + 1) * m' ≤ P * m' :=
          Nat.mul_le_mul_right m' (Nat.succ_le_of_lt p.isLt)
        omega⟩
    let extra : Fin c → Fin (P * m' + c) := fun e =>
      ⟨P * m' + (e : ℕ), Nat.add_lt_add_left e.isLt (P * m')⟩
    ∃ L : Matrix (Fin (P * m' + c)) (Fin n) ℝ, ∃ bL : Fin (P * m' + c) → ℝ,
      (∀ (x : Fin n → ℝ) (p : Fin P) (i : Fin m'),
        (∑ j : Fin n, L (row p i) j * x j) + bL (row p i) =
          beta * ((∑ i' : Fin (sz p), W p i i' * x (col p i')) + b p i)) ∧
      (∀ (x : Fin n → ℝ) (e : Fin c),
        (∑ j : Fin n, L (extra e) j * x j) + bL (extra e) =
          (∑ j : Fin n, Lext e j * x j) + bext e) ∧
      (∀ I ∈ admissibleIdx L bL, ∀ p : Fin P,
        ((Finset.univ : Finset (Fin m')).filter (fun i : Fin m' => row p i ∈ I)) ∈
          admissibleIdx (W p) (b p)) ∧
      (∀ (Irows : Finset (Finset (Fin n)))
        (J0 : (p : Fin P) → Finset (Finset (Fin (sz p)))) (gamma delta : ℝ),
        0 ≤ gamma → 0 ≤ delta →
        (∀ J ∈ Irows, ∀ p : Fin P,
          ((Finset.univ : Finset (Fin (sz p))).filter (fun i : Fin (sz p) => col p i ∈ J)) ∈
            J0 p) →
        (∀ p : Fin P, ssnpNorm (admissibleIdx (W p) (b p)) (J0 p) (W p) ≤ gamma) →
        (∀ J ∈ Irows,
          opNormSpectral (Lext.submatrix (fun e : Fin c => e) (fun j : ↥J => (j : Fin n))) ≤
            delta) →
        ssnpNorm (admissibleIdx L bL) Irows L ≤ max delta (beta * gamma)) := by
  /- @proof-region region.target-node.session.5d8acd3daea53504 begin -/
  intro P c n sz m' col W b Lext bext beta hbeta hm' hcol hdisj hoff
  classical
  have hrow_lt : ∀ (p : Fin P) (i : Fin m'), (p : ℕ) * m' + (i : ℕ) < P * m' := by
    intro p i
    have hp : (p : ℕ) + 1 ≤ P := Nat.succ_le_of_lt p.isLt
    have hi : (i : ℕ) < m' := i.isLt
    calc (p : ℕ) * m' + (i : ℕ) < (p : ℕ) * m' + m' := Nat.add_lt_add_left hi _
      _ = ((p : ℕ) + 1) * m' := (Nat.succ_mul (p : ℕ) m').symm
      _ ≤ P * m' := Nat.mul_le_mul_right m' hp
  have hinj : ∀ (p p' : Fin P) (i i' : Fin m'),
      (p : ℕ) * m' + (i : ℕ) = (p' : ℕ) * m' + (i' : ℕ) → p = p' ∧ i = i' := by
    intro p p' i i' hv
    have h1 : (p' : ℕ) * m' < ((p : ℕ) + 1) * m' := by
      rw [Nat.succ_mul]
      calc (p' : ℕ) * m' ≤ (p' : ℕ) * m' + (i' : ℕ) := Nat.le_add_right _ _
        _ = (p : ℕ) * m' + (i : ℕ) := hv.symm
        _ < (p : ℕ) * m' + m' := Nat.add_lt_add_left i.isLt _
    have hle1 : (p' : ℕ) ≤ (p : ℕ) := by
      by_contra hc
      have hc' : (p : ℕ) + 1 ≤ (p' : ℕ) := by omega
      exact absurd h1 (not_lt.mpr (Nat.mul_le_mul_right m' hc'))
    have h2 : (p : ℕ) * m' < ((p' : ℕ) + 1) * m' := by
      rw [Nat.succ_mul]
      calc (p : ℕ) * m' ≤ (p : ℕ) * m' + (i : ℕ) := Nat.le_add_right _ _
        _ = (p' : ℕ) * m' + (i' : ℕ) := hv
        _ < (p' : ℕ) * m' + m' := Nat.add_lt_add_left i'.isLt _
    have hle2 : (p : ℕ) ≤ (p' : ℕ) := by
      by_contra hc
      have hc' : (p' : ℕ) + 1 ≤ (p : ℕ) := by omega
      exact absurd h2 (not_lt.mpr (Nat.mul_le_mul_right m' hc'))
    have hpp : p = p' := Fin.ext (by omega)
    refine ⟨hpp, ?_⟩
    refine Fin.ext ?_
    have hh := hv
    rw [hpp] at hh
    omega
  let Lf : ℕ → Fin n → ℝ := fun rv j =>
    beta * (∑ p : Fin P, ∑ i : Fin m',
        if (p : ℕ) * m' + (i : ℕ) = rv then
          (∑ i' : Fin (sz p), if col p i' = j then W p i i' else 0) else 0)
      + (∑ e : Fin c, if P * m' + (e : ℕ) = rv then Lext e j else 0)
  let bLf : ℕ → ℝ := fun rv =>
    beta * (∑ p : Fin P, ∑ i : Fin m',
        if (p : ℕ) * m' + (i : ℕ) = rv then b p i else 0)
      + (∑ e : Fin c, if P * m' + (e : ℕ) = rv then bext e else 0)
  let L : Matrix (Fin (P * m' + c)) (Fin n) ℝ := fun r j => Lf ((r : ℕ)) j
  let bL : Fin (P * m' + c) → ℝ := fun r => bLf ((r : ℕ))
  have hcoll : ∀ (rv : ℕ) (g : (p : Fin P) → Fin m' → ℝ) (p0 : Fin P) (i0 : Fin m'),
      (p0 : ℕ) * m' + (i0 : ℕ) = rv →
      (∑ p : Fin P, ∑ i : Fin m', if (p : ℕ) * m' + (i : ℕ) = rv then g p i else 0) = g p0 i0 := by
    intro rv g p0 i0 hr
    rw [← hr]
    have hinner : (∑ i : Fin m',
        if (p0 : ℕ) * m' + (i : ℕ) = (p0 : ℕ) * m' + (i0 : ℕ) then g p0 i else 0) = g p0 i0 := by
      refine (Finset.sum_eq_single i0 ?_ ?_).trans ?_
      · intro i _ hi
        have hne : (p0 : ℕ) * m' + (i : ℕ) ≠ (p0 : ℕ) * m' + (i0 : ℕ) := by
          intro h
          exact hi (hinj p0 p0 i i0 h).2
        rw [if_neg hne]
      · intro h
        exact absurd (Finset.mem_univ i0) h
      · simp
    refine (Finset.sum_eq_single p0 ?_ ?_).trans hinner
    · intro p _ hp
      refine Finset.sum_eq_zero ?_
      intro i _
      have hne : (p : ℕ) * m' + (i : ℕ) ≠ (p0 : ℕ) * m' + (i0 : ℕ) := by
        intro h
        exact hp (hinj p p0 i i0 h).1
      rw [if_neg hne]
    · intro h
      exact absurd (Finset.mem_univ p0) h
  have hLf : ∀ (p : Fin P) (i : Fin m') (j : Fin n),
      Lf ((p : ℕ) * m' + (i : ℕ)) j
        = beta * (∑ i' : Fin (sz p), if col p i' = j then W p i i' else 0) := by
    intro p i j
    have h1 := hcoll ((p : ℕ) * m' + (i : ℕ))
      (fun (p' : Fin P) (i' : Fin m') =>
        ∑ i'' : Fin (sz p'), if col p' i'' = j then W p' i' i'' else 0) p i rfl
    have h2 : (∑ e : Fin c,
        if P * m' + (e : ℕ) = (p : ℕ) * m' + (i : ℕ) then Lext e j else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro e _
      have hne : P * m' + (e : ℕ) ≠ (p : ℕ) * m' + (i : ℕ) := by
        intro h
        have hh := hrow_lt p i
        omega
      rw [if_neg hne]
    have hbody : Lf ((p : ℕ) * m' + (i : ℕ)) j
        = beta * (∑ p' : Fin P, ∑ i' : Fin m',
            if (p' : ℕ) * m' + (i' : ℕ) = (p : ℕ) * m' + (i : ℕ) then
              (∑ i'' : Fin (sz p'), if col p' i'' = j then W p' i' i'' else 0) else 0)
          + (∑ e : Fin c, if P * m' + (e : ℕ) = (p : ℕ) * m' + (i : ℕ) then Lext e j else 0) := rfl
    rw [hbody, h1, h2, add_zero]
  have hbLf : ∀ (p : Fin P) (i : Fin m'),
      bLf ((p : ℕ) * m' + (i : ℕ)) = beta * b p i := by
    intro p i
    have h1 := hcoll ((p : ℕ) * m' + (i : ℕ)) (fun (p' : Fin P) (i' : Fin m') => b p' i') p i rfl
    have h2 : (∑ e : Fin c,
        if P * m' + (e : ℕ) = (p : ℕ) * m' + (i : ℕ) then bext e else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro e _
      have hne : P * m' + (e : ℕ) ≠ (p : ℕ) * m' + (i : ℕ) := by
        intro h
        have hh := hrow_lt p i
        omega
      rw [if_neg hne]
    have hbody : bLf ((p : ℕ) * m' + (i : ℕ))
        = beta * (∑ p' : Fin P, ∑ i' : Fin m',
            if (p' : ℕ) * m' + (i' : ℕ) = (p : ℕ) * m' + (i : ℕ) then b p' i' else 0)
          + (∑ e : Fin c, if P * m' + (e : ℕ) = (p : ℕ) * m' + (i : ℕ) then bext e else 0) := rfl
    rw [hbody, h1, h2, add_zero]
  have hLfE : ∀ (e : Fin c) (j : Fin n), Lf (P * m' + (e : ℕ)) j = Lext e j := by
    intro e j
    have h1 : (∑ p : Fin P, ∑ i : Fin m',
        if (p : ℕ) * m' + (i : ℕ) = P * m' + (e : ℕ) then
          (∑ i' : Fin (sz p), if col p i' = j then W p i i' else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun p _ => ?_)
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hne : (p : ℕ) * m' + (i : ℕ) ≠ P * m' + (e : ℕ) := by
        intro h
        have hh := hrow_lt p i
        omega
      rw [if_neg hne]
    have h2 : (∑ e' : Fin c,
        if P * m' + (e' : ℕ) = P * m' + (e : ℕ) then Lext e' j else 0) = Lext e j := by
      refine (Finset.sum_eq_single e ?_ ?_).trans ?_
      · intro e' _ hne
        have hne' : P * m' + (e' : ℕ) ≠ P * m' + (e : ℕ) := by
          intro h
          apply hne
          refine Fin.ext ?_
          omega
        rw [if_neg hne']
      · intro h
        exact absurd (Finset.mem_univ e) h
      · simp
    have hbody : Lf (P * m' + (e : ℕ)) j
        = beta * (∑ p : Fin P, ∑ i : Fin m',
            if (p : ℕ) * m' + (i : ℕ) = P * m' + (e : ℕ) then
              (∑ i' : Fin (sz p), if col p i' = j then W p i i' else 0) else 0)
          + (∑ e' : Fin c, if P * m' + (e' : ℕ) = P * m' + (e : ℕ) then Lext e' j else 0) := rfl
    rw [hbody, h1, h2]
    ring
  have hbLfE : ∀ (e : Fin c), bLf (P * m' + (e : ℕ)) = bext e := by
    intro e
    have h1 : (∑ p : Fin P, ∑ i : Fin m',
        if (p : ℕ) * m' + (i : ℕ) = P * m' + (e : ℕ) then b p i else 0) = 0 := by
      refine Finset.sum_eq_zero (fun p _ => ?_)
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hne : (p : ℕ) * m' + (i : ℕ) ≠ P * m' + (e : ℕ) := by
        intro h
        have hh := hrow_lt p i
        omega
      rw [if_neg hne]
    have h2 : (∑ e' : Fin c,
        if P * m' + (e' : ℕ) = P * m' + (e : ℕ) then bext e' else 0) = bext e := by
      refine (Finset.sum_eq_single e ?_ ?_).trans ?_
      · intro e' _ hne
        have hne' : P * m' + (e' : ℕ) ≠ P * m' + (e : ℕ) := by
          intro h
          apply hne
          refine Fin.ext ?_
          omega
        rw [if_neg hne']
      · intro h
        exact absurd (Finset.mem_univ e) h
      · simp
    have hbody : bLf (P * m' + (e : ℕ))
        = beta * (∑ p : Fin P, ∑ i : Fin m',
            if (p : ℕ) * m' + (i : ℕ) = P * m' + (e : ℕ) then b p i else 0)
          + (∑ e' : Fin c, if P * m' + (e' : ℕ) = P * m' + (e : ℕ) then bext e' else 0) := rfl
    rw [hbody, h1, h2]
    ring
  have hactf : ∀ (x : Fin n → ℝ) (p : Fin P) (i : Fin m'),
      (∑ j : Fin n, Lf ((p : ℕ) * m' + (i : ℕ)) j * x j)
        = beta * (∑ i' : Fin (sz p), W p i i' * x (col p i')) := by
    intro x p i
    calc (∑ j : Fin n, Lf ((p : ℕ) * m' + (i : ℕ)) j * x j)
        = ∑ j : Fin n,
            beta * ((∑ i' : Fin (sz p), (if col p i' = j then W p i i' else 0)) * x j) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [hLf p i j]
            ring
      _ = beta * ∑ j : Fin n,
            (∑ i' : Fin (sz p), (if col p i' = j then W p i i' else 0)) * x j := by
            rw [Finset.mul_sum]
      _ = beta * ∑ j : Fin n,
            ∑ i' : Fin (sz p), (if col p i' = j then W p i i' else 0) * x j := by
            congr 1
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul]
      _ = beta * ∑ i' : Fin (sz p),
            ∑ j : Fin n, (if col p i' = j then W p i i' else 0) * x j := by
            congr 1
            rw [Finset.sum_comm]
      _ = beta * ∑ i' : Fin (sz p), W p i i' * x (col p i') := by
            congr 1
            refine Finset.sum_congr rfl (fun i' _ => ?_)
            have hcongr : (∑ j : Fin n, (if col p i' = j then W p i i' else 0) * x j)
                = ∑ j : Fin n, (if col p i' = j then W p i i' * x j else 0) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              by_cases h : col p i' = j
              · simp [h]
              · simp [h]
            rw [hcongr]
            refine (Finset.sum_eq_single (col p i') ?_ ?_).trans ?_
            · intro j _ hj
              rw [if_neg (fun h => hj h.symm)]
            · intro h
              exact absurd (Finset.mem_univ (col p i')) h
            · simp
  have hactEf : ∀ (x : Fin n → ℝ) (e : Fin c),
      (∑ j : Fin n, Lf (P * m' + (e : ℕ)) j * x j) = ∑ j : Fin n, Lext e j * x j := by
    intro x e
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hLfE e j]
  have hpair0 : ∀ (I : Finset (Fin (P * m' + c))), I ∈ admissibleIdx L bL →
      ∀ (p : Fin P) (i j : Fin m'),
        (∃ r : Fin (P * m' + c), r ∈ I ∧ (r : ℕ) = (p : ℕ) * m' + (i : ℕ)) →
        (∃ r' : Fin (P * m' + c), r' ∈ I ∧ (r' : ℕ) = (p : ℕ) * m' + (j : ℕ)) →
        i ≠ j → ((W p) i, b p i) ≠ -((W p) j, b p j) := by
    intro I hI p i j hri hrj hij hcon
    have hIadm : ∀ a ∈ I, ∀ a' ∈ I, a ≠ a' → (L a, bL a) ≠ -(L a', bL a') := by
      have h := hI
      simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at h
      exact h.2
    obtain ⟨r, hrI, hr⟩ := hri
    obtain ⟨r', hr'I, hr'⟩ := hrj
    have hW : W p i = - W p j := by
      have h := congrArg Prod.fst hcon
      simpa using h
    have hb : b p i = - b p j := by
      have h := congrArg Prod.snd hcon
      simpa using h
    have hWpt : ∀ i' : Fin (sz p), W p i i' = - W p j i' := by
      intro i'
      have h := congrArg (fun f : Fin (sz p) → ℝ => f i') hW
      simpa using h
    have hne : r ≠ r' := by
      intro h
      apply hij
      have hv : (p : ℕ) * m' + (i : ℕ) = (p : ℕ) * m' + (j : ℕ) := by
        rw [← hr, ← hr', h]
      exact (hinj p p i j hv).2
    refine (hIadm r hrI r' hr'I hne) ?_
    refine Prod.ext ?_ ?_
    · funext t
      change Lf ((r : ℕ)) t = - Lf ((r' : ℕ)) t
      rw [hr, hr', hLf p i t, hLf p j t]
      have hS : (∑ i' : Fin (sz p), if col p i' = t then W p j i' else 0)
          = - (∑ i' : Fin (sz p), if col p i' = t then W p i i' else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i' _ => ?_)
        by_cases hc : col p i' = t
        · rw [if_pos hc, if_pos hc, hWpt i']
          ring
        · rw [if_neg hc, if_neg hc]
          ring
      rw [hS]
      ring
    · change bLf ((r : ℕ)) = - bLf ((r' : ℕ))
      rw [hr, hr', hbLf p i, hbLf p j, hb]
      ring
  have hact : ∀ (r : Fin (P * m' + c)) (p : Fin P) (i : Fin m'),
      (r : ℕ) = (p : ℕ) * m' + (i : ℕ) → ∀ x : Fin n → ℝ,
        (∑ j : Fin n, L r j * x j)
          = beta * (∑ i' : Fin (sz p), W p i i' * x (col p i')) := by
    intro r p i hr x
    have h1 : ∀ j : Fin n, L r j = Lf ((p : ℕ) * m' + (i : ℕ)) j := by
      intro j
      change Lf ((r : ℕ)) j = Lf ((p : ℕ) * m' + (i : ℕ)) j
      rw [hr]
    calc (∑ j : Fin n, L r j * x j)
        = ∑ j : Fin n, Lf ((p : ℕ) * m' + (i : ℕ)) j * x j := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [h1 j]
      _ = beta * (∑ i' : Fin (sz p), W p i i' * x (col p i')) := hactf x p i
  have hzero : ∀ (r : Fin (P * m' + c)) (p : Fin P) (i : Fin m'),
      (r : ℕ) = (p : ℕ) * m' + (i : ℕ) → ∀ j : Fin n,
        (∀ i' : Fin (sz p), col p i' ≠ j) → L r j = 0 := by
    intro r p i hr j hj
    have h1 : L r j = Lf ((p : ℕ) * m' + (i : ℕ)) j := by
      change Lf ((r : ℕ)) j = Lf ((p : ℕ) * m' + (i : ℕ)) j
      rw [hr]
    have h2 : Lf ((p : ℕ) * m' + (i : ℕ)) j = 0 := by
      rw [hLf p i j]
      have h3 : (∑ i' : Fin (sz p), (if col p i' = j then W p i i' else 0)) = 0 := by
        refine Finset.sum_eq_zero (fun i' _ => ?_)
        rw [if_neg (hj i')]
      rw [h3, mul_zero]
    rw [h1, h2]
  have hactE : ∀ (r : Fin (P * m' + c)) (e : Fin c), (r : ℕ) = P * m' + (e : ℕ) →
      ∀ x : Fin n → ℝ, (∑ j : Fin n, L r j * x j) = ∑ j : Fin n, Lext e j * x j := by
    intro r e hr x
    have h1 : ∀ j : Fin n, L r j = Lf (P * m' + (e : ℕ)) j := by
      intro j
      change Lf ((r : ℕ)) j = Lf (P * m' + (e : ℕ)) j
      rw [hr]
    calc (∑ j : Fin n, L r j * x j)
        = ∑ j : Fin n, Lf (P * m' + (e : ℕ)) j * x j := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [h1 j]
      _ = ∑ j : Fin n, Lext e j * x j := hactEf x e
  have hzeroE : ∀ (r : Fin (P * m' + c)), (∃ e : Fin c, (r : ℕ) = P * m' + (e : ℕ)) →
      ∀ (p : Fin P) (i' : Fin (sz p)), L r (col p i') = 0 := by
    intro r hre p i'
    obtain ⟨e, he⟩ := hre
    have h1 : L r (col p i') = Lf (P * m' + (e : ℕ)) (col p i') := by
      change Lf ((r : ℕ)) (col p i') = Lf (P * m' + (e : ℕ)) (col p i')
      rw [he]
    rw [h1, hLfE e (col p i'), hoff e p i']
  have hpair : ∀ (I : Finset (Fin (P * m' + c))), I ∈ admissibleIdx L bL →
      ∀ (p : Fin P) (i j : Fin m') (r r' : Fin (P * m' + c)),
        (r : ℕ) = (p : ℕ) * m' + (i : ℕ) → (r' : ℕ) = (p : ℕ) * m' + (j : ℕ) →
        r ∈ I → r' ∈ I → i ≠ j → ((W p) i, b p i) ≠ -((W p) j, b p j) := by
    intro I hI p i j r r' hr hr' hrI hr'I hij hcon
    exact hpair0 I hI p i j ⟨r, hrI, hr⟩ ⟨r', hr'I, hr'⟩ hij hcon

  refine ⟨L, bL, ?_, ?_, ?_, ?_⟩
  · intro x p i
    change (∑ j : Fin n, Lf ((p : ℕ) * m' + (i : ℕ)) j * x j) + bLf ((p : ℕ) * m' + (i : ℕ))
      = beta * ((∑ i' : Fin (sz p), W p i i' * x (col p i')) + b p i)
    have hsum : (∑ j : Fin n, Lf ((p : ℕ) * m' + (i : ℕ)) j * x j)
        = beta * (∑ i' : Fin (sz p), W p i i' * x (col p i')) := by
      calc (∑ j : Fin n, Lf ((p : ℕ) * m' + (i : ℕ)) j * x j)
          = ∑ j : Fin n,
              beta * ((∑ i' : Fin (sz p), (if col p i' = j then W p i i' else 0)) * x j) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [hLf p i j]
              ring
        _ = beta * ∑ j : Fin n,
              (∑ i' : Fin (sz p), (if col p i' = j then W p i i' else 0)) * x j := by
              rw [Finset.mul_sum]
        _ = beta * ∑ j : Fin n,
              ∑ i' : Fin (sz p), (if col p i' = j then W p i i' else 0) * x j := by
              congr 1
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [Finset.sum_mul]
        _ = beta * ∑ i' : Fin (sz p),
              ∑ j : Fin n, (if col p i' = j then W p i i' else 0) * x j := by
              congr 1
              rw [Finset.sum_comm]
        _ = beta * ∑ i' : Fin (sz p), W p i i' * x (col p i') := by
              congr 1
              refine Finset.sum_congr rfl (fun i' _ => ?_)
              have hcongr : (∑ j : Fin n, (if col p i' = j then W p i i' else 0) * x j)
                  = ∑ j : Fin n, (if col p i' = j then W p i i' * x j else 0) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                by_cases h : col p i' = j
                · simp [h]
                · simp [h]
              rw [hcongr]
              refine (Finset.sum_eq_single (col p i') ?_ ?_).trans ?_
              · intro j _ hj
                rw [if_neg (fun h => hj h.symm)]
              · intro h
                exact absurd (Finset.mem_univ (col p i')) h
              · simp
    rw [hsum, hbLf]
    ring
  · intro x e
    change (∑ j : Fin n, Lf (P * m' + (e : ℕ)) j * x j) + bLf (P * m' + (e : ℕ))
      = (∑ j : Fin n, Lext e j * x j) + bext e
    have hsum : (∑ j : Fin n, Lf (P * m' + (e : ℕ)) j * x j)
        = ∑ j : Fin n, Lext e j * x j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hLfE e j]
    rw [hsum, hbLfE]
  · intro I hI p
    simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro i hi j hj hij hcon
    exact hpair0 I hI p i j ⟨_, hi.2, rfl⟩ ⟨_, hj.2, rfl⟩ hij hcon
  · intro Irows J0 gamma delta hg hd hJ hb hc'
    exact statopia_math_node_284792745_c5faf215 P c n sz m' col W b Lext beta hbeta hm'
      hcol hdisj L bL hact hzero hactE hzeroE hpair Irows J0 gamma delta hg hd hJ hb hc'
  /- @proof-region region.target-node.session.5d8acd3daea53504 end -/

end Statlib.Imported

