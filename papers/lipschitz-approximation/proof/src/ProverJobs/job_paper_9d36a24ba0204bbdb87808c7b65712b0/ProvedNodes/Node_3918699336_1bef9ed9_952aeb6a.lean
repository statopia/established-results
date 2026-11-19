import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1327161184_6dfa0189_37b3c5ba
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2800177813_2d5ba7f3_eb58a701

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
theorem statopia_math_node_3918699336_1bef9ed9 : ∀ (P c n : ℕ) (sz : Fin P → ℕ) (m' : ℕ)
    (col : (p : Fin P) → Fin (sz p) → Fin n)
    (W : (p : Fin P) → Matrix (Fin m') (Fin (sz p)) ℝ)
    (b : (p : Fin P) → Fin m' → ℝ)
    (Lext : Matrix (Fin c) (Fin n) ℝ)
    (bext : Fin c → ℝ)
    (beta : ℝ) (hbeta : 0 < beta) (hm' : 0 < m')
    (hcol : ∀ p : Fin P, Function.Injective (col p))
    (hdisj : ∀ p p' : Fin P, p ≠ p' →
      Disjoint (col p '' (Finset.univ : Finset (Fin (sz p))))
        (col p' '' (Finset.univ : Finset (Fin (sz p'))))),
    let row : Fin P → Fin m' → Fin (P * m' + c) := fun p i =>
      ⟨(p : ℕ) * m' + (i : ℕ), by
        have h1 : (p : ℕ) + 1 ≤ P := p.isLt
        have h2 : (i : ℕ) < m' := i.isLt
        calc (p : ℕ) * m' + (i : ℕ) < (p : ℕ) * m' + m' := Nat.add_lt_add_left h2 _
          _ = ((p : ℕ) + 1) * m' := by ring
          _ ≤ P * m' := Nat.mul_le_mul_right m' h1
          _ ≤ P * m' + c := Nat.le_add_right _ _⟩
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
        ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I))
          ∈ admissibleIdx (W p) (b p)) ∧
      (∀ (Irows : Finset (Finset (Fin n)))
        (J0 : (p : Fin P) → Finset (Finset (Fin (sz p)))) (gamma delta : ℝ),
        (∀ J ∈ Irows, ∀ p : Fin P,
          ((Finset.univ : Finset (Fin (sz p))).filter (fun i => col p i ∈ J)) ∈ J0 p) →
        (∀ p : Fin P, ssnpNorm (admissibleIdx (W p) (b p)) (J0 p) (W p) ≤ gamma) →
        (∀ J ∈ Irows,
          opNormSpectral (Lext.submatrix (fun e : Fin c => e) (fun j : ↥J => (j : Fin n)))
            ≤ delta) →
        ssnpNorm (admissibleIdx L bL) Irows L ≤ Real.sqrt (delta ^ 2 + (beta * gamma) ^ 2)) := by
  /- @proof-region region.target-node.session.94e3ab3d3892c9ab begin -/
  intro P c n sz m' col W b Lext bext beta hbeta hm' hcol hdisj
  classical
  have hrow_blk : ∀ (p : Fin P) (i : Fin m'), (p : ℕ) * m' + (i : ℕ) < P * m' := by
    intro p i
    calc (p : ℕ) * m' + (i : ℕ) < (p : ℕ) * m' + m' := Nat.add_lt_add_left i.isLt _
      _ = ((p : ℕ) + 1) * m' := (Nat.succ_mul (p : ℕ) m').symm
      _ ≤ P * m' := Nat.mul_le_mul_right m' (Nat.succ_le_of_lt p.isLt)
  have hrow_lt : ∀ (p : Fin P) (i : Fin m'), (p : ℕ) * m' + (i : ℕ) < P * m' + c :=
    fun p i => lt_of_lt_of_le (hrow_blk p i) (Nat.le_add_right _ c)
  have hextra_lt : ∀ e : Fin c, P * m' + (e : ℕ) < P * m' + c :=
    fun e => Nat.add_lt_add_left e.isLt (P * m')
  let row : (p : Fin P) → Fin m' → Fin (P * m' + c) := fun p i => ⟨_, hrow_lt p i⟩
  let extra : Fin c → Fin (P * m' + c) := fun e => ⟨_, hextra_lt e⟩
  have hdiv : ∀ (p : Fin P) (i : Fin m'), ((p : ℕ) * m' + (i : ℕ)) / m' = (p : ℕ) := by
    intro p i
    rw [Nat.add_comm ((p : ℕ) * m') (i : ℕ), Nat.mul_comm (p : ℕ) m',
      Nat.add_mul_div_left (i : ℕ) (p : ℕ) hm', Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hmod : ∀ (p : Fin P) (i : Fin m'), ((p : ℕ) * m' + (i : ℕ)) % m' = (i : ℕ) := by
    intro p i
    rw [Nat.add_comm ((p : ℕ) * m') (i : ℕ), Nat.mul_comm (p : ℕ) m',
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hdiv_lt : ∀ (r : Fin (P * m' + c)), (r : ℕ) < P * m' → (r : ℕ) / m' < P :=
    fun r h => Nat.div_lt_of_lt_mul (lt_of_lt_of_le h (le_of_eq (Nat.mul_comm P m')))
  let blk : (p : Fin P) → Fin m' → Fin n → ℝ := fun p i j =>
    if hj : ∃ i' : Fin (sz p), col p i' = j then W p i (Classical.choose hj) else 0
  let L : Matrix (Fin (P * m' + c)) (Fin n) ℝ := fun r j =>
    if h : (r : ℕ) < P * m' then
      beta * blk ⟨(r : ℕ) / m', hdiv_lt r h⟩ ⟨(r : ℕ) % m', Nat.mod_lt _ hm'⟩ j
    else Lext ⟨(r : ℕ) - P * m', by omega⟩ j
  let bL : Fin (P * m' + c) → ℝ := fun r =>
    if h : (r : ℕ) < P * m' then
      beta * b ⟨(r : ℕ) / m', hdiv_lt r h⟩ ⟨(r : ℕ) % m', Nat.mod_lt _ hm'⟩
    else bext ⟨(r : ℕ) - P * m', by omega⟩
  have hLrow : ∀ (p : Fin P) (i : Fin m') (j : Fin n), L (row p i) j = beta * blk p i j := by
    intro p i j
    have hlt : ((row p i : Fin (P * m' + c)) : ℕ) < P * m' := hrow_blk p i
    have h1 : (⟨((row p i : Fin (P * m' + c)) : ℕ) / m',
        hdiv_lt (row p i) hlt⟩ : Fin P) = p := Fin.ext (hdiv p i)
    have h2 : (⟨((row p i : Fin (P * m' + c)) : ℕ) % m',
        Nat.mod_lt _ hm'⟩ : Fin m') = i := Fin.ext (hmod p i)
    dsimp only [L]
    rw [dif_pos hlt, h1, h2]
  have hbrow : ∀ (p : Fin P) (i : Fin m'), bL (row p i) = beta * (b p) i := by
    intro p i
    have hlt : ((row p i : Fin (P * m' + c)) : ℕ) < P * m' := hrow_blk p i
    have h1 : (⟨((row p i : Fin (P * m' + c)) : ℕ) / m',
        hdiv_lt (row p i) hlt⟩ : Fin P) = p := Fin.ext (hdiv p i)
    have h2 : (⟨((row p i : Fin (P * m' + c)) : ℕ) % m',
        Nat.mod_lt _ hm'⟩ : Fin m') = i := Fin.ext (hmod p i)
    dsimp only [bL]
    rw [dif_pos hlt, h1, h2]
  have hblk_val : ∀ (p : Fin P) (i : Fin m') (i' : Fin (sz p)),
      blk p i (col p i') = W p i i' := by
    intro p i i'
    have hex : ∃ i'' : Fin (sz p), col p i'' = col p i' := ⟨i', rfl⟩
    dsimp only [blk]
    rw [dif_pos hex]
    congr 1
    exact hcol p (Classical.choose_spec hex)
  have hblk_zero : ∀ (p : Fin P) (i : Fin m') (j : Fin n),
      (∀ i' : Fin (sz p), col p i' ≠ j) → blk p i j = 0 := by
    intro p i j hj
    have hno : ¬ ∃ i' : Fin (sz p), col p i' = j := by
      rintro ⟨i'', hi⟩
      exact hj i'' hi
    dsimp only [blk]
    rw [dif_neg hno]
  have hLrow_zero : ∀ (p : Fin P) (i : Fin m') (j : Fin n),
      (∀ i' : Fin (sz p), col p i' ≠ j) → L (row p i) j = 0 := by
    intro p i j hj
    rw [hLrow p i j, hblk_zero p i j hj, mul_zero]
  have hLextra : ∀ (e : Fin c) (j : Fin n), L (extra e) j = Lext e j := by
    intro e j
    have hval : ((extra e : Fin (P * m' + c)) : ℕ) = P * m' + (e : ℕ) := rfl
    have hge : ¬ ((extra e : Fin (P * m' + c)) : ℕ) < P * m' := by
      rw [hval]
      exact Nat.not_lt.mpr (Nat.le_add_right _ _)
    have hsub : ((extra e : Fin (P * m' + c)) : ℕ) - P * m' = (e : ℕ) := by
      rw [hval]
      omega
    dsimp only [L]
    rw [dif_neg hge]
    congr 1
    exact Fin.ext hsub
  have hadm : ∀ I ∈ admissibleIdx L bL, ∀ p : Fin P,
      ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)) ∈
        admissibleIdx (W p) (b p) := by
    intro I hI p
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun y _ => Finset.mem_univ y), ?_⟩
    intro i hi i' hi' hne hneg
    have hri : row p i ∈ I := (Finset.mem_filter.mp hi).2
    have hri' : row p i' ∈ I := (Finset.mem_filter.mp hi').2
    have hcond := (Finset.mem_filter.mp hI).2
    have hrow_ne : row p i ≠ row p i' := by
      intro h
      apply hne
      have hv : (p : ℕ) * m' + (i : ℕ) = (p : ℕ) * m' + (i' : ℕ) :=
        congrArg (fun r : Fin (P * m' + c) => (r : ℕ)) h
      exact Fin.ext (by omega)
    have hW : (W p) i = -((W p) i') := congrArg Prod.fst hneg
    have hb' : b p i = -(b p i') := congrArg Prod.snd hneg
    have hrow_neg : (L (row p i), bL (row p i)) = (-(L (row p i')), -(bL (row p i'))) := by
      refine Prod.ext ?_ ?_
      · funext j
        show L (row p i) j = -(L (row p i') j)
        by_cases hj : ∃ i'' : Fin (sz p), col p i'' = j
        · obtain ⟨i'', rfl⟩ := hj
          rw [hLrow p i (col p i''), hLrow p i' (col p i''), hblk_val p i i'',
            hblk_val p i' i'']
          simp only [hW, Pi.neg_apply]
          ring
        · push_neg at hj
          rw [hLrow_zero p i j hj, hLrow_zero p i' j hj, neg_zero]
      · show bL (row p i) = -(bL (row p i'))
        rw [hbrow p i, hbrow p i', hb']
        ring
    exact hcond (row p i) hri (row p i') hri' hrow_ne hrow_neg
  refine ⟨L, bL, ?_, ?_, ?_, ?_⟩
  · intro x p i
    have hsum_all : (∑ j : Fin n, blk p i j * x j) =
        ∑ j ∈ (Finset.univ.image (col p)), blk p i j * x j := by
      refine (Finset.sum_subset (s₁ := Finset.univ.image (col p))
        (s₂ := (Finset.univ : Finset (Fin n))) (fun y _ => Finset.mem_univ y) ?_).symm
      intro j _ hj
      simp only [hblk_zero p i j
        (fun i' hi => hj (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', hi⟩)), zero_mul]
    have hsum_image : (∑ j ∈ (Finset.univ.image (col p)), blk p i j * x j) =
        ∑ i' : Fin (sz p), W p i i' * x (col p i') := by
      have hinj : Set.InjOn (col p) ↑(Finset.univ : Finset (Fin (sz p))) :=
        fun a _ b _ hab => hcol p hab
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl (fun i' _ => by rw [hblk_val p i i'])
    have hsum1 : (∑ j : Fin n, L (row p i) j * x j) =
        beta * (∑ j : Fin n, blk p i j * x j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [hLrow p i j]; ring)
    have hmain : (∑ j : Fin n, L (row p i) j * x j) =
        beta * (∑ i' : Fin (sz p), W p i i' * x (col p i')) := by
      rw [hsum1, hsum_all, hsum_image]
    rw [hmain, hbrow p i]
    ring
  · intro x e
    have hbx : bL (extra e) = bext e := by
      have hval : ((extra e : Fin (P * m' + c)) : ℕ) = P * m' + (e : ℕ) := rfl
      have hge : ¬ ((extra e : Fin (P * m' + c)) : ℕ) < P * m' := by
        rw [hval]
        exact Nat.not_lt.mpr (Nat.le_add_right _ _)
      have hsub : ((extra e : Fin (P * m' + c)) : ℕ) - P * m' = (e : ℕ) := by
        rw [hval]
        omega
      dsimp only [bL]
      rw [dif_neg hge]
      congr 1
      exact Fin.ext hsub
    have hsum : (∑ j : Fin n, L (extra e) j * x j) = ∑ j : Fin n, Lext e j * x j :=
      Finset.sum_congr rfl (fun j _ => by rw [hLextra e j])
    rw [hsum, hbx]
  · exact hadm
  · intro Irows J0 gamma delta hcolJ hgamma hdelta
    exact statopia_math_node_1327161184_6dfa0189 P c n sz m' col W b Lext beta hbeta hcol hdisj
      L bL (fun p i i' => by rw [hLrow p i (col p i'), hblk_val p i i'])
      hLrow_zero hLextra hadm Irows J0 gamma delta hcolJ hgamma hdelta
  /- @proof-region region.target-node.session.94e3ab3d3892c9ab end -/

end Statlib.Imported

