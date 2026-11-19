import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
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
theorem statopia_math_node_981800461_016ac316 : ∀ (m m' P c n : ℕ) (W : Matrix (Fin m') (Fin m) ℝ) (b : Fin m' → ℝ) (β : ℝ)
    (hβ : 0 < β) (hm' : 0 < m') (hc : c ≤ 1) (hmP : m * P + c ≤ n),
    ∃ (L : Matrix (Fin (P * m' + c)) (Fin n) ℝ) (bL : Fin (P * m' + c) → ℝ),
      (∀ (x : Fin n → ℝ) (p : Fin P) (i : Fin m'),
        (∑ j : Fin n,
            L ⟨(p : ℕ) * m' + (i : ℕ), by
                have hle : ((p : ℕ) + 1) * m' ≤ P * m' :=
                  Nat.mul_le_mul (Nat.succ_le_of_lt p.isLt) (le_refl m')
                have heq : ((p : ℕ) + 1) * m' = (p : ℕ) * m' + m' := Nat.succ_mul _ _
                omega⟩ j * x j)
          + bL ⟨(p : ℕ) * m' + (i : ℕ), by
                have hle : ((p : ℕ) + 1) * m' ≤ P * m' :=
                  Nat.mul_le_mul (Nat.succ_le_of_lt p.isLt) (le_refl m')
                have heq : ((p : ℕ) + 1) * m' = (p : ℕ) * m' + m' := Nat.succ_mul _ _
                omega⟩
        = β * ((∑ i' : Fin m,
            W i i' * x ⟨(p : ℕ) * m + (i' : ℕ), by
                have hle : ((p : ℕ) + 1) * m ≤ P * m :=
                  Nat.mul_le_mul (Nat.succ_le_of_lt p.isLt) (le_refl m)
                have heq : ((p : ℕ) + 1) * m = (p : ℕ) * m + m := Nat.succ_mul _ _
                have hcomm : P * m = m * P := Nat.mul_comm _ _
                omega⟩) + b i))
      ∧ (∀ (hc1 : 1 ≤ c) (x : Fin n → ℝ),
          (∑ j : Fin n,
              L ⟨P * m', Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one hc1)⟩ j * x j)
            + bL ⟨P * m', Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one hc1)⟩
            = x ⟨m * P,
                Nat.lt_of_lt_of_le
                  (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one hc1)) hmP⟩)
      ∧ (∀ (x : Fin n → ℝ) (r : Fin (P * m' + c)), P * m' < (r : ℕ) →
          (∑ j : Fin n, L r j * x j) + bL r = 0)
      ∧ (∀ I ∈ admissibleIdx L bL, ∀ p : Fin P,
          ((Finset.univ : Finset (Fin m')).filter
              (fun i : Fin m' => (⟨(p : ℕ) * m' + (i : ℕ), by
                have hle : ((p : ℕ) + 1) * m' ≤ P * m' :=
                  Nat.mul_le_mul (Nat.succ_le_of_lt p.isLt) (le_refl m')
                have heq : ((p : ℕ) + 1) * m' = (p : ℕ) * m' + m' := Nat.succ_mul _ _
                omega⟩ : Fin (P * m' + c)) ∈ I)) ∈ admissibleIdx W b)
      ∧ (∀ (Irows : Finset (Finset (Fin n))) (J0 : Finset (Finset (Fin m))),
          (∀ J ∈ Irows, ∀ p : Fin P,
            ((Finset.univ : Finset (Fin m)).filter
                (fun i : Fin m => (⟨(p : ℕ) * m + (i : ℕ), by
                  have hle : ((p : ℕ) + 1) * m ≤ P * m :=
                    Nat.mul_le_mul (Nat.succ_le_of_lt p.isLt) (le_refl m)
                  have heq : ((p : ℕ) + 1) * m = (p : ℕ) * m + m := Nat.succ_mul _ _
                  have hcomm : P * m = m * P := Nat.mul_comm _ _
                  omega⟩ : Fin n) ∈ J)) ∈ J0) →
          ssnpNorm (admissibleIdx L bL) Irows L ≤
            max 1 (β * ssnpNorm (admissibleIdx W b) J0 W)) := by
  /- @proof-region region.target-node.session.07019f41dee887a1 begin -/
  intro m m' P c n W b β hβ hm' hc hmP
  classical
  let bL : Fin (P * m' + c) → ℝ := fun r =>
    if hr : (r : ℕ) < P * m' then β * b ⟨(r : ℕ) % m', Nat.mod_lt _ hm'⟩ else 0
  let L : Matrix (Fin (P * m' + c)) (Fin n) ℝ := fun r j =>
    if hr : (r : ℕ) < P * m' then
      (if hj : (j : ℕ) < m * P then
        (if (r : ℕ) / m' = (j : ℕ) / m then
          β * W ⟨(r : ℕ) % m', Nat.mod_lt _ hm'⟩
            ⟨(j : ℕ) % m, Nat.mod_lt _ (by
              rcases Nat.eq_zero_or_pos m with h | h
              · rw [h, Nat.zero_mul] at hj
                exact absurd hj (Nat.not_lt_zero _)
              · exact h)⟩
        else 0)
      else 0)
    else (if (r : ℕ) = P * m' ∧ (j : ℕ) = m * P then (1 : ℝ) else 0)
  have hrowcnt : ∀ (q : Fin P) (k : Fin m'), (q:ℕ) * m' + (k:ℕ) < P * m' + c := by
    intro q k
    have h1 : (q:ℕ) * m' + m' ≤ P * m' := by
      simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using
        Nat.mul_le_mul_right m' (Nat.succ_le_of_lt q.isLt)
    have h2 : (q:ℕ) * m' + (k:ℕ) < (q:ℕ) * m' + m' := Nat.add_lt_add_left k.isLt _
    omega
  have h6 : ∀ I ∈ admissibleIdx L bL, ∀ p : Fin P,
      (Finset.univ.filter (fun i : Fin m' =>
        (⟨(p:ℕ) * m' + (i:ℕ), hrowcnt p i⟩ : Fin (P * m' + c)) ∈ I)) ∈ admissibleIdx W b := by
    intro I hI p
    have hrowlt : ∀ (q : Fin P) (k : Fin m'),
        ((⟨(q:ℕ) * m' + (k:ℕ), hrowcnt q k⟩ : Fin (P * m' + c)) : ℕ) < P * m' := by
      intro q k
      show (q:ℕ) * m' + (k:ℕ) < P * m'
      have h1 : (q:ℕ) * m' + m' ≤ P * m' := by
        simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using
          Nat.mul_le_mul_right m' (Nat.succ_le_of_lt q.isLt)
      have h2 : (q:ℕ) * m' + (k:ℕ) < (q:ℕ) * m' + m' := Nat.add_lt_add_left k.isLt _
      omega
    have hrowdiv : ∀ (q : Fin P) (k : Fin m'),
        ((⟨(q:ℕ) * m' + (k:ℕ), hrowcnt q k⟩ : Fin (P * m' + c)) : ℕ) / m' = q := by
      intro q k
      show ((q:ℕ) * m' + (k:ℕ)) / m' = q
      rw [Nat.mul_comm (q:ℕ) m', Nat.mul_add_div hm', Nat.div_eq_of_lt k.isLt, Nat.add_zero]
    have hrowmod : ∀ (q : Fin P) (k : Fin m'),
        ((⟨(q:ℕ) * m' + (k:ℕ), hrowcnt q k⟩ : Fin (P * m' + c)) : ℕ) % m' = (k:ℕ) := by
      intro q k
      show ((q:ℕ) * m' + (k:ℕ)) % m' = (k:ℕ)
      rw [Nat.mul_comm (q:ℕ) m', Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    have hbLval : ∀ (q : Fin P) (k : Fin m'),
        bL (⟨(q:ℕ) * m' + (k:ℕ), hrowcnt q k⟩ : Fin (P * m' + c)) = β * b k := by
      intro q k
      dsimp only [bL]
      rw [dif_pos (hrowlt q k)]
      refine congrArg (fun t : Fin m' => β * b t) ?_
      exact Fin.ext (hrowmod q k)
    have hadm : ∀ r ∈ I, ∀ r' ∈ I, r ≠ r' → (L r, bL r) ≠ -(L r', bL r') := by
      have h := hI
      simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at h
      exact h.2
    have hLzero : ∀ (k : Fin m') (t : Fin n), ¬ ((t:ℕ) < m * P ∧ (t:ℕ) / m = p) →
        L (⟨(p:ℕ) * m' + (k:ℕ), hrowcnt p k⟩ : Fin (P * m' + c)) t = 0 := by
      intro k t ht
      dsimp only [L]
      rw [dif_pos (hrowlt p k)]
      by_cases h1 : (t:ℕ) < m * P
      · rw [dif_pos h1]
        refine if_neg ?_
        intro hc
        exact ht ⟨h1, hc.symm.trans (hrowdiv p k)⟩
      · exact dif_neg h1
    have hLval : ∀ (k : Fin m') (t : Fin n), (t:ℕ) < m * P → (t:ℕ) / m = p → (hpos : 0 < m) →
        L (⟨(p:ℕ) * m' + (k:ℕ), hrowcnt p k⟩ : Fin (P * m' + c)) t
          = β * W k ⟨(t:ℕ) % m, Nat.mod_lt _ hpos⟩ := by
      intro k t h1 h2 hpos
      have hfirst : (⟨((⟨(p:ℕ) * m' + (k:ℕ), hrowcnt p k⟩ : Fin (P * m' + c)) : ℕ) % m',
          Nat.mod_lt _ hm'⟩ : Fin m') = k := Fin.ext (hrowmod p k)
      dsimp only [L]
      rw [dif_pos (hrowlt p k), dif_pos h1]
      rw [if_pos (show ((⟨(p:ℕ) * m' + (k:ℕ), hrowcnt p k⟩ : Fin (P * m' + c)) : ℕ) / m'
        = (t:ℕ) / m from by rw [hrowdiv p k, h2])]
      refine congrArg (fun s : Fin m' => β * W s ⟨(t:ℕ) % m, Nat.mod_lt _ hpos⟩) ?_
      exact hfirst
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun x _ => Finset.mem_univ x), ?_⟩
    intro i hi j hj hij hcon
    have hiI : (⟨(p:ℕ) * m' + (i:ℕ), hrowcnt p i⟩ : Fin (P * m' + c)) ∈ I :=
      (Finset.mem_filter.mp hi).2
    have hjI : (⟨(p:ℕ) * m' + (j:ℕ), hrowcnt p j⟩ : Fin (P * m' + c)) ∈ I :=
      (Finset.mem_filter.mp hj).2
    have hne : (⟨(p:ℕ) * m' + (i:ℕ), hrowcnt p i⟩ : Fin (P * m' + c)) ≠
        (⟨(p:ℕ) * m' + (j:ℕ), hrowcnt p j⟩ : Fin (P * m' + c)) := by
      intro hEq
      have hv : (p:ℕ) * m' + (i:ℕ) = (p:ℕ) * m' + (j:ℕ) := by
        simpa using congrArg Fin.val hEq
      exact hij (Fin.ext (by omega))
    refine hadm _ hiI _ hjI hne ?_
    have hpoint : ∀ t : Fin n,
        L (⟨(p:ℕ) * m' + (i:ℕ), hrowcnt p i⟩ : Fin (P * m' + c)) t
          = -(L (⟨(p:ℕ) * m' + (j:ℕ), hrowcnt p j⟩ : Fin (P * m' + c)) t) := by
      intro t
      by_cases ht : ((t:ℕ) < m * P ∧ (t:ℕ) / m = p)
      · have hpos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, Nat.zero_mul] at ht
            exact absurd ht.1 (Nat.not_lt_zero _)
          · exact h
        rw [hLval i t ht.1 ht.2 hpos, hLval j t ht.1 ht.2 hpos]
        have hW : W i ⟨(t:ℕ) % m, Nat.mod_lt _ hpos⟩
            = -(W j ⟨(t:ℕ) % m, Nat.mod_lt _ hpos⟩) := by
          have h1 : W i = -(W j) := by simpa using congrArg Prod.fst hcon
          exact congrFun h1 _
        rw [hW]
        ring
      · rw [hLzero i t ht, hLzero j t ht, neg_zero]
    have hfun : L (⟨(p:ℕ) * m' + (i:ℕ), hrowcnt p i⟩ : Fin (P * m' + c))
        = -(L (⟨(p:ℕ) * m' + (j:ℕ), hrowcnt p j⟩ : Fin (P * m' + c))) := funext hpoint
    have hb2 : bL (⟨(p:ℕ) * m' + (i:ℕ), hrowcnt p i⟩ : Fin (P * m' + c))
        = -(bL (⟨(p:ℕ) * m' + (j:ℕ), hrowcnt p j⟩ : Fin (P * m' + c))) := by
      have hbs : b i = -(b j) := by simpa using congrArg Prod.snd hcon
      rw [hbLval p i, hbLval p j, hbs]
      ring
    exact Prod.ext hfun hb2
  refine ⟨L, bL, ?_, ?_, ?_, ?_, ?_⟩
  · intro x p i
    have hrowmem_lt : (p:ℕ) * m' + (i:ℕ) < P * m' := by
      have h1 : (p:ℕ) * m' + m' ≤ P * m' := by
        simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using
          Nat.mul_le_mul_right m' (Nat.succ_le_of_lt p.isLt)
      have h2 : (p:ℕ) * m' + (i:ℕ) < (p:ℕ) * m' + m' := Nat.add_lt_add_left i.isLt _
      omega
    have hrowmem : (p:ℕ) * m' + (i:ℕ) < P * m' + c := by omega
    have hblkmem : ∀ i' : Fin m, (p:ℕ) * m + (i':ℕ) < n := by
      intro i'
      have h1 : (p:ℕ) * m + m ≤ m * P := by
        have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt p.isLt)
        rw [Nat.mul_comm P m] at h
        simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using h
      have h2 : (p:ℕ) * m + (i':ℕ) < (p:ℕ) * m + m := Nat.add_lt_add_left i'.isLt _
      have h3 : m * P ≤ n := by omega
      omega
    have hblk_lt : ∀ i' : Fin m, (p:ℕ) * m + (i':ℕ) < m * P := by
      intro i'
      have h1 : (p:ℕ) * m + m ≤ m * P := by
        have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt p.isLt)
        rw [Nat.mul_comm P m] at h
        simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using h
      have h2 : (p:ℕ) * m + (i':ℕ) < (p:ℕ) * m + m := Nat.add_lt_add_left i'.isLt _
      omega
    show (∑ j : Fin n, L (⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c)) j * x j)
        + bL (⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c))
      = β * ((∑ i' : Fin m, W i i' * x (⟨(p:ℕ) * m + (i':ℕ), hblkmem i'⟩ : Fin n)) + b i)
    have hrowlt : ((⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c)) : ℕ) < P * m' := by
      simpa using hrowmem_lt
    have hdiv : ((⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c)) : ℕ) / m' = p := by
      show ((p:ℕ) * m' + (i:ℕ)) / m' = p
      rw [Nat.mul_comm (p:ℕ) m', Nat.mul_add_div hm', Nat.div_eq_of_lt i.isLt, Nat.add_zero]
    have hmod : ((⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c)) : ℕ) % m' = (i:ℕ) := by
      show ((p:ℕ) * m' + (i:ℕ)) % m' = (i:ℕ)
      rw [Nat.mul_comm (p:ℕ) m', Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    have hbL : bL (⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c)) = β * b i := by
      dsimp only [bL]
      rw [dif_pos hrowlt]
      refine congrArg (fun t : Fin m' => β * b t) ?_
      exact Fin.ext hmod
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have hLzero : ∀ j : Fin n,
          L (⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c)) j = 0 := by
        intro j
        dsimp only [L]
        rw [dif_pos hrowlt]
        refine dif_neg ?_
        rw [hm0, Nat.zero_mul]
        exact Nat.not_lt_zero _
      have hz : (∑ j : Fin n, L (⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c)) j * x j) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [hLzero j, zero_mul]
      haveI : IsEmpty (Fin m) := ⟨fun i' => by
        have h := i'.isLt
        omega⟩
      have hR : (∑ i' : Fin m, W i i' * x (⟨(p:ℕ) * m + (i':ℕ), hblkmem i'⟩ : Fin n)) = 0 := by
        rw [Finset.eq_empty_of_isEmpty (Finset.univ : Finset (Fin m)), Finset.sum_empty]
      rw [hz, hbL, hR]
      ring
    · have h0 : ∀ j : Fin n, ¬ ((j:ℕ) < m * P ∧ (j:ℕ) / m = p) →
            L (⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c)) j = 0 := by
        intro j hj
        dsimp only [L]
        rw [dif_pos hrowlt]
        by_cases hjp : (j:ℕ) < m * P
        · rw [dif_pos hjp]
          refine if_neg ?_
          intro hc
          exact hj ⟨hjp, hc.symm.trans hdiv⟩
        · exact dif_neg hjp
      have h1 : ∀ j : Fin n, (j:ℕ) < m * P → (j:ℕ) / m = p →
            L (⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c)) j
              = β * W i ⟨(j:ℕ) % m, Nat.mod_lt _ hmpos⟩ := by
        intro j hjp hq
        have hfirst : (⟨((⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c)) : ℕ) % m',
            Nat.mod_lt _ hm'⟩ : Fin m') = i := Fin.ext hmod
        dsimp only [L]
        rw [dif_pos hrowlt, dif_pos hjp]
        rw [if_pos (show ((⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c)) : ℕ) / m' = (j:ℕ) / m from by
          rw [hdiv, hq])]
        refine congrArg (fun t : Fin m' => β * W t ⟨(j:ℕ) % m, Nat.mod_lt _ hmpos⟩) ?_
        exact hfirst
      have hset : (Finset.univ.filter (fun j : Fin n => (j:ℕ) < m * P ∧ (j:ℕ) / m = p))
          = (Finset.univ : Finset (Fin m)).image
              (fun i' => ⟨(p:ℕ) * m + (i':ℕ), hblkmem i'⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hjlt, hjdiv⟩
          refine ⟨⟨(j:ℕ) % m, Nat.mod_lt _ hmpos⟩, ?_⟩
          have hjm : (p:ℕ) * m + (j:ℕ) % m = (j:ℕ) := by
            have hdm := Nat.div_add_mod (j:ℕ) m
            rw [hjdiv, Nat.mul_comm m (p:ℕ)] at hdm
            exact hdm
          exact Fin.ext hjm
        · rintro ⟨i', hi'⟩
          rw [← hi']
          exact ⟨hblk_lt i', by
            show ((p:ℕ) * m + (i':ℕ)) / m = p
            rw [Nat.mul_comm (p:ℕ) m, Nat.mul_add_div hmpos, Nat.div_eq_of_lt i'.isLt, Nat.add_zero]⟩
      have key : (∑ j : Fin n, L (⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c)) j * x j)
          = β * ∑ i' : Fin m, W i i' * x (⟨(p:ℕ) * m + (i':ℕ), hblkmem i'⟩ : Fin n) := by
        calc (∑ j : Fin n, L (⟨(p:ℕ) * m' + (i:ℕ), hrowmem⟩ : Fin (P * m' + c)) j * x j)
            = ∑ j ∈ (Finset.univ.filter (fun j : Fin n => (j:ℕ) < m * P ∧ (j:ℕ) / m = p)),
                β * (W i ⟨(j:ℕ) % m, Nat.mod_lt _ hmpos⟩ * x j) := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro j _
              by_cases h : ((j:ℕ) < m * P ∧ (j:ℕ) / m = p)
              · rw [if_pos h, h1 j h.1 h.2, mul_assoc]
              · rw [if_neg h, h0 j h, zero_mul]
          _ = β * ∑ j ∈ (Finset.univ.filter (fun j : Fin n => (j:ℕ) < m * P ∧ (j:ℕ) / m = p)),
                W i ⟨(j:ℕ) % m, Nat.mod_lt _ hmpos⟩ * x j := by
              rw [Finset.mul_sum]
          _ = β * ∑ i' : Fin m, W i i' * x (⟨(p:ℕ) * m + (i':ℕ), hblkmem i'⟩ : Fin n) := by
              congr 1
              rw [hset, Finset.sum_image (by
                intro a _ b _ hab
                have hh : (p:ℕ) * m + (a:ℕ) = (p:ℕ) * m + (b:ℕ) := by
                  simpa using congrArg Fin.val hab
                exact Fin.ext (by omega))]
              apply Finset.sum_congr rfl
              intro i' _
              have hcol : ((⟨(p:ℕ) * m + (i':ℕ), hblkmem i'⟩ : Fin n) : ℕ) % m = (i':ℕ) := by
                show ((p:ℕ) * m + (i':ℕ)) % m = (i':ℕ)
                rw [Nat.mul_comm (p:ℕ) m, Nat.mul_add_mod, Nat.mod_eq_of_lt i'.isLt]
              have hfirst2 : (⟨((⟨(p:ℕ) * m + (i':ℕ), hblkmem i'⟩ : Fin n) : ℕ) % m,
                  Nat.mod_lt _ hmpos⟩ : Fin m) = i' := Fin.ext hcol
              refine congrArg (fun t : Fin m =>
                W i t * x (⟨(p:ℕ) * m + (i':ℕ), hblkmem i'⟩ : Fin n)) ?_
              exact hfirst2
      rw [key, hbL]
      ring
  · intro hc1 x
    have hlt : ¬ ((P * m' : ℕ) < P * m') := lt_irrefl _
    have hPn : P * m' < P * m' + c := by omega
    have hmn : m * P < n := by omega
    show (∑ j : Fin n, L ⟨P * m', hPn⟩ j * x j) + bL ⟨P * m', hPn⟩ = x ⟨m * P, hmn⟩
    have hb : bL ⟨P * m', hPn⟩ = 0 := by
      dsimp only [bL]
      rw [dif_neg hlt]
    have hL0 : ∀ j : Fin n, (j : ℕ) ≠ m * P → L ⟨P * m', hPn⟩ j = 0 := by
      intro j hj
      have hcon : ¬ ((((⟨P * m', hPn⟩ : Fin (P * m' + c)) : ℕ) = P * m') ∧ ((j : ℕ) = m * P)) :=
        fun h => hj h.2
      dsimp only [L]
      rw [dif_neg hlt, if_neg hcon]
    have hL1 : L ⟨P * m', hPn⟩ ⟨m * P, hmn⟩ = 1 := by
      have hcon : ((((⟨P * m', hPn⟩ : Fin (P * m' + c)) : ℕ) = P * m') ∧
          (((⟨m * P, hmn⟩ : Fin n)) : ℕ) = m * P) := ⟨rfl, rfl⟩
      dsimp only [L]
      rw [dif_neg hlt, if_pos hcon]
    have hsum : (∑ j : Fin n, L ⟨P * m', hPn⟩ j * x j)
        = L ⟨P * m', hPn⟩ ⟨m * P, hmn⟩ * x ⟨m * P, hmn⟩ :=
      Finset.sum_eq_single (⟨m * P, hmn⟩ : Fin n)
        (fun j _ hjne => by
          have hjv : (j : ℕ) ≠ m * P := fun h => hjne (Fin.ext h)
          rw [hL0 j hjv, zero_mul])
        (fun hmem => absurd (Finset.mem_univ _) hmem)
    rw [hsum, hL1, one_mul, hb, add_zero]
  · intro x r hr
    have hr' : ¬ ((r : ℕ) < P * m') := by omega
    have hne : (r : ℕ) ≠ P * m' := by omega
    have hL : ∀ j : Fin n, L r j = 0 := by
      intro j
      dsimp only [L]
      rw [dif_neg hr']
      have hcon : ¬ ((r : ℕ) = P * m' ∧ (j : ℕ) = m * P) := fun h => hne h.1
      rw [if_neg hcon]
    have hb : bL r = 0 := by
      dsimp only [bL]
      rw [dif_neg hr']
    have hsum : (∑ j : Fin n, L r j * x j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hL j, zero_mul]
    rw [hsum, hb, add_zero]
  · exact h6
  · intro Irows J0 hJ
    have h1 : ∀ (p : Fin P) (i : Fin m') (r : Fin (P * m' + c)),
        (r : ℕ) = (p : ℕ) * m' + (i : ℕ) →
          ∀ (i' : Fin m) (j : Fin n), (j : ℕ) = (p : ℕ) * m + (i' : ℕ) →
            L r j = β * W i i' := by
      intro p i r hr i' j hj
      have hlt : (r : ℕ) < P * m' := by
        have hp : (p:ℕ) * m' + (i:ℕ) < P * m' := by
          have h1' : (p:ℕ) * m' + m' ≤ P * m' := by
            simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using
              Nat.mul_le_mul_right m' (Nat.succ_le_of_lt p.isLt)
          have h2' : (p:ℕ) * m' + (i:ℕ) < (p:ℕ) * m' + m' := Nat.add_lt_add_left i.isLt _
          omega
        omega
      have hdiv : (r : ℕ) / m' = (p : ℕ) := by
        rw [hr]
        show ((p:ℕ) * m' + (i:ℕ)) / m' = (p:ℕ)
        rw [Nat.mul_comm (p:ℕ) m', Nat.mul_add_div hm', Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      have hmod : (r : ℕ) % m' = (i : ℕ) := by
        rw [hr]
        show ((p:ℕ) * m' + (i:ℕ)) % m' = (i:ℕ)
        rw [Nat.mul_comm (p:ℕ) m', Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      have hmpos : 0 < m := by
        have hi' := i'.isLt
        omega
      have hjlt : (j : ℕ) < m * P := by
        rw [hj]
        have h1' : (p:ℕ) * m + m ≤ m * P := by
          have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt p.isLt)
          rw [Nat.mul_comm P m] at h
          simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using h
        have h2' : (p:ℕ) * m + (i':ℕ) < (p:ℕ) * m + m := Nat.add_lt_add_left i'.isLt _
        omega
      have hjdiv : (j : ℕ) / m = (p : ℕ) := by
        rw [hj]
        show ((p:ℕ) * m + (i':ℕ)) / m = (p:ℕ)
        rw [Nat.mul_comm (p:ℕ) m, Nat.mul_add_div hmpos, Nat.div_eq_of_lt i'.isLt, Nat.add_zero]
      have hjmod : (j : ℕ) % m = (i' : ℕ) := by
        rw [hj]
        show ((p:ℕ) * m + (i':ℕ)) % m = (i':ℕ)
        rw [Nat.mul_comm (p:ℕ) m, Nat.mul_add_mod, Nat.mod_eq_of_lt i'.isLt]
      dsimp only [L]
      rw [dif_pos hlt, dif_pos hjlt]
      rw [if_pos (show (r : ℕ) / m' = (j : ℕ) / m from by rw [hdiv, hjdiv])]
      exact (congrArg (fun t : Fin m' => β * W t ⟨(j : ℕ) % m, Nat.mod_lt _ hmpos⟩)
        (Fin.ext hmod)).trans (congrArg (fun t : Fin m => β * W i t) (Fin.ext hjmod))
    have h2 : ∀ (p : Fin P) (i : Fin m') (r : Fin (P * m' + c)),
        (r : ℕ) = (p : ℕ) * m' + (i : ℕ) →
          ∀ (j : Fin n), ¬ ((j : ℕ) < m * P ∧ (j : ℕ) / m = (p : ℕ)) → L r j = 0 := by
      intro p i r hr j hj
      have hlt : (r : ℕ) < P * m' := by
        have hp : (p:ℕ) * m' + (i:ℕ) < P * m' := by
          have h1' : (p:ℕ) * m' + m' ≤ P * m' := by
            simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using
              Nat.mul_le_mul_right m' (Nat.succ_le_of_lt p.isLt)
          have h2' : (p:ℕ) * m' + (i:ℕ) < (p:ℕ) * m' + m' := Nat.add_lt_add_left i.isLt _
          omega
        omega
      have hdiv : (r : ℕ) / m' = (p : ℕ) := by
        rw [hr]
        show ((p:ℕ) * m' + (i:ℕ)) / m' = (p:ℕ)
        rw [Nat.mul_comm (p:ℕ) m', Nat.mul_add_div hm', Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      dsimp only [L]
      rw [dif_pos hlt]
      by_cases hjlt : (j : ℕ) < m * P
      · rw [dif_pos hjlt]
        refine if_neg ?_
        intro hc
        exact hj ⟨hjlt, hc.symm.trans hdiv⟩
      · exact dif_neg hjlt
    have h3 : ∀ (p : Fin P) (i : Fin m') (r : Fin (P * m' + c)),
        (r : ℕ) = (p : ℕ) * m' + (i : ℕ) → bL r = β * b i := by
      intro p i r hr
      have hlt : (r : ℕ) < P * m' := by
        have hp : (p:ℕ) * m' + (i:ℕ) < P * m' := by
          have h1' : (p:ℕ) * m' + m' ≤ P * m' := by
            simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using
              Nat.mul_le_mul_right m' (Nat.succ_le_of_lt p.isLt)
          have h2' : (p:ℕ) * m' + (i:ℕ) < (p:ℕ) * m' + m' := Nat.add_lt_add_left i.isLt _
          omega
        omega
      have hmod : (r : ℕ) % m' = (i : ℕ) := by
        rw [hr]
        show ((p:ℕ) * m' + (i:ℕ)) % m' = (i:ℕ)
        rw [Nat.mul_comm (p:ℕ) m', Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      dsimp only [bL]
      rw [dif_pos hlt]
      refine congrArg (fun t : Fin m' => β * b t) ?_
      exact Fin.ext hmod
    have h4 : ∀ (r : Fin (P * m' + c)), (r : ℕ) = P * m' →
        ∀ (j : Fin n), (j : ℕ) = m * P → L r j = 1 := by
      intro r hr j hj
      have hlt : ¬ ((r : ℕ) < P * m') := by omega
      dsimp only [L]
      rw [dif_neg hlt, if_pos (show (r : ℕ) = P * m' ∧ (j : ℕ) = m * P from ⟨hr, hj⟩)]
    have h5 : ∀ (r : Fin (P * m' + c)), (r : ℕ) = P * m' →
        bL r = 0 ∧ ∀ (j : Fin n), (j : ℕ) ≠ m * P → L r j = 0 := by
      intro r hr
      have hlt : ¬ ((r : ℕ) < P * m') := by omega
      constructor
      · dsimp only [bL]
        rw [dif_neg hlt]
      · intro j hj
        dsimp only [L]
        rw [dif_neg hlt]
        rw [if_neg (show ¬ ((r : ℕ) = P * m' ∧ (j : ℕ) = m * P) from fun h => hj h.2)]
    have hblkcnt : ∀ (p : Fin P) (i : Fin m), (p:ℕ) * m + (i:ℕ) < n := by
      intro p i
      have ha : (p:ℕ) * m + m ≤ m * P := by
        have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt p.isLt)
        rw [Nat.mul_comm P m] at h
        simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] using h
      have hb : (p:ℕ) * m + (i:ℕ) < (p:ℕ) * m + m := Nat.add_lt_add_left i.isLt _
      have hcc : m * P ≤ n := by omega
      omega
    have h6b : ∀ I ∈ admissibleIdx L bL, ∀ p : Fin P,
        (Finset.univ.filter (fun i : Fin m' => ∃ r : Fin (P * m' + c),
          (r : ℕ) = (p:ℕ) * m' + (i:ℕ) ∧ r ∈ I)) ∈ admissibleIdx W b := by
      intro I hI p
      have hEq : (Finset.univ.filter (fun i : Fin m' => ∃ r : Fin (P * m' + c),
            (r : ℕ) = (p:ℕ) * m' + (i:ℕ) ∧ r ∈ I))
          = (Finset.univ.filter (fun i : Fin m' =>
            (⟨(p:ℕ) * m' + (i:ℕ), hrowcnt p i⟩ : Fin (P * m' + c)) ∈ I)) := by
        apply Finset.filter_congr
        intro i _
        constructor
        · rintro ⟨r, hr, hrmem⟩
          have hre : r = (⟨(p:ℕ) * m' + (i:ℕ), hrowcnt p i⟩ : Fin (P * m' + c)) := Fin.ext hr
          rw [hre] at hrmem
          exact hrmem
        · intro hmem
          exact ⟨⟨(p:ℕ) * m' + (i:ℕ), hrowcnt p i⟩, rfl, hmem⟩
      rw [hEq]
      exact h6 I hI p
    have hJb : ∀ J ∈ Irows, ∀ p : Fin P,
        (Finset.univ.filter (fun i : Fin m => ∃ j : Fin n,
          (j : ℕ) = (p:ℕ) * m + (i:ℕ) ∧ j ∈ J)) ∈ J0 := by
      intro J hJm p
      have hEq : (Finset.univ.filter (fun i : Fin m => ∃ j : Fin n,
            (j : ℕ) = (p:ℕ) * m + (i:ℕ) ∧ j ∈ J))
          = (Finset.univ.filter (fun i : Fin m =>
            (⟨(p:ℕ) * m + (i:ℕ), hblkcnt p i⟩ : Fin n) ∈ J)) := by
        apply Finset.filter_congr
        intro i _
        constructor
        · rintro ⟨j, hj, hjmem⟩
          have hje : j = (⟨(p:ℕ) * m + (i:ℕ), hblkcnt p i⟩ : Fin n) := Fin.ext hj
          rw [hje] at hjmem
          exact hjmem
        · intro hmem
          exact ⟨⟨(p:ℕ) * m + (i:ℕ), hblkcnt p i⟩, rfl, hmem⟩
      rw [hEq]
      exact hJ J hJm p
    exact statopia_math_node_2800177813_2d5ba7f3 m m' P c n W b β hβ hm' hc hmP L bL
      h1 h2 h3 h4 h5 h6b Irows J0 hJb
  /- @proof-region region.target-node.session.07019f41dee887a1 end -/

end Statlib.Imported

