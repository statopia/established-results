import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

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
theorem statopia_math_node_1149439816_c4a81d2a : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => levK ℓ (k : Fin d)
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d) < (k : Fin d)), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    ∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((((i : ℕ) / pre k) % K k) * pre k) := by
  /- @proof-region region.target-node.session.7efc100a8d074506 begin -/
  intro d hd ℓ
  let i0 : Fin d := ⟨0, by omega⟩
  let TI := {k : Fin d // k ≠ i0}
  let K : TI → ℕ := fun k => levK ℓ (k : Fin d)
  let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d) < (k : Fin d)), K k'
  let Nblk : ℕ := ∏ k : TI, K k
  show ∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((((i : ℕ) / pre k) % K k) * pre k)
  intro i
  classical
  let Q : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (k : Fin d).val), K k'
  let S : TI → ℕ := fun k => ∑ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (k : Fin d).val), ((((i : ℕ) / pre k') % K k') * pre k')
  have hQunf : ∀ k : TI, Q k = ∏ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (k : Fin d).val), K k' := fun k => rfl
  have hSunf : ∀ k : TI, S k = ∑ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (k : Fin d).val), ((((i : ℕ) / pre k') % K k') * pre k') := fun k => rfl
  have hpreunf : ∀ k : TI, pre k = ∏ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d).val < (k : Fin d).val), K k' := fun k => rfl
  have hNblk : Nblk = ∏ k : TI, K k := rfl
  have hKpos : ∀ k : TI, 0 < K k := by
    intro k
    show 0 < 2 ^ (ℓ (k : Fin d))
    positivity
  have hTI_le : ∀ k : TI, 1 ≤ (k : Fin d).val := by
    intro k
    rcases Nat.eq_zero_or_pos (k : Fin d).val with h | h
    · exfalso
      have hi0 : (i0 : Fin d).val = 0 := rfl
      exact k.2 (Fin.ext (by omega))
    · exact h
  have hmod : ∀ (x a b : ℕ), 1 ≤ b → x % (a * b) = x % a + a * (x / a % b) := by
    intro x a b hb
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      simp
    · set q := x / a with hq
      set r := x % a with hr
      have hqx : x = a * q + r := by
        rw [hq, hr]
        exact (Nat.div_add_mod x a).symm
      have hqb : q = b * (q / b) + q % b := (Nat.div_add_mod q b).symm
      have haq : a * q = a * (q % b) + (a * b) * (q / b) := by
        conv_lhs => rw [hqb]
        ring
      have hbound : a * (q % b) + r < a * b := by
        have h1 : q % b < b := Nat.mod_lt q (by omega)
        have h2 : r < a := by rw [hr]; exact Nat.mod_lt x ha
        have h3 : a * (q % b) ≤ a * (b - 1) := Nat.mul_le_mul_left a (by omega)
        have h4 : a * (b - 1) + a = a * b := by
          rw [← Nat.mul_succ]
          congr 1
          omega
        omega
      have hconv : (a * (q % b) + (a * b) * (q / b)) + r = (a * (q % b) + r) + (a * b) * (q / b) := by ring
      rw [hqx, haq, hconv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]
      exact Nat.add_comm _ _
  let P : ℕ → Prop := fun m => ∀ k : TI, (k : Fin d).val = m → S k = (i : ℕ) % Q k
  have key : ∀ m, P m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro n ih
    intro k hk
    rcases n with _ | _ | m'
    · have h1 := hTI_le k
      omega
    · have hpre1 : pre k = 1 := by
        rw [hpreunf]
        apply Finset.prod_eq_one
        intro k' hk'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
        exfalso
        have h1 := hTI_le k'
        omega
      have hsingle : (Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (k : Fin d).val)) = {k} := by
        ext k'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          have h1 := hTI_le k'
          have h2 : (k' : Fin d).val = (k : Fin d).val := by omega
          exact Subtype.ext (Fin.ext h2)
        · intro h
          rw [h]
      have hQ1 : Q k = K k := by
        rw [hQunf, hsingle]
        simp
      have hSel : S k = (i : ℕ) % K k := by
        rw [hSunf, hsingle]
        simp [hpre1]
      rw [hSel, hQ1]
    · let kprev : TI := ⟨⟨m' + 1, by omega⟩, by
        intro h
        have hv : m' + 1 = (i0 : Fin d).val := congrArg Fin.val h
        have hi0 : (i0 : Fin d).val = 0 := rfl
        omega⟩
      have hkprev : (kprev : Fin d).val = m' + 1 := rfl
      have hIH : P (m' + 1) := ih (m' + 1) (by omega)
      have hIH' : S kprev = (i : ℕ) % Q kprev := hIH kprev hkprev
      have hfil : (Finset.univ.filter (fun k' : TI => (k' : Fin d).val < (k : Fin d).val)) = (Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (kprev : Fin d).val)) := by
        ext k'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hprek : pre k = Q kprev := by
        simp only [hpreunf, hQunf, hfil]
      have hsplit : (Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (k : Fin d).val)) = insert k (Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (kprev : Fin d).val)) := by
        ext k'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h
          rcases Nat.eq_or_lt_of_le h with he | hlt
          · exact Or.inl (Subtype.ext (Fin.ext he))
          · exact Or.inr (by omega)
        · intro h
          rcases h with h | h
          · rw [h]
          · omega
      have hknot : k ∉ (Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (kprev : Fin d).val)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hQk : Q k = pre k * K k := by
        rw [hprek]
        rw [hQunf, hsplit, Finset.prod_insert hknot]
        exact Nat.mul_comm _ _
      have hSk : S k = S kprev + ((((i : ℕ) / pre k) % K k) * pre k) := by
        rw [hSunf]
        rw [hsplit, Finset.sum_insert hknot]
        exact Nat.add_comm _ _
      have hmodk := hmod (i : ℕ) (pre k) (K k) (by have h := hKpos k; omega)
      calc S k = S kprev + ((((i : ℕ) / pre k) % K k) * pre k) := hSk
        _ = (i : ℕ) % Q kprev + ((((i : ℕ) / pre k) % K k) * pre k) := by rw [hIH']
        _ = (i : ℕ) % pre k + pre k * (((i : ℕ) / pre k) % K k) := by rw [← hprek]; ring
        _ = (i : ℕ) % (pre k * K k) := hmodk.symm
        _ = (i : ℕ) % Q k := by rw [hQk]
  have hSmain : ∀ k : TI, S k = (i : ℕ) % Q k := fun k => key (k : Fin d).val k rfl
  let ktop : TI := ⟨⟨d - 1, by omega⟩, by
    intro h
    have hv : d - 1 = (i0 : Fin d).val := congrArg Fin.val h
    have hi0 : (i0 : Fin d).val = 0 := rfl
    omega⟩
  have htopfilter : (Finset.univ.filter (fun k' : TI => (k' : Fin d).val ≤ (ktop : Fin d).val)) = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hlt : (x : Fin d).val < d := (x : Fin d).isLt
    have hkt : (ktop : Fin d).val = d - 1 := rfl
    omega
  have hQtop : Q ktop = Nblk := by
    simp only [hQunf, htopfilter, hNblk]
  have hStop : S ktop = ∑ k : TI, ((((i : ℕ) / pre k) % K k) * pre k) := by
    simp only [hSunf, htopfilter]
  have hiN : (i : ℕ) % Q ktop = (i : ℕ) := by
    rw [hQtop]
    exact Nat.mod_eq_of_lt i.isLt
  rw [← hStop, hSmain ktop, hiN]
  /- @proof-region region.target-node.session.7efc100a8d074506 end -/

end
end Statlib.Imported

