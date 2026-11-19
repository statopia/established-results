import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2417204781_14747845_54543b68
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3361588898_b8fc09a4_02ee19ea
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3991063701_af04ba17_d5d6e858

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
theorem statopia_math_node_1361025817_6f8df5b5 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f)
    (w : Fin d → ℕ) (hw : ((∑ j : Fin d, w j : ℕ) : ℝ) + 1 < s)
    (k : Fin d) (x : Fin d → ℝ) (hx : x ∈ unitCube d),
    fderivWithin ℝ (partialDeriv w f) (unitCube d) x (Pi.single k (1 : ℝ))
      = partialDeriv (w + Pi.single k (1 : ℕ)) f x := by
  /- @proof-region region.target-node.session.db8006619185eb6e begin -/
  intro d hd s hs f hf w hw k x hx
  have hceil_le : s ≤ ((⌈s⌉ : ℤ) : ℝ) := Int.le_ceil s
  have hceil_lt : ((⌈s⌉ : ℤ) : ℝ) < s + 1 := Int.ceil_lt_add_one s
  have hceil_pos : (0 : ℤ) < ⌈s⌉ := by
    have h1 : (0 : ℝ) < ((⌈s⌉ : ℤ) : ℝ) := lt_of_lt_of_le hs hceil_le
    exact_mod_cast h1
  have hn_cast : ((holderOrder s : ℕ) : ℤ) = ⌈s⌉ - 1 := by
    unfold holderOrder
    exact Int.toNat_of_nonneg (by omega)
  have hn_real : ((holderOrder s : ℕ) : ℝ) = ((⌈s⌉ : ℤ) : ℝ) - 1 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hn_cast
    push_cast at h
    linarith
  have hn_lt_s : ((holderOrder s : ℕ) : ℝ) < s := by
    rw [hn_real]; linarith
  have hs_le : s ≤ ((holderOrder s : ℕ) : ℝ) + 1 := by
    rw [hn_real]; linarith
  have hlt_real : ((∑ j : Fin d, w j : ℕ) : ℝ) < ((holderOrder s : ℕ) : ℝ) := by
    have h1 : ((∑ j : Fin d, w j : ℕ) : ℝ) + 1 < ((holderOrder s : ℕ) : ℝ) + 1 :=
      lt_of_lt_of_le hw hs_le
    linarith
  have hlt_nat : (∑ j : Fin d, w j) < holderOrder s := by
    exact_mod_cast hlt_real
  have hw_nat : (∑ j : Fin d, w j) + 1 ≤ holderOrder s := by omega
  set lo : Fin d → ℕ := fun j => if j.val < k.val then w j else 0 with hlo
  set up : Fin d → ℕ := fun j => if j.val < k.val then 0 else w j with hup
  have hw_split : w = lo + up := by
    funext j
    simp only [hlo, hup, Pi.add_apply]
    split_ifs <;> omega
  have hlo_eq : (fun j : Fin d => if j.val < k.val then (lo + up) j else 0) = lo := by
    funext j
    simp only [hlo, hup, Pi.add_apply]
    split_ifs <;> omega
  have hup_eq : (fun j : Fin d => if j.val < k.val then 0 else (lo + up) j) = up := by
    funext j
    simp only [hlo, hup, Pi.add_apply]
    split_ifs <;> omega
  have hflat : ∀ (m : ℕ) (l : List (List (Fin m))),
      List.flatten (l.map (List.map Fin.succ)) = (List.flatten l).map Fin.succ := by
    intro m l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
  have hsplit_gen : ∀ (d' : ℕ) (u : Fin d' → ℕ) (n : ℕ),
      dirList u = dirList (fun j => if j.val < n then u j else 0) ++
        dirList (fun j => if j.val < n then 0 else u j) := by
    intro d'
    induction d' with
    | zero =>
      intro u n
      simp [dirList]
    | succ m ih =>
      intro u n
      have hflatten_const : ∀ (α : Type) (l : List α),
          List.flatten (l.map (fun _ => ([] : List α))) = [] := by
        intro α l
        induction l with
        | nil => rfl
        | cons a t hih => simp [hih]
      have hzero : dirList (0 : Fin m → ℕ) = [] := by
        have h1 : (fun k : Fin m => List.replicate ((0 : Fin m → ℕ) k) k)
            = fun _ => ([] : List (Fin m)) := by
          funext k
          simp
        simp only [dirList, h1]
        exact hflatten_const (Fin m) (List.finRange m)
      have hpred : ∀ (j : Fin m) (t : ℕ), ((Fin.succ j).val < t) ↔ (j.val < t - 1) := by
        intro j t
        show j.val + 1 < t ↔ j.val < t - 1
        omega
      have hstep : ∀ (v : Fin (m + 1) → ℕ),
          List.map (fun k : Fin (m + 1) => List.replicate (v k) k) (List.map Fin.succ (List.finRange m))
            = List.map (fun j : Fin m => (List.replicate (v (Fin.succ j)) j).map Fin.succ)
                (List.finRange m) := by
        intro v
        rw [List.map_map]
        apply List.map_congr_left
        intro j _
        simp [List.map_replicate]
      have key : ∀ (v : Fin (m + 1) → ℕ),
          dirList v
            = List.replicate (v 0) 0 ++ (dirList (fun j : Fin m => v (Fin.succ j))).map Fin.succ := by
        intro v
        rw [show dirList v = List.flatten (List.map (fun k : Fin (m + 1) => List.replicate (v k) k)
              (List.finRange (m + 1))) from rfl]
        rw [List.finRange_succ, List.map_cons, List.flatten_cons, hstep v]
        congr 1
        rw [show dirList (fun j : Fin m => v (Fin.succ j))
              = List.flatten (List.map (fun j : Fin m => List.replicate (v (Fin.succ j)) j)
                  (List.finRange m)) from rfl]
        rw [← hflat]
        rw [show List.map (List.map Fin.succ)
              (List.map (fun j : Fin m => List.replicate (v (Fin.succ j)) j) (List.finRange m))
            = List.map (fun j : Fin m => (List.replicate (v (Fin.succ j)) j).map Fin.succ)
                (List.finRange m) from by
          rw [List.map_map]
          rfl]
      rw [key u, key (fun j => if j.val < n then u j else 0),
        key (fun j => if j.val < n then 0 else u j)]
      simp only [hpred]
      cases n with
      | zero =>
        have e1 : (fun j : Fin m => if j.val < 0 - 1 then u (Fin.succ j) else 0) = 0 := by
          funext j
          simp
        have e2 : (fun j : Fin m => if j.val < 0 - 1 then 0 else u (Fin.succ j))
            = fun j : Fin m => u (Fin.succ j) := by
          funext j
          simp
        rw [e1, e2, hzero]
        simp
      | succ t =>
        have h0 : ((0 : Fin (m + 1)) : ℕ) < t + 1 := by simp
        have h2 : t + 1 - 1 = t := by omega
        rw [h2]
        have hrep0 : List.replicate 0 (0 : Fin (m + 1)) = [] := by simp
        simp only [if_pos h0, hrep0, List.nil_append]
        have hIH : dirList (fun j : Fin m => u (Fin.succ j))
            = dirList (fun j : Fin m => if j.val < t then u (Fin.succ j) else 0)
              ++ dirList (fun j : Fin m => if j.val < t then 0 else u (Fin.succ j)) :=
          ih (fun j : Fin m => u (Fin.succ j)) t
        rw [hIH, List.map_append]
        simp only [List.append_assoc]
  have hsplit : ∀ (u : Fin d → ℕ) (n : ℕ),
      dirList u = dirList (fun j => if j.val < n then u j else 0) ++
        dirList (fun j => if j.val < n then 0 else u j) := fun u n => hsplit_gen d u n
  have hdir1 : dirList w = dirList lo ++ dirList up := by
    rw [hw_split, hsplit (lo + up) k.val, hlo_eq, hup_eq]
  have hcons : dirList (up + Pi.single k (1 : ℕ)) = k :: dirList up := by
    have hstep' : ∀ (m : ℕ) (v : Fin (m + 1) → ℕ),
        List.map (fun i : Fin (m + 1) => List.replicate (v i) i)
            (List.map Fin.succ (List.finRange m))
          = List.map (fun j : Fin m => (List.replicate (v (Fin.succ j)) j).map Fin.succ)
              (List.finRange m) := by
      intro m v
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      simp [List.map_replicate]
    have key' : ∀ (m : ℕ) (v : Fin (m + 1) → ℕ),
        dirList v
          = List.replicate (v 0) 0 ++ (dirList (fun j : Fin m => v (Fin.succ j))).map Fin.succ := by
      intro m v
      rw [show dirList v = List.flatten (List.map (fun i : Fin (m + 1) => List.replicate (v i) i)
            (List.finRange (m + 1))) from rfl]
      rw [List.finRange_succ, List.map_cons, List.flatten_cons, hstep' m v]
      congr 1
      rw [show dirList (fun j : Fin m => v (Fin.succ j))
            = List.flatten (List.map (fun j : Fin m => List.replicate (v (Fin.succ j)) j)
                (List.finRange m)) from rfl]
      rw [← hflat]
      rw [show List.map (List.map Fin.succ)
            (List.map (fun j : Fin m => List.replicate (v (Fin.succ j)) j) (List.finRange m))
          = List.map (fun j : Fin m => (List.replicate (v (Fin.succ j)) j).map Fin.succ)
              (List.finRange m) from by
        rw [List.map_map]
        rfl]
    have hgen : ∀ (d' : ℕ) (k' : Fin d') (u v : Fin d' → ℕ),
        (∀ j, j.val < k'.val → u j = 0) →
        (∀ j, j ≠ k' → v j = u j) →
        v k' = u k' + 1 →
        dirList v = k' :: dirList u := by
      intro d'
      induction d' with
      | zero =>
        intro k' u v _ _ _
        exact absurd k'.isLt (by omega)
      | succ m ih =>
        intro k' u v hu hoff hk
        rcases k' with ⟨kv, hkv⟩
        cases kv with
        | zero =>
          have h0eq : (0 : Fin (m + 1)) = (⟨0, hkv⟩ : Fin (m + 1)) := Fin.ext (by simp)
          have hK1 := key' m v
          have hK2 := key' m u
          rw [hK1, hK2, h0eq]
          have htail : (fun j : Fin m => v (Fin.succ j)) = fun j : Fin m => u (Fin.succ j) := by
            funext j
            apply hoff
            intro hh
            have h1 : (Fin.succ j).val = ((⟨0, hkv⟩ : Fin (m + 1))).val := congrArg Fin.val hh
            have h2 : (Fin.succ j).val = j.val + 1 := rfl
            have h3 : ((⟨0, hkv⟩ : Fin (m + 1))).val = 0 := rfl
            omega
          rw [hk, htail]
          rw [show List.replicate (u (⟨0, hkv⟩ : Fin (m + 1)) + 1) (⟨0, hkv⟩ : Fin (m + 1))
              = (⟨0, hkv⟩ : Fin (m + 1))
                :: List.replicate (u (⟨0, hkv⟩ : Fin (m + 1))) (⟨0, hkv⟩ : Fin (m + 1)) from rfl]
          simp
        | succ t =>
          have hkv' : t < m := Nat.lt_of_succ_lt_succ hkv
          have hpred : (⟨t + 1, hkv⟩ : Fin (m + 1)) = (Fin.succ ⟨t, hkv'⟩ : Fin (m + 1)) := rfl
          rw [hpred]
          have hK1 := key' m v
          have hK2 := key' m u
          rw [hK1, hK2]
          have h8 : ((0 : Fin (m + 1))).val = 0 := rfl
          have h9 : ((Fin.succ ⟨t, hkv'⟩ : Fin (m + 1))).val = t + 1 := rfl
          have h10 : ((⟨t + 1, hkv⟩ : Fin (m + 1))).val = t + 1 := rfl
          have hu0 : u (0 : Fin (m + 1)) = 0 := hu (0 : Fin (m + 1)) (by omega)
          have hoff0 : v (0 : Fin (m + 1)) = u (0 : Fin (m + 1)) := by
            apply hoff
            intro hh
            have h1 : ((0 : Fin (m + 1))).val = ((Fin.succ ⟨t, hkv'⟩ : Fin (m + 1))).val :=
              congrArg Fin.val hh
            omega
          have hv0 : v (0 : Fin (m + 1)) = 0 := hoff0.trans hu0
          rw [hv0, hu0]
          rw [show List.replicate 0 (0 : Fin (m + 1)) = [] from rfl]
          simp only [List.nil_append]
          have htailoff : ∀ j : Fin m, j ≠ ⟨t, hkv'⟩ → v (Fin.succ j) = u (Fin.succ j) := by
            intro j hj
            apply hoff
            intro hh
            apply hj
            apply Fin.ext
            have h1 : (Fin.succ j).val = (Fin.succ ⟨t, hkv'⟩).val := congrArg Fin.val hh
            have h2 : (Fin.succ j).val = j.val + 1 := rfl
            have h4 : ((⟨t, hkv'⟩ : Fin m)).val = t := rfl
            omega
          have htailk : v (Fin.succ ⟨t, hkv'⟩) = u (Fin.succ ⟨t, hkv'⟩) + 1 := hk
          have hinner : dirList (fun j : Fin m => v (Fin.succ j))
              = (⟨t, hkv'⟩ : Fin m) :: dirList (fun j : Fin m => u (Fin.succ j)) :=
            ih ⟨t, hkv'⟩ (fun j => u (Fin.succ j)) (fun j => v (Fin.succ j))
              (fun j hj => by
                have h2 : (Fin.succ j).val = j.val + 1 := rfl
                have h4 : ((⟨t, hkv'⟩ : Fin m)).val = t := rfl
                exact hu (Fin.succ j) (by omega))
              htailoff htailk
          rw [hinner, List.map_cons]
    exact hgen d k up (up + Pi.single k (1 : ℕ))
      (fun j hj => by
        simp only [hup]
        split_ifs <;> omega)
      (fun j hj => by
        rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero])
      (by rw [Pi.add_apply, Pi.single_eq_same])
  have hdir2 : dirList (w + Pi.single k 1) = dirList lo ++ k :: dirList up := by
    rw [hsplit (w + Pi.single k 1) k.val]
    have e1 : (fun j : Fin d => if j.val < k.val then (((w + Pi.single k (1 : ℕ)) : Fin d → ℕ) j) else 0)
        = lo := by
      funext j
      by_cases hj : j.val < k.val
      · have hjk : j ≠ k := by
          intro hh
          rw [hh] at hj
          exact absurd hj (lt_irrefl _)
        have hs : (Pi.single k (1 : ℕ) : Fin d → ℕ) j = 0 := by rw [Pi.single_eq_of_ne hjk]
        have hlhs : (if j.val < k.val then (((w + Pi.single k (1 : ℕ)) : Fin d → ℕ) j) else 0) = w j := by
          rw [if_pos hj, Pi.add_apply, hs, add_zero]
        have hrhs : lo j = w j := by
          rw [hlo]
          exact if_pos hj
        rw [hlhs, hrhs]
      · have hlhs : (if j.val < k.val then (((w + Pi.single k (1 : ℕ)) : Fin d → ℕ) j) else 0) = 0 := by
          rw [if_neg hj]
        have hrhs : lo j = 0 := by
          rw [hlo]
          exact if_neg hj
        rw [hlhs, hrhs]
    have e2 : (fun j : Fin d => if j.val < k.val then 0 else (((w + Pi.single k (1 : ℕ)) : Fin d → ℕ) j))
        = (up + Pi.single k (1 : ℕ) : Fin d → ℕ) := by
      funext j
      by_cases hj : j.val < k.val
      · have hjk : j ≠ k := by
          intro hh
          rw [hh] at hj
          exact absurd hj (lt_irrefl _)
        have hs : (Pi.single k (1 : ℕ) : Fin d → ℕ) j = 0 := by rw [Pi.single_eq_of_ne hjk]
        have hlhs : (if j.val < k.val then 0 else (((w + Pi.single k (1 : ℕ)) : Fin d → ℕ) j)) = 0 := by
          rw [if_pos hj]
        have hrhs : (up + Pi.single k (1 : ℕ) : Fin d → ℕ) j = 0 := by
          rw [Pi.add_apply]
          simp only [hup]
          rw [if_pos hj, hs, add_zero]
        rw [hlhs, hrhs]
      · have hlhs : (if j.val < k.val then 0 else (((w + Pi.single k (1 : ℕ)) : Fin d → ℕ) j))
            = ((w + Pi.single k (1 : ℕ)) : Fin d → ℕ) j := by
          rw [if_neg hj]
        have hrhs : (up + Pi.single k (1 : ℕ) : Fin d → ℕ) j
            = ((w + Pi.single k (1 : ℕ)) : Fin d → ℕ) j := by
          rw [Pi.add_apply]
          rw [Pi.add_apply]
          simp only [hup]
          rw [if_neg hj]
        rw [hlhs, hrhs]
    rw [e1, e2, hcons]
  have hLw : partialDeriv w f = List.foldr coordDerivWithin (partialDeriv up f) (dirList lo) := by
    simp only [partialDeriv]
    rw [hdir1, List.foldr_append]
  have hRw : partialDeriv (w + Pi.single k 1) f
      = List.foldr coordDerivWithin (coordDerivWithin k (partialDeriv up f)) (dirList lo) := by
    simp only [partialDeriv]
    rw [hdir2, List.foldr_append]
    rfl
  have hreg := statopia_math_node_3991063701_af04ba17 d hd s hs f hf w hw k
  have hkey : ∀ y ∈ unitCube d,
      coordDerivWithin k (List.foldr coordDerivWithin (partialDeriv up f) (dirList lo)) y
        = List.foldr coordDerivWithin (coordDerivWithin k (partialDeriv up f)) (dirList lo) y :=
    statopia_math_node_3361588898_b8fc09a4 d hd (partialDeriv up f) k (dirList lo)
      hreg.1 hreg.2.1 hreg.2.2
  have hmain : coordDerivWithin k (partialDeriv w f) x = partialDeriv (w + Pi.single k 1) f x := by
    rw [hLw, hkey x hx, hRw]
  exact hmain
  /- @proof-region region.target-node.session.db8006619185eb6e end -/

end
end Statlib.Imported

