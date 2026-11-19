import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_408083038_222cbc2d_da258cec
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4105825865_994503f7_73ea95b6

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
theorem statopia_math_node_3290740256_41ef7fab : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let cell : Fin Kp → TB → (k : Fin d) → Fin (levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
      ∑ k : TI, (A / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      ∑ k : TI, (|cs ab b| / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      (2 * |cs ab b| / mesh ℓ i0) *
        max 0 (mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * mesh ℓ i0|)
    let St := (Fin d → ℝ) → Eta → ℝ
    let reset : St → TB → St := fun P ab x eta =>
      if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta
    let insP : St → TB → Fin Kp → St := fun P ab b x eta =>
      if eta = chi ab then
        (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
      else P x eta
    let insN : St → TB → Fin Kp → St := fun N ab b x eta =>
      if eta = chi ab then
        (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta)
      else N x eta
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % levK ℓ k.1, Nat.mod_lt _ (by simp only [levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, levK ℓ k.1
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let ops : List (ℕ × Option (Fin Kp)) :=
      (List.range Nblk).flatMap (fun i =>
        (i, none) :: (List.finRange Kp).map (fun b => (i, some b)))
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St := fun st p =>
      match p.2 with
      | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
      | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b)
    let Pterm : St := (ops.foldl oneStep init).1
    let Nterm : St := (ops.foldl oneStep init).2
    
    
    
    
    let blockStep : St × St → ℕ → St × St := fun st i =>
      ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)),
        (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
    let Pdep : St := ((List.range Nblk).foldl blockStep init).1
    let Ndep : St := ((List.range Nblk).foldl blockStep init).2
    (∀ (eta : Eta) (x : Fin d → ℝ), x ∈ unitCube d →
        Pterm x eta = Pdep x eta ∧ Nterm x eta = Ndep x eta) ∧
      (∀ (eta : Eta) (x : Fin d → ℝ), x ∈ unitCube d →
        0 ≤ Pterm x eta ∧ Pterm x eta ≤ A ∧ 0 ≤ Nterm x eta ∧ Nterm x eta ≤ A) ∧
      (∀ eta : Eta,
        Continuous (fun x : Fin d → ℝ => Pterm x eta) ∧
          Continuous (fun x : Fin d → ℝ => Nterm x eta)) := by
  /- @proof-region region.target-node.session.83fabe68a73f3f12 begin -/
  intro d hd ℓ c A hA hc
  have hdep := statopia_math_node_408083038_222cbc2d d hd ℓ c A hA hc
  refine ⟨?_, ?_, ?_⟩
  · let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let cell : Fin Kp → TB → (k : Fin d) → Fin (levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
      ∑ k : TI, (A / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      ∑ k : TI, (|cs ab b| / mesh ℓ k.1) * max ((ab k : ℝ) * mesh ℓ k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      (2 * |cs ab b| / mesh ℓ i0) *
        max 0 (mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * mesh ℓ i0|)
    let St := (Fin d → ℝ) → Eta → ℝ
    let reset : St → TB → St := fun P ab x eta =>
      if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta
    let insP : St → TB → Fin Kp → St := fun P ab b x eta =>
      if eta = chi ab then
        (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
      else P x eta
    let insN : St → TB → Fin Kp → St := fun N ab b x eta =>
      if eta = chi ab then
        (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta)
      else N x eta
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % levK ℓ k.1, Nat.mod_lt _ (by simp only [levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, levK ℓ k.1
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let gfun : ℕ → List (ℕ × Option (Fin Kp)) :=
      fun i => (i, none) :: (List.finRange Kp).map (fun b => (i, some b))
    let ops : List (ℕ × Option (Fin Kp)) := (List.range Nblk).flatMap gfun
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St := fun st p =>
      match p.2 with
      | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
      | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b)
    let blockStep : St × St → ℕ → St × St := fun st i =>
      ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)),
        (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
    let Pterm : St := (ops.foldl oneStep init).1
    let Nterm : St := (ops.foldl oneStep init).2
    let Pdep : St := ((List.range Nblk).foldl blockStep init).1
    let Ndep : St := ((List.range Nblk).foldl blockStep init).2
    have foldl_append_gen : ∀ {α β : Type} (p q : List α) (f : β → α → β) (b : β),
        (p ++ q).foldl f b = q.foldl f (p.foldl f b) := by
      intro α β p
      induction p with
      | nil => intro q f b; rfl
      | cons x p ih =>
        intro q f b
        show (p ++ q).foldl f (f b x) = q.foldl f (p.foldl f (f b x))
        exact ih q f (f b x)
    have foldl_map_gen : ∀ {α β γ : Type} (l : List α) (mf : α → β) (f : γ → β → γ) (b : γ),
        (l.map mf).foldl f b = l.foldl (fun b x => f b (mf x)) b := by
      intro α β γ l
      induction l with
      | nil => intro mf f b; rfl
      | cons x l ih =>
        intro mf f b
        exact ih mf f (f b (mf x))
    have flatMap_cons_gen : ∀ {α β : Type} (x : α) (l : List α) (gf : α → List β),
        (x :: l).flatMap gf = gf x ++ l.flatMap gf := by
      intro α β x l gf
      rfl
    have foldl_flatMap_gen : ∀ {α β γ : Type} (l : List α) (gf : α → List β) (f : γ → β → γ) (b : γ),
        (l.flatMap gf).foldl f b = l.foldl (fun b x => (gf x).foldl f b) b := by
      intro α β γ l
      induction l with
      | nil => intro gf f b; rfl
      | cons x l ih =>
        intro gf f b
        rw [flatMap_cons_gen, foldl_append_gen]
        show (l.flatMap gf).foldl f ((gf x).foldl f b) = l.foldl (fun b x => (gf x).foldl f b) ((gf x).foldl f b)
        exact ih gf f ((gf x).foldl f b)
    have pairfold_gen : ∀ (i : ℕ) (l : List (Fin Kp)) (a0 b0 : St),
        l.foldl (fun (s : St × St) b => (insP s.1 (dec i) b, insN s.2 (dec i) b)) (a0, b0)
          = (l.foldl (fun P b => insP P (dec i) b) a0, l.foldl (fun N b => insN N (dec i) b) b0) := by
      intro i l
      induction l with
      | nil => intro a0 b0; rfl
      | cons b l ih =>
        intro a0 b0
        show l.foldl (fun (s : St × St) b' => (insP s.1 (dec i) b', insN s.2 (dec i) b')) (insP a0 (dec i) b, insN b0 (dec i) b)
            = (l.foldl (fun P b' => insP P (dec i) b') (insP a0 (dec i) b), l.foldl (fun N b' => insN N (dec i) b') (insN b0 (dec i) b))
        exact ih (insP a0 (dec i) b) (insN b0 (dec i) b)
    have hpt : ∀ (i : ℕ) (st : St × St), (gfun i).foldl oneStep st = blockStep st i := by
      intro i st
      rw [show (gfun i).foldl oneStep st
            = ((List.finRange Kp).map (fun b => (i, some b))).foldl oneStep (oneStep st (i, none)) from rfl]
      rw [foldl_map_gen]
      rw [show oneStep st (i, none) = (reset st.1 (dec i), reset st.2 (dec i)) from rfl]
      rw [show blockStep st i
            = ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)),
               (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i))) from rfl]
      exact pairfold_gen i (List.finRange Kp) (reset st.1 (dec i)) (reset st.2 (dec i))
    have key : ops.foldl oneStep init = (List.range Nblk).foldl blockStep init := by
      rw [show ops = (List.range Nblk).flatMap gfun from rfl]
      rw [foldl_flatMap_gen]
      rw [show (fun (b : St × St) (x : ℕ) => (gfun x).foldl oneStep b) = blockStep from
            funext (fun b => funext (fun x => hpt x b))]
    have hP : Pterm = Pdep := by
      show (ops.foldl oneStep init).1 = ((List.range Nblk).foldl blockStep init).1
      rw [key]
    have hN : Nterm = Ndep := by
      show (ops.foldl oneStep init).2 = ((List.range Nblk).foldl blockStep init).2
      rw [key]
    intro eta x hx
    refine ⟨?_, ?_⟩
    · change Pterm x eta = Pdep x eta
      rw [hP]
    · change Nterm x eta = Ndep x eta
      rw [hN]
  · exact hdep.2.2.1
  · intro eta
    have hsm := hdep.1 _ (le_refl _) eta
    simp only [List.take_length] at hsm
    exact hsm
  /- @proof-region region.target-node.session.83fabe68a73f3f12 end -/

end
end Statlib.Imported

