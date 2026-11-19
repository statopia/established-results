import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2033694073_3a144c82_6ba9464c
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_531190464_06763d63_1163a247
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_92df20b4f917458da66b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_973268f8a33841f6bb4e

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207





open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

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
theorem statopia_math_node_269072151_248358dc : (∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI : Type := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    let TB : Type := (k : TI) → Fin (K k)
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % K k, by
        have hK : 0 < K k := by
          show 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
          unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
          positivity
        exact Nat.mod_lt _ hK⟩
    let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
    (∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k)) →
      (Fintype.card {i : Fin Nblk // first i} = ∏ k : TI, min 2 (K k)) ∧
        (Fintype.card {i : Fin Nblk // ¬ first i} = Nblk - (∏ k : TI, min 2 (K k))) ∧
          Nonempty ({i : Fin Nblk // ¬ first i} ≃ Fin (Nblk - (∏ k : TI, min 2 (K k))))) ∧
(∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    let TB := (k : TI) → Fin (K k)
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % K k, Nat.mod_lt _ (by
        show (0 : ℕ) < 2 ^ (ℓ k.1)
        exact pow_pos (by norm_num) _)⟩
    let chi : TB → (k : TI) → Fin 2 := fun ab k =>
      ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
    (∀ k : TI, 0 < pre k) ∧
      (∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k)) ∧
      Function.Injective (fun i : Fin Nblk => dec (i : ℕ)) ∧
      (∀ i : Fin Nblk, first i ↔ ∀ j : ℕ, j < (i : ℕ) → chi (dec j) ≠ chi (dec (i : ℕ))) ∧
      (Fintype.card {i : Fin Nblk // first i} = ∏ k : TI, min 2 (K k)) ∧
      (Fintype.card {i : Fin Nblk // ¬ first i} = Nblk - (∏ k : TI, min 2 (K k))) ∧
      Nonempty ({i : Fin Nblk // ¬ first i} ≃ Fin (Nblk - (∏ k : TI, min 2 (K k))))) ∧
(∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
      ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      ∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) *
        max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|)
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
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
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
    (∀ (eta : Eta) (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        Pterm x eta = Pdep x eta ∧ Nterm x eta = Ndep x eta) ∧
      (∀ (eta : Eta) (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        0 ≤ Pterm x eta ∧ Pterm x eta ≤ A ∧ 0 ≤ Nterm x eta ∧ Nterm x eta ≤ A) ∧
      (∀ eta : Eta,
        Continuous (fun x : Fin d → ℝ => Pterm x eta) ∧
          Continuous (fun x : Fin d → ℝ => Nterm x eta))) ∧
(∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k => ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) := fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x => ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x => ∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x => (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|)
    let St := (Fin d → ℝ) → Eta → ℝ
    let reset : St → TB → St := fun P ab x eta => if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta
    let insP : St → TB → Fin Kp → St := fun P ab b x eta => if eta = chi ab then (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta) else P x eta
    let insN : St → TB → Fin Kp → St := fun N ab b x eta => if eta = chi ab then (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta) else N x eta
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let blockStep : St × St → ℕ → St × St := fun st i => ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)), (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
    let Pterm : St := ((List.range Nblk).foldl blockStep init).1
    let Nterm : St := ((List.range Nblk).foldl blockStep init).2
    (e : Fin (2 ^ d + 3 * d - 2) ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)) →
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Θ.dim 0 = 2 ^ d + 3 * d - 2)
      (hout : Θ.dim (Θ.depth + 1) = 2 ^ d + 3 * d - 2),
      Θ.depth = 2 * (∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) + 4 * ((∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))) ∧
      (∀ j : ℕ, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (y : Fin (2 ^ d + 3 * d - 2) → ℝ),
        (∀ u : Fin (2 ^ d + 3 * d - 2), 0 ≤ y u) →
        (∀ k : Fin d, y (e.symm (Sum.inr (Sum.inr k))) = x k) →
        (∀ (η : Eta) (σ : Fin 2), y (e.symm (Sum.inl (η, σ))) = 0) →
        (∀ (k : TI) (gam : Fin 2), y (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0) →
        (∀ (η : Eta) (σ : Fin 2),
          Θ.eval (fun j : Fin (Θ.dim 0) => y (Fin.cast hin j)) (Fin.cast hout.symm (e.symm (Sum.inl (η, σ)))) =
            (if (σ : ℕ) = 0 then Pterm x η else Nterm x η)) ∧
        (∀ k : Fin d,
          Θ.eval (fun j : Fin (Θ.dim 0) => y (Fin.cast hin j)) (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
        (∀ (k : TI) (gam : Fin 2),
          Θ.eval (fun j : Fin (Θ.dim 0) => y (Fin.cast hin j)) (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) = 0)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤
        (∏ p : TB × Fin Kp, Real.sqrt (1 + 4 * (c (cell p.2 p.1)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
            ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c (cell p.2 p.1)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) *
          (Real.sqrt (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) ^ (2 * (Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))))) := by
  /- @proof-region region.target-node.session.415b997943e6da3e begin -/
  have native_cross_statopia_math_node_408083038_222cbc2d : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
      ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      ∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) *
        max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|)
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
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let ops : List (ℕ × Option (Fin Kp)) :=
      (List.range Nblk).flatMap (fun i =>
        (i, none) :: (List.finRange Kp).map (fun b => (i, some b)))
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St := fun st p =>
      match p.2 with
      | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
      | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b)
    let stage : ℕ → St × St := fun m => (ops.take m).foldl oneStep init
    let Pterm : St := (ops.foldl oneStep init).1
    let Nterm : St := (ops.foldl oneStep init).2
    let Pprof : TB → ℝ → ℝ := fun ab y =>
      ∑ b : Fin Kp, max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y
    let Nprof : TB → ℝ → ℝ := fun ab y =>
      ∑ b : Fin Kp, max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y
    ((∀ (m : ℕ), m ≤ ops.length → ∀ eta : Eta,
        Continuous (fun x : Fin d → ℝ => (stage m).1 x eta) ∧
          Continuous (fun x : Fin d → ℝ => (stage m).2 x eta)) ∧
      (∀ (m : ℕ), m ≤ ops.length → ∀ eta : Eta, ∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        0 ≤ (stage m).1 x eta ∧ (stage m).1 x eta ≤ A ∧
          0 ≤ (stage m).2 x eta ∧ (stage m).2 x eta ≤ A) ∧
      (∀ eta : Eta, ∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        0 ≤ Pterm x eta ∧ Pterm x eta ≤ A ∧ 0 ≤ Nterm x eta ∧ Nterm x eta ≤ A) ∧
      (∀ (ab : TB) (x : Fin d → ℝ), x i0 ∈ Set.Icc (0 : ℝ) 1 →
        (∀ k : TI,
            x k.1 ∈ Set.Icc ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (((ab k : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1)) →
          Pterm x (chi ab) = Pprof ab (x i0) ∧ Nterm x (chi ab) = Nprof ab (x i0)) ∧
      (∀ (ab : TB) (y : ℝ), y ∈ Set.Icc (0 : ℝ) 1 →
        0 ≤ Pprof ab y ∧ Pprof ab y ≤ A ∧ 0 ≤ Nprof ab y ∧ Nprof ab y ≤ A)) := statopia_math_node_531190464_06763d63.1
  have native_cross_statopia_math_node_1793012228_cde4affc : ∀ (d : ℕ) (hd : 2 ≤ d) (ell : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k), |c a| ≤ A)
    (i0 : Fin d) (hi0 : (i0 : ℕ) = 0)
    (ein : Fin (2 ^ d + 3 * d - 2) ≃ (({k : Fin d // k ≠ i0} → Fin 2) × Fin 2) ⊕ (({k : Fin d // k ≠ i0} × Fin 2) ⊕ Fin d)),
    let TI := {k : Fin d // k ≠ i0};
    let Eta := TI → Fin 2;
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i0;
    let pre : TI → ℕ := fun k => ∏ k' ∈ (Finset.univ.filter (fun k' : TI => k'.1 < k.1)), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k'.1;
    let dec : ℕ → (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1) :=
      fun i k => ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1, Nat.mod_lt _ (Nat.two_pow_pos (ell k.1))⟩;
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1;
    let cell : (b : Fin Kp) → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩;
    let Rfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → (Fin d → ℝ) → ℝ :=
      fun ab x => ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) * max (((ab k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0;
    let mfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x =>
        ∑ k : TI, (|c (cell b ab)| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) *
          max (((ab k : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0;
    let qfun : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → (Fin d → ℝ) → ℝ :=
      fun ab b x =>
        (2 * |c (cell b ab)| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) *
          max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0 / 2 - |x i0 - (((b : ℕ) : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0|);
    let chi : ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Eta :=
      fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩;
    let St := (Fin d → ℝ) → Eta → ℝ;
    let reset : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → St :=
      fun P ab x eta =>
        if h : ∀ k : TI, eta k = chi ab k then min (P x eta) (Rfun ab x) else P x eta;
    let insP : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → St :=
      fun P ab b x eta =>
        if h : ∀ k : TI, eta k = chi ab k then
          (if 0 ≤ c (cell b ab) then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
        else P x eta;
    
    
    
    
    
    
    
    
    let insN : St → ((k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)) → Fin Kp → St :=
      fun N ab b x eta =>
        if h : ∀ k : TI, eta k = chi ab k then
          (if c (cell b ab) < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta)
        else N x eta;


    let init : St × St := (fun _ _ => 0, fun _ _ => 0);
    let ops : List (ℕ × Option (Fin Kp)) :=
      (List.range Nblk).flatMap
        (fun i => (i, (none : Option (Fin Kp))) :: (List.finRange Kp).map (fun b => (i, some b)));
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St :=
      fun st p =>
        (match p.2 with
          | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
          | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b));
    let Pterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).1;
    let Nterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).2;
    let Sd : ℕ := 2 ^ d + 3 * d - 2;
    ∃ (blkR : (i : Fin Nblk) → Fin 2 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
      (blkI : (i : Fin Nblk) → Fin Kp → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
      (e : Fin Sd ≃ (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d)
      (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdim0 : Theta.dim 0 = Sd) (hdimout : Theta.dim (Theta.depth + 1) = Sd),
      let embed : (Fin d → ℝ) → Fin Sd → ℝ :=
        fun x i =>
          (match e i with
            | Sum.inl _ => 0
            | Sum.inr (Sum.inl _) => 0
            | Sum.inr (Sum.inr k) => x k);
      let coefIdx : Eta → Fin 2 → Fin Sd := fun eta sigma => e.symm (Sum.inl (eta, sigma));
      let geoIdx : TI → Fin 2 → Fin Sd := fun k gamma => e.symm (Sum.inr (Sum.inl (k, gamma)));
      let coordIdx : Fin d → Fin Sd := fun k => e.symm (Sum.inr (Sum.inr k));
      let L : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
        (List.finRange Nblk).flatMap (fun (i : Fin Nblk) =>
          (if h : ¬ ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2 then [blkR i 0, blkR i 1] else [])
            ++ (List.finRange Kp).map (fun (b : Fin Kp) => blkI i b));

      let evalT : (Fin Sd → ℝ) → Fin Sd → ℝ :=
        fun u i => Theta.eval (fun j => u (Fin.cast hdim0 j)) (Fin.cast hdimout.symm i);
      (∀ (i : Fin Nblk) (sigma : Fin 2),
          (blkR i sigma).depth = 2 ∧ (blkR i sigma).dim 0 = Sd ∧
            (blkR i sigma).dim ((blkR i sigma).depth + 1) = Sd ∧
            ∀ j : ℕ, j ≤ 3 → (blkR i sigma).dim j ≤ Sd + d + 1) ∧
      (∀ (i : Fin Nblk) (b : Fin Kp),
          (blkI i b).depth = 2 ∧ (blkI i b).dim 0 = Sd ∧
            (blkI i b).dim ((blkI i b).depth + 1) = Sd ∧
            ∀ j : ℕ, j ≤ 3 → (blkI i b).dim j ≤ Sd + d + 1) ∧
      (∀ (i : Fin Nblk) (sigma : Fin 2) (h0 : (blkR i sigma).dim 0 = Sd)
          (hout : (blkR i sigma).dim ((blkR i sigma).depth + 1) = Sd)
          (x : Fin d → ℝ) (u : Fin Sd → ℝ),
          x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
          (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
          (∀ k : Fin d, u (coordIdx k) = x k) →
          (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
          let eR : Fin Sd → ℝ :=
            fun i' => (blkR i sigma).eval (fun j => u (Fin.cast h0 j)) (Fin.cast hout.symm i');
          (∀ (eta : Eta) (sigma' : Fin 2),
              (eta = chi (dec i) ∧ sigma' = sigma →
                  eR (coefIdx eta sigma') = min (u (coefIdx eta sigma')) (Rfun (dec i) x)) ∧
                (¬ (eta = chi (dec i) ∧ sigma' = sigma) →
                  eR (coefIdx eta sigma') = u (coefIdx eta sigma'))) ∧
            (∀ k : Fin d, eR (coordIdx k) = x k) ∧
              (∀ (k : TI) (gamma : Fin 2), eR (geoIdx k gamma) = 0)) ∧
      (∀ (i : Fin Nblk) (b : Fin Kp) (h0 : (blkI i b).dim 0 = Sd)
          (hout : (blkI i b).dim ((blkI i b).depth + 1) = Sd)
          (x : Fin d → ℝ) (u : Fin Sd → ℝ),
          x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
          (∀ (eta : Eta) (sigma' : Fin 2), 0 ≤ u (coefIdx eta sigma')) →
          (∀ k : Fin d, u (coordIdx k) = x k) →
          (∀ (k : TI) (gamma : Fin 2), u (geoIdx k gamma) = 0) →
          let eI : Fin Sd → ℝ :=
            fun i' => (blkI i b).eval (fun j => u (Fin.cast h0 j)) (Fin.cast hout.symm i');
          (∀ (eta : Eta) (sigma' : Fin 2),
              (((eta = chi (dec i) ∧ 0 ≤ c (cell b (dec i)) ∧ sigma' = (0 : Fin 2)) ∨
                  (eta = chi (dec i) ∧ c (cell b (dec i)) < 0 ∧ sigma' = (1 : Fin 2))) →
                  eI (coefIdx eta sigma') =
                    max (u (coefIdx eta sigma')) (qfun (dec i) b x - mfun (dec i) b x)) ∧
                (¬ ((eta = chi (dec i) ∧ 0 ≤ c (cell b (dec i)) ∧ sigma' = (0 : Fin 2)) ∨
                    (eta = chi (dec i) ∧ c (cell b (dec i)) < 0 ∧ sigma' = (1 : Fin 2))) →
                  eI (coefIdx eta sigma') = u (coefIdx eta sigma'))) ∧
            (∀ k : Fin d, eI (coordIdx k) = x k) ∧
              (∀ (k : TI) (gamma : Fin 2), eI (geoIdx k gamma) = 0)) ∧
      Theta.depth = 2 * L.length ∧
      Theta.dim 0 = Sd ∧
      Theta.dim (Theta.depth + 1) = Sd ∧
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ Sd + d + 1) ∧
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (eta : Eta) (sigma : Fin 2),
          evalT (embed x) (coefIdx eta sigma) =
            (if (sigma : ℕ) = 0 then Pterm x eta else Nterm x eta)) ∧
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d, evalT (embed x) (coordIdx k) = x k) ∧
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (k : TI) (gamma : Fin 2),
          evalT (embed x) (geoIdx k gamma) = 0) ∧
      (∀ (L' : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN), L' <+: L → ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
          let u' : Fin Sd → ℝ :=
            L'.foldl
              (fun (u : Fin Sd → ℝ) (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) =>
                (if h : Th.dim 0 = Sd ∧ Th.dim (Th.depth + 1) = Sd then
                  (fun iF : Fin Sd =>
                    Th.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
                else u))
              (embed x);
          (∀ (eta : Eta) (sigma : Fin 2), 0 ≤ u' (coefIdx eta sigma)) ∧
            (∀ k : Fin d, u' (coordIdx k) = x k) ∧
              (∀ (k : TI) (gamma : Fin 2), u' (geoIdx k gamma) = 0)) ∧
      (∀ i sigma, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct (blkR i sigma) ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2)) ∧
      (∀ i b, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct (blkI i b) ≤ Real.sqrt (1 + 4 * (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) ^ 2 + ∑ k : TI, (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) ^ 2)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ (L.map PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct).prod ∧ e = ein := statopia_math_node_2033694073_3a144c82.2.1
  have native_cross_statopia_math_node_1149439816_c4a81d2a : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ (k : Fin d)
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => (k' : Fin d) < (k : Fin d)), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    ∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((((i : ℕ) / pre k) % K k) * pre k) := statopia_math_node_2033694073_3a144c82.2.2.1
  have native_cross_statopia_math_node_1270382841_961a5620 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    let TB := (k : TI) → Fin (K k)
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % K k,
        Nat.mod_lt _ (by show (0 : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1; dsimp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let chi : TB → (k : TI) → Fin 2 := fun ab k =>
      ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num : (0 : ℕ) < 2)⟩
    let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
    (∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k)) →
      ∀ i : Fin Nblk, first i ↔ ∀ (j : ℕ), j < (i : ℕ) → chi (dec j) ≠ chi (dec (i : ℕ)) := statopia_math_node_2033694073_3a144c82.2.2.2
  have native_cross_statopia_math_node_1710804949_c6f16f91 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI : Type := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    let TB : Type := (k : TI) → Fin (K k)
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % K k, by
        have hK : 0 < K k := by
          show 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
          unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
          positivity
        exact Nat.mod_lt _ hK⟩
    let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
    (∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k)) →
      (Fintype.card {i : Fin Nblk // first i} = ∏ k : TI, min 2 (K k)) ∧
        (Fintype.card {i : Fin Nblk // ¬ first i} = Nblk - (∏ k : TI, min 2 (K k))) ∧
          Nonempty ({i : Fin Nblk // ¬ first i} ≃ Fin (Nblk - (∏ k : TI, min 2 (K k)))) := by
    intro d hd ℓ i0 TI K pre Nblk TB dec first hdec
    have hcard2 : ∀ n : ℕ, Fintype.card {x : Fin n // (x : ℕ) < 2} = min 2 n := by
      intro n
      rw [← Fintype.card_fin (min 2 n)]
      refine Fintype.card_congr ?_
      refine
        { toFun := fun x => ⟨(x.1 : ℕ), lt_min x.2 x.1.isLt⟩
          invFun := fun y => ⟨⟨(y.1 : ℕ), lt_of_lt_of_le y.2 (min_le_right 2 n)⟩,
            lt_of_lt_of_le y.2 (min_le_left 2 n)⟩
          left_inv := ?_
          right_inv := ?_ }
      · intro x; apply Subtype.ext; apply Fin.ext; rfl
      · intro y; apply Fin.ext; rfl
    have hinj : Function.Injective (fun i : Fin Nblk => dec (i : ℕ)) := by
      intro a b hab
      apply Fin.ext
      have hab' : dec (a : ℕ) = dec (b : ℕ) := hab
      rw [hdec a, hdec b, hab']
    have hcardTB : Fintype.card TB = Nblk := by
      show Fintype.card (∀ k : TI, Fin (K k)) = ∏ k : TI, K k
      rw [Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro k _
      rw [Fintype.card_fin]
    have hcard : Fintype.card (Fin Nblk) = Fintype.card TB := by
      rw [Fintype.card_fin]
      exact hcardTB.symm
    have hsurj : Function.Surjective (fun i : Fin Nblk => dec (i : ℕ)) :=
      (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp hinj
    have hC5 : Fintype.card {i : Fin Nblk // first i} = ∏ k : TI, min 2 (K k) := by
      have hsub : Fintype.card {i : Fin Nblk // first i}
          = Fintype.card {ab : TB // ∀ k : TI, (ab k : ℕ) < 2} := by
        apply Fintype.card_congr
        refine
          { toFun := fun x => ⟨dec (x.1 : ℕ), fun k => x.2 k⟩
            invFun := fun y =>
              ⟨Classical.choose (hsurj y.1), fun k => by
                have hspec : dec ((Classical.choose (hsurj y.1)).val) = y.1 :=
                  Classical.choose_spec (hsurj y.1)
                rw [hspec]; exact y.2 k⟩
            left_inv := ?_
            right_inv := ?_ }
        · intro x
          apply Subtype.ext
          exact hinj (Classical.choose_spec (hsurj (dec (x.1 : ℕ))))
        · intro y
          apply Subtype.ext
          exact Classical.choose_spec (hsurj y.1)
      rw [hsub]
      have hpi : Fintype.card {ab : TB // ∀ k : TI, (ab k : ℕ) < 2}
          = Fintype.card ((k : TI) → {x : Fin (K k) // (x : ℕ) < 2}) := by
        apply Fintype.card_congr
        refine
          { toFun := fun x => fun k => ⟨x.1 k, x.2 k⟩
            invFun := fun f => ⟨fun k => (f k).1, fun k => (f k).2⟩
            left_inv := ?_
            right_inv := ?_ }
        · intro x
          apply Subtype.ext
          funext k
          rfl
        · intro f
          funext k
          apply Subtype.ext
          rfl
      rw [hpi, Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro k _
      exact hcard2 (K k)
    have hC6 : Fintype.card {i : Fin Nblk // ¬ first i} = Nblk - ∏ k : TI, min 2 (K k) := by
      rw [Fintype.card_subtype_compl first, Fintype.card_fin, hC5]
    have hC7 : Nonempty ({i : Fin Nblk // ¬ first i} ≃ Fin (Nblk - ∏ k : TI, min 2 (K k))) := by
      refine ⟨Fintype.equivOfCardEq ?_⟩
      rw [Fintype.card_fin]
      exact hC6
    exact ⟨hC5, hC6, hC7⟩
  have native_cross_statopia_math_node_2294048655_a752c6ce : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    let TB := (k : TI) → Fin (K k)
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % K k, Nat.mod_lt _ (by
        show (0 : ℕ) < 2 ^ (ℓ k.1)
        exact pow_pos (by norm_num) _)⟩
    let chi : TB → (k : TI) → Fin 2 := fun ab k =>
      ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
    (∀ k : TI, 0 < pre k) ∧
      (∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k)) ∧
      Function.Injective (fun i : Fin Nblk => dec (i : ℕ)) ∧
      (∀ i : Fin Nblk, first i ↔ ∀ j : ℕ, j < (i : ℕ) → chi (dec j) ≠ chi (dec (i : ℕ))) ∧
      (Fintype.card {i : Fin Nblk // first i} = ∏ k : TI, min 2 (K k)) ∧
      (Fintype.card {i : Fin Nblk // ¬ first i} = Nblk - (∏ k : TI, min 2 (K k))) ∧
      Nonempty ({i : Fin Nblk // ¬ first i} ≃ Fin (Nblk - (∏ k : TI, min 2 (K k)))) := by
    intro d hd ℓ
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    let TB := (k : TI) → Fin (K k)
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % K k, Nat.mod_lt _ (by
        show (0 : ℕ) < 2 ^ (ℓ k.1)
        exact pow_pos (by norm_num) _)⟩
    let chi : TB → (k : TI) → Fin 2 := fun ab k =>
      ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
    have hdecomp : ∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) := by
      intro i
      simpa [dec] using native_cross_statopia_math_node_1149439816_c4a81d2a d hd ℓ i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      apply Finset.prod_pos
      intro k' _
      show (0:ℕ) < 2 ^ (ℓ k'.1)
      positivity
    · exact hdecomp
    · intro i i' h
      have heq : (i : ℕ) = (i' : ℕ) := by
        rw [hdecomp i, hdecomp i']
        apply Finset.sum_congr rfl
        intro k _
        change dec (i : ℕ) = dec (i' : ℕ) at h
        rw [h]
      exact Fin.ext heq
    · exact native_cross_statopia_math_node_1270382841_961a5620 d hd ℓ hdecomp
    · exact (native_cross_statopia_math_node_1710804949_c6f16f91 d hd ℓ hdecomp).1
    · exact (native_cross_statopia_math_node_1710804949_c6f16f91 d hd ℓ hdecomp).2.1
    · exact (native_cross_statopia_math_node_1710804949_c6f16f91 d hd ℓ hdecomp).2.2
  have native_cross_statopia_math_node_3290740256_41ef7fab : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
      ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      ∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) *
        max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|)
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
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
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
    (∀ (eta : Eta) (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        Pterm x eta = Pdep x eta ∧ Nterm x eta = Ndep x eta) ∧
      (∀ (eta : Eta) (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        0 ≤ Pterm x eta ∧ Pterm x eta ≤ A ∧ 0 ≤ Nterm x eta ∧ Nterm x eta ≤ A) ∧
      (∀ eta : Eta,
        Continuous (fun x : Fin d → ℝ => Pterm x eta) ∧
          Continuous (fun x : Fin d → ℝ => Nterm x eta)) := by
    intro d hd ℓ c A hA hc
    have hdep := native_cross_statopia_math_node_408083038_222cbc2d d hd ℓ c A hA hc
    refine ⟨?_, ?_, ?_⟩
    · let i0 : Fin d := ⟨0, by omega⟩
      let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
      let TI := {k : Fin d // k ≠ i0}
      let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
      let Eta := (k : TI) → Fin 2
      let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) :=
        fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
      let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
      let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
      let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
        ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
      let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
        ∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
      let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
        (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) *
          max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|)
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
      let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
      let dec : ℕ → TB := fun i k =>
        ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
      let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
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
  have native_cross_statopia_math_node_1371033756_c9dc6cca : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k => ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) := fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x => ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x => ∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x => (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|)
    let St := (Fin d → ℝ) → Eta → ℝ
    let reset : St → TB → St := fun P ab x eta => if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta
    let insP : St → TB → Fin Kp → St := fun P ab b x eta => if eta = chi ab then (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta) else P x eta
    let insN : St → TB → Fin Kp → St := fun N ab b x eta => if eta = chi ab then (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta) else N x eta
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let blockStep : St × St → ℕ → St × St := fun st i => ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)), (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
    let Pterm : St := ((List.range Nblk).foldl blockStep init).1
    let Nterm : St := ((List.range Nblk).foldl blockStep init).2
    (e : Fin (2 ^ d + 3 * d - 2) ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)) →
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Θ.dim 0 = 2 ^ d + 3 * d - 2)
      (hout : Θ.dim (Θ.depth + 1) = 2 ^ d + 3 * d - 2),
      Θ.depth = 2 * (∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) + 4 * ((∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))) ∧
      (∀ j : ℕ, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (y : Fin (2 ^ d + 3 * d - 2) → ℝ),
        (∀ u : Fin (2 ^ d + 3 * d - 2), 0 ≤ y u) →
        (∀ k : Fin d, y (e.symm (Sum.inr (Sum.inr k))) = x k) →
        (∀ (η : Eta) (σ : Fin 2), y (e.symm (Sum.inl (η, σ))) = 0) →
        (∀ (k : TI) (gam : Fin 2), y (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0) →
        (∀ (η : Eta) (σ : Fin 2),
          Θ.eval (fun j : Fin (Θ.dim 0) => y (Fin.cast hin j)) (Fin.cast hout.symm (e.symm (Sum.inl (η, σ)))) =
            (if (σ : ℕ) = 0 then Pterm x η else Nterm x η)) ∧
        (∀ k : Fin d,
          Θ.eval (fun j : Fin (Θ.dim 0) => y (Fin.cast hin j)) (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
        (∀ (k : TI) (gam : Fin 2),
          Θ.eval (fun j : Fin (Θ.dim 0) => y (Fin.cast hin j)) (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) = 0)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤
        (∏ p : TB × Fin Kp, Real.sqrt (1 + 4 * (c (cell p.2 p.1)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
            ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c (cell p.2 p.1)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) *
          (Real.sqrt (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) ^ (2 * (Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)))) := by
    intro d hd ℓ c A hA hc
    have cross_prod_flatMap {N : ℕ} (L : List (Fin N)) (f : Fin N → List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (g : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN → ℝ) :
      ((L.flatMap f).map g).prod = (L.map (fun a => ((f a).map g).prod)).prod := by
      induction L with
      | nil => simp
      | cons a L ih => simp [List.flatMap_cons, ih]
    have cross_block_aggregate (N K : ℕ) (first : Fin N → Prop)
        [DecidablePred first] (r : Fin N → Fin 2 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (ins : Fin N → Fin K → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
        (norm : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN → ℝ) (ρ : ℝ) (F : Fin N → Fin K → ℝ)
        (hn : ∀ a, 0 ≤ norm a) (hρ : 0 ≤ ρ)
        (hr : ∀ i s, norm (r i s) ≤ ρ) (hi : ∀ i b, norm (ins i b) ≤ F i b) :
        let L := (List.finRange N).flatMap (fun i =>
          (if ¬ first i then [r i 0, r i 1] else []) ++ (List.finRange K).map (ins i))
        L.length = N*K + 2 * Fintype.card {i : Fin N // ¬ first i} ∧
        (L.map norm).prod ≤ (∏ i, ∏ b, F i b) * ρ ^ (2 * Fintype.card {i : Fin N // ¬ first i}) := by
      classical
      dsimp only
      have hcard : (Finset.univ.filter fun i : Fin N => ¬ first i).card = Fintype.card {i : Fin N // ¬ first i} := by
        exact (Fintype.card_subtype _).symm
      constructor
      · rw [List.length_flatMap, ← Fin.sum_univ_def]
        simp only [List.length_append, List.length_map, List.length_finRange]
        have hs : ∀ i : Fin N, (if ¬first i then [r i 0, r i 1] else []).length =
          2 * (if ¬first i then 1 else 0) := by intro i; split_ifs <;> simp
        simp_rw [hs]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, hcard]
        simp; omega
      · rw [cross_prod_flatMap, ← Fin.prod_univ_def]
        have hstep : ∀ i : Fin N,
          (((if ¬first i then [r i 0,r i 1] else []) ++ (List.finRange K).map (ins i)).map norm).prod ≤
          (∏ b, F i b) * (if ¬first i then ρ^2 else 1) := by
          intro i
          rw [List.map_append, List.prod_append]
          have hi' : (((List.finRange K).map (ins i)).map norm).prod ≤ ∏ b, F i b := by
            rw [List.map_map, ← Fin.prod_univ_def]
            exact Finset.prod_le_prod (fun b _ => hn _) (fun b _ => hi i b)
          by_cases hf : ¬ first i
          · simp only [if_pos hf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
            have hr' : norm (r i 0) * norm (r i 1) ≤ ρ^2 := by
              simpa only [pow_two] using mul_le_mul (hr i 0) (hr i 1) (hn _) hρ
            exact (mul_le_mul hr' hi' (List.prod_nonneg (by intro a ha; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha; exact hn _)) (by positivity)).trans_eq (mul_comm _ _)
          · simp only [if_neg hf, List.map_nil, List.prod_nil, one_mul, mul_one]
            exact hi'
        calc
          _ ≤ ∏ i : Fin N, ((∏ b, F i b) * (if ¬first i then ρ^2 else 1)) :=
            Finset.prod_le_prod (fun i _ => List.prod_nonneg (by intro a ha; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha; exact hn _)) (fun i _ => hstep i)
          _ = _ := by
            rw [Finset.prod_mul_distrib, Finset.prod_ite]
            simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
            rw [hcard, ← pow_mul]
    classical
    dsimp only
    intro e
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k => ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) := fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x => ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x => ∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x => (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|)
    let St := (Fin d → ℝ) → Eta → ℝ
    let reset : St → TB → St := fun P ab x eta => if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta
    let insP : St → TB → Fin Kp → St := fun P ab b x eta => if eta = chi ab then (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta) else P x eta
    let insN : St → TB → Fin Kp → St := fun N ab b x eta => if eta = chi ab then (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta) else N x eta
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let blockStep : St × St → ℕ → St × St := fun st i => ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)), (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
    let Pterm : St := ((List.range Nblk).foldl blockStep init).1
    let Nterm : St := ((List.range Nblk).foldl blockStep init).2
    let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
    let S := 2 ^ d + 3 * d - 2
    obtain ⟨blkR, blkI, e', Θ, hin, hout, hb⟩ :=
      native_cross_statopia_math_node_1793012228_cde4affc d hd ℓ c A hA hc i0 rfl e
    dsimp only at hb
    obtain ⟨hR, hI, hRv, hIv, hdepth, hdin, hdout, hwidth, hcoef, hcoord, hgeo, hprefix,
      hnormR, hnormI, hnorm, he⟩ := hb
    subst e'
    let L : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN := (List.finRange Nblk).flatMap (fun i =>
      (if ¬ first i then [blkR i 0, blkR i 1] else []) ++ (List.finRange Kp).map (blkI i))
    let ρ := Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2)
    let F : Fin Nblk → Fin Kp → ℝ := fun i b =>
      Real.sqrt (1 + 4 * (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
        ∑ k : TI, (c (cell b (dec i))) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2)
    have hn : ∀ T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T := by
      intro T
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      apply Finset.prod_nonneg
      intro j hj
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_nonneg
      rintro r ⟨I,J,_,_,rfl⟩
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    obtain ⟨hlen, hprodNorm⟩ := cross_block_aggregate Nblk Kp first blkR blkI PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct ρ F
      hn (Real.sqrt_nonneg _) hnormR hnormI
    have hnfirst : Fintype.card {i : Fin Nblk // ¬ first i} =
      Nblk - ∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) :=
      (native_cross_statopia_math_node_2294048655_a752c6ce d hd ℓ).2.2.2.2.2.1
    have hEraseProd : (∏ k ∈ (Finset.univ.erase i0 : Finset (Fin d)), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) =
        ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1 := by
      refine Finset.prod_bij
        (fun (k : Fin d) (hk : k ∈ Finset.univ.erase i0) =>
          (⟨k, (Finset.mem_erase.mp hk).1⟩ : TI))
        (fun k hk => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ hab
        exact congrArg Subtype.val hab
      · intro b _
        exact ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
      · intro k hk
        rfl
    have hmulprod : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0 * (∏ k ∈ (Finset.univ.erase i0 : Finset (Fin d)), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)
        = ∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
      rw [← Finset.prod_insert (show i0 ∉ Finset.univ.erase i0 by simp),
        Finset.insert_erase (Finset.mem_univ i0)]
    have hprod : (∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) = Kp * Nblk := by
      rw [← hmulprod, hEraseProd]
    have hcoordmem : ∀ k : Fin d, k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d ↔ k ≠ i0 := by
      intro k
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h hk
        have h0 : (k : ℕ) = 0 := by rw [hk]
        omega
      · intro hk
        apply Nat.pos_of_ne_zero
        intro h'
        exact hk (Fin.ext (by rw [h']))
    have hcoordTailSum : ∀ F : Fin d → ℝ, (∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, F k) = ∑ k : TI, F k.1 := by
      intro F
      refine Finset.sum_bij
        (fun (k : Fin d) (hk : k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d) => (⟨k, (hcoordmem k).1 hk⟩ : TI))
        (fun k hk => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ hab
        exact congrArg Subtype.val hab
      · intro b _
        exact ⟨b.1, (hcoordmem b.1).2 b.2, Subtype.ext rfl⟩
      · intro k hk
        rfl
    have hTBcard : Fintype.card TB = Nblk := by
      have h : Fintype.card TB = ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1 := by
        simp only [TB, Fintype.card_pi, Fintype.card_fin]
      rw [h]
    have hdecinj : Function.Injective (fun i : Fin Nblk => dec (i : ℕ)) :=
      (native_cross_statopia_math_node_2294048655_a752c6ce d hd ℓ).2.2.1
    have hdecbij : Function.Bijective (fun i : Fin Nblk => dec (i : ℕ)) := by
      refine ⟨hdecinj, ?_⟩
      have heq : Fintype.card (Fin Nblk) = Fintype.card TB := by
        rw [Fintype.card_fin, hTBcard]
      exact (Finite.injective_iff_surjective_of_equiv (α := Fin Nblk) (β := TB)
        (Fintype.equivOfCardEq heq)).mp hdecinj
    have hdecreindex : ∀ G : TB → ℝ, (∏ i : Fin Nblk, G (dec (i : ℕ))) = ∏ ab : TB, G ab := by
      intro G
      refine Finset.prod_bij (fun (i : Fin Nblk) (_ : i ∈ Finset.univ) => dec (i : ℕ))
        (fun i _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ hab
        exact hdecbij.1 hab
      · intro ab _
        obtain ⟨a, ha⟩ := hdecbij.2 ab
        exact ⟨a, Finset.mem_univ _, ha⟩
      · intro i _
        rfl
    have hprod_reindex : (∏ i : Fin Nblk, ∏ b : Fin Kp, F i b) =
        ∏ p : TB × Fin Kp, Real.sqrt (1 + 4 * (c (cell p.2 p.1)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
          ∑ k : TI, (c (cell p.2 p.1)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) := by
      rw [Fintype.prod_prod_type]
      exact hdecreindex (fun ab => ∏ b : Fin Kp, Real.sqrt (1 + 4 * (c (cell b ab)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 + ∑ k : TI, (c (cell b ab)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2))
    refine ⟨Θ, hin, hout, ?_, ?_, ?_, ?_⟩
    · change Θ.depth = _
      change Θ.depth = 2 * L.length at hdepth
      rw [hprod]
      change Θ.depth = 2 * (Kp * Nblk) + 4 * (Nblk - ∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))
      rw [hdepth, hlen, hnfirst]
      ring
    · intro j hj
      have hh := hwidth j hj
      have hp : 0 < 2 ^ d := Nat.two_pow_pos d
      have hweq : 2 ^ d + 3 * d - 2 + d + 1 = 2 ^ d + 4 * d - 1 := by omega
      simpa only [hweq] using hh
    · intro x hx y hy hycoord hycoef hygeo
      have hembed : y = fun i : Fin S => match e i with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr k) => x k := by
        funext i
        obtain ⟨p,rfl⟩ := e.symm.surjective i
        cases p with
        | inl p => simpa only [Equiv.apply_symm_apply] using hycoef p.1 p.2
        | inr q => cases q with
          | inl p => simpa only [Equiv.apply_symm_apply] using hygeo p.1 p.2
          | inr k => simpa only [Equiv.apply_symm_apply] using hycoord k
      subst y
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · intro k
        convert hcoord x hx k using 1
        apply congrArg₂ Θ.eval
        · funext j
          cases hq : e (Fin.cast hin j) with
          | inl p => simp only [hq]
          | inr q => cases q <;> simp only [hq]
        · exact Fin.ext rfl
      · intro k gam
        convert hgeo x hx k gam using 1
        apply congrArg₂ Θ.eval
        · funext j
          cases hq : e (Fin.cast hin j) with
          | inl p => simp only [hq]
          | inr q => cases q <;> simp only [hq]
        · exact Fin.ext rfl
      intro eta sigma
      have hh := hcoef x hx eta sigma
      have ht := (native_cross_statopia_math_node_3290740256_41ef7fab d hd ℓ c A hA hc).1 eta x hx
      simp only [dite_eq_ite, ← funext_iff] at hh
      dsimp only at ht
      simp only [dite_eq_ite, ← funext_iff] at ht
      by_cases hs : (sigma : ℕ) = 0
      · simp only [if_pos hs] at hh ⊢
        apply Eq.trans ?_ ht.1
        convert hh using 1
        · apply congrArg₂ Θ.eval
          · funext j
            cases hq : e (Fin.cast hin j) with
            | inl p => simp only [hq]
            | inr q => cases q <;> simp only [hq]
          · exact Fin.ext rfl
      · simp only [if_neg hs] at hh ⊢
        apply Eq.trans ?_ ht.2
        convert hh using 1
        · apply congrArg₂ Θ.eval
          · funext j
            cases hq : e (Fin.cast hin j) with
            | inl p => simp only [hq]
            | inr q => cases q <;> simp only [hq]
          · exact Fin.ext rfl
    · have hn' := hnorm.trans hprodNorm
      rw [hnfirst, hprod_reindex] at hn'
      change Θ.splitNormProduct ≤
        (∏ p : TB × Fin Kp, Real.sqrt (1 + 4 * (c (cell p.2 p.1)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
          ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c (cell p.2 p.1)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) *
          (Real.sqrt (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) ^ (2 * (Nblk - ∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)))
      simp_rw [hcoordTailSum]
      exact hn'
  exact ⟨native_cross_statopia_math_node_1710804949_c6f16f91,native_cross_statopia_math_node_2294048655_a752c6ce,native_cross_statopia_math_node_3290740256_41ef7fab,native_cross_statopia_math_node_1371033756_c9dc6cca⟩
  /- @proof-region region.target-node.session.415b997943e6da3e end -/

end

end Statlib.Imported

