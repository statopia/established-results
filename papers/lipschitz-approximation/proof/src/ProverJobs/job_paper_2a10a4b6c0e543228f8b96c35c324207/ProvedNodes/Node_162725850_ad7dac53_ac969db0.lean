import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1820379602_feaff62a_cb191ebd
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_269072151_248358dc_bfce4391
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_50643542_73101b92_06704531
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_531190464_06763d63_1163a247
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_918316665_a0e3b392_8753903d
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
theorem statopia_math_node_162725850_ad7dac53 : (∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k =>
      ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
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
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let blockStep : St × St → ℕ → St × St := fun st i =>
      ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)),
       (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
    let Pterm : St := ((List.range Nblk).foldl blockStep init).1
    let Nterm : St := ((List.range Nblk).foldl blockStep init).2
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Θ.dim 0 = d)
      (hout : Θ.dim (Θ.depth + 1) = 2 ^ d + 3 * d - 2)
      (e : Fin (2 ^ d + 3 * d - 2) ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)),
      Θ.depth = 2 * (∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) +
          4 * ((∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))) ∧
      (∀ j : ℕ, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
      (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (xi : Eta) (sigma : Fin 2),
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inl (xi, sigma)))) =
          (if (sigma : ℕ) = 0 then Pterm x xi else Nterm x xi)) ∧
      (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d,
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
      (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (k : TI) (gam : Fin 2),
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) = 0) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤
        (∏ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
            Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
              ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) *
          (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) ^ (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) ∧
(∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k =>
      ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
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
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let blockStep : St × St → ℕ → St × St := fun st i =>
      ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)),
       (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
    let Pterm : St := ((List.range Nblk).foldl blockStep init).1
    let Nterm : St := ((List.range Nblk).foldl blockStep init).2
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Θ.dim 0 = d)
      (hout : Θ.dim (Θ.depth + 1) = 2 ^ d + 3 * d - 2)
      (e : Fin (2 ^ d + 3 * d - 2) ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)),
      Θ.depth = 2 * (∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) +
          4 * ((∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))) ∧
      (∀ j : ℕ, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
      (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (xi : Eta) (sigma : Fin 2),
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inl (xi, sigma)))) =
          (if (sigma : ℕ) = 0 then Pterm x xi else Nterm x xi)) ∧
      (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d,
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
      (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (k : TI) (gam : Fin 2),
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) = 0) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤
        (∏ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
            Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
              ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) *
          (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) ^ (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) ∧
(∀ (d : ℕ) (hd : 2 ≤ d)
    (ℓ : Fin d → ℕ) (k : Fin d)
    (Y : Fin 2 → ℕ → ℝ → ℝ)
    (hY0 : ∀ (γ : Fin 2) (x : ℝ), Y γ 0 x = 0)
    (hYstep : ∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      Y γ ((n : ℕ) + 1) x =
        if (n : ℕ) % 2 = (γ : ℕ) then
          max (Y γ (n : ℕ) x)
            (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
                - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0))
        else Y γ (n : ℕ) x),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (hin : Θ.dim 0 = 2)
      (hout : Θ.dim (Θ.depth + 1) = 2),
      (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ 5) ∧
        ∀ (xv : ℝ), xv ∈ Set.Icc (0 : ℝ) 1 → ∀ i : Fin 2,
          Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then Y 0 0 xv else xv)
            (Fin.cast hout.symm i) = Y i (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) xv) ∧
(∀ (N : ℕ) (hN : 2 ≤ N)
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (a : ι → Fin 2 → Fin N) (cd : ι → Fin N) (Θb : ι → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : ∀ i, 0 < (Θb i).depth)
    (hinb : ∀ i, (Θb i).dim 0 = 2)
    (houtb : ∀ i, (Θb i).dim ((Θb i).depth + 1) = 2)
    (hwidth : ∀ i, ∀ j, j ≤ (Θb i).depth + 1 → (Θb i).dim j ≤ 5)
    (ha : ∀ i, a i 0 ≠ a i 1)
    (hcd : ∀ i j γ, cd i ≠ a j γ)
    (hdisj : ∀ i j, i ≠ j → ∀ γ γ' : Fin 2, a i γ ≠ a j γ'),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Θ.dim 0 = N) (hout : Θ.dim (Θ.depth + 1) = N),
      Θ.depth = ∑ i, (Θb i).depth ∧
      (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ N + 3) ∧
      (∀ (z : Fin N → ℝ),
        (∀ q, (∀ i γ, q ≠ a i γ) → 0 ≤ z q) →
        (∀ i γ, 0 ≤ (Θb i).eval
          (fun j : Fin ((Θb i).dim 0) => if (j : ℕ) = 0 then 0 else z (cd i))
          (Fin.cast (houtb i).symm γ)) →
        (∀ q, (∀ i γ, q ≠ a i γ) →
          Θ.eval (fun j : Fin (Θ.dim 0) => z (Fin.cast hin j))
            (Fin.cast hout.symm q) = z q) ∧
        (∀ i γ, Θ.eval (fun j : Fin (Θ.dim 0) => z (Fin.cast hin j))
            (Fin.cast hout.symm (a i γ))
          = (Θb i).eval
              (fun j : Fin ((Θb i).dim 0) => if (j : ℕ) = 0 then 0 else z (cd i))
              (Fin.cast (houtb i).symm γ)))) := by
  /- @proof-region region.target-node.session.5f364d9592b6e7fe begin -/
  have native_cross_statopia_math_node_1654039515_890a311e : ∀ (W n m : ℕ) (Θs Ψ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (D0 : ℕ)
    (hd : Θs.depth = D0) (h0 : Θs.dim 0 = n) (ho : Θs.dim (D0 + 1) = m)
    (hi : Ψ.dim 0 = m)
    (hws : ∀ j, j ≤ D0 + 1 → Θs.dim j ≤ W)
    (hwΨ : ∀ j, j ≤ Ψ.depth + 1 → Ψ.dim j ≤ W),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = D0 + Ψ.depth) (hin : Θ.dim 0 = n)
      (hout : Θ.dim (Θ.depth + 1) = Ψ.dim (Ψ.depth + 1)),
      (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ W) ∧
        ∀ (x : Fin n → ℝ) (i : Fin (Ψ.dim (Ψ.depth + 1))),
          Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm i) =
            Ψ.eval (fun q : Fin (Ψ.dim 0) =>
              Θs.eval (fun j : Fin (Θs.dim 0) => x (Fin.cast h0 j))
                (Fin.cast (hi.trans (((congrArg (fun t => Θs.dim (t + 1)) hd).trans ho).symm)) q)) i := statopia_math_node_918316665_a0e3b392.2.1
  have native_cross_statopia_math_node_4042412331_12f7e441 : (∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0),
        ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
          (hin : Theta.dim 0 = Theta1.dim 0)
          (hmid : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
          (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
          (∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j) ∧
          (∀ t : ℕ, t ≤ Theta2.depth →
            Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1)) ∧
          (∀ j : ℕ, j ≤ Theta.depth + 1 →
            Theta.dim j ≤ max ((Finset.range (Theta1.depth + 2)).sup Theta1.dim)
              ((Finset.range (Theta2.depth + 2)).sup Theta2.dim)) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2 ∧
          (∀ (x : Fin (Theta1.dim 0) → ℝ) (i : Fin (Theta2.dim (Theta2.depth + 1))),
            Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                (Fin.cast hout.symm i) =
              Theta2.eval (fun q : Fin (Theta2.dim 0) =>
                Theta1.eval x (Fin.cast h12.symm q)) i)) ∧
      (∀ (m W : ℕ) (hW : m ≤ W) (Theta0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
          (h0 : Theta0.dim 0 = m) (hout0 : Theta0.dim (Theta0.depth + 1) = m)
          (hw0 : ∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta0.dim j ≤ W)
          (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
        ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta0.depth)
          (hin : Theta.dim 0 = W)
          (hout : Theta.dim (Theta.depth + 1) = W),
          (∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta.dim j = Theta0.dim j + (W - m)) ∧
          (∀ j : ℕ,
            Theta.dim j ≤ W + ((Finset.range (Theta0.depth + 2)).sup Theta0.dim - m)) ∧
          (∀ j : ℕ, j ≤ Theta0.depth →
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j)) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0) ∧
          (∀ (x : Fin W → ℝ), (∀ t : Fin (W - m), 0 ≤ x (e.symm (Sum.inr t))) →
            ∀ i : Fin W,
              Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                  (Fin.cast hout.symm i) =
                (match e i with
                  | Sum.inl a =>
                    Theta0.eval
                      (fun i' : Fin (Theta0.dim 0) => x (e.symm (Sum.inl (Fin.cast h0 i'))))
                      (Fin.cast hout0.symm a)
                  | Sum.inr t => x (e.symm (Sum.inr t))))) := statopia_math_node_50643542_73101b92.1
  have native_cross_statopia_math_node_17601390_fc1ad531 : (∀ (c t h : ℝ), 0 ≤ c → 0 < h →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = 2) (h1 : Θ.dim 1 = 5)
          (h2 : Θ.dim 2 = 3) (h3 : Θ.dim 3 = 2) (hout : Θ.dim (Θ.depth + 1) = 2),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 5) ∧
            ∀ (H z : ℝ), 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
              (fun i : Fin 2 =>
                  Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then H else z)
                    (Fin.cast hout.symm i)) =
                fun i : Fin 2 =>
                  if (i : ℕ) = 0 then max H (c * max 0 (h / 2 - |z - t|)) else z) ∧
      (∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ), 0 ≤ B → (∀ k, α k < β k) →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1) (h1 : Θ.dim 1 = 2 * n + 1)
          (h2 : Θ.dim 2 = n + 2) (h3 : Θ.dim 3 = n + 1) (hout : Θ.dim (Θ.depth + 1) = n + 1),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 3) ∧
            ∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (n + 1) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
                  (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
        (∀ (n : ℕ) (c t h : ℝ) (M α β : Fin n → ℝ), 0 ≤ c → 0 < h → (∀ k, α k < β k) →
          (∀ k, 0 ≤ M k) →
          ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 2) (h1 : Θ.dim 1 = 2 * n + 4)
            (h2 : Θ.dim 2 = n + 3) (h3 : Θ.dim 3 = n + 2) (hout : Θ.dim (Θ.depth + 1) = n + 2),
            (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 4) ∧
              ∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
                (fun i : Fin (n + 2) =>
                    Θ.eval
                      (fun j : Fin (Θ.dim 0) =>
                        @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                          (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (Fin.cast h0 j))
                      (Fin.cast hout.symm i)) =
                  @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
                    (max H
                      (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0))
                    (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) := statopia_math_node_50643542_73101b92.2.2.2.2.1
  have native_cross_statopia_math_node_2227831066_4665857d : ∀ (m W : ℕ) (hmW : m ≤ W)
    (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
    (∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (_hdepth : Θ.depth = 0) (h0 : Θ.dim 0 = m) (h1 : Θ.dim 1 = W)
        (hout : Θ.dim (Θ.depth + 1) = W),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ 1 ∧
          ∀ x : Fin m → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube m →
            (fun j : Fin W =>
                Θ.eval (fun k : Fin (Θ.dim 0) => x (Fin.cast h0 k)) (Fin.cast hout.symm j)) =
              fun j : Fin W => match e j with
                | Sum.inl i => x i
                | Sum.inr _ => 0) ∧
      (∃ (Θ' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (_hdepth : Θ'.depth = 0) (h0 : Θ'.dim 0 = W) (h1 : Θ'.dim 1 = m)
        (hout : Θ'.dim (Θ'.depth + 1) = m),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ' ≤ 1 ∧
          ∀ y : Fin W → ℝ, (∀ i : Fin m, 0 ≤ y (e.symm (Sum.inl i))) →
            (fun i : Fin m =>
                Θ'.eval (fun k : Fin (Θ'.dim 0) => y (Fin.cast h0 k)) (Fin.cast hout.symm i)) =
              fun i : Fin m => y (e.symm (Sum.inl i))) := statopia_math_node_50643542_73101b92.2.2.2.2.2.1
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
  have native_cross_statopia_math_node_686620753_29e3d6fb : (∀ (c t h : ℝ), 0 ≤ c → 0 < h →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = 2) (h3 : Θ.dim 3 = 2)
          (hout : Θ.dim (Θ.depth + 1) = 2),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 5) ∧
            (∀ (H z : ℝ), 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
              (fun i : Fin 2 =>
                  Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then H else z)
                    (Fin.cast hout.symm i)) =
                fun i : Fin 2 =>
                  if (i : ℕ) = 0 then max H (c * max 0 (h / 2 - |z - t|)) else z) ∧
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + c ^ 2)) ∧
      (∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ), 0 ≤ B → (∀ k, α k < β k) →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1) (h3 : Θ.dim 3 = n + 1)
          (hout : Θ.dim (Θ.depth + 1) = n + 1),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 2) ∧
            (∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H → H ≤ B →
                (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (n + 1) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
                  (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤
                Real.sqrt (1 + ∑ k : Fin n, (B / (β k - α k)) ^ 2)) ∧
      (∀ (n : ℕ) (c t h : ℝ) (M α β : Fin n → ℝ), 0 ≤ c → 0 < h → (∀ k, α k < β k) →
        (∀ k, 0 ≤ M k) →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 2) (h3 : Θ.dim 3 = n + 2)
          (hout : Θ.dim (Θ.depth + 1) = n + 2),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 4) ∧
            (∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → y ∈ Set.Icc (0 : ℝ) 1 →
                (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (n + 2) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
                        (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
                  (max H
                    (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (β k - z k) 0))
                  (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) ∧
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤
                Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2)) := statopia_math_node_1820379602_feaff62a.2.2.2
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
      Nonempty ({i : Fin Nblk // ¬ first i} ≃ Fin (Nblk - (∏ k : TI, min 2 (K k)))) := statopia_math_node_269072151_248358dc.2.1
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
          (Real.sqrt (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) ^ (2 * (Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)))) := statopia_math_node_269072151_248358dc.2.2.2
  have native_cross_statopia_math_node_1450273717_b9108022 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k =>
      ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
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
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let blockStep : St × St → ℕ → St × St := fun st i =>
      ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)),
       (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
    let Pterm : St := ((List.range Nblk).foldl blockStep init).1
    let Nterm : St := ((List.range Nblk).foldl blockStep init).2
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Θ.dim 0 = d)
      (hout : Θ.dim (Θ.depth + 1) = 2 ^ d + 3 * d - 2)
      (e : Fin (2 ^ d + 3 * d - 2) ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)),
      Θ.depth = 2 * (∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) +
          4 * ((∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))) ∧
      (∀ j : ℕ, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
      (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (xi : Eta) (sigma : Fin 2),
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inl (xi, sigma)))) =
          (if (sigma : ℕ) = 0 then Pterm x xi else Nterm x xi)) ∧
      (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d,
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
      (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (k : TI) (gam : Fin 2),
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) = 0) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤
        (∏ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
            Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
              ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) *
          (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) ^ (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) := by
    intro d hd ℓ c A hA hc
    have hcomp := native_cross_statopia_math_node_4042412331_12f7e441
    have hemp := native_cross_statopia_math_node_2227831066_4665857d
    have hblk0 := native_cross_statopia_math_node_17601390_fc1ad531
    have hblk := native_cross_statopia_math_node_686620753_29e3d6fb
    have hval := native_cross_statopia_math_node_408083038_222cbc2d
    have hcomb := native_cross_statopia_math_node_2294048655_a752c6ce
    have hfuse := native_cross_statopia_math_node_1654039515_890a311e
    have hlev1 : ∀ k : Fin d, 1 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := fun k => by
      have h : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]
        exact pow_pos (by norm_num) _
      omega
    have hlevpos : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k :=
      fun k => lt_of_lt_of_le Nat.zero_lt_one (hlev1 k)
    have hmeshpos : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := fun k => by
      have h : (0 : ℝ) < (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k : ℝ) := by
        have hk : (0 : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := hlevpos k
        exact_mod_cast hk
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh]
      exact inv_pos.mpr h
    have hmeshne : ∀ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ≠ 0 := fun k => ne_of_gt (hmeshpos k)
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let Eta := (k : TI) → Fin 2
    have hTIcard : Fintype.card TI = d - 1 := by
      have h := Fintype.card_subtype_compl (α := Fin d) (p := fun k : Fin d => k = i0)
      rw [Fintype.card_fin] at h
      have hsingle : Fintype.card {k : Fin d // k = i0} = 1 := by
        rw [← Finset.card_univ]
        rw [show (Finset.univ : Finset {k : Fin d // k = i0}) = {⟨i0, rfl⟩} from
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨Finset.mem_univ _, fun b _ => Subtype.ext b.2⟩]
        exact Finset.card_singleton _
      show Fintype.card {k : Fin d // ¬ (k = i0)} = d - 1
      omega
    have hEtacard : Fintype.card Eta = 2 ^ (d - 1) := by
      have h : Fintype.card Eta = ∏ _k : TI, 2 := by
        simp only [Eta, Fintype.card_pi, Fintype.card_fin]
      rw [h]
      simp [hTIcard]
    have hpow : 2 ^ (d - 1) * 2 = 2 ^ d := by
      have hd1 : d - 1 + 1 = d := by omega
      calc 2 ^ (d - 1) * 2 = 2 ^ (d - 1 + 1) := by rw [pow_succ]
        _ = 2 ^ d := by rw [hd1]
    have hcardeq : Fintype.card (Fin (2 ^ d + 3 * d - 2)) =
        Fintype.card ((Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)) := by
      simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, hEtacard, hTIcard, hpow]
      omega
    have he : Fin (2 ^ d + 3 * d - 2) ≃ ((Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)) :=
      Fintype.equivOfCardEq hcardeq
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    have hWd : d ≤ 2 ^ d + 3 * d - 2 := by
      have h2 : 0 < 2 ^ d := pow_pos (by norm_num) d
      omega
    have hKppos : 0 < Kp := hlevpos i0
    have hNblkpos : 0 < Nblk := Finset.prod_pos (fun k _ => hlevpos k.1)
    have hpblkle : (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)) ≤ Nblk :=
      Finset.prod_le_prod (fun k _ => Nat.zero_le _) (fun k _ => min_le_right _ _)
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
    have hNblkTail : (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) = Nblk := by
      show (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) = ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
      refine Finset.prod_bij
        (fun (k : Fin d) (hk : k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d) => (⟨k, (hcoordmem k).1 hk⟩ : TI))
        (fun k hk => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ hab
        exact congrArg Subtype.val hab
      · intro b _
        exact ⟨b.1, (hcoordmem b.1).2 b.2, Subtype.ext rfl⟩
      · intro k hk
        rfl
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
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) := fun b ab k =>
      if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    have hcell_inj : Function.Injective (fun p : TB × Fin Kp => cell p.2 p.1) := by
      intro p q hpq
      have hv : ∀ k : Fin d, cell p.2 p.1 k = cell q.2 q.1 k := fun k => congrFun hpq k
      have hb : p.2 = q.2 := by
        have h := hv i0
        simpa only [cell, dif_pos rfl] using h
      have hab : p.1 = q.1 := by
        funext k
        have h := hv k.1
        simpa only [cell, dif_neg k.2] using h
      exact Prod.ext hab hb
    have hcell_surj : Function.Surjective (fun p : TB × Fin Kp => cell p.2 p.1) := by
      intro a
      refine ⟨((fun k : TI => a k.1), a i0), ?_⟩
      funext k
      by_cases hk : k = i0
      · rw [hk]
        simp only [cell, dif_pos rfl]
      · simp only [cell, dif_neg hk]
    have hcellprod : ∀ F : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ,
        (∏ a, F a) = ∏ p : TB × Fin Kp, F (cell p.2 p.1) := by
      intro F
      refine Finset.prod_bij
        (fun (a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) _ => ((fun k : TI => a k.1), a i0))
        (fun a _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ hab
        have h1 : (fun k : TI => a k.1) = (fun k : TI => b k.1) := congrArg Prod.fst hab
        have h2 : a i0 = b i0 := congrArg Prod.snd hab
        funext k
        by_cases hk : k = i0
        · rw [hk]; exact h2
        · exact congrFun h1 ⟨k, hk⟩
      · intro p _
        refine ⟨cell p.2 p.1, Finset.mem_univ _, ?_⟩
        refine Prod.ext ?_ ?_
        · funext k
          simp only [cell, dif_neg k.2]
          congr 1
        · simp only [cell, dif_pos rfl]
      · intro a _
        have hcell : cell (a i0) (fun k : TI => a k.1) = a := by
          funext k
          by_cases hk : k = i0
          · rw [hk]
            simp only [cell, dif_pos rfl]
          · simp only [cell, dif_neg hk]
        rw [hcell]
    let pre : TI → ℕ := fun k =>
      ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    have hprepos : ∀ k : TI, 0 < pre k := (hcomb d hd ℓ).1
    have hTBcard : Fintype.card TB = Nblk := by
      have h : Fintype.card TB = ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1 := by
        simp only [TB, Fintype.card_pi, Fintype.card_fin]
      rw [h]
    have hdecinj : Function.Injective (fun i : Fin Nblk => dec (i : ℕ)) :=
      (hcomb d hd ℓ).2.2.1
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
    let S : ℕ := 2 ^ d + 3 * d - 2
    have hWd' : d ≤ S := hWd
    have hScard : Fintype.card (Fin S) = Fintype.card (Fin d ⊕ Fin (S - d)) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    let eemb : Fin S ≃ Fin d ⊕ Fin (S - d) := Fintype.equivOfCardEq hScard
    obtain ⟨Θemb, hdemb, h0emb, h1emb, houtemb, hnormemb, hvalemb⟩ := (hemp d S hWd' eemb).1
    have hembW : ∀ j : ℕ, j ≤ Θemb.depth + 1 → Θemb.dim j ≤ S := by
      intro j hj
      have hj1 : j ≤ 1 := by omega
      interval_cases j
      · rw [h0emb]; exact hWd'
      · rw [h1emb]
    have hnormRHS :
        (∏ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
            Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
              ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) =
          ∏ p : TB × Fin Kp,
            Real.sqrt (1 + 4 * (c (cell p.2 p.1)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
              ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c (cell p.2 p.1)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) :=
      hcellprod (fun a => Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
        ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2))
    have hsum_nonneg : (0 : ℝ) ≤ ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2 :=
      Finset.sum_nonneg (fun k _ => by positivity)
    have hrho2 : (Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2)) ^ 2 =
        1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2 :=
      Real.sq_sqrt (by linarith)
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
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
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let blockStep : St × St → ℕ → St × St := fun st i =>
      ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)),
       (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St := fun st p =>
      match p.2 with
      | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
      | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b)
    let gop : ℕ → List (ℕ × Option (Fin Kp)) := fun i =>
      (i, none) :: (List.finRange Kp).map (fun b => (i, some b))
    let ops : List (ℕ × Option (Fin Kp)) := (List.range Nblk).flatMap gop
    have hfoldAppend : ∀ (l₁ l₂ : List (ℕ × Option (Fin Kp))) (a : St × St),
        (l₁ ++ l₂).foldl oneStep a = l₂.foldl oneStep (l₁.foldl oneStep a) := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ a; rfl
      | cons x xs ih => intro l₂ a; exact ih l₂ (oneStep a x)
    have hfoldMap : ∀ (i : ℕ) (L : List (Fin Kp)) (s : St × St),
        (L.map (fun b => (i, some b))).foldl oneStep s
          = L.foldl (fun s b => oneStep s (i, some b)) s := by
      intro i L
      induction L with
      | nil => intro s; rfl
      | cons b bs ih => intro s; exact ih (oneStep s (i, some b))
    have hfoldPair : ∀ (i : ℕ) (L : List (Fin Kp)) (s : St × St),
        (L.foldl (fun s b => oneStep s (i, some b)) s).1
            = L.foldl (fun P b => insP P (dec i) b) s.1 ∧
          (L.foldl (fun s b => oneStep s (i, some b)) s).2
            = L.foldl (fun N b => insN N (dec i) b) s.2 := by
      intro i L
      induction L with
      | nil => intro s; exact ⟨rfl, rfl⟩
      | cons b bs ih =>
          intro s
          obtain ⟨h1, h2⟩ := ih (oneStep s (i, some b))
          exact ⟨h1, h2⟩
    have hgi : ∀ (i : ℕ) (s : St × St),
        (gop i).foldl oneStep s = blockStep s i := by
      intro i s
      show ((List.finRange Kp).map (fun b => (i, some b))).foldl oneStep (oneStep s (i, none))
          = blockStep s i
      rw [hfoldMap i (List.finRange Kp) (oneStep s (i, none))]
      obtain ⟨h1, h2⟩ := hfoldPair i (List.finRange Kp) (oneStep s (i, none))
      exact Prod.ext h1 h2
    have hflatCons : ∀ (i : ℕ) (L : List ℕ), (i :: L).flatMap gop = gop i ++ L.flatMap gop := by
      intro i L
      rfl
    have hops : ∀ (L : List ℕ) (s : St × St),
        (L.flatMap gop).foldl oneStep s = L.foldl blockStep s := by
      intro L
      induction L with
      | nil => intro s; rfl
      | cons i L ih =>
          intro s
          rw [hflatCons i L, hfoldAppend (gop i) (L.flatMap gop) s, hgi i s]
          exact ih (blockStep s i)
    have hfoldEq : (ops.foldl oneStep init) = (List.range Nblk).foldl blockStep init :=
      hops (List.range Nblk) init
    have hPT_range : ∀ (eta : Eta) (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        0 ≤ ((List.range Nblk).foldl blockStep init).1 x eta ∧
          ((List.range Nblk).foldl blockStep init).1 x eta ≤ A ∧
          0 ≤ ((List.range Nblk).foldl blockStep init).2 x eta ∧
          ((List.range Nblk).foldl blockStep init).2 x eta ≤ A := by
      intro eta x hx
      obtain ⟨-, -, hterm, -, -⟩ := hval d hd ℓ c A hA hc
      have h := hterm eta x hx
      simpa only [← hfoldEq] using h
    let eTI : Fin (d - 1) ≃ TI :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact hTIcard.symm)
    have hsumTI : ∀ f : TI → ℝ, (∑ k : Fin (d - 1), f (eTI k)) = ∑ k : TI, f k := by
      intro f
      refine Finset.sum_bij (fun (k : Fin (d - 1)) (_ : k ∈ Finset.univ) => eTI k)
        (fun k _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ hab
        exact eTI.injective hab
      · intro b _
        exact ⟨eTI.symm b, Finset.mem_univ _, eTI.apply_symm_apply b⟩
      · intro k _
        rfl
    have hprodTI : ∀ f : TI → ℝ, (∏ k : Fin (d - 1), f (eTI k)) = ∏ k : TI, f k := by
      intro f
      refine Finset.prod_bij (fun (k : Fin (d - 1)) (_ : k ∈ Finset.univ) => eTI k)
        (fun k _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a _ b _ hab
        exact eTI.injective hab
      · intro b _
        exact ⟨eTI.symm b, Finset.mem_univ _, eTI.apply_symm_apply b⟩
      · intro k _
        rfl
    let alphaT : TB → Fin (d - 1) → ℝ := fun ab k =>
      (ab (eTI k) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1 - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1
    let betaT : TB → Fin (d - 1) → ℝ := fun ab k =>
      (ab (eTI k) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1
    have hltT : ∀ (ab : TB) (k : Fin (d - 1)), alphaT ab k < betaT ab k := by
      intro ab k
      have h := hmeshpos (eTI k).1
      simp only [alphaT, betaT]
      linarith
    have hbeta_alpha : ∀ (ab : TB) (k : Fin (d - 1)),
        betaT ab k - alphaT ab k = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1 := by
      intro ab k
      simp only [alphaT, betaT]
      ring
    have hreset_blk : ∀ ab : TB,
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = d - 1 + 1)
          (h3 : Θ.dim 3 = d - 1 + 1) (hout : Θ.dim (Θ.depth + 1) = d - 1 + 1),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * (d - 1) + 2) ∧
            (∀ (H : ℝ) (z : Fin (d - 1) → ℝ), 0 ≤ H → H ≤ A →
                (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (d - 1 + 1) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ) H z (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ)
                  (min H (∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) *
                    max (betaT ab k - z k) 0)) z) ∧
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤
              Real.sqrt (1 + ∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) ^ 2) :=
      fun ab => (hblk.2.1) (d - 1) A (alphaT ab) (betaT ab) hA (hltT ab)
    have hreset_norm : ∀ ab : TB,
        Real.sqrt (1 + ∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) ^ 2) =
          Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) := by
      intro ab
      have h : (∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) ^ 2) =
          ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2 := by
        rw [Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => by
          rw [hbeta_alpha ab k, div_pow])]
        exact hsumTI (fun k : TI => A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2)
      rw [h]
    have hcle : ∀ (ab : TB) (b : Fin Kp), (0 : ℝ) ≤ 2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := by
      intro ab b
      apply div_nonneg
      · positivity
      · exact le_of_lt (hmeshpos i0)
    have hMle : ∀ (ab : TB) (b : Fin Kp) (k : Fin (d - 1)),
        (0 : ℝ) ≤ |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1 := by
      intro ab b k
      apply div_nonneg
      · positivity
      · exact le_of_lt (hmeshpos (eTI k).1)
    have hsumTI_R : ∀ (ab : TB) (x : Fin d → ℝ),
        (∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) * max (betaT ab k - x (eTI k).1) 0)
          = Rfun ab x := by
      intro ab x
      have h1 : (∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) *
            max (betaT ab k - x (eTI k).1) 0) =
          ∑ k : Fin (d - 1), (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1) *
            max ((ab (eTI k) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1 - x (eTI k).1) 0 := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hbeta_alpha ab k]
      have h2 : (∑ k : Fin (d - 1), (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1) *
            max ((ab (eTI k) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1 - x (eTI k).1) 0) =
          ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0 :=
        hsumTI (fun k : TI => (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0)
      rw [h1, h2]
    have hsumTI_m : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
        (∑ k : Fin (d - 1), (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1) * max (betaT ab k - x (eTI k).1) 0)
          = mfun ab b x := by
      intro ab b x
      have h1 : (∑ k : Fin (d - 1), (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1) *
            max (betaT ab k - x (eTI k).1) 0) =
          ∑ k : Fin (d - 1), (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1) *
            max ((ab (eTI k) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1 - x (eTI k).1) 0 := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [betaT]
      have h2 : (∑ k : Fin (d - 1), (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1) *
            max ((ab (eTI k) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1 - x (eTI k).1) 0) =
          ∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0 :=
        hsumTI (fun k : TI => (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 - x k.1) 0)
      rw [h1, h2]
    have hqfun_eq : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
        (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) *
            max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ i0 b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|) = qfun ab b x := by
      intro ab b x
      simp only [qfun, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord]
    have hins_blk := fun (ab : TB) (b : Fin Kp) =>
      (hblk.2.2) (d - 1) (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ i0 b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero)
        (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) (fun k => |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1) (alphaT ab) (betaT ab)
        (hcle ab b) (hmeshpos i0) (hltT ab) (hMle ab b)
    have hRfun_nonneg : ∀ (ab : TB) (x : Fin d → ℝ), 0 ≤ Rfun ab x := by
      intro ab x
      refine Finset.sum_nonneg (fun k _ => ?_)
      have h1 : (0 : ℝ) ≤ A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 := div_nonneg hA (le_of_lt (hmeshpos k.1))
      exact mul_nonneg h1 (le_max_right _ _)
    have hmin_zero : ∀ (ab : TB) (x : Fin d → ℝ), min 0 (Rfun ab x) = 0 :=
      fun ab x => min_eq_left (hRfun_nonneg ab x)
    have hmfun_nonneg : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), 0 ≤ mfun ab b x := by
      intro ab b x
      refine Finset.sum_nonneg (fun k _ => ?_)
      have h1 : (0 : ℝ) ≤ |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 :=
        div_nonneg (abs_nonneg _) (le_of_lt (hmeshpos k.1))
      exact mul_nonneg h1 (le_max_right _ _)
    have hzero_case : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (H : ℝ), 0 ≤ H →
        max H (0 - mfun ab b x) = H := by
      intro ab b x H hH
      exact max_eq_left (by linarith [hmfun_nonneg ab b x])
    have hwidtharith : S + (d + 1) = 2 ^ d + 4 * d - 1 := by
      simp only [S]
      omega
    have hdeptharith :
        2 * (Nblk * Kp) + 4 * (Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))) =
          2 * (∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) + 4 * (Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))) := by
      rw [Nat.mul_comm Nblk Kp, ← hprod]
    let zof : (Fin d → ℝ) → Fin (d - 1) → ℝ := fun x k => x (eTI k).1
    have hzIcc : ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k, zof x k ∈ Set.Icc (0 : ℝ) 1 :=
      fun x hx k => hx (eTI k).1
    have hresetsum : ∀ (ab : TB) (x : Fin d → ℝ),
        (∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) * max (betaT ab k - zof x k) 0)
          = Rfun ab x :=
      fun ab x => hsumTI_R ab x
    have hreset_val : ∀ (ab : TB) (x : Fin d → ℝ) (H : ℝ),
        @Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ)
            (min H (∑ k : Fin (d - 1), (A / (betaT ab k - alphaT ab k)) *
              max (betaT ab k - zof x k) 0)) (zof x)
          = @Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ) (min H (Rfun ab x)) (zof x) := by
      intro ab x H
      rw [hresetsum ab x]
    have hins_val : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (H : ℝ),
        max H ((2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) *
            max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ i0 b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|) -
          ∑ k : Fin (d - 1), (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1) * max (betaT ab k - zof x k) 0)
          = max H (qfun ab b x - mfun ab b x) := by
      intro ab b x H
      rw [hqfun_eq ab b x, hsumTI_m ab b x]
    have hreset_other : ∀ (P : St) (ab : TB) (x : Fin d → ℝ) (eta : Eta), eta ≠ chi ab →
        reset P ab x eta = P x eta := by
      intro P ab x eta h
      simp only [reset, if_neg h]
    have hinsP_other : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
        eta ≠ chi ab → insP P ab b x eta = P x eta := by
      intro P ab b x eta h
      simp only [insP, if_neg h]
    have hinsN_other : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
        eta ≠ chi ab → insN N ab b x eta = N x eta := by
      intro N ab b x eta h
      simp only [insN, if_neg h]
    have hinsP_neg : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
        cs ab b < 0 → insP P ab b x eta = P x eta := by
      intro P ab b x eta h
      have h0 : ¬ (0 ≤ cs ab b) := not_le.mpr h
      by_cases hη : eta = chi ab
      · simp only [insP, if_pos hη, if_neg h0]
      · simp only [insP, if_neg hη]
    have hinsN_nonneg : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
        ¬ (cs ab b < 0) → insN N ab b x eta = N x eta := by
      intro N ab b x eta h
      by_cases hη : eta = chi ab
      · simp only [insN, if_pos hη, if_neg h]
      · simp only [insN, if_neg hη]
    have hone_le_sqrt : ∀ t : ℝ, 0 ≤ t → 1 ≤ Real.sqrt (1 + t) := by
      intro t ht
      have h : Real.sqrt 1 ≤ Real.sqrt (1 + t) := Real.sqrt_le_sqrt (by linarith)
      simpa using h
    have hmax_one : ∀ f : ℝ, 1 ≤ f → max 1 f = f := fun f h => max_eq_right h
    have hins_factor : ∀ (ab : TB) (b : Fin Kp),
        Real.sqrt (1 + (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
            ∑ k : Fin (d - 1), (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1) ^ 2) =
          Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
            ∑ k : TI, (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) := by
      intro ab b
      have hsum : (∑ k : Fin (d - 1), (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1) ^ 2) =
          ∑ k : TI, (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2 := by
        rw [show (∑ k : Fin (d - 1), (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1) ^ 2) =
            ∑ k : Fin (d - 1), (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (eTI k).1) ^ 2 from
          Finset.sum_congr rfl (fun k _ => by rw [div_pow, sq_abs])]
        exact hsumTI (fun k : TI => (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2)
      have hsq : (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 = 4 * (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 := by
        rw [div_pow, mul_pow, sq_abs]
        norm_num
      rw [hsq, hsum]
    have hvi_factor : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
        Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
            ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) =
          Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
            ∑ k : TI, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) := by
      intro a
      rw [hcoordTailSum (fun k => (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)]
    have hreset_self : ∀ (P : St) (ab : TB) (x : Fin d → ℝ),
        reset P ab x (chi ab) = min (P x (chi ab)) (Rfun ab x) := by
      intro P ab x
      simp only [reset, if_pos rfl]
    have hinsP_self : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
        insP P ab b x (chi ab) =
          (if 0 ≤ cs ab b then max (P x (chi ab)) (qfun ab b x - mfun ab b x)
            else P x (chi ab)) := by
      intro P ab b x
      simp only [insP, if_pos rfl]
    have hinsN_self : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
        insN N ab b x (chi ab) =
          (if cs ab b < 0 then max (N x (chi ab)) (qfun ab b x - mfun ab b x)
            else N x (chi ab)) := by
      intro N ab b x
      simp only [insN, if_pos rfl]
    have hreset_zero_state : ∀ (P : St) (ab : TB) (x : Fin d → ℝ), P x (chi ab) = 0 →
        reset P ab x (chi ab) = 0 := by
      intro P ab x h
      rw [hreset_self P ab x, h, hmin_zero ab x]
    have hreset_step : ∀ ab : TB,
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = d - 1 + 1)
          (hout : Θ.dim (Θ.depth + 1) = d - 1 + 1),
          (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 * (d - 1) + 2) ∧
            (∀ (x : Fin d → ℝ) (H : ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → 0 ≤ H → H ≤ A →
              (fun i : Fin (d - 1 + 1) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ) H (zof x)
                        (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ) (min H (Rfun ab x))
                  (zof x)) ∧
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) := by
      intro ab
      obtain ⟨Θ, hdepth, h0, h3, hout, hwidth, hvalr, hnorm⟩ := hreset_blk ab
      refine ⟨Θ, hdepth, h0, hout, ?_, ?_, ?_⟩
      · intro j hj
        exact hwidth j (by omega)
      · intro x H hx hH0 hHA
        have hz := hzIcc x hx
        have h := hvalr H (zof x) hH0 hHA hz
        rw [h, hreset_val ab x H]
      · rw [hreset_norm ab] at hnorm
        exact hnorm
    have hins_step : ∀ (ab : TB) (b : Fin Kp),
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = d - 1 + 2)
          (hout : Θ.dim (Θ.depth + 1) = d - 1 + 2),
          (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 * (d - 1) + 4) ∧
            (∀ (x : Fin d → ℝ) (H : ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → 0 ≤ H →
              (fun i : Fin (d - 1 + 2) =>
                  Θ.eval
                    (fun j : Fin (Θ.dim 0) =>
                      @Fin.cons (d - 1 + 1) (fun _ : Fin ((d - 1 + 1) + 1) => ℝ) H
                        (@Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ) (x i0) (zof x))
                        (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons (d - 1 + 1) (fun _ : Fin ((d - 1 + 1) + 1) => ℝ)
                  (max H (qfun ab b x - mfun ab b x))
                  (@Fin.cons (d - 1) (fun _ : Fin (d - 1 + 1) => ℝ) (x i0) (zof x))) ∧
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
              ∑ k : TI, (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) := by
      intro ab b
      obtain ⟨Θ, hdepth, h0, h3, hout, hwidth, hvali, hnorm⟩ := hins_blk ab b
      refine ⟨Θ, hdepth, h0, hout, ?_, ?_, ?_⟩
      · intro j hj
        exact hwidth j (by omega)
      · intro x H hx hH0
        have hz := hzIcc x hx
        have hy : x i0 ∈ Set.Icc (0 : ℝ) 1 := hx i0
        have h := hvali H (x i0) (zof x) hH0 hy hz
        rw [h, hins_val ab b x H]
      · rw [hins_factor ab b] at hnorm
        exact hnorm
    have hdim1 : d - 1 + 1 = d := by omega
    have hdim2 : d - 1 + 2 = d + 1 := by omega
    have hblockW_ins : S + (2 * (d - 1) + 4 - (d - 1 + 2)) = 2 ^ d + 4 * d - 1 := by
      have h1 : 2 * (d - 1) + 4 - (d - 1 + 2) = d + 1 := by omega
      rw [h1, hwidtharith]
    have hblockW_reset : S + (2 * (d - 1) + 2 - (d - 1 + 1)) ≤ 2 ^ d + 4 * d - 1 := by
      have h1 : 2 * (d - 1) + 2 - (d - 1 + 1) = d := by omega
      rw [h1]
      omega
    have hembW' : ∀ j : ℕ, j ≤ Θemb.depth + 1 → Θemb.dim j ≤ 2 ^ d + 4 * d - 1 := by
      intro j hj
      have h := hembW j hj
      simp only [S] at h
      omega
    have hreset_factor_ge : 1 ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) :=
      hone_le_sqrt _ hsum_nonneg
    have hins_factor_ge : ∀ (ab : TB) (b : Fin Kp),
        1 ≤ Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
          ∑ k : TI, (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) := by
      intro ab b
      have h4 : (0 : ℝ) ≤ 4 * (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 :=
        div_nonneg (by positivity) (by positivity)
      have hsum0 : (0 : ℝ) ≤ ∑ k : TI, (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2 :=
        Finset.sum_nonneg (fun k _ => div_nonneg (by positivity) (by positivity))
      have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + 4 * (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
          ∑ k : TI, (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2 by linarith)
      simpa using h
    have hinsP_zero : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ),
        cs ab b = 0 → 0 ≤ P x (chi ab) → insP P ab b x (chi ab) = P x (chi ab) := by
      intro P ab b x h0 hH
      have hq : qfun ab b x = 0 := by
        simp [qfun, h0]
      rw [hinsP_self P ab b x, if_pos (le_of_eq h0.symm), hq]
      exact hzero_case ab b x (P x (chi ab)) hH
    have hinsN_zero : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
        cs ab b = 0 → insN N ab b x eta = N x eta := by
      intro N ab b x eta h0
      exact hinsN_nonneg N ab b x eta (by rw [h0]; norm_num)
    let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
    have hfirst_iff : ∀ i : Fin Nblk, first i ↔
        ∀ j : ℕ, j < (i : ℕ) → chi (dec j) ≠ chi (dec (i : ℕ)) :=
      (hcomb d hd ℓ).2.2.2.1
    have hcard_nonfirst : Fintype.card {i : Fin Nblk // ¬ first i} =
        Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)) := (hcomb d hd ℓ).2.2.2.2.2.1
    have hnonfirstEquiv : Nonempty ({i : Fin Nblk // ¬ first i} ≃
        Fin (Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)))) := (hcomb d hd ℓ).2.2.2.2.2.2
    have hdepth_final :
        2 * (Nblk * Kp) + 4 * (Fintype.card {i : Fin Nblk // ¬ first i}) =
          2 * (∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) + 4 * (Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))) := by
      rw [hcard_nonfirst]
      exact hdeptharith
    have hpsubadd : Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)) +
        (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)) = Nblk := Nat.sub_add_cancel hpblkle
    have hbase_pos : (0 : ℝ) < 1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2 := by linarith
    have hrho_nonneg : 0 ≤ Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) :=
      Real.sqrt_nonneg _
    have hins_factor_nonneg : ∀ (ab : TB) (b : Fin Kp),
        0 ≤ Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
          ∑ k : TI, (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) :=
      fun ab b => Real.sqrt_nonneg _
    have hvi_target :
        (∏ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
            Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
              ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) *
          (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) ^ (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) =
        (∏ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
            Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
              ∑ k : TI, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2)) *
          (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) ^ Nblk := by
      rw [hNblkTail, hcoordTailSum (fun k => A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)]
      congr 1
      exact Finset.prod_congr rfl (fun a _ => hvi_factor a)
    have hbase_one : (1 : ℝ) ≤ 1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2 := by linarith
    have hpowmono :
        (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) ^
            (Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))) ≤
          (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) ^ Nblk :=
      pow_le_pow_right₀ hbase_one (Nat.sub_le _ _)
    have hrho2pow : ∀ k : ℕ,
        (Real.sqrt (1 + ∑ k' : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k'.1) ^ 2)) ^ (2 * k) =
          (1 + ∑ k' : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k'.1) ^ 2) ^ k := by
      intro k
      rw [pow_mul, hrho2]
    have hcs_le : ∀ (ab : TB) (b : Fin Kp), |cs ab b| ≤ A :=
      fun ab b => hc (cell b ab)
    let stage : ℕ → St × St := fun m => (ops.take m).foldl oneStep init
    have hstage_cont : ∀ (m : ℕ), m ≤ ops.length → ∀ eta : Eta,
        Continuous (fun x : Fin d → ℝ => (stage m).1 x eta) ∧
          Continuous (fun x : Fin d → ℝ => (stage m).2 x eta) := by
      intro m hm eta
      obtain ⟨hcont, -, -, -, -⟩ := hval d hd ℓ c A hA hc
      exact hcont m hm eta
    have hstage_range : ∀ (m : ℕ), m ≤ ops.length → ∀ (eta : Eta) (x : Fin d → ℝ),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        0 ≤ (stage m).1 x eta ∧ (stage m).1 x eta ≤ A ∧
          0 ≤ (stage m).2 x eta ∧ (stage m).2 x eta ≤ A := by
      intro m hm eta x hx
      obtain ⟨-, hstage, -, -, -⟩ := hval d hd ℓ c A hA hc
      exact hstage m hm eta x hx
    have hrestcard : Fintype.card (Fin (S - d)) =
        Fintype.card ((Eta × Fin 2) ⊕ (TI × Fin 2)) := by
      simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, hEtacard, hTIcard, S, hpow]
      omega
    let erest : Fin (S - d) ≃ (Eta × Fin 2) ⊕ (TI × Fin 2) := Fintype.equivOfCardEq hrestcard
    let emb : (Eta × Fin 2) ⊕ (TI × Fin 2) → (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d) := fun p =>
      match p with
      | Sum.inl q => Sum.inl q
      | Sum.inr r => Sum.inr (Sum.inl r)
    have emb_inj : Function.Injective emb := by
      intro p q h
      cases p with
      | inl a =>
          cases q with
          | inl b =>
              have h' : a = b := by simpa only [emb, Sum.inl.injEq] using h
              rw [h']
          | inr b =>
              simp only [emb] at h
              exact absurd h (by simp)
      | inr a =>
          cases q with
          | inl b =>
              simp only [emb] at h
              exact absurd h (by simp)
          | inr b =>
              have h' : a = b := by simpa only [emb, Sum.inr.injEq, Sum.inl.injEq] using h
              rw [h']
    let sfun : Fin d ⊕ Fin (S - d) → (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d) := fun p =>
      match p with
      | Sum.inl i => Sum.inr (Sum.inr i)
      | Sum.inr t => emb (erest t)
    have sfun_bij : Function.Bijective sfun := by
      constructor
      · intro p q h
        cases p with
        | inl i =>
            cases q with
            | inl j =>
                have h' : i = j := by simpa only [sfun, Sum.inr.injEq, Sum.inl.injEq] using h
                rw [h']
            | inr t =>
                simp only [sfun] at h
                cases ht : erest t with
                | inl a =>
                    simp only [emb, ht] at h
                    exact absurd h (by simp)
                | inr b =>
                    simp only [emb, ht] at h
                    exact absurd h (by simp)
        | inr t =>
            cases q with
            | inl i =>
                simp only [sfun] at h
                cases ht : erest t with
                | inl a =>
                    simp only [emb, ht] at h
                    exact absurd h (by simp)
                | inr b =>
                    simp only [emb, ht] at h
                    exact absurd h (by simp)
            | inr u =>
                simp only [sfun] at h
                rw [erest.injective (emb_inj h)]
      · intro y
        cases y with
        | inl a =>
            exact ⟨Sum.inr (erest.symm (Sum.inl a)), by
              simp only [sfun, erest.apply_symm_apply, emb]⟩
        | inr z =>
            cases z with
            | inl b =>
                exact ⟨Sum.inr (erest.symm (Sum.inr b)), by
                  simp only [sfun, erest.apply_symm_apply, emb]⟩
            | inr i => exact ⟨Sum.inl i, rfl⟩
    let efun : Fin S → (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d) := fun s =>
      match eemb s with
      | Sum.inl i => Sum.inr (Sum.inr i)
      | Sum.inr t => emb (erest t)
    have efun_bij : Function.Bijective efun := by
      have h := sfun_bij.comp eemb.bijective
      simpa only [Function.comp, efun] using h
    let e : Fin S ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d) := Equiv.ofBijective efun efun_bij
    have he_coord : ∀ i : Fin d, e (eemb.symm (Sum.inl i)) = Sum.inr (Sum.inr i) := by
      intro i
      have h1 : eemb (eemb.symm (Sum.inl i)) = Sum.inl i := eemb.apply_symm_apply _
      show efun (eemb.symm (Sum.inl i)) = Sum.inr (Sum.inr i)
      simp only [efun, h1]
    have he_rest : ∀ t : Fin (S - d), e (eemb.symm (Sum.inr t)) = emb (erest t) := by
      intro t
      have h1 : eemb (eemb.symm (Sum.inr t)) = Sum.inr t := eemb.apply_symm_apply _
      show efun (eemb.symm (Sum.inr t)) = emb (erest t)
      simp only [efun, h1]
    have hemb_coord : ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d,
        Θemb.eval (fun j : Fin (Θemb.dim 0) => x (Fin.cast h0emb j))
          (Fin.cast houtemb.symm (eemb.symm (Sum.inl k))) = x k := by
      intro x hx k
      have h := congrFun (hvalemb x hx) (eemb.symm (Sum.inl k))
      rw [show eemb (eemb.symm (Sum.inl k)) = Sum.inl k from eemb.apply_symm_apply _] at h
      exact h
    have hemb_rest : ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ t : Fin (S - d),
        Θemb.eval (fun j : Fin (Θemb.dim 0) => x (Fin.cast h0emb j))
          (Fin.cast houtemb.symm (eemb.symm (Sum.inr t))) = 0 := by
      intro x hx t
      have h := congrFun (hvalemb x hx) (eemb.symm (Sum.inr t))
      rw [show eemb (eemb.symm (Sum.inr t)) = Sum.inr t from eemb.apply_symm_apply _] at h
      exact h
    have hcard_first : Fintype.card {i : Fin Nblk // first i} =
        ∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) := (hcomb d hd ℓ).2.2.2.2.1
    let eNF : {i : Fin Nblk // ¬ first i} ≃ Fin (Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))) :=
      Classical.choice hnonfirstEquiv
    have hstage_zero : stage 0 = init := rfl
    have hreset_first : ∀ (P : St) (ab : TB) (x : Fin d → ℝ), P x (chi ab) = 0 →
        reset P ab x = P x := by
      intro P ab x h
      funext eta
      by_cases hη : eta = chi ab
      · rw [hη, hreset_zero_state P ab x h]
        exact h.symm
      · exact hreset_other P ab x eta hη
    have hreset_norm_bound :
        (Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2)) ^
            (2 * (Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)))) ≤
          (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) ^ Nblk := by
      rw [hrho2pow]
      exact hpowmono
    have hrho_pow_nonneg : ∀ n : ℕ,
        0 ≤ (Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2)) ^ n :=
      fun n => pow_nonneg hrho_nonneg n
    have hins_prod_reindex : ∀ F : TB → Fin Kp → ℝ,
        (∏ i : Fin Nblk, ∏ b : Fin Kp, F (dec (i : ℕ)) b) = ∏ ab : TB, ∏ b : Fin Kp, F ab b :=
      fun F => hdecreindex (fun ab => ∏ b : Fin Kp, F ab b)
    have hfoldP_other : ∀ (L : List (Fin Kp)) (P : St) (ab : TB) (x : Fin d → ℝ) (eta : Eta),
        eta ≠ chi ab → (L.foldl (fun P b => insP P ab b) P) x eta = P x eta := by
      intro L
      induction L with
      | nil => intro P ab x eta h; rfl
      | cons b bs ih =>
          intro P ab x eta h
          exact (ih (insP P ab b) ab x eta h).trans (hinsP_other P ab b x eta h)
    have hfoldN_other : ∀ (L : List (Fin Kp)) (N : St) (ab : TB) (x : Fin d → ℝ) (eta : Eta),
        eta ≠ chi ab → (L.foldl (fun N b => insN N ab b) N) x eta = N x eta := by
      intro L
      induction L with
      | nil => intro N ab x eta h; rfl
      | cons b bs ih =>
          intro N ab x eta h
          exact (ih (insN N ab b) ab x eta h).trans (hinsN_other N ab b x eta h)
    have hblockStep_otherP : ∀ (st : St × St) (i : ℕ) (x : Fin d → ℝ) (eta : Eta),
        eta ≠ chi (dec i) → (blockStep st i).1 x eta = st.1 x eta := by
      intro st i x eta h
      show ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i))) x eta
        = st.1 x eta
      rw [hfoldP_other (List.finRange Kp) (reset st.1 (dec i)) (dec i) x eta h,
        hreset_other st.1 (dec i) x eta h]
    have hblockStep_otherN : ∀ (st : St × St) (i : ℕ) (x : Fin d → ℝ) (eta : Eta),
        eta ≠ chi (dec i) → (blockStep st i).2 x eta = st.2 x eta := by
      intro st i x eta h
      show ((List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i))) x eta
        = st.2 x eta
      rw [hfoldN_other (List.finRange Kp) (reset st.2 (dec i)) (dec i) x eta h,
        hreset_other st.2 (dec i) x eta h]
    have hinsP_case : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), 0 ≤ cs ab b →
        insP P ab b x (chi ab) = max (P x (chi ab)) (qfun ab b x - mfun ab b x) := by
      intro P ab b x h
      rw [hinsP_self P ab b x, if_pos h]
    have hinsN_case : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), cs ab b < 0 →
        insN N ab b x (chi ab) = max (N x (chi ab)) (qfun ab b x - mfun ab b x) := by
      intro N ab b x h
      rw [hinsN_self N ab b x, if_pos h]
    have hinsP_ge : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), 0 ≤ cs ab b →
        P x (chi ab) ≤ insP P ab b x (chi ab) := by
      intro P ab b x h
      rw [hinsP_case P ab b x h]
      exact le_max_left _ _
    have hinsN_ge : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), cs ab b < 0 →
        N x (chi ab) ≤ insN N ab b x (chi ab) := by
      intro N ab b x h
      rw [hinsN_case N ab b x h]
      exact le_max_left _ _
    have hsup_le : ∀ (f : ℕ → ℕ) (n M : ℕ), (∀ j, j ≤ n → f j ≤ M) →
        (Finset.range (n + 1)).sup f ≤ M := by
      intro f n M h
      refine Finset.sup_le (fun i hi => ?_)
      have hi' : i < n + 1 := Finset.mem_range.mp hi
      exact h i (by omega)
    have hsupemb : (Finset.range (Θemb.depth + 2)).sup Θemb.dim ≤ 2 ^ d + 4 * d - 1 := by
      refine Finset.sup_le (fun i hi => ?_)
      have hi' : i < Θemb.depth + 2 := Finset.mem_range.mp hi
      exact hembW' i (by omega)
    have hmax_le : ∀ (a b M : ℕ), a ≤ M → b ≤ M → max a b ≤ M :=
      fun a b M ha hb => max_le ha hb
    have hcast_irrel : ∀ (m n : ℕ) (h1 h2 : m = n) (a : Fin m),
        Fin.cast h1 a = Fin.cast h2 a :=
      fun m n h1 h2 a => Fin.ext rfl
    have hcast_val : ∀ (m m' n : ℕ) (h1 : m = n) (h2 : m' = n) (a : Fin m) (b : Fin m'),
        (a : ℕ) = (b : ℕ) → Fin.cast h1 a = Fin.cast h2 b := by
      intro m m' n h1 h2 a b hab
      exact Fin.ext hab
    have hrho_max_one : max 1 (Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2)) =
        Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) :=
      hmax_one _ hreset_factor_ge
    have hins_max_one : ∀ (ab : TB) (b : Fin Kp),
        max 1 (Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
          ∑ k : TI, (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2)) =
          Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
            ∑ k : TI, (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) :=
      fun ab b => hmax_one _ (hins_factor_ge ab b)
    have hfoldP_ge : ∀ (L : List (Fin Kp)) (P : St) (ab : TB) (x : Fin d → ℝ),
        P x (chi ab) ≤ (L.foldl (fun P b => insP P ab b) P) x (chi ab) := by
      intro L
      induction L with
      | nil => intro P ab x; exact le_refl _
      | cons b bs ih =>
          intro P ab x
          refine le_trans ?_ (ih (insP P ab b) ab x)
          by_cases h : 0 ≤ cs ab b
          · exact hinsP_ge P ab b x h
          · rw [← hinsP_neg P ab b x (chi ab) (not_le.mp h)]
    have hfoldN_ge : ∀ (L : List (Fin Kp)) (N : St) (ab : TB) (x : Fin d → ℝ),
        N x (chi ab) ≤ (L.foldl (fun N b => insN N ab b) N) x (chi ab) := by
      intro L
      induction L with
      | nil => intro N ab x; exact le_refl _
      | cons b bs ih =>
          intro N ab x
          refine le_trans ?_ (ih (insN N ab b) ab x)
          by_cases h : cs ab b < 0
          · exact hinsN_ge N ab b x h
          · rw [← hinsN_nonneg N ab b x (chi ab) h]
    have hins_factor_vi : ∀ (ab : TB) (b : Fin Kp),
        Real.sqrt (1 + 4 * (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
            ∑ k : TI, (cs ab b) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) =
          Real.sqrt (1 + 4 * (c (cell b ab)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
            ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c (cell b ab)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) := by
      intro ab b
      rw [hvi_factor (cell b ab)]
    have hreset_factor_vi : Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2) =
        Real.sqrt (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) := by
      rw [hcoordTailSum (fun k => A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)]
    have hreset_pow_vi :
        (Real.sqrt (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) ^
            (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) =
          (Real.sqrt (1 + ∑ k : TI, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ 2)) ^ Nblk := by
      rw [hNblkTail, ← hreset_factor_vi]
    have hemb_nonneg : ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ u : Fin S,
        0 ≤ Θemb.eval (fun j : Fin (Θemb.dim 0) => x (Fin.cast h0emb j))
          (Fin.cast houtemb.symm u) := by
      intro x hx u
      have h := congrFun (hvalemb x hx) u
      cases hu : eemb u with
      | inl i =>
          rw [h, hu]
          exact (hx i).1
      | inr t =>
          rw [h, hu]
    have hS_pos : 0 < S := by
      have h2 : 0 < 2 ^ d := pow_pos (by norm_num) d
      simp only [S]
      omega
    have hreset_factor_ge_vi : 1 ≤ Real.sqrt (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) := by
      rw [← hreset_factor_vi]
      exact hreset_factor_ge
    have hins_factor_ge_vi : ∀ (ab : TB) (b : Fin Kp),
        1 ≤ Real.sqrt (1 + 4 * (c (cell b ab)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
          ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c (cell b ab)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) := by
      intro ab b
      rw [← hins_factor_vi ab b]
      exact hins_factor_ge ab b
    have hins_max_one_vi : ∀ (ab : TB) (b : Fin Kp),
        max 1 (Real.sqrt (1 + 4 * (c (cell b ab)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
          ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c (cell b ab)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) =
          Real.sqrt (1 + 4 * (c (cell b ab)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
            ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c (cell b ab)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) :=
      fun ab b => hmax_one _ (hins_factor_ge_vi ab b)
    have hmixed : ∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) :=
      (hcomb d hd ℓ).2.1
    have hreset_norm_bound_vi :
        (Real.sqrt (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) ^
            (2 * (Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)))) ≤
          (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) ^ (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) := by
      rw [← hreset_factor_vi, hcoordTailSum (fun k => A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2), hNblkTail]
      exact hreset_norm_bound
    have hvi_close : ∀ ρp : ℝ,
        ρp ≤ (∏ p : TB × Fin Kp,
            Real.sqrt (1 + 4 * (c (cell p.2 p.1)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
              ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c (cell p.2 p.1)) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) *
          (Real.sqrt (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) ^
            (2 * (Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)))) →
        ρp ≤ (∏ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
            Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
              ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) *
          (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) ^ (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) := by
      intro ρp hρ
      have h1 : ρp ≤ (∏ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
          Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
            ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) *
          (Real.sqrt (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) ^
            (2 * (Nblk - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)))) := by
        rw [hnormRHS]
        exact hρ
      have h3 : (0 : ℝ) ≤ ∏ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
          Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
            ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) :=
        Finset.prod_nonneg (fun a _ => Real.sqrt_nonneg _)
      exact le_trans h1 (mul_le_mul_of_nonneg_left hreset_norm_bound_vi h3)
    have hresetcount : 2 * (Fintype.card {i : Fin Nblk // ¬ first i}) =
        2 * ((∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))) := by
      rw [hcard_nonfirst]
    have hdepth_goal :
        2 * (Nblk * Kp) + 4 * (Fintype.card {i : Fin Nblk // ¬ first i}) =
          2 * (∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) +
            4 * ((∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))) := by
      rw [hdepth_final]
    have hblockStep_geP : ∀ (st : St × St) (i : ℕ) (x : Fin d → ℝ),
        reset st.1 (dec i) x (chi (dec i)) ≤ (blockStep st i).1 x (chi (dec i)) := by
      intro st i x
      show reset st.1 (dec i) x (chi (dec i)) ≤
        ((List.finRange Kp).foldl (fun P b => insP P (dec i) b)
          (reset st.1 (dec i))) x (chi (dec i))
      exact hfoldP_ge (List.finRange Kp) (reset st.1 (dec i)) (dec i) x
    have hblockStep_geN : ∀ (st : St × St) (i : ℕ) (x : Fin d → ℝ),
        reset st.2 (dec i) x (chi (dec i)) ≤ (blockStep st i).2 x (chi (dec i)) := by
      intro st i x
      show reset st.2 (dec i) x (chi (dec i)) ≤
        ((List.finRange Kp).foldl (fun N b => insN N (dec i) b)
          (reset st.2 (dec i))) x (chi (dec i))
      exact hfoldN_ge (List.finRange Kp) (reset st.2 (dec i)) (dec i) x
    have hfoldOtherP : ∀ (L : List ℕ) (st : St × St) (eta : Eta),
        (∀ i ∈ L, eta ≠ chi (dec i)) → ∀ (x : Fin d → ℝ),
        (L.foldl blockStep st).1 x eta = st.1 x eta := by
      intro L
      induction L with
      | nil => intro st eta _ x; rfl
      | cons i L ih =>
          intro st eta h x
          have hi : eta ≠ chi (dec i) := h i (by simp)
          have htail : ∀ j ∈ L, eta ≠ chi (dec j) := fun j hj => h j (by simp [hj])
          rw [show (i :: L).foldl blockStep st = L.foldl blockStep (blockStep st i) from rfl,
            ih (blockStep st i) eta htail x, hblockStep_otherP st i x eta hi]
    have hfoldOtherN : ∀ (L : List ℕ) (st : St × St) (eta : Eta),
        (∀ i ∈ L, eta ≠ chi (dec i)) → ∀ (x : Fin d → ℝ),
        (L.foldl blockStep st).2 x eta = st.2 x eta := by
      intro L
      induction L with
      | nil => intro st eta _ x; rfl
      | cons i L ih =>
          intro st eta h x
          have hi : eta ≠ chi (dec i) := h i (by simp)
          have htail : ∀ j ∈ L, eta ≠ chi (dec j) := fun j hj => h j (by simp [hj])
          rw [show (i :: L).foldl blockStep st = L.foldl blockStep (blockStep st i) from rfl,
            ih (blockStep st i) eta htail x, hblockStep_otherN st i x eta hi]
    have hslots : ∀ (m : ℕ) (g : Fin m → Fin S), Function.Injective g →
        ∃ e : Fin S ≃ Fin m ⊕ Fin (S - m), ∀ i : Fin m, e (g i) = Sum.inl i := by
      intro m g hg
      have hrange : Fintype.card (Set.range g) = Fintype.card (Fin m) :=
        (Fintype.card_congr (Equiv.ofInjective g hg)).symm
      have hCcard : Fintype.card {s : Fin S // s ∉ Set.range g} = S - m := by
        have h := Fintype.card_subtype_compl (α := Fin S)
          (p := fun s : Fin S => s ∈ Set.range g)
        rw [Fintype.card_fin] at h
        have h2 : Fintype.card {s : Fin S // s ∈ Set.range g} = m :=
          hrange.trans (Fintype.card_fin m)
        rw [h, h2]
      let erest : {s : Fin S // s ∉ Set.range g} ≃ Fin (S - m) :=
        Fintype.equivOfCardEq (by rw [hCcard, Fintype.card_fin])
      let w : Fin m ⊕ {s : Fin S // s ∉ Set.range g} → Fin S := fun p =>
        match p with
        | Sum.inl i => g i
        | Sum.inr t => t.1
      have hw : Function.Bijective w := by
        constructor
        · intro p q hpq
          cases p with
          | inl i =>
              cases q with
              | inl j => exact congrArg Sum.inl (hg hpq)
              | inr t => exact absurd (show t.1 ∈ Set.range g from ⟨i, hpq⟩) t.2
          | inr s =>
              cases q with
              | inl j => exact absurd (show s.1 ∈ Set.range g from ⟨j, hpq.symm⟩) s.2
              | inr t => exact congrArg Sum.inr (Subtype.ext hpq)
        · intro y
          by_cases hy : y ∈ Set.range g
          · obtain ⟨i, hi⟩ := hy
            exact ⟨Sum.inl i, hi⟩
          · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
      refine ⟨(Equiv.ofBijective w hw).symm.trans
        (Equiv.sumCongr (Equiv.refl (Fin m)) erest), ?_⟩
      intro i
      show Equiv.sumCongr (Equiv.refl (Fin m)) erest
        ((Equiv.ofBijective w hw).symm (g i)) = Sum.inl i
      have h1 : (Equiv.ofBijective w hw) (Sum.inl i) = g i := rfl
      rw [← h1, Equiv.symm_apply_apply]
      rfl
    let yvec : St × St → (Fin d → ℝ) → Fin S → ℝ := fun st x u =>
      match e u with
      | Sum.inl (η, σ') => if (σ' : ℕ) = 0 then st.1 x η else st.2 x η
      | Sum.inr (Sum.inr k) => x k
      | Sum.inr (Sum.inl _) => 0
    have hyvec_state : ∀ (st : St × St) (x : Fin d → ℝ) (η : Eta) (σ' : Fin 2),
        yvec st x (e.symm (Sum.inl (η, σ'))) = (if (σ' : ℕ) = 0 then st.1 x η else st.2 x η) := by
      intro st x η σ'
      simp only [yvec, Equiv.apply_symm_apply]
    have hyvec_coord : ∀ (st : St × St) (x : Fin d → ℝ) (k : Fin d),
        yvec st x (e.symm (Sum.inr (Sum.inr k))) = x k := by
      intro st x k
      simp only [yvec, Equiv.apply_symm_apply]
    have hyvec_rest : ∀ (st : St × St) (x : Fin d → ℝ) (k : TI) (gam : Fin 2),
        yvec st x (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0 := by
      intro st x k gam
      simp only [yvec, Equiv.apply_symm_apply]
    have hyvec_nonneg : ∀ (st : St × St) (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (∀ η : Eta, 0 ≤ st.1 x η ∧ st.1 x η ≤ A ∧ 0 ≤ st.2 x η ∧ st.2 x η ≤ A) →
        ∀ u : Fin S, 0 ≤ yvec st x u := by
      intro st x hx hr u
      cases hu : e u with
      | inl p =>
          obtain ⟨η, σ'⟩ := p
          simp only [yvec, hu]
          by_cases hσ : (σ' : ℕ) = 0
          · simp only [if_pos hσ]; exact (hr η).1
          · simp only [if_neg hσ]; exact (hr η).2.2.1
      | inr t =>
          cases t with
          | inr k =>
              simp only [yvec, hu]
              exact (hx k).1
          | inl q =>
              obtain ⟨k, gam⟩ := q
              simp only [yvec, hu]
              exact le_refl 0
    obtain ⟨Θc, hc0, hcout, hcd, hcw, hcv, hcn⟩ := native_cross_statopia_math_node_1371033756_c9dc6cca d hd ℓ c A hA hc e
    have h12 : Θemb.dim (Θemb.depth + 1) = Θc.dim 0 := houtemb.trans hc0.symm
    obtain ⟨Θ, hdep, hdin, hmid, hdout, hda, hdb, hw, hn, hev⟩ := hcomp.1 Θemb Θc h12
    let hin : Θ.dim 0 = d := hdin.trans h0emb
    let hout : Θ.dim (Θ.depth + 1) = S := hdout.trans hcout
    have heval : ∀ (x : Fin d → ℝ) (i : Fin S),
        Θ.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
        Θc.eval (fun j => Θemb.eval (fun q => x (Fin.cast h0emb q))
          (Fin.cast houtemb.symm (Fin.cast hc0 j))) (Fin.cast hcout.symm i) := by
      intro x i
      convert hev (fun q => x (Fin.cast h0emb q)) (Fin.cast hcout.symm i) using 1
    have hyshape : ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ i : Fin S,
        Θemb.eval (fun q => x (Fin.cast h0emb q)) (Fin.cast houtemb.symm i) =
        match e i with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr k) => x k := by
      intro x hx i
      obtain ⟨p,rfl⟩ := eemb.symm.surjective i
      cases p with
      | inl k => rw [hemb_coord x hx k, he_coord]
      | inr t => rw [hemb_rest x hx t, he_rest]; cases erest t <;> rfl
    have hstageval : ∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        let y : Fin S → ℝ := fun i => Θemb.eval (fun q => x (Fin.cast h0emb q)) (Fin.cast houtemb.symm i)
        (∀ η σ, Θc.eval (fun j => y (Fin.cast hc0 j)) (Fin.cast hcout.symm (e.symm (Sum.inl (η,σ)))) =
          if (σ:ℕ)=0 then ((List.range Nblk).foldl blockStep init).1 x η else ((List.range Nblk).foldl blockStep init).2 x η) ∧
        (∀ k, Θc.eval (fun j => y (Fin.cast hc0 j)) (Fin.cast hcout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
        (∀ k gam, Θc.eval (fun j => y (Fin.cast hc0 j)) (Fin.cast hcout.symm (e.symm (Sum.inr (Sum.inl (k,gam))))) = 0) := by
      intro x hx
      apply hcv x hx _ (hemb_nonneg x hx)
      · intro k; rw [hyshape x hx, e.apply_symm_apply]
      · intro η σ; rw [hyshape x hx, e.apply_symm_apply]
      · intro k gam; rw [hyshape x hx, e.apply_symm_apply]
    refine ⟨Θ, hin, hout, e, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdep, hdemb, zero_add, hcd]
    · intro j hj
      apply (hw j hj).trans
      apply max_le hsupemb
      exact Finset.sup_le (fun t ht => hcw t (by have := Finset.mem_range.mp ht; omega))
    · intro x hx η σ
      rw [heval]
      exact (hstageval x hx).1 η σ
    · intro x hx k
      rw [heval]
      exact (hstageval x hx).2.1 k
    · intro x hx k gam
      rw [heval]
      exact (hstageval x hx).2.2 k gam
    · apply hvi_close
      have hcnn : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θc := by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
        refine Finset.prod_nonneg (fun j _ => ?_)
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        apply Real.sSup_nonneg
        rintro r ⟨I,J,_,_,rfl⟩
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl
      exact hn.trans ((mul_le_mul_of_nonneg_right hnormemb hcnn).trans (by simpa only [one_mul] using hcn))
  have native_cross_statopia_math_node_1434586624_ae0f7c4c : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let pre : TI → ℕ := fun k =>
      ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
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
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let blockStep : St × St → ℕ → St × St := fun st i =>
      ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)),
       (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
    let Pterm : St := ((List.range Nblk).foldl blockStep init).1
    let Nterm : St := ((List.range Nblk).foldl blockStep init).2
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Θ.dim 0 = d)
      (hout : Θ.dim (Θ.depth + 1) = 2 ^ d + 3 * d - 2)
      (e : Fin (2 ^ d + 3 * d - 2) ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)),
      Θ.depth = 2 * (∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) +
          4 * ((∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) - (∏ k : TI, min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1))) ∧
      (∀ j : ℕ, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
      (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (xi : Eta) (sigma : Fin 2),
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inl (xi, sigma)))) =
          (if (sigma : ℕ) = 0 then Pterm x xi else Nterm x xi)) ∧
      (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d,
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
      (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (k : TI) (gam : Fin 2),
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) = 0) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤
        (∏ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
            Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) ^ 2 +
              ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2)) *
          (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ 2) ^ (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) := by
    exact native_cross_statopia_math_node_1450273717_b9108022
  have native_cross_statopia_math_node_2905769055_ea093fda : ∀ (d : ℕ) (hd : 2 ≤ d)
    (ℓ : Fin d → ℕ) (k : Fin d)
    (Y : Fin 2 → ℕ → ℝ → ℝ)
    (hY0 : ∀ (γ : Fin 2) (x : ℝ), Y γ 0 x = 0)
    (hYstep : ∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      Y γ ((n : ℕ) + 1) x =
        if (n : ℕ) % 2 = (γ : ℕ) then
          max (Y γ (n : ℕ) x)
            (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
                - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0))
        else Y γ (n : ℕ) x),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (hin : Θ.dim 0 = 2)
      (hout : Θ.dim (Θ.depth + 1) = 2),
      (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ 5) ∧
        ∀ (xv : ℝ), xv ∈ Set.Icc (0 : ℝ) 1 → ∀ i : Fin 2,
          Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then Y 0 0 xv else xv)
            (Fin.cast hout.symm i) = Y i (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) xv := by
    intro d hd ℓ k Y hY0 hYstep
    have hKpos : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]
      exact pow_pos (by norm_num) _
    let K : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k
    have hK : 0 < K := hKpos
    let hh : ℝ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k
    let w : ℝ := Real.rpow hh (1 / 2)
    let tf : ℕ → ℝ := fun a => ((a : ℝ) + 1 / 2) * hh
    let pf : ℕ → Fin 2 := fun a => ⟨a % 2, Nat.mod_lt _ (by norm_num)⟩
    let Dim : ℕ → ℕ := fun j => if j = 0 then 2 else if j = 2 * K + 1 then 2 else 5
    let cw : ℕ → ℕ → ℕ → ℝ := fun j i q =>
      if j = 0 then
        (if i = 0 then (if q = 0 then 1 else 0)
         else if i = 1 then 0
         else if i = 2 then (if q = 1 then 1 else 0)
         else if i = 3 then (if q = 1 then 1 else 0)
         else (if q = 1 then -1 else 0))
      else if j % 2 = 1 then
        (if i = 0 then (if q = 0 then 1 else 0)
         else if i = 1 then (if q = 1 then 1 else 0)
         else if i = 2 then (if q = 2 then 1 else 0)
         else if i = 3 then
           (if q = 3 then -w else if q = 4 then -w else if q = (j / 2) % 2 then -1 else 0)
         else 0)
      else
        (if i = 0 then (if q = 0 then 1 else if q = 3 ∧ (j / 2 - 1) % 2 = 0 then 1 else 0)
         else if i = 1 then (if q = 1 then 1 else if q = 3 ∧ (j / 2 - 1) % 2 = 1 then 1 else 0)
         else if i = 2 then (if q = 2 then 1 else 0)
         else if i = 3 then (if q = 2 then 1 else 0)
         else (if q = 2 then -1 else 0))
    let cb : ℕ → ℕ → ℝ := fun j i =>
      if j = 0 then (if i = 3 then -(tf 0) else if i = 4 then tf 0 else 0)
      else if j % 2 = 1 then (if i = 3 then w * hh / 2 else 0)
      else (if i = 3 then -(tf (j / 2)) else if i = 4 then tf (j / 2) else 0)
    let Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      { depth := 2 * K
        dim := Dim
        weight := fun j => Matrix.of (fun i q => cw j (i : ℕ) (q : ℕ))
        bias := fun j i => cb j (i : ℕ) }
    have hdepth : Θ.depth = 2 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
      show 2 * K = 2 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k
      simp only [K]
    have hin : Θ.dim 0 = 2 := by
      show Dim 0 = 2
      simp [Dim]
    have hout : Θ.dim (Θ.depth + 1) = 2 := by
      show Dim (2 * K + 1) = 2
      simp [Dim]
    have hwidth : ∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ 5 := by
      intro j _
      show Dim j ≤ 5
      simp only [Dim]
      split_ifs <;> norm_num
    have hDodd : ∀ a : ℕ, a < K → Dim (2 * a + 1) = 5 := by
      intro a ha
      have h1 : ¬ (2 * a + 1 = 0) := by omega
      have h2 : ¬ (2 * a + 1 = 2 * K + 1) := by omega
      show (if 2 * a + 1 = 0 then 2 else if 2 * a + 1 = 2 * K + 1 then 2 else 5) = 5
      rw [if_neg h1, if_neg h2]
    have hDeven : ∀ a : ℕ, a < K → Dim (2 * a + 2) = 5 := by
      intro a ha
      have h1 : ¬ (2 * a + 2 = 0) := by omega
      have h2 : ¬ (2 * a + 2 = 2 * K + 1) := by omega
      show (if 2 * a + 2 = 0 then 2 else if 2 * a + 2 = 2 * K + 1 then 2 else 5) = 5
      rw [if_neg h1, if_neg h2]
    have hsum5 : ∀ (m : ℕ) (f : ℕ → ℝ), m = 5 →
        (∑ q : Fin m, f (q : ℕ)) = f 0 + f 1 + f 2 + f 3 + f 4 := by
      intro m f hm
      cases hm
      norm_num [Fin.sum_univ_succ]
      ring
    have hmain : ∀ (xv : ℝ), xv ∈ Set.Icc (0 : ℝ) 1 → ∀ i : Fin 2,
        Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then Y 0 0 xv else xv)
          (Fin.cast hout.symm i) = Y i (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) xv := by
      intro xv hxv i
      obtain ⟨hxv0, hxv1⟩ := hxv
      set u : Fin (Θ.dim 0) → ℝ := fun j => if (j : ℕ) = 0 then Y 0 0 xv else xv with hu
      set S : ℕ → ℕ → ℝ := fun j n =>
        if h : n < Dim j then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ j u ⟨n, h⟩ else 0 with hS
      have hu0 : u ⟨0, by simp [hin]⟩ = Y 0 0 xv := by simp [hu]
      have hu1 : u ⟨1, by simp [hin]⟩ = xv := by simp [hu]
      have hSu : ∀ (j : ℕ) (q : Fin (Dim j)), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ j u q = S j (q : ℕ) := by
        intro j q
        have h1 : S j (q : ℕ) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ j u ⟨(q : ℕ), q.isLt⟩ := by simp [hS, q.isLt]
        rw [h1]
      have hlayer : ∀ (j m : ℕ) (hj : j < 2 * K) (hm : m < Dim (j + 1)),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (j + 1) u ⟨m, hm⟩
            = max ((∑ q : Fin (Dim j), (fun n : ℕ => cw j m n * S j n) (q : ℕ)) + cb j m) 0 := by
        intro j m hj hm
        have hd1 : j < Θ.depth := by
          show j < 2 * K
          exact hj
        show (if j < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin (Θ.dim j), Θ.weight j ⟨m, hm⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ j u q)
              + Θ.bias j ⟨m, hm⟩)
            = max ((∑ q : Fin (Dim j), (fun n : ℕ => cw j m n * S j n) (q : ℕ)) + cb j m) 0
        rw [if_pos hd1]
        simp only [hSu]
        rfl
      have hD1 : Dim 1 = 5 := by
        show (if 1 = 0 then 2 else if 1 = 2 * K + 1 then 2 else 5) = 5
        rw [if_neg (by norm_num), if_neg (by omega)]
      have hD2 : Dim 2 = 5 := by
        show (if 2 = 0 then 2 else if 2 = 2 * K + 1 then 2 else 5) = 5
        rw [if_neg (by norm_num), if_neg (by omega)]
      have hD0 : Dim 0 = 2 := by
        show (if 0 = 0 then 2 else if 0 = 2 * K + 1 then 2 else 5) = 2
        rw [if_pos rfl]
      have hsum2 : ∀ (m : ℕ) (f : ℕ → ℝ), m = 2 →
          (∑ q : Fin m, f (q : ℕ)) = f 0 + f 1 := by
        intro m f hm
        cases hm
        simp [Fin.sum_univ_two]
      have hmax : ∀ u v : ℝ, u + max (v - u) 0 = max u v := by
        intro u v
        rcases le_total u v with hle | hle
        · rw [max_eq_right hle, max_eq_left (by linarith : (0:ℝ) ≤ v - u)]
          ring
        · rw [max_eq_left hle, max_eq_right (by linarith : v - u ≤ (0:ℝ))]
          ring
      set Dv : ℕ → ℝ := fun a =>
        max (w * hh / 2 - w * max (xv - tf a) 0 - w * max (tf a - xv) 0 - Y (pf a) a xv) 0
        with hDv
      have hS0 : ∀ (n : ℕ) (hn : n < Dim 0), S 0 n = u ⟨n, hn⟩ := by
        intro n hn
        show (if h : n < Dim 0 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 0 u ⟨n, h⟩ else 0) = u ⟨n, hn⟩
        rw [dif_pos hn]
        rfl
      have h00 : (0 : ℕ) < Dim 0 := by rw [hD0]; norm_num
      have h01 : (1 : ℕ) < Dim 0 := by rw [hD0]; norm_num
      have hy00 : Y 0 0 xv = 0 := hY0 0 xv
      have hS00 : S 0 0 = Y 0 0 xv := by
        rw [hS0 0 h00]
        simp [hu]
      have hS01 : S 0 1 = xv := by
        rw [hS0 1 h01]
        simp [hu]
      have hB0 : S 1 0 = Y 0 0 xv := by
        have hm : (0:ℕ) < Dim (0 + 1) := by rw [hD1]; norm_num
        rw [show S 1 0 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (0 + 1) u ⟨0, hm⟩ from by simp [hS, hm]]
        rw [hlayer 0 0 (by omega) hm, hsum2 (Dim 0) (fun n => cw 0 0 n * S 0 n) hD0]
        simp [cw, cb, hS00, hy00]
      have hB1 : S 1 1 = Y 1 0 xv := by
        have hm : (1:ℕ) < Dim (0 + 1) := by rw [hD1]; norm_num
        rw [show S 1 1 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (0 + 1) u ⟨1, hm⟩ from by simp [hS, hm]]
        rw [hlayer 0 1 (by omega) hm, hsum2 (Dim 0) (fun n => cw 0 1 n * S 0 n) hD0]
        simp [cw, cb, hY0]
      have hB2 : S 1 2 = xv := by
        have hm : (2:ℕ) < Dim (0 + 1) := by rw [hD1]; norm_num
        rw [show S 1 2 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (0 + 1) u ⟨2, hm⟩ from by simp [hS, hm]]
        rw [hlayer 0 2 (by omega) hm, hsum2 (Dim 0) (fun n => cw 0 2 n * S 0 n) hD0]
        simp [cw, cb, hS00, hS01, hxv0, max_eq_left hxv0]
      have hB3 : S 1 3 = max (xv - tf 0) 0 := by
        have hm : (3:ℕ) < Dim (0 + 1) := by rw [hD1]; norm_num
        rw [show S 1 3 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (0 + 1) u ⟨3, hm⟩ from by simp [hS, hm]]
        rw [hlayer 0 3 (by omega) hm, hsum2 (Dim 0) (fun n => cw 0 3 n * S 0 n) hD0]
        have hsub : xv + -tf 0 = xv - tf 0 := by ring
        simp [cw, cb, hS00, hS01, hsub]
      have hB4 : S 1 4 = max (tf 0 - xv) 0 := by
        have hm : (4:ℕ) < Dim (0 + 1) := by rw [hD1]; norm_num
        rw [show S 1 4 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (0 + 1) u ⟨4, hm⟩ from by simp [hS, hm]]
        rw [hlayer 0 4 (by omega) hm, hsum2 (Dim 0) (fun n => cw 0 4 n * S 0 n) hD0]
        have hsub : -xv + tf 0 = tf 0 - xv := by ring
        simp [cw, cb, hS00, hS01, hsub]
      have hpar1 : (1 / 2) % 2 = 0 := by norm_num
      have hdiv1 : 1 / 2 = 0 := by norm_num
      have hmod1 : 1 % 2 = 1 := by norm_num
      have hC0 : S 2 0 = Y 0 0 xv := by
        have hm : (0:ℕ) < Dim (1 + 1) := by rw [hD2]; norm_num
        rw [show S 2 0 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (1 + 1) u ⟨0, hm⟩ from by simp [hS, hm]]
        rw [hlayer 1 0 (by omega) hm, hsum5 (Dim 1) (fun n => cw 1 0 n * S 1 n) hD1]
        simp [cw, cb, hmod1, hB0, hy00]
      have hC1 : S 2 1 = Y 1 0 xv := by
        have hm : (1:ℕ) < Dim (1 + 1) := by rw [hD2]; norm_num
        rw [show S 2 1 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (1 + 1) u ⟨1, hm⟩ from by simp [hS, hm]]
        rw [hlayer 1 1 (by omega) hm, hsum5 (Dim 1) (fun n => cw 1 1 n * S 1 n) hD1]
        simp [cw, cb, hmod1, hB1, hY0]
      have hC2 : S 2 2 = xv := by
        have hm : (2:ℕ) < Dim (1 + 1) := by rw [hD2]; norm_num
        rw [show S 2 2 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (1 + 1) u ⟨2, hm⟩ from by simp [hS, hm]]
        rw [hlayer 1 2 (by omega) hm, hsum5 (Dim 1) (fun n => cw 1 2 n * S 1 n) hD1]
        simp [cw, cb, hmod1, hB2, hxv0, max_eq_left hxv0]
      have hC3 : S 2 3 = Dv 0 := by
        have hm : (3:ℕ) < Dim (1 + 1) := by rw [hD2]; norm_num
        rw [show S 2 3 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (1 + 1) u ⟨3, hm⟩ from by simp [hS, hm]]
        rw [hlayer 1 3 (by omega) hm, hsum5 (Dim 1) (fun n => cw 1 3 n * S 1 n) hD1]
        have key : (fun n : ℕ => cw 1 3 n * S 1 n) 0 + (fun n : ℕ => cw 1 3 n * S 1 n) 1
              + (fun n : ℕ => cw 1 3 n * S 1 n) 2 + (fun n : ℕ => cw 1 3 n * S 1 n) 3
              + (fun n : ℕ => cw 1 3 n * S 1 n) 4 + cb 1 3
            = w * hh / 2 - w * max (xv - tf 0) 0 - w * max (tf 0 - xv) 0 - Y 0 0 xv := by
          simp [cw, cb, hmod1, hpar1, hdiv1, hB0, hB3, hB4]
          ring
        rw [key]
        simp [hDv, hY0]
      have hC4 : S 2 4 = 0 := by
        have hm : (4:ℕ) < Dim (1 + 1) := by rw [hD2]; norm_num
        rw [show S 2 4 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (1 + 1) u ⟨4, hm⟩ from by simp [hS, hm]]
        rw [hlayer 1 4 (by omega) hm, hsum5 (Dim 1) (fun n => cw 1 4 n * S 1 n) hD1]
        simp [cw, cb, hmod1]
      have hbase : (∀ n, n ≤ 4 → S 1 n = (if n = 0 then Y 0 0 xv else if n = 1 then Y 1 0 xv
          else if n = 2 then xv else if n = 3 then max (xv - tf 0) 0 else max (tf 0 - xv) 0)) ∧
        (∀ n, n ≤ 4 → S 2 n = (if n = 0 then Y 0 0 xv else if n = 1 then Y 1 0 xv
          else if n = 2 then xv else if n = 3 then Dv 0 else 0)) := by
        constructor
        · intro n hn
          interval_cases n
          · simpa using hB0
          · simpa using hB1
          · simpa using hB2
          · simpa using hB3
          · simpa using hB4
        · intro n hn
          interval_cases n
          · simpa using hC0
          · simpa using hC1
          · simpa using hC2
          · simpa using hC3
          · simpa using hC4
      have hYnn : ∀ (n : ℕ), n ≤ K → ∀ γ : Fin 2, 0 ≤ Y γ n xv := by
        intro n
        induction n with
        | zero =>
          intro _ γ
          rw [hY0]
        | succ m ih =>
          intro hn γ
          have hmK : m < K := by omega
          rw [hYstep ⟨m, hmK⟩ γ xv]
          split_ifs with h
          · exact le_trans (ih (by omega) γ) (le_max_left _ _)
          · exact ih (by omega) γ
      have hmod2 : ∀ x : ℕ, x % 2 = 0 ∨ x % 2 = 1 := by
        intro x
        have h := Nat.mod_lt x (by norm_num : 0 < 2)
        omega
      let V1 : ℕ → ℕ → ℝ := fun a n =>
        if n = 0 then Y 0 a xv else if n = 1 then Y 1 a xv else if n = 2 then xv
        else if n = 3 then max (xv - tf a) 0 else max (tf a - xv) 0
      let V2 : ℕ → ℕ → ℝ := fun a n =>
        if n = 0 then Y 0 a xv else if n = 1 then Y 1 a xv else if n = 2 then xv
        else if n = 3 then Dv a else 0
      have hbase1 : ∀ n, n ≤ 4 → S 1 n = V1 0 n := fun n hn => hbase.1 n hn
      have hbase2 : ∀ n, n ≤ 4 → S 2 n = V2 0 n := fun n hn => hbase.2 n hn
      have key : ∀ a : ℕ, a < K →
          (∀ n, n ≤ 4 → S (2 * a + 1) n = V1 a n) ∧
            (∀ n, n ≤ 4 → S (2 * a + 2) n = V2 a n) := by
        intro a
        induction a with
        | zero =>
          intro _
          exact ⟨hbase1, hbase2⟩
        | succ m ih =>
          intro hm1
          obtain ⟨ih1, ih2⟩ := ih (by omega)
          have hmK : m < K := by omega
          have hFoldJ : 2 * m + 2 < 2 * K := by omega
          have hFoldDim : Dim (2 * m + 2) = 5 := hDeven m hmK
          have hFoldDim' : Dim (2 * m + 2 + 1) = 5 := hDodd (m + 1) hm1
          have hidx0 : ¬ (2 * m + 2 = 0) := by omega
          have hmod0 : (2 * m + 2) % 2 = 0 := by omega
          have hdiv0 : (2 * m + 2) / 2 = m + 1 := by omega
          have e0 : S (2 * m + 2) 0 = Y 0 m xv := ih2 0 (by norm_num)
          have e1 : S (2 * m + 2) 1 = Y 1 m xv := ih2 1 (by norm_num)
          have e2 : S (2 * m + 2) 2 = xv := ih2 2 (by norm_num)
          have e3 : S (2 * m + 2) 3 = Dv m := ih2 3 (by norm_num)
          have e4 : S (2 * m + 2) 4 = 0 := ih2 4 (by norm_num)
          have hA0 : (0 : ℝ) ≤ Y 0 m xv := hYnn m (by omega) 0
          have hA1 : (0 : ℝ) ≤ Y 1 m xv := hYnn m (by omega) 1
          have f2 : S (2 * m + 2 + 1) 2 = xv := by
            have hm : (2 : ℕ) < Dim (2 * m + 2 + 1) := by rw [hFoldDim']; norm_num
            rw [show S (2 * m + 2 + 1) 2 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * m + 2 + 1) u ⟨2, hm⟩ from by
              simp [hS, hm]]
            rw [hlayer (2 * m + 2) 2 hFoldJ hm,
              hsum5 (Dim (2 * m + 2)) (fun n => cw (2 * m + 2) 2 n * S (2 * m + 2) n) hFoldDim]
            simp [cw, cb, hidx0, hmod0, e2, hxv0, max_eq_left hxv0]
          have f3 : S (2 * m + 2 + 1) 3 = max (xv - tf (m + 1)) 0 := by
            have hm : (3 : ℕ) < Dim (2 * m + 2 + 1) := by rw [hFoldDim']; norm_num
            rw [show S (2 * m + 2 + 1) 3 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * m + 2 + 1) u ⟨3, hm⟩ from by
              simp [hS, hm]]
            rw [hlayer (2 * m + 2) 3 hFoldJ hm,
              hsum5 (Dim (2 * m + 2)) (fun n => cw (2 * m + 2) 3 n * S (2 * m + 2) n) hFoldDim]
            have hsub : xv + -tf (m + 1) = xv - tf (m + 1) := by ring
            simp [cw, cb, hidx0, hmod0, hdiv0, e2, hsub]
          have f4 : S (2 * m + 2 + 1) 4 = max (tf (m + 1) - xv) 0 := by
            have hm : (4 : ℕ) < Dim (2 * m + 2 + 1) := by rw [hFoldDim']; norm_num
            rw [show S (2 * m + 2 + 1) 4 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * m + 2 + 1) u ⟨4, hm⟩ from by
              simp [hS, hm]]
            rw [hlayer (2 * m + 2) 4 hFoldJ hm,
              hsum5 (Dim (2 * m + 2)) (fun n => cw (2 * m + 2) 4 n * S (2 * m + 2) n) hFoldDim]
            have hsub : -xv + tf (m + 1) = tf (m + 1) - xv := by ring
            simp [cw, cb, hidx0, hmod0, hdiv0, e2, hsub]
          have f0 : S (2 * m + 2 + 1) 0 = Y 0 (m + 1) xv := by
            have hm : (0 : ℕ) < Dim (2 * m + 2 + 1) := by rw [hFoldDim']; norm_num
            rw [show S (2 * m + 2 + 1) 0 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * m + 2 + 1) u ⟨0, hm⟩ from by
              simp [hS, hm]]
            rw [hlayer (2 * m + 2) 0 hFoldJ hm,
              hsum5 (Dim (2 * m + 2)) (fun n => cw (2 * m + 2) 0 n * S (2 * m + 2) n) hFoldDim]
            rcases hmod2 m with hp | hp
            · have hs : Y 0 (m + 1) xv = max (Y 0 m xv)
                  (w * hh / 2 - w * max (xv - tf m) 0 - w * max (tf m - xv) 0) := by
                have h := hYstep ⟨m, hmK⟩ 0 xv
                rw [if_pos (by simpa using hp)] at h
                have hnc : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k ⟨m, hmK⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero = tf m := rfl
                rw [hnc] at h
                rw [h]
                have harg : Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
                      (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (xv - tf m) 0 - max (tf m - xv) 0)
                    = w * hh / 2 - w * max (xv - tf m) 0 - w * max (tf m - xv) 0 := by
                  simp only [w, hh, tf]
                  ring
                rw [harg]
              rw [hs]
              have hpf : pf m = 0 := by ext; simpa [pf] using hp
              have hkey : (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 0
                    + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 1
                    + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 2
                    + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 3
                    + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 4
                    + cb (2 * m + 2) 0 = Y 0 m xv + Dv m := by
                simp [cw, cb, hidx0, hmod0, hdiv0, hp, e0, e3]
              rw [hkey]
              simp only [hDv, hpf]
              rw [hmax (Y 0 m xv)
                (w * hh / 2 - w * max (xv - tf m) 0 - w * max (tf m - xv) 0)]
              rw [max_eq_left (le_trans hA0 (le_max_left _ _))]
            · have hs : Y 0 (m + 1) xv = Y 0 m xv := by
                have h := hYstep ⟨m, hmK⟩ 0 xv
                rw [if_neg (by simp [hp])] at h
                rw [h]
              have hkey : (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 0
                    + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 1
                    + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 2
                    + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 3
                    + (fun n : ℕ => cw (2 * m + 2) 0 n * S (2 * m + 2) n) 4
                    + cb (2 * m + 2) 0 = Y 0 m xv := by
                simp [cw, cb, hidx0, hmod0, hdiv0, hp, e0, e3]
              rw [hkey, hs]
              exact max_eq_left hA0
          have f1 : S (2 * m + 2 + 1) 1 = Y 1 (m + 1) xv := by
            have hm : (1 : ℕ) < Dim (2 * m + 2 + 1) := by rw [hFoldDim']; norm_num
            rw [show S (2 * m + 2 + 1) 1 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * m + 2 + 1) u ⟨1, hm⟩ from by
              simp [hS, hm]]
            rw [hlayer (2 * m + 2) 1 hFoldJ hm,
              hsum5 (Dim (2 * m + 2)) (fun n => cw (2 * m + 2) 1 n * S (2 * m + 2) n) hFoldDim]
            rcases hmod2 m with hp | hp
            · have hs : Y 1 (m + 1) xv = Y 1 m xv := by
                have h := hYstep ⟨m, hmK⟩ 1 xv
                rw [if_neg (by simp [hp])] at h
                rw [h]
              have hkey : (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 0
                    + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 1
                    + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 2
                    + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 3
                    + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 4
                    + cb (2 * m + 2) 1 = Y 1 m xv := by
                simp [cw, cb, hidx0, hmod0, hdiv0, hp, e1, e3]
              rw [hkey, hs]
              exact max_eq_left hA1
            · have hs : Y 1 (m + 1) xv = max (Y 1 m xv)
                  (w * hh / 2 - w * max (xv - tf m) 0 - w * max (tf m - xv) 0) := by
                have h := hYstep ⟨m, hmK⟩ 1 xv
                rw [if_pos (by simpa using hp)] at h
                have hnc : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k ⟨m, hmK⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero = tf m := rfl
                rw [hnc] at h
                rw [h]
                have harg : Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
                      (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (xv - tf m) 0 - max (tf m - xv) 0)
                    = w * hh / 2 - w * max (xv - tf m) 0 - w * max (tf m - xv) 0 := by
                  simp only [w, hh, tf]
                  ring
                rw [harg]
              rw [hs]
              have hpf : pf m = 1 := by ext; simpa [pf] using hp
              have hkey : (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 0
                    + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 1
                    + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 2
                    + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 3
                    + (fun n : ℕ => cw (2 * m + 2) 1 n * S (2 * m + 2) n) 4
                    + cb (2 * m + 2) 1 = Y 1 m xv + Dv m := by
                simp [cw, cb, hidx0, hmod0, hdiv0, hp, e1, e3]
              rw [hkey]
              simp only [hDv, hpf]
              rw [hmax (Y 1 m xv)
                (w * hh / 2 - w * max (xv - tf m) 0 - w * max (tf m - xv) 0)]
              rw [max_eq_left (le_trans hA1 (le_max_left _ _))]
          refine ⟨?_, ?_⟩
          · intro n hn
            interval_cases n
            · simpa using f0
            · simpa using f1
            · simpa using f2
            · simpa using f3
            · simpa using f4
          · have hIncJ : 2 * m + 2 + 1 < 2 * K := by omega
            have hIncDim' : Dim (2 * m + 2 + 1 + 1) = 5 := hDeven (m + 1) hm1
            have hidx1 : ¬ (2 * m + 2 + 1 = 0) := by omega
            have hmod1' : (2 * m + 2 + 1) % 2 = 1 := by omega
            have hdiv1' : (2 * m + 2 + 1) / 2 = m + 1 := by omega
            have g0 : S (2 * m + 2 + 1 + 1) 0 = Y 0 (m + 1) xv := by
              have hm : (0 : ℕ) < Dim (2 * m + 2 + 1 + 1) := by rw [hIncDim']; norm_num
              rw [show S (2 * m + 2 + 1 + 1) 0 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * m + 2 + 1 + 1) u ⟨0, hm⟩ from by
                simp [hS, hm]]
              rw [hlayer (2 * m + 2 + 1) 0 hIncJ hm,
                hsum5 (Dim (2 * m + 2 + 1)) (fun n => cw (2 * m + 2 + 1) 0 n * S (2 * m + 2 + 1) n)
                  hFoldDim']
              have hB : (0 : ℝ) ≤ Y 0 (m + 1) xv := hYnn (m + 1) (by omega) 0
              simp [cw, cb, hidx1, hmod1', f0, hB, max_eq_left hB]
            have g1 : S (2 * m + 2 + 1 + 1) 1 = Y 1 (m + 1) xv := by
              have hm : (1 : ℕ) < Dim (2 * m + 2 + 1 + 1) := by rw [hIncDim']; norm_num
              rw [show S (2 * m + 2 + 1 + 1) 1 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * m + 2 + 1 + 1) u ⟨1, hm⟩ from by
                simp [hS, hm]]
              rw [hlayer (2 * m + 2 + 1) 1 hIncJ hm,
                hsum5 (Dim (2 * m + 2 + 1)) (fun n => cw (2 * m + 2 + 1) 1 n * S (2 * m + 2 + 1) n)
                  hFoldDim']
              have hB : (0 : ℝ) ≤ Y 1 (m + 1) xv := hYnn (m + 1) (by omega) 1
              simp [cw, cb, hidx1, hmod1', f1, hB, max_eq_left hB]
            have g2 : S (2 * m + 2 + 1 + 1) 2 = xv := by
              have hm : (2 : ℕ) < Dim (2 * m + 2 + 1 + 1) := by rw [hIncDim']; norm_num
              rw [show S (2 * m + 2 + 1 + 1) 2 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * m + 2 + 1 + 1) u ⟨2, hm⟩ from by
                simp [hS, hm]]
              rw [hlayer (2 * m + 2 + 1) 2 hIncJ hm,
                hsum5 (Dim (2 * m + 2 + 1)) (fun n => cw (2 * m + 2 + 1) 2 n * S (2 * m + 2 + 1) n)
                  hFoldDim']
              simp [cw, cb, hidx1, hmod1', f2, hxv0, max_eq_left hxv0]
            have g3 : S (2 * m + 2 + 1 + 1) 3 = Dv (m + 1) := by
              rcases hmod2 (m + 1) with hp | hp
              · have hm : (3 : ℕ) < Dim (2 * m + 2 + 1 + 1) := by rw [hIncDim']; norm_num
                rw [show S (2 * m + 2 + 1 + 1) 3 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * m + 2 + 1 + 1) u ⟨3, hm⟩ from by
                  simp [hS, hm]]
                rw [hlayer (2 * m + 2 + 1) 3 hIncJ hm,
                  hsum5 (Dim (2 * m + 2 + 1))
                    (fun n => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) hFoldDim']
                have hkey : (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 0
                      + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 1
                      + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 2
                      + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 3
                      + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 4
                      + cb (2 * m + 2 + 1) 3
                    = w * hh / 2 - w * max (xv - tf (m + 1)) 0 - w * max (tf (m + 1) - xv) 0
                      - Y 0 (m + 1) xv := by
                  simp [cw, cb, hidx1, hmod1', hdiv1', hp, f0, f3, f4]
                  ring
                rw [hkey]
                have hpf : pf (m + 1) = 0 := by ext; simpa [pf] using hp
                simp only [hDv, hpf]
              · have hm : (3 : ℕ) < Dim (2 * m + 2 + 1 + 1) := by rw [hIncDim']; norm_num
                rw [show S (2 * m + 2 + 1 + 1) 3 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * m + 2 + 1 + 1) u ⟨3, hm⟩ from by
                  simp [hS, hm]]
                rw [hlayer (2 * m + 2 + 1) 3 hIncJ hm,
                  hsum5 (Dim (2 * m + 2 + 1))
                    (fun n => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) hFoldDim']
                have hkey : (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 0
                      + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 1
                      + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 2
                      + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 3
                      + (fun n : ℕ => cw (2 * m + 2 + 1) 3 n * S (2 * m + 2 + 1) n) 4
                      + cb (2 * m + 2 + 1) 3
                    = w * hh / 2 - w * max (xv - tf (m + 1)) 0 - w * max (tf (m + 1) - xv) 0
                      - Y 1 (m + 1) xv := by
                  simp [cw, cb, hidx1, hmod1', hdiv1', hp, f1, f3, f4]
                  ring
                rw [hkey]
                have hpf : pf (m + 1) = 1 := by ext; simpa [pf] using hp
                simp only [hDv, hpf]
            have g4 : S (2 * m + 2 + 1 + 1) 4 = 0 := by
              have hm : (4 : ℕ) < Dim (2 * m + 2 + 1 + 1) := by rw [hIncDim']; norm_num
              rw [show S (2 * m + 2 + 1 + 1) 4 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * m + 2 + 1 + 1) u ⟨4, hm⟩ from by
                simp [hS, hm]]
              rw [hlayer (2 * m + 2 + 1) 4 hIncJ hm,
                hsum5 (Dim (2 * m + 2 + 1)) (fun n => cw (2 * m + 2 + 1) 4 n * S (2 * m + 2 + 1) n)
                  hFoldDim']
              simp [cw, cb, hidx1, hmod1']
            intro n hn
            interval_cases n
            · simpa using g0
            · simpa using g1
            · simpa using g2
            · simpa using g3
            · simpa using g4
      have hKsub : K - 1 < K := by omega
      obtain ⟨-, hPK⟩ := key (K - 1) hKsub
      have hidxK : 2 * (K - 1) + 2 = 2 * K := by omega
      have q0 : S (2 * K) 0 = Y 0 (K - 1) xv := by
        rw [← hidxK]
        exact hPK 0 (by norm_num)
      have q1 : S (2 * K) 1 = Y 1 (K - 1) xv := by
        rw [← hidxK]
        exact hPK 1 (by norm_num)
      have q3 : S (2 * K) 3 = Dv (K - 1) := by
        rw [← hidxK]
        exact hPK 3 (by norm_num)
      have hDimK : Dim (2 * K) = 5 := by
        have h1 : ¬ (2 * K = 0) := by omega
        have h2 : ¬ (2 * K = 2 * K + 1) := by omega
        show (if 2 * K = 0 then 2 else if 2 * K = 2 * K + 1 then 2 else 5) = 5
        rw [if_neg h1, if_neg h2]
      have hK0 : ¬ (2 * K = 0) := by omega
      have hKmod : (2 * K) % 2 = 0 := by omega
      have hKdiv : (2 * K) / 2 = K := by omega
      have hfm0 : (0 : ℕ) < Dim (2 * K + 1) := by
        have h2 : Dim (2 * K + 1) = 2 := hout
        rw [h2]
        norm_num
      have hfm1 : (1 : ℕ) < Dim (2 * K + 1) := by
        have h2 : Dim (2 * K + 1) = 2 := hout
        rw [h2]
        norm_num
      have hfin : ∀ (m : ℕ) (hm : m < Dim (2 * K + 1)),
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * K + 1) u ⟨m, hm⟩
            = (∑ q : Fin (Dim (2 * K)), (fun n : ℕ => cw (2 * K) m n * S (2 * K) n) (q : ℕ))
              + cb (2 * K) m := by
        intro m hm
        show (if 2 * K < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin (Θ.dim (2 * K)), Θ.weight (2 * K) ⟨m, hm⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * K) u q)
              + Θ.bias (2 * K) ⟨m, hm⟩)
            = (∑ q : Fin (Dim (2 * K)), (fun n : ℕ => cw (2 * K) m n * S (2 * K) n) (q : ℕ))
              + cb (2 * K) m
        rw [if_neg (show ¬ (2 * K < Θ.depth) from by
          show ¬ (2 * K < 2 * K)
          omega)]
        simp only [hSu]
        rfl
      have r0 : S (2 * K + 1) 0 = Y 0 K xv := by
        rw [show S (2 * K + 1) 0 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * K + 1) u ⟨0, hfm0⟩ from
          (hSu (2 * K + 1) ⟨0, hfm0⟩).symm]
        rw [hfin 0 hfm0, hsum5 (Dim (2 * K)) (fun n => cw (2 * K) 0 n * S (2 * K) n) hDimK]
        rcases hmod2 (K - 1) with hp | hp
        · have hs : Y 0 K xv = max (Y 0 (K - 1) xv)
              (w * hh / 2 - w * max (xv - tf (K - 1)) 0 - w * max (tf (K - 1) - xv) 0) := by
            have h := hYstep ⟨K - 1, by omega⟩ 0 xv
            rw [if_pos (by simpa using hp)] at h
            rw [show (K - 1) + 1 = K by omega] at h
            have hnc : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k ⟨K - 1, by omega⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero = tf (K - 1) := rfl
            rw [hnc] at h
            rw [h]
            have harg : Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
                  (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (xv - tf (K - 1)) 0 - max (tf (K - 1) - xv) 0)
                = w * hh / 2 - w * max (xv - tf (K - 1)) 0 - w * max (tf (K - 1) - xv) 0 := by
              simp only [w, hh, tf]
              ring
            rw [harg]
          rw [hs]
          have hpf : pf (K - 1) = 0 := by ext; simpa [pf] using hp
          have hkey : (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 0
                + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 1
                + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 2
                + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 3
                + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 4
                + cb (2 * K) 0 = Y 0 (K - 1) xv + Dv (K - 1) := by
            simp [cw, cb, hK0, hKmod, hKdiv, hp, q0, q1, q3]
          rw [hkey]
          simp only [hDv, hpf]
          rw [hmax (Y 0 (K - 1) xv)
            (w * hh / 2 - w * max (xv - tf (K - 1)) 0 - w * max (tf (K - 1) - xv) 0)]
        · have hs : Y 0 K xv = Y 0 (K - 1) xv := by
            have h := hYstep ⟨K - 1, by omega⟩ 0 xv
            rw [if_neg (by simp [hp])] at h
            rw [show (K - 1) + 1 = K by omega] at h
            rw [h]
          have hkey : (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 0
                + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 1
                + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 2
                + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 3
                + (fun n : ℕ => cw (2 * K) 0 n * S (2 * K) n) 4
                + cb (2 * K) 0 = Y 0 (K - 1) xv := by
            simp [cw, cb, hK0, hKmod, hKdiv, hp, q0, q1, q3]
          rw [hkey, hs]
      have r1 : S (2 * K + 1) 1 = Y 1 K xv := by
        rw [show S (2 * K + 1) 1 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * K + 1) u ⟨1, hfm1⟩ from
          (hSu (2 * K + 1) ⟨1, hfm1⟩).symm]
        rw [hfin 1 hfm1, hsum5 (Dim (2 * K)) (fun n => cw (2 * K) 1 n * S (2 * K) n) hDimK]
        rcases hmod2 (K - 1) with hp | hp
        · have hs : Y 1 K xv = Y 1 (K - 1) xv := by
            have h := hYstep ⟨K - 1, by omega⟩ 1 xv
            rw [if_neg (by simp [hp])] at h
            rw [show (K - 1) + 1 = K by omega] at h
            rw [h]
          have hkey : (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 0
                + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 1
                + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 2
                + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 3
                + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 4
                + cb (2 * K) 1 = Y 1 (K - 1) xv := by
            simp [cw, cb, hK0, hKmod, hKdiv, hp, q0, q1, q3]
          rw [hkey, hs]
        · have hs : Y 1 K xv = max (Y 1 (K - 1) xv)
              (w * hh / 2 - w * max (xv - tf (K - 1)) 0 - w * max (tf (K - 1) - xv) 0) := by
            have h := hYstep ⟨K - 1, by omega⟩ 1 xv
            rw [if_pos (by simpa using hp)] at h
            rw [show (K - 1) + 1 = K by omega] at h
            have hnc : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k ⟨K - 1, by omega⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero = tf (K - 1) := rfl
            rw [hnc] at h
            rw [h]
            have harg : Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
                  (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (xv - tf (K - 1)) 0 - max (tf (K - 1) - xv) 0)
                = w * hh / 2 - w * max (xv - tf (K - 1)) 0 - w * max (tf (K - 1) - xv) 0 := by
              simp only [w, hh, tf]
              ring
            rw [harg]
          rw [hs]
          have hpf : pf (K - 1) = 1 := by ext; simpa [pf] using hp
          have hkey : (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 0
                + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 1
                + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 2
                + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 3
                + (fun n : ℕ => cw (2 * K) 1 n * S (2 * K) n) 4
                + cb (2 * K) 1 = Y 1 (K - 1) xv + Dv (K - 1) := by
            simp [cw, cb, hK0, hKmod, hKdiv, hp, q0, q1, q3]
          rw [hkey]
          simp only [hDv, hpf]
          rw [hmax (Y 1 (K - 1) xv)
            (w * hh / 2 - w * max (xv - tf (K - 1)) 0 - w * max (tf (K - 1) - xv) 0)]
      have hi : (i : ℕ) < Dim (2 * K + 1) := by
        have h2 : Dim (2 * K + 1) = 2 := hout
        rw [h2]
        exact i.isLt
      have hcast : Fin.cast hout.symm i = (⟨(i : ℕ), hi⟩ : Fin (Dim (2 * K + 1))) :=
        Fin.ext (by simp)
      have hval : Θ.eval u (Fin.cast hout.symm i) = S (2 * K + 1) (i : ℕ) := by
        show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (2 * K + 1) u (Fin.cast hout.symm i) = S (2 * K + 1) (i : ℕ)
        rw [hcast]
        exact hSu (2 * K + 1) ⟨(i : ℕ), hi⟩
      rw [hval]
      fin_cases i
      · simpa using r0
      · simpa using r1
    exact ⟨Θ, hdepth, hin, hout, hwidth, hmain⟩
  have native_cross_statopia_math_node_3804847231_0b518c81 : ∀ (N : ℕ) (hN : 2 ≤ N)
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (a : ι → Fin 2 → Fin N) (cd : ι → Fin N) (Θb : ι → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : ∀ i, 0 < (Θb i).depth)
    (hinb : ∀ i, (Θb i).dim 0 = 2)
    (houtb : ∀ i, (Θb i).dim ((Θb i).depth + 1) = 2)
    (hwidth : ∀ i, ∀ j, j ≤ (Θb i).depth + 1 → (Θb i).dim j ≤ 5)
    (ha : ∀ i, a i 0 ≠ a i 1)
    (hcd : ∀ i j γ, cd i ≠ a j γ)
    (hdisj : ∀ i j, i ≠ j → ∀ γ γ' : Fin 2, a i γ ≠ a j γ'),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Θ.dim 0 = N) (hout : Θ.dim (Θ.depth + 1) = N),
      Θ.depth = ∑ i, (Θb i).depth ∧
      (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ N + 3) ∧
      (∀ (z : Fin N → ℝ),
        (∀ q, (∀ i γ, q ≠ a i γ) → 0 ≤ z q) →
        (∀ i γ, 0 ≤ (Θb i).eval
          (fun j : Fin ((Θb i).dim 0) => if (j : ℕ) = 0 then 0 else z (cd i))
          (Fin.cast (houtb i).symm γ)) →
        (∀ q, (∀ i γ, q ≠ a i γ) →
          Θ.eval (fun j : Fin (Θ.dim 0) => z (Fin.cast hin j))
            (Fin.cast hout.symm q) = z q) ∧
        (∀ i γ, Θ.eval (fun j : Fin (Θ.dim 0) => z (Fin.cast hin j))
            (Fin.cast hout.symm (a i γ))
          = (Θb i).eval
              (fun j : Fin ((Θb i).dim 0) => if (j : ℕ) = 0 then 0 else z (cd i))
              (Fin.cast (houtb i).symm γ))) := by
    intro N hN ι _ _ a cd Θb hdepth hinb houtb hwidth ha hcd hdisj
    classical
    have hreindex : ∀ {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (g : β → ℝ),
        (∑ x : α, g (e x)) = ∑ y : β, g y := by
      intro α β _ _ e g
      have h : (∑ x : α, g (e.toEmbedding x)) = ∑ y : β, g y := by
        rw [← Finset.sum_map (s := (Finset.univ : Finset α)) (e := e.toEmbedding),
          Finset.map_univ_equiv]
      simpa using h
    have hsingle : ∀ {n : ℕ} (j : Fin n) (g : Fin n → ℝ), (∀ i, i ≠ j → g i = 0) →
        (∑ i : Fin n, g i) = g j := by
      intro n j g hg
      exact Finset.sum_eq_single j (fun i _ hi => hg i hi) (by simp)
    have htwo : ∀ (g : Fin 2 → ℝ), (∑ i : Fin 2, g i) = g 0 + g 1 := fun g => Fin.sum_univ_two g
    have hsumL : ∀ (f : ι → ℕ) (l : List ι), l.Nodup → (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
      intro f l hl
      induction l with
      | nil => simp
      | cons x t ih =>
        have ht : t.Nodup := (List.nodup_cons.mp hl).2
        have hx : x ∉ t := (List.nodup_cons.mp hl).1
        have hx' : x ∉ t.toFinset := by simpa using hx
        rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hx', ih ht]
    let D : ι → ℕ := fun i => (Θb i).depth
    let L : List ι := (Finset.univ : Finset ι).toList
    have hLnodup : L.Nodup := Finset.nodup_toList _
    have hLmem : ∀ i, i ∈ L := fun i => by simp [L]
    have hLtoFinset : L.toFinset = Finset.univ := by
      ext i
      simp [List.mem_toFinset, hLmem i]
    have hsum_eq : (L.map D).sum = ∑ i, (Θb i).depth := by
      rw [hsumL D L hLnodup, hLtoFinset]
    have himage : ∀ {m M : ℕ} (e : Fin m ↪ Fin M) (F : Fin M → ℝ),
        (∀ q, (∀ c, e c ≠ q) → F q = 0) → (∑ q : Fin M, F q) = ∑ c : Fin m, F (e c) := by
      intro m M e F hF
      rw [← Finset.sum_map (s := (Finset.univ : Finset (Fin m))) (e := e)]
      exact (Finset.sum_subset (fun x _ => Finset.mem_univ x) (fun q _ hq => hF q (fun c hc => by
        exact hq (Finset.mem_map.mpr ⟨c, Finset.mem_univ c, hc⟩)))).symm
    let posv : ι → Fin 5 → ℕ := fun i c =>
      if (c : ℕ) = 0 then ((a i 0 : Fin N) : ℕ)
      else if (c : ℕ) = 1 then ((a i 1 : Fin N) : ℕ)
      else if (c : ℕ) = 2 then N
      else if (c : ℕ) = 3 then N + 1
      else N + 2
    have hposv_lt : ∀ i (c : Fin 5), posv i c < N + 3 := by
      intro i c
      have h0 : ((a i 0 : Fin N) : ℕ) < N := (a i 0).isLt
      have h1 : ((a i 1 : Fin N) : ℕ) < N := (a i 1).isLt
      fin_cases c <;> simp [posv] <;> omega
    have hposv_inj : ∀ i, ∀ c c' : Fin 5, posv i c = posv i c' → c = c' := by
      intro i c c' h
      have h0 : ((a i 0 : Fin N) : ℕ) < N := (a i 0).isLt
      have h1 : ((a i 1 : Fin N) : ℕ) < N := (a i 1).isLt
      have h01 : ((a i 0 : Fin N) : ℕ) ≠ ((a i 1 : Fin N) : ℕ) := fun hh => ha i (Fin.ext hh)
      fin_cases c <;> fin_cases c' <;> simp [posv] at h ⊢ <;> omega
    let posc : ι → Fin 5 → Fin (N + 3) := fun i c => ⟨posv i c, hposv_lt i c⟩
    let pve : ι → Fin 5 ↪ Fin (N + 3) := fun i =>
      ⟨posc i, fun x y hxy => hposv_inj i x y (by simpa using congrArg Fin.val hxy)⟩
    let ndec : ι → ℕ → Option (Fin 5) := fun i q =>
      if h : ∃ c : Fin 5, posv i c = q then some (Classical.choose h) else none
    have hndec_pv : ∀ i (c : Fin 5), ndec i (posv i c) = some c := by
      intro i c
      have h : ∃ c' : Fin 5, posv i c' = posv i c := ⟨c, rfl⟩
      show (if h : ∃ c' : Fin 5, posv i c' = posv i c then some (Classical.choose h) else none) = some c
      rw [dif_pos h]
      exact congrArg some (hposv_inj i _ c (Classical.choose_spec h))
    have hndec_sound : ∀ i (q : ℕ) (c : Fin 5), ndec i q = some c → posv i c = q := by
      intro i q c h
      by_cases hq : ∃ c' : Fin 5, posv i c' = q
      · have h2 : ndec i q = some (Classical.choose hq) :=
          show (if h : ∃ c' : Fin 5, posv i c' = q then some (Classical.choose h) else none) =
            some (Classical.choose hq) from dif_pos hq
        rw [h2, Option.some.injEq] at h
        rw [← h]
        exact Classical.choose_spec hq
      · have h2 : ndec i q = none :=
          show (if h : ∃ c' : Fin 5, posv i c' = q then some (Classical.choose h) else none) =
            none from dif_neg hq
        rw [h2] at h
        exact absurd h (by simp)
    let idW : ℕ → ℕ → ℝ := fun r c => if r = c then 1 else 0
    let brow : ι → ℕ → ℕ → ℕ → ℝ := fun i m r c =>
      match ndec i r, ndec i c with
      | some c₀, some c' =>
        if h : (c₀ : ℕ) < (Θb i).dim (m + 1) then
          (if h2 : (c' : ℕ) < (Θb i).dim m then
            (Θb i).weight m ⟨c₀.val, h⟩ ⟨c'.val, h2⟩ else 0)
        else 0
      | _, _ => 0
    let bbia : ι → ℕ → ℕ → ℝ := fun i m r =>
      match ndec i r with
      | some c₀ => if h : (c₀ : ℕ) < (Θb i).dim (m + 1) then (Θb i).bias m ⟨c₀.val, h⟩ else 0
      | none => 0
    let expRow : ι → ℕ → ℕ → ℝ := fun i r c =>
      match ndec i r with
      | some c₀ =>
        if h : (c₀ : ℕ) < (Θb i).dim 1 then
          (if c = ((cd i : Fin N) : ℕ) then
            (Θb i).weight 0 ⟨c₀.val, h⟩ ⟨1, by have := hinb i; omega⟩ else 0)
        else 0
      | none => idW r c
    let irow : ι → ℕ → ℕ → ℕ → ℝ := fun i m r c =>
      if ndec i r = none then idW r c else brow i m r c
    let trow : ι → ι → ℕ → ℕ → ℝ := fun i i' r c =>
      if ndec i r = some 0 then brow i (Θb i).depth r c
      else if ndec i r = some 1 then brow i (Θb i).depth r c
      else if ndec i' r = none then idW r c else expRow i' r c
    let tbia : ι → ι → ℕ → ℝ := fun i i' r =>
      if ndec i r = some 0 then bbia i (Θb i).depth r
      else if ndec i r = some 1 then bbia i (Θb i).depth r
      else bbia i' 0 r
    let finRow : ι → ℕ → ℕ → ℝ := fun i r c =>
      if ndec i r = some 0 then brow i (Θb i).depth r c
      else if ndec i r = some 1 then brow i (Θb i).depth r c
      else idW r c
    let finBias : ι → ℕ → ℝ := fun i r =>
      if ndec i r = some 0 then bbia i (Θb i).depth r
      else if ndec i r = some 1 then bbia i (Θb i).depth r
      else 0
    let deepth : ℕ := (L.map D).sum
    let sch : List ι → ℕ → ℕ → ℕ → ℝ := fun l =>
      List.rec (fun (_ : ℕ) (r c : ℕ) => idW r c)
        (fun i rest ih m r c =>
          if m = 0 then expRow i r c
          else if m < (Θb i).depth then irow i m r c
          else if m = (Θb i).depth then
            (match rest with
             | [] => finRow i r c
             | i' :: _ => trow i i' r c)
          else ih (m - (Θb i).depth) r c) l
    let scb : List ι → ℕ → ℕ → ℝ := fun l =>
      List.rec (fun (_ : ℕ) (_ : ℕ) => (0 : ℝ))
        (fun i rest ih m r =>
          if m = 0 then bbia i 0 r
          else if m < (Θb i).depth then bbia i m r
          else if m = (Θb i).depth then
            (match rest with
             | [] => finBias i r
             | i' :: _ => tbia i i' r)
          else ih (m - (Θb i).depth) r) l
    let dimf : ℕ → ℕ := fun j => if j = 0 then N else if j = deepth + 1 then N else N + 3
    let Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      { depth := deepth
        dim := dimf
        weight := fun j r c => sch L j r.val c.val
        bias := fun j r => scb L j r.val }
    have hin : Θ.dim 0 = N := by
      show (if (0 : ℕ) = 0 then N else if (0 : ℕ) = deepth + 1 then N else N + 3) = N
      rw [if_pos rfl]
    have hout : Θ.dim (Θ.depth + 1) = N := by
      show (if deepth + 1 = 0 then N else if deepth + 1 = deepth + 1 then N else N + 3) = N
      rw [if_neg (by omega), if_pos rfl]
    have hdepth_eq : Θ.depth = ∑ i, (Θb i).depth := hsum_eq
    have hwidth' : ∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ N + 3 := by
      intro j _
      show (if j = 0 then N else if j = deepth + 1 then N else N + 3) ≤ N + 3
      split_ifs <;> omega
    refine ⟨Θ, hin, hout, hdepth_eq, hwidth', ?_⟩
    intro z hz hbn
    have hcast_val : ∀ {n m : ℕ} (h : n = m) (x : Fin n), (Fin.cast h x).val = x.val := by
      intro n m h x
      cases h
      rfl
    let X : Fin (Θ.dim 0) → ℝ := fun j => z (Fin.cast hin j)
    have hX : ∀ (r : ℕ) (hr : r < N), X ⟨r, by rw [hin]; exact hr⟩ = z ⟨r, hr⟩ := by
      intro r hr
      show z (Fin.cast hin ⟨r, by rw [hin]; exact hr⟩) = z ⟨r, hr⟩
      have he : (Fin.cast hin ⟨r, by rw [hin]; exact hr⟩ : Fin N) = ⟨r, hr⟩ :=
        Fin.ext (by rw [hcast_val])
      rw [he]
    let blkW : (i : ι) → Fin ((Θb i).dim 0) → ℝ := fun i j => if (j : ℕ) = 0 then 0 else z (cd i)
    let blkOut : (i : ι) → Fin 2 → ℝ := fun i γ => (Θb i).eval (blkW i) (Fin.cast (houtb i).symm γ)
    let nextC : (Fin N → ℝ) → ι → Fin N → ℝ := fun s i q =>
      if q = a i 0 then blkOut i 0 else if q = a i 1 then blkOut i 1 else max (s q) 0
    let TMv : ι → ℕ → (Fin N → ℝ) → ℕ → ℝ := fun i m s q =>
      match ndec i q with
      | some c =>
        (if h : (c : ℕ) < (Θb i).dim m then (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) m (blkW i)) ⟨c.val, h⟩ else 0)
      | none => (if h : q < N then max (s ⟨q, h⟩) 0 else 0)
    let Y : ℕ → ℕ → ℝ := fun j r => if h : r < Θ.dim j then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ j X ⟨r, h⟩ else 0
    have hdim_mid : ∀ j, 1 ≤ j → j ≤ deepth → Θ.dim j = N + 3 := by
      intro j h1 h2
      show (if j = 0 then N else if j = deepth + 1 then N else N + 3) = N + 3
      rw [if_neg (by omega), if_neg (by omega)]
    have hYmid : ∀ (j r : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ deepth) (hr : r < N + 3),
        Y j r = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ j X ⟨r, by rw [hdim_mid j h1 h2]; exact hr⟩ := by
      intro j r h1 h2 hr
      show (if h : r < Θ.dim j then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ j X ⟨r, h⟩ else 0) = _
      rw [dif_pos (by rw [hdim_mid j h1 h2]; exact hr)]
    have hsch_nil : ∀ (m r c : ℕ), sch [] m r c = idW r c := fun m r c => rfl
    have hscb_nil : ∀ (m r : ℕ), scb [] m r = 0 := fun m r => rfl
    have hsch_cons : ∀ (i : ι) (rest : List ι) (m r c : ℕ), sch (i :: rest) m r c =
        (if m = 0 then expRow i r c
         else if m < (Θb i).depth then irow i m r c
         else if m = (Θb i).depth then
           (match rest with | [] => finRow i r c | i' :: _ => trow i i' r c)
         else sch rest (m - (Θb i).depth) r c) := fun i rest m r c => rfl
    have hscb_cons : ∀ (i : ι) (rest : List ι) (m r : ℕ), scb (i :: rest) m r =
        (if m = 0 then bbia i 0 r
         else if m < (Θb i).depth then bbia i m r
         else if m = (Θb i).depth then
           (match rest with | [] => finBias i r | i' :: _ => tbia i i' r)
         else scb rest (m - (Θb i).depth) r) := fun i rest m r => rfl
    have hsch_exp : ∀ (i : ι) (rest : List ι) (r c : ℕ), sch (i :: rest) 0 r c = expRow i r c := by
      intro i rest r c
      rw [hsch_cons, if_pos rfl]
    have hscb_exp : ∀ (i : ι) (rest : List ι) (r : ℕ), scb (i :: rest) 0 r = bbia i 0 r := by
      intro i rest r
      rw [hscb_cons, if_pos rfl]
    have hsch_irow : ∀ (i : ι) (rest : List ι) (m r c : ℕ), 1 ≤ m → m < (Θb i).depth →
        sch (i :: rest) m r c = irow i m r c := by
      intro i rest m r c h1 h2
      rw [hsch_cons, if_neg (by omega), if_pos h2]
    have hscb_irow : ∀ (i : ι) (rest : List ι) (m r : ℕ), 1 ≤ m → m < (Θb i).depth →
        scb (i :: rest) m r = bbia i m r := by
      intro i rest m r h1 h2
      rw [hscb_cons, if_neg (by omega), if_pos h2]
    have hsch_trow : ∀ (i i' : ι) (rest : List ι) (r c : ℕ),
        sch (i :: i' :: rest) (Θb i).depth r c = trow i i' r c := by
      intro i i' rest r c
      have hd : 0 < (Θb i).depth := hdepth i
      have h := hsch_cons i (i' :: rest) (Θb i).depth r c
      rw [if_neg (show ¬((Θb i).depth = 0) by omega),
        if_neg (show ¬((Θb i).depth < (Θb i).depth) by omega),
        if_pos (show (Θb i).depth = (Θb i).depth from rfl)] at h
      exact h
    have hscb_trow : ∀ (i i' : ι) (rest : List ι) (r : ℕ),
        scb (i :: i' :: rest) (Θb i).depth r = tbia i i' r := by
      intro i i' rest r
      have hd : 0 < (Θb i).depth := hdepth i
      have h := hscb_cons i (i' :: rest) (Θb i).depth r
      rw [if_neg (show ¬((Θb i).depth = 0) by omega),
        if_neg (show ¬((Θb i).depth < (Θb i).depth) by omega),
        if_pos (show (Θb i).depth = (Θb i).depth from rfl)] at h
      exact h
    have hsch_fin : ∀ (i : ι) (r c : ℕ), sch (i :: []) (Θb i).depth r c = finRow i r c := by
      intro i r c
      have hd : 0 < (Θb i).depth := hdepth i
      have h := hsch_cons i [] (Θb i).depth r c
      rw [if_neg (show ¬((Θb i).depth = 0) by omega),
        if_neg (show ¬((Θb i).depth < (Θb i).depth) by omega),
        if_pos (show (Θb i).depth = (Θb i).depth from rfl)] at h
      exact h
    have hscb_fin : ∀ (i : ι) (r : ℕ), scb (i :: []) (Θb i).depth r = finBias i r := by
      intro i r
      have hd : 0 < (Θb i).depth := hdepth i
      have h := hscb_cons i [] (Θb i).depth r
      rw [if_neg (show ¬((Θb i).depth = 0) by omega),
        if_neg (show ¬((Θb i).depth < (Θb i).depth) by omega),
        if_pos (show (Θb i).depth = (Θb i).depth from rfl)] at h
      exact h
    have hsch_shift : ∀ (a : ι) (rest : List ι) (m r c : ℕ), 1 ≤ m →
        sch (a :: rest) (D a + m) r c = sch rest m r c := by
      intro a rest m r c hm
      have hDa : D a = (Θb a).depth := rfl
      rw [hsch_cons, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [show D a + m - (Θb a).depth = m by omega]
    have hscb_shift : ∀ (a : ι) (rest : List ι) (m r : ℕ), 1 ≤ m →
        scb (a :: rest) (D a + m) r = scb rest m r := by
      intro a rest m r hm
      have hDa : D a = (Θb a).depth := rfl
      rw [hscb_cons, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [show D a + m - (Θb a).depth = m by omega]
    have hLempty_or : L = [] ∨ ∃ (i₀ : ι) (t : List ι), L = i₀ :: t := by
      cases h : L with
      | nil => exact Or.inl rfl
      | cons i t => exact Or.inr ⟨i, t, rfl⟩
    have hcin : ∀ (n : ℕ), n = N + 3 → ∀ (F : ℕ → ℝ),
        (∑ q : Fin n, F q.val) = ∑ q : Fin (N + 3), F q.val := by
      intro n hn F
      rw [hn]
    have hlayer : ∀ (j : ℕ) (Row : ℕ → ℕ → ℝ) (Bias T T' : ℕ → ℝ),
        (1 ≤ j) → (j < deepth) →
        (∀ r c, sch L j r c = Row r c) → (∀ r, scb L j r = Bias r) →
        (∀ r : Fin (N + 3), Y j r = T r.val) →
        (∀ r : Fin (N + 3),
          max ((∑ q : Fin (N + 3), Row r.val q.val * T q.val) + Bias r.val) 0 = T' r.val) →
        ∀ r : Fin (N + 3), Y (j + 1) r = T' r.val := by
      intro j Row Bias T T' h1 h2 hR hB hT hT' r
      have hr3 : r.val < N + 3 := r.isLt
      have hdj : Θ.dim j = N + 3 := hdim_mid j h1 (by omega)
      have hdj1 : Θ.dim (j + 1) = N + 3 := hdim_mid (j + 1) (by omega) (by omega)
      have hlt : r.val < Θ.dim (j + 1) := by rw [hdj1]; exact hr3
      have hev : Y (j + 1) r =
          (if j < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin (Θ.dim j), Θ.weight j ⟨r.val, hlt⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ j X q)
              + Θ.bias j ⟨r.val, hlt⟩) := by
        have h1' : Y (j + 1) r = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (j + 1) X ⟨r.val, hlt⟩ := by
          show (if h : r.val < Θ.dim (j + 1) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (j + 1) X ⟨r.val, h⟩ else 0) =
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (j + 1) X ⟨r.val, hlt⟩
          exact dif_pos hlt
        exact h1'.trans rfl
      rw [hev, if_pos h2]
      have hW : ∀ q : Fin (Θ.dim j), Θ.weight j ⟨r.val, hlt⟩ q = Row r.val q.val := by
        intro q
        exact hR r.val q.val
      have hB' : Θ.bias j ⟨r.val, hlt⟩ = Bias r.val := hB r.val
      have hE : ∀ q : Fin (Θ.dim j), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ j X q = T q.val := by
        intro q
        have hq : Y j q.val = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ j X q := by
          show (if h : q.val < Θ.dim j then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ j X ⟨q.val, h⟩ else 0) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ j X q
          rw [dif_pos q.isLt]
        rw [← hq]
        exact hT ⟨q.val, by rw [← hdj]; exact q.isLt⟩
      have hfin : (∑ q : Fin (Θ.dim j), Θ.weight j ⟨r.val, hlt⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ j X q)
          = ∑ q : Fin (N + 3), Row r.val q.val * T q.val := by
        rw [Finset.sum_congr rfl (fun q (_ : q ∈ Finset.univ) => by rw [hW q, hE q])]
        exact hcin (Θ.dim j) hdj (fun c => Row r.val c * T c)
      rw [hfin, hB']
      simpa using hT' r
    have hcinN : ∀ (n : ℕ), n = N → ∀ (F : ℕ → ℝ),
        (∑ q : Fin n, F q.val) = ∑ q : Fin N, F q.val := by
      intro n hn F
      rw [hn]
    have hshift_all : ∀ (pre l : List ι) (m r c : ℕ), 1 ≤ m →
        sch (pre ++ l) ((pre.map D).sum + m) r c = sch l m r c := by
      intro pre
      induction pre with
      | nil =>
        intro l m r c _
        simp
      | cons a pre ih =>
        intro l m r c hm
        have h2 : D a + (pre.map D).sum + m = D a + ((pre.map D).sum + m) := by omega
        rw [List.cons_append, List.map_cons, List.sum_cons, h2,
          hsch_shift a (pre ++ l) ((pre.map D).sum + m) r c (by omega)]
        exact ih l m r c hm
    have hshift_allb : ∀ (pre l : List ι) (m r : ℕ), 1 ≤ m →
        scb (pre ++ l) ((pre.map D).sum + m) r = scb l m r := by
      intro pre
      induction pre with
      | nil =>
        intro l m r _
        simp
      | cons a pre ih =>
        intro l m r hm
        have h2 : D a + (pre.map D).sum + m = D a + ((pre.map D).sum + m) := by omega
        rw [List.cons_append, List.map_cons, List.sum_cons, h2,
          hscb_shift a (pre ++ l) ((pre.map D).sum + m) r (by omega)]
        exact ih l m r hm
    have hp2 : ∀ i, posv i 2 = N := by intro i; simp [posv]
    have hp3 : ∀ i, posv i 3 = N + 1 := by intro i; simp [posv]
    have hp4 : ∀ i, posv i 4 = N + 2 := by intro i; simp [posv]
    have hTMvP : ∀ (i : ι) (m : ℕ) (s : Fin N → ℝ) (c : Fin 5), (hc : (c : ℕ) < (Θb i).dim m) →
        TMv i m s (posv i c) = (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) m (blkW i)) ⟨c.val, hc⟩ := by
      intro i m s c hc
      show (match ndec i (posv i c) with
        | some c' => (if h : (c' : ℕ) < (Θb i).dim m then (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) m (blkW i)) ⟨c'.val, h⟩ else 0)
        | none => (if h : posv i c < N then max (s ⟨posv i c, h⟩) 0 else 0)) =
        (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) m (blkW i)) ⟨c.val, hc⟩
      rw [hndec_pv i c]
      exact dif_pos hc
    have hTMvN : ∀ (i : ι) (m : ℕ) (s : Fin N → ℝ) (q : ℕ), ndec i q = none → ∀ (hq : q < N),
        TMv i m s q = max (s ⟨q, hq⟩) 0 := by
      intro i m s q hn hq
      show (match ndec i q with
        | some c' => (if h : (c' : ℕ) < (Θb i).dim m then (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) m (blkW i)) ⟨c'.val, h⟩ else 0)
        | none => (if h : q < N then max (s ⟨q, h⟩) 0 else 0)) = max (s ⟨q, hq⟩) 0
      rw [hn]
      exact dif_pos hq
    have hbrow : ∀ (i : ι) (m : ℕ) (r q : ℕ), ndec i r = none → irow i m r q = idW r q := by
      intro i m r q hn
      show (if ndec i r = none then idW r q else brow i m r q) = idW r q
      rw [if_pos hn]
    have hbrow2 : ∀ (i : ι) (m : ℕ) (r q : ℕ), ndec i r ≠ none → irow i m r q = brow i m r q := by
      intro i m r q hc
      show (if ndec i r = none then idW r q else brow i m r q) = brow i m r q
      rw [if_neg hc]
    have hbrow0 : ∀ (i : ι) (m r q : ℕ), ndec i q = none → brow i m r q = 0 := by
      intro i m r q hn
      show (match ndec i r, ndec i q with
        | some c₀, some c' => if h : (c₀ : ℕ) < (Θb i).dim (m + 1) then
            (if h2 : (c' : ℕ) < (Θb i).dim m then
              (Θb i).weight m ⟨c₀.val, h⟩ ⟨c'.val, h2⟩ else 0)
          else 0
        | _, _ => 0) = 0
      rw [hn]
      cases ndec i r <;> rfl
    have hcol : ∀ (i : ι) (m : ℕ), m ≤ (Θb i).depth + 1 → Fin ((Θb i).dim m) ↪ Fin (N + 3) := by
      intro i m hm
      refine ⟨fun c => posc i ⟨c.val, by have hw := hwidth i m hm; omega⟩, ?_⟩
      intro x y hxy
      have hx5 : x.val < 5 := by have hw := hwidth i m hm; omega
      have hy5 : y.val < 5 := by have hw := hwidth i m hm; omega
      have hv : posv i ⟨x.val, hx5⟩ = posv i ⟨y.val, hy5⟩ := congrArg Fin.val hxy
      have hinj := hposv_inj i ⟨x.val, hx5⟩ ⟨y.val, hy5⟩ hv
      exact Fin.ext (by simpa using congrArg (fun t : Fin 5 => (t : ℕ)) hinj)
    have hstepI : ∀ (i : ι) (m : ℕ) (s : Fin N → ℝ) (k : ℕ),
        (1 ≤ m) → (m < (Θb i).depth) → (1 ≤ k) → (k < deepth) →
        (∀ r c, sch L k r c = irow i m r c) → (∀ r, scb L k r = bbia i m r) →
        (∀ r : Fin (N + 3), Y k r = TMv i m s r.val) →
        ∀ r : Fin (N + 3), Y (k + 1) r = TMv i (m + 1) s r.val := by
      intro i m s k hm1 hm2 hk1 hk2 hR hB hT
      refine hlayer k (irow i m) (bbia i m) (TMv i m s) (TMv i (m + 1) s) hk1 hk2 hR hB hT ?_
      intro r
      cases hnd : ndec i r.val with
      | none =>
        have hrN : r.val < N := by
          have hq2 := hndec_pv i 2
          rw [hp2 i] at hq2
          have hq3 := hndec_pv i 3
          rw [hp3 i] at hq3
          have hq4 := hndec_pv i 4
          rw [hp4 i] at hq4
          rcases Nat.lt_or_ge r.val N with h | h
          · exact h
          · exfalso
            have h2 : r.val = N ∨ r.val = N + 1 ∨ r.val = N + 2 := by omega
            rcases h2 with h2 | h2 | h2
            · rw [h2] at hnd; rw [hq2] at hnd; exact absurd hnd (by simp)
            · rw [h2] at hnd; rw [hq3] at hnd; exact absurd hnd (by simp)
            · rw [h2] at hnd; rw [hq4] at hnd; exact absurd hnd (by simp)
        have hsl : (∑ q : Fin (N + 3), irow i m r.val q.val * TMv i m s q.val)
            = TMv i m s r.val := by
          have h1 : (∑ q : Fin (N + 3), irow i m r.val q.val * TMv i m s q.val)
              = ∑ q : Fin (N + 3), (if r.val = (q : ℕ) then (1 : ℝ) else 0) * TMv i m s q.val := by
            apply Finset.sum_congr rfl
            intro q _
            rw [hbrow i m r.val q.val hnd]
          rw [h1, hsingle r
            (fun q' => (if r.val = (q' : ℕ) then (1 : ℝ) else 0) * TMv i m s q') (by
              intro q' hq'
              have hne : r.val ≠ (q' : ℕ) := fun hh => hq' (Fin.ext hh.symm)
              show (if r.val = (q' : ℕ) then (1 : ℝ) else 0) * TMv i m s q'.val = 0
              rw [if_neg hne, zero_mul]), if_pos rfl, one_mul]
        have hb0 : bbia i m r.val = 0 := by
          show (match ndec i r.val with
            | some c₀ => if h : (c₀ : ℕ) < (Θb i).dim (m + 1) then (Θb i).bias m ⟨c₀.val, h⟩ else 0
            | none => 0) = 0
          simp only [hnd]
        rw [hsl, hb0, hTMvN i m s r.val hnd hrN, hTMvN i (m + 1) s r.val hnd hrN,
          add_zero, max_assoc, max_self]
      | some c₀ =>
        by_cases hc : (c₀ : ℕ) < (Θb i).dim (m + 1)
        · have hbB : bbia i m r.val = (Θb i).bias m ⟨c₀.val, hc⟩ := by
            show (match ndec i r.val with
              | some c' => if h : (c' : ℕ) < (Θb i).dim (m + 1) then (Θb i).bias m ⟨c'.val, h⟩ else 0
              | none => 0) = (Θb i).bias m ⟨c₀.val, hc⟩
            rw [hnd]
            exact dif_pos hc
          have hTm : TMv i (m + 1) s r.val = (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) (m + 1) (blkW i)) ⟨c₀.val, hc⟩ := by
            show (match ndec i r.val with
              | some c' => (if h : (c' : ℕ) < (Θb i).dim (m + 1) then
                  (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) (m + 1) (blkW i)) ⟨c'.val, h⟩ else 0)
              | none => (if h : r.val < N then max (s ⟨r.val, h⟩) 0 else 0)) =
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) (m + 1) (blkW i)) ⟨c₀.val, hc⟩
            rw [hnd]
            exact dif_pos hc
          rw [hbB, hTm]
          have hmle : m ≤ (Θb i).depth + 1 := by omega
          have hs : (∑ q : Fin (N + 3), irow i m r.val q.val * TMv i m s q.val)
              = ∑ c : Fin 5, (if h : (c : ℕ) < (Θb i).dim m then
                  (Θb i).weight m ⟨c₀.val, hc⟩ ⟨c.val, h⟩ *
                    (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) m (blkW i)) ⟨c.val, h⟩ else 0) := by
            rw [himage (pve i) (fun q => irow i m r.val q * TMv i m s q) (by
              intro q hq
              cases hq5 : ndec i q.val with
              | none =>
                show irow i m r.val q.val * TMv i m s q.val = 0
                rw [hbrow2 i m r.val q.val (by rw [hnd]; simp),
                  hbrow0 i m r.val q.val hq5, zero_mul]
              | some c' =>
                exact absurd (Fin.ext (by simpa using hndec_sound i q.val c' hq5)) (hq c'))]
            apply Finset.sum_congr rfl
            intro c _
            have hpv : ((pve i c : Fin (N + 3)) : ℕ) = posv i c := rfl
            rw [hpv, hbrow2 i m r.val (posv i c) (by rw [hnd]; simp)]
            show (match ndec i r.val, ndec i (posv i c) with
              | some c₀', some c'' => if h : (c₀' : ℕ) < (Θb i).dim (m + 1) then
                  (if h2 : (c'' : ℕ) < (Θb i).dim m then
                    (Θb i).weight m ⟨c₀'.val, h⟩ ⟨c''.val, h2⟩ else 0) else 0
              | _, _ => 0) *
              (match ndec i (posv i c) with
              | some c' => (if h : (c' : ℕ) < (Θb i).dim m then
                  (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) m (blkW i)) ⟨c'.val, h⟩ else 0)
              | none => (if h : posv i c < N then max (s ⟨posv i c, h⟩) 0 else 0)) =
              (if h : (c : ℕ) < (Θb i).dim m then
                (Θb i).weight m ⟨c₀.val, hc⟩ ⟨c.val, h⟩ *
                  (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) m (blkW i)) ⟨c.val, h⟩ else 0)
            rw [hnd, hndec_pv i c]
            by_cases h2 : (c : ℕ) < (Θb i).dim m
            · simp only [dif_pos hc, dif_pos h2]
            · simp only [dif_pos hc, dif_neg h2, zero_mul]
          have hs2 : (∑ c : Fin 5, (if h : (c : ℕ) < (Θb i).dim m then
                (Θb i).weight m ⟨c₀.val, hc⟩ ⟨c.val, h⟩ *
                  (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) m (blkW i)) ⟨c.val, h⟩ else 0))
              = ∑ c : Fin ((Θb i).dim m), (Θb i).weight m ⟨c₀.val, hc⟩ c *
                  (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) m (blkW i)) c := by
            rw [himage (⟨fun c => ⟨c.val, by have hw := hwidth i m hmle; omega⟩,
                fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy)⟩ :
                  Fin ((Θb i).dim m) ↪ Fin 5)
              (fun c => if h : (c : ℕ) < (Θb i).dim m then
                (Θb i).weight m ⟨c₀.val, hc⟩ ⟨c.val, h⟩ *
                  (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) m (blkW i)) ⟨c.val, h⟩ else 0) ?_]
            · apply Finset.sum_congr rfl
              intro c _
              have hlt : (↑((⟨fun c => ⟨c.val, by have hw := hwidth i m hmle; omega⟩,
                  fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy)⟩ :
                    Fin ((Θb i).dim m) ↪ Fin 5) c)) < (Θb i).dim m := c.isLt
              rw [dif_pos hlt]
              simp
            · intro c hc'
              have hnc : ¬((c : ℕ) < (Θb i).dim m) := by
                intro h
                exact hc' ⟨c.val, h⟩ (Fin.ext rfl)
              simp only [dif_neg hnc]
          rw [hs, hs2]
          rw [show (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) (m + 1) (blkW i)) ⟨c₀.val, hc⟩ =
              max ((∑ c : Fin ((Θb i).dim m), (Θb i).weight m ⟨c₀.val, hc⟩ c *
                (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) m (blkW i)) c) + (Θb i).bias m ⟨c₀.val, hc⟩) 0 from by
            show (if m < (Θb i).depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin ((Θb i).dim m), (Θb i).weight m ⟨c₀.val, hc⟩ q *
                PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) m (blkW i) q) + (Θb i).bias m ⟨c₀.val, hc⟩) = _
            rw [if_pos hm2]]
        · have hbB : bbia i m r.val = 0 := by
            show (match ndec i r.val with
              | some c' => if h : (c' : ℕ) < (Θb i).dim (m + 1) then (Θb i).bias m ⟨c'.val, h⟩ else 0
              | none => 0) = 0
            rw [hnd]
            exact dif_neg hc
          have hTm : TMv i (m + 1) s r.val = 0 := by
            show (match ndec i r.val with
              | some c' => (if h : (c' : ℕ) < (Θb i).dim (m + 1) then
                  (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) (m + 1) (blkW i)) ⟨c'.val, h⟩ else 0)
              | none => (if h : r.val < N then max (s ⟨r.val, h⟩) 0 else 0)) = 0
            rw [hnd]
            exact dif_neg hc
          rw [hbB, hTm]
          have hz : ∀ q : ℕ, irow i m r.val q = 0 := by
            intro q
            rw [hbrow2 i m r.val q (by rw [hnd]; simp)]
            show (match ndec i r.val, ndec i q with
              | some c₀', some c'' => if h : (c₀' : ℕ) < (Θb i).dim (m + 1) then
                  (if h2 : (c'' : ℕ) < (Θb i).dim m then
                    (Θb i).weight m ⟨c₀'.val, h⟩ ⟨c''.val, h2⟩ else 0) else 0
              | _, _ => 0) = 0
            cases hq : ndec i q with
            | none => simp only [hnd]
            | some c'' => simp only [hnd, dif_neg hc]
          have hs0 : (∑ q : Fin (N + 3), irow i m r.val q.val * TMv i m s q.val) = 0 := by
            rw [show (∑ q : Fin (N + 3), irow i m r.val q.val * TMv i m s q.val)
              = ∑ q : Fin (N + 3), (0 : ℝ) from
              Finset.sum_congr rfl (fun q _ => by rw [hz q.val, zero_mul])]
            simp
          rw [hs0, zero_add, max_self]
    have hY0 : ∀ (q : Fin N), Y 0 q.val = z q := by
      intro q
      have h1 : Y 0 q.val = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 0 X ⟨q.val, by rw [hin]; exact q.isLt⟩ := by
        show (if h : q.val < Θ.dim 0 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 0 X ⟨q.val, h⟩ else 0) = _
        exact dif_pos (by rw [hin]; exact q.isLt)
      rw [h1]
      exact (hX q.val q.isLt).trans (congrArg z (Fin.ext rfl))
    have hstep0 : ∀ (i : ι), 0 < deepth →
        (∀ r c, sch L 0 r c = expRow i r c) → (∀ r, scb L 0 r = bbia i 0 r) →
        ∀ r : Fin (N + 3), Y 1 r = TMv i 1 z r.val := by
      intro i hd0 hR hB r
      have hr3 : r.val < N + 3 := r.isLt
      have hd1 : Θ.dim 1 = N + 3 := hdim_mid 1 (by omega) hd0
      have hlt : r.val < Θ.dim 1 := by rw [hd1]; exact hr3
      have hq0 : ∀ q : Fin (Θ.dim 0), q.val < N := by
        intro q; rw [← hin]; exact q.isLt
      have hXq : ∀ q : Fin (Θ.dim 0), X q = (if h : q.val < N then z ⟨q.val, h⟩ else 0) := by
        intro q
        show z (Fin.cast hin q) = (if h : q.val < N then z ⟨q.val, h⟩ else 0)
        rw [dif_pos (hq0 q),
          show Fin.cast hin q = (⟨q.val, hq0 q⟩ : Fin N) from Fin.ext (hcast_val hin q)]
      have hstep1 : Y 1 r = max ((∑ q : Fin (Θ.dim 0),
          Θ.weight 0 ⟨r.val, hlt⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 0 X q) + Θ.bias 0 ⟨r.val, hlt⟩) 0 := by
        have h1 : Y 1 r = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 1 X ⟨r.val, hlt⟩ := by
          show (if h : r.val < Θ.dim 1 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 1 X ⟨r.val, h⟩ else 0) = _
          exact dif_pos hlt
        rw [h1]
        show (if 0 < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ q : Fin (Θ.dim 0), Θ.weight 0 ⟨r.val, hlt⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 0 X q)
            + Θ.bias 0 ⟨r.val, hlt⟩) = _
        rw [if_pos hd0]
      have hsum : (∑ q : Fin (Θ.dim 0), Θ.weight 0 ⟨r.val, hlt⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 0 X q)
          = ∑ c : Fin N, expRow i r.val c.val * z c := by
        have ha : (∑ q : Fin (Θ.dim 0), Θ.weight 0 ⟨r.val, hlt⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 0 X q)
            = ∑ q : Fin (Θ.dim 0), expRow i r.val q.val *
                (if h : q.val < N then z ⟨q.val, h⟩ else 0) := by
          apply Finset.sum_congr rfl
          intro q _
          have hW : Θ.weight 0 ⟨r.val, hlt⟩ q = expRow i r.val q.val := hR r.val q.val
          rw [hW]
          show expRow i r.val q.val * X q =
            expRow i r.val q.val * (if h : q.val < N then z ⟨q.val, h⟩ else 0)
          rw [hXq q]
        have hb : (∑ q : Fin (Θ.dim 0), expRow i r.val q.val *
              (if h : q.val < N then z ⟨q.val, h⟩ else 0))
            = ∑ c : Fin N, expRow i r.val c.val * (if h : c.val < N then z ⟨c.val, h⟩ else 0) :=
          hcinN (Θ.dim 0) hin (fun c => expRow i r.val c * (if h : c < N then z ⟨c, h⟩ else 0))
        have hc2 : (∑ c : Fin N, expRow i r.val c.val * (if h : c.val < N then z ⟨c.val, h⟩ else 0))
            = ∑ c : Fin N, expRow i r.val c.val * z c := by
          apply Finset.sum_congr rfl
          intro c _
          rw [dif_pos c.isLt]
        rw [ha, hb, hc2]
      have hBias : Θ.bias 0 ⟨r.val, hlt⟩ = bbia i 0 r.val := hB r.val
      rw [hstep1, hsum, hBias]
      cases hnd : ndec i r.val with
      | none =>
        have hrN : r.val < N := by
          have hq2 := hndec_pv i 2
          rw [hp2 i] at hq2
          have hq3 := hndec_pv i 3
          rw [hp3 i] at hq3
          have hq4 := hndec_pv i 4
          rw [hp4 i] at hq4
          rcases Nat.lt_or_ge r.val N with h | h
          · exact h
          · exfalso
            have h2 : r.val = N ∨ r.val = N + 1 ∨ r.val = N + 2 := by omega
            rcases h2 with h2 | h2 | h2
            · rw [h2] at hnd; rw [hq2] at hnd; exact absurd hnd (by simp)
            · rw [h2] at hnd; rw [hq3] at hnd; exact absurd hnd (by simp)
            · rw [h2] at hnd; rw [hq4] at hnd; exact absurd hnd (by simp)
        have hval : (∑ c : Fin N, expRow i r.val c.val * z c) = z ⟨r.val, hrN⟩ := by
          have h1 : (∑ c : Fin N, expRow i r.val c.val * z c)
              = ∑ c : Fin N, (if r.val = (c : ℕ) then (1 : ℝ) else 0) * z c := by
            apply Finset.sum_congr rfl
            intro c _
            show (match ndec i r.val with
              | some c₀ => (if h : (c₀ : ℕ) < (Θb i).dim 1 then
                  (if (c : ℕ) = ((cd i : Fin N) : ℕ) then
                    (Θb i).weight 0 ⟨c₀.val, h⟩ ⟨1, by have := hinb i; omega⟩ else 0) else 0)
              | none => idW r.val c.val) * z c
              = (if r.val = (c : ℕ) then (1 : ℝ) else 0) * z c
            rw [hnd]
          rw [h1, hsingle ⟨r.val, hrN⟩
            (fun c : Fin N => (if r.val = (c : ℕ) then (1 : ℝ) else 0) * z c) (by
              intro c hc'
              have hne : r.val ≠ (c : ℕ) := fun hh => hc' (Fin.ext hh.symm)
              show (if r.val = (c : ℕ) then (1 : ℝ) else 0) * z c = 0
              rw [if_neg hne, zero_mul]), if_pos rfl, one_mul]
        have hb0 : bbia i 0 r.val = 0 := by
          show (match ndec i r.val with
            | some c₀ => if h : (c₀ : ℕ) < (Θb i).dim 1 then (Θb i).bias 0 ⟨c₀.val, h⟩ else 0
            | none => 0) = 0
          rw [hnd]
        rw [hval, hTMvN i 1 z r.val hnd hrN, hb0, add_zero]
      | some c₀ =>
        by_cases hc : (c₀ : ℕ) < (Θb i).dim 1
        · have hpv : posv i c₀ = r.val := hndec_sound i r.val c₀ hnd
          have hTm2 : TMv i 1 z r.val = (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) 1 (blkW i)) ⟨c₀.val, hc⟩ := by
            rw [← hpv]
            exact hTMvP i 1 z c₀ hc
          have hbB : bbia i 0 r.val = (Θb i).bias 0 ⟨c₀.val, hc⟩ := by
            show (match ndec i r.val with
              | some c' => if h : (c' : ℕ) < (Θb i).dim 1 then (Θb i).bias 0 ⟨c'.val, h⟩ else 0
              | none => 0) = (Θb i).bias 0 ⟨c₀.val, hc⟩
            rw [hnd]
            exact dif_pos hc
          have hval : (∑ c : Fin N, expRow i r.val c.val * z c)
              = (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ * z (cd i) := by
            have h1 : (∑ c : Fin N, expRow i r.val c.val * z c)
                = ∑ c : Fin N, (if (c : ℕ) = ((cd i : Fin N) : ℕ) then
                    (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ else 0) * z c := by
              apply Finset.sum_congr rfl
              intro c _
              show (match ndec i r.val with
                | some c' => (if h : (c' : ℕ) < (Θb i).dim 1 then
                    (if (c : ℕ) = ((cd i : Fin N) : ℕ) then
                      (Θb i).weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i; omega⟩ else 0) else 0)
                | none => idW r.val c.val) * z c = _
              simp only [hnd, dif_pos hc]
            rw [h1, hsingle ⟨(cd i).val, (cd i).isLt⟩ (fun c : Fin N =>
                (if (c : ℕ) = ((cd i : Fin N) : ℕ) then
                  (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ else 0) * z c) (by
                intro c hc'
                have hne : (c : ℕ) ≠ ((cd i : Fin N) : ℕ) := fun hh => hc' (Fin.ext hh)
                show (if (c : ℕ) = ((cd i : Fin N) : ℕ) then
                  (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ else 0) * z c = 0
                rw [if_neg hne, zero_mul]), if_pos rfl]
          have heval : (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) 1 (blkW i)) ⟨c₀.val, hc⟩ =
              max ((Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ * z (cd i)
                + (Θb i).bias 0 ⟨c₀.val, hc⟩) 0 := by
            show (if 0 < (Θb i).depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin ((Θb i).dim 0), (Θb i).weight 0 ⟨c₀.val, hc⟩ q * blkW i q)
                + (Θb i).bias 0 ⟨c₀.val, hc⟩) = _
            rw [if_pos (hdepth i)]
            have hb1 : blkW i (⟨1, by have := hinb i; omega⟩ : Fin ((Θb i).dim 0)) = z (cd i) := rfl
            have hsum2 : (∑ q : Fin ((Θb i).dim 0), (Θb i).weight 0 ⟨c₀.val, hc⟩ q * blkW i q)
                = (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ * z (cd i) :=
              calc (∑ q : Fin ((Θb i).dim 0), (Θb i).weight 0 ⟨c₀.val, hc⟩ q * blkW i q)
                  = (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ *
                      blkW i ⟨1, by have := hinb i; omega⟩ :=
                    hsingle (⟨1, by have := hinb i; omega⟩ : Fin ((Θb i).dim 0))
                      (fun q => (Θb i).weight 0 ⟨c₀.val, hc⟩ q * blkW i q) (by
                        intro q hq
                        have hq2 : (q : ℕ) = 0 := by
                          have hlt : (q : ℕ) < 2 := by rw [← hinb i]; exact q.isLt
                          have hne : (q : ℕ) ≠ 1 := fun hh => hq (Fin.ext hh)
                          omega
                        show (Θb i).weight 0 ⟨c₀.val, hc⟩ q * blkW i q = 0
                        rw [show blkW i q = 0 from by
                          show (if (q : ℕ) = 0 then 0 else z (cd i)) = 0
                          rw [if_pos hq2]]
                        rw [mul_zero])
                _ = (Θb i).weight 0 ⟨c₀.val, hc⟩ ⟨1, by have := hinb i; omega⟩ * z (cd i) := by
                    rw [hb1]
            rw [hsum2]
          rw [hTm2, heval, hval, hbB]
        · have hTm2 : TMv i 1 z r.val = 0 := by
            show (match ndec i r.val with
              | some c' => (if h : (c' : ℕ) < (Θb i).dim 1 then
                  (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) 1 (blkW i)) ⟨c'.val, h⟩ else 0)
              | none => (if h : r.val < N then max (z ⟨r.val, h⟩) 0 else 0)) = 0
            rw [hnd]
            exact dif_neg hc
          have hbB : bbia i 0 r.val = 0 := by
            show (match ndec i r.val with
              | some c' => if h : (c' : ℕ) < (Θb i).dim 1 then (Θb i).bias 0 ⟨c'.val, h⟩ else 0
              | none => 0) = 0
            rw [hnd]
            exact dif_neg hc
          have hval : (∑ c : Fin N, expRow i r.val c.val * z c) = 0 := by
            have h1 : (∑ c : Fin N, expRow i r.val c.val * z c)
                = ∑ c : Fin N, (0 : ℝ) := by
              apply Finset.sum_congr rfl
              intro c _
              show (match ndec i r.val with
                | some c' => (if h : (c' : ℕ) < (Θb i).dim 1 then
                    (if (c : ℕ) = ((cd i : Fin N) : ℕ) then
                      (Θb i).weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i; omega⟩ else 0) else 0)
                | none => idW r.val c.val) * z c = 0
              rw [hnd]
              simp only [dif_neg hc, zero_mul]
            rw [h1]
            simp
          rw [hTm2, hval, hbB, add_zero, max_self]
    have hblkW0 : ∀ (i : ι), blkW i (⟨0, by have := hinb i; omega⟩ : Fin ((Θb i).dim 0)) = 0 :=
      fun i => rfl
    have hblkW1 : ∀ (i : ι), blkW i (⟨1, by have := hinb i; omega⟩ : Fin ((Θb i).dim 0)) = z (cd i) :=
      fun i => rfl
    have hnextC0 : ∀ (s : Fin N → ℝ) (i : ι), nextC s i (a i 0) = blkOut i 0 := by
      intro s i
      show (if a i 0 = a i 0 then blkOut i 0
        else if a i 0 = a i 1 then blkOut i 1 else max (s (a i 0)) 0) = blkOut i 0
      rw [if_pos rfl]
    have hnextC1 : ∀ (s : Fin N → ℝ) (i : ι), nextC s i (a i 1) = blkOut i 1 := by
      intro s i
      show (if a i 1 = a i 0 then blkOut i 0
        else if a i 1 = a i 1 then blkOut i 1 else max (s (a i 1)) 0) = blkOut i 1
      rw [if_neg (fun hh => ha i hh.symm), if_pos rfl]
    have hnextCns : ∀ (s : Fin N → ℝ) (i : ι) (q : Fin N), (∀ γ : Fin 2, q ≠ a i γ) →
        nextC s i q = max (s q) 0 := by
      intro s i q hq
      show (if q = a i 0 then blkOut i 0
        else if q = a i 1 then blkOut i 1 else max (s q) 0) = max (s q) 0
      rw [if_neg (hq 0), if_neg (hq 1)]
    have hnextCnn : ∀ (s : Fin N → ℝ) (i : ι) (q : Fin N), 0 ≤ nextC s i q := by
      intro s i q
      show 0 ≤ (if q = a i 0 then blkOut i 0
        else if q = a i 1 then blkOut i 1 else max (s q) 0)
      split_ifs with h1 h2
      · exact hbn i 0
      · exact hbn i 1
      · exact le_max_right (s q) 0
    have hINVprop : ∀ (s : Fin N → ℝ) (i : ι),
        (∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) → max (s q) 0 = z q) →
        ∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) → max (nextC s i q) 0 = z q := by
      intro s i hs q hq
      rw [hnextCns s i q (fun γ => hq i γ), max_assoc, max_self]
      exact hs q hq
    have hYfin : ∀ (r : ℕ) (hr : r < N),
        Y (deepth + 1) r = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (deepth + 1) X ⟨r, by rw [hout]; exact hr⟩ := by
      intro r hr
      show (if h : r < Θ.dim (deepth + 1) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (deepth + 1) X ⟨r, h⟩ else 0) = _
      rw [dif_pos (by rw [hout]; exact hr)]
    have hfin1 : ∀ (q : Fin N), Θ.eval X (Fin.cast hout.symm q) = Y (deepth + 1) q.val := by
      intro q
      show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (Θ.depth + 1) X (Fin.cast hout.symm q) = Y (deepth + 1) q.val
      have he : (Fin.cast hout.symm q : Fin (Θ.dim (Θ.depth + 1))) =
          ⟨q.val, by rw [hout]; exact q.isLt⟩ := Fin.ext (by rw [hcast_val])
      rw [he, ← hYfin q.val q.isLt]
    have hblkOutEv : ∀ (i : ι) (c : Fin 5), (hc : (c : ℕ) < (Θb i).dim ((Θb i).depth + 1)) →
        blkOut i ⟨c.val, by have h1 := houtb i; have h2 := c.isLt; omega⟩ =
          (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) ((Θb i).depth + 1) (blkW i)) ⟨c.val, hc⟩ := by
      intro i c hc
      show (Θb i).eval (blkW i)
        (Fin.cast (houtb i).symm
          ⟨c.val, by have h1 := houtb i; have h2 := c.isLt; omega⟩) = _
      have he : (Fin.cast (houtb i).symm
            ⟨c.val, by have h1 := houtb i; have h2 := c.isLt; omega⟩ :
          Fin ((Θb i).dim ((Θb i).depth + 1))) = ⟨c.val, hc⟩ := Fin.ext (by rw [hcast_val])
      rw [he]
      rfl
    have hreadout : ∀ (i : ι) (s : Fin N → ℝ) (c : Fin 5),
        (hc : (c : ℕ) < (Θb i).dim ((Θb i).depth + 1)) →
        (∑ q : Fin (N + 3), brow i (Θb i).depth (posv i c) q.val * TMv i (Θb i).depth s q.val)
          + bbia i (Θb i).depth (posv i c)
        = (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) ((Θb i).depth + 1) (blkW i)) ⟨c.val, hc⟩ := by
      intro i s c hc
      have hmle : (Θb i).depth ≤ (Θb i).depth + 1 := by omega
      have hs : (∑ q : Fin (N + 3), brow i (Θb i).depth (posv i c) q.val *
            TMv i (Θb i).depth s q.val)
          = ∑ c' : Fin 5, (if h : (c' : ℕ) < (Θb i).dim (Θb i).depth then
              (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ ⟨c'.val, h⟩ *
                (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) (Θb i).depth (blkW i)) ⟨c'.val, h⟩ else 0) := by
        rw [himage (pve i) (fun q => brow i (Θb i).depth (posv i c) q * TMv i (Θb i).depth s q)
          (by
            intro q hq
            cases hq5 : ndec i q.val with
            | none =>
              show brow i (Θb i).depth (posv i c) q.val * TMv i (Θb i).depth s q.val = 0
              rw [hbrow0 i (Θb i).depth (posv i c) q.val hq5, zero_mul]
            | some c' =>
              exact absurd (Fin.ext (by simpa using hndec_sound i q.val c' hq5)) (hq c'))]
        apply Finset.sum_congr rfl
        intro c' _
        have hpv : ((pve i c' : Fin (N + 3)) : ℕ) = posv i c' := rfl
        rw [hpv]
        show (match ndec i (posv i c), ndec i (posv i c') with
          | some c₀', some c'' => if h : (c₀' : ℕ) < (Θb i).dim ((Θb i).depth + 1) then
              (if h2 : (c'' : ℕ) < (Θb i).dim (Θb i).depth then
                (Θb i).weight (Θb i).depth ⟨c₀'.val, h⟩ ⟨c''.val, h2⟩ else 0) else 0
          | _, _ => 0) * (match ndec i (posv i c') with
          | some c'' => (if h : (c'' : ℕ) < (Θb i).dim (Θb i).depth then
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) (Θb i).depth (blkW i)) ⟨c''.val, h⟩ else 0)
          | none => (if h : posv i c' < N then max (s ⟨posv i c', h⟩) 0 else 0)) =
          (if h : (c' : ℕ) < (Θb i).dim (Θb i).depth then
            (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ ⟨c'.val, h⟩ *
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) (Θb i).depth (blkW i)) ⟨c'.val, h⟩ else 0)
        rw [hndec_pv i c, hndec_pv i c']
        by_cases h2 : (c' : ℕ) < (Θb i).dim (Θb i).depth
        · simp only [dif_pos hc, dif_pos h2]
        · simp only [dif_pos hc, dif_neg h2, zero_mul]
      have hs2 : (∑ c' : Fin 5, (if h : (c' : ℕ) < (Θb i).dim (Θb i).depth then
            (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ ⟨c'.val, h⟩ *
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) (Θb i).depth (blkW i)) ⟨c'.val, h⟩ else 0))
          = ∑ c' : Fin ((Θb i).dim (Θb i).depth),
              (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ c' *
                (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) (Θb i).depth (blkW i)) c' := by
        rw [himage (⟨fun c' => ⟨c'.val, by have hw := hwidth i (Θb i).depth hmle; omega⟩,
            fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy)⟩ :
              Fin ((Θb i).dim (Θb i).depth) ↪ Fin 5)
          (fun c' => if h : (c' : ℕ) < (Θb i).dim (Θb i).depth then
            (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ ⟨c'.val, h⟩ *
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) (Θb i).depth (blkW i)) ⟨c'.val, h⟩ else 0) ?_]
        · apply Finset.sum_congr rfl
          intro c' _
          have hlt : (↑((⟨fun c' => ⟨c'.val, by have hw := hwidth i (Θb i).depth hmle; omega⟩,
              fun x y hxy => Fin.ext (by simpa using congrArg Fin.val hxy)⟩ :
                Fin ((Θb i).dim (Θb i).depth) ↪ Fin 5) c')) < (Θb i).dim (Θb i).depth := c'.isLt
          rw [dif_pos hlt]
          simp
        · intro c' hc'
          have hnc : ¬((c' : ℕ) < (Θb i).dim (Θb i).depth) := by
            intro h
            exact hc' ⟨c'.val, h⟩ (Fin.ext rfl)
          simp only [dif_neg hnc]
      have hbB : bbia i (Θb i).depth (posv i c) =
          (Θb i).bias (Θb i).depth ⟨c.val, hc⟩ := by
        show (match ndec i (posv i c) with
          | some c' => if h : (c' : ℕ) < (Θb i).dim ((Θb i).depth + 1) then
              (Θb i).bias (Θb i).depth ⟨c'.val, h⟩ else 0
          | none => 0) = (Θb i).bias (Θb i).depth ⟨c.val, hc⟩
        rw [hndec_pv i c]
        exact dif_pos hc
      have hnev : (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) ((Θb i).depth + 1) (blkW i)) ⟨c.val, hc⟩ =
          (∑ c' : Fin ((Θb i).dim (Θb i).depth),
              (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ c' *
                (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) (Θb i).depth (blkW i)) c')
            + (Θb i).bias (Θb i).depth ⟨c.val, hc⟩ := by
        show (if (Θb i).depth < (Θb i).depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ c' : Fin ((Θb i).dim (Θb i).depth),
              (Θb i).weight (Θb i).depth ⟨c.val, hc⟩ c' *
                (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i) (Θb i).depth (blkW i)) c')
            + (Θb i).bias (Θb i).depth ⟨c.val, hc⟩) = _
        rw [if_neg (by omega)]
      rw [hs, hs2, hbB, hnev]
    have hfinRow_none : ∀ (i : ι) (q c : ℕ), ndec i q = none → finRow i q c = idW q c := by
      intro i q c hq
      show (if ndec i q = some 0 then brow i (Θb i).depth q c
        else if ndec i q = some 1 then brow i (Θb i).depth q c else idW q c) = idW q c
      split_ifs with h1 h2 <;>
        (first | rfl | exact absurd (h1.symm.trans hq) (by simp) | exact absurd (h2.symm.trans hq) (by simp))
    have hfinBias_none : ∀ (i : ι) (q : ℕ), ndec i q = none → finBias i q = 0 := by
      intro i q hq
      show (if ndec i q = some 0 then bbia i (Θb i).depth q
        else if ndec i q = some 1 then bbia i (Θb i).depth q else 0) = 0
      split_ifs with h1 h2 <;>
        (first | rfl | exact absurd (h1.symm.trans hq) (by simp) | exact absurd (h2.symm.trans hq) (by simp))
    have hfinRow_01 : ∀ (i : ι) (q c : ℕ), (ndec i q = some 0 ∨ ndec i q = some 1) →
        finRow i q c = brow i (Θb i).depth q c := by
      intro i q c hq
      show (if ndec i q = some 0 then brow i (Θb i).depth q c
        else if ndec i q = some 1 then brow i (Θb i).depth q c else idW q c) =
        brow i (Θb i).depth q c
      rcases hq with hq | hq
      · split_ifs with h1 h2 <;> (first | rfl | exact absurd hq h1 | exact absurd hq h2)
      · split_ifs with h1 h2 <;> (first | rfl | exact absurd hq h2 | exact absurd hq h1)
    have hfinBias_01 : ∀ (i : ι) (q : ℕ), (ndec i q = some 0 ∨ ndec i q = some 1) →
        finBias i q = bbia i (Θb i).depth q := by
      intro i q hq
      show (if ndec i q = some 0 then bbia i (Θb i).depth q
        else if ndec i q = some 1 then bbia i (Θb i).depth q else 0) =
        bbia i (Θb i).depth q
      rcases hq with hq | hq
      · split_ifs with h1 h2 <;> (first | rfl | exact absurd hq h1 | exact absurd hq h2)
      · split_ifs with h1 h2 <;> (first | rfl | exact absurd hq h2 | exact absurd hq h1)
    have htrow_rd : ∀ (i i' : ι) (q c : ℕ), (ndec i q = some 0 ∨ ndec i q = some 1) →
        trow i i' q c = brow i (Θb i).depth q c := by
      intro i i' q c hq
      show (if ndec i q = some 0 then brow i (Θb i).depth q c
        else if ndec i q = some 1 then brow i (Θb i).depth q c
        else if ndec i' q = none then idW q c else expRow i' q c) = brow i (Θb i).depth q c
      rcases hq with hq | hq
      · split_ifs with h1 h2 h3 <;> (first | rfl | exact absurd hq h1 | exact absurd hq h2)
      · split_ifs with h1 h2 h3 <;> (first | rfl | exact absurd hq h2 | exact absurd hq h1)
    have htbia_rd : ∀ (i i' : ι) (q : ℕ), (ndec i q = some 0 ∨ ndec i q = some 1) →
        tbia i i' q = bbia i (Θb i).depth q := by
      intro i i' q hq
      show (if ndec i q = some 0 then bbia i (Θb i).depth q
        else if ndec i q = some 1 then bbia i (Θb i).depth q else bbia i' 0 q) =
        bbia i (Θb i).depth q
      rcases hq with hq | hq
      · split_ifs with h1 h2 <;> (first | rfl | exact absurd hq h1 | exact absurd hq h2)
      · split_ifs with h1 h2 <;> (first | rfl | exact absurd hq h2 | exact absurd hq h1)
    have htrow_c : ∀ (i i' : ι) (q c : ℕ), ndec i q ≠ some 0 → ndec i q ≠ some 1 →
        ndec i' q = none → trow i i' q c = idW q c := by
      intro i i' q c h0 h1 h2
      show (if ndec i q = some 0 then brow i (Θb i).depth q c
        else if ndec i q = some 1 then brow i (Θb i).depth q c
        else if ndec i' q = none then idW q c else expRow i' q c) = idW q c
      rw [if_neg h0, if_neg h1, if_pos h2]
    have htrow_e : ∀ (i i' : ι) (q c : ℕ), ndec i q ≠ some 0 → ndec i q ≠ some 1 →
        ndec i' q ≠ none → trow i i' q c = expRow i' q c := by
      intro i i' q c h0 h1 h2
      show (if ndec i q = some 0 then brow i (Θb i).depth q c
        else if ndec i q = some 1 then brow i (Θb i).depth q c
        else if ndec i' q = none then idW q c else expRow i' q c) = expRow i' q c
      rw [if_neg h0, if_neg h1, if_neg h2]
    have htbia_e : ∀ (i i' : ι) (q : ℕ), ndec i q ≠ some 0 → ndec i q ≠ some 1 →
        tbia i i' q = bbia i' 0 q := by
      intro i i' q h0 h1
      show (if ndec i q = some 0 then bbia i (Θb i).depth q
        else if ndec i q = some 1 then bbia i (Θb i).depth q else bbia i' 0 q) = bbia i' 0 q
      rw [if_neg h0, if_neg h1]
    have hposv0 : ∀ (i : ι), posv i 0 = ((a i 0 : Fin N) : ℕ) := by
      intro i
      simp [posv]
    have hposv1 : ∀ (i : ι), posv i 1 = ((a i 1 : Fin N) : ℕ) := by
      intro i
      simp [posv]
    have hposvγ : ∀ (i : ι) (γ : Fin 2), posv i ⟨(γ : ℕ), by omega⟩ = ((a i γ : Fin N) : ℕ) := by
      intro i γ
      fin_cases γ <;> simp [posv]
    have hstepF : ∀ (i : ι) (s : Fin N → ℝ),
        (0 < deepth) →
        (∀ r c, sch L deepth r c = finRow i r c) →
        (∀ r, scb L deepth r = finBias i r) →
        (∀ r : Fin (N + 3), Y deepth r = TMv i (D i) s r) →
        ∀ r : Fin (N + 3),
          Y (deepth + 1) r = (if h : r.val < N then max (nextC s i ⟨r.val, h⟩) 0 else 0) := by
      intro i s hd0 hR hB hT r
      have hdd : Θ.dim deepth = N + 3 := hdim_mid deepth (by omega) le_rfl
      by_cases hN : r.val < N
      · rw [dif_pos hN]
        have hlt : r.val < Θ.dim (deepth + 1) := by rw [hout]; exact hN
        rw [hYfin r.val hN]
        have hnr : ¬ (deepth < Θ.depth) := by
          show ¬ (deepth < deepth)
          omega
        have hval : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (deepth + 1) X ⟨r.val, hlt⟩ =
            (∑ q : Fin (Θ.dim deepth), Θ.weight deepth ⟨r.val, hlt⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ deepth X q)
              + Θ.bias deepth ⟨r.val, hlt⟩ := by
          show (if deepth < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin (Θ.dim deepth), Θ.weight deepth ⟨r.val, hlt⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ deepth X q)
              + Θ.bias deepth ⟨r.val, hlt⟩) = _
          rw [if_neg hnr]
        rw [hval]
        have hE : ∀ q : Fin (Θ.dim deepth), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ deepth X q = TMv i (D i) s q.val := by
          intro q
          have hq : Y deepth q.val = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ deepth X q := by
            show (if h : q.val < Θ.dim deepth then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ deepth X ⟨q.val, h⟩ else 0) = _
            rw [dif_pos q.isLt]
          have hq3 : q.val < N + 3 := lt_of_lt_of_le q.isLt (le_of_eq hdd)
          rw [← hq]
          exact hT ⟨q.val, hq3⟩
        have hbB : Θ.bias deepth ⟨r.val, hlt⟩ = finBias i r.val := hB r.val
        have hW : ∀ q : Fin (Θ.dim deepth),
            Θ.weight deepth ⟨r.val, hlt⟩ q = finRow i r.val q.val := by
          intro q
          exact hR r.val q.val
        have hfin : (∑ q : Fin (Θ.dim deepth),
              Θ.weight deepth ⟨r.val, hlt⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ deepth X q)
            = ∑ q : Fin (N + 3), finRow i r.val q.val * TMv i (D i) s q.val := by
          rw [Finset.sum_congr rfl (fun q (_ : q ∈ Finset.univ) => by rw [hW q, hE q])]
          exact hcin (Θ.dim deepth) hdd (fun c => finRow i r.val c * TMv i (D i) s c)
        rw [hfin, hbB]
        cases hnd : ndec i r.val with
        | none =>
          have hR1 : ∀ q, finRow i r.val q = idW r.val q := fun q => hfinRow_none i r.val q hnd
          have hB1 : finBias i r.val = 0 := hfinBias_none i r.val hnd
          have hsl : (∑ q : Fin (N + 3), finRow i r.val q.val * TMv i (D i) s q.val)
              = TMv i (D i) s r.val := by
            have h1 : (∑ q : Fin (N + 3), finRow i r.val q.val * TMv i (D i) s q.val)
                = ∑ q : Fin (N + 3),
                    (if r.val = (q : ℕ) then (1 : ℝ) else 0) * TMv i (D i) s q.val := by
              apply Finset.sum_congr rfl
              intro q _
              rw [hR1 q.val]
            rw [h1, hsingle r (fun q' : Fin (N + 3) =>
                (if r.val = (q' : ℕ) then (1 : ℝ) else 0) * TMv i (D i) s q') (by
              intro q' hq'
              have hne : r.val ≠ (q' : ℕ) := fun hh => hq' (Fin.ext hh.symm)
              show (if r.val = (q' : ℕ) then (1 : ℝ) else 0) * TMv i (D i) s q'.val = 0
              rw [if_neg hne, zero_mul]), if_pos rfl, one_mul]
          rw [hsl, hB1, add_zero]
          have hne : ∀ γ : Fin 2, (⟨r.val, hN⟩ : Fin N) ≠ a i γ := by
            intro γ hγ
            have h1 : r.val = ((a i γ : Fin N) : ℕ) := congrArg (fun t : Fin N => (t : ℕ)) hγ
            have hpv : posv i ⟨(γ : ℕ), by omega⟩ = r.val := by
              rw [hposvγ i γ, ← h1]
            have h2 := hndec_pv i ⟨(γ : ℕ), by omega⟩
            rw [hpv, hnd] at h2
            exact absurd h2 (by simp)
          rw [hnextCns s i ⟨r.val, hN⟩ hne, hTMvN i (D i) s r.val hnd hN,
            max_assoc, max_self]
        | some c₀ =>
          have hpv : posv i c₀ = r.val := hndec_sound i r.val c₀ hnd
          have hc01 : c₀ = 0 ∨ c₀ = 1 := by
            have h5 : (c₀ : ℕ) < 5 := c₀.isLt
            rcases Nat.lt_or_ge (c₀ : ℕ) 2 with h2 | h2
            · have h3 : (c₀ : ℕ) = 0 ∨ (c₀ : ℕ) = 1 := by omega
              rcases h3 with h3 | h3
              · exact Or.inl (Fin.ext h3)
              · exact Or.inr (Fin.ext (by omega))
            · exfalso
              have h3 : (c₀ : ℕ) = 2 ∨ (c₀ : ℕ) = 3 ∨ (c₀ : ℕ) = 4 := by omega
              rcases h3 with h3 | h3 | h3
              · have hp : posv i c₀ = N := by
                  show (if (c₀ : ℕ) = 0 then ((a i 0 : Fin N) : ℕ)
                    else if (c₀ : ℕ) = 1 then ((a i 1 : Fin N) : ℕ)
                    else if (c₀ : ℕ) = 2 then N
                    else if (c₀ : ℕ) = 3 then N + 1 else N + 2) = N
                  rw [if_neg (by omega), if_neg (by omega), if_pos h3]
                omega
              · have hp : posv i c₀ = N + 1 := by
                  show (if (c₀ : ℕ) = 0 then ((a i 0 : Fin N) : ℕ)
                    else if (c₀ : ℕ) = 1 then ((a i 1 : Fin N) : ℕ)
                    else if (c₀ : ℕ) = 2 then N
                    else if (c₀ : ℕ) = 3 then N + 1 else N + 2) = N + 1
                  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h3]
                omega
              · have hp : posv i c₀ = N + 2 := by
                  show (if (c₀ : ℕ) = 0 then ((a i 0 : Fin N) : ℕ)
                    else if (c₀ : ℕ) = 1 then ((a i 1 : Fin N) : ℕ)
                    else if (c₀ : ℕ) = 2 then N
                    else if (c₀ : ℕ) = 3 then N + 1 else N + 2) = N + 2
                  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                omega
          rcases hc01 with hc0 | hc0
          · subst hc0
            have hR1 : ∀ q, finRow i r.val q = brow i (Θb i).depth r.val q :=
              fun q => hfinRow_01 i r.val q (Or.inl hnd)
            have hB1 : finBias i r.val = bbia i (Θb i).depth r.val :=
              hfinBias_01 i r.val (Or.inl hnd)
            rw [hB1]
            have hsum : (∑ q : Fin (N + 3), finRow i r.val q.val * TMv i (D i) s q.val)
                = ∑ q : Fin (N + 3),
                    brow i (Θb i).depth (posv i 0) q.val * TMv i (D i) s q.val := by
              apply Finset.sum_congr rfl
              intro q _
              rw [hR1 q.val, ← hpv]
            rw [hsum]
            have hc5 : ((0 : Fin 5) : ℕ) < (Θb i).dim ((Θb i).depth + 1) := by
              rw [houtb i]
              simp
            have hr8 : (∑ q : Fin (N + 3),
                  brow i (Θb i).depth (posv i 0) q.val * TMv i (D i) s q.val)
                + bbia i (Θb i).depth r.val
                = (Θb i).evalAux ((Θb i).depth + 1) (blkW i) ⟨(0 : Fin 5).val, hc5⟩ := by
              have hbias : bbia i (Θb i).depth r.val = bbia i (Θb i).depth (posv i 0) := by
                rw [← hpv]
              rw [hbias]
              exact hreadout i s 0 hc5
            rw [hr8]
            rw [← hblkOutEv i 0 hc5]
            have hr : (⟨r.val, hN⟩ : Fin N) = a i 0 := by
              apply Fin.ext
              rw [hposv0 i] at hpv
              exact hpv.symm
            rw [hr, hnextC0]
            exact (le_antisymm (max_le le_rfl (hbn i 0)) (le_max_left _ 0)).symm
          · subst hc0
            have hR1 : ∀ q, finRow i r.val q = brow i (Θb i).depth r.val q :=
              fun q => hfinRow_01 i r.val q (Or.inr hnd)
            have hB1 : finBias i r.val = bbia i (Θb i).depth r.val :=
              hfinBias_01 i r.val (Or.inr hnd)
            rw [hB1]
            have hsum : (∑ q : Fin (N + 3), finRow i r.val q.val * TMv i (D i) s q.val)
                = ∑ q : Fin (N + 3),
                    brow i (Θb i).depth (posv i 1) q.val * TMv i (D i) s q.val := by
              apply Finset.sum_congr rfl
              intro q _
              rw [hR1 q.val, ← hpv]
            rw [hsum]
            have hc5 : ((1 : Fin 5) : ℕ) < (Θb i).dim ((Θb i).depth + 1) := by
              rw [houtb i]
              simp
            have hr8 : (∑ q : Fin (N + 3),
                  brow i (Θb i).depth (posv i 1) q.val * TMv i (D i) s q.val)
                + bbia i (Θb i).depth r.val
                = (Θb i).evalAux ((Θb i).depth + 1) (blkW i) ⟨(1 : Fin 5).val, hc5⟩ := by
              have hbias : bbia i (Θb i).depth r.val = bbia i (Θb i).depth (posv i 1) := by
                rw [← hpv]
              rw [hbias]
              exact hreadout i s 1 hc5
            rw [hr8]
            rw [← hblkOutEv i 1 hc5]
            have hr : (⟨r.val, hN⟩ : Fin N) = a i 1 := by
              apply Fin.ext
              rw [hposv1 i] at hpv
              exact hpv.symm
            rw [hr, hnextC1]
            exact (le_antisymm (max_le le_rfl (hbn i 1)) (le_max_left _ 0)).symm
      · rw [dif_neg hN]
        show (if h : r.val < Θ.dim (deepth + 1) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ (deepth + 1) X ⟨r.val, h⟩ else 0) = 0
        rw [dif_neg (show ¬ (r.val < Θ.dim (deepth + 1)) by rw [hout]; exact hN)]
    have hcdnone : ∀ (i j : ι), ndec i (cd j).val = none := by
      intro i j
      by_cases h : ∃ c : Fin 5, posv i c = (cd j).val
      · exfalso
        obtain ⟨c, hc⟩ := h
        have hcv : ((cd j : Fin N) : ℕ) < N := (cd j).isLt
        fin_cases c
        · simp [posv] at hc
          exact hcd j i 0 (Fin.ext hc).symm
        · simp [posv] at hc
          exact hcd j i 1 (Fin.ext hc).symm
        · simp [posv] at hc; omega
        · simp [posv] at hc; omega
        · simp [posv] at hc; omega
      · show (if h : ∃ c : Fin 5, posv i c = (cd j).val then some (Classical.choose h) else none) = none
        rw [dif_neg h]
    have hdisjnone : ∀ (i j : ι), i ≠ j → ∀ γ : Fin 2, ndec j (a i γ).val = none := by
      intro i j hne γ
      by_cases h : ∃ c : Fin 5, posv j c = (a i γ).val
      · exfalso
        obtain ⟨c, hc⟩ := h
        have hlv : ((a i γ : Fin N) : ℕ) < N := (a i γ).isLt
        fin_cases c
        · simp [posv] at hc
          exact hdisj i j hne γ 0 (Fin.ext hc).symm
        · simp [posv] at hc
          exact hdisj i j hne γ 1 (Fin.ext hc).symm
        · simp [posv] at hc; omega
        · simp [posv] at hc; omega
        · simp [posv] at hc; omega
      · show (if h : ∃ c : Fin 5, posv j c = (a i γ).val then some (Classical.choose h) else none) = none
        rw [dif_neg h]
  
    have hstepR : ∀ (i i' : ι) (s : Fin N → ℝ) (k : ℕ),
        (i ≠ i') → (1 ≤ k) → (k < deepth) →
        (∀ r c, sch L k r c = trow i i' r c) →
        (∀ r, scb L k r = tbia i i' r) →
        (∀ r : Fin (N + 3), Y k r = TMv i (D i) s r) →
        (∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) → max (s q) 0 = z q) →
        ∀ r : Fin (N + 3), Y (k + 1) r = TMv i' 1 (nextC s i) r.val := by
      intro i i' s k hne hk1 hk2 hR hB hY hs
      have hposv_ge2 : ∀ (j j' : ι) (c : Fin 5), 2 ≤ (c : ℕ) → posv j c = posv j' c := by
        intro j j' c hc
        show (if (c : ℕ) = 0 then ((a j 0 : Fin N) : ℕ)
            else if (c : ℕ) = 1 then ((a j 1 : Fin N) : ℕ)
            else if (c : ℕ) = 2 then N else if (c : ℕ) = 3 then N + 1 else N + 2)
          = (if (c : ℕ) = 0 then ((a j' 0 : Fin N) : ℕ)
            else if (c : ℕ) = 1 then ((a j' 1 : Fin N) : ℕ)
            else if (c : ℕ) = 2 then N else if (c : ℕ) = 3 then N + 1 else N + 2)
        rw [if_neg (show ¬((c : ℕ) = 0) by omega), if_neg (show ¬((c : ℕ) = 1) by omega),
          if_neg (show ¬((c : ℕ) = 0) by omega), if_neg (show ¬((c : ℕ) = 1) by omega)]
  
      refine hlayer k (trow i i') (tbia i i') (TMv i (D i) s) (TMv i' 1 (nextC s i))
        hk1 hk2 hR hB hY ?_
      intro r
      by_cases hAr : ndec i r.val = some 0 ∨ ndec i r.val = some 1
      · obtain ⟨c, hcnd, hc01⟩ : ∃ c : Fin 5, ndec i r.val = some c ∧ (c = 0 ∨ c = 1) := by
          rcases hAr with h | h
          · exact ⟨0, h, Or.inl rfl⟩
          · exact ⟨1, h, Or.inr rfl⟩
        have hpv : posv i c = r.val := hndec_sound i r.val c hcnd
        have hrN : r.val < N := by
          rcases hc01 with rfl | rfl
          · have h2 := (a i 0).isLt
            have h3 : posv i 0 = r.val := hpv
            rw [hposv0 i] at h3
            omega
          · have h2 := (a i 1).isLt
            have h3 : posv i 1 = r.val := hpv
            rw [hposv1 i] at h3
            omega
        have hnd' : ndec i' r.val = none := by
          rcases hc01 with rfl | rfl
          · have hv : r.val = ((a i 0 : Fin N) : ℕ) := hpv.symm.trans (hposv0 i)
            rw [hv]
            exact hdisjnone i i' hne 0
          · have hv : r.val = ((a i 1 : Fin N) : ℕ) := hpv.symm.trans (hposv1 i)
            rw [hv]
            exact hdisjnone i i' hne 1
        rw [hTMvN i' 1 (nextC s i) r.val hnd' hrN, htbia_rd i i' r.val hAr]
        have hsum : (∑ q : Fin (N + 3), trow i i' r.val q.val * TMv i (D i) s q.val)
            = ∑ q : Fin (N + 3), brow i (Θb i).depth (posv i c) q.val * TMv i (D i) s q.val := by
          apply Finset.sum_congr rfl
          intro q _
          rw [htrow_rd i i' r.val q.val hAr, ← hpv]
        rw [hsum]
        have hcw : (c : ℕ) < (Θb i).dim ((Θb i).depth + 1) := by
          have h1 := houtb i
          have h2 : (c : ℕ) < 2 := by
            rcases hc01 with rfl | rfl <;> simp
          omega
        have hr8 : (∑ q : Fin (N + 3),
              brow i (Θb i).depth (posv i c) q.val * TMv i (D i) s q.val)
            + bbia i (Θb i).depth r.val
            = (Θb i).evalAux ((Θb i).depth + 1) (blkW i) ⟨c.val, hcw⟩ := by
          have hbias : bbia i (Θb i).depth r.val = bbia i (Θb i).depth (posv i c) := by
            rw [hpv]
          rw [hbias]
          exact hreadout i s c hcw
        rw [hr8, ← hblkOutEv i c hcw]
        rcases hc01 with rfl | rfl
        · have hr0 : (⟨r.val, hrN⟩ : Fin N) = a i 0 := by
            apply Fin.ext
            rw [hposv0 i] at hpv
            exact hpv.symm
          rw [hr0, hnextC0]
          rfl
        · have hr1 : (⟨r.val, hrN⟩ : Fin N) = a i 1 := by
            apply Fin.ext
            rw [hposv1 i] at hpv
            exact hpv.symm
          rw [hr1, hnextC1]
          rfl
      · have h0 : ndec i r.val ≠ some 0 := fun h => hAr (Or.inl h)
        have h1 : ndec i r.val ≠ some 1 := fun h => hAr (Or.inr h)
        by_cases hB' : ndec i' r.val = none
        · have hnd : ndec i r.val = none := by
            by_contra hne
            obtain ⟨c, hc⟩ : ∃ c : Fin 5, ndec i r.val = some c := by
              cases h : ndec i r.val with
              | none => exact absurd h hne
              | some c => exact ⟨c, rfl⟩
            have hc2 : 2 ≤ (c : ℕ) := by
              rcases Nat.lt_or_ge (c : ℕ) 2 with h2 | h2
              · exfalso
                have h5 : (c : ℕ) < 5 := c.isLt
                have h3 : (c : ℕ) = 0 ∨ (c : ℕ) = 1 := by omega
                rcases h3 with h3 | h3
                · have hc0 : c = (0 : Fin 5) := Fin.ext (show (c : ℕ) = ((0 : Fin 5) : ℕ) from h3)
                  rw [hc0] at hc
                  exact h0 hc
                · have hc1 : c = (1 : Fin 5) := Fin.ext (show (c : ℕ) = ((1 : Fin 5) : ℕ) from h3)
                  rw [hc1] at hc
                  exact h1 hc
              · exact h2
            have hpv : posv i c = r.val := hndec_sound i r.val c hc
            have hpv' : posv i' c = r.val := by rw [← hposv_ge2 i i' c hc2, hpv]
            have h4 := hndec_pv i' c
            rw [hpv', hB'] at h4
            exact absurd h4 (by simp)
          have hrN : r.val < N := by
            have hq2 := hndec_pv i 2
            rw [hp2 i] at hq2
            have hq3 := hndec_pv i 3
            rw [hp3 i] at hq3
            have hq4 := hndec_pv i 4
            rw [hp4 i] at hq4
            rcases Nat.lt_or_ge r.val N with h | h
            · exact h
            · exfalso
              have h3 : r.val < N + 3 := r.isLt
              have h2 : r.val = N ∨ r.val = N + 1 ∨ r.val = N + 2 := by omega
              rcases h2 with h2 | h2 | h2
              · rw [h2] at hnd; rw [hq2] at hnd; exact absurd hnd (by simp)
              · rw [h2] at hnd; rw [hq3] at hnd; exact absurd hnd (by simp)
              · rw [h2] at hnd; rw [hq4] at hnd; exact absurd hnd (by simp)
          rw [hTMvN i' 1 (nextC s i) r.val hB' hrN, htbia_e i i' r.val h0 h1]
          have hb0 : bbia i' 0 r.val = 0 := by
            show (match ndec i' r.val with
              | some c₀ => if h : (c₀ : ℕ) < (Θb i').dim (0 + 1) then (Θb i').bias 0 ⟨c₀.val, h⟩ else 0
              | none => 0) = 0
            rw [hB']
          rw [hb0, add_zero]
          have hsum : (∑ q : Fin (N + 3), trow i i' r.val q.val * TMv i (D i) s q.val)
              = TMv i (D i) s r.val := by
            have h1' : (∑ q : Fin (N + 3), trow i i' r.val q.val * TMv i (D i) s q.val)
                = ∑ q : Fin (N + 3),
                    (if r.val = (q : ℕ) then (1 : ℝ) else 0) * TMv i (D i) s q.val := by
              apply Finset.sum_congr rfl
              intro q _
              rw [htrow_c i i' r.val q.val h0 h1 hB']
            rw [h1', hsingle r (fun q' : Fin (N + 3) =>
                (if r.val = (q' : ℕ) then (1 : ℝ) else 0) * TMv i (D i) s q') (by
              intro q' hq'
              have hne2 : r.val ≠ (q' : ℕ) := fun hh => hq' (Fin.ext hh.symm)
              show (if r.val = (q' : ℕ) then (1 : ℝ) else 0) * TMv i (D i) s q'.val = 0
              rw [if_neg hne2, zero_mul]), if_pos rfl, one_mul]
          rw [hsum, hTMvN i (D i) s r.val hnd hrN]
          have hne2 : ∀ γ : Fin 2, (⟨r.val, hrN⟩ : Fin N) ≠ a i γ := by
            intro γ hγ
            have h2 : r.val = ((a i γ : Fin N) : ℕ) := congrArg (fun t : Fin N => (t : ℕ)) hγ
            have hpv : posv i ⟨(γ : ℕ), by omega⟩ = r.val := by
              rw [hposvγ i γ, ← h2]
            have h3 := hndec_pv i ⟨(γ : ℕ), by omega⟩
            rw [hpv, hnd] at h3
            exact absurd h3 (by simp)
          rw [hnextCns s i ⟨r.val, hrN⟩ hne2, max_assoc, max_self]
        · obtain ⟨c', hc'nd⟩ : ∃ c' : Fin 5, ndec i' r.val = some c' := by
            cases h : ndec i' r.val with
            | none => exact absurd h hB'
            | some c' => exact ⟨c', rfl⟩
          have hpv' : posv i' c' = r.val := hndec_sound i' r.val c' hc'nd
          have hbT : TMv i' 1 (nextC s i) r.val =
              (if h : (c' : ℕ) < (Θb i').dim 1 then (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i') 1 (blkW i')) ⟨c'.val, h⟩ else 0) := by
            show (match ndec i' r.val with
              | some c₀ => (if h : (c₀ : ℕ) < (Θb i').dim 1 then
                  (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i') 1 (blkW i')) ⟨c₀.val, h⟩ else 0)
              | none => (if h : r.val < N then max (nextC s i ⟨r.val, h⟩) 0 else 0)) = _
            rw [hc'nd]
          have hcol : ∀ q : Fin (N + 3), expRow i' r.val q.val * TMv i (D i) s q.val
              = (if h : (c' : ℕ) < (Θb i').dim 1 then
                  (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                    (Θb i').weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
                * TMv i (D i) s q.val := by
            intro q
            show (match ndec i' r.val with
              | some c₀ => (if h : (c₀ : ℕ) < (Θb i').dim 1 then
                  (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                    (Θb i').weight 0 ⟨c₀.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
              | none => idW r.val q.val) * TMv i (D i) s q.val = _
            rw [hc'nd]
          rw [htbia_e i i' r.val h0 h1]
          have hsum : (∑ q : Fin (N + 3), trow i i' r.val q.val * TMv i (D i) s q.val)
              = ∑ q : Fin (N + 3), expRow i' r.val q.val * TMv i (D i) s q.val := by
            apply Finset.sum_congr rfl
            intro q _
            rw [htrow_e i i' r.val q.val h0 h1 hB']
          rw [hsum, Finset.sum_congr rfl (fun q (_ : q ∈ Finset.univ) => hcol q), hbT]
          have hzz : TMv i (D i) s ((cd i').val) = z (cd i') := by
            have hcn : ndec i ((cd i').val) = none := hcdnone i i'
            have hcl : ((cd i').val) < N := (cd i').isLt
            rw [hTMvN i (D i) s ((cd i').val) hcn hcl]
            exact hs ⟨(cd i').val, hcl⟩ (fun j γ => hcd i' j γ)
          by_cases hcd1 : (c' : ℕ) < (Θb i').dim 1
          · rw [dif_pos hcd1]
            have hcollapse : (∑ q : Fin (N + 3),
                  (if h : (c' : ℕ) < (Θb i').dim 1 then
                    (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                      (Θb i').weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
                  * TMv i (D i) s q.val)
                = (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩
                    * TMv i (D i) s ((cd i').val) := by
              have hcol2 : ∀ q : Fin (N + 3),
                  (if h : (c' : ℕ) < (Θb i').dim 1 then
                    (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                      (Θb i').weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
                    * TMv i (D i) s q.val
                  = (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                      (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ else 0)
                    * TMv i (D i) s q.val := by
                intro q
                rw [dif_pos hcd1]
              rw [show (∑ q : Fin (N + 3),
                    (if h : (c' : ℕ) < (Θb i').dim 1 then
                      (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                        (Θb i').weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
                    * TMv i (D i) s q.val)
                  = ∑ q : Fin (N + 3),
                    (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                      (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ else 0)
                    * TMv i (D i) s q.val from Finset.sum_congr rfl (fun q _ => hcol2 q)]
              rw [hsingle (⟨(cd i').val, by have h := (cd i').isLt; omega⟩ : Fin (N + 3))
                (fun q : Fin (N + 3) => (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                  (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ else 0)
                  * TMv i (D i) s q.val) (by
                  intro q hq
                  have hne3 : (q : ℕ) ≠ ((cd i' : Fin N) : ℕ) := fun hh => hq (Fin.ext hh)
                  show (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                    (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ else 0)
                    * TMv i (D i) s q.val = 0
                  rw [if_neg hne3, zero_mul]), if_pos rfl]
            rw [hcollapse]
            have hev : (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux (Θb i') 1 (blkW i')) ⟨c'.val, hcd1⟩ =
                max ((Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ * z (cd i')
                  + (Θb i').bias 0 ⟨c'.val, hcd1⟩) 0 := by
              show (if 0 < (Θb i').depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
                ((∑ q : Fin ((Θb i').dim 0), (Θb i').weight 0 ⟨c'.val, hcd1⟩ q * blkW i' q)
                  + (Θb i').bias 0 ⟨c'.val, hcd1⟩) = _
              rw [if_pos (hdepth i')]
              have hsum2 : (∑ q : Fin ((Θb i').dim 0),
                    (Θb i').weight 0 ⟨c'.val, hcd1⟩ q * blkW i' q)
                  = (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ * z (cd i') := by
                calc (∑ q : Fin ((Θb i').dim 0), (Θb i').weight 0 ⟨c'.val, hcd1⟩ q * blkW i' q)
                    = (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ *
                        blkW i' ⟨1, by have := hinb i'; omega⟩ :=
                      hsingle ⟨1, by have := hinb i'; omega⟩
                        (fun q => (Θb i').weight 0 ⟨c'.val, hcd1⟩ q * blkW i' q) (by
                          intro q hq
                          have hq2 : (q : ℕ) = 0 := by
                            have hlt : (q : ℕ) < 2 := by rw [← hinb i']; exact q.isLt
                            have hne3 : (q : ℕ) ≠ 1 := fun hh => hq (Fin.ext hh)
                            omega
                          show (Θb i').weight 0 ⟨c'.val, hcd1⟩ q * blkW i' q = 0
                          rw [show blkW i' q = 0 from by
                            show (if (q : ℕ) = 0 then 0 else z (cd i')) = 0
                            rw [if_pos hq2]]
                          rw [mul_zero])
                  _ = (Θb i').weight 0 ⟨c'.val, hcd1⟩ ⟨1, by have := hinb i'; omega⟩ * z (cd i') := by
                      rw [hblkW1 i']
              rw [hsum2]
            rw [hev]
            have hbB : bbia i' 0 r.val = (Θb i').bias 0 ⟨c'.val, hcd1⟩ := by
              show (match ndec i' r.val with
                | some c₀ => if h : (c₀ : ℕ) < (Θb i').dim (0 + 1) then
                    (Θb i').bias 0 ⟨c₀.val, h⟩ else 0
                | none => 0) = (Θb i').bias 0 ⟨c'.val, hcd1⟩
              rw [hc'nd]
              exact dif_pos hcd1
            rw [hzz, hbB]
          · rw [dif_neg hcd1]
            have hbB : bbia i' 0 r.val = 0 := by
              show (match ndec i' r.val with
                | some c₀ => if h : (c₀ : ℕ) < (Θb i').dim (0 + 1) then
                    (Θb i').bias 0 ⟨c₀.val, h⟩ else 0
                | none => 0) = 0
              rw [hc'nd]
              exact dif_neg hcd1
            rw [show (∑ q : Fin (N + 3),
                  (if h : (c' : ℕ) < (Θb i').dim 1 then
                    (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                      (Θb i').weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
                  * TMv i (D i) s q.val) = 0 from by
              rw [show (∑ q : Fin (N + 3),
                    (if h : (c' : ℕ) < (Θb i').dim 1 then
                      (if (q : ℕ) = ((cd i' : Fin N) : ℕ) then
                        (Θb i').weight 0 ⟨c'.val, h⟩ ⟨1, by have := hinb i'; omega⟩ else 0) else 0)
                    * TMv i (D i) s q.val) = ∑ q : Fin (N + 3), (0 : ℝ) from
                Finset.sum_congr rfl (fun q _ => by rw [dif_neg hcd1, zero_mul])]
              simp]
            rw [hbB, add_zero, max_self]
    let Yv : List ι → (Fin N → ℝ) → ℕ → ℕ → ℝ := fun l =>
      List.rec (fun (s : Fin N → ℝ) (_ : ℕ) (r : ℕ) => if h : r < N then max (s ⟨r, h⟩) 0 else 0)
        (fun i t ih (s : Fin N → ℝ) (m r : ℕ) =>
          if m ≤ D i then TMv i m s r else ih (nextC s i) (m - D i) r) l
    have hYv_end : ∀ (l : List ι) (s : Fin N → ℝ) (m r : ℕ), (l.map D).sum + 1 ≤ m →
        Yv l s m r =
          (if h : r < N then max (l.foldl (fun s i => nextC s i) s ⟨r, h⟩) 0 else 0) := by
      intro l
      induction l with
      | nil =>
        intro s m r _
        rfl
      | cons i t ih =>
        intro s m r hm
        have hm2 : (t.map D).sum + 1 ≤ m - D i := by
          rw [List.map_cons, List.sum_cons] at hm
          omega
        have hmi : ¬ (m ≤ D i) := by
          rw [List.map_cons, List.sum_cons] at hm
          omega
        show (if m ≤ D i then TMv i m s r else Yv t (nextC s i) (m - D i) r) = _
        rw [if_neg hmi, ih (nextC s i) (m - D i) r hm2]
        rfl
    have hblock : ∀ (t : List ι) (i : ι) (pre : List ι) (s : Fin N → ℝ) (p : ℕ),
        L = pre ++ (i :: t) → p + 1 ≤ D i →
        (∀ r : Fin (N + 3), Y ((pre.map D).sum + 1) r = TMv i 1 s r) →
        ∀ r : Fin (N + 3), Y ((pre.map D).sum + (p + 1)) r = TMv i (p + 1) s r := by
      intro t i pre s p hL
      induction p with
      | zero =>
        intro hp hb r
        exact hb r
      | succ q ihq =>
        intro hp hb r
        have hq1 : q + 1 ≤ D i := by omega
        have hlt : q + 1 < D i := by omega
        have hde : deepth = (pre.map D).sum + (D i + (t.map D).sum) := by
          show (L.map D).sum = _
          rw [hL, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        have hlt2 : (pre.map D).sum + (q + 1) < deepth := by
          rw [hde]
          omega
        have hR : ∀ r c, sch L ((pre.map D).sum + (q + 1)) r c = irow i (q + 1) r c := by
          intro r c
          have h1 : sch (pre ++ (i :: t)) ((pre.map D).sum + (q + 1)) r c = irow i (q + 1) r c := by
            rw [hshift_all pre (i :: t) (q + 1) r c (by omega)]
            exact hsch_irow i t (q + 1) r c (by omega) hlt
          rw [← hL] at h1
          exact h1
        have hB : ∀ r, scb L ((pre.map D).sum + (q + 1)) r = bbia i (q + 1) r := by
          intro r
          have h1 : scb (pre ++ (i :: t)) ((pre.map D).sum + (q + 1)) r = bbia i (q + 1) r := by
            rw [hshift_allb pre (i :: t) (q + 1) r (by omega)]
            exact hscb_irow i t (q + 1) r (by omega) hlt
          rw [← hL] at h1
          exact h1
        have hst := hstepI i (q + 1) s ((pre.map D).sum + (q + 1)) (by omega) hlt
          (by omega) hlt2 hR hB (fun r => ihq hq1 hb r)
        rw [show (pre.map D).sum + (q + 1 + 1) = (pre.map D).sum + (q + 1) + 1 from by omega]
        exact hst r
    have hnodup_suffix : ∀ (pre : List ι) (i : ι) (rest : List ι),
        (pre ++ (i :: rest)).Nodup → (i :: rest).Nodup := by
      intro pre
      induction pre with
      | nil => intro i rest h; exact h
      | cons a pre ih =>
        intro i rest h
        exact ih i rest (List.nodup_cons.mp h).2
    have hchain : ∀ (t : List ι) (i : ι) (pre : List ι) (s : Fin N → ℝ),
        L = pre ++ (i :: t) →
        (∀ r : Fin (N + 3), Y ((pre.map D).sum + 1) r = TMv i 1 s r) →
        (∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) → max (s q) 0 = z q) →
        ∀ m, 2 ≤ m → m ≤ (D i + (t.map D).sum) + 1 →
          ∀ r : Fin (N + 3), Y ((pre.map D).sum + m) r = Yv (i :: t) s m r := by
      intro t
      induction t with
      | nil =>
        intro i pre s hL hb hs m hm2 hmle r
        have hDi : 0 < D i := hdepth i
        have hde : (pre.map D).sum + D i = deepth := by
          show (pre.map D).sum + D i = (L.map D).sum
          rw [hL, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
            List.sum_nil]
          omega
        by_cases hmD : m ≤ D i
        · have hb' : Y ((pre.map D).sum + m) r = TMv i m s r := by
            have h3 := hblock [] i pre s (m - 1) hL (by omega) hb r
            rw [show (pre.map D).sum + ((m - 1) + 1) = (pre.map D).sum + m from by omega] at h3
            rwa [show (m - 1) + 1 = m from by omega] at h3
          show Y ((pre.map D).sum + m) r
            = (if m ≤ D i then TMv i m s r else Yv [] (nextC s i) (m - D i) r)
          rw [if_pos hmD]
          exact hb'
        · have hmle' : m ≤ D i + 1 := by simpa using hmle
          have hm1 : m = D i + 1 := by omega
          subst hm1
          show Y ((pre.map D).sum + (D i + 1)) r
            = (if D i + 1 ≤ D i then TMv i (D i + 1) s r
              else Yv [] (nextC s i) (D i + 1 - D i) r)
          rw [if_neg (by omega), show D i + 1 - D i = 1 from by omega]
          have hd0 : 0 < deepth := by rw [← hde]; omega
          have hRf : ∀ r c, sch L deepth r c = finRow i r c := by
            intro r c
            have h1 : sch (pre ++ [i]) deepth r c = finRow i r c := by
              rw [← hde, hshift_all pre [i] (D i) r c (by omega), hsch_fin i r c]
            rw [← hL] at h1
            exact h1
          have hBf : ∀ r, scb L deepth r = finBias i r := by
            intro r
            have h1 : scb (pre ++ [i]) deepth r = finBias i r := by
              rw [← hde, hshift_allb pre [i] (D i) r (by omega), hscb_fin i r]
            rw [← hL] at h1
            exact h1
          have hTf : ∀ r : Fin (N + 3), Y deepth r = TMv i (D i) s r := by
            intro r
            have h3 := hblock [] i pre s (D i - 1) hL (by omega) hb r
            have hidx : (pre.map D).sum + (D i - 1 + 1) = deepth := by
              rw [show D i - 1 + 1 = D i from by omega]
              exact hde
            rw [hidx] at h3
            rwa [show D i - 1 + 1 = D i from by omega] at h3
          have hfin := hstepF i s hd0 hRf hBf hTf r
          have hidx2 : (pre.map D).sum + (D i + 1) = deepth + 1 := by
            rw [show (pre.map D).sum + (D i + 1) = (pre.map D).sum + D i + 1 from by omega, hde]
          rw [hidx2]
          exact hfin
      | cons j u ih =>
        intro i pre s hL hb hs m hm2 hmle r
        have hDi : 0 < D i := hdepth i
        have hDj : 0 < D j := hdepth j
        have hde : deepth = (pre.map D).sum + (D i + (D j + (u.map D).sum)) := by
          show (L.map D).sum = _
          rw [hL, List.map_append, List.map_cons, List.map_cons, List.sum_append, List.sum_cons,
            List.sum_cons]
        have hblk : ∀ q, q + 1 ≤ D i → ∀ r : Fin (N + 3),
            Y ((pre.map D).sum + (q + 1)) r = TMv i (q + 1) s r :=
          fun q hq r => hblock (j :: u) i pre s q hL hq hb r
        have hij : i ≠ j := by
          intro he
          have hnd2 : (pre ++ (i :: j :: u)).Nodup := by rw [← hL]; exact hLnodup
          rw [he] at hnd2
          have h3 : (j :: j :: u).Nodup := hnodup_suffix pre j (j :: u) hnd2
          exact (List.nodup_cons.mp h3).1 (by simp)
        have hdisp : ∀ r : Fin (N + 3), Y ((pre.map D).sum + D i + 1) r = TMv j 1 (nextC s i) r := by
          intro r
          have hk1 : 1 ≤ (pre.map D).sum + D i := by omega
          have hk2 : (pre.map D).sum + D i < deepth := by
            rw [hde]
            omega
          have hRd : ∀ r c, sch L ((pre.map D).sum + D i) r c = trow i j r c := by
            intro r c
            have h1 : sch (pre ++ (i :: j :: u)) ((pre.map D).sum + D i) r c = trow i j r c := by
              rw [hshift_all pre (i :: j :: u) (D i) r c (by omega)]
              exact hsch_trow i j u r c
            rw [← hL] at h1
            exact h1
          have hBd : ∀ r, scb L ((pre.map D).sum + D i) r = tbia i j r := by
            intro r
            have h1 : scb (pre ++ (i :: j :: u)) ((pre.map D).sum + D i) r = tbia i j r := by
              rw [hshift_allb pre (i :: j :: u) (D i) r (by omega)]
              exact hscb_trow i j u r
            rw [← hL] at h1
            exact h1
          have hTd : ∀ r : Fin (N + 3), Y ((pre.map D).sum + D i) r = TMv i (D i) s r := by
            intro r
            have h3 := hblock (j :: u) i pre s (D i - 1) hL (by omega) hb r
            rw [show (pre.map D).sum + (D i - 1 + 1) = (pre.map D).sum + D i from by omega] at h3
            rwa [show D i - 1 + 1 = D i from by omega] at h3
          exact hstepR i j s ((pre.map D).sum + D i) hij hk1 hk2 hRd hBd hTd hs r
        have hprei : ((pre ++ [i]).map D).sum = (pre.map D).sum + D i := by
          rw [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
            List.sum_nil]
          omega
        by_cases hmD : m ≤ D i
        · have hb' : Y ((pre.map D).sum + m) r = TMv i m s r := by
            have h3 := hblk (m - 1) (by omega) r
            rw [show (pre.map D).sum + ((m - 1) + 1) = (pre.map D).sum + m from by omega] at h3
            rwa [show (m - 1) + 1 = m from by omega] at h3
          show Y ((pre.map D).sum + m) r
            = (if m ≤ D i then TMv i m s r else Yv (j :: u) (nextC s i) (m - D i) r)
          rw [if_pos hmD]
          exact hb'
        · by_cases hm1 : m = D i + 1
          · subst hm1
            show Y ((pre.map D).sum + (D i + 1)) r
              = (if D i + 1 ≤ D i then TMv i (D i + 1) s r
                else Yv (j :: u) (nextC s i) (D i + 1 - D i) r)
            rw [if_neg (by omega), show D i + 1 - D i = 1 from by omega]
            show Y ((pre.map D).sum + (D i + 1)) r
              = (if 1 ≤ D j then TMv j 1 (nextC s i) r
                else Yv u (nextC (nextC s i) j) (1 - D j) r)
            rw [if_pos (show 1 ≤ D j from by omega)]
            rw [show (pre.map D).sum + (D i + 1) = (pre.map D).sum + D i + 1 from by omega]
            exact hdisp r
          · have hm5 : D i + 2 ≤ m := by omega
            have hL' : L = (pre ++ [i]) ++ (j :: u) := by
              rw [hL, List.append_assoc]
              rfl
            have hb' : ∀ r : Fin (N + 3), Y (((pre ++ [i]).map D).sum + 1) r
                = TMv j 1 (nextC s i) r := by
              intro r
              rw [hprei]
              exact hdisp r
            have hs' : ∀ q : Fin N, (∀ (j' : ι) (γ : Fin 2), q ≠ a j' γ) →
                max ((nextC s i) q) 0 = z q :=
              fun q hq => hINVprop s i hs q hq
            have hm'1 : 2 ≤ m - D i := by omega
            have hmle' : m ≤ D i + (D j + (u.map D).sum) + 1 := by simpa using hmle
            have hm'2 : m - D i ≤ (D j + (u.map D).sum) + 1 := by omega
            have hres := ih j (pre ++ [i]) (nextC s i) hL' hb' hs' (m - D i) hm'1 hm'2 r
            have hidx : ((pre ++ [i]).map D).sum + (m - D i) = (pre.map D).sum + m := by
              rw [hprei]
              omega
            rw [hidx] at hres
            show Y ((pre.map D).sum + m) r
              = (if m ≤ D i then TMv i m s r else Yv (j :: u) (nextC s i) (m - D i) r)
            rw [if_neg (by omega)]
            exact hres
  
  
  
    have hmain : (∀ q : Fin N, (∀ (i : ι) (γ : Fin 2), q ≠ a i γ) → Y (deepth + 1) q.val = z q) ∧
        (∀ (i : ι) (γ : Fin 2), Y (deepth + 1) (a i γ).val = blkOut i γ) := by
      have hz0 : ∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) → max (z q) 0 = z q := by
        intro q hq
        exact le_antisymm (max_le le_rfl (hz q hq)) (le_max_left _ 0)
      have hstt_ns : ∀ (l : List ι) (s : Fin N → ℝ),
          (∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) → max (s q) 0 = z q) →
          ∀ q : Fin N, (∀ (j : ι) (γ : Fin 2), q ≠ a j γ) →
            max ((l.foldl (fun s i => nextC s i) s) q) 0 = z q := by
        intro l
        induction l with
        | nil => intro s hs q hq; exact hs q hq
        | cons i u ih =>
          intro s hs q hq
          exact ih (nextC s i) (fun q' hq' => hINVprop s i hs q' hq') q hq
      have hfold_keep : ∀ (l : List ι) (s : Fin N → ℝ) (i : ι), (∀ k, k ∈ l → k ≠ i) → ∀ γ : Fin 2,
          max ((l.foldl (fun s i => nextC s i) s) (a i γ)) 0 = max (s (a i γ)) 0 := by
        intro l
        induction l with
        | nil => intro s i _ γ; rfl
        | cons j u ih =>
          intro s i hne γ
          show max ((u.foldl (fun s i => nextC s i) (nextC s j)) (a i γ)) 0 = max (s (a i γ)) 0
          rw [ih (nextC s j) i (fun k hk => hne k (by simp [hk])) γ]
          have hji : i ≠ j := fun he => hne j (by simp) he.symm
          rw [hnextCns s j (a i γ) (fun γ' => hdisj i j hji γ γ'), max_assoc, max_self]
      have hstt_slot : ∀ (l : List ι) (s : Fin N → ℝ) (i : ι) (γ : Fin 2), l.Nodup → i ∈ l →
          max ((l.foldl (fun s i => nextC s i) s) (a i γ)) 0 = blkOut i γ := by
        intro l
        induction l with
        | nil => intro s i γ _ hi; exact absurd hi (by simp)
        | cons j u ih =>
          intro s i γ hnd hi
          have hu : u.Nodup := (List.nodup_cons.mp hnd).2
          have hju : j ∉ u := (List.nodup_cons.mp hnd).1
          rcases List.mem_cons.mp hi with heq | hiu
          · subst heq
            have hnc : (nextC s i) (a i γ) = blkOut i γ := by
              fin_cases γ
              · exact hnextC0 s i
              · exact hnextC1 s i
            calc max (((i :: u).foldl (fun s i => nextC s i) s) (a i γ)) 0
                = max ((u.foldl (fun s i => nextC s i) (nextC s i)) (a i γ)) 0 := rfl
              _ = max ((nextC s i) (a i γ)) 0 :=
                  hfold_keep u (nextC s i) i (fun k hk hki => hju (hki ▸ hk)) γ
              _ = max (blkOut i γ) 0 := by rw [hnc]
              _ = blkOut i γ := le_antisymm (max_le le_rfl (hbn i γ)) (le_max_left _ 0)
          · exact ih (nextC s j) i γ hu hiu
      rcases hLempty_or with hLn | ⟨i₀, t₀, hLc⟩
      · have hde0 : deepth = 0 := by
          show (L.map D).sum = 0
          rw [hLn]
          simp
        have hWL : ∀ (m r c : ℕ), sch L m r c = idW r c := by
          intro m r c
          rw [hLn]
        have hBL : ∀ (m r : ℕ), scb L m r = 0 := by
          intro m r
          rw [hLn]
        have hY1 : ∀ (r : ℕ) (hr : r < N), Y 1 r = z ⟨r, hr⟩ := by
          intro r hr
          have hd1 : Θ.dim 1 = N := by
            show (if (1 : ℕ) = 0 then N else if (1 : ℕ) = deepth + 1 then N else N + 3) = N
            rw [if_neg (by omega), if_pos (by omega)]
          have hlt : r < Θ.dim 1 := by rw [hd1]; exact hr
          have h1 : Y 1 r = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 1 X ⟨r, hlt⟩ := by
            show (if h : r < Θ.dim 1 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 1 X ⟨r, h⟩ else 0) = _
            exact dif_pos hlt
          rw [h1]
          have hnotrelu : ¬ (0 < Θ.depth) := by
            show ¬ (0 < deepth)
            rw [hde0]
            omega
          have hval : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 1 X ⟨r, hlt⟩ =
              (∑ q : Fin (Θ.dim 0), Θ.weight 0 ⟨r, hlt⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 0 X q)
                + Θ.bias 0 ⟨r, hlt⟩ := by
            show (if 0 < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin (Θ.dim 0), Θ.weight 0 ⟨r, hlt⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 0 X q)
                + Θ.bias 0 ⟨r, hlt⟩) = _
            rw [if_neg hnotrelu]
          rw [hval]
          have hW : ∀ q : Fin (Θ.dim 0),
              Θ.weight 0 ⟨r, hlt⟩ q = (if r = (q : ℕ) then (1 : ℝ) else 0) := by
            intro q
            exact hWL 0 r q.val
          have hB : Θ.bias 0 ⟨r, hlt⟩ = 0 := hBL 0 r
          have hXq : ∀ q : Fin (Θ.dim 0), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 0 X q = z ⟨q.val, by rw [← hin]; exact q.isLt⟩ := by
            intro q
            exact hX q.val (by rw [← hin]; exact q.isLt)
          rw [hB, add_zero]
          have hsum : (∑ q : Fin (Θ.dim 0), Θ.weight 0 ⟨r, hlt⟩ q * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 0 X q)
              = z ⟨r, hr⟩ := by
            rw [Finset.sum_congr rfl (fun q (_ : q ∈ Finset.univ) => by rw [hW q, hXq q])]
            have hlt0 : r < Θ.dim 0 := by rw [hin]; exact hr
            rw [hsingle ⟨r, hlt0⟩ (fun q : Fin (Θ.dim 0) =>
                (if r = (q : ℕ) then (1 : ℝ) else 0) * z ⟨q.val, by rw [← hin]; exact q.isLt⟩) (by
              intro q hq
              have hne : r ≠ (q : ℕ) := fun hh => hq (Fin.ext hh.symm)
              show (if r = (q : ℕ) then (1 : ℝ) else 0) *
                z ⟨q.val, by rw [← hin]; exact q.isLt⟩ = 0
              rw [if_neg hne, zero_mul]), if_pos rfl, one_mul]
          rw [hsum]
        constructor
        · intro q hq
          rw [hde0, Nat.zero_add]
          exact hY1 q.val q.isLt
        · intro i γ
          exact absurd (hLmem i) (by rw [hLn]; simp)
      · have hde : deepth = D i₀ + (t₀.map D).sum := by
          show (L.map D).sum = _
          rw [hLc, List.map_cons, List.sum_cons]
        have hd0 : 0 < deepth := by
          have h1 : 0 < D i₀ := hdepth i₀
          omega
        have hb0 : ∀ r : Fin (N + 3),
            Y ((([] : List ι).map D).sum + 1) r = TMv i₀ 1 z r := by
          intro r
          have hR : ∀ r c, sch L 0 r c = expRow i₀ r c := by
            intro r c
            have h1 : sch (i₀ :: t₀) 0 r c = expRow i₀ r c := hsch_exp i₀ t₀ r c
            rwa [← hLc] at h1
          have hB : ∀ r, scb L 0 r = bbia i₀ 0 r := by
            intro r
            have h1 : scb (i₀ :: t₀) 0 r = bbia i₀ 0 r := hscb_exp i₀ t₀ r
            rwa [← hLc] at h1
          exact hstep0 i₀ hd0 hR hB r
        have hmem' : ∀ i, i ∈ (i₀ :: t₀) := by
          intro i
          rw [← hLc]
          exact hLmem i
        have hnd' : (i₀ :: t₀).Nodup := by
          rw [← hLc]
          exact hLnodup
        have hidx : ((i₀ :: t₀).map D).sum = deepth := by
          show ((i₀ :: t₀).map D).sum = (L.map D).sum
          rw [hLc]
        have hval : ∀ r : Fin (N + 3), Y (deepth + 1) r
            = (if h : r.val < N
                then max (((i₀ :: t₀).foldl (fun s i => nextC s i) z) ⟨r.val, h⟩) 0 else 0) := by
          intro r
          have h1 : Y (deepth + 1) r = Yv (i₀ :: t₀) z (deepth + 1) r := by
            simpa using hchain t₀ i₀ [] z (by rw [hLc]; rfl) hb0 hz0 (deepth + 1)
              (by omega) (by omega) r
          rw [h1]
          exact hYv_end (i₀ :: t₀) z (deepth + 1) r.val (by rw [hidx])
        constructor
        · intro q hq
          rw [hval ⟨q.val, by have := q.isLt; omega⟩, dif_pos q.isLt]
          exact hstt_ns (i₀ :: t₀) z hz0 q hq
        · intro i γ
          rw [hval ⟨(a i γ).val, by have := (a i γ).isLt; omega⟩, dif_pos (a i γ).isLt]
          exact hstt_slot (i₀ :: t₀) z i γ hnd' (hmem' i)
    refine ⟨?_, ?_⟩
    · intro q hq
      exact (hfin1 q).trans (hmain.1 q hq)
    · intro i γ
      exact (hfin1 (a i γ)).trans (hmain.2 i γ)
  exact ⟨native_cross_statopia_math_node_1450273717_b9108022,native_cross_statopia_math_node_1434586624_ae0f7c4c,native_cross_statopia_math_node_2905769055_ea093fda,native_cross_statopia_math_node_3804847231_0b518c81⟩
  /- @proof-region region.target-node.session.5f364d9592b6e7fe end -/

end

end Statlib.Imported

