import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1371033756_c9dc6cca_b3e6ab0f
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1450273717_b9108022_1c03fe5f
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1654039515_890a311e_b97d8c4b
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_17601390_fc1ad531_8aedc280
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2227831066_4665857d_15cfdf6e
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2294048655_a752c6ce_abc009c3
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4042412331_12f7e441_b72eaba4
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_408083038_222cbc2d_da258cec
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_686620753_29e3d6fb_4b096d7a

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
theorem statopia_math_node_1434586624_ae0f7c4c : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (levK ℓ k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (levK ℓ k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let Nblk : ℕ := ∏ k : TI, levK ℓ k.1
    let pre : TI → ℕ := fun k =>
      ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % levK ℓ k.1, Nat.mod_lt _ (by simp only [levK]; positivity)⟩
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let cell : Fin Kp → TB → (k : Fin d) → Fin (levK ℓ k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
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
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let blockStep : St × St → ℕ → St × St := fun st i =>
      ((List.finRange Kp).foldl (fun P b => insP P (dec i) b) (reset st.1 (dec i)),
       (List.finRange Kp).foldl (fun N b => insN N (dec i) b) (reset st.2 (dec i)))
    let Pterm : St := ((List.range Nblk).foldl blockStep init).1
    let Nterm : St := ((List.range Nblk).foldl blockStep init).2
    ∃ (Θ : SSNN) (hin : Θ.dim 0 = d)
      (hout : Θ.dim (Θ.depth + 1) = 2 ^ d + 3 * d - 2)
      (e : Fin (2 ^ d + 3 * d - 2) ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)),
      Θ.depth = 2 * (∏ k : Fin d, levK ℓ k) +
          4 * ((∏ k : TI, levK ℓ k.1) - (∏ k : TI, min 2 (levK ℓ k.1))) ∧
      (∀ j : ℕ, j ≤ Θ.depth + 1 → Θ.dim j ≤ 2 ^ d + 4 * d - 1) ∧
      (∀ x : Fin d → ℝ, x ∈ unitCube d → ∀ (xi : Eta) (sigma : Fin 2),
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inl (xi, sigma)))) =
          (if (sigma : ℕ) = 0 then Pterm x xi else Nterm x xi)) ∧
      (∀ x : Fin d → ℝ, x ∈ unitCube d → ∀ k : Fin d,
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
      (∀ x : Fin d → ℝ, x ∈ unitCube d → ∀ (k : TI) (gam : Fin 2),
        Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
          (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) = 0) ∧
      splitNormProduct Θ ≤
        (∏ a : ((k : Fin d) → Fin (levK ℓ k)),
            Real.sqrt (1 + 4 * (c a) ^ 2 / (mesh ℓ i0) ^ 2 +
              ∑ k ∈ coordTail d, (c a) ^ 2 / (mesh ℓ k) ^ 2)) *
          (1 + ∑ k ∈ coordTail d, A ^ 2 / (mesh ℓ k) ^ 2) ^ (∏ k ∈ coordTail d, levK ℓ k) := by
  /- @proof-region region.target-node.session.8d2d239492b053cf begin -/
  exact statopia_math_node_1450273717_b9108022
  /- @proof-region region.target-node.session.8d2d239492b053cf end -/

end
end Statlib.Imported

