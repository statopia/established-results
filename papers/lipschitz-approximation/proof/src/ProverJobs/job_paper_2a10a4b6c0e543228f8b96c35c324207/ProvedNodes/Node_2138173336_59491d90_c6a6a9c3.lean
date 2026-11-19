import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1697526779_66a5f775_786fe9ac
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2155543180_df103789_09eccb5e
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3487984768_eb278869_716ef2ea
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3881909473_03823d77_69251181
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3982543441_b5549609_d34d72ac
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
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_2138173336_59491d90 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A C : ℝ)
    (hC : 1 ≤ C) (hc : ∀ a, |c a| ≤ A)
    (hSq : ∀ q : Fin d, A^2 ≤ C^2 * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ q)^2 * ∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)
    (Y : Fin d → Fin 2 → (Fin d → ℝ) → ℝ)
    
    (hy1 : ∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (gamma : Fin 2) (x : Fin d → ℝ),
      x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → 0 ≤ Y k gamma x ∧ Y k gamma x ≤ Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) / 2)
    
    (hy2 : ∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : Fin d → ℝ),
      (a : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k < x k →
        x k < ((a : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k →
          Y k ⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ x =
              Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a (x k) ∧
            Y k ⟨1 - (a : ℕ) % 2,
              (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ x = 0)
    
    (hy3 : ∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (gamma : Fin 2) (b : ℕ), b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k →
      ∀ x : Fin d → ℝ, x k = (b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k → Y k gamma x = 0)
    (hA : 0 < A),
    let F : (Fin d → ℝ) → ℝ := fun x =>
      ∑ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
        (((2:ℝ)^d / ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) * c a) * ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k (a k) (x k);
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let Eta := (k : TI) → Fin 2
    let B : Fin d → ℝ := fun k => Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) / 2
    let Sd : ℕ := 2 ^ d + 3 * d - 2
    let Gnet : ℝ := Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C ^ 2 / 2)
    let Gscan : ℝ := Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C) * Gnet
    ∃ (P N : (Fin d → ℝ) → Eta → ℝ) (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
      (hdepth : Theta.depth = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan d ℓ) (hin : Theta.dim 0 = d)
      (hout : Theta.dim (Theta.depth + 1) = Sd)
      (e : Fin Sd ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)),
      
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ 2 ^ d + 4 * d - 1) ∧
      
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ Gnet ∧
      
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (xi : Eta) (sigma : Fin 2),
        Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm (e.symm (Sum.inl (xi, sigma)))) =
          (if (sigma : ℕ) = 0 then P x xi else N x xi)) ∧
      
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (k : TI) (gam : Fin 2),
        Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) =
          Y k.1 gam x) ∧
      
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d,
        Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
      
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ xi : Eta,
        0 ≤ P x xi ∧ P x xi ≤ A ∧ 0 ≤ N x xi ∧ N x xi ≤ A) ∧
      
      (∀ k : TI, A / B k.1 ≤ 2 * C) ∧
      
      (∃ (idx : Fin (2 ^ d) ≃ (Eta × Fin 2))
          (Nmat : Matrix (Fin (2 ^ d * d)) (Fin Sd) ℝ),
        (∀ (r : Fin (2 ^ d * d)) (c1 : Fin Sd),
          let p : Fin (2 ^ d) × Fin d := finProdFinEquiv.symm r
          let cop : Fin (2 ^ d) := p.1
          let slot : Fin d := p.2
          Nmat r c1 =
            (if h0 : (slot : ℕ) = 0 then
              (if c1 = e.symm (Sum.inl (idx cop)) then A⁻¹ else 0)
            else
              (if c1 = e.symm (Sum.inr (Sum.inl
                  (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                    (idx cop).1
                      ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
                then (B slot)⁻¹ else 0))) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat *
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
              A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) ≤
          Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat *
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
              A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) ≤ Gscan) ∧
      
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        F x =
          A * (∑ xi : Eta,
            ((P x xi / A) * (∏ k : TI, (Y k.1 (xi k) x / B k.1)) -
              (N x xi / A) * (∏ k : TI, (Y k.1 (xi k) x / B k.1))))) := by
  /- @proof-region region.target-node.session.be3836c9808813f2 begin -/
  have zero_generic_terminal_product : ∀ (d : ℕ) (hd : 2 ≤ d)
    (ℓ : Fin d → ℕ) (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ)
    (A : ℝ) (hA0 : 0 ≤ A) (hc : ∀ a, |c a| ≤ A),
    let F : (Fin d → ℝ) → ℝ := fun x =>
      ∑ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
        (((2:ℝ)^d / ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) * c a) * ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k (a k) (x k);
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)
    let Eta := (k : TI) → Fin 2
    let wk : Fin d → ℝ := fun k => Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2)
    let Bk : Fin d → ℝ := fun k => wk k * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2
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
    ∀ (Y : TI → Fin 2 → ℕ → ℝ → ℝ),
      (∀ (k : TI) (gamma : Fin 2) (x : ℝ), Y k gamma 0 x = 0) →
      (∀ (k : TI) (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)) (gamma : Fin 2) (x : ℝ),
        Y k gamma ((n : ℕ) + 1) x =
          if (n : ℕ) % 2 = (gamma : ℕ) then
            max (Y k gamma (n : ℕ) x)
              (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (1 / 2) *
                (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.1 n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
                  - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.1 n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0))
          else Y k gamma (n : ℕ) x) →
        ((∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
            F x =
              ((2 : ℝ) ^ (d - 1) / (∏ k : TI, (wk k.1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1))) *
                ∑ xi : Eta, (Pterm x xi - Nterm x xi) *
                  (∏ k : TI, Y k (xi k) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) (x k.1))) ∧
          (A > 0 →
            (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
              F x = A * ∑ xi : Eta,
                ((Pterm x xi / A) *
                    (∏ k : TI, (Y k (xi k) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) (x k.1) / Bk k.1)) -
                  (Nterm x xi / A) *
                    (∏ k : TI, (Y k (xi k) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) (x k.1) / Bk k.1)))) ∧
            (∀ (xi : Eta) (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
              0 ≤ Pterm x xi / A ∧ Pterm x xi / A ≤ 1 ∧
                0 ≤ Nterm x xi / A ∧ Nterm x xi / A ≤ 1) ∧
            (∀ (k : TI) (gamma : Fin 2) (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
              0 ≤ Y k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) (x k.1) / Bk k.1 ∧
                Y k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) (x k.1) / Bk k.1 ≤ 1)) ∧
          (A = 0 →
            (∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), c a = 0) ∧
              ∀ x : Fin d → ℝ, F x = 0)) := statopia_math_node_3982543441_b5549609
  have zero_generic_scanner_norm : ∀ (d : ℕ) (hd : 2 ≤ d)
    (K : Fin d → ℕ) (h : Fin d → ℝ)
    (hKpos : ∀ k, 0 < K k) (hmeshpos : ∀ k, 0 < h k)
    (hKmesh : ∀ k, (K k : ℝ) * h k = 1)
    (c : ((k : Fin d) → Fin (K k)) → ℝ) (A C : ℝ),
    let T := (Finset.univ : Finset (Fin d)).filter (fun k => 0 < k.val)
    ∀ (hInsert : ∀ q : Fin d, (∑ a, (c a)^2 / (h q)^2) ≤ C^2)
      (hReset : ∀ q : Fin d, 0 < q.val → (∏ k ∈ T, (K k : ℝ)) * A^2 / (h q)^2 ≤ C^2),
    (∏ k ∈ T, (Real.sqrt (1 + h k)) ^ (K k)) *
      (∏ a : ((k : Fin d) → Fin (K k)),
        Real.sqrt (1 + 4 * (c a) ^ 2 / (h (⟨0, by omega⟩ : Fin d)) ^ 2 +
          ∑ k ∈ T, (c a) ^ 2 / (h k) ^ 2)) *
      (1 + ∑ k ∈ T, (A) ^ 2 / (h k) ^ 2) ^
        (∏ k ∈ T, K k)
    ≤ Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C ^ 2 / 2) := statopia_math_node_3487984768_eb278869
  have zero_generic_scanner_quadratic_budget : ∀ (d : ℕ) (K : Fin d → ℕ) (h : Fin d → ℝ)
    (hKpos : ∀ k, 0 < K k) (hhpos : ∀ k, 0 < h k)
    (hKh : ∀ k, (K k : ℝ) * h k=1)
    (c : ((k:Fin d) → Fin (K k)) → ℝ) (A C : ℝ)
    (hA : 0 ≤ A) (hc : ∀ a, |c a| ≤ A)
    (hSq : ∀ q:Fin d, A^2 ≤ C^2 * (h q)^2 * ∏ k:Fin d, h k),
    (∀ q:Fin d, (∑ a, (c a)^2/(h q)^2) ≤ C^2) ∧
    (∀ q:Fin d, 0 < q.val →
      (∏ k ∈ (Finset.univ : Finset (Fin d)).filter (fun k => 0 < k.val), (K k : ℝ)) *
        A^2/(h q)^2 ≤ C^2) := statopia_math_node_3881909473_03823d77.1
  have zero_generic_scanner_normalization_ratio : ∀ (d : ℕ) (h : Fin d → ℝ)
    (hh : ∀ k, 0 < h k) (hle : ∀ k, h k ≤ 1) (A C : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hSq : ∀ q:Fin d, A^2 ≤ C^2 * (h q)^2 * ∏ k:Fin d, h k),
    ∀ q:Fin d, A / ((h q)^(3/2:ℝ)/2) ≤ 2*C := statopia_math_node_3881909473_03823d77.2
  have native_cross_statopia_math_node_4105825865_994503f7 : ∀ (d : ℕ) (hd : 1 ≤ d) (ℓ : Fin d → ℕ) (k : Fin d) (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
    
    (∀ x : ℝ, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
        - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0
        = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|) ∧
    
    (∀ x : ℝ, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x
        = max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|)) ∧
    (∀ x : ℝ, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg ≤ x → x ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
              - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0) ∧
    (∀ x : ℝ, x ∉ Set.Icc (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x = 0) ∧
    (∀ x : ℝ, x ∉ Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
            - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0 ≤ 0) ∧
    
    (∀ x : ℝ, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x) ∧
    (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2) ∧
    ({x : ℝ | PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x > 0}
        = Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos)) ∧
    
    Continuous (fun x : ℝ => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x) ∧
    
    (∀ x : ℝ, ∀ b b' : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x > 0 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b' x > 0 → b = b') ∧
    (∀ b b' : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), b ≠ b' → (b : ℕ) % 2 = (b' : ℕ) % 2 →
        Disjoint (Set.Ioo (((b : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((b : ℕ) : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))
          (Set.Ioo (((b' : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((b' : ℕ) : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))) := by
    exact statopia_math_node_1697526779_66a5f775.2.2.2.2.1
  have native_cross_statopia_math_node_223618666_151d41a5 : ∀ (d : ℕ) (hd : 2 ≤ d)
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
    (∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      Y γ ((n : ℕ) + 1) x =
        Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) *
          ∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
            if (b : ℕ) ≤ (n : ℕ) ∧ (b : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x else 0) ∧
    (∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      0 ≤ Y γ ((n : ℕ) + 1) x ∧
        Y γ ((n : ℕ) + 1) x ≤ Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2) ∧
    (∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
      (a : ℕ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k < x →
        x < ((a : ℕ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k →
          Y γ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) x =
            if (a : ℕ) % 2 = (γ : ℕ) then Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x else 0) ∧
    (∀ (γ : Fin 2) (b : ℕ), b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k → Y γ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) = 0) := by
    exact statopia_math_node_1697526779_66a5f775.2.2.2.2.2.1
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
        0 ≤ Pprof ab y ∧ Pprof ab y ≤ A ∧ 0 ≤ Nprof ab y ∧ Nprof ab y ≤ A)) := by
    exact statopia_math_node_531190464_06763d63.1
  have native_cross_statopia_math_node_3270605029_1e5f7fee : ∀ (d : ℕ) (hd : 2 ≤ d) (A : ℝ) (hA : 0 < A) (B : Fin d → ℝ) (hB : ∀ k, 0 < B k),
    let Sd : ℕ := 2 ^ d + 3 * d - 2
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let Eta := (k : TI) → Fin 2
    ∀ (e : Fin Sd ≃ (Eta × Fin 2) ⊕ (TI × Fin 2) ⊕ Fin d)
      (idx : Fin (2 ^ d) ≃ (Eta × Fin 2))
      (Nmat : Matrix (Fin (2 ^ d * d)) (Fin Sd) ℝ),
      (∀ (r : Fin (2 ^ d * d)) (c1 : Fin Sd),
        let p : Fin (2 ^ d) × Fin d := finProdFinEquiv.symm r
        let cop : Fin (2 ^ d) := p.1
        let slot : Fin d := p.2
        Nmat r c1 =
          (if h0 : (slot : ℕ) = 0 then
            (if c1 = e.symm (Sum.inl (idx cop)) then A⁻¹ else 0)
          else
            (if c1 = e.symm (Sum.inr (Sum.inl
                (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                 (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
             then (B slot)⁻¹ else 0))) →
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat ≤
        max A⁻¹ (Real.rpow (2 : ℝ) (((d : ℝ) - 1) / 2) *
          (⨆ k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d}, (B k.1)⁻¹)) := by
    exact statopia_math_node_531190464_06763d63.2.2.1
  have native_cross_statopia_math_node_3035123352_0e5b214c : ∀ (d : ℕ) (hd : 2 ≤ d) (A : ℝ) (hA : 0 ≤ A)
    (M : Matrix (Fin 1) (Fin (2 ^ d)) ℝ)
    (hM : ∀ j : Fin (2 ^ d), M 0 j = A ∨ M 0 j = -A),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M = A * Real.rpow 2 ((d : ℝ) / 2) := by
    exact statopia_math_node_531190464_06763d63.2.2.2.1
  have native_cross_statopia_math_node_106899788_4abd7175 : ∀ (d : ℕ) (hd : 2 ≤ d) (ell : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k), |c a| ≤ A),
    let i0 : Fin d := ⟨0, by omega⟩
    let Kp : ℕ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i0
    let TI := {k : Fin d // k ≠ i0}
    let TB := (k : TI) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1)
    let Eta := (k : TI) → Fin 2
    let cell : Fin Kp → TB → (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k) :=
      fun b ab k => if h : k = i0 then h.symm ▸ b else ab ⟨k, h⟩
    let cs : TB → Fin Kp → ℝ := fun ab b => c (cell b ab)
    let chi : TB → Eta := fun ab k => ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    let Rfun : TB → (Fin d → ℝ) → ℝ := fun ab x =>
      ∑ k : TI, (A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0
    let mfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      ∑ k : TI, (|cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1) * max ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.1 - x k.1) 0
    let qfun : TB → Fin Kp → (Fin d → ℝ) → ℝ := fun ab b x =>
      (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) *
        max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0|)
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
    let pre : TI → ℕ := fun k =>
      ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.1
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let ops : List (ℕ × Option (Fin Kp)) :=
      (List.range Nblk).flatMap
        (fun i => (i, (none : Option (Fin Kp))) :: (List.finRange Kp).map (fun b => (i, some b)))
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St := fun st p =>
      match p.2 with
      | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
      | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b)
    let Pterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).1
    let Nterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).2
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan d ell)
      (hin : Theta.dim 0 = d) (hout : Theta.dim (Theta.depth + 1) = 2 ^ d + 3 * d - 2),
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ 2 ^ d + 4 * d - 1) ∧
        (∃ e : Fin (2 ^ d + 3 * d - 2) ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d),
          (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (xi : Eta) (sigma : Fin 2),
            Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                (Fin.cast hout.symm (e.symm (Sum.inl (xi, sigma)))) =
              (if (sigma : ℕ) = 0 then Pterm x xi else Nterm x xi)) ∧
          (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (k : TI) (gam : Fin 2),
            Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) =
              Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k.val) (1 / 2) *
                (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k.val),
                  if (b : ℕ) % 2 = (gam : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k.val b (x k.val) else 0)) ∧
          (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d,
            Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k)) ∧
        (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤
          (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) *
            (∏ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
              Real.sqrt (1 + 4 * (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i0) ^ 2 +
                ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, (c a) ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k) ^ 2)) *
            (1 + ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, A ^ 2 / (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k) ^ 2) ^
              (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) := by
    exact statopia_math_node_2155543180_df103789
  have zero_generic_coupled_scanner : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A C : ℝ)
    (hC : 1 ≤ C) (hc : ∀ a, |c a| ≤ A)
    (hSq : ∀ q : Fin d, A^2 ≤ C^2 * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ q)^2 * ∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)
    (Y : Fin d → Fin 2 → (Fin d → ℝ) → ℝ)
    
    (hy1 : ∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (gamma : Fin 2) (x : Fin d → ℝ),
      x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → 0 ≤ Y k gamma x ∧ Y k gamma x ≤ Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) / 2)
    
    (hy2 : ∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : Fin d → ℝ),
      (a : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k < x k →
        x k < ((a : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k →
          Y k ⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ x =
              Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a (x k) ∧
            Y k ⟨1 - (a : ℕ) % 2,
              (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ x = 0)
    
    (hy3 : ∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (gamma : Fin 2) (b : ℕ), b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k →
      ∀ x : Fin d → ℝ, x k = (b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k → Y k gamma x = 0)
    (hA : 0 < A),
    let F : (Fin d → ℝ) → ℝ := fun x =>
      ∑ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
        (((2:ℝ)^d / ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) * c a) * ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k (a k) (x k);
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let Eta := (k : TI) → Fin 2
    let B : Fin d → ℝ := fun k => Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) / 2
    let Sd : ℕ := 2 ^ d + 3 * d - 2
    let Gnet : ℝ := Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C ^ 2 / 2)
    let Gscan : ℝ := Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C) * Gnet
    ∃ (P N : (Fin d → ℝ) → Eta → ℝ) (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
      (hdepth : Theta.depth = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan d ℓ) (hin : Theta.dim 0 = d)
      (hout : Theta.dim (Theta.depth + 1) = Sd)
      (e : Fin Sd ≃ (Eta × Fin 2) ⊕ ((TI × Fin 2) ⊕ Fin d)),
      
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ 2 ^ d + 4 * d - 1) ∧
      
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ Gnet ∧
      
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (xi : Eta) (sigma : Fin 2),
        Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm (e.symm (Sum.inl (xi, sigma)))) =
          (if (sigma : ℕ) = 0 then P x xi else N x xi)) ∧
      
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ (k : TI) (gam : Fin 2),
        Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (k, gam))))) =
          Y k.1 gam x) ∧
      
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ k : Fin d,
        Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr k)))) = x k) ∧
      
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ xi : Eta,
        0 ≤ P x xi ∧ P x xi ≤ A ∧ 0 ≤ N x xi ∧ N x xi ≤ A) ∧
      
      (∀ k : TI, A / B k.1 ≤ 2 * C) ∧
      
      (∃ (idx : Fin (2 ^ d) ≃ (Eta × Fin 2))
          (Nmat : Matrix (Fin (2 ^ d * d)) (Fin Sd) ℝ),
        (∀ (r : Fin (2 ^ d * d)) (c1 : Fin Sd),
          let p : Fin (2 ^ d) × Fin d := finProdFinEquiv.symm r
          let cop : Fin (2 ^ d) := p.1
          let slot : Fin d := p.2
          Nmat r c1 =
            (if h0 : (slot : ℕ) = 0 then
              (if c1 = e.symm (Sum.inl (idx cop)) then A⁻¹ else 0)
            else
              (if c1 = e.symm (Sum.inr (Sum.inl
                  (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                    (idx cop).1
                      ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
                then (B slot)⁻¹ else 0))) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat *
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
              A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) ≤
          Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat *
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
              A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) ≤ Gscan) ∧
      
      (∀ (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        F x =
          A * (∑ xi : Eta,
            ((P x xi / A) * (∏ k : TI, (Y k.1 (xi k) x / B k.1)) -
              (N x xi / A) * (∏ k : TI, (Y k.1 (xi k) x / B k.1))))) := by
    intro d hd ℓ c A C hC hc hSq Y hy1 hy2 hy3 hA
    dsimp only
    have hd0 : 0 < d := by omega
    let i0 : Fin d := ⟨0, hd0⟩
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
    let pre : TI → ℕ := fun k =>
      ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k'.1
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1, Nat.mod_lt _ (by simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1
    let init : St × St := (fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ))
    let ops : List (ℕ × Option (Fin Kp)) :=
      (List.range Nblk).flatMap
        (fun i => (i, (none : Option (Fin Kp))) :: (List.finRange Kp).map (fun b => (i, some b)))
    let oneStep : St × St → (ℕ × Option (Fin Kp)) → St × St := fun st p =>
      match p.2 with
      | none => (reset st.1 (dec p.1), reset st.2 (dec p.1))
      | some b => (insP st.1 (dec p.1) b, insN st.2 (dec p.1) b)
    let Pterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).1
    let Nterm : (Fin d → ℝ) → Eta → ℝ := (ops.foldl oneStep init).2
    obtain ⟨Theta, hdepth, hin, hout, hwidth, rest⟩ :=
      native_cross_statopia_math_node_106899788_4abd7175 d hd ℓ (c) (A) (le_of_lt hA) hc
    obtain ⟨e, hcoordP, hcoordG, hcoordX⟩ := rest.1
    have hsplit := rest.2
    obtain ⟨hcont, hstage, hterm, hprof, hprofR⟩ :=
      native_cross_statopia_math_node_408083038_222cbc2d d hd ℓ (c) (A) (le_of_lt hA) hc
    have hmeshpos0 : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := fun k => by
      have hpos : (0 : ℝ) < (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k : ℝ) := by
        have h := Nat.two_pow_pos (ℓ k)
        exact_mod_cast h
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh]
      exact inv_pos.mpr hpos
    have hKh : ∀ k : Fin d, (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k = 1 := fun k => by
      have hpos : (0 : ℝ) < (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k : ℝ) := by
        have h := Nat.two_pow_pos (ℓ k)
        exact_mod_cast h
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh]
      exact mul_inv_cancel₀ (ne_of_gt hpos)
    have hcell : ∀ (k : Fin d) (y : ℝ), y ∈ Set.Icc (0 : ℝ) 1 →
        (∃ b : ℕ, b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k ∧ y = (b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ∨
          ∃ a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), (a : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k < y ∧ y < ((a : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
      intro k y hy
      obtain ⟨hy0, hy1⟩ := hy
      have hh : (0 : ℝ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := hmeshpos0 k
      have hex : ∃ b : ℕ, y < ((b : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
        refine ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k, ?_⟩
        have hk := hKh k
        nlinarith [hy1, hh, hk]
      set b0 : ℕ := Nat.find hex with hb0def
      have hspec : y < ((b0 : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
        rw [hb0def]
        exact Nat.find_spec hex
      have hmin : ∀ m : ℕ, m < b0 → y ≥ ((m : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
        intro m hm
        rw [hb0def] at hm
        exact not_lt.mp (Nat.find_min hex hm)
      have hble : (b0 : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ≤ y := by
        rcases Nat.eq_zero_or_pos b0 with h | h
        · rw [h]
          simp only [Nat.cast_zero, zero_mul]
          linarith
        · have hprev := hmin (b0 - 1) (by omega)
          have hcast : ((b0 - 1 : ℕ) : ℝ) + 1 = (b0 : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ b0)]
            norm_num
          rw [← hcast]
          exact hprev
      have hbK : b0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
        have h1 : (b0 : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ≤ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
          rw [hKh k]
          linarith
        have h2 : (b0 : ℝ) ≤ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k : ℝ) := by nlinarith [h1, hh]
        exact_mod_cast h2
      rcases eq_or_ne y ((b0 : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) with heq | hne
      · exact Or.inl ⟨b0, hbK, heq⟩
      · have hlt : b0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
          rcases lt_or_eq_of_le hbK with h | h
          · exact h
          · exfalso
            have hKm := hKh k
            rw [← h] at hKm
            rw [hKm] at hble
            have hyeq : y = 1 := le_antisymm hy1 hble
            exact hne (by rw [hyeq]; exact hKm.symm)
        exact Or.inr ⟨⟨b0, hlt⟩, lt_of_le_of_ne hble (Ne.symm hne), hspec⟩
    have htent0 : ∀ (k : Fin d) (b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (z : ℝ),
        z ∉ Set.Ioo ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (((b : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b z = 0 := by
      intro k b z hz
      obtain ⟨-, -, -, -, -, hnonneg, -, hposset, -, -, -⟩ :=
        native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ k b
      refine le_antisymm ?_ (hnonneg z)
      by_contra hcon
      apply hz
      have hmem : z ∈ {w : ℝ | PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b w > 0} := lt_of_not_ge hcon
      rw [hposset] at hmem
      simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord] using hmem
    have htentz : ∀ (k : Fin d) (b b' : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (z : ℝ),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b' z > 0 → b ≠ b' → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b z = 0 := by
      intro k b b' z hb' hne
      obtain ⟨-, -, -, -, -, hnonneg, -, -, -, huniq, -⟩ :=
        native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ k b
      refine le_antisymm ?_ (hnonneg z)
      by_contra hcon
      exact hne (huniq z b b' (lt_of_not_ge hcon) hb')
    have hYsum : ∀ (k : TI) (gam : Fin 2) (x : Fin d → ℝ), x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        Y k.1 gam x = Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (1 / 2) *
          (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1),
            if (b : ℕ) % 2 = (gam : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.1 b (x k.1) else 0) := by
      intro k gam x hx
      have hk : k.1 ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d := by
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail, Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : (k.1 : ℕ) ≠ 0 := by
          intro h0
          exact k.2 (Fin.ext h0)
        omega
      rcases hcell k.1 (x k.1) (hx k.1) with ⟨b, hbK, hbeq⟩ | ⟨a, ha1, ha2⟩
      · have hYz : Y k.1 gam x = 0 := hy3 k.1 hk gam b hbK x hbeq
        have hsum0 : (∑ b' : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1),
            if (b' : ℕ) % 2 = (gam : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.1 b' (x k.1) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro b' _
          by_cases hc : (b' : ℕ) % 2 = (gam : ℕ)
          · simp only [hc, if_true]
            apply htent0 k.1 b' (x k.1)
            intro hmem
            rw [hbeq] at hmem
            obtain ⟨h1, h2⟩ := hmem
            have hb1 : (b' : ℝ) < (b : ℝ) := by nlinarith [h1, hmeshpos0 k.1]
            have hb2 : (b : ℝ) < (b' : ℝ) + 1 := by nlinarith [h2, hmeshpos0 k.1]
            have hb1' : b' < b := by exact_mod_cast hb1
            have hb2' : b < b' + 1 := by exact_mod_cast hb2
            omega
          · simp only [hc, if_false]
        rw [hYz, hsum0, mul_zero]
      · have hYp := (hy2 k.1 hk a x ha1 ha2).1
        have hYn := (hy2 k.1 hk a x ha1 ha2).2
        have hpos : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.1 a (x k.1) > 0 := by
          obtain ⟨-, -, -, -, -, -, -, hposset, -, -, -⟩ :=
            native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ k.1 a
          have hmem : x k.1 ∈ {w : ℝ | PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.1 a w > 0} := by
            rw [hposset]
            simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord] using
              (show x k.1 ∈ Set.Ioo ((a : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (((a : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1)
                from ⟨ha1, ha2⟩)
          exact hmem
        have hsum_eq : (∑ b' : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1),
            if (b' : ℕ) % 2 = (gam : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.1 b' (x k.1) else 0)
            = (if (a : ℕ) % 2 = (gam : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.1 a (x k.1) else 0) := by
          refine Finset.sum_eq_single a ?_ ?_
          · intro b' _ hba
            by_cases hc : (b' : ℕ) % 2 = (gam : ℕ)
            · simp only [hc, if_true]
              exact htentz k.1 b' a (x k.1) hpos hba
            · simp only [hc, if_false]
          · intro ha
            exact absurd (Finset.mem_univ a) ha
        rw [hsum_eq]
        by_cases hc : (a : ℕ) % 2 = (gam : ℕ)
        · simp only [hc, if_true]
          have hfin2 : gam =
              ⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ :=
            Fin.ext (by simp only; exact hc.symm)
          rw [hfin2]
          exact hYp
        · simp only [hc, if_false, mul_zero]
          have hfin3 : gam = ⟨1 - (a : ℕ) % 2,
              (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ := by
            apply Fin.ext
            simp only
            have h2 := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)
            have hg := gam.isLt
            omega
          rw [hfin3]
          exact hYn
    have hmeshle : ∀ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k ≤ 1 := by
      intro k
      have hK : (1:ℝ) ≤ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k : ℝ) := by exact_mod_cast Nat.one_le_two_pow (n:=ℓ k)
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh]
      simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hK
    have hratio : ∀ k : TI, A / ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) ^ (3 / 2 : ℝ) / 2) ≤ 2 * C :=
      fun k => zero_generic_scanner_normalization_ratio d (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ) hmeshpos0 hmeshle
        A C hA.le (by linarith) hSq k.1
    have hbud := zero_generic_scanner_quadratic_budget d (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ)
      (fun k => Nat.two_pow_pos (ℓ k)) hmeshpos0 hKh c A C hA.le hc hSq
    have hGnet : Theta.splitNormProduct ≤
        Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C ^ 2 / 2) :=
      le_trans hsplit (zero_generic_scanner_norm d hd (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ)
        (fun k => Nat.two_pow_pos (ℓ k)) hmeshpos0 hKh c A C hbud.1 hbud.2)
    refine ⟨fun x xi => Pterm x xi, fun x xi => Nterm x xi, Theta, hdepth, hin, hout, e,
      hwidth, ?_, hcoordP, ?_, hcoordX, ?_, ?_, ?_, ?_⟩
    · exact hGnet
    · intro x hx k gam
      rw [hcoordG x hx k gam, hYsum k gam x hx]
    · exact fun x hx xi => hterm xi x hx
    · exact hratio
    · have hcard : Fintype.card (Eta × Fin 2) = 2 ^ d := by
        have e1 : (Eta × Fin 2) ≃ (Fin d → Fin 2) :=
          { toFun := fun p k => if h : k = i0 then p.2 else p.1 ⟨k, h⟩
            invFun := fun g => (fun k => g k.1, g i0)
            left_inv := by
              intro p
              refine Prod.ext ?_ ?_
              · funext k
                exact dif_neg k.2
              · simp
            right_inv := by
              intro g
              funext k
              by_cases h : k = i0
              · simp [h]
              · simp [h] }
        calc Fintype.card (Eta × Fin 2) = Fintype.card (Fin d → Fin 2) := Fintype.card_congr e1
          _ = 2 ^ d := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      let idx : Fin (2 ^ d) ≃ (Eta × Fin 2) :=
        (finCongr hcard).symm.trans (Fintype.equivFin (Eta × Fin 2)).symm
      let Nmat : Matrix (Fin (2 ^ d * d)) (Fin (2 ^ d + 3 * d - 2)) ℝ := fun r c1 =>
        (let p : Fin (2 ^ d) × Fin d := finProdFinEquiv.symm r
         let cop : Fin (2 ^ d) := p.1
         let slot : Fin d := p.2
         if h0 : (slot : ℕ) = 0 then
           (if c1 = e.symm (Sum.inl (idx cop)) then (A)⁻¹ else 0)
         else
           (if c1 = e.symm (Sum.inr (Sum.inl
               (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                 (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
             then (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ slot) (3 / 2) / 2)⁻¹ else 0))
      have hentry : ∀ (r : Fin (2 ^ d * d)) (c1 : Fin (2 ^ d + 3 * d - 2)),
          Nmat r c1 =
            (let p : Fin (2 ^ d) × Fin d := finProdFinEquiv.symm r
             let cop : Fin (2 ^ d) := p.1
             let slot : Fin d := p.2
             if h0 : (slot : ℕ) = 0 then
               (if c1 = e.symm (Sum.inl (idx cop)) then (A)⁻¹ else 0)
             else
               (if c1 = e.symm (Sum.inr (Sum.inl
                   (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                     (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
                 then (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ slot) (3 / 2) / 2)⁻¹ else 0)) := by
        intro r c1
        rfl
      let Rmat : Matrix (Fin 1) (Fin (2 ^ d)) ℝ :=
        fun _ cop => A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)
      have hNmat : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat ≤
          max (A)⁻¹ (Real.rpow 2 (((d : ℝ) - 1) / 2) *
            (⨆ k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d},
              ((Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (3 / 2) / 2))⁻¹)) :=
        native_cross_statopia_math_node_3270605029_1e5f7fee d hd (A) hA
          (fun k => Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) / 2)
          (fun k => div_pos (Real.rpow_pos_of_pos (hmeshpos0 k) (3 / 2)) two_pos)
          e idx Nmat (by
            intro r c1
            exact hentry r c1)
      have hRmat : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Rmat = A * Real.rpow 2 ((d : ℝ) / 2) :=
        native_cross_statopia_math_node_3035123352_0e5b214c d hd (A) (le_of_lt hA) Rmat
          (fun j => by
            simp only [Rmat]
            by_cases h : ((idx j).2 : ℕ) = 0
            · exact Or.inl (by rw [if_pos h, mul_one])
            · exact Or.inr (by rw [if_neg h]; ring))
      have hAn : (⨆ k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d},
          ((Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (3 / 2) / 2))⁻¹) ≤ 2 * C * (A)⁻¹ := by
        haveI : Nonempty {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d} :=
          ⟨⟨⟨1, by omega⟩, by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail]⟩⟩
        apply ciSup_le
        intro k
        have hkne : k.1 ≠ i0 := by
          intro h
          have hpos : 0 < (k.1 : ℕ) := (Finset.mem_filter.mp k.2).2
          rw [h] at hpos
          have hzero : (i0 : ℕ) = 0 := rfl
          rw [hzero] at hpos
          omega
        have hfin : ((Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (3 / 2) / 2))⁻¹ * A ≤ 2 * C := by
          conv_lhs => rw [mul_comm]
          exact hratio ⟨k.1, hkne⟩
        calc ((Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (3 / 2) / 2))⁻¹
            = ((Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (3 / 2) / 2))⁻¹ * A * (A)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hA), mul_one]
          _ ≤ (2 * C) * (A)⁻¹ :=
                mul_le_mul_of_nonneg_right hfin (le_of_lt (inv_pos.mpr hA))
      have hC1 : (1 : ℝ) ≤ 2*C := by linarith
      have hC2 : (2 : ℝ) ≤ 2*C := by linarith
      have hRpos : (0 : ℝ) < Real.rpow 2 (((d : ℝ) - 1) / 2) :=
        Real.rpow_pos_of_pos (by norm_num) (((d : ℝ) - 1) / 2)
      have hQpos : (0 : ℝ) < Real.rpow 2 ((d : ℝ) / 2) :=
        Real.rpow_pos_of_pos (by norm_num) ((d : ℝ) / 2)
      have hQle : Real.rpow 2 ((d : ℝ) / 2) ≤
          Real.rpow 2 ((d : ℝ) - 1 / 2) * (2 * C) := by
        have hmono : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) - 1 / 2 + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
        have hsplit : (2 : ℝ) ^ ((d : ℝ) - 1 / 2 + 1) = (2 : ℝ) ^ ((d : ℝ) - 1 / 2) * 2 := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        rw [hsplit] at hmono
        have hRpos2 : (0 : ℝ) < Real.rpow 2 ((d : ℝ) - 1 / 2) :=
          Real.rpow_pos_of_pos (by norm_num) ((d : ℝ) - 1 / 2)
        exact le_trans hmono (mul_le_mul_of_nonneg_left hC2 (le_of_lt hRpos2))
      have hPQ : Real.rpow 2 (((d : ℝ) - 1) / 2) * Real.rpow 2 ((d : ℝ) / 2)
          = Real.rpow 2 ((d : ℝ) - 1 / 2) := by
        have h := Real.rpow_add (show (0 : ℝ) < 2 by norm_num)
          (((d : ℝ) - 1) / 2) ((d : ℝ) / 2)
        have h2 : ((d : ℝ) - 1) / 2 + (d : ℝ) / 2 = (d : ℝ) - 1 / 2 := by ring
        rw [h2] at h
        exact h.symm
      have hN0 : (0 : ℝ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat := by
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm]
        exact norm_nonneg _
      have hR0 : (0 : ℝ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
          A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) := by
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm]
        exact norm_nonneg _
      have hprod : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
          A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) ≤
          Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C) := by
        have hRmat' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
            A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) =
            A * Real.rpow 2 ((d : ℝ) / 2) := hRmat
        rw [hRmat']
        have hAQ : (0 : ℝ) ≤ A * Real.rpow 2 ((d : ℝ) / 2) :=
          mul_nonneg (le_of_lt hA) (le_of_lt hQpos)
        have hmaxC : max 1 (2 * C) = 2 * C := max_eq_right hC1
        have hb1 : (A)⁻¹ * (A * Real.rpow 2 ((d : ℝ) / 2)) ≤
            Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C) := by
          have heq : (A)⁻¹ * (A * Real.rpow 2 ((d : ℝ) / 2)) =
              Real.rpow 2 ((d : ℝ) / 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hA), one_mul]
          rw [heq, hmaxC]
          exact hQle
        have hb2 : (Real.rpow 2 (((d : ℝ) - 1) / 2) *
              (⨆ k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d},
                ((Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (3 / 2) / 2))⁻¹)) *
              (A * Real.rpow 2 ((d : ℝ) / 2)) ≤
            Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C) := by
          rw [hmaxC]
          have hstep : (Real.rpow 2 (((d : ℝ) - 1) / 2) *
                (⨆ k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d},
                  ((Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (3 / 2) / 2))⁻¹)) *
                (A * Real.rpow 2 ((d : ℝ) / 2))
              ≤ (Real.rpow 2 (((d : ℝ) - 1) / 2) * (2 * C * (A)⁻¹)) *
                  (A * Real.rpow 2 ((d : ℝ) / 2)) := by
            apply mul_le_mul_of_nonneg_right _ hAQ
            exact mul_le_mul_of_nonneg_left hAn (le_of_lt hRpos)
          refine le_trans hstep ?_
          have hAlg : (Real.rpow 2 (((d : ℝ) - 1) / 2) * (2 * C * (A)⁻¹)) *
                (A * Real.rpow 2 ((d : ℝ) / 2))
              = Real.rpow 2 (((d : ℝ) - 1) / 2) * Real.rpow 2 ((d : ℝ) / 2) * (2 * C) := by
            calc (Real.rpow 2 (((d : ℝ) - 1) / 2) * (2 * C * (A)⁻¹)) *
                  (A * Real.rpow 2 ((d : ℝ) / 2))
                = (Real.rpow 2 (((d : ℝ) - 1) / 2) * (2 * C)) *
                    ((A)⁻¹ * (A * Real.rpow 2 ((d : ℝ) / 2))) := by ring
              _ = (Real.rpow 2 (((d : ℝ) - 1) / 2) * (2 * C)) * Real.rpow 2 ((d : ℝ) / 2) := by
                  rw [show (A)⁻¹ * (A * Real.rpow 2 ((d : ℝ) / 2))
                        = Real.rpow 2 ((d : ℝ) / 2) from by
                    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hA), one_mul]]
              _ = Real.rpow 2 (((d : ℝ) - 1) / 2) * Real.rpow 2 ((d : ℝ) / 2) * (2 * C) := by ring
          rw [hAlg]
          exact le_of_eq (by rw [hPQ])
        have hmaxstep : max (A)⁻¹ (Real.rpow 2 (((d : ℝ) - 1) / 2) *
              (⨆ k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d},
                ((Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (3 / 2) / 2))⁻¹)) *
              (A * Real.rpow 2 ((d : ℝ) / 2)) ≤
            Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C) := by
          rcases le_total (A)⁻¹ (Real.rpow 2 (((d : ℝ) - 1) / 2) *
              (⨆ k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d},
                ((Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (3 / 2) / 2))⁻¹)) with hle | hle
          · rw [max_eq_right hle]
            exact hb2
          · rw [max_eq_left hle]
            exact hb1
        exact le_trans (mul_le_mul_of_nonneg_right hNmat hAQ) hmaxstep
      have hGscan : Theta.splitNormProduct * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat *
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
            A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) ≤
          Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C) *
            Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C ^ 2 / 2) := by
        have h1 : Theta.splitNormProduct * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat *
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
              A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)) =
            Theta.splitNormProduct * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat *
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
                A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1))) := by ring
        rw [h1]
        calc Theta.splitNormProduct * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat *
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_ : Fin 1) (cop : Fin (2 ^ d)) =>
                A * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)))
            ≤ Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C ^ 2 / 2) *
                (Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C)) :=
              mul_le_mul hGnet hprod (mul_nonneg hN0 hR0) (le_of_lt (Real.exp_pos _))
          _ = Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C) *
                Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C ^ 2 / 2) :=
              by ring
      refine ⟨idx, Nmat, ?_, ?_, ?_⟩
      · intro r c1
        exact hentry r c1
      · exact hprod
      · exact hGscan
    · intro x hx
      let Yst : TI → Fin 2 → ℕ → ℝ → ℝ := fun k gamma =>
        Nat.rec (fun (_ : ℝ) => (0 : ℝ))
          (fun (m : ℕ) (rec : ℝ → ℝ) (y : ℝ) =>
            if (m : ℕ) % 2 = (gamma : ℕ) then
              max (rec y) (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (1 / 2) *
                (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 / 2 -
                  max (y - (if h : m < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.1 ⟨m, h⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero
                    else 0)) 0 -
                  max ((if h : m < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.1 ⟨m, h⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero
                    else 0) - y) 0))
            else rec y)
      have hYst0 : ∀ (k : TI) (gamma : Fin 2) (y : ℝ), Yst k gamma 0 y = 0 := by
        intro k gamma y
        simp only [Yst]
        rfl
      have hYststep : ∀ (k : TI) (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)) (gamma : Fin 2) (y : ℝ),
          Yst k gamma ((n : ℕ) + 1) y =
            if (n : ℕ) % 2 = (gamma : ℕ) then
              max (Yst k gamma (n : ℕ) y)
                (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (1 / 2) *
                  (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1 / 2 - max (y - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.1 n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
                    - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.1 n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - y) 0))
            else Yst k gamma (n : ℕ) y := by
        intro k n gamma y
        simp only [Yst]
        rw [dif_pos n.isLt]
      have hterm : ∀ (k : TI) (gamma : Fin 2) (y : ℝ),
          Yst k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) y =
            Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (1 / 2) *
              (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1),
                if (b : ℕ) % 2 = (gamma : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.1 b y else 0) := by
        intro k gamma y
        obtain ⟨h151, -, -, -⟩ :=
          native_cross_statopia_math_node_223618666_151d41a5 d hd ℓ k.1 (Yst k) (hYst0 k) (hYststep k)
        have hK1 : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1 := Nat.two_pow_pos (ℓ k.1)
        have h151' := h151 ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1 - 1, by omega⟩ gamma y
        have hval : (⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1 - 1, by omega⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)).val = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1 - 1 := rfl
        rw [hval, Nat.sub_add_cancel (by omega : 1 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1)] at h151'
        rw [h151']
        congr 1
        apply Finset.sum_congr rfl
        intro b _
        have hb : (b : ℕ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1 - 1 := by have := b.isLt; omega
        simp only [hb, true_and]
      have hbridge : ∀ (k : TI) (gamma : Fin 2) (z : Fin d → ℝ), z ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
          Yst k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) (z k.1) = Y k.1 gamma z := by
        intro k gamma z hz
        rw [hterm k gamma (z k.1), hYsum k gamma z hz]
      have hBk : ∀ k : Fin d,
          Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k = Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) := by
        intro k
        have h1 : (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ (1 / 2 + 1 : ℝ) =
            (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ (1 / 2 : ℝ) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ^ (1 : ℝ) :=
          Real.rpow_add (hmeshpos0 k) (1 / 2) 1
        rw [Real.rpow_one] at h1
        have h2 : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
        rw [h2] at h1
        exact h1.symm
      obtain ⟨-, hDn, -⟩ := zero_generic_terminal_product d hd ℓ c A hA.le hc Yst hYst0 hYststep
      obtain ⟨hDelta, -, -⟩ := hDn hA
      have hbr : ∀ (k : TI) (gamma : Fin 2),
          Yst k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.1) (x k.1) = Y k.1 gamma x :=
        fun k gamma => hbridge k gamma x hx
      have hDelta' := hDelta x hx
      dsimp only at hDelta'
      rw [hDelta']
      simp only [hbr, hBk]
      rfl
  exact zero_generic_coupled_scanner
  /- @proof-region region.target-node.session.be3836c9808813f2 end -/

end

end Statlib.Imported

