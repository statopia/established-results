import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1697526779_66a5f775_786fe9ac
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
open scoped Matrix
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
theorem statopia_math_node_531190464_06763d63 : (∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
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
        0 ≤ Pprof ab y ∧ Pprof ab y ≤ A ∧ 0 ≤ Nprof ab y ∧ Nprof ab y ≤ A))) ∧
(∀ (d : ℕ) (hd : 2 ≤ d) (A : ℝ) (hA : 0 < A) (B : Fin d → ℝ) (hB : ∀ k, 0 < B k)
    (e : Fin (2 ^ d + 3 * d - 2) ≃
      ((({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2) ⊕
        (({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) × Fin 2) ⊕ Fin d)
    (idx : Fin (2 ^ d) ≃
      ((({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2)),
    let col : Fin (2 ^ d * d) → Fin (2 ^ d + 3 * d - 2) := fun r =>
      let p : Fin (2 ^ d) × Fin d := (finProdFinEquiv (m := 2 ^ d) (n := d)).symm r
      let cop : Fin (2 ^ d) := p.1
      let slot : Fin d := p.2
      if h0 : (slot : ℕ) = 0 then e.symm (Sum.inl (idx cop))
      else
        e.symm
          (Sum.inr
            (Sum.inl
              (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
    let val : Fin (2 ^ d * d) → ℝ := fun r =>
      let p : Fin (2 ^ d) × Fin d := (finProdFinEquiv (m := 2 ^ d) (n := d)).symm r
      let slot : Fin d := p.2
      if h0 : (slot : ℕ) = 0 then A⁻¹ else (B slot)⁻¹
    let M : ℝ :=
      max A⁻¹
        (Real.rpow (2 : ℝ) (((d : ℝ) - 1) / 2) *
          (⨆ k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d}, (B k.1)⁻¹))
    ∀ c : Fin (2 ^ d + 3 * d - 2),
      ∑ r ∈ Finset.univ.filter (fun r => col r = c), (val r) ^ 2 ≤ M ^ 2) ∧
(∀ (d : ℕ) (hd : 2 ≤ d) (A : ℝ) (hA : 0 < A) (B : Fin d → ℝ) (hB : ∀ k, 0 < B k),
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
          (⨆ k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d}, (B k.1)⁻¹))) ∧
(∀ (d : ℕ) (hd : 2 ≤ d) (A : ℝ) (hA : 0 ≤ A)
    (M : Matrix (Fin 1) (Fin (2 ^ d)) ℝ)
    (hM : ∀ j : Fin (2 ^ d), M 0 j = A ∨ M 0 j = -A),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M = A * Real.rpow 2 ((d : ℝ) / 2)) ∧
(∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ) (i0 : Fin d) (hi0 : (i0 : ℕ) = 0)
    (W M : ℕ) (hW : 5 ≤ W) (hWM : W + 3 ≤ M)
    (e : Fin W ≃ (((({k : Fin d // k ≠ i0}) → Fin 2) × Fin 2) ⊕
        ((({k : Fin d // k ≠ i0}) × Fin 2) ⊕ Fin d)))
    (hcompose : ∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
        (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0),
      ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
        (hin : Theta.dim 0 = Theta1.dim 0)
        (hmid : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
        (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
        (∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j) ∧
        (∀ t : ℕ, t ≤ Theta2.depth → Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1)) ∧
        (∀ j : ℕ, j ≤ Theta.depth + 1 →
          Theta.dim j ≤ max ((Finset.range (Theta1.depth + 2)).sup Theta1.dim)
            ((Finset.range (Theta2.depth + 2)).sup Theta2.dim)) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2 ∧
        (∀ (x : Fin (Theta1.dim 0) → ℝ) (i : Fin (Theta2.dim (Theta2.depth + 1))),
          Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            Theta2.eval (fun q : Fin (Theta2.dim 0) =>
              Theta1.eval x (Fin.cast h12.symm q)) i))
    (hstep : ∀ (k : {k : Fin d // k ≠ i0}) (b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val)) (gam : Fin 2),
      (gam : ℕ) = (b : ℕ) % 2 →
      ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Theta.dim 0 = W) (hout : Theta.dim (Theta.depth + 1) = W),
        Theta.depth = 2 ∧
        (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ M) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) ∧
        ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
          u (e.symm (Sum.inr (Sum.inr k.val))) ∈ Set.Icc (0 : ℝ) 1 →
          ∀ i : Fin W,
            Theta.eval (fun j : Fin (Theta.dim 0) => u (Fin.cast h0 j))
                (Fin.cast hout.symm i) =
              if i = e.symm (Sum.inr (Sum.inl (k, gam))) then
                max (u (e.symm (Sum.inr (Sum.inl (k, gam)))))
                  (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (e.symm (Sum.inr (Sum.inr k.val)))))
              else u i),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Theta.dim 0 = W) (hout : Theta.dim (Theta.depth + 1) = W),
      Theta.depth = 2 * (∑ k : {k : Fin d // k ≠ i0}, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ M) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤
        ∏ k : {k : Fin d // k ≠ i0}, (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
      ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
        (∀ k : Fin d, u (e.symm (Sum.inr (Sum.inr k))) ∈ Set.Icc (0 : ℝ) 1) →
        (∀ (k : {k : Fin d // k ≠ i0}) (gam : Fin 2),
          u (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0) →
        ∀ i : Fin W,
          Theta.eval (fun j : Fin (Theta.dim 0) => u (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            (match e i with
              | Sum.inl (xi, sigma) => u i
              | Sum.inr (Sum.inr k) => u i
              | Sum.inr (Sum.inl (k, gam)) =>
                  Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                    (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val),
                      if (b : ℕ) % 2 = (gam : ℕ) then
                        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (e.symm (Sum.inr (Sum.inr k.val))))
                      else 0))) ∧
(∀ (I J : Finset (Fin 4))
    (hI : ¬ ((1 : Fin 4) ∈ I ∧ (2 : Fin 4) ∈ I))
    (hJ : ¬ ((2 : Fin 4) ∈ J ∧ (3 : Fin 4) ∈ J)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      (!![Real.sqrt (1 / 2), 0, -Real.sqrt (1 / 2), -Real.sqrt (1 / 2);
         Real.sqrt (1 / 2), 0, Real.sqrt (1 / 2), Real.sqrt (1 / 2);
         -Real.sqrt (1 / 2), 0, -Real.sqrt (1 / 2), -Real.sqrt (1 / 2);
         0, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) I J ≤ 1) ∧
(∀ (J : Finset (Fin 4))
    (hJ : ¬ ((1 : Fin 4) ∈ J ∧ (2 : Fin 4) ∈ J)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      (!![Real.sqrt (1 / 2), Real.sqrt (1 / 2), Real.sqrt (1 / 2), 0;
         0, 0, 0, 1] : Matrix (Fin 2) (Fin 4) ℝ)
      (Finset.univ : Finset (Fin 2)) J ≤ 1) ∧
(∀ (c : ℝ) (hc : 0 ≤ c) (I : Finset (Fin 4))
    (hI : ¬ ((2 : Fin 4) ∈ I ∧ (3 : Fin 4) ∈ I)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) I Finset.univ ≤
      Real.sqrt (1 + c ^ 2)) := by
  /- @proof-region region.target-node.session.4364c503d0a24114 begin -/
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
          (Set.Ioo (((b' : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((b' : ℕ) : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))) := statopia_math_node_1697526779_66a5f775.2.2.2.2.1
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
    (∀ (γ : Fin 2) (b : ℕ), b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k → Y γ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) = 0) := statopia_math_node_1697526779_66a5f775.2.2.2.2.2.1
  have native_cross_statopia_math_node_3527482168_3ecc9a7b : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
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
    (∀ (ab : TB) (x : Fin d → ℝ), x i0 ∈ Set.Icc (0 : ℝ) 1 →
      (∀ k : TI,
          x k.1 ∈ Set.Icc ((ab k : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1) (((ab k : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.1)) →
        Pterm x (chi ab) = Pprof ab (x i0) ∧ Nterm x (chi ab) = Nprof ab (x i0)) := statopia_math_node_1697526779_66a5f775.2.2.2.2.2.2.2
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
    intro d hd ℓ c A hA hc
    simp only []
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
    have hKpos : (0 : ℝ) < ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0 : ℕ) : ℝ) := by
      have h : (0 : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ i0 := by
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]
        positivity
      exact_mod_cast h
    have hmesh_pos : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := by
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh]
      exact inv_pos.mpr hKpos
    have hmesh_ne : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 ≠ 0 := ne_of_gt hmesh_pos
    let Inv : St × St → Prop := fun st =>
      (∀ eta, Continuous (fun x : Fin d → ℝ => st.1 x eta)) ∧
        (∀ eta, Continuous (fun x : Fin d → ℝ => st.2 x eta)) ∧
          (∀ eta x, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
            0 ≤ st.1 x eta ∧ st.1 x eta ≤ A ∧ 0 ≤ st.2 x eta ∧ st.2 x eta ≤ A)
    have hmesh_all : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
      intro k
      have h : (0 : ℝ) < ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k : ℕ) : ℝ) := by
        have h2 : (0 : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
          simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]
          positivity
        exact_mod_cast h2
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh]
      exact inv_pos.mpr h
    have hreset_eq : ∀ (P : St) (ab : TB) (x : Fin d → ℝ) (eta : Eta),
        reset P ab x eta = if eta = chi ab then min (P x eta) (Rfun ab x) else P x eta :=
      fun _ _ _ _ => rfl
    have hinsP_eq : ∀ (P : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
        insP P ab b x eta =
          (if eta = chi ab then
            (if 0 ≤ cs ab b then max (P x eta) (qfun ab b x - mfun ab b x) else P x eta)
          else P x eta) := fun _ _ _ _ _ => rfl
    have hinsN_eq : ∀ (N : St) (ab : TB) (b : Fin Kp) (x : Fin d → ℝ) (eta : Eta),
        insN N ab b x eta =
          (if eta = chi ab then
            (if cs ab b < 0 then max (N x eta) (qfun ab b x - mfun ab b x) else N x eta)
          else N x eta) := fun _ _ _ _ _ => rfl
    have hRcont : ∀ ab : TB, Continuous (fun x : Fin d → ℝ => Rfun ab x) := by
      intro ab
      fun_prop
    have hmcont : ∀ (ab : TB) (b : Fin Kp), Continuous (fun x : Fin d → ℝ => mfun ab b x) := by
      intro ab b
      fun_prop
    have hqcont : ∀ (ab : TB) (b : Fin Kp), Continuous (fun x : Fin d → ℝ => qfun ab b x) := by
      intro ab b
      fun_prop
    have hRnn : ∀ (ab : TB) (x : Fin d → ℝ), 0 ≤ Rfun ab x := by
      intro ab x
      exact Finset.sum_nonneg (fun k _ =>
        mul_nonneg (div_nonneg hA (le_of_lt (hmesh_all k.1))) (le_max_right _ 0))
    have hmnn : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), 0 ≤ mfun ab b x := by
      intro ab b x
      exact Finset.sum_nonneg (fun k _ =>
        mul_nonneg (div_nonneg (abs_nonneg _) (le_of_lt (hmesh_all k.1))) (le_max_right _ 0))
    have hqle : ∀ (ab : TB) (b : Fin Kp) (x : Fin d → ℝ), qfun ab b x ≤ |cs ab b| := by
      intro ab b x
      have hle : max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|)
          ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 :=
        max_le (by linarith) (by linarith [abs_nonneg (x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)])
      calc qfun ab b x
          = (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) *
              max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |x i0 - ((b : ℝ) + 1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0|) := rfl
        _ ≤ (2 * |cs ab b| / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2) :=
            mul_le_mul_of_nonneg_left hle (div_nonneg (by positivity) (le_of_lt hmesh_pos))
        _ = |cs ab b| := by field_simp
    have hstep : ∀ (st : St × St) (p : ℕ × Option (Fin Kp)), Inv st → Inv (oneStep st p) := by
      intro st p hst
      obtain ⟨hPc, hNc, hPb⟩ := hst
      obtain ⟨i, p2⟩ := p
      cases p2 with
      | none =>
        refine ⟨?_, ?_, ?_⟩
        · intro eta
          by_cases he : eta = chi (dec i)
          · have hfun : (fun x : Fin d → ℝ => reset st.1 (dec i) x eta)
                = fun x => min (st.1 x eta) (Rfun (dec i) x) := by
              funext x
              rw [hreset_eq, if_pos he]
            rw [hfun]
            exact (hPc eta).min (hRcont (dec i))
          · have hfun : (fun x : Fin d → ℝ => reset st.1 (dec i) x eta) = fun x => st.1 x eta := by
              funext x
              rw [hreset_eq, if_neg he]
            rw [hfun]
            exact hPc eta
        · intro eta
          by_cases he : eta = chi (dec i)
          · have hfun : (fun x : Fin d → ℝ => reset st.2 (dec i) x eta)
                = fun x => min (st.2 x eta) (Rfun (dec i) x) := by
              funext x
              rw [hreset_eq, if_pos he]
            rw [hfun]
            exact (hNc eta).min (hRcont (dec i))
          · have hfun : (fun x : Fin d → ℝ => reset st.2 (dec i) x eta) = fun x => st.2 x eta := by
              funext x
              rw [hreset_eq, if_neg he]
            rw [hfun]
            exact hNc eta
        · intro eta x hx
          show 0 ≤ reset st.1 (dec i) x eta ∧ reset st.1 (dec i) x eta ≤ A ∧
            0 ≤ reset st.2 (dec i) x eta ∧ reset st.2 (dec i) x eta ≤ A
          by_cases he : eta = chi (dec i)
          · have h1 : reset st.1 (dec i) x eta = min (st.1 x eta) (Rfun (dec i) x) := by
              rw [hreset_eq, if_pos he]
            have h2 : reset st.2 (dec i) x eta = min (st.2 x eta) (Rfun (dec i) x) := by
              rw [hreset_eq, if_pos he]
            rw [h1, h2]
            have hb := hPb eta x hx
            exact ⟨le_min hb.1 (hRnn (dec i) x), le_trans (min_le_left _ _) hb.2.1,
              le_min hb.2.2.1 (hRnn (dec i) x), le_trans (min_le_left _ _) hb.2.2.2⟩
          · have h1 : reset st.1 (dec i) x eta = st.1 x eta := by rw [hreset_eq, if_neg he]
            have h2 : reset st.2 (dec i) x eta = st.2 x eta := by rw [hreset_eq, if_neg he]
            rw [h1, h2]
            exact hPb eta x hx
      | some b =>
        refine ⟨?_, ?_, ?_⟩
        · intro eta
          by_cases he : eta = chi (dec i)
          · by_cases hc0 : 0 ≤ cs (dec i) b
            · have hfun : (fun x : Fin d → ℝ => insP st.1 (dec i) b x eta)
                  = fun x => max (st.1 x eta) (qfun (dec i) b x - mfun (dec i) b x) := by
                funext x
                rw [hinsP_eq, if_pos he, if_pos hc0]
              rw [hfun]
              exact (hPc eta).max ((hqcont (dec i) b).sub (hmcont (dec i) b))
            · have hfun : (fun x : Fin d → ℝ => insP st.1 (dec i) b x eta) = fun x => st.1 x eta := by
                funext x
                rw [hinsP_eq, if_pos he, if_neg hc0]
              rw [hfun]
              exact hPc eta
          · have hfun : (fun x : Fin d → ℝ => insP st.1 (dec i) b x eta) = fun x => st.1 x eta := by
              funext x
              rw [hinsP_eq, if_neg he]
            rw [hfun]
            exact hPc eta
        · intro eta
          by_cases he : eta = chi (dec i)
          · by_cases hc0 : cs (dec i) b < 0
            · have hfun : (fun x : Fin d → ℝ => insN st.2 (dec i) b x eta)
                  = fun x => max (st.2 x eta) (qfun (dec i) b x - mfun (dec i) b x) := by
                funext x
                rw [hinsN_eq, if_pos he, if_pos hc0]
              rw [hfun]
              exact (hNc eta).max ((hqcont (dec i) b).sub (hmcont (dec i) b))
            · have hfun : (fun x : Fin d → ℝ => insN st.2 (dec i) b x eta) = fun x => st.2 x eta := by
                funext x
                rw [hinsN_eq, if_pos he, if_neg hc0]
              rw [hfun]
              exact hNc eta
          · have hfun : (fun x : Fin d → ℝ => insN st.2 (dec i) b x eta) = fun x => st.2 x eta := by
              funext x
              rw [hinsN_eq, if_neg he]
            rw [hfun]
            exact hNc eta
        · intro eta x hx
          show 0 ≤ insP st.1 (dec i) b x eta ∧ insP st.1 (dec i) b x eta ≤ A ∧
            0 ≤ insN st.2 (dec i) b x eta ∧ insN st.2 (dec i) b x eta ≤ A
          have hqA : qfun (dec i) b x - mfun (dec i) b x ≤ A := by
            have h1 := hqle (dec i) b x
            have h2 := hmnn (dec i) b x
            have h3 : |cs (dec i) b| ≤ A := hc (cell b (dec i))
            linarith
          by_cases he : eta = chi (dec i)
          · by_cases hc0 : 0 ≤ cs (dec i) b
            · have h1 : insP st.1 (dec i) b x eta
                  = max (st.1 x eta) (qfun (dec i) b x - mfun (dec i) b x) := by
                rw [hinsP_eq, if_pos he, if_pos hc0]
              have h2 : insN st.2 (dec i) b x eta = st.2 x eta := by
                rw [hinsN_eq, if_pos he, if_neg (not_lt.mpr hc0)]
              rw [h1, h2]
              have hb := hPb eta x hx
              exact ⟨le_trans hb.1 (le_max_left _ _), max_le hb.2.1 hqA, hb.2.2.1, hb.2.2.2⟩
            · have hsn : cs (dec i) b < 0 := not_le.mp hc0
              have h1 : insP st.1 (dec i) b x eta = st.1 x eta := by
                rw [hinsP_eq, if_pos he, if_neg hc0]
              have h2 : insN st.2 (dec i) b x eta
                  = max (st.2 x eta) (qfun (dec i) b x - mfun (dec i) b x) := by
                rw [hinsN_eq, if_pos he, if_pos hsn]
              rw [h1, h2]
              have hb := hPb eta x hx
              exact ⟨hb.1, hb.2.1, le_trans hb.2.2.1 (le_max_left _ _), max_le hb.2.2.2 hqA⟩
          · have h1 : insP st.1 (dec i) b x eta = st.1 x eta := by rw [hinsP_eq, if_neg he]
            have h2 : insN st.2 (dec i) b x eta = st.2 x eta := by rw [hinsN_eq, if_neg he]
            rw [h1, h2]
            exact hPb eta x hx
    have hinit : Inv init := by
      refine ⟨fun eta => continuous_const, fun eta => continuous_const, ?_⟩
      intro eta x hx
      exact ⟨le_refl 0, hA, le_refl 0, hA⟩
    have hfold : ∀ (l : List (ℕ × Option (Fin Kp))) (st : St × St),
        Inv st → Inv (l.foldl oneStep st) := by
      intro l
      induction l with
      | nil => intro st hst; exact hst
      | cons a l ih => intro st hst; exact ih (oneStep st a) (hstep st a hst)
    have hinv : ∀ m : ℕ, Inv (stage m) := fun m => hfold (ops.take m) init hinit
    have hterm : Inv (ops.foldl oneStep init) := hfold ops init hinit
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m hm eta
      exact ⟨(hinv m).1 eta, (hinv m).2.1 eta⟩
    · intro m hm eta x hx
      exact (hinv m).2.2 eta x hx
    · intro eta x hx
      exact hterm.2.2 eta x hx
    · intro ab x h1 h2
      exact native_cross_statopia_math_node_3527482168_3ecc9a7b d hd ℓ c A hA hc ab x h1 h2
    · intro ab y hy
      have htent0 : ∀ b : Fin Kp, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y := fun b =>
        (native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ i0 b).2.2.2.2.2.1 y
      have htent_le : ∀ b : Fin Kp, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 := by
        intro b
        have hEq : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y =
            max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2 - |y - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ i0 b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|) :=
          (native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ i0 b).2.1 y
        rw [hEq]
        exact max_le (by linarith) (by linarith [abs_nonneg (y - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ i0 b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero)])
      have hcsle : ∀ b : Fin Kp, cs ab b ≤ A := fun b => (abs_le.mp (hc (cell b ab))).2
      have hcsge : ∀ b : Fin Kp, -A ≤ cs ab b := fun b => (abs_le.mp (hc (cell b ab))).1
      have hcoef0 : (0 : ℝ) ≤ 2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := div_nonneg (by linarith) (le_of_lt hmesh_pos)
      have hinvnn : (0 : ℝ) ≤ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)⁻¹ := inv_nonneg.mpr (le_of_lt hmesh_pos)
      have hkey : (2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2) = A := by
        field_simp
      have sumbound : ∀ f : Fin Kp → ℝ, (∀ b, 0 ≤ f b) → (∀ b, f b ≤ A) →
          (∀ b b', f b ≠ 0 → f b' ≠ 0 → b = b') → ∑ b : Fin Kp, f b ≤ A := by
        intro f h0 hle hu
        by_cases hex : ∃ b, f b ≠ 0
        · obtain ⟨b0, hb0⟩ := hex
          have hz : ∀ b, b ≠ b0 → f b = 0 := by
            intro b hb
            by_contra h
            exact hb (hu b b0 h hb0)
          rw [Finset.sum_eq_single b0 (fun b _ hb => hz b hb)
            (fun h => absurd (Finset.mem_univ b0) h)]
          exact hle b0
        · push_neg at hex
          rw [Finset.sum_eq_zero (fun b _ => hex b)]
          linarith
      let g : Fin Kp → ℝ := fun b => max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y
      let gn : Fin Kp → ℝ := fun b => max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y
      have hPp : Pprof ab y = ∑ b : Fin Kp, g b := rfl
      have hNp : Nprof ab y = ∑ b : Fin Kp, gn b := rfl
      have hg0 : ∀ b, 0 ≤ g b := fun b => mul_nonneg (le_max_right _ 0) (htent0 b)
      have hgn0 : ∀ b, 0 ≤ gn b := fun b => mul_nonneg (le_max_right _ 0) (htent0 b)
      have hgA : ∀ b, g b ≤ A := by
        intro b
        have hc1 : max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 ≤ 2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := by
          refine max_le ?_ hcoef0
          calc 2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 = 2 * cs ab b * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)⁻¹ := by rw [div_eq_mul_inv]
            _ ≤ 2 * A * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)⁻¹ := mul_le_mul_of_nonneg_right (by linarith [hcsle b]) hinvnn
            _ = 2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := by rw [div_eq_mul_inv]
        calc g b = max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y := rfl
          _ ≤ (2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2) :=
              mul_le_mul hc1 (htent_le b) (htent0 b) hcoef0
          _ = A := hkey
      have hgnA : ∀ b, gn b ≤ A := by
        intro b
        have hc1 : max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 ≤ 2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := by
          refine max_le ?_ hcoef0
          calc -(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) = -(2 * cs ab b) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)⁻¹ := by
                rw [div_eq_mul_inv]; ring
            _ ≤ 2 * A * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)⁻¹ := mul_le_mul_of_nonneg_right (by linarith [hcsge b]) hinvnn
            _ = 2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 := by rw [div_eq_mul_inv]
        calc gn b = max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y := rfl
          _ ≤ (2 * A / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0 / 2) :=
              mul_le_mul hc1 (htent_le b) (htent0 b) hcoef0
          _ = A := hkey
      have huniqg : ∀ b b' : Fin Kp, g b ≠ 0 → g b' ≠ 0 → b = b' := by
        intro b b' hb hb'
        have h1 : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y := by
          rcases lt_or_eq_of_le (htent0 b) with h | h
          · exact h
          · exfalso
            apply hb
            show max (2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y = 0
            rw [h.symm]; ring
        have h2 : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b' y := by
          rcases lt_or_eq_of_le (htent0 b') with h | h
          · exact h
          · exfalso
            apply hb'
            show max (2 * cs ab b' / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b' y = 0
            rw [h.symm]; ring
        exact (native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ i0 b).2.2.2.2.2.2.2.2.2.1 y
          b b' h1 h2
      have huniqn : ∀ b b' : Fin Kp, gn b ≠ 0 → gn b' ≠ 0 → b = b' := by
        intro b b' hb hb'
        have h1 : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y := by
          rcases lt_or_eq_of_le (htent0 b) with h | h
          · exact h
          · exfalso
            apply hb
            show max (-(2 * cs ab b / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b y = 0
            rw [h.symm]; ring
        have h2 : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b' y := by
          rcases lt_or_eq_of_le (htent0 b') with h | h
          · exact h
          · exfalso
            apply hb'
            show max (-(2 * cs ab b' / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ i0)) 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ i0 b' y = 0
            rw [h.symm]; ring
        exact (native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ i0 b).2.2.2.2.2.2.2.2.2.1 y
          b b' h1 h2
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Finset.sum_nonneg (fun b _ => hg0 b)
      · exact sumbound g hg0 hgA huniqg
      · exact Finset.sum_nonneg (fun b _ => hgn0 b)
      · exact sumbound gn hgn0 hgnA huniqn
  have native_cross_statopia_math_node_2581044022_973e09cb : ∀ (d : ℕ) (hd : 2 ≤ d) (A : ℝ) (hA : 0 < A) (B : Fin d → ℝ) (hB : ∀ k, 0 < B k)
    (e : Fin (2 ^ d + 3 * d - 2) ≃
      ((({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2) ⊕
        (({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) × Fin 2) ⊕ Fin d)
    (idx : Fin (2 ^ d) ≃
      ((({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2)),
    let col : Fin (2 ^ d * d) → Fin (2 ^ d + 3 * d - 2) := fun r =>
      let p : Fin (2 ^ d) × Fin d := (finProdFinEquiv (m := 2 ^ d) (n := d)).symm r
      let cop : Fin (2 ^ d) := p.1
      let slot : Fin d := p.2
      if h0 : (slot : ℕ) = 0 then e.symm (Sum.inl (idx cop))
      else
        e.symm
          (Sum.inr
            (Sum.inl
              (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
    let val : Fin (2 ^ d * d) → ℝ := fun r =>
      let p : Fin (2 ^ d) × Fin d := (finProdFinEquiv (m := 2 ^ d) (n := d)).symm r
      let slot : Fin d := p.2
      if h0 : (slot : ℕ) = 0 then A⁻¹ else (B slot)⁻¹
    let M : ℝ :=
      max A⁻¹
        (Real.rpow (2 : ℝ) (((d : ℝ) - 1) / 2) *
          (⨆ k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d}, (B k.1)⁻¹))
    ∀ c : Fin (2 ^ d + 3 * d - 2),
      ∑ r ∈ Finset.univ.filter (fun r => col r = c), (val r) ^ 2 ≤ M ^ 2 := by
    intro d hd A hA B hB e idx
    classical
    set col : Fin (2 ^ d * d) → Fin (2 ^ d + 3 * d - 2) := fun r =>
      let p : Fin (2 ^ d) × Fin d := (finProdFinEquiv (m := 2 ^ d) (n := d)).symm r
      let cop : Fin (2 ^ d) := p.1
      let slot : Fin d := p.2
      if h0 : (slot : ℕ) = 0 then e.symm (Sum.inl (idx cop))
      else
        e.symm
          (Sum.inr
            (Sum.inl
              (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
      with hcol
    set val : Fin (2 ^ d * d) → ℝ := fun r =>
      let p : Fin (2 ^ d) × Fin d := (finProdFinEquiv (m := 2 ^ d) (n := d)).symm r
      let slot : Fin d := p.2
      if h0 : (slot : ℕ) = 0 then A⁻¹ else (B slot)⁻¹
      with hval
    set S : ℝ := (⨆ k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d}, (B k.1)⁻¹) with hS
    set M : ℝ := max A⁻¹ (Real.rpow (2 : ℝ) (((d : ℝ) - 1) / 2) * S) with hM
    have hk1 : (⟨1, by omega⟩ : Fin d) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d := by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail]
    haveI hne : Nonempty {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d} := ⟨⟨⟨1, by omega⟩, hk1⟩⟩
    have hBdd : BddAbove (Set.range (fun k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d} => (B k.1)⁻¹)) :=
      (Set.finite_range _).bddAbove
    have hS_le : ∀ k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d}, (B k.1)⁻¹ ≤ S := by
      intro k
      rw [hS]
      exact le_ciSup hBdd k
    have hS_nonneg : 0 ≤ S :=
      le_trans (le_of_lt (inv_pos.mpr (hB ⟨1, by omega⟩))) (hS_le ⟨⟨1, by omega⟩, hk1⟩)
    intro _ _ _ c
    show (∑ r ∈ Finset.univ.filter (fun r => col r = c), (val r) ^ 2) ≤ M ^ 2
    have hApos : 0 < A⁻¹ := inv_pos.mpr hA
    have hA_le_M : A⁻¹ ≤ M := by rw [hM]; exact le_max_left _ _
    have hT_le_M : Real.rpow (2 : ℝ) (((d : ℝ) - 1) / 2) * S ≤ M := by
      rw [hM]; exact le_max_right _ _
    have hMpos : 0 ≤ M := le_trans (le_of_lt hApos) hA_le_M
    have hrpow_nonneg : 0 ≤ Real.rpow (2 : ℝ) (((d : ℝ) - 1) / 2) :=
      Real.rpow_nonneg (x := 2) (by norm_num) _
    have hA_sq : (A⁻¹) ^ 2 ≤ M ^ 2 := by nlinarith [hA_le_M, hApos]
    have hd1 : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_pred (by omega : 0 < d)]
    have hT2 : ((2 : ℝ) ^ (((d : ℝ) - 1) / 2)) ^ 2 = (2 : ℝ) ^ (d - 1) := by
      rw [← Real.rpow_mul_natCast (x := 2) (by norm_num : (0 : ℝ) ≤ 2) (((d : ℝ) - 1) / 2) 2]
      have hkey : ((d : ℝ) - 1) / 2 * ((2 : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) := by
        have hc : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [hc, hd1]; ring
      rw [hkey, Real.rpow_natCast]
    have hM_sq : (2 : ℝ) ^ (d - 1) * S ^ 2 ≤ M ^ 2 := by
      have h1 : ((2 : ℝ) ^ (((d : ℝ) - 1) / 2) * S) ^ 2 = (2 : ℝ) ^ (d - 1) * S ^ 2 := by
        rw [mul_pow, hT2]
      have hT_le_M' : (2 : ℝ) ^ (((d : ℝ) - 1) / 2) * S ≤ M := hT_le_M
      have hrp' : 0 ≤ (2 : ℝ) ^ (((d : ℝ) - 1) / 2) := hrpow_nonneg
      rw [← h1]
      nlinarith [hT_le_M', mul_nonneg hrp' hS_nonneg]
    have hcol_apply : ∀ (cop : Fin (2 ^ d)) (slot : Fin d),
        col ((finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, slot)) =
          (if h0 : (slot : ℕ) = 0 then e.symm (Sum.inl (idx cop))
           else e.symm (Sum.inr (Sum.inl (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))) := by
      intro cop slot
      simp only [hcol, Equiv.symm_apply_apply]
    have hval_apply : ∀ (cop : Fin (2 ^ d)) (slot : Fin d),
        val ((finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, slot)) =
          (if h0 : (slot : ℕ) = 0 then A⁻¹ else (B slot)⁻¹) := by
      intro cop slot
      simp only [hval, Equiv.symm_apply_apply]
    have hrep : ∀ r : Fin (2 ^ d * d),
        r = (finProdFinEquiv (m := 2 ^ d) (n := d))
              (((finProdFinEquiv (m := 2 ^ d) (n := d)).symm r).1,
               ((finProdFinEquiv (m := 2 ^ d) (n := d)).symm r).2) := by
      intro r
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    obtain ⟨q, rfl⟩ : ∃ q, c = e.symm q := ⟨e c, (e.symm_apply_apply c).symm⟩
    rcases q with q1 | (q2 | j)
    · have hsingle : Finset.univ.filter (fun r => col r = e.symm (Sum.inl q1))
          = {(finProdFinEquiv (m := 2 ^ d) (n := d)) (idx.symm q1, (⟨0, by omega⟩ : Fin d))} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hr
          obtain ⟨cop, slot, hrfl⟩ : ∃ (cop : Fin (2 ^ d)) (slot : Fin d),
              r = (finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, slot) := ⟨_, _, hrep r⟩
          rw [hrfl, hcol_apply] at hr
          by_cases h0 : (slot : ℕ) = 0
          · simp only [dif_pos h0, if_pos h0] at hr
            have h1 := e.symm.injective hr
            rw [Sum.inl.injEq] at h1
            have hpair : (cop, slot) = (idx.symm q1, (⟨0, by omega⟩ : Fin d)) := by
              refine Prod.ext ?_ ?_
              · rw [← h1, Equiv.symm_apply_apply]
              · exact Fin.ext (by simpa using h0)
            rw [hrfl, hpair]
          · simp only [dif_neg h0, if_neg h0] at hr
            have h1 := e.symm.injective hr
            simp at h1
        · intro hr
          rw [hr, hcol_apply]
          simp
      have hval0 : val ((finProdFinEquiv (m := 2 ^ d) (n := d)) (idx.symm q1, (⟨0, by omega⟩ : Fin d)))
          = A⁻¹ := by
        rw [hval_apply]
        split_ifs with h0
        · rfl
        · exact absurd rfl h0
      rw [hsingle, Finset.sum_singleton, hval0]
      exact hA_sq
    · obtain ⟨k, γ⟩ := q2
      have hk0 : ((k.1 : Fin d) : ℕ) ≠ 0 := by
        intro h
        exact k.2 (Fin.ext (by simpa using h))
      have hval_k : ∀ cop : Fin (2 ^ d),
          val ((finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, k.1)) = (B k.1)⁻¹ := by
        intro cop
        rw [hval_apply]
        by_cases h0 : ((k.1 : Fin d) : ℕ) = 0
        · exact absurd h0 hk0
        · simp only [dif_neg h0, if_neg h0]
      have hfib : Finset.univ.filter (fun r => col r = e.symm (Sum.inr (Sum.inl (k, γ))))
          = (Finset.univ.filter (fun cop : Fin (2 ^ d) => (idx cop).1 k = γ)).image
              (fun cop => (finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, k.1)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hr
          obtain ⟨cop, slot, hrfl⟩ : ∃ (cop : Fin (2 ^ d)) (slot : Fin d),
              r = (finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, slot) := ⟨_, _, hrep r⟩
          rw [hrfl, hcol_apply] at hr
          by_cases h0 : (slot : ℕ) = 0
          · simp only [dif_pos h0, if_pos h0] at hr
            have h1 := e.symm.injective hr
            simp at h1
          · simp only [dif_neg h0, if_neg h0] at hr
            have h1 := e.symm.injective hr
            simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h1
            obtain ⟨hsl, hidx⟩ := h1
            have hkval : slot = k.1 := congrArg Subtype.val hsl
            refine ⟨cop, ?_, ?_⟩
            · rw [← hsl]
              exact hidx
            · rw [hrfl, hkval]
        · rintro ⟨cop, hcop, rfl⟩
          rw [hcol_apply]
          by_cases h0 : ((k.1 : Fin d) : ℕ) = 0
          · exact absurd h0 hk0
          · simp only [dif_neg h0, if_neg h0]
            have hsub : (⟨k.1, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩ :
                {j : Fin d // j ≠ (⟨0, by omega⟩ : Fin d)}) = k := Subtype.ext rfl
            rw [hsub, hcop]
      rw [hfib]
      set T : Finset (Fin (2 ^ d)) := Finset.univ.filter (fun cop : Fin (2 ^ d) => (idx cop).1 k = γ)
        with hT
      have hinj : Set.InjOn (fun cop => (finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, k.1)) ↑T := by
        intro a _ b _ hab
        have h := (finProdFinEquiv (m := 2 ^ d) (n := d)).injective hab
        simpa using h
      rw [Finset.sum_image hinj]
      simp only [hval_k]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : T.card ≤ 2 ^ (d - 1) := by
        have hTIcard : Fintype.card {j : Fin d // j ≠ (⟨0, by omega⟩ : Fin d)} = d - 1 := by
          have e1 : {j : Fin d // j ≠ (⟨0, by omega⟩ : Fin d)} ≃ Fin (d - 1) :=
            { toFun := fun k => ⟨(k.1 : ℕ) - 1, by
                have h1 : (k.1 : ℕ) < d := k.1.isLt
                have h2 : (k.1 : ℕ) ≠ 0 := by
                  intro h
                  exact k.2 (Fin.ext (by simpa using h))
                omega⟩
              invFun := fun i => ⟨⟨(i.1 : ℕ) + 1, by
                  have h1 : (i.1 : ℕ) < d - 1 := i.isLt
                  omega⟩, by
                  intro h
                  rw [Fin.mk_eq_mk] at h
                  omega⟩
              left_inv := fun k => by
                have h2 : (k.1 : ℕ) ≠ 0 := by
                  intro h
                  exact k.2 (Fin.ext (by simpa using h))
                refine Subtype.ext (Fin.ext ?_)
                show ((k.1 : ℕ) - 1) + 1 = (k.1 : ℕ)
                omega
              right_inv := fun i => by
                refine Fin.ext ?_
                show ((i.1 : ℕ) + 1) - 1 = (i.1 : ℕ)
                omega }
          rw [Fintype.card_congr e1, Fintype.card_fin]
        have hEta : Fintype.card (({j : Fin d // j ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2)
            = 2 ^ (d - 1) := by
          rw [Fintype.card_fun, Fintype.card_fin]
          exact congrArg (fun n => 2 ^ n) hTIcard
        have hinjEta : Set.InjOn
            (fun cop : Fin (2 ^ d) =>
              fun i : {j : Fin d // j ≠ (⟨0, by omega⟩ : Fin d)} =>
                if i = k then (idx cop).2 else (idx cop).1 i) ↑T := by
          intro a ha b hb hab
          have haT : (idx a).1 k = γ := by simpa [hT] using ha
          have hbT : (idx b).1 k = γ := by simpa [hT] using hb
          have h2 : (idx a).2 = (idx b).2 := by
            have hh := congrArg (fun f => f k) hab
            simpa using hh
          have h1 : (idx a).1 = (idx b).1 := by
            funext i
            by_cases hi : i = k
            · rw [hi, haT, hbT]
            · have hh := congrArg (fun f => f i) hab
              simpa only [if_neg hi] using hh
          have hidxp : idx a = idx b := Prod.ext h1 h2
          exact idx.injective hidxp
        have himg : T.card
            = (T.image (fun cop : Fin (2 ^ d) =>
                fun i : {j : Fin d // j ≠ (⟨0, by omega⟩ : Fin d)} =>
                  if i = k then (idx cop).2 else (idx cop).1 i)).card :=
          (Finset.card_image_of_injOn hinjEta).symm
        rw [himg]
        refine le_trans (Finset.card_le_card (Finset.subset_univ _)) ?_
        rw [Finset.card_univ]
        exact hEta.le
      have hbound : (((T.card : ℕ)) : ℝ) * ((B k.1)⁻¹) ^ 2 ≤ (2 : ℝ) ^ (d - 1) * S ^ 2 := by
        have h1 : (((T.card : ℕ)) : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
          calc (((T.card : ℕ)) : ℝ) ≤ ((2 ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hcard_le
            _ = (2 : ℝ) ^ (d - 1) := by simp
        have h2 : ((B k.1)⁻¹) ^ 2 ≤ S ^ 2 := by
          have hmem : k.1 ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d := by
            simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          have h3 : (B k.1)⁻¹ ≤ S := hS_le ⟨k.1, hmem⟩
          have h4 : 0 < (B k.1)⁻¹ := inv_pos.mpr (hB k.1)
          nlinarith [h3, h4]
        exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      linarith [hbound, hM_sq]
    · have hno : ∀ r : Fin (2 ^ d * d), col r ≠ e.symm (Sum.inr (Sum.inr j)) := by
        intro r hr
        obtain ⟨cop, slot, hrfl⟩ : ∃ (cop : Fin (2 ^ d)) (slot : Fin d),
            r = (finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, slot) := ⟨_, _, hrep r⟩
        rw [hrfl, hcol_apply] at hr
        split_ifs at hr
        · have h1 := e.symm.injective hr
          simp at h1
        · have h1 := e.symm.injective hr
          simp at h1
      have hempty : Finset.univ.filter (fun r => col r = e.symm (Sum.inr (Sum.inr j))) = ∅ := by
        ext r
        simp [Finset.mem_filter, hno r]
      rw [hempty, Finset.sum_empty]
      positivity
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
    intro d hd A hA B hB Sd i0 TI Eta e idx Nmat hNmat
    set M : ℝ := max A⁻¹ (Real.rpow (2 : ℝ) (((d : ℝ) - 1) / 2) *
      (⨆ k : {k : Fin d // k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d}, (B k.1)⁻¹)) with hM
    have hMnonneg : 0 ≤ M := by
      rw [hM]
      exact le_of_lt (lt_of_lt_of_le (inv_pos.mpr hA) (le_max_left _ _))
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
    apply ContinuousLinearMap.opNorm_le_bound (M := M)
    · exact hMnonneg
    · intro v
      change ‖(Matrix.toEuclideanLin Nmat) v‖ ≤ M * ‖v‖
      rw [Matrix.toEuclideanLin_apply]
      have h1 : 0 ≤ ‖WithLp.toLp 2 (Nmat.mulVec v.ofLp)‖ := norm_nonneg _
      have h2 : 0 ≤ M * ‖v‖ := mul_nonneg hMnonneg (norm_nonneg _)
      rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2]
      apply Real.sqrt_le_sqrt
      rw [mul_pow]
      rw [Statlib.HighDim.MatrixAnalysis.col_norm_sq (WithLp.toLp 2 (Nmat.mulVec v.ofLp))]
      rw [Statlib.HighDim.MatrixAnalysis.col_norm_sq v]
      show ∑ r, (Nmat.mulVec v.ofLp) r ^ 2 ≤ M ^ 2 * ∑ i, (v.ofLp i) ^ 2
      set w : Fin Sd → ℝ := v.ofLp with hw
      set col : Fin (2 ^ d * d) → Fin Sd := fun r =>
        if h0 : ((finProdFinEquiv.symm r).2 : ℕ) = 0 then
          e.symm (Sum.inl (idx (finProdFinEquiv.symm r).1))
        else
          e.symm (Sum.inr (Sum.inl
            (⟨(finProdFinEquiv.symm r).2, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
             (idx (finProdFinEquiv.symm r).1).1 ⟨(finProdFinEquiv.symm r).2, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩))) with hcol
      set val : Fin (2 ^ d * d) → ℝ := fun r =>
        if h0 : ((finProdFinEquiv.symm r).2 : ℕ) = 0 then A⁻¹ else (B (finProdFinEquiv.symm r).2)⁻¹ with hval
      have hrow : ∀ r c1, Nmat r c1 = if c1 = col r then val r else 0 := by
        intro r c1
        rw [hNmat r c1]
        by_cases h0 : ((finProdFinEquiv.symm r).2 : ℕ) = 0
        · simp only [hcol, hval, dif_pos h0]
        · simp only [hcol, hval, dif_neg h0]
      have hy : ∀ r, (Nmat.mulVec w) r = val r * w (col r) := by
        intro r
        simp only [Matrix.mulVec, dotProduct, hrow r]
        rw [Finset.sum_eq_single (col r)
          (by intro b _ hb; rw [if_neg hb, zero_mul])
          (by intro h; exact absurd (Finset.mem_univ _) h)]
        simp
      have hsum : ∑ r, (Nmat.mulVec w) r ^ 2 = ∑ r, (val r * w (col r)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro r _
        rw [hy r]
      rw [hsum]
      have hW : ∀ c : Fin Sd, (∑ r ∈ Finset.univ.filter (fun r => col r = c), (val r) ^ 2) ≤ M ^ 2 := by
        intro c
        have h := native_cross_statopia_math_node_2581044022_973e09cb d hd A hA B hB e idx c
        simpa only [hcol, hval, hM] using h
      have e1 : (∑ r, (val r * w (col r)) ^ 2) = ∑ r, (val r) ^ 2 * (w (col r)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro r _
        ring
      have e2a : (∑ c, ∑ r, (if col r = c then (val r) ^ 2 * (w c) ^ 2 else 0))
          = ∑ r, (val r) ^ 2 * (w (col r)) ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_eq_single (col r)
          (by intro b _ hb; rw [if_neg (by intro h; exact hb h.symm)])
          (by intro h; exact absurd (Finset.mem_univ _) h)]
        simp
      have e2b : (∑ c, ∑ r, (if col r = c then (val r) ^ 2 * (w c) ^ 2 else 0))
          = ∑ c, (∑ r ∈ Finset.univ.filter (fun r => col r = c), (val r) ^ 2) * (w c) ^ 2 := by
        apply Finset.sum_congr rfl
        intro c _
        rw [← Finset.sum_filter, ← Finset.sum_mul]
      have e2 : (∑ r, (val r) ^ 2 * (w (col r)) ^ 2)
          = ∑ c, (∑ r ∈ Finset.univ.filter (fun r => col r = c), (val r) ^ 2) * (w c) ^ 2 := by
        rw [← e2a, e2b]
      have e3 : (∑ c, (∑ r ∈ Finset.univ.filter (fun r => col r = c), (val r) ^ 2) * (w c) ^ 2)
          ≤ M ^ 2 * ∑ c, (w c) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro c _
        exact mul_le_mul_of_nonneg_right (hW c) (sq_nonneg (w c))
      rw [e1, e2]
      exact e3
  have native_cross_statopia_math_node_3035123352_0e5b214c : ∀ (d : ℕ) (hd : 2 ≤ d) (A : ℝ) (hA : 0 ≤ A)
    (M : Matrix (Fin 1) (Fin (2 ^ d)) ℝ)
    (hM : ∀ j : Fin (2 ^ d), M 0 j = A ∨ M 0 j = -A),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M = A * Real.rpow 2 ((d : ℝ) / 2) := by
    intro d hd A hA M hM
    have hsumsq : ∑ j : Fin (2 ^ d), (M 0 j) ^ 2 = (((2 ^ d : ℕ)) : ℝ) * A ^ 2 := by
      have hterm : ∀ j : Fin (2 ^ d), (M 0 j) ^ 2 = A ^ 2 := by
        intro j
        rcases hM j with h | h
        · rw [h]
        · rw [h]; ring
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      simp
    have hsqrt : Real.sqrt ((((2 ^ d : ℕ)) : ℝ)) = Real.rpow 2 ((d : ℝ) / 2) := by
      have hcast : ((((2 ^ d : ℕ)) : ℝ)) = (2 : ℝ) ^ d := by push_cast; rfl
      rw [hcast, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) d,
        ← Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num)]
      rw [show (d : ℝ) * (1 / 2) = (d : ℝ) / 2 from by ring]
      rfl
    have hTvnorm : ∀ v : EuclideanSpace ℝ (Fin (2 ^ d)),
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) v‖
          = |∑ j : Fin (2 ^ d), M 0 j * v.ofLp j| := by
      intro v
      rw [show (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) v
            = (Matrix.toEuclideanLin M) v from rfl]
      have hnorm1 : ‖(Matrix.toEuclideanLin M) v‖ = |((Matrix.toEuclideanLin M) v).ofLp 0| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, pow_two,
          Real.sqrt_mul_self (abs_nonneg _)]
      rw [hnorm1, Matrix.ofLp_toEuclideanLin_apply]
      congr 1
    have hnormv : ∀ v : EuclideanSpace ℝ (Fin (2 ^ d)),
        Real.sqrt (∑ j : Fin (2 ^ d), (v.ofLp j) ^ 2) = ‖v‖ := by
      intro v
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [Real.norm_eq_abs]
    have hsqrtM : Real.sqrt (∑ j : Fin (2 ^ d), (M 0 j) ^ 2) = A * Real.rpow 2 ((d : ℝ) / 2) := by
      rw [hsumsq]
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ (((2 ^ d : ℕ)) : ℝ) by positivity)]
      rw [pow_two, Real.sqrt_mul_self hA, hsqrt]
      ring
    have hupper : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖
        ≤ A * Real.rpow 2 ((d : ℝ) / 2) := by
      apply ContinuousLinearMap.opNorm_le_bound
      · rw [← hsqrt]
        exact mul_nonneg hA (Real.sqrt_nonneg _)
      · intro v
        rw [hTvnorm v]
        calc |∑ j : Fin (2 ^ d), M 0 j * v.ofLp j|
            ≤ Real.sqrt (∑ j : Fin (2 ^ d), (M 0 j) ^ 2) *
                Real.sqrt (∑ j : Fin (2 ^ d), (v.ofLp j) ^ 2) := by
              refine abs_le.mpr ⟨?_, ?_⟩
              · have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (2 ^ d)))
                  (fun j => -(M 0 j)) (fun j => v.ofLp j)
                have h3 := neg_le_neg h2
                simpa using h3
              · have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (2 ^ d)))
                  (fun j => M 0 j) (fun j => v.ofLp j)
                simpa using h1
          _ = (A * Real.rpow 2 ((d : ℝ) / 2)) * ‖v‖ := by rw [hsqrtM, hnormv v]
    have hlower : A * Real.rpow 2 ((d : ℝ) / 2)
        ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ := by
      by_cases hA0 : A = 0
      · rw [hA0, zero_mul]
        exact norm_nonneg _
      · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
        have hrpow_sq : (Real.rpow 2 ((d : ℝ) / 2)) ^ 2 = (((2 ^ d : ℕ)) : ℝ) := by
          rw [← hsqrt, pow_two,
            ← Real.sqrt_mul (show (0 : ℝ) ≤ (((2 ^ d : ℕ)) : ℝ) by positivity),
            Real.sqrt_mul_self (show (0 : ℝ) ≤ (((2 ^ d : ℕ)) : ℝ) by positivity)]
        have hc_sq : (A * Real.rpow 2 ((d : ℝ) / 2)) ^ 2 = (((2 ^ d : ℕ)) : ℝ) * A ^ 2 := by
          rw [mul_pow, hrpow_sq]; ring
        let x : EuclideanSpace ℝ (Fin (2 ^ d)) := WithLp.toLp 2 (fun j => M 0 j)
        have hxof : ∀ j, x.ofLp j = M 0 j := fun j => rfl
        have hxnorm : ‖x‖ = A * Real.rpow 2 ((d : ℝ) / 2) := by
          rw [← hnormv x]
          rw [show (∑ j : Fin (2 ^ d), (x.ofLp j) ^ 2) = ∑ j : Fin (2 ^ d), (M 0 j) ^ 2 from
            Finset.sum_congr rfl (fun j _ => by rw [hxof])]
          exact hsqrtM
        have hsumx : (∑ j : Fin (2 ^ d), M 0 j * x.ofLp j) = (((2 ^ d : ℕ)) : ℝ) * A ^ 2 := by
          rw [show (∑ j : Fin (2 ^ d), M 0 j * x.ofLp j) = ∑ j : Fin (2 ^ d), (M 0 j) ^ 2 from
            Finset.sum_congr rfl (fun j _ => by rw [hxof]; ring)]
          exact hsumsq
        have hTxval : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) x‖
            = (A * Real.rpow 2 ((d : ℝ) / 2)) ^ 2 := by
          rw [hTvnorm x, hsumx, hc_sq, abs_of_nonneg (by positivity)]
        have hxne : x ≠ 0 := by
          intro hx
          have h0 : x.ofLp 0 = 0 := by rw [hx]; simp
          rw [hxof 0] at h0
          rcases hM 0 with h | h
          · rw [h] at h0; exact hA0 h0
          · rw [h] at h0; exact hA0 (neg_eq_zero.mp h0)
        have hcpos : 0 < A * Real.rpow 2 ((d : ℝ) / 2) := by
          rw [← hxnorm]
          exact norm_pos_iff.mpr hxne
        have hle := ContinuousLinearMap.le_opNorm
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x
        rw [hTxval, hxnorm] at hle
        have hstep : (A * Real.rpow 2 ((d : ℝ) / 2)) * (A * Real.rpow 2 ((d : ℝ) / 2))
            ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ *
                (A * Real.rpow 2 ((d : ℝ) / 2)) := by
          rw [← pow_two]; exact hle
        exact le_of_mul_le_mul_right hstep hcpos
    exact le_antisymm hupper hlower
  have native_cross_statopia_math_node_285616130_f4fe6419 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ) (i0 : Fin d) (hi0 : (i0 : ℕ) = 0)
    (W M : ℕ) (hW : 5 ≤ W) (hWM : W + 3 ≤ M)
    (e : Fin W ≃ (((({k : Fin d // k ≠ i0}) → Fin 2) × Fin 2) ⊕
        ((({k : Fin d // k ≠ i0}) × Fin 2) ⊕ Fin d)))
    (hcompose : ∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
        (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0),
      ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
        (hin : Theta.dim 0 = Theta1.dim 0)
        (hmid : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
        (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
        (∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j) ∧
        (∀ t : ℕ, t ≤ Theta2.depth → Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1)) ∧
        (∀ j : ℕ, j ≤ Theta.depth + 1 →
          Theta.dim j ≤ max ((Finset.range (Theta1.depth + 2)).sup Theta1.dim)
            ((Finset.range (Theta2.depth + 2)).sup Theta2.dim)) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2 ∧
        (∀ (x : Fin (Theta1.dim 0) → ℝ) (i : Fin (Theta2.dim (Theta2.depth + 1))),
          Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            Theta2.eval (fun q : Fin (Theta2.dim 0) =>
              Theta1.eval x (Fin.cast h12.symm q)) i))
    (hstep : ∀ (k : {k : Fin d // k ≠ i0}) (b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val)) (gam : Fin 2),
      (gam : ℕ) = (b : ℕ) % 2 →
      ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Theta.dim 0 = W) (hout : Theta.dim (Theta.depth + 1) = W),
        Theta.depth = 2 ∧
        (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ M) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) ∧
        ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
          u (e.symm (Sum.inr (Sum.inr k.val))) ∈ Set.Icc (0 : ℝ) 1 →
          ∀ i : Fin W,
            Theta.eval (fun j : Fin (Theta.dim 0) => u (Fin.cast h0 j))
                (Fin.cast hout.symm i) =
              if i = e.symm (Sum.inr (Sum.inl (k, gam))) then
                max (u (e.symm (Sum.inr (Sum.inl (k, gam)))))
                  (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (e.symm (Sum.inr (Sum.inr k.val)))))
              else u i),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Theta.dim 0 = W) (hout : Theta.dim (Theta.depth + 1) = W),
      Theta.depth = 2 * (∑ k : {k : Fin d // k ≠ i0}, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ M) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤
        ∏ k : {k : Fin d // k ≠ i0}, (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
      ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
        (∀ k : Fin d, u (e.symm (Sum.inr (Sum.inr k))) ∈ Set.Icc (0 : ℝ) 1) →
        (∀ (k : {k : Fin d // k ≠ i0}) (gam : Fin 2),
          u (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0) →
        ∀ i : Fin W,
          Theta.eval (fun j : Fin (Theta.dim 0) => u (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            (match e i with
              | Sum.inl (xi, sigma) => u i
              | Sum.inr (Sum.inr k) => u i
              | Sum.inr (Sum.inl (k, gam)) =>
                  Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                    (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val),
                      if (b : ℕ) % 2 = (gam : ℕ) then
                        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (e.symm (Sum.inr (Sum.inr k.val))))
                      else 0)) := by
    intro d hd ℓ i0 hi0 W M hW hWM e hcompose hstep
    classical
    let coord : Fin d → Fin W := fun k => e.symm (Sum.inr (Sum.inr k))
    let tl : {k : Fin d // k ≠ i0} → Fin 2 → Fin W := fun k γ => e.symm (Sum.inr (Sum.inl (k, γ)))
    have hcoord_inj : Function.Injective coord := by
      intro k k' h
      have h2 : e (coord k) = e (coord k') := congrArg e h
      simp only [coord, Equiv.apply_symm_apply] at h2
      exact Sum.inr_injective (Sum.inr_injective h2)
    have htl_eq : ∀ (k k' : {k : Fin d // k ≠ i0}) (γ γ' : Fin 2),
        tl k γ = tl k' γ' ↔ (k, γ) = (k', γ') := by
      intro k k' γ γ'
      constructor
      · intro h
        have h2 : e (tl k γ) = e (tl k' γ') := congrArg e h
        simp only [tl, Equiv.apply_symm_apply] at h2
        exact Sum.inl_injective (Sum.inr_injective h2)
      · intro h
        simp only [tl, h]
    have htl_ne_coord : ∀ (k : {k : Fin d // k ≠ i0}) (k' : Fin d) (γ : Fin 2),
        tl k γ ≠ coord k' := by
      intro k k' γ h
      have h2 : e (tl k γ) = e (coord k') := congrArg e h
      simp only [tl, coord, Equiv.apply_symm_apply] at h2
      have h3 : Sum.inl (k, γ) = Sum.inr k' := Sum.inr_injective h2
      cases h3
    have htl01 : ∀ k : {k : Fin d // k ≠ i0}, tl k (0 : Fin 2) ≠ tl k (1 : Fin 2) := by
      intro k h
      have h3 : (0 : Fin 2) = 1 := congrArg Prod.snd ((htl_eq k k 0 1).mp h)
      have h4 : (0 : ℕ) = 1 := congrArg Fin.val h3
      exact Nat.zero_ne_one h4
    have hmesh_nonneg : ∀ k : Fin d, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
      intro k
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    let ww : Fin d → ℝ := fun k => Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2)
    have hww_nonneg : ∀ k : Fin d, 0 ≤ ww k := by
      intro k
      exact Real.rpow_nonneg (hmesh_nonneg k) _
    have hlevKpos : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
      intro k
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
      positivity
    let tfun : Fin d → ℕ → ℝ := fun k n =>
      if h : n < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k ⟨n, h⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero else 0
    let Y : (k : Fin d) → Fin 2 → ℕ → ℝ → ℝ := fun k γ =>
      Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0)
        (fun n ih x =>
          if n % 2 = (γ : ℕ) then
            max (ih x) (ww k * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - tfun k n) 0 - max (tfun k n - x) 0))
          else ih x)
    have hY0 : ∀ (k : Fin d) (γ : Fin 2) (x : ℝ), Y k γ 0 x = 0 := by
      intro k γ x; rfl
    have htfun : ∀ (k : Fin d) (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)), tfun k (n : ℕ) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero := by
      intro k n
      show (if h : (n : ℕ) < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k ⟨(n : ℕ), h⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero else 0)
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero
      rw [dif_pos n.isLt]
    have hYstep_t : ∀ (k : Fin d) (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
        Y k γ ((n : ℕ) + 1) x =
          if (n : ℕ) % 2 = (γ : ℕ) then
            max (Y k γ (n : ℕ) x)
              (ww k * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - tfun k (n : ℕ)) 0
                - max (tfun k (n : ℕ) - x) 0))
          else Y k γ (n : ℕ) x := by
      intro k n γ x
      rfl
    have hYstep : ∀ (k : Fin d) (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
        Y k γ ((n : ℕ) + 1) x =
          if (n : ℕ) % 2 = (γ : ℕ) then
            max (Y k γ (n : ℕ) x)
              (ww k * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
                - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0))
          else Y k γ (n : ℕ) x := by
      intro k n γ x
      rw [hYstep_t k n γ x, htfun k n]
    have hdep : ∀ (k : Fin d),
        (∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
          Y k γ ((n : ℕ) + 1) x =
            ww k * ∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k),
              if (b : ℕ) ≤ (n : ℕ) ∧ (b : ℕ) % 2 = (γ : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x else 0) ∧
        (∀ (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (γ : Fin 2) (x : ℝ),
          0 ≤ Y k γ ((n : ℕ) + 1) x) := by
      intro k
      have h := native_cross_statopia_math_node_223618666_151d41a5 d hd ℓ k (Y k) (hY0 k) (hYstep k)
      exact ⟨h.1, fun n γ x => (h.2.1 n γ x).1⟩
    have htent_nonneg : ∀ (k : Fin d) (b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : ℝ), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x := by
      intro k b x
      exact (native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ k b).2.2.2.2.2.1 x
    have chain : ∀ (k : {k : Fin d // k ≠ i0}) (n : ℕ), 1 ≤ n → n ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val →
        ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Theta.dim 0 = W) (hout : Theta.dim (Theta.depth + 1) = W),
          Theta.depth = 2 * n ∧
          (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ M) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ n ∧
          ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
            u (coord k.val) ∈ Set.Icc (0 : ℝ) 1 →
            u (tl k 0) = 0 → u (tl k 1) = 0 →
            ∀ i : Fin W,
              Theta.eval (fun j : Fin (Theta.dim 0) => u (Fin.cast h0 j))
                  (Fin.cast hout.symm i) =
                if i = tl k 0 then Y k.val 0 n (u (coord k.val))
                else if i = tl k 1 then Y k.val 1 n (u (coord k.val))
                else u i := by
      intro k n
      induction n with
      | zero => intro hn1 _; omega
      | succ m ih =>
        intro hn1 hnk
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          have hKpos : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val := by omega
          let b0 : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) := ⟨0, hKpos⟩
          have hb0val : (b0 : ℕ) = 0 := rfl
          have hpar : ((0 : Fin 2) : ℕ) = (b0 : ℕ) % 2 := by simp [b0]
          obtain ⟨Step, h0Step, houtStep, hdepthStep, hwidStep, hnormStep, hvalStep⟩ := hstep k b0 (0 : Fin 2) hpar
          refine ⟨Step, h0Step, houtStep, ?_, hwidStep, ?_, ?_⟩
          · omega
          · simpa using hnormStep
          · intro u hu hcoord htl0 htl1 i
            simp only [Nat.succ_eq_add_one, Nat.zero_add]
            have hfa : (if (b0 : ℕ) ≤ 0 ∧ (b0 : ℕ) % 2 = 0 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b0 (u (coord k.val)) else 0)
                = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b0 (u (coord k.val)) := by simp [b0]
            have hs : (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val),
                  (if (b : ℕ) ≤ 0 ∧ (b : ℕ) % 2 = 0 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coord k.val)) else 0))
                = (if (b0 : ℕ) ≤ 0 ∧ (b0 : ℕ) % 2 = 0 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b0 (u (coord k.val)) else 0) := by
              apply Finset.sum_eq_single b0
              · intro b _ hb
                apply if_neg
                rintro ⟨h1, _⟩
                exact hb (Fin.ext (by rw [Nat.le_zero.mp h1, hb0val]))
              · intro hb
                exact absurd (Finset.mem_univ b0) hb
            have hsb : (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val),
                  (if (b : ℕ) ≤ 0 ∧ (b : ℕ) % 2 = 0 then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coord k.val)) else 0))
                = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b0 (u (coord k.val)) := by rw [hs, hfa]
            have hY01 : Y k.val 0 1 (u (coord k.val)) = ww k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b0 (u (coord k.val)) := by
              have h := (hdep k.val).1 b0 (0 : Fin 2) (u (coord k.val))
              rw [show ((b0 : ℕ) + 1) = 1 from by simp [b0]] at h
              have h0v : ((0 : Fin 2) : ℕ) = 0 := by simp
              rw [h0v, hb0val] at h
              rw [h, hsb]
            have hY11 : Y k.val 1 1 (u (coord k.val)) = 0 := by
              have h := hYstep k.val b0 (1 : Fin 2) (u (coord k.val))
              rw [show ((b0 : ℕ) + 1) = 1 from by simp [b0]] at h
              have hb : ¬ ((b0 : ℕ) % 2 = ((1 : Fin 2) : ℕ)) := by simp [b0]
              rw [if_neg hb, hY0] at h
              exact h
            have hv : Step.eval (fun j : Fin (Step.dim 0) => u (Fin.cast h0Step j)) (Fin.cast houtStep.symm i) =
                if i = tl k 0 then max (u (tl k 0)) (ww k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b0 (u (coord k.val))) else u i :=
              hvalStep u hu hcoord i
            by_cases hi0 : i = tl k 0
            · rw [hv]
              simp only [hi0]
              rw [hY01, htl0]
              exact max_eq_right (mul_nonneg (hww_nonneg k.val) (htent_nonneg k.val b0 (u (coord k.val))))
            · by_cases hi1 : i = tl k 1
              · rw [hv, if_neg hi0, if_pos hi1, hY11, hi1, htl1, if_neg (fun h => htl01 k h.symm)]
              · rw [hv, if_neg hi0, if_neg hi1, if_neg hi0]
        · obtain ⟨Ψ, h0Ψ, houtΨ, hdepthΨ, hwidΨ, hnormΨ, hvalΨ⟩ := ih (by omega) (by omega)
          have hmK' : m < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val := by omega
          let b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) := ⟨m, hmK'⟩
          let gam : Fin 2 := ⟨m % 2, Nat.mod_lt _ (by norm_num)⟩
          have hgam : (gam : ℕ) = (b : ℕ) % 2 := rfl
          obtain ⟨Step, h0Step, houtStep, hdepthStep, hwidStep, hnormStep, hvalStep⟩ := hstep k b gam hgam
          have h12 : Ψ.dim (Ψ.depth + 1) = Step.dim 0 := by rw [houtΨ, h0Step]
          obtain ⟨Theta, hdepth, hin, _, hout, _, _, hwidth, hsplitn, hvalC⟩ := hcompose Ψ Step h12
          refine ⟨Theta, hin.trans h0Ψ, hout.trans houtStep, ?_, ?_, ?_, ?_⟩
          · rw [hdepth, hdepthΨ, hdepthStep]; omega
          · intro j hj
            calc Theta.dim j ≤ max ((Finset.range (Ψ.depth + 2)).sup Ψ.dim) ((Finset.range (Step.depth + 2)).sup Step.dim) := hwidth j hj
              _ ≤ M := max_le (Finset.sup_le (fun r hr => hwidΨ r (by rw [Finset.mem_range] at hr; omega))) (Finset.sup_le (fun r hr => hwidStep r (by rw [Finset.mem_range] at hr; omega)))
          · have hsplit_nonneg : ∀ (A : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct A := by
              intro A
              unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
              apply Finset.prod_nonneg
              intro j hj
              unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
              apply Real.sSup_nonneg
              rintro c ⟨I, J, hI, hJ, rfl⟩
              unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
              by_cases h : I.Nonempty ∧ J.Nonempty
              · rw [if_pos h]; exact norm_nonneg _
              · rw [if_neg h]
            calc PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Ψ * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Step := hsplitn
              _ ≤ (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ m * Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) := mul_le_mul hnormΨ hnormStep (hsplit_nonneg Step) (pow_nonneg (Real.sqrt_nonneg _) m)
              _ = (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ (m + 1) := by rw [pow_succ]
          · intro u hu hcoord htl0 htl1 i
            let x : Fin (Ψ.dim 0) → ℝ := fun q => u (Fin.cast h0Ψ q)
            let z : ℝ := u (coord k.val)
            have hcast1 : ∀ {a c e : ℕ} (h1 : a = c) (h2 : c = e) (y : Fin a), Fin.cast h2 (Fin.cast h1 y) = Fin.cast (h1.trans h2) y := by
              intro a c e h1 h2 y
              exact Fin.ext (by simp)
            have hcast_irrel : ∀ {a c : ℕ} (h1 h2 : a = c) (y : Fin a), Fin.cast h1 y = Fin.cast h2 y := by
              intro a c h1 h2 y
              rw [Subsingleton.elim h1 h2]
            have hxval : ∀ (iW : Fin W), Ψ.eval x (Fin.cast houtΨ.symm iW) = if iW = tl k 0 then Y k.val 0 m z else if iW = tl k 1 then Y k.val 1 m z else u iW := by
              intro iW
              exact hvalΨ u hu hcoord htl0 htl1 iW
            have hYnonneg : ∀ (γ : Fin 2) (xx : ℝ), 0 ≤ Y k.val γ m xx := by
              intro γ xx
              have hm1 : m - 1 + 1 = m := by omega
              have hlt : m - 1 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val := by omega
              have h := (hdep k.val).2 ⟨m - 1, hlt⟩ γ xx
              rw [hm1] at h
              exact h
            have hbval : (b : ℕ) = m := rfl
            have hYstepz : ∀ (γ : Fin 2) (xx : ℝ), Y k.val γ (m + 1) xx = if m % 2 = (γ : ℕ) then max (Y k.val γ m xx) (ww k.val * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val / 2 - max (xx - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - xx) 0)) else Y k.val γ m xx := by
              intro γ xx
              have h := hYstep k.val b γ xx
              rw [show ((b : ℕ) + 1) = m + 1 from by rw [hbval], show (b : ℕ) = m from hbval] at h
              exact h
            have htent_tau : ∀ (xx : ℝ), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b xx = max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val / 2 - max (xx - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - xx) 0) := by
              intro xx
              have h1 := (native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ k.val b).1 xx
              have h2 := (native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ k.val b).2.1 xx
              rw [h2, ← h1]
            have hmax_mul : ∀ (c a : ℝ), 0 ≤ c → c * max 0 a = max 0 (c * a) := by
              intro c a hc
              by_cases ha : 0 ≤ a
              · rw [max_eq_right ha, max_eq_right (mul_nonneg hc ha)]
              · have ha' : a ≤ 0 := le_of_lt (not_le.mp ha)
                rw [max_eq_left ha', max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc ha'), mul_zero]
            have hmaxY : ∀ (γ : Fin 2) (xx : ℝ), max (Y k.val γ m xx) (ww k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b xx) = max (Y k.val γ m xx) (ww k.val * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val / 2 - max (xx - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - xx) 0)) := by
              intro γ xx
              rw [htent_tau xx, hmax_mul (ww k.val) _ (hww_nonneg k.val), ← max_assoc, max_eq_left (hYnonneg γ xx)]
            let w : Fin W → ℝ := fun iW => Ψ.eval x (Fin.cast houtΨ.symm iW)
            have hwv : ∀ (iW : Fin W), w iW = if iW = tl k 0 then Y k.val 0 m z else if iW = tl k 1 then Y k.val 1 m z else u iW := by
              intro iW; exact hxval iW
            have hw_nonneg : ∀ (iW : Fin W), 0 ≤ w iW := by
              intro iW
              rw [hwv iW]
              by_cases h0 : iW = tl k 0
              · rw [if_pos h0]; exact hYnonneg 0 z
              · by_cases h1 : iW = tl k 1
                · rw [if_neg h0, if_pos h1]; exact hYnonneg 1 z
                · rw [if_neg h0, if_neg h1]; exact hu iW
            have hcoord_ne0 : ¬ (coord k.val = tl k 0) := fun h => htl_ne_coord k k.val 0 h.symm
            have hcoord_ne1 : ¬ (coord k.val = tl k 1) := fun h => htl_ne_coord k k.val 1 h.symm
            have hwx : w (coord k.val) = z := by
              rw [hwv (coord k.val), if_neg hcoord_ne0, if_neg hcoord_ne1]
            have hw_coord : w (coord k.val) ∈ Set.Icc (0:ℝ) 1 := by
              rw [hwx]; exact hcoord
            have hfunEq : (fun q : Fin (Step.dim 0) => Ψ.eval x (Fin.cast h12.symm q)) = (fun q : Fin (Step.dim 0) => w (Fin.cast h0Step q)) := by
              funext q
              show Ψ.eval x (Fin.cast h12.symm q) = Ψ.eval x (Fin.cast houtΨ.symm (Fin.cast h0Step q))
              rw [hcast1 h0Step houtΨ.symm q]
            have hstepv : Step.eval (fun j : Fin (Step.dim 0) => w (Fin.cast h0Step j)) (Fin.cast houtStep.symm i) = if i = tl k gam then max (w (tl k gam)) (ww k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (w (coord k.val))) else w i :=
              hvalStep w hw_nonneg hw_coord i
            have hLHS : Theta.eval (fun j : Fin (Theta.dim 0) => u (Fin.cast (hin.trans h0Ψ) j)) (Fin.cast (hout.trans houtStep).symm i) = Step.eval (fun q : Fin (Step.dim 0) => w (Fin.cast h0Step q)) (Fin.cast houtStep.symm i) := by
              have hfun1 : (fun j : Fin (Theta.dim 0) => u (Fin.cast (hin.trans h0Ψ) j)) = (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j)) := by
                funext j
                exact (congrArg u (hcast1 hin h0Ψ j)).symm
              have hidx : Fin.cast (hout.trans houtStep).symm i = Fin.cast hout.symm (Fin.cast houtStep.symm i) := by
                rw [hcast1 houtStep.symm hout.symm i]
              rw [hfun1, hidx]
              rw [hvalC x (Fin.cast houtStep.symm i), hfunEq]
            rw [hLHS, hstepv, hwx]
            have hw_tl0 : w (tl k 0) = Y k.val 0 m z := by rw [hwv (tl k 0), if_pos rfl]
            have hw_tl1 : w (tl k 1) = Y k.val 1 m z := by
              rw [hwv (tl k 1), if_neg (fun h => htl01 k h.symm), if_pos rfl]
            by_cases hm2 : m % 2 = 0
            · have hgam0 : gam = (0 : Fin 2) := Fin.ext (by simp [gam, hm2])
              rw [hgam0]
              have hY0s : Y k.val 0 (m + 1) z = max (Y k.val 0 m z) (ww k.val * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val / 2 - max (z - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - z) 0)) := by
                rw [hYstepz 0 z, if_pos (by simp [hm2])]
              have hY1s : Y k.val 1 (m + 1) z = Y k.val 1 m z := by
                rw [hYstepz 1 z, if_neg (by simp [hm2])]
              by_cases hi0 : i = tl k 0
              · simp only [if_pos hi0]
                rw [hw_tl0, hmaxY 0 z, ← hY0s]
              · by_cases hi1 : i = tl k 1
                · simp only [if_neg hi0, if_pos hi1]
                  rw [hi1, hw_tl1, hY1s]
                · simp only [if_neg hi0, if_neg hi1]
                  rw [hwv i]
                  simp only [if_neg hi0, if_neg hi1]
            · have hm1 : m % 2 = 1 := by omega
              have hgam1 : gam = (1 : Fin 2) := Fin.ext (by simp [gam, hm1])
              rw [hgam1]
              have hY0s : Y k.val 0 (m + 1) z = Y k.val 0 m z := by
                rw [hYstepz 0 z, if_neg (by simp [hm1])]
              have hY1s : Y k.val 1 (m + 1) z = max (Y k.val 1 m z) (ww k.val * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val / 2 - max (z - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - z) 0)) := by
                rw [hYstepz 1 z, if_pos (by simp [hm1])]
              by_cases hi0 : i = tl k 0
              · have hne : ¬ (i = tl k 1) := fun h => htl01 k (by rw [← hi0, h])
                simp only [if_neg hne, if_pos hi0]
                rw [hi0, hw_tl0, hY0s]
              · by_cases hi1 : i = tl k 1
                · simp only [if_pos hi1, if_neg hi0]
                  rw [hw_tl1, hmaxY 1 z, ← hY1s]
                · simp only [if_neg hi1, if_neg hi0]
                  rw [hwv i]
                  simp only [if_neg hi0, if_neg hi1]
    have coordNet : ∀ (k : {k : Fin d // k ≠ i0}),
        ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Theta.dim 0 = W) (hout : Theta.dim (Theta.depth + 1) = W),
          Theta.depth = 2 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val ∧
          (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ M) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
          ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
            u (coord k.val) ∈ Set.Icc (0 : ℝ) 1 →
            u (tl k 0) = 0 → u (tl k 1) = 0 →
            ∀ i : Fin W,
              Theta.eval (fun j : Fin (Theta.dim 0) => u (Fin.cast h0 j))
                  (Fin.cast hout.symm i) =
                (match e i with
                  | Sum.inr (Sum.inl (k', gam)) =>
                      if k' = k then Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                        (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val), if (b : ℕ) % 2 = (gam : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coord k.val)) else 0)
                      else u i
                  | _ => u i) := by
      intro k
      obtain ⟨Theta, h0, hout, hdepth, hwid, hnorm, hval⟩ := chain k (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) (by have := hlevKpos k.val; omega) le_rfl
      refine ⟨Theta, h0, hout, hdepth, hwid, hnorm, ?_⟩
      intro u hu hcoord htl0 htl1 i
      have hYsum : ∀ (gam : Fin 2), Y k.val gam (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) (u (coord k.val)) =
          Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
            (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val), if (b : ℕ) % 2 = (gam : ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coord k.val)) else 0) := by
        intro gam
        have hlt : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val - 1 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val := by have := hlevKpos k.val; omega
        have h := (hdep k.val).1 ⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val - 1, hlt⟩ gam (u (coord k.val))
        rw [show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val - 1 + 1 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val from by have := hlevKpos k.val; omega] at h
        rw [h]
        congr 1
        apply Finset.sum_congr rfl
        intro b _
        have hbK : (b : ℕ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val - 1 := by have := b.isLt; omega
        by_cases hg : (b : ℕ) % 2 = (gam : ℕ)
        · rw [if_pos ⟨hbK, hg⟩, if_pos hg]
        · rw [if_neg (fun hc => hg hc.2), if_neg hg]
      have htl_apply : ∀ (k' : {k : Fin d // k ≠ i0}) (g : Fin 2), e (tl k' g) = Sum.inr (Sum.inl (k', g)) := fun k' g => Equiv.apply_symm_apply e _
      rw [hval u hu hcoord htl0 htl1 i, hYsum 0, hYsum 1]
      cases hh : e i with
      | inl x =>
          obtain ⟨xi, sigma⟩ := x
          have h0' : i ≠ tl k 0 := by
            intro hc
            have h2 : e i = Sum.inr (Sum.inl (k, (0 : Fin 2))) := by rw [hc]; exact htl_apply k 0
            rw [hh] at h2
            cases h2
          have h1' : i ≠ tl k 1 := by
            intro hc
            have h2 : e i = Sum.inr (Sum.inl (k, (1 : Fin 2))) := by rw [hc]; exact htl_apply k 1
            rw [hh] at h2
            cases h2
          rw [if_neg h0', if_neg h1']
      | inr y =>
          cases y with
          | inl kg =>
              obtain ⟨k', gam⟩ := kg
              dsimp only
              by_cases hk : k' = k
              · rw [hk] at hh ⊢
                fin_cases gam
                · have hi : i = tl k (0 : Fin 2) := by
                    apply e.injective
                    rw [hh]
                    exact (htl_apply k 0).symm
                  rw [if_pos hi, if_pos rfl]
                  rfl
                · have hi : i = tl k (1 : Fin 2) := by
                    apply e.injective
                    rw [hh]
                    exact (htl_apply k 1).symm
                  rw [if_neg (fun hc => htl01 k (hc.symm.trans hi)), if_pos hi, if_pos rfl]
                  rfl
              · have h0' : i ≠ tl k 0 := by
                  intro hc
                  have h2 : e i = Sum.inr (Sum.inl (k, (0 : Fin 2))) := by rw [hc]; exact htl_apply k 0
                  rw [hh] at h2
                  exact hk (congrArg Prod.fst (Sum.inl_injective (Sum.inr_injective h2)))
                have h1' : i ≠ tl k 1 := by
                  intro hc
                  have h2 : e i = Sum.inr (Sum.inl (k, (1 : Fin 2))) := by rw [hc]; exact htl_apply k 1
                  rw [hh] at h2
                  exact hk (congrArg Prod.fst (Sum.inl_injective (Sum.inr_injective h2)))
                rw [if_neg h0', if_neg h1', if_neg hk]
          | inr k' =>
              have h0' : i ≠ tl k 0 := by
                intro hc
                have h2 : e i = Sum.inr (Sum.inl (k, (0 : Fin 2))) := by rw [hc]; exact htl_apply k 0
                rw [hh] at h2
                have h3 : Sum.inr k' = Sum.inl (k, (0 : Fin 2)) := Sum.inr_injective h2
                cases h3
              have h1' : i ≠ tl k 1 := by
                intro hc
                have h2 : e i = Sum.inr (Sum.inl (k, (1 : Fin 2))) := by rw [hc]; exact htl_apply k 1
                rw [hh] at h2
                have h3 : Sum.inr k' = Sum.inl (k, (1 : Fin 2)) := Sum.inr_injective h2
                cases h3
              rw [if_neg h0', if_neg h1']
    let TI := {k : Fin d // k ≠ i0}
    let out : Finset TI → (Fin W → ℝ) → Fin W → ℝ := fun S u i =>
      match e i with
      | Sum.inr (Sum.inl (k, gam)) =>
        if k ∈ S then Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
          (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val), if (b : ℕ) % 2 = (gam : ℕ) then
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coord k.val)) else 0)
        else u i
      | _ => u i
    have out_coord : ∀ S u k, out S u (coord k) = u (coord k) := by
      intros; simp [out, coord]
    have out_tl : ∀ S u k gam, out S u (tl k gam) =
        if k ∈ S then Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
          (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val), if (b : ℕ) % 2 = (gam : ℕ) then
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coord k.val)) else 0) else u (tl k gam) := by
      intros; simp [out, tl]
    have snonneg : ∀ Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ := by
      intro Θ
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      refine Finset.prod_nonneg (fun j _ => ?_)
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_nonneg
      rintro c ⟨I, J, hI, hJ, rfl⟩
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    have many : ∀ S : Finset TI, S.Nonempty →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Θ.dim 0 = W) (hout : Θ.dim (Θ.depth + 1) = W),
          Θ.depth = 2 * (∑ k ∈ S, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
          (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ M) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ ∏ k ∈ S, (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val ∧
          ∀ (u : Fin W → ℝ), (∀ i, 0 ≤ u i) →
            (∀ k, u (coord k) ∈ Set.Icc (0 : ℝ) 1) →
            (∀ k gam, u (tl k gam) = 0) →
            ∀ i, Θ.eval (fun j => u (Fin.cast hin j)) (Fin.cast hout.symm i) = out S u i := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert k S hk ih =>
        intro _
        by_cases hS : S.Nonempty
        · obtain ⟨Ψ, h0Ψ, hoΨ, hdΨ, hwΨ, hnΨ, hvΨ⟩ := ih hS
          obtain ⟨K, h0K, hoK, hdK, hwK, hnK, hvK⟩ := coordNet k
          have h12 : Ψ.dim (Ψ.depth + 1) = K.dim 0 := hoΨ.trans h0K.symm
          obtain ⟨Θ, hdΘ, hiΘ, _, hoΘ, _, _, hwΘ, hnΘ, hvΘ⟩ := hcompose Ψ K h12
          refine ⟨Θ, hiΘ.trans h0Ψ, hoΘ.trans hoK, ?_, ?_, ?_, ?_⟩
          · rw [hdΘ, hdΨ, hdK, Finset.sum_insert hk]; omega
          · intro j hj
            refine (hwΘ j hj).trans (max_le ?_ ?_)
            · exact Finset.sup_le (fun r hr => hwΨ r (by have := Finset.mem_range.mp hr; omega))
            · exact Finset.sup_le (fun r hr => hwK r (by have := Finset.mem_range.mp hr; omega))
          · calc
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Ψ * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct K := hnΘ
              _ ≤ (∏ r ∈ S, (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ r.val)) ^ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ r.val) *
                  (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val :=
                mul_le_mul hnΨ hnK (snonneg K) (Finset.prod_nonneg (fun _ _ => pow_nonneg (Real.sqrt_nonneg _) _))
              _ = _ := by rw [Finset.prod_insert hk, mul_comm]
          · intro u hu hc ht i
            let x : Fin (Ψ.dim 0) → ℝ := fun j => u (Fin.cast h0Ψ j)
            let v : Fin W → ℝ := fun q => Ψ.eval x (Fin.cast hoΨ.symm q)
            have hv : ∀ q, v q = out S u q := fun q => hvΨ u hu hc ht q
            have hv_nonneg : ∀ q, 0 ≤ v q := by
              intro q; rw [hv q]; dsimp [out]
              split <;> try exact hu q
              split_ifs
              · exact mul_nonneg (Real.rpow_nonneg (hmesh_nonneg _) _)
                  (Finset.sum_nonneg (fun b _ => by split_ifs; exact htent_nonneg _ b _; exact le_rfl))
              · exact hu q
            have hvc : ∀ r, v (coord r) = u (coord r) := by
              intro r; rw [hv, out_coord]
            have hvt : ∀ gam, v (tl k gam) = 0 := by
              intro gam; rw [hv, out_tl, if_neg hk, ht]
            have hh : ∀ q, K.eval (fun j => v (Fin.cast h0K j)) (Fin.cast hoK.symm q) =
                out (insert k S) u q := by
              intro q
              rw [hvK v hv_nonneg (by rw [hvc]; exact hc k) (hvt 0) (hvt 1) q]
              dsimp [out]
              cases heq : e q with
              | inl a => simpa only [out, heq] using hv q
              | inr a =>
                cases a with
                | inr r => simpa only [out, heq] using hv q
                | inl kg =>
                  obtain ⟨r, gam⟩ := kg
                  dsimp only
                  by_cases hr : r = k
                  · subst r
                    rw [if_pos rfl, if_pos (Finset.mem_insert_self _ _), hvc]
                  · rw [if_neg hr, hv q]
                    simp only [out, heq, Finset.mem_insert, hr, false_or]
                    rfl
            have hin : (fun j => u (Fin.cast (hiΘ.trans h0Ψ) j)) =
                (fun j => x (Fin.cast hiΘ j)) := by
              funext j; rfl
            have hmid : (fun q => Ψ.eval x (Fin.cast h12.symm q)) =
                (fun j => v (Fin.cast h0K j)) := by
              funext q; rfl
            rw [hin]
            have ho : Fin.cast (hoΘ.trans hoK).symm i = Fin.cast hoΘ.symm (Fin.cast hoK.symm i) := Fin.ext rfl
            rw [ho, hvΘ x (Fin.cast hoK.symm i), hmid]
            exact hh i
        · have hSE : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          subst S
          obtain ⟨K, h0K, hoK, hdK, hwK, hnK, hvK⟩ := coordNet k
          refine ⟨K, h0K, hoK, ?_, hwK, ?_, ?_⟩
          · simpa using hdK
          · simpa using hnK
          · intro u hu hc ht i
            rw [hvK u hu (hc k) (ht k 0) (ht k 1) i]
            dsimp [out]
            cases heq : e i with
            | inl a => rfl
            | inr a =>
              cases a with
              | inr r => rfl
              | inl rg =>
                obtain ⟨r, gam⟩ := rg
                simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
                by_cases h : r = k
                · subst r; simp
                · simp [h]
    have hTI : (Finset.univ : Finset TI).Nonempty := by
      let k1 : Fin d := ⟨1, by omega⟩
      have hne : k1 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [k1] at this; omega
      exact ⟨⟨k1,hne⟩, Finset.mem_univ _⟩
    obtain ⟨Θ, hi, ho, hd', hw, hn, hv⟩ := many Finset.univ hTI
    refine ⟨Θ, hi, ho, ?_, hw, ?_, ?_⟩
    · simpa using hd'
    · simpa using hn
    · intro u hu hc ht i
      rw [hv u hu hc ht i]
      cases heq : e i with
      | inl a => simp only [out, heq]
      | inr a =>
        cases a with
        | inr r => simp only [out, heq]
        | inl kg =>
          obtain ⟨k,gam⟩ := kg
          simp [out, heq, coord]
  have native_cross_statopia_math_node_1077073016_1a861ee7 : ∀ (I J : Finset (Fin 4))
    (hI : ¬ ((1 : Fin 4) ∈ I ∧ (2 : Fin 4) ∈ I))
    (hJ : ¬ ((2 : Fin 4) ∈ J ∧ (3 : Fin 4) ∈ J)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      (!![Real.sqrt (1 / 2), 0, -Real.sqrt (1 / 2), -Real.sqrt (1 / 2);
         Real.sqrt (1 / 2), 0, Real.sqrt (1 / 2), Real.sqrt (1 / 2);
         -Real.sqrt (1 / 2), 0, -Real.sqrt (1 / 2), -Real.sqrt (1 / 2);
         0, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) I J ≤ 1 := by
    intro I J hI hJ
    set s : ℝ := Real.sqrt (1 / 2) with hs
    rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm]
    by_cases hIJ : I.Nonempty ∧ J.Nonempty
    · simp only [hIJ, if_true]
      rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
      simp only [LinearMap.coe_toContinuousLinearMap', one_mul]
      have hs2 : s * s = 1 / 2 := by
        rw [hs, ← pow_two]
        exact Real.sq_sqrt (by norm_num)
      have expand4 : ∀ (f : Fin 4 → ℝ), (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := by
        intro f
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp
        ring
      have toF4 : ∀ (t : Finset (Fin 4)) (g : Fin 4 → ℝ),
          (∑ i : ↥t, g ↑i) = ∑ i : Fin 4, if i ∈ t then g i else 0 := by
        intro t g
        have h1 : (∑ i : ↥t, g ↑i) = ∑ i ∈ t, g i :=
          (Finset.sum_subtype t (fun x => Iff.rfl) g).symm
        have h2 : (∑ i ∈ t, g i) = ∑ i : Fin 4, if i ∈ t then g i else 0 := by
          conv_lhs => rw [show t = Finset.univ.filter (fun i : Fin 4 => i ∈ t) from by ext i; simp]
          rw [Finset.sum_filter]
        rw [h1, h2]
      set W : Matrix (Fin 4) (Fin 4) ℝ :=
        !![s, 0, -s, -s; s, 0, s, s; -s, 0, -s, -s; 0, 1, 0, 0] with hW
      show ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => W ↑i ↑j)) x‖ ≤ ‖x‖
      set M : Matrix ↥I ↥J ℝ := fun (i : ↥I) (j : ↥J) => W ↑i ↑j with hM
      have hXex : ∃ X : Fin 4 → ℝ, (∀ (j : Fin 4) (hj : j ∈ J), X j = x.ofLp ⟨j, hj⟩) ∧
          (∀ j : Fin 4, j ∉ J → X j = 0) := by
        refine ⟨fun j => if h : j ∈ J then x.ofLp ⟨j, h⟩ else 0, ?_, ?_⟩
        · intro j hj
          exact dif_pos hj
        · intro j hj
          exact dif_neg hj
      obtain ⟨X, hXin, hXout⟩ := hXex
      have hX23 : X 2 * X 3 = 0 := by
        rcases not_and_or.mp hJ with h2 | h3
        · rw [hXout 2 h2, zero_mul]
        · rw [hXout 3 h3, mul_zero]
      have hV : (X 2 + X 3) ^ 2 = (X 2) ^ 2 + (X 3) ^ 2 := by nlinarith [hX23]
      have hR : ‖x‖ ^ 2 = ∑ j : Fin 4, (X j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [show (∑ j : ↥J, (x.ofLp j) ^ 2) = ∑ j : ↥J, (X ↑j) ^ 2 from
          Finset.sum_congr rfl (fun j _ => by rw [hXin ↑j j.property])]
        rw [toF4 J (fun j => (X j) ^ 2)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hj : j ∈ J
        · simp only [hj, if_true]
        · simp only [hj, if_false, hXout j hj]
          ring
      have hMx : ∀ i : ↥I, ((Matrix.toEuclideanLin M) x).ofLp i = ∑ j : Fin 4, W ↑i j * X j := by
        intro i
        rw [hM, Matrix.ofLp_toEuclideanLin_apply]
        have step0 : (Matrix.mulVec (fun (i : ↥I) (j : ↥J) => W ↑i ↑j) x.ofLp) i
            = ∑ j : ↥J, W ↑i ↑j * x.ofLp j := rfl
        have step1 : (∑ j : ↥J, W ↑i ↑j * x.ofLp j) = ∑ j : ↥J, W ↑i ↑j * X ↑j :=
          Finset.sum_congr rfl (fun j _ => by rw [hXin ↑j j.property])
        have step2 : (∑ j : ↥J, W ↑i ↑j * X ↑j) = ∑ j : Fin 4, W ↑i j * X j := by
          rw [← Finset.sum_subtype J (fun x => Iff.rfl) (fun j => W ↑i j * X j)]
          exact Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => by simp [hXout j hj])
        rw [step0, step1, step2]
      have hL : ‖(Matrix.toEuclideanLin M) x‖ ^ 2
          = ∑ i : Fin 4, if i ∈ I then (∑ j : Fin 4, W i j * X j) ^ 2 else 0 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, hMx]
        rw [toF4 I (fun i => (∑ j : Fin 4, W i j * X j) ^ 2)]
      have hMain : (∑ i : Fin 4, if i ∈ I then (∑ j : Fin 4, W i j * X j) ^ 2 else 0)
          ≤ ∑ j : Fin 4, (X j) ^ 2 := by
        have hs2' : s ^ 2 = 1 / 2 := by rw [pow_two]; exact hs2
        have hl0 : (∑ j : Fin 4, W 0 j * X j) = s * (X 0 - (X 2 + X 3)) := by
          rw [expand4, hW]; simp; ring
        have hl1 : (∑ j : Fin 4, W 1 j * X j) = s * (X 0 + (X 2 + X 3)) := by
          rw [expand4, hW]; simp; ring
        have hl2 : (∑ j : Fin 4, W 2 j * X j) = s * (-(X 0 + (X 2 + X 3))) := by
          rw [expand4, hW]; simp; ring
        have hl3 : (∑ j : Fin 4, W 3 j * X j) = X 1 := by
          rw [expand4, hW]; simp
        have hb0 : (∑ j : Fin 4, W 0 j * X j) ^ 2 = (1 / 2) * (X 0 - (X 2 + X 3)) ^ 2 := by
          rw [hl0, mul_pow, hs2']
        have hb1 : (∑ j : Fin 4, W 1 j * X j) ^ 2 = (1 / 2) * (X 0 + (X 2 + X 3)) ^ 2 := by
          rw [hl1, mul_pow, hs2']
        have hb2 : (∑ j : Fin 4, W 2 j * X j) ^ 2 = (1 / 2) * (X 0 + (X 2 + X 3)) ^ 2 := by
          rw [hl2, mul_pow, hs2']
          ring
        have hb3 : (∑ j : Fin 4, W 3 j * X j) ^ 2 = (X 1) ^ 2 := by rw [hl3]
        have kpair : (1 / 2) * (X 0 - (X 2 + X 3)) ^ 2 + (1 / 2) * (X 0 + (X 2 + X 3)) ^ 2
            = (X 0) ^ 2 + (X 2 + X 3) ^ 2 := by ring
        have ksub : (1 / 2) * (X 0 - (X 2 + X 3)) ^ 2 ≤ (X 0) ^ 2 + (X 2 + X 3) ^ 2 := by
          nlinarith [sq_nonneg (X 0 + (X 2 + X 3))]
        have kadd : (1 / 2) * (X 0 + (X 2 + X 3)) ^ 2 ≤ (X 0) ^ 2 + (X 2 + X 3) ^ 2 := by
          nlinarith [sq_nonneg (X 0 - (X 2 + X 3))]
        have hone : (if (3 : Fin 4) ∈ I then (X 1) ^ 2 else 0) ≤ (X 1) ^ 2 := by
          split_ifs with h
          · exact le_rfl
          · exact sq_nonneg (X 1)
        have hR4 : (∑ j : Fin 4, (X j) ^ 2)
            = (X 0) ^ 2 + (X 1) ^ 2 + (X 2) ^ 2 + (X 3) ^ 2 := by rw [expand4]
        rw [hR4, expand4, hb0, hb1, hb2, hb3]
        by_cases hc0 : (0 : Fin 4) ∈ I
        · by_cases hc1 : (1 : Fin 4) ∈ I
          · have hc2 : (2 : Fin 4) ∉ I := fun h => hI ⟨hc1, h⟩
            simp only [hc0, hc1, hc2, if_true, if_false]
            rw [kpair, hV]
            linarith [hone]
          · by_cases hc2 : (2 : Fin 4) ∈ I
            · simp only [hc0, hc1, hc2, if_true, if_false]
              linarith [kpair, hone, hV]
            · simp only [hc0, hc1, hc2, if_true, if_false]
              linarith [ksub, hone, hV]
        · by_cases hc1 : (1 : Fin 4) ∈ I
          · have hc2 : (2 : Fin 4) ∉ I := fun h => hI ⟨hc1, h⟩
            simp only [hc0, hc1, hc2, if_true, if_false]
            linarith [kadd, hone, hV]
          · by_cases hc2 : (2 : Fin 4) ∈ I
            · simp only [hc0, hc1, hc2, if_true, if_false]
              linarith [kadd, hone, hV]
            · simp only [hc0, hc1, hc2, if_true, if_false]
              linarith [hone, sq_nonneg (X 0), sq_nonneg (X 2), sq_nonneg (X 3)]
      have hsq : ‖(Matrix.toEuclideanLin M) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hL, hR]
        exact hMain
      have hfin := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg x)] at hfin
      exact hfin
    · rw [if_neg hIJ]
      exact zero_le_one
  have native_cross_statopia_math_node_3345600802_ddfd03e1 : ∀ (J : Finset (Fin 4))
    (hJ : ¬ ((1 : Fin 4) ∈ J ∧ (2 : Fin 4) ∈ J)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      (!![Real.sqrt (1 / 2), Real.sqrt (1 / 2), Real.sqrt (1 / 2), 0;
         0, 0, 0, 1] : Matrix (Fin 2) (Fin 4) ℝ)
      (Finset.univ : Finset (Fin 2)) J ≤ 1 := by
    intro J hJ
    classical
    set s : ℝ := Real.sqrt (1 / 2) with hsdef
    have hss : s * s = 1 / 2 := by
      rw [hsdef, ← pow_two]
      exact Real.sq_sqrt (by norm_num)
    set W : Matrix (Fin 2) (Fin 4) ℝ := !![s, s, s, 0; 0, 0, 0, 1] with hW
    have hW00 : W 0 0 = s := by rw [hW]; simp
    have hW01 : W 0 1 = s := by rw [hW]; simp
    have hW02 : W 0 2 = s := by rw [hW]; simp
    have hW03 : W 0 3 = 0 := by rw [hW]; simp
    have hW10 : W 1 0 = 0 := by rw [hW]; simp
    have hW11 : W 1 1 = 0 := by rw [hW]; simp
    have hW12 : W 1 2 = 0 := by rw [hW]; simp
    have hW13 : W 1 3 = 1 := by rw [hW]; simp
    by_cases hne : J.Nonempty
    · rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm, if_pos ⟨⟨0, Finset.mem_univ 0⟩, hne⟩]
      set M : Matrix (↥(Finset.univ : Finset (Fin 2))) (↥J) ℝ := fun i j => W ↑i ↑j with hM
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
      intro x
      rw [one_mul]
      set y : Fin 4 → ℝ := fun k => if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0 with hy
      have hy_mem : ∀ (k : Fin 4) (hk : k ∈ J), y k = x.ofLp ⟨k, hk⟩ := by
        intro k hk
        simp only [hy, dif_pos hk]
      have hy_not : ∀ (k : Fin 4), k ∉ J → y k = 0 := by
        intro k hk
        simp only [hy, dif_neg hk]
      have hrow : ∀ i : ↥(Finset.univ : Finset (Fin 2)),
          (∑ j : ↥J, W ↑i ↑j * x.ofLp j) = ∑ k : Fin 4, W ↑i k * y k := by
        intro i
        calc (∑ j : ↥J, W ↑i ↑j * x.ofLp j)
            = ∑ j : ↥J, W ↑i ↑j * y ↑j := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              simp only [hy_mem ↑j j.2]
          _ = ∑ k : Fin 4, W ↑i k * y k :=
              Eq.trans (Finset.sum_coe_sort J (fun k => W ↑i k * y k))
                (Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => by simp [hy, hk]))
      have hkey : ∀ i : ↥(Finset.univ : Finset (Fin 2)),
          ‖((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x).ofLp i‖ ^ 2
            = (∑ j : ↥J, W ↑i ↑j * x.ofLp j) ^ 2 := by
        intro i
        rw [LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toEuclideanLin_apply,
          Real.norm_eq_abs, sq_abs]
        simp only [Matrix.mulVec, dotProduct]
        rfl
      have hfx : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x‖ ^ 2
          = (s * (y 0 + y 1 + y 2)) ^ 2 + (y 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [hkey, hrow]
        rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 2))
          (fun i : Fin 2 => (∑ k : Fin 4, W i k * y k) ^ 2)]
        rw [Fin.sum_univ_two]
        have e0 : (∑ k : Fin 4, W 0 k * y k) = s * (y 0 + y 1 + y 2) := by
          rw [Fin.sum_univ_four, hW00, hW01, hW02, hW03]
          ring
        have e1 : (∑ k : Fin 4, W 1 k * y k) = y 3 := by
          rw [Fin.sum_univ_four, hW10, hW11, hW12, hW13]
          ring
        rw [e0, e1]
      have hxnorm : ‖x‖ ^ 2 = ∑ k : Fin 4, (y k) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : (∑ j : ↥J, (y ↑j) ^ 2) = ∑ k : Fin 4, (y k) ^ 2 :=
          Eq.trans (Finset.sum_coe_sort J (fun k => (y k) ^ 2))
            (Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => by simp [hy, hk]))
        rw [← h1]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Real.norm_eq_abs, sq_abs]
        simp only [hy_mem ↑j j.2]
      have h12 : y 1 * y 2 = 0 := by
        rcases not_and_or.mp hJ with h | h
        · rw [hy_not 1 h]; ring
        · rw [hy_not 2 h]; ring
      have hsq : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hfx, hxnorm, Fin.sum_univ_four]
        have hineq : (y 0 + y 1 + y 2) ^ 2 ≤ 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
          nlinarith [sq_nonneg (y 0 - y 1 - y 2), h12]
        have hs2 : s ^ 2 = 1 / 2 := by rw [pow_two]; exact hss
        have hsq1 : (s * (y 0 + y 1 + y 2)) ^ 2 = (1 / 2) * (y 0 + y 1 + y 2) ^ 2 := by
          rw [mul_pow, hs2]
        rw [hsq1]
        nlinarith [hineq]
      calc ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x‖
          = Real.sqrt (‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)
    · rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm, if_neg (fun h => hne h.2)]
      norm_num
  have native_cross_statopia_math_node_3737643317_d6e359a6 : ∀ (c : ℝ) (hc : 0 ≤ c) (I : Finset (Fin 4))
    (hI : ¬ ((2 : Fin 4) ∈ I ∧ (3 : Fin 4) ∈ I)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) I Finset.univ ≤
      Real.sqrt (1 + c ^ 2) := by
    intro c hc I hI
    rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm]
    by_cases hne : I.Nonempty ∧ (Finset.univ : Finset (Fin 2)).Nonempty
    · rw [if_pos hne]
      let A : Matrix ↥I ↥(Finset.univ : Finset (Fin 2)) ℝ :=
        fun (i : ↥I) (j : ↥(Finset.univ : Finset (Fin 2))) =>
          (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) ↑i ↑j
      change PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ≤ Real.sqrt (1 + c ^ 2)
      rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) ?_
      intro x
      rw [LinearMap.coe_toContinuousLinearMap']
      have hkey : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤ (1 + c ^ 2) * ‖x‖ ^ 2 := by
        have hsum2 : ∀ g : ↥(Finset.univ : Finset (Fin 2)) → ℝ,
            (∑ j : ↥(Finset.univ : Finset (Fin 2)), g j)
              = g ⟨(0 : Fin 2), Finset.mem_univ _⟩ + g ⟨(1 : Fin 2), Finset.mem_univ _⟩ := by
          intro g
          have step1 : (∑ j : ↥(Finset.univ : Finset (Fin 2)), g j)
              = ∑ k : Fin 2, g ⟨k, Finset.mem_univ k⟩ := by
            rw [← Finset.sum_coe_sort (Finset.univ : Finset (Fin 2))
              (fun k : Fin 2 => g ⟨k, Finset.mem_univ k⟩)]
          rw [step1, Fin.sum_univ_two]
        have hL : ‖(Matrix.toEuclideanLin A) x‖ ^ 2
            = ∑ i : ↥I, ((A.mulVec x.ofLp) i) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          apply Finset.sum_congr rfl
          intro i _
          rw [Matrix.ofLp_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]
        have hxnorm : ‖x‖ ^ 2
            = (x.ofLp ⟨(0 : Fin 2), Finset.mem_univ _⟩) ^ 2
              + (x.ofLp ⟨(1 : Fin 2), Finset.mem_univ _⟩) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, hsum2 (fun j => ‖x.ofLp j‖ ^ 2)]
          rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        have hbound : (∑ i : ↥I, ((A.mulVec x.ofLp) i) ^ 2)
            ≤ (1 + c ^ 2) * ((x.ofLp ⟨(0 : Fin 2), Finset.mem_univ _⟩) ^ 2
                + (x.ofLp ⟨(1 : Fin 2), Finset.mem_univ _⟩) ^ 2) := by
          set u : ℝ := x.ofLp ⟨(0 : Fin 2), Finset.mem_univ _⟩ with hu
          set v : ℝ := x.ofLp ⟨(1 : Fin 2), Finset.mem_univ _⟩ with hv
          have hrow : ∀ i : ↥I,
              (A.mulVec x.ofLp) i
                = (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) ↑i 0 * u
                  + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) ↑i 1 * v := by
            intro i
            simp only [Matrix.mulVec, dotProduct]
            rw [hsum2 (fun j => A i j * x.ofLp j)]
          have htrans : (∑ i : ↥I, ((A.mulVec x.ofLp) i) ^ 2)
              = ∑ i : ↥I,
                  (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) ↑i 0 * u
                    + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) ↑i 1 * v) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hrow i]
          rw [htrans]
          rw [Finset.sum_coe_sort I (fun k => (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                    + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2))]
          have hW00 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 0 0 = 1 := by simp
          have hW01 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 0 1 = 0 := by simp
          have hW10 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 1 0 = 0 := by simp
          have hW11 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 1 1 = 1 := by simp
          have hW20 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 2 0 = 0 := by simp
          have hW21 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 2 1 = c := by simp
          have hW30 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 3 0 = 0 := by simp
          have hW31 : (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) 3 1 = -c := by simp
          by_cases h2 : (2 : Fin 4) ∈ I
          · have hsub : I ⊆ ({0,1,2} : Finset (Fin 4)) := by
              intro k hk
              fin_cases k
              · simp
              · simp
              · simp
              · exact absurd ⟨h2, hk⟩ hI
            have e012 : (∑ k ∈ ({0,1,2} : Finset (Fin 4)),
                (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                  + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2))
                = u ^ 2 + v ^ 2 + c ^ 2 * v ^ 2 := by
              have h0 : (0 : Fin 4) ∉ ({1,2} : Finset (Fin 4)) := by decide
              have h1 : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)) := by decide
              rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
              simp only [hW00, hW01, hW10, hW11, hW20, hW21]
              ring
            calc (∑ k ∈ I, (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                    + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2))
                ≤ ∑ k ∈ ({0,1,2} : Finset (Fin 4)),
                    (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                      + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
              _ = u ^ 2 + v ^ 2 + c ^ 2 * v ^ 2 := e012
              _ ≤ (1 + c ^ 2) * (u ^ 2 + v ^ 2) := by
                  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg u), sq_nonneg c, sq_nonneg u, sq_nonneg v]
          · have hsub : I ⊆ ({0,1,3} : Finset (Fin 4)) := by
              intro k hk
              fin_cases k
              · simp
              · simp
              · exact absurd hk h2
              · simp
            have e013 : (∑ k ∈ ({0,1,3} : Finset (Fin 4)),
                (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                  + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2))
                = u ^ 2 + v ^ 2 + c ^ 2 * v ^ 2 := by
              have h0 : (0 : Fin 4) ∉ ({1,3} : Finset (Fin 4)) := by decide
              have h1 : (1 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
              rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
              simp only [hW00, hW01, hW10, hW11, hW30, hW31]
              ring
            calc (∑ k ∈ I, (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                    + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2))
                ≤ ∑ k ∈ ({0,1,3} : Finset (Fin 4)),
                    (((!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 0 * u
                      + (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) k 1 * v) ^ 2) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
              _ = u ^ 2 + v ^ 2 + c ^ 2 * v ^ 2 := e013
              _ ≤ (1 + c ^ 2) * (u ^ 2 + v ^ 2) := by
                  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg u), sq_nonneg c, sq_nonneg u, sq_nonneg v]
        rw [hL, hxnorm]
        exact hbound
      calc ‖(Matrix.toEuclideanLin A) x‖
          = Real.sqrt (‖(Matrix.toEuclideanLin A) x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((Real.sqrt (1 + c ^ 2) * ‖x‖) ^ 2) := by
              apply Real.sqrt_le_sqrt
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              exact hkey
        _ = Real.sqrt (1 + c ^ 2) * ‖x‖ := Real.sqrt_sq (by positivity)
    · rw [if_neg hne]
      exact Real.sqrt_nonneg _
  exact ⟨native_cross_statopia_math_node_408083038_222cbc2d,native_cross_statopia_math_node_2581044022_973e09cb,native_cross_statopia_math_node_3270605029_1e5f7fee,native_cross_statopia_math_node_3035123352_0e5b214c,native_cross_statopia_math_node_285616130_f4fe6419,native_cross_statopia_math_node_1077073016_1a861ee7,native_cross_statopia_math_node_3345600802_ddfd03e1,native_cross_statopia_math_node_3737643317_d6e359a6⟩
  /- @proof-region region.target-node.session.4364c503d0a24114 end -/

end

end Statlib.Imported

