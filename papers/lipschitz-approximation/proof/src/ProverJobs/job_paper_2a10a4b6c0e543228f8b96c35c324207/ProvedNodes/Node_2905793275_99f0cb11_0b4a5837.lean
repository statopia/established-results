import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1697526779_66a5f775_786fe9ac
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1820379602_feaff62a_cb191ebd
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_50643542_73101b92_06704531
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
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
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
theorem statopia_math_node_2905793275_99f0cb11 : (∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ) (i0 : Fin d) (hi0 : (i0 : ℕ) = 0)
    (W M : ℕ) (hW : 5 ≤ W) (hWM : W + 3 ≤ M)
    (e : Fin W ≃
      (((({k : Fin d // k ≠ i0}) → Fin 2) × Fin 2) ⊕
        ((({k : Fin d // k ≠ i0}) × Fin 2) ⊕ Fin d)))
    (Theta0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (ho0 : Theta0.dim (Theta0.depth + 1) = W)
    (hw0 : ∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta0.dim j ≤ M),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Theta.dim 0 = Theta0.dim 0)
      (hout : Theta.dim (Theta.depth + 1) = W),
      Theta.depth = Theta0.depth + 2 * (∑ k : {k : Fin d // k ≠ i0}, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ M) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0 *
          ∏ k : {k : Fin d // k ≠ i0}, (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
      (∀ x : Fin (Theta0.dim 0) → ℝ,
        let v : Fin W → ℝ := fun q => Theta0.eval x (Fin.cast ho0.symm q)
        (∀ (xi : ({k : Fin d // k ≠ i0}) → Fin 2) (sigma : Fin 2),
            0 ≤ v (e.symm (Sum.inl (xi, sigma)))) →
        (∀ k : Fin d, v (e.symm (Sum.inr (Sum.inr k))) ∈ Set.Icc (0 : ℝ) 1) →
        (∀ (k : {k : Fin d // k ≠ i0}) (gam : Fin 2),
            v (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0) →
        ∀ i : Fin W,
          Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            (match e i with
              | Sum.inl (xi, sigma) => v i
              | Sum.inr (Sum.inr k) => v i
              | Sum.inr (Sum.inl (k, gam)) =>
                  Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                    (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val),
                      if (b : ℕ) % 2 = (gam : ℕ) then
                        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (v (e.symm (Sum.inr (Sum.inr k.val))))
                      else 0)))) ∧
(∀ (S : ℕ) (Θ0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hle : Θ0.dim 0 ≤ S) (hd : Θ0.depth = 2)
    (hdim : Θ0.dim 0 = Θ0.dim (Θ0.depth + 1))
    (hw : ∀ j, j ≤ 3 → Θ0.dim j ≤ S)
    (g : Fin S ≃ Fin (Θ0.dim 0) ⊕ Fin (S - Θ0.dim 0)),
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (depth_eq : Θ.depth = 2) (dim0_eq : Θ.dim 0 = S)
      (dim1_eq : Θ.dim 1 = Θ0.dim 1 + (S - Θ0.dim 0))
      (dim2_eq : Θ.dim 2 = Θ0.dim 2 + (S - Θ0.dim 0))
      (dim3_eq : Θ.dim 3 = S),
      (∀ (u : Fin S → ℝ), (∀ r : Fin (S - Θ0.dim 0), 0 ≤ u (g.symm (Sum.inr r))) →
        (∀ j : Fin (Θ0.dim 0),
          Θ.eval (fun k => u (Fin.cast dim0_eq k))
              (Fin.cast (by rw [depth_eq]; exact dim3_eq.symm) (g.symm (Sum.inl j)))
            = Θ0.eval (fun k => u (g.symm (Sum.inl k))) (Fin.cast hdim j)) ∧
        (∀ r : Fin (S - Θ0.dim 0),
          Θ.eval (fun k => u (Fin.cast dim0_eq k))
              (Fin.cast (by rw [depth_eq]; exact dim3_eq.symm) (g.symm (Sum.inr r)))
            = u (g.symm (Sum.inr r)))) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ0)) ∧
(∀ (S W : ℕ) (hSW : S ≤ W) (Adm : (Fin S → ℝ) → Prop) (L : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), Th.depth = 2)
    (hin : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), Th.dim 0 = S)
    (hout : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), Th.dim (Th.depth + 1) = S)
    (hwidth : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), ∀ j : ℕ, j ≤ 3 → Th.dim j ≤ W)
    (hnonneg : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), ∀ u : Fin S → ℝ, Adm u → ∀ i : Fin S,
      0 ≤ Th.eval (fun k => u (Fin.cast (hin Th hTh) k)) (Fin.cast (hout Th hTh).symm i))
    (hAdm : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), ∀ u : Fin S → ℝ, Adm u →
      Adm (fun i : Fin S =>
        Th.eval (fun k => u (Fin.cast (hin Th hTh) k)) (Fin.cast (hout Th hTh).symm i))),
    ∃ Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN, ∃ hdin : Th.dim 0 = S, ∃ hdout : Th.dim (Th.depth + 1) = S,
      Th.depth = 2 * L.length ∧
      (∀ j : ℕ, j ≤ Th.depth + 1 → Th.dim j ≤ W) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Th ≤ (L.map PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct).prod ∧
      ∀ u : Fin S → ℝ, Adm u → ∀ i : Fin S,
        Th.eval (fun k => u (Fin.cast hdin k)) (Fin.cast hdout.symm i) =
          L.foldl
            (fun v (Th0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) =>
              if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then
                (fun iF : Fin S =>
                  Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
              else v) u i) ∧
(∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
    (hB : 0 ≤ B) (hαβ : ∀ k, α k < β k),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1)
      (h3 : Θ.dim 3 = n + 1) (hout : Θ.dim (Θ.depth + 1) = n + 1),
      (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 2) ∧
      (∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H →
        (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
        (fun i : Fin (n + 1) =>
          Θ.eval (fun j : Fin (Θ.dim 0) =>
              @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
            (Fin.cast hout.symm i)) =
          @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
            (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + ∑ k : Fin n, (B / (β k - α k)) ^ 2)) := by
  /- @proof-region region.target-node.session.b146cd3cbb902f08 begin -/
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
  have native_cross_statopia_math_node_154337137_0d6ae6e6 : ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℝ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrow : ∀ i, ∀ j j', M i j ≠ 0 → M i j' ≠ 0 → j = j')
    (hcol : ∀ j, ∀ i i', M i j ≠ 0 → M i' j ≠ 0 → i = i')
    (I : Finset (Fin p)) (J : Finset (Fin q)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm M I J ≤ 1 := statopia_math_node_50643542_73101b92.2.1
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
                      else 0)) := statopia_math_node_531190464_06763d63.2.2.2.2.1
  have native_cross_statopia_math_node_3413276730_32ef3519 : ∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
    (hR : (∑ k : Fin n, (B / (β k - α k)) ^ 2) ≠ 0),
    (let R : Fin n → ℝ := fun k => B / (β k - α k)
     let Rs : ℝ := Real.sqrt (∑ k : Fin n, R k ^ 2)
     let s : ℝ := Real.sqrt (1 / 2)
     let Hrow : Fin (n + 1) → ℝ := fun q => if q = 0 then (1 : ℝ) else 0
     let Zrow : Fin n → Fin (n + 1) → ℝ := fun k q => if q = Fin.succ k then (1 : ℝ) else 0
     let Crow : Fin n → Fin (n + 1) → ℝ := fun k q => if q = Fin.succ k then -Rs else 0
     let Cb : Fin n → ℝ := fun k => Rs * β k
     let W0 : Matrix (Fin (n + n + 1)) (Fin (n + 1)) ℝ := Fin.cons Hrow (Fin.append Zrow Crow)
     let b0 : Fin (n + n + 1) → ℝ := Fin.cons 0 (Fin.append (fun _ : Fin n => (0 : ℝ)) Cb)
     let mrow : ℝ → (Fin n → ℝ) → Fin (n + n + 1) → ℝ :=
       fun a c => Fin.cons a (Fin.append (fun _ : Fin n => (0 : ℝ)) c)
     let M1 : Fin (n + n + 1) → ℝ := mrow s (fun k => s * (R k / Rs))
     let M2 : Fin (n + n + 1) → ℝ := mrow s (fun k => -(s * (R k / Rs)))
     let M3 : Fin (n + n + 1) → ℝ := fun q => -(M2 q)
     let carry : Fin n → Fin (n + n + 1) → ℝ :=
       fun k q => if q = Fin.succ (Fin.castAdd n k) then (1 : ℝ) else 0
     let W1 : Matrix (Fin (3 + n)) (Fin (n + n + 1)) ℝ :=
       Fin.append (fun i : Fin 3 => if i = 0 then M1 else if i = 1 then M2 else M3) carry
     let b1 : Fin (3 + n) → ℝ := fun _ => 0
     let Orow : Fin (3 + n) → ℝ := fun q =>
       s * (if q = Fin.castAdd n (0 : Fin 3) then (1 : ℝ) else 0) +
       (-s) * (if q = Fin.castAdd n (1 : Fin 3) then (1 : ℝ) else 0) +
       (-s) * (if q = Fin.castAdd n (2 : Fin 3) then (1 : ℝ) else 0)
     let W2 : Matrix (Fin (n + 1)) (Fin (3 + n)) ℝ :=
       Fin.cons Orow (fun k q => if q = Fin.natAdd 3 k then (1 : ℝ) else 0)
     let b2 : Fin (n + 1) → ℝ := fun _ => 0
     let dimF : ℕ → ℕ := fun j =>
       match j with
       | 0 => n + 1
       | 1 => n + n + 1
       | 2 => 3 + n
       | _ + 3 => n + 1
     let wF : (j : ℕ) → Matrix (Fin (dimF (j + 1))) (Fin (dimF j)) ℝ := fun j =>
       match j with
       | 0 => W0
       | 1 => W1
       | 2 => W2
       | _ + 3 => 0
     let bF : (j : ℕ) → Fin (dimF (j + 1)) → ℝ := fun j =>
       match j with
       | 0 => b0
       | 1 => b1
       | 2 => b2
       | _ + 3 => 0
     PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct { depth := 2, dim := dimF, weight := wF, bias := bF } ≤
       Real.sqrt (1 + ∑ k : Fin n, (B / (β k - α k)) ^ 2)) := statopia_math_node_1820379602_feaff62a.1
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
  have native_cross_statopia_math_node_1025086930_67bc3f64 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ) (i0 : Fin d) (hi0 : (i0 : ℕ) = 0)
    (W M : ℕ) (hW : 5 ≤ W) (hWM : W + 3 ≤ M)
    (e : Fin W ≃
      (((({k : Fin d // k ≠ i0}) → Fin 2) × Fin 2) ⊕
        ((({k : Fin d // k ≠ i0}) × Fin 2) ⊕ Fin d)))
    (Theta0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (ho0 : Theta0.dim (Theta0.depth + 1) = W)
    (hw0 : ∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta0.dim j ≤ M),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Theta.dim 0 = Theta0.dim 0)
      (hout : Theta.dim (Theta.depth + 1) = W),
      Theta.depth = Theta0.depth + 2 * (∑ k : {k : Fin d // k ≠ i0}, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
      (∀ j : ℕ, j ≤ Theta.depth + 1 → Theta.dim j ≤ M) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0 *
          ∏ k : {k : Fin d // k ≠ i0}, (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val) ∧
      (∀ x : Fin (Theta0.dim 0) → ℝ,
        let v : Fin W → ℝ := fun q => Theta0.eval x (Fin.cast ho0.symm q)
        (∀ (xi : ({k : Fin d // k ≠ i0}) → Fin 2) (sigma : Fin 2),
            0 ≤ v (e.symm (Sum.inl (xi, sigma)))) →
        (∀ k : Fin d, v (e.symm (Sum.inr (Sum.inr k))) ∈ Set.Icc (0 : ℝ) 1) →
        (∀ (k : {k : Fin d // k ≠ i0}) (gam : Fin 2),
            v (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0) →
        ∀ i : Fin W,
          Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            (match e i with
              | Sum.inl (xi, sigma) => v i
              | Sum.inr (Sum.inr k) => v i
              | Sum.inr (Sum.inl (k, gam)) =>
                  Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                    (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val),
                      if (b : ℕ) % 2 = (gam : ℕ) then
                        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (v (e.symm (Sum.inr (Sum.inr k.val))))
                      else 0))) := by
    intro d hd ℓ i0 hi0 W M hW hWM e Theta0 ho0 hw0
    classical
    let tailIdx : ({k : Fin d // k ≠ i0}) × Fin 2 → Fin W :=
      fun kg => e.symm (Sum.inr (Sum.inl kg))
    let coordIdx : Fin d → Fin W := fun k => e.symm (Sum.inr (Sum.inr k))
    have tailIdx_injective : Function.Injective tailIdx := by
      intro a b h
      have h' : (Sum.inr (Sum.inl a) :
          ((({k : Fin d // k ≠ i0}) → Fin 2) × Fin 2) ⊕
            (({k : Fin d // k ≠ i0} × Fin 2) ⊕ Fin d)) = Sum.inr (Sum.inl b) :=
        e.symm.injective h
      simpa using h'
    have coordIdx_injective : Function.Injective coordIdx := by
      intro a b h
      have h' : (Sum.inr (Sum.inr a) :
          ((({k : Fin d // k ≠ i0}) → Fin 2) × Fin 2) ⊕
            (({k : Fin d // k ≠ i0} × Fin 2) ⊕ Fin d)) = Sum.inr (Sum.inr b) :=
        e.symm.injective h
      simpa using h'
    have tailIdx_ne_coordIdx : ∀ (kg : ({k : Fin d // k ≠ i0}) × Fin 2) (k : Fin d),
        tailIdx kg ≠ coordIdx k := by
      intro kg k h
      have h' : (Sum.inr (Sum.inl kg) :
          ((({k : Fin d // k ≠ i0}) → Fin 2) × Fin 2) ⊕
            (({k : Fin d // k ≠ i0} × Fin 2) ⊕ Fin d)) = Sum.inr (Sum.inr k) :=
        e.symm.injective h
      have h'' : (Sum.inl kg : ({k : Fin d // k ≠ i0} × Fin 2) ⊕ Fin d) = Sum.inr k :=
        Sum.inr.inj h'
      exact absurd h'' (by simp)
    have pair_equiv : ∀ (a₀ a₁ : Fin W), a₀ ≠ a₁ →
        ∃ (e' : Fin W ≃ Fin 2 ⊕ Fin (W - 2)),
          e' a₀ = Sum.inl (0 : Fin 2) ∧ e' a₁ = Sum.inl (1 : Fin 2) := by
      intro a₀ a₁ hne
      let p : Fin W → Prop := fun i => i = a₀ ∨ i = a₁
      have hp₀ : p a₀ := Or.inl rfl
      have hp₁ : p a₁ := Or.inr rfl
      have hne' : a₁ ≠ a₀ := fun h => hne h.symm
      let f : {a : Fin W // p a} → Fin 2 := fun x => if (x : Fin W) = a₀ then 0 else 1
      let e2 : {a : Fin W // p a} ≃ Fin 2 :=
        { toFun := f
          invFun := fun j => if (j : ℕ) = 0 then ⟨a₀, hp₀⟩ else ⟨a₁, hp₁⟩
          left_inv := by
            rintro ⟨x, hx⟩
            rcases hx with hx | hx
            · simp [f, hx]
            · simp [f, hx, hne']
          right_inv := by
            intro j
            fin_cases j
            · simp [f]
            · simp [f, hne'] }
      have hcard2 : Fintype.card {a : Fin W // p a} = 2 := by
        rw [Fintype.card_congr e2, Fintype.card_fin]
      have hcard3 : Fintype.card {a : Fin W // ¬ p a} = W - 2 := by
        rw [Fintype.card_subtype_compl p, hcard2, Fintype.card_fin]
      let e3 : {a : Fin W // ¬ p a} ≃ Fin (W - 2) :=
        Fintype.equivOfCardEq (by rw [hcard3, Fintype.card_fin])
      have key₀ : (Equiv.sumCompl p).symm a₀ = Sum.inl ⟨a₀, hp₀⟩ :=
        Equiv.sumCompl_symm_apply_of_pos hp₀
      have key₁ : (Equiv.sumCompl p).symm a₁ = Sum.inl ⟨a₁, hp₁⟩ :=
        Equiv.sumCompl_symm_apply_of_pos hp₁
      refine ⟨(Equiv.sumCompl p).symm.trans (Equiv.sumCongr e2 e3), ?_, ?_⟩
      · show (Equiv.sumCongr e2 e3) ((Equiv.sumCompl p).symm a₀) = Sum.inl (0 : Fin 2)
        rw [key₀]
        change Sum.inl (f ⟨a₀, hp₀⟩) = Sum.inl (0 : Fin 2)
        simp [f]
      · show (Equiv.sumCongr e2 e3) ((Equiv.sumCompl p).symm a₁) = Sum.inl (1 : Fin 2)
        rw [key₁]
        change Sum.inl (f ⟨a₁, hp₁⟩) = Sum.inl (1 : Fin 2)
        simp [f, hne']
    have hlevK_pos : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := fun k => by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
      positivity
    have hmesh_pos : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := fun k => by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh
      exact inv_pos.mpr (by exact_mod_cast hlevK_pos k)
    let w : Fin d → ℝ := fun k => Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2)
    have w_eq_sqrt : ∀ k : Fin d, w k = Real.sqrt (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) := fun k => by
      show Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) = Real.sqrt (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)
      exact (Real.sqrt_eq_rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)).symm
    have w_sq : ∀ k : Fin d, (w k) ^ 2 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := fun k => by
      rw [w_eq_sqrt k]
      exact Real.sq_sqrt (le_of_lt (hmesh_pos k))
    let par : (k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) → Fin 2 :=
      fun k b => ⟨(b : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩
    have par_val : ∀ (k : Fin d) (b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)), ((par k b : Fin 2) : ℕ) = (b : ℕ) % 2 :=
      fun k b => rfl
    have fin2_if : ∀ x : Fin 2, (if (x : ℕ) = 0 then (0 : Fin 2) else 1) = x := by
      intro x
      fin_cases x <;> simp
    have hsqrt_ge_one : ∀ k : Fin d, 1 ≤ Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) := fun k => by
      have h : (1 : ℝ) ≤ 1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by linarith [hmesh_pos k]
      exact Real.one_le_sqrt.mpr h
    have hmax_sqrt : ∀ k : Fin d, max 1 (Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)) = Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) :=
      fun k => max_eq_right (hsqrt_ge_one k)
    have hW2 : 2 ≤ W := by omega
    have hWsub : W - 2 + 2 = W := by omega
    have hsymm_pair : ∀ (a₀ a₁ : Fin W) (e' : Fin W ≃ Fin 2 ⊕ Fin (W - 2)),
        e' a₀ = Sum.inl (0 : Fin 2) → e' a₁ = Sum.inl (1 : Fin 2) →
        e'.symm (Sum.inl (0 : Fin 2)) = a₀ ∧ e'.symm (Sum.inl (1 : Fin 2)) = a₁ := by
      intro a₀ a₁ e' h0 h1
      constructor
      · apply e'.injective
        simp [h0]
      · apply e'.injective
        simp [h1]
    have parStep : ∀ (k : {k : Fin d // k ≠ i0}) (b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val)),
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Θ.dim 0 = W) (hout : Θ.dim (Θ.depth + 1) = W),
          Θ.depth = 2 ∧ (∀ j : ℕ, j ≤ Θ.depth + 1 → Θ.dim j ≤ M) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) ∧
          ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
            u (coordIdx k.val) ∈ Set.Icc (0 : ℝ) 1 →
            ∀ i : Fin W,
              Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast h0 j)) (Fin.cast hout.symm i) =
                if i = tailIdx (k, par k.val b) then
                  max (u (tailIdx (k, par k.val b)))
                    (w k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (coordIdx k.val)))
                else u i := by
      intro k b
      set a₀ : Fin W := tailIdx (k, par k.val b) with ha₀
      set a₁ : Fin W := coordIdx k.val with ha₁
      obtain ⟨T, hTd, hT0, hT3, hTout, hTdims, hTval, hTsnp⟩ :=
        (native_cross_statopia_math_node_686620753_29e3d6fb).1 (w k.val)
          (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val)
          (Real.rpow_nonneg (le_of_lt (hmesh_pos k.val)) _) (hmesh_pos k.val)
      have hTsnp' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) := by
        rw [w_sq k.val] at hTsnp
        exact hTsnp
      have hTW : ∀ j : ℕ, j ≤ T.depth + 1 → T.dim j ≤ W := by
        intro j hj
        have h5 := hTdims j (by omega)
        omega
      have hne : a₀ ≠ a₁ := by
        rw [ha₀, ha₁]
        exact tailIdx_ne_coordIdx (k, par k.val b) k.val
      obtain ⟨e', he'0, he'1⟩ := pair_equiv a₀ a₁ hne
      obtain ⟨hs0, hs1⟩ := hsymm_pair a₀ a₁ e' he'0 he'1
      obtain ⟨Θ, hdepth, hin, hout, hdim_eq, hdim_bound, hfac, hsnp, hval⟩ :=
        (native_cross_statopia_math_node_4042412331_12f7e441).2 2 W hW2 T hT0 hTout hTW e'
      refine ⟨Θ, hin, hout, ?_, ?_, ?_, ?_⟩
      · rw [hdepth, hTd]
      · intro j hj
        have hsup : (Finset.range (T.depth + 2)).sup T.dim ≤ 5 := by
          refine Finset.sup_le (fun i hi => ?_)
          rw [Finset.mem_range] at hi
          exact hTdims i (by omega)
        have hb := hdim_bound j
        omega
      · exact le_trans hsnp (max_le (hsqrt_ge_one k.val) hTsnp')
      · intro u hu huz i
        have hcomp : ∀ t : Fin (W - 2), 0 ≤ u (e'.symm (Sum.inr t)) := fun t => hu _
        rw [hval u hcomp i]
        rcases hei : e' i with a | t
        · have hcast : ∀ j : Fin (T.dim 0),
              (if (j : ℕ) = 0 then (0 : Fin 2) else 1) = Fin.cast hT0 j := by
            intro j
            have h1 := fin2_if (Fin.cast hT0 j)
            have h2 : ((Fin.cast hT0 j : Fin 2) : ℕ) = (j : ℕ) := by simp
            rw [h2] at h1
            exact h1
          have hinp : (fun j : Fin (T.dim 0) => u (e'.symm (Sum.inl (Fin.cast hT0 j))))
              = fun j : Fin (T.dim 0) => if (j : ℕ) = 0 then u a₀ else u a₁ := by
            funext j
            rw [← hcast j]
            by_cases hj : (j : ℕ) = 0
            · simp [hj, hs0]
            · simp [hj, hs1]
          rw [hinp]
          have hTv := congrFun (hTval (u a₀) (u a₁) (hu a₀) huz) a
          have htent : max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val / 2 - |u a₁ - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k.val b PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|)
              = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u a₁) :=
            ((native_cross_statopia_math_node_4105825865_994503f7 d (by omega) ℓ k.val b).2.1 (u a₁)).symm
          rw [htent] at hTv
          show T.eval (fun j : Fin (T.dim 0) => if (j : ℕ) = 0 then u a₀ else u a₁)
              (Fin.cast hTout.symm a) =
            (if i = a₀ then max (u a₀) (w k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u a₁)) else u i)
          rw [hTv]
          fin_cases a
          · have hi : i = a₀ := by
              have h2 : e' i = e' a₀ := by
                rw [hei]
                simpa using he'0.symm
              exact e'.injective h2
            simp [hi]
          · have hi : i = a₁ := by
              have h2 : e' i = e' a₁ := by
                rw [hei]
                simpa using he'1.symm
              exact e'.injective h2
            have hne' : a₁ ≠ a₀ := fun h => hne h.symm
            simp [hi, hne']
        · have hsymm : e'.symm (Sum.inr t) = i := by
            rw [← hei]
            simp
          show u (e'.symm (Sum.inr t)) =
            (if i = a₀ then max (u a₀) (w k.val * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u a₁)) else u i)
          rw [hsymm]
          have hne2 : i ≠ a₀ := by
            intro h
            rw [h, he'0] at hei
            exact absurd hei (by simp)
          simp [hne2]
    have hssnp_nonneg : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j := by
      intro Θ j
      refine Real.sSup_nonneg ?_
      rintro c ⟨I, J, hI, hJ, rfl⟩
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs with h
      · exact norm_nonneg _
      · exact le_refl 0
    have hprod_nonneg : ∀ Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ := fun Θ =>
      Finset.prod_nonneg (fun j _ => hssnp_nonneg Θ j)
    have hstep : ∀ (k : {k : Fin d // k ≠ i0}) (b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val)) (gam : Fin 2),
        (gam : ℕ) = (b : ℕ) % 2 →
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h0 : Θ.dim 0 = W) (hout : Θ.dim (Θ.depth + 1) = W),
          Θ.depth = 2 ∧
          (∀ j : ℕ, j ≤ Θ.depth + 1 → Θ.dim j ≤ M) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) ∧
          ∀ (u : Fin W → ℝ), (∀ i : Fin W, 0 ≤ u i) →
            u (e.symm (Sum.inr (Sum.inr k.val))) ∈ Set.Icc (0 : ℝ) 1 →
            ∀ i : Fin W,
              Θ.eval (fun j : Fin (Θ.dim 0) => u (Fin.cast h0 j)) (Fin.cast hout.symm i) =
                if i = e.symm (Sum.inr (Sum.inl (k, gam))) then
                  max (u (e.symm (Sum.inr (Sum.inl (k, gam)))))
                    (Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (u (e.symm (Sum.inr (Sum.inr k.val)))))
                else u i := by
      intro k b gam hgam
      have hg : par k.val b = gam := Fin.ext (by rw [par_val k.val b]; exact hgam.symm)
      obtain ⟨Θ, h0, hout, hd, hdm, hsn, hv⟩ := parStep k b
      refine ⟨Θ, h0, hout, hd, hdm, hsn, ?_⟩
      intro u hu huz i
      have hv' := hv u hu huz i
      rw [hg] at hv'
      rw [show tailIdx (k, gam) = e.symm (Sum.inr (Sum.inl (k, gam))) from rfl,
        show coordIdx k.val = e.symm (Sum.inr (Sum.inr k.val)) from rfl] at hv'
      exact hv'
    obtain ⟨ΘT, hinT, houtT, hdepT, hdimT, hsnpT, hvalT⟩ :=
      native_cross_statopia_math_node_285616130_f4fe6419 d hd ℓ i0 hi0 W M hW hWM e
        (native_cross_statopia_math_node_4042412331_12f7e441).1 hstep
    obtain ⟨Theta, hdepth, hin, hmid, hout, hdim_low, hdim_high, hwid, hsnp, hval⟩ :=
      (native_cross_statopia_math_node_4042412331_12f7e441).1 Theta0 ΘT (ho0.trans hinT.symm)
    have hs0 : (Finset.range (Theta0.depth + 2)).sup Theta0.dim ≤ M := by
      refine Finset.sup_le (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      exact hw0 i (by omega)
    have hsT : (Finset.range (ΘT.depth + 2)).sup ΘT.dim ≤ M := by
      refine Finset.sup_le (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      exact hdimT i (by omega)
    refine ⟨Theta, hin, hout.trans houtT, ?_, ?_, ?_, ?_⟩
    · rw [hdepth, hdepT]
    · intro j hj
      have hmax := max_le hs0 hsT
      have hb := hwid j hj
      omega
    · exact le_trans hsnp (mul_le_mul_of_nonneg_left hsnpT (hprod_nonneg Theta0))
    · intro x v
      have hv : v = fun q : Fin W => Theta0.eval x (Fin.cast ho0.symm q) := rfl
      rw [hv]
      intro hH1 hH2 hH3 i
      have hnn : ∀ q : Fin W, 0 ≤ (fun q : Fin W => Theta0.eval x (Fin.cast ho0.symm q)) q := by
        intro q
        have hq : q = e.symm (e q) := (e.symm_apply_apply q).symm
        rcases hcase : e q with ⟨xi, sigma⟩ | hrest
        · rw [hq, hcase]
          exact hH1 xi sigma
        · rcases hcase2 : hrest with kg | k
          · obtain ⟨k', gam'⟩ := kg
            rw [hq, hcase, hcase2]
            exact le_of_eq (hH3 k' gam').symm
          · rw [hq, hcase, hcase2]
            exact (hH2 k).1
      have hcoord : ∀ k : Fin d,
          (fun q : Fin W => Theta0.eval x (Fin.cast ho0.symm q)) (e.symm (Sum.inr (Sum.inr k)))
            ∈ Set.Icc (0 : ℝ) 1 := fun k => hH2 k
      have hzero : ∀ (k : {k : Fin d // k ≠ i0}) (gam : Fin 2),
          (fun q : Fin W => Theta0.eval x (Fin.cast ho0.symm q))
            (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0 := fun k gam => hH3 k gam
      have hT := hvalT (fun q : Fin W => Theta0.eval x (Fin.cast ho0.symm q)) hnn hcoord hzero i
      have hcomp := hval x (Fin.cast houtT.symm i)
      have hcast2 : (Fin.cast (hout.trans houtT).symm i : Fin (Theta.dim (Theta.depth + 1)))
          = Fin.cast hout.symm (Fin.cast houtT.symm i) := by
        apply Fin.ext
        simp
      have hcc : ∀ q : Fin (ΘT.dim 0), Fin.cast ho0.symm (Fin.cast hinT q)
          = (Fin.cast (ho0.trans hinT.symm).symm q : Fin (Theta0.dim (Theta0.depth + 1))) := by
        intro q
        apply Fin.ext
        simp
      have hfun : (fun q : Fin (ΘT.dim 0) => Theta0.eval x (Fin.cast (ho0.trans hinT.symm).symm q))
          = fun q : Fin (ΘT.dim 0) => Theta0.eval x (Fin.cast ho0.symm (Fin.cast hinT q)) := by
        funext q
        rw [hcc q]
      rw [hcast2, hcomp, hfun]
      exact hT
  have native_cross_statopia_math_node_1793130427_6f2913ac : ∀ (S : ℕ) (Θ0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hle : Θ0.dim 0 ≤ S) (hd : Θ0.depth = 2)
    (hdim : Θ0.dim 0 = Θ0.dim (Θ0.depth + 1))
    (hw : ∀ j, j ≤ 3 → Θ0.dim j ≤ S)
    (g : Fin S ≃ Fin (Θ0.dim 0) ⊕ Fin (S - Θ0.dim 0)),
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (depth_eq : Θ.depth = 2) (dim0_eq : Θ.dim 0 = S)
      (dim1_eq : Θ.dim 1 = Θ0.dim 1 + (S - Θ0.dim 0))
      (dim2_eq : Θ.dim 2 = Θ0.dim 2 + (S - Θ0.dim 0))
      (dim3_eq : Θ.dim 3 = S),
      (∀ (u : Fin S → ℝ), (∀ r : Fin (S - Θ0.dim 0), 0 ≤ u (g.symm (Sum.inr r))) →
        (∀ j : Fin (Θ0.dim 0),
          Θ.eval (fun k => u (Fin.cast dim0_eq k))
              (Fin.cast (by rw [depth_eq]; exact dim3_eq.symm) (g.symm (Sum.inl j)))
            = Θ0.eval (fun k => u (g.symm (Sum.inl k))) (Fin.cast hdim j)) ∧
        (∀ r : Fin (S - Θ0.dim 0),
          Θ.eval (fun k => u (Fin.cast dim0_eq k))
              (Fin.cast (by rw [depth_eq]; exact dim3_eq.symm) (g.symm (Sum.inr r)))
            = u (g.symm (Sum.inr r)))) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ0) := by
    intro S Θ0 hle hd hdim hw g
    have hw' : ∀ j, j ≤ Θ0.depth + 1 → Θ0.dim j ≤ S := by
      intro j hj; apply hw j; omega
    obtain ⟨Θ, hdepth, hi, ho, hdim', hwide, hfactor, hnorm, hv⟩ :=
      native_cross_statopia_math_node_4042412331_12f7e441.2 (Θ0.dim 0) S hle Θ0 rfl hdim.symm hw' g
    have h2 : Θ.depth = 2 := hdepth.trans hd
    have h1 : Θ.dim 1 = Θ0.dim 1 + (S - Θ0.dim 0) := hdim' 1 (by omega)
    have hh2 : Θ.dim 2 = Θ0.dim 2 + (S - Θ0.dim 0) := hdim' 2 (by omega)
    have h3 : Θ.dim 3 = S := by simpa only [h2] using ho
    refine ⟨Θ, h2, hi, h1, hh2, h3, ?_, hnorm⟩
    intro u hu
    constructor
    · intro j
      simpa only [Equiv.apply_symm_apply] using hv u hu (g.symm (Sum.inl j))
    · intro r
      simpa only [Equiv.apply_symm_apply] using hv u hu (g.symm (Sum.inr r))
  have native_cross_statopia_math_node_2413601690_d3070dfa : ∀ (S W : ℕ) (hSW : S ≤ W) (Adm : (Fin S → ℝ) → Prop) (L : List PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), Th.depth = 2)
    (hin : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), Th.dim 0 = S)
    (hout : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), Th.dim (Th.depth + 1) = S)
    (hwidth : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), ∀ j : ℕ, j ≤ 3 → Th.dim j ≤ W)
    (hnonneg : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), ∀ u : Fin S → ℝ, Adm u → ∀ i : Fin S,
      0 ≤ Th.eval (fun k => u (Fin.cast (hin Th hTh) k)) (Fin.cast (hout Th hTh).symm i))
    (hAdm : ∀ (Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hTh : Th ∈ L), ∀ u : Fin S → ℝ, Adm u →
      Adm (fun i : Fin S =>
        Th.eval (fun k => u (Fin.cast (hin Th hTh) k)) (Fin.cast (hout Th hTh).symm i))),
    ∃ Th : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN, ∃ hdin : Th.dim 0 = S, ∃ hdout : Th.dim (Th.depth + 1) = S,
      Th.depth = 2 * L.length ∧
      (∀ j : ℕ, j ≤ Th.depth + 1 → Th.dim j ≤ W) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Th ≤ (L.map PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct).prod ∧
      ∀ u : Fin S → ℝ, Adm u → ∀ i : Fin S,
        Th.eval (fun k => u (Fin.cast hdin k)) (Fin.cast hdout.symm i) =
          L.foldl
            (fun v (Th0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) =>
              if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then
                (fun iF : Fin S =>
                  Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF))
              else v) u i := by
    intro S W hSW Adm L hdepth hin hout hwidth hnonneg hAdm
    revert hdepth hin hout hwidth hnonneg hAdm
    induction L with
    | nil =>
      intro hdepth hin hout hwidth hnonneg hAdm
      refine ⟨⟨0, (fun _ => S), (fun _ => 1), (fun _ => 0)⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · simp
      · intro j hj
        simpa using hSW
      · simp only [List.map_nil, List.prod_nil]
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        change PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor (⟨0, (fun _ => S), (fun _ => 1), (fun _ => 0)⟩ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) 0 ≤ 1
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        refine Real.sSup_le (fun c hc => ?_) (by norm_num)
        obtain ⟨I, J, _, _, rfl⟩ := hc
        apply native_cross_statopia_math_node_154337137_0d6ae6e6 S S (1 : Matrix (Fin S) (Fin S) ℝ)
        · intro i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
        · intro i j k hj hk
          have hj' : i = j := by simpa [Matrix.one_apply] using hj
          have hk' : i = k := by simpa [Matrix.one_apply] using hk
          exact hj'.symm.trans hk'
        · intro j i k hi hk
          have hi' : i = j := by simpa [Matrix.one_apply] using hi
          have hk' : k = j := by simpa [Matrix.one_apply] using hk
          exact hi'.trans hk'.symm
      · intro u hu i
        have key : (⟨0, (fun _ => S), (fun _ => 1), (fun _ => 0)⟩ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN).eval = (fun x => x) := by
          funext x ii
          simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.eval, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux]
          show Matrix.mulVec (1 : Matrix (Fin S) (Fin S) ℝ) x ii = x ii
          rw [Matrix.one_mulVec]
        rw [key]
        simp
    | cons B L' ih =>
      intro hdepth hin hout hwidth hnonneg hAdm
      obtain ⟨Θ', hdin', hdout', hdep', hwid', hnorm', hev'⟩ :=
        ih (fun Th hTh => hdepth Th (List.mem_cons_of_mem B hTh))
           (fun Th hTh => hin Th (List.mem_cons_of_mem B hTh))
           (fun Th hTh => hout Th (List.mem_cons_of_mem B hTh))
           (fun Th hTh => hwidth Th (List.mem_cons_of_mem B hTh))
           (fun Th hTh => hnonneg Th (List.mem_cons_of_mem B hTh))
           (fun Th hTh => hAdm Th (List.mem_cons_of_mem B hTh))
      have hBmem : B ∈ B :: L' := by simp
      have hBd : B.depth = 2 := hdepth B hBmem
      have hB0 : B.dim 0 = S := hin B hBmem
      have hBout : B.dim (B.depth + 1) = S := hout B hBmem
      have hBw : ∀ j, j ≤ 3 → B.dim j ≤ W := hwidth B hBmem
      have hBws : ∀ j, j ≤ B.depth + 1 → B.dim j ≤ W := by
        intro j hj
        exact hBw j (by omega)
      have h12 : B.dim (B.depth + 1) = Θ'.dim 0 := hBout.trans hdin'.symm
      obtain ⟨Θ, hΘdep, hΘin, _, hΘout, _, _, hΘw, hΘnorm, hΘev⟩ :=
        native_cross_statopia_math_node_4042412331_12f7e441.1 B Θ' h12
      refine ⟨Θ, hΘin.trans hB0, hΘout.trans hdout', ?_, ?_, ?_, ?_⟩
      · rw [hΘdep, hBd, hdep']
        simp only [List.length_cons]
        ring
      · intro j hj
        exact (hΘw j hj).trans (max_le
          (Finset.sup_le (fun t ht => hBws t (by have := Finset.mem_range.mp ht; omega)))
          (Finset.sup_le (fun t ht => hwid' t (by have := Finset.mem_range.mp ht; omega))))
      · rw [List.map_cons, List.prod_cons]
        exact hΘnorm.trans (mul_le_mul_of_nonneg_left hnorm' (by
          unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
          refine Finset.prod_nonneg (fun j _ => ?_)
          unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
          apply Real.sSup_nonneg
          rintro c ⟨I,J,_,_,rfl⟩
          unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
          split_ifs
          · exact norm_nonneg _
          · exact le_rfl))
      · intro u hu i
        set g : Fin S → ℝ := (fun iF => B.eval (fun k => u (Fin.cast hB0 k)) (Fin.cast hBout.symm iF)) with hgdef
        have hAdmg : Adm g := by
          rw [hgdef]
          exact hAdm B hBmem u hu
        have hfB : (fun v (Th0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) u B = g := by
          rw [hgdef]
          show (if h : B.dim 0 = S ∧ B.dim (B.depth + 1) = S then (fun iF : Fin S => B.eval (fun k => u (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else u) = (fun iF => B.eval (fun k => u (Fin.cast hB0 k)) (Fin.cast hBout.symm iF))
          rw [dif_pos (show B.dim 0 = S ∧ B.dim (B.depth + 1) = S from ⟨hB0, hBout⟩)]
        have hfold : (B :: L').foldl (fun v (Th0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) u = L'.foldl (fun v (Th0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) g := by
          rw [show (B :: L').foldl (fun v (Th0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) u = L'.foldl (fun v (Th0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) ((fun v (Th0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) => if h : Th0.dim 0 = S ∧ Th0.dim (Th0.depth + 1) = S then (fun iF : Fin S => Th0.eval (fun k => v (Fin.cast h.1 k)) (Fin.cast h.2.symm iF)) else v) u B) from rfl]
          rw [hfB]
        have hcast1 : Fin.cast (hΘout.trans hdout').symm i = Fin.cast hΘout.symm (Fin.cast hdout'.symm i) := by
          apply Fin.ext
          rfl
        have hinner : (fun q : Fin (Θ'.dim 0) => B.eval (fun j => u (Fin.cast hB0 j)) (Fin.cast (hdin'.trans (((congrArg (fun t => B.dim (t + 1)) rfl).trans hBout).symm)) q)) = (fun k : Fin (Θ'.dim 0) => g (Fin.cast hdin' k)) := by
          funext q
          rw [hgdef]
          congr 1
        have heq : (fun j : Fin (Θ.dim 0) => u (Fin.cast (hΘin.trans hB0) j)) =
            (fun j => (fun q : Fin (B.dim 0) => u (Fin.cast hB0 q)) (Fin.cast hΘin j)) := by funext j; rfl
        rw [heq, hcast1, hΘev (fun q => u (Fin.cast hB0 q)) (Fin.cast hdout'.symm i), hinner,
          hev' g hAdmg i, ← hfold]
  have native_cross_statopia_math_node_273458687_bf76cead : ∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
    (hB : 0 ≤ B) (hαβ : ∀ k, α k < β k),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1)
      (h3 : Θ.dim 3 = n + 1) (hout : Θ.dim (Θ.depth + 1) = n + 1),
      (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 2) ∧
      (∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H →
        (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
        (fun i : Fin (n + 1) =>
          Θ.eval (fun j : Fin (Θ.dim 0) =>
              @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
            (Fin.cast hout.symm i)) =
          @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
            (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + ∑ k : Fin n, (B / (β k - α k)) ^ 2) := by
    have cross_reset_nonzero_global : ∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
        (hB : 0 ≤ B) (hαβ : ∀ k, α k < β k)
        (hR : (∑ k : Fin n, (B / (β k - α k)) ^ 2) ≠ 0),
        ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1)
          (h3 : Θ.dim 3 = n + 1) (hout : Θ.dim (Θ.depth + 1) = n + 1),
          (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 2) ∧
            (∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H →
              (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (fun i : Fin (n + 1) =>
                  Θ.eval (fun j : Fin (Θ.dim 0) =>
                    @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
                    (Fin.cast hout.symm i)) =
                @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
                  (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + ∑ k : Fin n, (B / (β k - α k)) ^ 2) := by
      intro n B α β hB hαβ hR
      classical
      have hn : 1 ≤ n := by
        rcases n with _ | m
        · simp at hR
        · exact Nat.succ_le_succ (Nat.zero_le m)
      let R : Fin n → ℝ := fun k => B / (β k - α k)
      let Rs : ℝ := Real.sqrt (∑ k : Fin n, R k ^ 2)
      let s : ℝ := Real.sqrt (1 / 2)
      let Hrow : Fin (n + 1) → ℝ := fun q => if q = 0 then (1 : ℝ) else 0
      let Zrow : Fin n → Fin (n + 1) → ℝ := fun k q => if q = Fin.succ k then (1 : ℝ) else 0
      let Crow : Fin n → Fin (n + 1) → ℝ := fun k q => if q = Fin.succ k then -Rs else 0
      let Cb : Fin n → ℝ := fun k => Rs * β k
      let W0 : Matrix (Fin (n + n + 1)) (Fin (n + 1)) ℝ :=
        Fin.cons Hrow (Fin.append Zrow Crow)
      let b0 : Fin (n + n + 1) → ℝ :=
        Fin.cons 0 (Fin.append (fun _ : Fin n => (0 : ℝ)) Cb)
      let mrow : ℝ → (Fin n → ℝ) → Fin (n + n + 1) → ℝ :=
        fun a c => Fin.cons a (Fin.append (fun _ : Fin n => (0 : ℝ)) c)
      let M1 : Fin (n + n + 1) → ℝ := mrow s (fun k => s * (R k / Rs))
      let M2 : Fin (n + n + 1) → ℝ := mrow s (fun k => -(s * (R k / Rs)))
      let M3 : Fin (n + n + 1) → ℝ := fun q => -(M2 q)
      let carry : Fin n → Fin (n + n + 1) → ℝ :=
        fun k q => if q = Fin.succ (Fin.castAdd n k) then (1 : ℝ) else 0
      let W1 : Matrix (Fin (3 + n)) (Fin (n + n + 1)) ℝ :=
        Fin.append (fun i : Fin 3 => if i = 0 then M1 else if i = 1 then M2 else M3) carry
      let b1 : Fin (3 + n) → ℝ := fun _ => 0
      let Orow : Fin (3 + n) → ℝ := fun q =>
        s * (if q = Fin.castAdd n 0 then (1 : ℝ) else 0)
          + (-s) * (if q = Fin.castAdd n 1 then (1 : ℝ) else 0)
          + (-s) * (if q = Fin.castAdd n 2 then (1 : ℝ) else 0)
      let W2 : Matrix (Fin (n + 1)) (Fin (3 + n)) ℝ :=
        Fin.cons Orow (fun k q => if q = Fin.natAdd 3 k then (1 : ℝ) else 0)
      let b2 : Fin (n + 1) → ℝ := fun _ => 0
      let dimF : ℕ → ℕ := fun j =>
        match j with
        | 0 => n + 1
        | 1 => n + n + 1
        | 2 => 3 + n
        | _ + 3 => n + 1
      let wF : (j : ℕ) → Matrix (Fin (dimF (j + 1))) (Fin (dimF j)) ℝ := fun j =>
        match j with
        | 0 => W0
        | 1 => W1
        | 2 => W2
        | _ + 3 => 0
      let bF : (j : ℕ) → Fin (dimF (j + 1)) → ℝ := fun j =>
        match j with
        | 0 => b0
        | 1 => b1
        | 2 => b2
        | _ + 3 => 0
      let Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN := { depth := 2, dim := dimF, weight := wF, bias := bF }
      refine ⟨Θ, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · intro j hj
        interval_cases j
        · change n + 1 ≤ 2 * n + 2; omega
        · change n + n + 1 ≤ 2 * n + 2; omega
        · change 3 + n ≤ 2 * n + 2; omega
        · change n + 1 ≤ 2 * n + 2; omega
      · intro H z hH0 hz
        change (fun i : Fin (n + 1) => Θ.eval (Fin.cons H z) i) =
          @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
            (min H (∑ k : Fin n, R k * max (β k - z k) 0)) z
        have hmax : ∀ a : ℝ, 0 ≤ a → max a 0 = a := by
          intro a ha
          exact le_antisymm (max_le le_rfl ha) (le_max_left a 0)
        have hRs_nonneg : 0 ≤ Rs := Real.sqrt_nonneg _
        have hdelta : ∀ {m : ℕ} (f : Fin m → ℝ) (q0 : Fin m) (c : ℝ),
            (∑ q, (if q = q0 then c else 0) * f q) = c * f q0 := by
          intro m f q0 c
          simp
        have hL0 : Θ.evalAux 1 (Fin.cons H z) =
            Fin.cons H (Fin.append (fun k : Fin n => z k)
              (fun k : Fin n => Rs * max (β k - z k) 0)) := by
          funext i
          refine Fin.cases ?_ ?_ i
          · change max ((∑ q : Fin (n + 1),
                W0 0 q * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z q)) + b0 0) 0 =
              @Fin.cons (n + n) (fun _ : Fin (n + n + 1) => ℝ) H
                (Fin.append (fun k : Fin n => z k) (fun k : Fin n => Rs * max (β k - z k) 0)) 0
            have hW : ∀ q : Fin (n + 1), W0 0 q = (if q = 0 then (1 : ℝ) else 0) := by
              intro q
              dsimp only [W0, Hrow]
              simp only [Fin.cons_zero]
            have hb : b0 0 = (0 : ℝ) := by
              dsimp only [b0]
              simp only [Fin.cons_zero]
            rw [Fin.cons_zero]
            simp only [hW, hb, add_zero]
            rw [hdelta (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) 0 1, Fin.cons_zero, one_mul]
            exact hmax H hH0
          · intro j
            refine Fin.addCases ?_ ?_ j
            · intro k
              change max ((∑ q : Fin (n + 1),
                  W0 (Fin.succ (Fin.castAdd n k)) q *
                    (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z q)) +
                  b0 (Fin.succ (Fin.castAdd n k))) 0 =
                @Fin.cons (n + n) (fun _ : Fin (n + n + 1) => ℝ) H
                  (Fin.append (fun k : Fin n => z k) (fun k : Fin n => Rs * max (β k - z k) 0))
                  (Fin.succ (Fin.castAdd n k))
              have hW : ∀ q : Fin (n + 1), W0 (Fin.succ (Fin.castAdd n k)) q =
                  (if q = Fin.succ k then (1 : ℝ) else 0) := by
                intro q
                dsimp only [W0, Zrow]
                simp only [Fin.cons_succ, Fin.append_left]
              have hb : b0 (Fin.succ (Fin.castAdd n k)) = (0 : ℝ) := by
                dsimp only [b0]
                simp only [Fin.cons_succ, Fin.append_left]
              simp only [hW, hb, Fin.cons_succ, Fin.append_left, add_zero]
              rw [hdelta (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) (Fin.succ k) 1,
                Fin.cons_succ, one_mul]
              exact hmax (z k) (hz k).1
            · intro k
              change max ((∑ q : Fin (n + 1),
                  W0 (Fin.succ (Fin.natAdd n k)) q *
                    (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z q)) +
                  b0 (Fin.succ (Fin.natAdd n k))) 0 =
                @Fin.cons (n + n) (fun _ : Fin (n + n + 1) => ℝ) H
                  (Fin.append (fun k : Fin n => z k) (fun k : Fin n => Rs * max (β k - z k) 0))
                  (Fin.succ (Fin.natAdd n k))
              have hW : ∀ q : Fin (n + 1), W0 (Fin.succ (Fin.natAdd n k)) q =
                  (if q = Fin.succ k then -Rs else 0) := by
                intro q
                dsimp only [W0, Crow]
                simp only [Fin.cons_succ, Fin.append_right]
              have hb : b0 (Fin.succ (Fin.natAdd n k)) = Rs * β k := by
                dsimp only [b0, Cb]
                simp only [Fin.cons_succ, Fin.append_right]
              simp only [hW, hb, Fin.cons_succ, Fin.append_right, add_zero]
              rw [hdelta (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) (Fin.succ k) (-Rs), Fin.cons_succ]
              have hkey : -Rs * z k + Rs * β k = Rs * (β k - z k) := by ring
              rw [hkey]
              by_cases ht : 0 ≤ β k - z k
              · simp only [hmax (β k - z k) ht, hmax (Rs * (β k - z k)) (mul_nonneg hRs_nonneg ht)]
              · push_neg at ht
                have h1 : Rs * (β k - z k) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos hRs_nonneg (le_of_lt ht)
                have h0 : max (β k - z k) 0 = 0 :=
                  le_antisymm (max_le (le_of_lt ht) le_rfl) (le_max_right _ _)
                have h0' : max (Rs * (β k - z k)) 0 = 0 :=
                  le_antisymm (max_le h1 le_rfl) (le_max_right _ _)
                simp only [h0, h0', mul_zero]
        let zs : Fin n → ℝ := fun k => z k
        let Cs : Fin n → ℝ := fun k => Rs * max (β k - z k) 0
        let U : ℝ := ∑ k : Fin n, R k * max (β k - z k) 0
        have hRs_pos : 0 < Rs :=
          Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg (fun k _ => sq_nonneg (R k)))
            (Ne.symm hR))
        have hR_nonneg : ∀ k : Fin n, 0 ≤ R k := by
          intro k
          have h1 : 0 < β k - α k := by linarith [hαβ k]
          exact div_nonneg hB h1.le
        have hs_pos : 0 < s := Real.sqrt_pos.2 (by norm_num)
        have hUeq : U = ∑ k : Fin n, R k * max (β k - z k) 0 := rfl
        have hU_nonneg : 0 ≤ U := by
          rw [hUeq]
          exact Finset.sum_nonneg (fun k _ => mul_nonneg (hR_nonneg k) (le_max_right _ _))
        have hb1 : ∀ i : Fin (3 + n), b1 i = 0 := fun i => rfl
        have hb2 : ∀ i : Fin (n + 1), b2 i = 0 := fun i => rfl
        let y0v : Fin (n + n + 1) → ℝ := Fin.cons H (Fin.append zs Cs)
        have hY0 : Θ.evalAux 1 (Fin.cons H z) = y0v := hL0
        have hM1eq : M1 = mrow s (fun k => s * (R k / Rs)) := rfl
        have hM2eq : M2 = mrow s (fun k => -(s * (R k / Rs))) := rfl
        have hmrow : ∀ (a : ℝ) (c : Fin n → ℝ),
            (∑ q : Fin (n + n + 1), mrow a c q * y0v q)
              = a * H + ∑ k : Fin n, c k * Cs k := by
          intro a c
          dsimp only [y0v, mrow]
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, zero_mul, mul_zero,
            Finset.sum_const_zero, add_zero, zero_add]
        have hcoef1 : ∀ k : Fin n, (s * (R k / Rs)) * Cs k = s * (R k * max (β k - z k) 0) := by
          intro k
          have h1 : Cs k = Rs * max (β k - z k) 0 := rfl
          rw [h1]
          field_simp
        have hcoef2 : ∀ k : Fin n,
            (-(s * (R k / Rs))) * Cs k = -(s * (R k * max (β k - z k) 0)) := by
          intro k
          have h1 : Cs k = Rs * max (β k - z k) 0 := rfl
          rw [h1]
          field_simp
        have hM1 : (∑ q : Fin (n + n + 1), M1 q * y0v q) = s * (H + U) := by
          rw [hM1eq, hmrow s (fun k => s * (R k / Rs))]
          simp only [hcoef1]
          rw [hUeq, ← Finset.mul_sum]
          ring
        have hM2 : (∑ q : Fin (n + n + 1), M2 q * y0v q) = s * (H - U) := by
          rw [hM2eq, hmrow s (fun k => -(s * (R k / Rs)))]
          simp only [hcoef2]
          rw [hUeq, Finset.sum_neg_distrib, ← Finset.mul_sum]
          ring
        have hM3eq : M3 = fun q => -(M2 q) := rfl
        have hM3 : (∑ q : Fin (n + n + 1), M3 q * y0v q) = s * (U - H) := by
          rw [hM3eq]
          simp only [neg_mul, Finset.sum_neg_distrib]
          rw [hM2]
          ring
        have hW1eq : W1 = Fin.append
            (fun i : Fin 3 => if i = 0 then M1 else if i = 1 then M2 else M3) carry := rfl
        have hold : Θ.evalAux 2 (Fin.cons H z) =
            Fin.append (fun i : Fin 3 => if i = 0 then s * (H + U)
                else if i = 1 then max (s * (H - U)) 0 else max (s * (U - H)) 0)
              (fun k : Fin n => z k) := by
          funext i
          refine Fin.addCases ?_ ?_ i
          · intro i0
            change max ((∑ q : Fin (n + n + 1),
                W1 (Fin.castAdd n i0) q * Θ.evalAux 1 (Fin.cons H z) q) + b1 (Fin.castAdd n i0)) 0 =
              Fin.append (fun i : Fin 3 => if i = 0 then s * (H + U)
                else if i = 1 then max (s * (H - U)) 0 else max (s * (U - H)) 0)
                (fun k : Fin n => z k) (Fin.castAdd n i0)
            rw [hW1eq, Fin.append_left]
            fin_cases i0
            · change max ((∑ q : Fin (n + n + 1), M1 q * Θ.evalAux 1 (Fin.cons H z) q) + 0) 0
                = s * (H + U)
              rw [hY0, hM1, add_zero]
              exact hmax _ (mul_nonneg hs_pos.le (by linarith))
            · change max ((∑ q : Fin (n + n + 1), M2 q * Θ.evalAux 1 (Fin.cons H z) q) + 0) 0
                = max (s * (H - U)) 0
              simp only [hY0, hM2, add_zero]
            · change max ((∑ q : Fin (n + n + 1), M3 q * Θ.evalAux 1 (Fin.cons H z) q) + 0) 0
                = max (s * (U - H)) 0
              simp only [hY0, hM3, add_zero]
          · intro k
            change max ((∑ q : Fin (n + n + 1),
                W1 (Fin.natAdd 3 k) q * Θ.evalAux 1 (Fin.cons H z) q) + b1 (Fin.natAdd 3 k)) 0 =
              Fin.append (fun i : Fin 3 => if i = 0 then s * (H + U)
                else if i = 1 then max (s * (H - U)) 0 else max (s * (U - H)) 0)
                (fun k : Fin n => z k) (Fin.natAdd 3 k)
            have hW1k : W1 (Fin.natAdd 3 k) = carry k := by
              rw [hW1eq]
              exact Fin.append_right _ _ k
            have hrhs : Fin.append (fun i : Fin 3 => if i = 0 then s * (H + U)
                else if i = 1 then max (s * (H - U)) 0 else max (s * (U - H)) 0)
                (fun k : Fin n => z k) (Fin.natAdd 3 k) = z k :=
              Fin.append_right _ _ k
            rw [hW1k, hrhs]
            have hc : ∀ q : Fin (n + n + 1),
                carry k q = (if q = Fin.succ (Fin.castAdd n k) then (1 : ℝ) else 0) := by
              intro q
              dsimp only [carry]
            have hy : y0v (Fin.succ (Fin.castAdd n k)) = z k := by
              dsimp only [y0v, zs]
              simp only [Fin.cons_succ, Fin.append_left]
            rw [hY0]
            simp only [hc, hb1, add_zero]
            rw [hdelta y0v (Fin.succ (Fin.castAdd n k)) 1, hy, one_mul]
            exact hmax (z k) (hz k).1
        have hL1 : Θ.evalAux 2 (Fin.cons H z) =
            Fin.append (fun i : Fin 3 => if i = 0 then s * (H + U)
                else if i = 1 then max (s * (H - U)) 0 else max (s * (U - H)) 0)
              (fun k : Fin n => z k) := hold
        have hs_sq : s * s = 1 / 2 := by
          rw [show s * s = s ^ 2 from by ring]
          exact Real.sq_sqrt (by norm_num)
        have hminL : ∀ a b : ℝ, a ≤ b → min a b = a := by
          intro a b hab
          exact le_antisymm (min_le_left a b) (le_min le_rfl hab)
        have hminR : ∀ a b : ℝ, b ≤ a → min a b = b := by
          intro a b hba
          exact le_antisymm (min_le_right a b) (le_min hba le_rfl)
        have hmax0 : ∀ a : ℝ, a ≤ 0 → max a 0 = 0 := by
          intro a ha
          exact le_antisymm (max_le ha le_rfl) (le_max_right _ _)
        have hOut0 : s * (s * (H + U)) + (-s) * max (s * (H - U)) 0
            + (-s) * max (s * (U - H)) 0 = min H U := by
          by_cases hle : H ≤ U
          · have hB2 : max (s * (H - U)) 0 = 0 :=
              hmax0 _ (mul_nonpos_of_nonneg_of_nonpos hs_pos.le (by linarith))
            have hB3 : max (s * (U - H)) 0 = s * (U - H) :=
              hmax _ (mul_nonneg hs_pos.le (by linarith))
            rw [hB2, hB3, hminL H U hle]
            have e1 : s * (s * (H + U)) = (1 / 2) * (H + U) := by
              rw [← hs_sq]; ring
            have e2 : (-s) * (s * (U - H)) = -(1 / 2) * (U - H) := by
              rw [← hs_sq]; ring
            rw [e1, e2]; ring
          · push_neg at hle
            have hB2 : max (s * (H - U)) 0 = s * (H - U) :=
              hmax _ (mul_nonneg hs_pos.le (by linarith))
            have hB3 : max (s * (U - H)) 0 = 0 :=
              hmax0 _ (mul_nonpos_of_nonneg_of_nonpos hs_pos.le (by linarith))
            rw [hB2, hB3, hminR H U hle.le]
            have e1 : s * (s * (H + U)) = (1 / 2) * (H + U) := by
              rw [← hs_sq]; ring
            have e2 : (-s) * (s * (H - U)) = -(1 / 2) * (H - U) := by
              rw [← hs_sq]; ring
            rw [e1, e2]; ring
        have hone : ∀ (g : Fin (3 + n) → ℝ) (p : Fin (3 + n)) (c : ℝ),
            (∑ q, c * ((if q = p then (1 : ℝ) else 0) * g q)) = c * g p := by
          intro g p c
          have e : ∀ q, c * ((if q = p then (1 : ℝ) else 0) * g q)
              = (if q = p then c else 0) * g q := by
            intro q
            by_cases h : q = p
            · simp [h]
            · simp [h]
          simp only [e]
          exact hdelta g p c
        have hOsum3 : ∀ (g : Fin (3 + n) → ℝ) (c0 c1 c2 : ℝ) (p0 p1 p2 : Fin (3 + n)),
            (∑ q, (c0 * (if q = p0 then (1 : ℝ) else 0) + c1 * (if q = p1 then (1 : ℝ) else 0)
                + c2 * (if q = p2 then (1 : ℝ) else 0)) * g q)
              = c0 * g p0 + c1 * g p1 + c2 * g p2 := by
          intro g c0 c1 c2 p0 p1 p2
          have hsplit : ∀ q, (c0 * (if q = p0 then (1 : ℝ) else 0)
                + c1 * (if q = p1 then (1 : ℝ) else 0)
                + c2 * (if q = p2 then (1 : ℝ) else 0)) * g q
              = c0 * ((if q = p0 then (1 : ℝ) else 0) * g q)
                + c1 * ((if q = p1 then (1 : ℝ) else 0) * g q)
                + c2 * ((if q = p2 then (1 : ℝ) else 0) * g q) := fun q => by ring
          rw [Finset.sum_congr rfl (fun q _ => hsplit q), Finset.sum_add_distrib,
            Finset.sum_add_distrib, hone g p0 c0, hone g p1 c1, hone g p2 c2]
        let y1v : Fin (3 + n) → ℝ := Fin.append
          (fun i : Fin 3 => if i = 0 then s * (H + U)
            else if i = 1 then max (s * (H - U)) 0 else max (s * (U - H)) 0)
          (fun k : Fin n => z k)
        have hY1 : Θ.evalAux 2 (Fin.cons H z) = y1v := hL1
        have hy1a : y1v (Fin.castAdd n 0) = s * (H + U) := by
          dsimp only [y1v]
          first | rfl | simp [Fin.append_left]
        have hy1b : y1v (Fin.castAdd n 1) = max (s * (H - U)) 0 := by
          dsimp only [y1v]
          first | rfl | simp [Fin.append_left]
        have hy1c : y1v (Fin.castAdd n 2) = max (s * (U - H)) 0 := by
          dsimp only [y1v]
          first | rfl | simp [Fin.append_left]
        have hy1k : ∀ k : Fin n, y1v (Fin.natAdd 3 k) = z k := by
          intro k
          dsimp only [y1v]
          exact Fin.append_right _ _ k
        have hL2 : Θ.evalAux 3 (Fin.cons H z) = Fin.cons (min H U) z := by
          funext i
          refine Fin.cases ?_ ?_ i
          · change (∑ q : Fin (3 + n), W2 0 q * Θ.evalAux 2 (Fin.cons H z) q) + b2 0 =
              @Fin.cons n (fun _ : Fin (n + 1) => ℝ) (min H U) z 0
            rw [Fin.cons_zero]
            have hW : ∀ q : Fin (3 + n), W2 0 q =
                (s * (if q = Fin.castAdd n 0 then (1 : ℝ) else 0)
                  + (-s) * (if q = Fin.castAdd n 1 then (1 : ℝ) else 0)
                  + (-s) * (if q = Fin.castAdd n 2 then (1 : ℝ) else 0)) := by
              intro q
              dsimp only [W2, Orow]
              simp only [Fin.cons_zero]
            simp only [hW, hY1, hb2, add_zero]
            rw [hOsum3 y1v s (-s) (-s) (Fin.castAdd n 0) (Fin.castAdd n 1) (Fin.castAdd n 2)]
            rw [hy1a, hy1b, hy1c]
            exact hOut0
          · intro j
            change (∑ q : Fin (3 + n), W2 (Fin.succ j) q * Θ.evalAux 2 (Fin.cons H z) q)
                + b2 (Fin.succ j) =
              @Fin.cons n (fun _ : Fin (n + 1) => ℝ) (min H U) z (Fin.succ j)
            rw [Fin.cons_succ]
            have hW : ∀ q : Fin (3 + n), W2 (Fin.succ j) q =
                (if q = Fin.natAdd 3 j then (1 : ℝ) else 0) := by
              intro q
              dsimp only [W2]
              simp only [Fin.cons_succ]
            simp only [hW, hY1, hb2, add_zero]
            rw [hdelta y1v (Fin.natAdd 3 j) 1, hy1k j, one_mul]
        have hfin : (fun i : Fin (n + 1) => Θ.evalAux 3 (Fin.cons H z) i) =
            @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
              (min H (∑ k : Fin n, R k * max (β k - z k) 0)) z := by
          funext i
          exact congrFun hL2 i
        exact hfin
      · exact native_cross_statopia_math_node_3413276730_32ef3519 n B α β hR
    intro n B α β hB hαβ
    classical
    by_cases hR : (∑ k : Fin n, (B / (β k - α k)) ^ 2) = 0
    · let Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
        { depth := 2, dim := (fun _ => n + 1),
          weight := (fun j => if j = 0 then 1 else if j = 1 then 1 else
            (fun (i q : Fin (n + 1)) => if i = q ∧ i ≠ 0 then 1 else 0)),
          bias := (fun _ _ => 0) }
      have hdepth : Θ.depth = 2 := rfl
      have hdim0 : Θ.dim 0 = n + 1 := rfl
      have hdim3 : Θ.dim 3 = n + 1 := rfl
      have hout : Θ.dim (Θ.depth + 1) = n + 1 := rfl
      refine ⟨Θ, hdepth, hdim0, hdim3, hout, ?_, ?_, ?_⟩
      · intro j hj
        have hdj : Θ.dim j = n + 1 := rfl
        omega
      · intro H z hH hz
        have hR0 : ∀ k : Fin n, B / (β k - α k) = 0 := by
          have hterm : ∀ k : Fin n, (B / (β k - α k)) ^ 2 = 0 := by
            intro k
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (B / (β i - α i)))).1
              hR k (Finset.mem_univ k)
          intro k
          have hk : (B / (β k - α k)) * (B / (β k - α k)) = 0 := by
            rw [← pow_two]; exact hterm k
          exact mul_self_eq_zero.1 hk
        have hU : (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0) = 0 := by
          simp [hR0]
        have hmin : min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0) = 0 := by
          rw [hU, min_eq_right hH]
        rw [hmin]
        set x : Fin (Θ.dim 0) → ℝ := fun j => @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast hdim0 j) with hxdef
        have hx_cons : ∀ j : Fin (n + 1), x j = @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z j := fun j => rfl
        have hx : ∀ j : Fin (n + 1), 0 ≤ x j := by
          intro j
          rw [hx_cons j]
          refine Fin.cases ?_ (fun k => ?_) j
          · rw [Fin.cons_zero]; exact hH
          · rw [Fin.cons_succ]; exact (hz k).1
        have he1 : Θ.evalAux 1 x = x := by
          funext i
          show max ((∑ q : Fin (Θ.dim 0), Θ.weight 0 i q * x q) + Θ.bias 0 i) 0 = x i
          have hwi : (∑ q : Fin (Θ.dim 0), Θ.weight 0 i q * x q) = x i := by
            have hw : Θ.weight 0 = (1 : Matrix (Fin (Θ.dim 1)) (Fin (Θ.dim 0)) ℝ) := by simp [Θ]
            rw [hw]
            show (1 : Matrix (Fin (Θ.dim 1)) (Fin (Θ.dim 0)) ℝ).mulVec x i = x i
            rw [Matrix.one_mulVec]
          have hbi : Θ.bias 0 i = 0 := by simp [Θ]
          rw [hwi, hbi, add_zero]
          exact max_eq_left (hx i)
        have he2 : Θ.evalAux 2 x = x := by
          funext i
          show max ((∑ q : Fin (Θ.dim 1), Θ.weight 1 i q * Θ.evalAux 1 x q) + Θ.bias 1 i) 0 = x i
          rw [he1]
          have hwi : (∑ q : Fin (Θ.dim 1), Θ.weight 1 i q * x q) = x i := by
            have hw : Θ.weight 1 = (1 : Matrix (Fin (Θ.dim 2)) (Fin (Θ.dim 1)) ℝ) := by simp [Θ]
            rw [hw]
            show (1 : Matrix (Fin (Θ.dim 2)) (Fin (Θ.dim 1)) ℝ).mulVec x i = x i
            rw [Matrix.one_mulVec]
          have hbi : Θ.bias 1 i = 0 := by simp [Θ]
          rw [hwi, hbi, add_zero]
          exact max_eq_left (hx i)
        have he3 : Θ.evalAux 3 x = fun i => (if i ≠ 0 then x i else 0) := by
          funext i
          show ((∑ q : Fin (Θ.dim 2), Θ.weight 2 i q * Θ.evalAux 2 x q) + Θ.bias 2 i) = (if i ≠ 0 then x i else 0)
          rw [he2]
          have hbi : Θ.bias 2 i = 0 := by simp [Θ]
          rw [hbi, add_zero]
          have hw2 : Θ.weight 2 = (fun (i' q : Fin (n + 1)) => if i' = q ∧ i' ≠ 0 then (1 : ℝ) else 0) := rfl
          rw [hw2]
          rw [Finset.sum_eq_single i (fun b _ hb => by have hib : i ≠ b := fun h => hb h.symm; simp [hib]) (fun hi => absurd (Finset.mem_univ i) hi)]
          simp
        have heval : Θ.eval x = Θ.evalAux 3 x := rfl
        funext i
        rw [heval, he3]
        show (if i ≠ 0 then x i else 0) = @Fin.cons n (fun _ : Fin (n + 1) => ℝ) 0 z i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [Fin.cons_zero]
        · rw [if_pos (Fin.succ_ne_zero k), hx_cons (Fin.succ k)]
          simp only [Fin.cons_succ]
      · rw [hR]
        simp only [add_zero, Real.sqrt_one]
        have hnonneg : ∀ j ∈ Finset.range (Θ.depth + 1), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j := by
          intro j hj
          apply Real.sSup_nonneg
          rintro c ⟨I, J, hI, hJ, rfl⟩
          unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
          split
          · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm; exact norm_nonneg _
          · exact le_refl 0
        have hdiag : ∀ (v : Fin (n + 1) → ℝ), (∀ i, |v i| ≤ 1) →
            ∀ (I J : Finset (Fin (n + 1))),
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Matrix.diagonal v) I J ≤ 1 := by
          intro v hv I J
          rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm]
          split
          · set A : Matrix ↥I ↥J ℝ := (fun (i : ↥I) (j : ↥J) => Matrix.diagonal v i j) with hAdef
            unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
            refine ContinuousLinearMap.opNorm_le_bound
              (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) (M := 1) (by norm_num) ?_
            intro x
            rw [one_mul]
            have hL : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x
                = (Matrix.toEuclideanLin A) x := rfl
            rw [hL]
            have hsq : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
              have hLnorm : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 = ∑ i : ↥I, (A.mulVec x.ofLp i) ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanLin_apply]
                simp only [Real.norm_eq_abs, sq_abs]
              have hxnorm : ‖x‖ ^ 2 = ∑ j : ↥J, (x.ofLp j) ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]
                simp only [Real.norm_eq_abs, sq_abs]
              rw [hLnorm, hxnorm]
              set y : ↥J → ℝ := x.ofLp with hy
              have hper : ∀ i : ↥I, (A.mulVec y i) ^ 2 ≤ ∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0) := by
                intro i
                have hAij : ∀ j : ↥J, A i j = (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then v i else 0) :=
                  fun j => by rw [hAdef]; simp [Matrix.diagonal]
                have hvi : (v i) ^ 2 ≤ 1 := by
                  have h1 := hv (i : Fin (n + 1))
                  have h2 := abs_le.1 h1
                  nlinarith [h2.1, h2.2]
                have hmv : A.mulVec y i = ∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then v i * y j else 0) := by
                  simp only [Matrix.mulVec, dotProduct]
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [hAij j]
                  split_ifs <;> ring
                rw [hmv]
                by_cases hex : ∃ j : ↥J, (i : Fin (n + 1)) = (j : Fin (n + 1))
                · obtain ⟨j0, hj0⟩ := hex
                  have huniq : ∀ j : ↥J, (i : Fin (n + 1)) = (j : Fin (n + 1)) → j = j0 := by
                    intro j hj; exact Subtype.ext (by rw [← hj, hj0])
                  have hLsum : (∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then v i * y j else 0)) = v i * y j0 := by
                    rw [Finset.sum_eq_single j0 (fun j _ hjne => by rw [if_neg (fun h => hjne (huniq j h))]) (fun h => absurd (Finset.mem_univ j0) h), if_pos hj0]
                  have hRsum : (∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0)) = (y j0) ^ 2 := by
                    rw [Finset.sum_eq_single j0 (fun j _ hjne => by rw [if_neg (fun h => hjne (huniq j h))]) (fun h => absurd (Finset.mem_univ j0) h), if_pos hj0]
                  rw [hLsum, hRsum]
                  nlinarith [hvi, sq_nonneg (y j0)]
                · have hz : ∀ j : ↥J, ¬ ((i : Fin (n + 1)) = (j : Fin (n + 1))) := fun j h => hex ⟨j, h⟩
                  rw [Finset.sum_eq_zero (fun j _ => if_neg (hz j))]
                  rw [Finset.sum_eq_zero (fun j _ => if_neg (hz j))]
                  simp
              calc ∑ i : ↥I, (A.mulVec y i) ^ 2
                  ≤ ∑ i : ↥I, ∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0) :=
                    Finset.sum_le_sum (fun i _ => hper i)
                _ = ∑ j : ↥J, ∑ i : ↥I, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0) :=
                    Finset.sum_comm
                _ ≤ ∑ j : ↥J, (y j) ^ 2 := by
                    apply Finset.sum_le_sum
                    intro j _
                    have hcard : (Finset.univ.filter (fun i : ↥I => (i : Fin (n + 1)) = (j : Fin (n + 1)))).card ≤ 1 := by
                      rw [Finset.card_le_one]
                      intro a ha b hb
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                      exact Subtype.ext (by rw [ha, hb])
                    have hcount : (∑ i : ↥I, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (1 : ℝ) else 0)) ≤ 1 := by
                      rw [Finset.sum_boole]
                      exact_mod_cast hcard
                    calc (∑ i : ↥I, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0))
                        = (∑ i : ↥I, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (1 : ℝ) else 0)) * (y j) ^ 2 := by
                          rw [Finset.sum_mul]
                          apply Finset.sum_congr rfl
                          intro i _
                          split_ifs <;> ring
                      _ ≤ 1 * (y j) ^ 2 := mul_le_mul_of_nonneg_right hcount (sq_nonneg (y j))
                      _ = (y j) ^ 2 := one_mul _
            nlinarith [norm_nonneg ((Matrix.toEuclideanLin A) x), norm_nonneg x]
          · exact zero_le_one
        have hfac : ∀ j ∈ Finset.range (Θ.depth + 1), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j ≤ 1 := by
          intro j hj
          have hj2 : j ≤ Θ.depth := by simpa using Finset.mem_range.1 hj
          have hjn : j < 3 := by
            have hd : Θ.depth = 2 := rfl
            omega
          interval_cases j
          · refine Real.sSup_le ?_ (by norm_num)
            rintro c ⟨I, J, hI, hJ, rfl⟩
            have hw : Θ.weight 0 = Matrix.diagonal (fun _ : Fin (n + 1) => (1 : ℝ)) := by
              funext a b; simp [Θ, Matrix.diagonal, Matrix.one_apply]
            rw [hw]
            exact hdiag (fun _ => 1) (fun i => by simp) I J
          · refine Real.sSup_le ?_ (by norm_num)
            rintro c ⟨I, J, hI, hJ, rfl⟩
            have hw : Θ.weight 1 = Matrix.diagonal (fun _ : Fin (n + 1) => (1 : ℝ)) := by
              funext a b; simp [Θ, Matrix.diagonal, Matrix.one_apply]
            rw [hw]
            exact hdiag (fun _ => 1) (fun i => by simp) I J
          · refine Real.sSup_le ?_ (by norm_num)
            rintro c ⟨I, J, hI, hJ, rfl⟩
            have hw : Θ.weight 2 = Matrix.diagonal (fun i : Fin (n + 1) => if i = 0 then (0 : ℝ) else 1) := by
              funext a b; by_cases hab : a = b <;> by_cases ha0 : a = 0 <;> simp [Θ, Matrix.diagonal, hab, ha0]
            rw [hw]
            exact hdiag (fun i => if i = 0 then 0 else 1) (fun i => by by_cases hi : i = 0 <;> simp [hi]) I J
        exact Finset.prod_le_one hnonneg hfac
    · exact cross_reset_nonzero_global n B α β hB hαβ hR
  exact ⟨native_cross_statopia_math_node_1025086930_67bc3f64,native_cross_statopia_math_node_1793130427_6f2913ac,native_cross_statopia_math_node_2413601690_d3070dfa,native_cross_statopia_math_node_273458687_bf76cead⟩
  /- @proof-region region.target-node.session.b146cd3cbb902f08 end -/

end

end Statlib.Imported

