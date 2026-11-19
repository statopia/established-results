import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.InputCrossPort.Node_154337137_0d6ae6e6_db7eaefe
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.InputCrossPort.Node_3599193743_cde832a2_92aa4ca6
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle1
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle2
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.CrossBundles.CrossBundle3
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.Generic.GenericCarryGeometryStage
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.Generic.RectangularPassiveLift
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeScannerPort.Generic.SharpCoupledScanner

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem native_array_group_a : ((∀ (m W:ℕ) (hm:m  ≤  W) (E:Fin W≃Fin m⊕Fin (W-m)),
    ∃ (P:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdep:P.depth=0) (hin:P.dim 0=m) (hout:P.dim (P.depth+1)=W),
      (∀j,j ≤ P.depth+1→P.dim j ≤ W) ∧ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct P ≤ 1 ∧
      ∀(x:Fin m→ℝ),∀j:Fin W,
        P.eval (fun k=>x (Fin.cast hin k)) (Fin.cast hout.symm j)=
          match E j with | Sum.inl i=>x i | Sum.inr _=>0) ∧
(∀ (S B:ℕ) (hSB:S ≤ B) (T0:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hout0:T0.dim (T0.depth+1)=S) (hw0:∀j,j ≤ T0.depth+1→T0.dim j ≤ B)
    (E:Fin B≃Fin S⊕Fin (B-S)),
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=T0.dim 0) (hout:T.dim (T.depth+1)=B),
      T.depth=T0.depth ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ B) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T0 ∧
      ∀(x:Fin (T0.dim 0)→ℝ),∀j:Fin B,
        T.eval (fun k=>x (Fin.cast hin k)) (Fin.cast hout.symm j)=
          match E j with
          | Sum.inl i=>T0.eval x (Fin.cast hout0.symm i)
          | Sum.inr _=>0) ∧
(∀ (P Y:Type) [Fintype P] [Fintype Y] [DecidableEq P] [DecidableEq Y]
    (n d S B W0 W M:ℕ) (hd:1 ≤ d) (hnd:n ≤ d) (hB:B=S+n+1)
    (hW0:W0=B+(d-n)) (hW:W=W0+2*d) (hWlo:5 ≤ W) (hM:W+3 ≤ M)
    (ell:Fin (d+1)→ℕ) (T0:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin0:T0.dim 0=n) (hout0:T0.dim (T0.depth+1)=S)
    (hw0:∀j,j ≤ T0.depth+1→T0.dim j ≤ B)
    (Eold:Fin S≃P⊕(Y⊕Fin n)) (Eroot:Fin d≃Fin n⊕Fin (d-n))
    (hpos:∀(u:Fin n→ℝ),(∀i,u i∈Set.Icc (0:ℝ) 1)→∀a:Fin S,
      0 ≤ T0.eval (fun t=>u (Fin.cast hin0 t)) (Fin.cast hout0.symm a))
    (hcoords:∀(u:Fin n→ℝ),(∀i,u i∈Set.Icc (0:ℝ) 1)→∀i:Fin n,
      T0.eval (fun t=>u (Fin.cast hin0 t)) (Fin.cast hout0.symm (Eold.symm (Sum.inr (Sum.inr i))))=u i),
    let Carry:=P⊕(Y⊕Fin n)
    let i0:Fin (d+1):=0
    let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
    let cv:(Fin d→ℝ)→Fin (d+1)→ℝ:=fun x i=>match Ec.symm i with | Sum.inl _=>0 | Sum.inr a=>x a
    let ps:(Fin d→ℝ)→Carry→ℝ:=fun x c=>match c with
      | Sum.inl p=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inl p)))
      | Sum.inr (Sum.inl y)=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inr (Sum.inl y))))
      | Sum.inr (Sum.inr _)=>0
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=W)
      (e:Fin W≃Carry⊕((({i:Fin (d+1)//i≠i0})×Fin 2)⊕Fin (d+1))),
      T.depth=T0.depth+2*(∑i:{i:Fin (d+1)//i≠i0},PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i.val) ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ M) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T0)*∏i:{i:Fin (d+1)//i≠i0},(Real.sqrt (1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i.val) ∧
      ∀(x:Fin d→ℝ),(∀i,x i∈Set.Icc (0:ℝ) 1)→∀j:Fin W,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm j)=
          match e j with
          | Sum.inl c=>ps x c
          | Sum.inr (Sum.inr i)=>cv x i
          | Sum.inr (Sum.inl (i,gam))=>(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val)^(1/2:ℝ)*∑b:Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i.val),
            if (b:ℕ)%2=(gam:ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i.val b (cv x i.val) else 0) ∧
(∀ (n d:ℕ) (hn:2 ≤ n) (hnd:n ≤ d) (ell:Fin n→ℕ) (geo:Fin (d+1)→ℕ)
    (c:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i))→ℝ) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C)
    (hc:∀a,|c a| ≤ A) (hSq:∀i:Fin n,A^2 ≤ C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)^2*∏j:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell j)
    (hfirst:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell ⟨0,by omega⟩ ≤ 1/2) (Eroot:Fin d≃Fin n⊕Fin (d-n)),
    let TI:Type:={i:Fin n//i≠⟨0,by omega⟩}
    let Eta:Type:=TI→Fin 2
    let Carry:Type:=(Eta×Fin 2)⊕((TI×Fin 2)⊕Fin n)
    let S:ℕ:=2^n+3*n-2
    let B:ℕ:=S+n+1
    let W0:ℕ:=B+(d-n)
    let W:ℕ:=W0+2*d
    let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
    let cv:(Fin d→ℝ)→Fin (d+1)→ℝ:=fun x i=>match Ec.symm i with | Sum.inl _=>0 | Sum.inr a=>x a
    let sel:(Fin d→ℝ)→Fin n→ℝ:=fun x i=>x (Eroot.symm (Sum.inl i))
    ∃(Y:Fin n→Fin 2→(Fin n→ℝ)→ℝ) (P N:(Fin n→ℝ)→Eta→ℝ)
      (T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=W)
      (e:Fin W≃Carry⊕((({i:Fin (d+1)//i≠0})×Fin 2)⊕Fin (d+1))),
      T.depth=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan n ell+2*∑i:{i:Fin (d+1)//i≠0},PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ W+3) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*
        ∏i:{i:Fin (d+1)//i≠0},(Real.sqrt (1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo i.val))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,∀xi:Eta,P (sel x) xi∈Set.Icc 0 A ∧ N (sel x) xi∈Set.Icc 0 A) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,∀i:TI,∀g:Fin 2,Y i.val g (sel x)∈Set.Icc 0 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val)^(3/2:ℝ)/2)) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,
        (∑a:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i)),(((2:ℝ)^n/∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)*c a)*∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i (a i) (sel x i))=
          A*∑xi:Eta,(P (sel x) xi/A-N (sel x) xi/A)*∏i:TI,Y i.val (xi i) (sel x)/((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val)^(3/2:ℝ)/2)) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,∀j:Fin W,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm j)=
          match e j with
          | Sum.inl (Sum.inl (xi,b))=>if (b:ℕ)=0 then P (sel x) xi else N (sel x) xi
          | Sum.inl (Sum.inr (Sum.inl (i,g)))=>Y i.val g (sel x)
          | Sum.inl (Sum.inr (Sum.inr _))=>0
          | Sum.inr (Sum.inr i)=>cv x i
          | Sum.inr (Sum.inl (i,gam))=>(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo i.val)^(1/2:ℝ)*∑b:Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val),
            if (b:ℕ)%2=(gam:ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent geo i.val b (cv x i.val) else 0))) := by
  /- @proof-region region.native.ArrayNetwork.A begin -/
  have input_cross_statopia_math_node_3599193743_cde832a2 : (∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0),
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
            Theta1.eval x (Fin.cast h12.symm q)) i)) := by
    exact native_cross_bundle_1.2.2.2.2.2.2.2
  have input_cross_statopia_math_node_154337137_0d6ae6e6 : (∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℝ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrow : ∀ i, ∀ j j', M i j ≠ 0 → M i j' ≠ 0 → j = j')
    (hcol : ∀ j, ∀ i i', M i j ≠ 0 → M i' j ≠ 0 → i = i')
    (I : Finset (Fin p)) (J : Finset (Fin q)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm M I J ≤ 1) := by
    exact native_cross_bundle_2.2.1
  have native_cross_statopia_math_node_223618666_151d41a5 : (∀ (d : ℕ) (hd : 2 ≤ d)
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
    (∀ (γ : Fin 2) (b : ℕ), b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k → Y γ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) ((b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) = 0)) := by
    exact native_cross_bundle_3.2.2.2.2.2.1
  have source_carry_geometry_stage : (∀ (Carry : Type) [Fintype Carry] [DecidableEq Carry] (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ) (i0 : Fin d) (hi0 : (i0 : ℕ) = 0)
    (W M : ℕ) (hW : 5 ≤ W) (hWM : W + 3 ≤ M)
    (e : Fin W ≃
      ((Carry) ⊕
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
        (∀ (carry : Carry),
            0 ≤ v (e.symm (Sum.inl carry))) →
        (∀ k : Fin d, v (e.symm (Sum.inr (Sum.inr k))) ∈ Set.Icc (0 : ℝ) 1) →
        (∀ (k : {k : Fin d // k ≠ i0}) (gam : Fin 2),
            v (e.symm (Sum.inr (Sum.inl (k, gam)))) = 0) →
        ∀ i : Fin W,
          Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            (match e i with
              | Sum.inl carry => v i
              | Sum.inr (Sum.inr k) => v i
              | Sum.inr (Sum.inl (k, gam)) =>
                  Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k.val) (1 / 2) *
                    (∑ b : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k.val),
                      if (b : ℕ) % 2 = (gam : ℕ) then
                        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k.val b (v (e.symm (Sum.inr (Sum.inr k.val))))
                      else 0)))) := by
    exact Statlib.Imported.source_carry_geometry_stage
  have zero_rectangular_passive_lift : (∀ (r S W B : ℕ) (hrS : r ≤ S) (hSW : S ≤ W) (hBW : B ≤ W)
    (Theta0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin0 : Theta0.dim 0 = r)
    (hout0 : Theta0.dim (Theta0.depth+1) = S)
    (hwidth0 : ∀ j, j ≤ Theta0.depth+1 → Theta0.dim j ≤ B)
    (er : Fin S ≃ Fin r ⊕ Fin (S-r))
    (ep : Fin W ≃ Fin S ⊕ Fin (W-S)),
    ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Theta.dim 0 = W)
      (hout : Theta.dim (Theta.depth+1) = W),
      Theta.depth = Theta0.depth ∧
      (∀ j, j ≤ Theta.depth+1 → Theta.dim j ≤ max S B + (W-S)) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0) ∧
      (∀ (x : Fin W → ℝ),
        (∀ a : Fin r, 0 ≤ x (ep.symm (Sum.inl (er.symm (Sum.inl a))))) →
        (∀ t : Fin (W-S), 0 ≤ x (ep.symm (Sum.inr t))) →
        ∀ i : Fin W,
          Theta.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
          match ep i with
          | Sum.inl a => Theta0.eval
              (fun j => x (ep.symm (Sum.inl (er.symm (Sum.inl (Fin.cast hin0 j))))))
              (Fin.cast hout0.symm a)
          | Sum.inr t => x (ep.symm (Sum.inr t)))) := by
    exact Statlib.Imported.zero_rectangular_passive_lift
  have source_sharp_coupled_scanner : (∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) → ℝ) (A C : ℝ)
    (hC : 1 ≤ C) (hc : ∀ a, |c a| ≤ A)
    (hSq : ∀ q : Fin d, A^2 ≤ C^2 * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ q)^2 * ∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k)
    (hfirst : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ (⟨0,by omega⟩ : Fin d) ≤ 1/2)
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
    let Gnet : ℝ := Real.exp (((d : ℝ) - 1) / 2 + ((d : ℝ) + 1) * C ^ 2)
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
              (N x xi / A) * (∏ k : TI, (Y k.1 (xi k) x / B k.1)))))) := by
    exact Statlib.Imported.source_sharp_coupled_scanner
  let ambientStateWiring (P Y A J U V:Type) :
    (((P⊕(Y⊕A))⊕(J⊕U))⊕V) ≃ (P⊕(Y⊕J))⊕(U⊕(A⊕V))  := {
    toFun x:=match x with
      | Sum.inl (Sum.inl (Sum.inl p))=>Sum.inl (Sum.inl p)
      | Sum.inl (Sum.inl (Sum.inr (Sum.inl y)))=>Sum.inl (Sum.inr (Sum.inl y))
      | Sum.inl (Sum.inl (Sum.inr (Sum.inr a)))=>Sum.inr (Sum.inr (Sum.inl a))
      | Sum.inl (Sum.inr (Sum.inl j))=>Sum.inl (Sum.inr (Sum.inr j))
      | Sum.inl (Sum.inr (Sum.inr u))=>Sum.inr (Sum.inl u)
      | Sum.inr v=>Sum.inr (Sum.inr (Sum.inr v))
    invFun x:=match x with
      | Sum.inl (Sum.inl p)=>Sum.inl (Sum.inl (Sum.inl p))
      | Sum.inl (Sum.inr (Sum.inl y))=>Sum.inl (Sum.inl (Sum.inr (Sum.inl y)))
      | Sum.inl (Sum.inr (Sum.inr j))=>Sum.inl (Sum.inr (Sum.inl j))
      | Sum.inr (Sum.inl u)=>Sum.inl (Sum.inr (Sum.inr u))
      | Sum.inr (Sum.inr (Sum.inl a))=>Sum.inl (Sum.inl (Sum.inr (Sum.inr a)))
      | Sum.inr (Sum.inr (Sum.inr v))=>Sum.inr v
    left_inv x:=by rcases x with ((p|(y|a))|(j|u))|v <;> rfl
    right_inv x:=by rcases x with (p|(y|j))|(u|(a|v)) <;> rfl
  }
  have source_geometry_functions_exist : (∀ (d:ℕ) (hd:2 ≤ d) (ℓ:Fin d→ℕ),
    ∃Y:Fin d→Fin 2→(Fin d→ℝ)→ℝ,
      (∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (gamma : Fin 2) (x : Fin d → ℝ),
      x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → 0 ≤ Y k gamma x ∧ Y k gamma x ≤ Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) / 2) ∧
      (∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : Fin d → ℝ),
      (a : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k < x k →
        x k < ((a : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k →
          Y k ⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ x =
              Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a (x k) ∧
            Y k ⟨1 - (a : ℕ) % 2,
              (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ x = 0) ∧
      (∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (gamma : Fin 2) (b : ℕ), b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k →
      ∀ x : Fin d → ℝ, x k = (b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k → Y k gamma x = 0)) := by
    intro d hd ℓ
    let Yr : Fin d → Fin 2 → ℕ → ℝ → ℝ := fun k gamma m t =>
      Nat.rec (0 : ℝ)
        (fun n ih =>
          if hn : n < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k then
            (if n % 2 = (gamma : ℕ) then
              max ih ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k).rpow (1 / 2) *
                (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (t - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k ⟨n, hn⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 -
                  max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k ⟨n, hn⟩ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - t) 0))
            else ih)
          else ih) m
    let Y : Fin d → Fin 2 → (Fin d → ℝ) → ℝ := fun k gamma x => Yr k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (x k)
    have hYrec0 : ∀ (k : Fin d) (gamma : Fin 2) (t : ℝ), Yr k gamma 0 t = 0 := by
      intro k gamma t
      rfl
    have hYrecstep : ∀ (k : Fin d) (n : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (gamma : Fin 2) (t : ℝ),
        Yr k gamma ((n : ℕ) + 1) t =
          if (n : ℕ) % 2 = (gamma : ℕ) then
            max (Yr k gamma (n : ℕ) t)
              ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k).rpow (1 / 2) *
                (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (t - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0 -
                  max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k n PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - t) 0))
          else Yr k gamma (n : ℕ) t := by
      intro k n gamma t
      dsimp only [Yr]
      rw [dif_pos n.isLt]
    have hmeshpos : ∀ k : Fin d, 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
      intro k
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
      positivity
    have hrpow : ∀ k : Fin d,
        Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) / 2 = Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by
      intro k
      have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
      have h1 : Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2 + 1) = Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k := by
        have h' := Real.rpow_add (hmeshpos k) (1 / 2) (1 : ℝ)
        simpa using h'
      rw [h32, h1]
    have hKpos : ∀ k : Fin d, 1 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
      intro k
      have h : 0 < 2 ^ ℓ k := Nat.pow_pos (by norm_num : (0 : ℕ) < 2)
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
      omega
    have hy1 : ∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (gamma : Fin 2) (x : Fin d → ℝ),
        x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → 0 ≤ Y k gamma x ∧ Y k gamma x ≤ Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) / 2 := by
      intro k hk gamma x hx
      have hchild := native_cross_statopia_math_node_223618666_151d41a5 d hd ℓ k (Yr k)
        (fun gam t => hYrec0 k gam t) (fun n gam t => hYrecstep k n gam t)
      obtain ⟨-, hbd, -, -⟩ := hchild
      have h2 : ((⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k - 1, by have := hKpos k; omega⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) : ℕ) + 1 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k := by
        show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k - 1 + 1 = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k
        exact Nat.sub_add_cancel (hKpos k)
      have h1 : 0 ≤ Yr k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (x k) ∧
          Yr k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (x k) ≤ Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 := by
        have h := hbd (⟨PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k - 1, by have := hKpos k; omega⟩ : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) gamma (x k)
        rwa [h2] at h
      change 0 ≤ Yr k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (x k) ∧
        Yr k gamma (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k) (x k) ≤ Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (3 / 2) / 2
      exact ⟨h1.1, by rw [hrpow k]; exact h1.2⟩
    have hy2 : ∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)) (x : Fin d → ℝ),
        (a : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k < x k →
          x k < ((a : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k →
            Y k ⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ x =
                Real.rpow (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) (1 / 2) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a (x k) ∧
              Y k ⟨1 - (a : ℕ) % 2,
                (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ x = 0 := by
      intro k hk a x hlo hhi
      have hchild := native_cross_statopia_math_node_223618666_151d41a5 d hd ℓ k (Yr k)
        (fun gam t => hYrec0 k gam t) (fun n gam t => hYrecstep k n gam t)
      obtain ⟨-, -, hint, -⟩ := hchild
      constructor
      · have h := hint a ⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ (x k) hlo hhi
        have hidx : (((⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ : Fin 2)) : ℕ)
            = (a : ℕ) % 2 := rfl
        rw [if_pos hidx] at h
        simpa only [Y] using h
      · have h := hint a ⟨1 - (a : ℕ) % 2,
            (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ (x k) hlo hhi
        have hidx : ¬ ((a : ℕ) % 2 = ((⟨1 - (a : ℕ) % 2,
            (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ : Fin 2) : ℕ)) := by
          show ¬ ((a : ℕ) % 2 = 1 - (a : ℕ) % 2)
          omega
        rw [if_neg hidx] at h
        simpa only [Y] using h
    have hy3 : ∀ (k : Fin d), k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail d → ∀ (gamma : Fin 2) (b : ℕ), b ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k →
        ∀ x : Fin d → ℝ, x k = (b : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k → Y k gamma x = 0 := by
      intro k hk gamma b hb x hx
      have hchild := native_cross_statopia_math_node_223618666_151d41a5 d hd ℓ k (Yr k)
        (fun gam t => hYrec0 k gam t) (fun n gam t => hYrecstep k n gam t)
      obtain ⟨-, -, -, hzero⟩ := hchild
      have hz := hzero gamma b hb
      simpa only [Y, hx] using hz
    exact ⟨Y,hy1,hy2,hy3⟩
  have coupled_scanner_witness : (∀ (n:ℕ) (hn:2 ≤ n) (ell:Fin n→ℕ)
    (c:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i))→ℝ) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C)
    (hc:∀a,|c a| ≤ A)
    (hSq:∀i:Fin n,A^2 ≤ C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)^2*∏j:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell j)
    (hfirst:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell ⟨0,by omega⟩ ≤ 1/2),
    let i0:Fin n:=⟨0,by omega⟩
    let TI:Type:={i:Fin n//i≠i0}
    let Eta:Type:=TI→Fin 2
    let Bf:Fin n→ℝ:=fun i=>(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)^(3/2:ℝ)/2
    let F:(Fin n→ℝ)→ℝ:=fun x=>∑a:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i)),
      (((2:ℝ)^n/∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)*c a)*∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i (a i) (x i)
    ∃(Y:Fin n→Fin 2→(Fin n→ℝ)→ℝ) (P N:(Fin n→ℝ)→Eta→ℝ)
      (T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=n) (hout:T.dim (T.depth+1)=2^n+3*n-2)
      (e:Fin (2^n+3*n-2)≃(Eta×Fin 2)⊕((TI×Fin 2)⊕Fin n)),
      T.depth=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan n ell ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ 2^n+4*n-1) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube n,∀xi:Eta,∀b:Fin 2,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (e.symm (Sum.inl (xi,b))))=
          if (b:ℕ)=0 then P x xi else N x xi) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube n,∀i:TI,∀gam:Fin 2,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inl (i,gam)))))=Y i.val gam x) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube n,∀i:Fin n,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (e.symm (Sum.inr (Sum.inr i))))=x i) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube n,∀xi:Eta, P x xi∈Set.Icc 0 A ∧ N x xi∈Set.Icc 0 A) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube n,∀i:TI,∀gam:Fin 2,Y i.val gam x∈Set.Icc 0 (Bf i.val)) ∧
      (∀i:TI,A/Bf i.val ≤ 2*C) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube n,F x=A*∑xi:Eta,(P x xi/A-N x xi/A)*∏i:TI,Y i.val (xi i) x/Bf i.val)) := by
    intro n hn ell c A C hA hC hc hSq hfirst
    classical
    dsimp only
    obtain ⟨Y,hy1,hy2,hy3⟩:=source_geometry_functions_exist n hn ell
    obtain ⟨P,N,T,hTd,hin,hout,e,hTw,hTr,hPN,hY,hcoord,hPbound,hCap,hMatrices,hTerminal⟩:=
      source_sharp_coupled_scanner n hn ell c A C hC hc hSq hfirst Y hy1 hy2 hy3 hA
    refine ⟨Y,P,N,T,hin,hout,e,hTd,hTw,hTr,hPN,hY,hcoord,?_,?_,hCap,?_⟩
    · intro x hx xi
      have hp:=hPbound x hx xi
      exact ⟨⟨hp.1,hp.2.1⟩,⟨hp.2.2.1,hp.2.2.2⟩⟩
    · intro x hx i gam
      have hneq:(i.val:ℕ)≠0:=by
        intro hi
        apply i.property
        exact Fin.ext hi
      have htail:i.val∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail n:=by
        simp only[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail,Finset.mem_filter,Finset.mem_univ,true_and]
        omega
      exact hy1 i.val htail gam x hx
    · intro x hx
      simpa only[sub_mul] using hTerminal x hx
  have cross_zero_embedding_allreal : (∀ (m W:ℕ) (hm:m  ≤  W) (E:Fin W≃Fin m⊕Fin (W-m)),
    ∃ (P:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdep:P.depth=0) (hin:P.dim 0=m) (hout:P.dim (P.depth+1)=W),
      (∀j,j ≤ P.depth+1→P.dim j ≤ W) ∧ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct P ≤ 1 ∧
      ∀(x:Fin m→ℝ),∀j:Fin W,
        P.eval (fun k=>x (Fin.cast hin k)) (Fin.cast hout.symm j)=
          match E j with | Sum.inl i=>x i | Sum.inr _=>0) := by
    intro m W hm E
    classical
    let M:Matrix (Fin W) (Fin m) ℝ:=fun j i=>if E j=Sum.inl i then 1 else 0
    let P:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN:=
      {depth:=0
       dim:=fun j=>match j with | 0=>m | _=>W
       weight:=fun j=>match j with | 0=>M | _=>0
       bias:=fun _=>0}
    refine ⟨P,rfl,rfl,rfl,?_,?_,?_⟩
    · intro j hj
      cases j with
      | zero=>exact hm
      | succ j=>exact le_rfl
    · have h01:∀i j,M i j=0 ∨ M i j=1:=by intro i j;by_cases h:E i=Sum.inl j <;> simp[M,h]
      have hr:∀i,∀j j',M i j≠0→M i j'≠0→j=j' := by
        intro i j j' hj hj'
        have h1:E i=Sum.inl j:=by by_contra h;exact hj (by simp[M,h])
        have h2:E i=Sum.inl j':=by by_contra h;exact hj' (by simp[M,h])
        exact Sum.inl.inj (h1.symm.trans h2)
      have hc:∀j,∀i i',M i j≠0→M i' j≠0→i=i' := by
        intro j i i' hi hi'
        apply E.injective
        have h1:E i=Sum.inl j:=by by_contra h;exact hi (by simp[M,h])
        have h2:E i'=Sum.inl j:=by by_contra h;exact hi' (by simp[M,h])
        exact h1.trans h2.symm
      have hb:∀I J,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm M I J ≤ 1:=fun I J=>
        input_cross_statopia_math_node_154337137_0d6ae6e6 W m M h01 hr hc I J
      have hprod:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct P=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor P 0:=by
        simp[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct,P]
      rw[hprod]
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_le _ (by norm_num)
      rintro r ⟨I,J,hI,hJ,rfl⟩
      exact hb I J
    · intro x j
      simp only[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.eval,
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux,P,M]
      simp
      cases h:E j with
      | inl i=>simp[h]
      | inr t=>simp[h]
  have cross_output_zero_pad : (∀ (S B:ℕ) (hSB:S ≤ B) (T0:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hout0:T0.dim (T0.depth+1)=S) (hw0:∀j,j ≤ T0.depth+1→T0.dim j ≤ B)
    (E:Fin B≃Fin S⊕Fin (B-S)),
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=T0.dim 0) (hout:T.dim (T.depth+1)=B),
      T.depth=T0.depth ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ B) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T0 ∧
      ∀(x:Fin (T0.dim 0)→ℝ),∀j:Fin B,
        T.eval (fun k=>x (Fin.cast hin k)) (Fin.cast hout.symm j)=
          match E j with
          | Sum.inl i=>T0.eval x (Fin.cast hout0.symm i)
          | Sum.inr _=>0) := by
    intro S B hSB T0 hout0 hw0 E
    classical
    obtain ⟨P,hPd,hPin,hPout,hPw,hPrho,hPeval⟩:=cross_zero_embedding_allreal S B hSB E
    have h12:T0.dim (T0.depth+1)=P.dim 0:=hout0.trans hPin.symm
    obtain ⟨T,hTd,hin,hmid,hout,hTlow,hThigh,hTw,hTrho,hTeval⟩:=
      input_cross_statopia_math_node_3599193743_cde832a2 T0 P h12
    have hr0:0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T0:=by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      apply Finset.prod_nonneg
      intro j hj
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_nonneg
      rintro r ⟨I,J,hI,hJ,rfl⟩
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    refine ⟨T,hin,hout.trans hPout,by omega,?_,?_,?_⟩
    · intro j hj
      apply (hTw j hj).trans
      apply max_le
      · exact Finset.sup_le (fun k hk=>hw0 k (by have :=Finset.mem_range.mp hk;omega))
      · exact Finset.sup_le (fun k hk=>hPw k (by have :=Finset.mem_range.mp hk;omega))
    · exact hTrho.trans (by simpa using mul_le_mul_of_nonneg_left hPrho hr0)
    · intro x j
      have he:=hTeval x (Fin.cast hPout.symm j)
      have hp:=hPeval (fun i:Fin S=>T0.eval x (Fin.cast hout0.symm i)) j
      have harg : (fun q:Fin (P.dim 0)=>T0.eval x (Fin.cast h12.symm q))=
          fun q:Fin (P.dim 0)=>T0.eval x (Fin.cast hout0.symm (Fin.cast hPin q)) := by
        funext q
        congr 1
      rw[harg] at he
      simpa only[Fin.cast_cast] using he.trans hp
  have ambient_coefficient_lift : (∀ (n d S B W:ℕ) (hnd:n ≤ d) (hnS:n ≤ S) (hSB:S ≤ B) (hW:W=B+(d-n))
    (T0:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin0:T0.dim 0=n) (hout0:T0.dim (T0.depth+1)=S)
    (hw0:∀j,j ≤ T0.depth+1→T0.dim j ≤ B)
    (Eroot:Fin d≃Fin n⊕Fin (W-B))
    (Eout:Fin B≃Fin S⊕Fin (B-S))
    (Er:Fin B≃Fin n⊕Fin (B-n))
    (Ep:Fin (W)≃Fin B⊕Fin (W-B)),
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=W),
      T.depth=T0.depth ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ W) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T0) ∧
      ∀(x:Fin d→ℝ),(∀i,0 ≤ x i)→∀j:Fin (W),
        T.eval (fun i=>x (Fin.cast hin i)) (Fin.cast hout.symm j)=
          match Ep j with
          | Sum.inr p=>x (Eroot.symm (Sum.inr p))
          | Sum.inl b=>match Eout b with
            | Sum.inr _=>0
            | Sum.inl a=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm a)) := by
    intro n d S B W hnd hnS hSB hW T0 hin0 hout0 hw0 Eroot Eout Er Ep
    classical
    have hnB:n ≤ B:=hnS.trans hSB
    have hdW:d ≤ W:=by omega
    have hBW:B ≤ W:=by omega
    have hsp:W-d=B-n:=by omega
    let shuffle:((Fin n⊕Fin (B-n))⊕Fin (W-B))≃((Fin n⊕Fin (W-B))⊕Fin (B-n)):=
      (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)
    let Ein:Fin W≃Fin d⊕Fin (W-d):=
      (Ep.trans (Equiv.sumCongr Er (Equiv.refl _))).trans
        (shuffle.trans (Equiv.sumCongr Eroot.symm (finCongr hsp.symm)))
    obtain ⟨P,hPd,hPin,hPout,hPw,hPrho,hPeval⟩:=cross_zero_embedding_allreal d W hdW Ein
    obtain ⟨Q,hQin,hQout,hQd,hQw,hQrho,hQeval⟩:=cross_output_zero_pad S B hSB T0 hout0 hw0 Eout
    have hQinN:Q.dim 0=n:=hQin.trans hin0
    obtain ⟨R,hRin,hRout,hRd,hRw,hRrho,hReval⟩:=
      zero_rectangular_passive_lift n B W B hnB hBW hBW Q hQinN hQout hQw Er Ep
    have hPR:P.dim (P.depth+1)=R.dim 0:=hPout.trans hRin.symm
    obtain ⟨T,hTd,hTin,hTmid,hTout,hTlo,hThi,hTw,hTrho,hTeval⟩:=
      input_cross_statopia_math_node_3599193743_cde832a2 P R hPR
    have hRwidth:∀j,j ≤ R.depth+1→R.dim j ≤ W:=by
      intro j hj
      have he:=hRw j hj
      simpa only[max_self,Nat.add_sub_of_le hBW] using he
    have hrR:0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct R:=by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      apply Finset.prod_nonneg
      intro j hj
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_nonneg
      rintro a ⟨I,J,hI,hJ,rfl⟩
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    refine ⟨T,hTin.trans hPin,hTout.trans hRout,by omega,?_,?_,?_⟩
    · intro j hj
      apply (hTw j hj).trans
      apply max_le
      · exact Finset.sup_le (fun t ht=>hPw t (by have :=Finset.mem_range.mp ht;omega))
      · exact Finset.sup_le (fun t ht=>hRwidth t (by have :=Finset.mem_range.mp ht;omega))
    · have hpr:=mul_le_mul_of_nonneg_right hPrho hrR
      simp only[one_mul] at hpr
      exact hTrho.trans (hpr.trans (hRrho.trans (max_le_max_left 1 hQrho)))
    · intro x hx j
      let u:Fin W→ℝ:=fun t=>P.eval (fun k=>x (Fin.cast hPin k)) (Fin.cast hPout.symm t)
      have huA:∀a:Fin n,u (Ep.symm (Sum.inl (Er.symm (Sum.inl a))))=x (Eroot.symm (Sum.inl a)) := by
        intro a
        dsimp only[u]
        rw[hPeval]
        dsimp only[Ein,Equiv.trans_apply]
        rw[Equiv.apply_symm_apply]
        dsimp only[Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr]
        try rw[Equiv.apply_symm_apply]
        rfl
      have huV:∀p:Fin (W-B),u (Ep.symm (Sum.inr p))=x (Eroot.symm (Sum.inr p)) := by
        intro p
        dsimp only[u]
        rw[hPeval]
        dsimp only[Ein,Equiv.trans_apply]
        rw[Equiv.apply_symm_apply]
        dsimp only[Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr]
        try rw[Equiv.apply_symm_apply]
        rfl
      have hr:=hReval u (fun a=>by rw[huA];exact hx _) (fun p=>by rw[huV];exact hx _) j
      have ht:=hTeval (fun i=>x (Fin.cast hPin i)) (Fin.cast hRout.symm j)
      have harg:(fun a:Fin (R.dim 0)=>P.eval (fun k=>x (Fin.cast hPin k)) (Fin.cast hPR.symm a))=
          fun a:Fin (R.dim 0)=>u (Fin.cast hRin a) := by
        funext a
        dsimp only[u]
        congr 1
      rw[harg] at ht
      have hleft:T.eval (fun i=>x (Fin.cast (hTin.trans hPin) i)) (Fin.cast (hTout.trans hRout).symm j)=
          R.eval (fun a=>u (Fin.cast hRin a)) (Fin.cast hRout.symm j):=by simpa only[Fin.cast_cast] using ht
      rw[hleft,hr]
      cases he:Ep j with
      | inr p=>exact huV p
      | inl b=>
        have hqin:(fun t:Fin (Q.dim 0)=>u (Ep.symm (Sum.inl (Er.symm (Sum.inl (Fin.cast hQinN t))))))=
            fun t:Fin (Q.dim 0)=>x (Eroot.symm (Sum.inl (Fin.cast hQinN t))) := by funext t;exact huA _
        rw[hqin]
        have hq:=hQeval (fun t:Fin (T0.dim 0)=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) b
        cases heout:Eout b <;> simpa only[heout,Fin.cast_cast] using hq
  have common_coefficient_state : (∀ (P Y:Type) [Fintype P] [Fintype Y]
    (n d S B W:ℕ) (hnd:n ≤ d) (hB:B=S+n+1) (hW:W=B+(d-n))
    (T0:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin0:T0.dim 0=n) (hout0:T0.dim (T0.depth+1)=S)
    (hw0:∀j,j ≤ T0.depth+1→T0.dim j ≤ B)
    (Eold:Fin S≃P⊕(Y⊕Fin n)) (Eroot:Fin d≃Fin n⊕Fin (d-n)),
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=W)
      (E:Fin W≃(P⊕(Y⊕Fin n))⊕(Fin 1⊕Fin d)),
      T.depth=T0.depth ∧ (∀j,j ≤ T.depth+1→T.dim j ≤ W) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T0) ∧
      ∀x:Fin d→ℝ,(∀i,0 ≤ x i)→
        (∀p:P,T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inl (Sum.inl p))))=
          T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inl p)))) ∧
        (∀y:Y,T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inl (Sum.inr (Sum.inl y)))))=
          T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inr (Sum.inl y)))) ) ∧
        (∀j:Fin n,T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inl (Sum.inr (Sum.inr j)))))=0) ∧
        (∀u:Fin 1,T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inr (Sum.inl u))))=0) ∧
        (∀i:Fin d,T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm (E.symm (Sum.inr (Sum.inr i))))=
          match Eroot i with
          | Sum.inr v=>x i
          | Sum.inl a=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inr (Sum.inr a)))))) := by
    intro P Y _ _ n d S B W hnd hB hW T0 hin0 hout0 hw0 Eold Eroot
    classical
    have hS: S=Fintype.card P+(Fintype.card Y+n):=by simpa using Fintype.card_congr Eold
    have hnS:n ≤ S:=by omega
    have hSB:S ≤ B:=by omega
    have hbn:B-S=n+1:=by omega
    have hwb:W-B=d-n:=by omega
    let Ep:Fin W≃Fin B⊕Fin (W-B):=(finCongr (by omega:W=B+(W-B))).trans finSumFinEquiv.symm
    let Eout:Fin B≃Fin S⊕Fin (B-S):=(finCongr (by omega:B=S+(B-S))).trans finSumFinEquiv.symm
    let Er:Fin B≃Fin n⊕Fin (B-n):=(finCongr (by omega:B=n+(B-n))).trans finSumFinEquiv.symm
    let Epad:Fin (B-S)≃Fin n⊕Fin 1:=(finCongr hbn).trans finSumFinEquiv.symm
    let Ev:Fin (W-B)≃Fin (d-n):=finCongr hwb
    let Eroot':Fin d≃Fin n⊕Fin (W-B):=Eroot.trans (Equiv.sumCongr (Equiv.refl _) Ev.symm)
    let E:Fin W≃(P⊕(Y⊕Fin n))⊕(Fin 1⊕Fin d):=
      (Ep.trans (Equiv.sumCongr (Eout.trans (Equiv.sumCongr Eold Epad)) Ev)).trans
        ((ambientStateWiring P Y (Fin n) (Fin n) (Fin 1) (Fin (d-n))).trans
          (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) Eroot.symm)))
    obtain ⟨T,hin,hout,hTd,hTw,hTr,hTe⟩:=ambient_coefficient_lift n d S B W hnd hnS hSB hW T0 hin0 hout0 hw0 Eroot' Eout Er Ep
    have harg:∀t:Fin (T0.dim 0),Eroot'.symm (Sum.inl (Fin.cast hin0 t))=Eroot.symm (Sum.inl (Fin.cast hin0 t)):=by intro t;rfl
    refine ⟨T,hin,hout,E,hTd,hTw,hTr,?_⟩
    intro x hx
    have he:=hTe x hx
    constructor
    · intro p
      rw[he]
      simp only[E,Equiv.symm_trans_apply,Equiv.trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
        Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,Equiv.apply_symm_apply]
      dsimp[ambientStateWiring]
      simp only[Equiv.apply_symm_apply,harg]
    constructor
    · intro y
      rw[he]
      simp only[E,Equiv.symm_trans_apply,Equiv.trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
        Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,Equiv.apply_symm_apply]
      dsimp[ambientStateWiring]
      simp only[Equiv.apply_symm_apply,harg]
    constructor
    · intro j
      rw[he]
      simp only[E,Equiv.symm_trans_apply,Equiv.trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
        Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,Equiv.apply_symm_apply]
      dsimp[ambientStateWiring]
      simp only[Equiv.apply_symm_apply]
    constructor
    · intro u
      rw[he]
      simp only[E,Equiv.symm_trans_apply,Equiv.trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
        Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,Equiv.apply_symm_apply]
      dsimp[ambientStateWiring]
      simp only[Equiv.apply_symm_apply]
    · intro i
      rw[he]
      cases hi:Eroot i with
      | inl a=>
        simp only[E,Equiv.symm_trans_apply,Equiv.trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
          Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,Equiv.symm_symm,hi,Equiv.apply_symm_apply]
        dsimp[ambientStateWiring]
        simp only[hi,Sum.map_inl,Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Equiv.refl_symm,Equiv.refl_apply,Sum.map_inr,Equiv.apply_symm_apply,harg]
      | inr v=>
        simp only[E,Equiv.symm_trans_apply,Equiv.trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
          Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl,Sum.map_inr,Equiv.symm_symm,hi,Equiv.apply_symm_apply]
        dsimp[ambientStateWiring]
        simp only[hi,Sum.map_inr,Eroot',Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,
          Equiv.refl_symm,Equiv.refl_apply,Sum.map_inr,Equiv.symm_symm,Equiv.apply_symm_apply]
        exact congrArg x (by simpa only[Equiv.symm_apply_apply] using (congrArg Eroot.symm hi).symm)
  have carry_geometry_extension : (∀ (Carry:Type) [Fintype Carry] [DecidableEq Carry]
    (dg W0 W M:ℕ) (hdg:2 ≤ dg) (hW:5 ≤ W) (hM:W+3 ≤ M)
    (ell:Fin dg→ℕ) (i0:Fin dg) (hi0:(i0:ℕ)=0)
    (e0:Fin W0≃Carry⊕Fin dg)
    (e:Fin W≃Carry⊕((({i:Fin dg//i≠i0})×Fin 2)⊕Fin dg))
    (S:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (houtS:S.dim (S.depth+1)=W0)
    (hwS:∀j,j ≤ S.depth+1→S.dim j ≤ M),
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=S.dim 0) (hout:T.dim (T.depth+1)=W),
      T.depth=S.depth+2*(∑i:{i:Fin dg//i≠i0},PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i.val) ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ M) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S*∏i:{i:Fin dg//i≠i0},(Real.sqrt (1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i.val) ∧
      ∀x:Fin (S.dim 0)→ℝ,
        (∀c:Carry,0 ≤ S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inl c))))→
        (∀i:Fin dg,S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inr i)))∈Set.Icc (0:ℝ) 1)→
        ∀j:Fin W,
          T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm j)=
            match e j with
            | Sum.inl c=>S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inl c)))
            | Sum.inr (Sum.inr i)=>S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inr i)))
            | Sum.inr (Sum.inl (i,gam))=>
              (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val)^(1/2:ℝ)*∑b:Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i.val),
                if (b:ℕ)%2=(gam:ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i.val b (S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inr i.val)))) else 0) := by
    intro Carry _ _ dg W0 W M hdg hW hM ell i0 hi0 e0 e S houtS hwS
    classical
    let Tail:=({i:Fin dg//i≠i0})×Fin 2
    have hc0:W0=Fintype.card Carry+dg:=by simpa using Fintype.card_congr e0
    have hc:W=Fintype.card Carry+(Fintype.card Tail+dg):=by simpa only[Fintype.card_fin,Fintype.card_sum] using Fintype.card_congr e
    have hW0:W0 ≤ W:=by omega
    have ht:Fintype.card Tail=W-W0:=by omega
    let shuffle:(Carry⊕(Tail⊕Fin dg))≃((Carry⊕Fin dg)⊕Tail):=
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm
    let et:Tail≃Fin (W-W0):=(Fintype.equivFin Tail).trans (finCongr ht)
    let E:Fin W≃Fin W0⊕Fin (W-W0):=e.trans (shuffle.trans (Equiv.sumCongr e0.symm et))
    have hwS':∀j,j ≤ S.depth+1→S.dim j ≤ max M W:=by intro j hj;exact (hwS j hj).trans (le_max_left _ _)
    -- The affine zero embedding preserves all real-valued carry states.
    obtain ⟨P,hPd,hPin,hPout,hPw,hPrho,hPeval⟩:=cross_zero_embedding_allreal W0 W hW0 E
    have hSP:S.dim (S.depth+1)=P.dim 0:=houtS.trans hPin.symm
    obtain ⟨Q,hQd,hQin,hQmid,hQout,hQlo,hQhi,hQw,hQrho,hQeval⟩:=
      input_cross_statopia_math_node_3599193743_cde832a2 S P hSP
    have hQoutW:Q.dim (Q.depth+1)=W:=hQout.trans hPout
    have hQwidth:∀j,j ≤ Q.depth+1→Q.dim j ≤ M:=by
      intro j hj
      apply (hQw j hj).trans
      apply max_le
      · exact Finset.sup_le (fun t ht=>hwS t (by have :=Finset.mem_range.mp ht;omega))
      · exact Finset.sup_le (fun t ht=>(hPw t (by have :=Finset.mem_range.mp ht;omega)).trans (by omega))
    have hRhoS:0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S:=by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      apply Finset.prod_nonneg
      intro j hj
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_nonneg
      rintro a ⟨I,J,hI,hJ,rfl⟩
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    have hQr:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Q ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S:=hQrho.trans (by simpa using mul_le_mul_of_nonneg_left hPrho hRhoS)
    have hQvalues:∀x:Fin (S.dim 0)→ℝ,∀j:Fin W,
        Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQoutW.symm j)=
          match E j with | Sum.inl a=>S.eval x (Fin.cast houtS.symm a) | Sum.inr _=>0:=by
      intro x j
      have ht:=hQeval x (Fin.cast hPout.symm j)
      have hp:=hPeval (fun t:Fin W0=>S.eval x (Fin.cast houtS.symm t)) j
      have ha:(fun t:Fin (P.dim 0)=>S.eval x (Fin.cast hSP.symm t))=
          fun t:Fin (P.dim 0)=>S.eval x (Fin.cast houtS.symm (Fin.cast hPin t)):=by funext t;congr 1
      rw[ha] at ht
      simpa only[Fin.cast_cast] using ht.trans hp
    obtain ⟨T,hin,hout,hTd,hTw,hTr,hTeval⟩:=
      source_carry_geometry_stage Carry dg hdg ell i0 hi0 W M hW hM e Q hQoutW hQwidth
    have hprod:0 ≤ ∏i:{i:Fin dg//i≠i0},(Real.sqrt (1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i.val):=by positivity
    refine ⟨T,hin.trans hQin,hout,by omega,hTw,hTr.trans (mul_le_mul_of_nonneg_right hQr hprod),?_⟩
    intro x hcarry hcoord j
    have hvc:∀c:Carry,Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQoutW.symm (e.symm (Sum.inl c)))=
        S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inl c))):=by
      intro c
      rw[hQvalues]
      simp only[E,Equiv.trans_apply,Equiv.apply_symm_apply,shuffle,Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr]
      rfl
    have hvi:∀i:Fin dg,Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQoutW.symm (e.symm (Sum.inr (Sum.inr i))))=
        S.eval x (Fin.cast houtS.symm (e0.symm (Sum.inr i))):=by
      intro i
      rw[hQvalues]
      simp only[E,Equiv.trans_apply,Equiv.apply_symm_apply,shuffle,Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr]
      rfl
    have hvg:∀(i:{i:Fin dg//i≠i0})(gam:Fin 2),Q.eval (fun t=>x (Fin.cast hQin t))
        (Fin.cast hQoutW.symm (e.symm (Sum.inr (Sum.inl (i,gam)))))=0:=by
      intro i gam
      rw[hQvalues]
      simp only[E,Equiv.trans_apply,Equiv.apply_symm_apply,shuffle,Equiv.sumCongr_apply,Equiv.refl_apply,Sum.map_inl,Sum.map_inr]
      rfl
    have he:=hTeval (fun t=>x (Fin.cast hQin t)) (fun c=>by change 0 ≤ Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQoutW.symm (e.symm (Sum.inl c)));rw[hvc];exact hcarry c)
      (fun i=>by change Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQoutW.symm (e.symm (Sum.inr (Sum.inr i))))∈Set.Icc (0:ℝ) 1;rw[hvi];exact hcoord i) hvg j
    cases heq:e j with
    | inl c=>
      have hj:=congrArg e.symm heq
      simp only[Equiv.symm_apply_apply] at hj
      simpa only[heq,hj,Equiv.apply_symm_apply,hvc,Fin.cast_cast] using he
    | inr a=>
      cases a with
      | inr i=>
        have hj:=congrArg e.symm heq
        simp only[Equiv.symm_apply_apply] at hj
        simpa only[heq,hj,Equiv.apply_symm_apply,hvi,Fin.cast_cast] using he
      | inl ig=>
        simpa only[heq,hvi,Fin.cast_cast] using he
  have common_scanner_geometry : (∀ (P Y:Type) [Fintype P] [Fintype Y] [DecidableEq P] [DecidableEq Y]
    (n d S B W0 W M:ℕ) (hd:1 ≤ d) (hnd:n ≤ d) (hB:B=S+n+1)
    (hW0:W0=B+(d-n)) (hW:W=W0+2*d) (hWlo:5 ≤ W) (hM:W+3 ≤ M)
    (ell:Fin (d+1)→ℕ) (T0:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin0:T0.dim 0=n) (hout0:T0.dim (T0.depth+1)=S)
    (hw0:∀j,j ≤ T0.depth+1→T0.dim j ≤ B)
    (Eold:Fin S≃P⊕(Y⊕Fin n)) (Eroot:Fin d≃Fin n⊕Fin (d-n))
    (hpos:∀(u:Fin n→ℝ),(∀i,u i∈Set.Icc (0:ℝ) 1)→∀a:Fin S,
      0 ≤ T0.eval (fun t=>u (Fin.cast hin0 t)) (Fin.cast hout0.symm a))
    (hcoords:∀(u:Fin n→ℝ),(∀i,u i∈Set.Icc (0:ℝ) 1)→∀i:Fin n,
      T0.eval (fun t=>u (Fin.cast hin0 t)) (Fin.cast hout0.symm (Eold.symm (Sum.inr (Sum.inr i))))=u i),
    let Carry:=P⊕(Y⊕Fin n)
    let i0:Fin (d+1):=0
    let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
    let cv:(Fin d→ℝ)→Fin (d+1)→ℝ:=fun x i=>match Ec.symm i with | Sum.inl _=>0 | Sum.inr a=>x a
    let ps:(Fin d→ℝ)→Carry→ℝ:=fun x c=>match c with
      | Sum.inl p=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inl p)))
      | Sum.inr (Sum.inl y)=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inr (Sum.inl y))))
      | Sum.inr (Sum.inr _)=>0
    ∃(T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=W)
      (e:Fin W≃Carry⊕((({i:Fin (d+1)//i≠i0})×Fin 2)⊕Fin (d+1))),
      T.depth=T0.depth+2*(∑i:{i:Fin (d+1)//i≠i0},PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i.val) ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ M) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T0)*∏i:{i:Fin (d+1)//i≠i0},(Real.sqrt (1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i.val) ∧
      ∀(x:Fin d→ℝ),(∀i,x i∈Set.Icc (0:ℝ) 1)→∀j:Fin W,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm j)=
          match e j with
          | Sum.inl c=>ps x c
          | Sum.inr (Sum.inr i)=>cv x i
          | Sum.inr (Sum.inl (i,gam))=>(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val)^(1/2:ℝ)*∑b:Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i.val),
            if (b:ℕ)%2=(gam:ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i.val b (cv x i.val) else 0) := by
    intro P Y _ _ _ _ n d S B W0 W M hd hnd hB hW0 hW hWlo hM ell T0 hin0 hout0 hw0 Eold Eroot hpos hcoords
    classical
    dsimp only
    let Carry:=P⊕(Y⊕Fin n)
    let i0:Fin (d+1):=0
    let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
    obtain ⟨Q,hQin,hQout,E,hQd,hQw,hQr,hQeval⟩:=common_coefficient_state P Y n d S B W0 hnd hB hW0 T0 hin0 hout0 hw0 Eold Eroot
    let e0:Fin W0≃Carry⊕Fin (d+1):=E.trans (Equiv.sumCongr (Equiv.refl _) Ec)
    have hc0:W0=Fintype.card Carry+(d+1):=by simpa using Fintype.card_congr e0
    have hcTail:Fintype.card {i:Fin (d+1)//i≠i0}=d:=by
      rw[Fintype.card_subtype_compl (fun i:Fin (d+1)=>i=i0)]
      simp
    have hcW:Fintype.card (Carry⊕((({i:Fin (d+1)//i≠i0})×Fin 2)⊕Fin (d+1)))=W:=by
      simp only[Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hcTail]
      omega
    let e:Fin W≃Carry⊕((({i:Fin (d+1)//i≠i0})×Fin 2)⊕Fin (d+1)):=Fintype.equivOfCardEq (by simpa using hcW.symm)
    have hQwidth:∀j,j ≤ Q.depth+1→Q.dim j ≤ M:=by intro j hj;exact (hQw j hj).trans (by omega)
    obtain ⟨T,hin,hout,hTd,hTw,hTr,hTe⟩:=carry_geometry_extension Carry (d+1) W0 W M (by omega) hWlo hM ell i0 rfl e0 e Q hQout hQwidth
    have hp:0 ≤ ∏i:{i:Fin (d+1)//i≠i0},(Real.sqrt (1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i.val):=by positivity
    refine ⟨T,hin.trans hQin,hout,e,by simpa only[hQd,i0] using hTd,hTw,hTr.trans (mul_le_mul_of_nonneg_right hQr hp),?_⟩
    intro x hx j
    let u:Fin n→ℝ:=fun i=>x (Eroot.symm (Sum.inl i))
    have hu:∀i,u i∈Set.Icc (0:ℝ) 1:=fun i=>hx _
    have hs:=hQeval x (fun i=>(hx i).1)
    have hcarry:∀c:Carry,Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQout.symm (e0.symm (Sum.inl c)))=
        match c with
        | Sum.inl p=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inl p)))
        | Sum.inr (Sum.inl y)=>T0.eval (fun t=>x (Eroot.symm (Sum.inl (Fin.cast hin0 t)))) (Fin.cast hout0.symm (Eold.symm (Sum.inr (Sum.inl y))))
        | Sum.inr (Sum.inr _)=>0:=by
      intro c
      dsimp only[e0,Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Equiv.refl_symm,Equiv.refl_apply,Sum.map_inl]
      rcases c with p|y|z
      · exact hs.1 p
      · exact hs.2.1 y
      · exact hs.2.2.1 z
    have hcoord:∀i:Fin (d+1),Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQout.symm (e0.symm (Sum.inr i)))=
        match Ec.symm i with | Sum.inl _=>0 | Sum.inr a=>x a:=by
      intro i
      dsimp only[e0,Equiv.symm_trans_apply,Equiv.sumCongr_symm,Equiv.sumCongr_apply,Equiv.refl_symm,Equiv.refl_apply,Sum.map_inr]
      cases he:Ec.symm i with
      | inl a=>exact hs.2.2.2.1 a
      | inr a=>
        rw[hs.2.2.2.2]
        cases ha:Eroot a with
        | inr v=>rfl
        | inl b=>
          have hc:=hcoords u hu b
          dsimp only[u] at hc
          dsimp only
          rw[hc]
          exact congrArg x (by simpa only[Equiv.symm_apply_apply] using (congrArg Eroot.symm ha).symm)
    have hnn:∀c:Carry,0 ≤ Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQout.symm (e0.symm (Sum.inl c))):=by
      intro c
      rw[hcarry]
      rcases c with p|y|z
      · exact hpos u hu _
      · exact hpos u hu _
      · exact le_rfl
    have hci:∀i:Fin (d+1),Q.eval (fun t=>x (Fin.cast hQin t)) (Fin.cast hQout.symm (e0.symm (Sum.inr i)))∈Set.Icc (0:ℝ) 1:=by
      intro i
      rw[hcoord]
      cases Ec.symm i with
      | inl _=>norm_num
      | inr a=>exact hx a
    have he:=hTe (fun t=>x (Fin.cast hQin t)) hnn hci j
    simp only[Fin.cast_cast,hcarry,hcoord,Ec] at he
    convert he using 1
    cases heq:e j with
    | inl c=>rfl
    | inr a=>
      cases a with
      | inr i=>rfl
      | inl ig=>
        congr 1
  have coupled_common_witness : (∀ (n d:ℕ) (hn:2 ≤ n) (hnd:n ≤ d) (ell:Fin n→ℕ) (geo:Fin (d+1)→ℕ)
    (c:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i))→ℝ) (A C:ℝ) (hA:0 < A) (hC:1 ≤ C)
    (hc:∀a,|c a| ≤ A) (hSq:∀i:Fin n,A^2 ≤ C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)^2*∏j:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell j)
    (hfirst:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell ⟨0,by omega⟩ ≤ 1/2) (Eroot:Fin d≃Fin n⊕Fin (d-n)),
    let TI:Type:={i:Fin n//i≠⟨0,by omega⟩}
    let Eta:Type:=TI→Fin 2
    let Carry:Type:=(Eta×Fin 2)⊕((TI×Fin 2)⊕Fin n)
    let S:ℕ:=2^n+3*n-2
    let B:ℕ:=S+n+1
    let W0:ℕ:=B+(d-n)
    let W:ℕ:=W0+2*d
    let Ec:(Fin 1⊕Fin d)≃Fin (d+1):=finSumFinEquiv.trans (finCongr (by omega))
    let cv:(Fin d→ℝ)→Fin (d+1)→ℝ:=fun x i=>match Ec.symm i with | Sum.inl _=>0 | Sum.inr a=>x a
    let sel:(Fin d→ℝ)→Fin n→ℝ:=fun x i=>x (Eroot.symm (Sum.inl i))
    ∃(Y:Fin n→Fin 2→(Fin n→ℝ)→ℝ) (P N:(Fin n→ℝ)→Eta→ℝ)
      (T:PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin:T.dim 0=d) (hout:T.dim (T.depth+1)=W)
      (e:Fin W≃Carry⊕((({i:Fin (d+1)//i≠0})×Fin 2)⊕Fin (d+1))),
      T.depth=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan n ell+2*∑i:{i:Fin (d+1)//i≠0},PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val ∧
      (∀j,j ≤ T.depth+1→T.dim j ≤ W+3) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2)*
        ∏i:{i:Fin (d+1)//i≠0},(Real.sqrt (1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo i.val))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,∀xi:Eta,P (sel x) xi∈Set.Icc 0 A ∧ N (sel x) xi∈Set.Icc 0 A) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,∀i:TI,∀g:Fin 2,Y i.val g (sel x)∈Set.Icc 0 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val)^(3/2:ℝ)/2)) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,
        (∑a:((i:Fin n)→Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell i)),(((2:ℝ)^n/∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i)*c a)*∏i:Fin n,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell i (a i) (sel x i))=
          A*∑xi:Eta,(P (sel x) xi/A-N (sel x) xi/A)*∏i:TI,Y i.val (xi i) (sel x)/((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i.val)^(3/2:ℝ)/2)) ∧
      (∀x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d,∀j:Fin W,
        T.eval (fun t=>x (Fin.cast hin t)) (Fin.cast hout.symm j)=
          match e j with
          | Sum.inl (Sum.inl (xi,b))=>if (b:ℕ)=0 then P (sel x) xi else N (sel x) xi
          | Sum.inl (Sum.inr (Sum.inl (i,g)))=>Y i.val g (sel x)
          | Sum.inl (Sum.inr (Sum.inr _))=>0
          | Sum.inr (Sum.inr i)=>cv x i
          | Sum.inr (Sum.inl (i,gam))=>(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo i.val)^(1/2:ℝ)*∑b:Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val),
            if (b:ℕ)%2=(gam:ℕ) then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent geo i.val b (cv x i.val) else 0)) := by
    intro n d hn hnd ell geo c A C hA hC hc hSq hfirst Eroot
    classical
    dsimp only
    obtain ⟨Y,P,N,T0,h0in,h0out,E0,h0d,h0w,h0r,hPN,hY,hCoord,hPNbound,hYbound,hCaps,hTerm⟩:=
      coupled_scanner_witness n hn ell c A C hA hC hc hSq hfirst
    let S:ℕ:=2^n+3*n-2
    let B:ℕ:=S+n+1
    let W0:ℕ:=B+(d-n)
    let W:ℕ:=W0+2*d
    have h2:2 ≤ 2^n+3*n:=(by norm_num:2 ≤ 3*2).trans ((Nat.mul_le_mul_left 3 hn).trans (Nat.le_add_left _ _))
    have hS:S+2=2^n+3*n:=by dsimp[S];rw[Nat.sub_add_cancel h2]
    have hB0:2^n+4*n-1 ≤ B:=by dsimp only[B];omega
    have hw0:∀j,j ≤ T0.depth+1→T0.dim j ≤ B:=fun j hj=>(h0w j hj).trans hB0
    have hpos:∀(u:Fin n→ℝ),(∀i,u i∈Set.Icc (0:ℝ) 1)→∀a:Fin S,
        0 ≤ T0.eval (fun t=>u (Fin.cast h0in t)) (Fin.cast h0out.symm a):=by
      intro u hu a
      have hu':u∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube n:=hu
      cases he:E0 a with
      | inl p=>
        have ha:a=E0.symm (Sum.inl p):=by simpa only[Equiv.symm_apply_apply] using congrArg E0.symm he
        rw[ha,hPN u hu']
        split_ifs
        · exact (hPNbound u hu' p.1).1.1
        · exact (hPNbound u hu' p.1).2.1
      | inr t=>
        cases t with
        | inl ig=>
          have ha:a=E0.symm (Sum.inr (Sum.inl ig)):=by simpa only[Equiv.symm_apply_apply] using congrArg E0.symm he
          rw[ha,hY u hu']
          exact (hYbound u hu' ig.1 ig.2).1
        | inr i=>
          have ha:a=E0.symm (Sum.inr (Sum.inr i)):=by simpa only[Equiv.symm_apply_apply] using congrArg E0.symm he
          rw[ha,hCoord u hu']
          exact (hu i).1
    obtain ⟨T,hin,hout,e,hTd,hTw,hTr,hTe⟩:=common_scanner_geometry _ _ n d S B W0 W (W+3) (by omega) hnd rfl rfl rfl (by dsimp[W,W0,B,S];omega) (by omega)
      geo T0 h0in h0out hw0 E0 Eroot hpos (fun u hu i=>hCoord u hu i)
    have hEn:0 ≤ ((n:ℝ)-1)/2+((n:ℝ)+1)*C^2:=by
      have hnR:(2:ℝ) ≤ n:=by exact_mod_cast hn
      have hcNN:0 ≤ ((n:ℝ)+1)*C^2:=by positivity
      linarith
    have hMr:max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T0) ≤ Real.exp (((n:ℝ)-1)/2+((n:ℝ)+1)*C^2):=
      max_le (Real.one_le_exp hEn) h0r
    have hProd:0 ≤ ∏i:{i:Fin (d+1)//i≠0},(Real.sqrt (1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh geo i.val))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK geo i.val):=by positivity
    refine ⟨Y,P,N,T,hin,hout,e,?_,hTw,hTr.trans (mul_le_mul_of_nonneg_right hMr hProd),?_,?_,?_,?_⟩
    · simpa only[h0d] using hTd
    · intro x hx xi;exact hPNbound _ (fun i=>hx _) xi
    · intro x hx i gam;exact hYbound _ (fun i=>hx _) i gam
    · intro x hx;exact hTerm _ (fun i=>hx _)
    · intro x hx j
      have he:=hTe x hx j
      cases hj:e j with
      | inl c=>
        cases c with
        | inl p=>
          have hT:=hPN (fun i=>x (Eroot.symm (Sum.inl i))) (fun i=>hx _) p.1 p.2
          simp only[hj] at he
          exact he.trans hT
        | inr y=>
          cases y with
          | inl ig=>
            have hT:=hY (fun i=>x (Eroot.symm (Sum.inl i))) (fun i=>hx _) ig.1 ig.2
            simp only[hj] at he
            exact he.trans hT
          | inr _=>simpa only[hj] using he
      | inr a=>cases a <;> simpa only[hj] using he
  exact ⟨cross_zero_embedding_allreal,cross_output_zero_pad,common_scanner_geometry,coupled_common_witness⟩
  /- @proof-region region.native.ArrayNetwork.A end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.native_array_group_a

