import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.BinaryComponentFamily
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.LambdaDepth
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.SourceProductDepth

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000

theorem source_uniform_sorted_family_budget : ∀(d : ℕ)(hd : 2 ≤ d),∃B : ℝ,1 ≤ B ∧
    ∀(s : ℝ)(hs : (d:ℝ)/2+1<s)(J r M : ℕ)(hr : r ≤ d)(q : ℕ)(hq : 1 ≤ q)(hqd : q ≤ d)
      (f : (Fin d→ℝ)→ℝ)(alpha : Fin d→ℕ),
    (let c : passiveLambda (d-q) J→ℝ := fun lam=>∏i : passiveDetailSet (d-q) J lam,
      (Sum.elim (fun _:Fin 2=>(1:ℝ)) (fun l:Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam i))^(kappa d s)
     let err : ℝ := (((2:ℝ)^J)^r)⁻¹*(4:ℝ)^d*(9*((2.1:ℝ)^(Nat.clog 2 (d+r))-1))*
       (2:ℝ)^(-(2*((M+(d*J+10*d+10):ℕ):ℤ)))
     ∀(E : Finset (Fin q→ℕ))(U : (Fin q→ℕ)→passiveLambda (d-q) J→(Fin d→ℝ)→ℝ)
       (hE : ∀eta∈E,∀i,eta i ≤ 1)
       (hfun : ∀x∈unitCube d,TKalpha (2^J) f alpha x=∑eta∈E,∑lam,U eta lam x),
       (∀eta∈E,∀lam,∃D : ℕ,∃N:ReLUNet (20*d*4^d) D,
         1 ≤ D ∧ D ≤ (2*d+6)*(2^(J*q)*Fintype.card (passiveCells (d-q) J lam))+d*2^J+2*d+1+
           PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+r) (M+d*J+10*d+10) ∧
         N.rho d ≤ Gd d ∧ (∀x∈unitCube d,|netFun N x| ≤ (4:ℝ)^d) ∧
         (∀x∈unitCube d,|c lam*netFun N x-U eta lam x| ≤ err))→
∃n : ℕ,0<n ∧ ∃(D : Fin n→ℕ), (∀i,1 ≤ D i) ∧
      ∃(N : (i:Fin n)→ReLUNet (20*d*4^d) (D i))
        (c err : Fin n→ℝ) (U : Fin n→(Fin d→ℝ)→ℝ),
        (∀i,0 ≤ c i) ∧ (∀i,(N i).rho d ≤ Gd d) ∧
        (∀i,∀x∈unitCube d,|netFun (N i) x| ≤ (4:ℝ)^d) ∧
        (∑i,c i) ≤ (2:ℝ)^d*(Qds d s)^(d-1) ∧
        (∑i,((D i:ℝ)+1)) ≤ B*((2:ℝ)^J)^d+B*((J:ℝ)+2)^(d-1)*((M:ℝ)+1) ∧
        (∀x∈unitCube d,TKalpha (2^J) f alpha x=∑i,U i x) ∧
        (∀i,∀x∈unitCube d,|c i*netFun (N i) x-U i x| ≤ err i) ∧
        (∑i,err i) ≤ (2:ℝ)^(3*d)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ))) ) := by
  intro d hd
  obtain ⟨A,hA,hproduct⟩ := source_product_depth_uniform d
  let bN : ℕ := (2*d+6)*2^d+(3*d+2)*3^d+A*((11*d+10)*3^d)+A+1
  let B : ℝ := (2:ℝ)^d*(bN:ℝ)
  have hbN : 1 ≤ bN := by dsimp [bN];omega
  have hB : 1 ≤ B := by
    have hp : (1:ℝ) ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
    have hn : (1:ℝ) ≤ (bN:ℝ) := by exact_mod_cast hbN
    dsimp [B];nlinarith
  refine ⟨B,hB,?_⟩
  intro s hs J r M hr q hq hqd f alpha c err E U hE hfun hComp
  have hk : 0<kappa d s := by
    unfold kappa
    apply lt_min (by norm_num)
    exact div_pos (by linarith) (by positivity)
  let Dc : passiveLambda (d-q) J→ℕ := fun lam=>
    (2*d+6)*(2^(J*q)*Fintype.card (passiveCells (d-q) J lam))+d*2^J+2*d+1+A*(M+d*J+10*d+11)
  have hDc : ∀lam,1 ≤ Dc lam := by intro lam;dsimp [Dc];omega
  have hdepth : (∑lam:passiveLambda (d-q) J,((Dc lam:ℝ)+1)) ≤
      (bN:ℝ)*((2:ℝ)^J)^d+(bN:ℝ)*((J:ℝ)+2)^(d-1)*((M:ℝ)+1) := by
    have hh := source_lambda_depth_budget d q J M A hq hqd Dc (fun lam=>le_rfl)
    exact_mod_cast hh
  have hc : ∀lam,0 ≤ c lam := by
    intro lam
    apply Finset.prod_nonneg
    intro i hi
    apply Real.rpow_nonneg
    cases he : lam i <;> simp [he] <;> positivity
  have hcSum : (∑lam,c lam) ≤ (Qds d s)^(d-1) := source_lambda_norm_sum d q J hq hqd s hk
  have heps : 0 ≤ 9*((2.1:ℝ)^(Nat.clog 2 (d+r))-1) := by
    have hh := one_le_pow₀ (by norm_num:(1:ℝ) ≤ 2.1) (n:=Nat.clog 2 (d+r))
    linarith
  have her : 0 ≤ err := by dsimp [err];positivity
  have heSum : (∑lam:passiveLambda (d-q) J,err) ≤
      (((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ))) :=
    source_lambda_error_sum d q J M r hqd (fun _=>err) (fun _=>le_rfl) hr
  have hL : 0<Fintype.card (passiveLambda (d-q) J) := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨fun _=>Sum.inl 0⟩
  apply source_binary_component_family d q J r M hd hqd s f alpha (bN:ℝ)
    (by positivity) (passiveLambda (d-q) J) hL E hE c (fun _=>err) Dc U hc (fun _=>her) hDc
    hcSum heSum hdepth hfun
  intro eta heta lam
  obtain ⟨D,N,hD,hcap,hR,hBd,he⟩ := hComp eta heta lam
  refine ⟨D,N,hD,?_,hR,hBd,he⟩
  exact hcap.trans (Nat.add_le_add_left (hproduct r hr J M) _)
#print axioms source_uniform_sorted_family_budget
end
end Statlib.Imported

