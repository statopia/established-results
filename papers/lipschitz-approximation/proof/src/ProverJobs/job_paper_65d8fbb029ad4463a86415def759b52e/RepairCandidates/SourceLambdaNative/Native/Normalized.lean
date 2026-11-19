import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceLambdaNative.Native.Explicit
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NativeActualCompat.OperatorBridge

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
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem native_source_lambda_component_normalized : (∀ (d q J r : ℕ) (hqd : q≤ d) (hqr : q≤ r)
    (α : Fin d→ℕ) (f : (Fin d→ℝ)→ℝ) (Theta : (Fin q→ℕ)→(Fin q→ℝ)→ℝ)
    (η : Fin q→ℕ) (lam : passiveLambda (d-q) J) (x : Fin d→ℝ) (c : ℝ) (hc : 0< c),
    let a := fun (k : Fin q→Fin (2^J)) (z : Fin (d-q)→ℝ)=>
      coefA q (((2:ℝ)^J)⁻¹) (fun w=>partialDeriv f α w/(midxFact α:ℝ))
        (fun i=>α ⟨i,lt_of_lt_of_le i.isLt hqd⟩) η (fun i=>(k i:ℕ)) z
    let U := fun y : Fin d→ℝ=>Theta η (actPart q y)*(((2:ℝ)^J)⁻¹)^(r-q)*
      ∑k:Fin q→Fin (2^J),(∏i,vTent (((2:ℝ)^J)⁻¹) (k i:ℕ) (actPart q y i))*
        passiveLambdaComponent (d-q) J (a k) lam (pasPart q y)
    U x/c=Theta η (actPart q x)*passiveEndpointProduct (d-q) J lam (pasPart q x)*
      ∑k:Fin q→Fin (2^J),∑b:passiveCells (d-q) J lam,
        (((2:ℝ)^q)⁻¹*(((2:ℝ)^J)⁻¹)^r/c*intermediateTensorCoefficient d q J hqd α f η lam k b)*
          (∏i:Fin q,(2/(((2:ℝ)^J)⁻¹))*vTent (((2:ℝ)^J)⁻¹) (k i:ℕ) (actPart q x i))*
          passiveDetailProduct (d-q) J lam b (pasPart q x)) := by
  /- @proof-region region.native.SourceLambda.Normalized begin -/
  classical
  have native_source_lambda_active_tensor_normalization : ∀ {I B : Type} [Fintype I] [Fintype B]
        [DecidableEq I] [DecidableEq B] (q r : ℕ) (hqr : q≤r) (h c : ℝ)
        (hh : 0<h) (hc : 0<c) (a : I→B→ℝ) (v : I→Fin q→ℝ) (D : B→ℝ),
    (h^(r-q)/c)*(∑k:I,∑b:B,a k b*(∏i,v k i)*D b)=
          ∑k:I,∑b:B,(((2:ℝ)^q)⁻¹*h^r/c*a k b)*(∏i,(2/h)*v k i)*D b := by
    intro I B _ _ _ _ q r hqr h c hh hc a v D
    classical
    have hpow : h^r=h^(r-q)*h^q := by rw [←pow_add,Nat.sub_add_cancel hqr]
    have hs : (((2:ℝ)^q)⁻¹*h^r/c)*(2/h)^q=h^(r-q)/c := by
      rw [div_pow,hpow]
      field_simp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    calc _ = ((((2:ℝ)^q)⁻¹*h^r/c)*(2/h)^q)*a k b*(∏i,v k i)*D b := by rw [hs];ring
      _ = _ := by ring
  intro d q J r hqd hqr α f Theta η lam x c hc
  classical
  dsimp only
  have hn:=native_source_lambda_active_tensor_normalization q r hqr (((2:ℝ)^J)⁻¹) c (by positivity) hc
    (intermediateTensorCoefficient d q J hqd α f η lam)
    (fun k i=>vTent (((2:ℝ)^J)⁻¹) (k i:ℕ) (actPart q x i))
    (fun b=>passiveDetailProduct (d-q) J lam b (pasPart q x))
  rw [←hn]
  simp_rw [native_source_lambda_passiveLambdaComponent_explicit]
  unfold intermediateTensorCoefficient
  simp_rw [intermediate_sourcePartial_eq]
  simp only [midxFact,Nat.cast_prod,Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro b hb
  ring
  /- @proof-region region.native.SourceLambda.Normalized end -/
end
end Statlib.Imported

