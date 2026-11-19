import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceGeometryNative.GeometryBundle
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceLambdaNative.Native.Elambda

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
theorem native_source_Elambda_decomposition : (
  let nodalHat (t : ℝ) : ℝ := max (1-|t|) 0
  let nodalParity (K : ℕ) (e : Fin 2) (x : ℝ) : ℝ :=
    ∑ j : Fin (K+1), if (j : ℕ)%2 = (e : ℕ) then nodalHat ((K:ℝ)*x-(j:ℝ)) else 0
  let sourceGeom (q K : ℕ) (al : Fin q → ℕ) (eta : Fin q → Fin 2) (x : Fin q → ℝ) : ℝ :=
    ∏ i, max (nodalParity K 0 (x i)) (nodalParity K 1 (x i)) *
      ((nodalParity K 1 (x i))^(al i-1)+(-1:ℝ)^(al i+(eta i:ℕ))*(nodalParity K 0 (x i))^(al i-1))/2
let intermediateCoefficientFunction (d q J : ℕ) (hqd : q≤d) (alpha : Fin d→ℕ)
    (f : (Fin d→ℝ)→ℝ) (eta : Fin q→ℕ) (k : Fin q→Fin (2^J)) : (Fin (d-q)→ℝ)→ℝ :=
  fun z=>coefA q (((2:ℝ)^J)⁻¹) (fun w:Fin d→ℝ=>partialDeriv f alpha w/(midxFact alpha:ℝ))
    (fun i:Fin q=>alpha ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩) eta (fun i=>(k i:ℕ)) z

  let intermediateLambdaComponent (d q J r : ℕ) (hqd : q≤d) (alpha : Fin d→ℕ)
    (f : (Fin d→ℝ)→ℝ) (Theta : (Fin q→ℕ)→(Fin q→ℝ)→ℝ)
    (eta : Fin q→ℕ) (lam : passiveLambda (d-q) J) (x : Fin d→ℝ) : ℝ :=
  Theta eta (actPart q x)*(((2:ℝ)^J)⁻¹)^(r-q)*
    ∑k:Fin q→Fin (2^J),(∏i,vTent (((2:ℝ)^J)⁻¹) (k i:ℕ) (actPart q x i))*
      passiveLambdaComponent (d-q) J (intermediateCoefficientFunction d q J hqd alpha f eta k) lam (pasPart q x)
  ∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : f ∈ HolderClass d s 1)
    (J : ℕ) (hJ : 1 ≤ J) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ min d (Nat.ceil s - 1))
    (alpha : Fin d → ℕ) (halpha : midxNorm alpha = r)
    (q : ℕ) (hqd : q ≤ d) (halphaq : ∀ i : Fin d, 0 < alpha i ↔ (i : ℕ) < q),
    ∃ (E : Finset (Fin q → ℕ)) (Theta : (Fin q → ℕ) → (Fin q → ℝ) → ℝ),
      (∀eta∈E,∀i:Fin q,eta i≤1) ∧
      (∀eta∈E,∀z:Fin q→ℝ,|Theta eta z|≤1) ∧
      (∀eta:Fin q→ℕ,Continuous (Theta eta)) ∧
      (∀eta z,Theta eta z=sourceGeom q (2^J)
        (fun i:Fin q=>alpha ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩)
        (fun i=>⟨eta i%2,Nat.mod_lt _ (by norm_num)⟩) (fun i=>max 0 (min 1 (z i)))) ∧
      (∀eta∈E,∀i:Fin q,alpha ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩=1→eta i=1) ∧
      E.card≤2^q ∧
      (∀x∈unitCube d,TKalpha (2^J) f alpha x=
        ∑eta∈E,∑lam:passiveLambda (d-q) J,
          intermediateLambdaComponent d q J r hqd alpha f Theta eta lam x)) := by
  /- @proof-region region.native.SourceLambda.ActualElambda begin -/
  intro nodalHat nodalParity sourceGeom intermediateCoefficientFunction intermediateLambdaComponent
  intro d hd s hs f hf J hJ r hr1 hr2 alpha halpha q hqd halphaq
  classical
  obtain ⟨E,Theta,hE,hT,hfact,hsource,hcont,hoodd⟩ := native_source_geometry_bundle.2.2 d hd s hs f hf J hJ r hr1 hr2 alpha halpha q hqd halphaq
  refine ⟨E,Theta,hE,hT,hcont,hsource,hoodd,?_,?_⟩
  · let embed : E→(Fin q→Fin 2) := fun eta i=>⟨eta.1 i,by have := hE eta.1 eta.2 i;omega⟩
    have hinj : Function.Injective embed := by
      intro eta nu heq
      apply Subtype.ext
      funext i
      exact congrArg (fun g:Fin q→Fin 2=>(g i:ℕ)) heq
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective embed hinj
  · intro x hx
    rw [hfact x hx]
    exact native_source_lambda_decomposition d q J r hqd alpha f Theta E x

  /- @proof-region region.native.SourceLambda.ActualElambda end -/
end
end Statlib.Imported

