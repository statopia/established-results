import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.UniformSortedFamily
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.SortedFamilyAssembly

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

theorem source_original72_from_components (d : ℕ) (hd : 2 ≤ d)
    (hCtor : ∀(s : ℝ)(hs : (d:ℝ)/2+1<s)(f : (Fin d→ℝ)→ℝ)(hf : f∈HolderClass d s 1)
      (J : ℕ)(hJ : 1 ≤ J)(r : ℕ)(hr1 : 1 ≤ r)(hr2 : r ≤ min d (Nat.ceil s-1))(M : ℕ)(hM : 1 ≤ M)
      (alpha : Fin d→ℕ)(halpha : midxNorm alpha=r)(q : ℕ)(hq : 1 ≤ q)(hqd : q ≤ d)(hqr : q ≤ r)
      (hactive : ∀i:Fin d,0 < alpha i ↔ i.val < q),
      ∃(E : Finset (Fin q→ℕ))(U : (Fin q→ℕ)→passiveLambda (d-q) J→(Fin d→ℝ)→ℝ),
        (∀eta∈E,∀i,eta i ≤ 1) ∧
        (∀x∈unitCube d,TKalpha (2^J) f alpha x=∑eta∈E,∑lam,U eta lam x) ∧
      (let c : passiveLambda (d-q) J→ℝ := fun lam=>∏i : passiveDetailSet (d-q) J lam,
      (Sum.elim (fun _:Fin 2=>(1:ℝ)) (fun l:Fin J=>((2:ℝ)^(l:ℕ))⁻¹) (lam i))^(kappa d s)
     let err : ℝ := (((2:ℝ)^J)^r)⁻¹*(4:ℝ)^d*(9*((2.1:ℝ)^(Nat.clog 2 (d+r))-1))*
       (2:ℝ)^(-(2*((M+(d*J+10*d+10):ℕ):ℤ)))
(∀eta∈E,∀lam,∃D : ℕ,∃N:ReLUNet (20*d*4^d) D,
         1 ≤ D ∧ D ≤ (2*d+6)*(2^(J*q)*Fintype.card (passiveCells (d-q) J lam))+d*2^J+2*d+1+
           PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+r)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+r) (M+d*J+10*d+10) ∧
         N.rho d ≤ Gd d ∧ (∀x∈unitCube d,|netFun N x| ≤ (4:ℝ)^d) ∧
         (∀x∈unitCube d,|c lam*netFun N x-U eta lam x| ≤ err)))) :
∃ B : ℝ, 1 ≤ B ∧
        ∀ (s : ℝ), (d : ℝ) / 2 + 1 < s →
          ∀ (f : (Fin d → ℝ) → ℝ), f ∈ HolderClass d s 1 →
            ∀ (J : ℕ), 1 ≤ J →
              ∀ (r : ℕ), 1 ≤ r → r ≤ min d (Nat.ceil s - 1) →
                ∀ (M : ℕ), 1 ≤ M →
                  ∃ (W D : ℕ) (N : ReLUNet W D),
                    1 ≤ D ∧
                      W ≤ Wd d ∧
                        (D : ℝ) ≤ B * ((2 : ℝ) ^ J) ^ d +
                            B * (((J : ℝ) + 2) ^ (d - 1)) * ((M : ℝ) + 1) ∧
                          ReLUNet.rho d N ≤ Gds d s ∧
                            ∀ x ∈ unitCube d,
                              |netFun N x - TKr r (2 ^ J) f x| ≤
                                (2 : ℝ) ^ (3 * d) * (Nd d : ℝ) * (((2 : ℝ) ^ J) ^ r)⁻¹ *
                                  (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
  obtain ⟨B,hB,hUniform⟩ := source_uniform_sorted_family_budget d hd
  refine ⟨(Nd d:ℝ)*B+1,?_,?_⟩
  · have hz : 0 ≤ (Nd d:ℝ)*B := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  · intro s hs f hf J hJ r hr1 hr2 M hM
    apply source72_from_sorted_families d hd s J r M hr2 hr1 f hf B hB
    intro g hg alpha halpha q hq hqd hqr hactive
    obtain ⟨E,U,hE,hfun,hComp⟩ := hCtor s hs g hg J hJ r hr1 hr2 M hM alpha halpha q hq hqd hqr hactive
    exact hUniform s hs J r M (hr2.trans (min_le_left _ _)) q hq hqd g alpha E U hE hfun hComp
#print axioms source_original72_from_components
end
end Statlib.Imported

