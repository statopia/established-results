import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.FamilyReindex
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.BinaryBudgets
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.BinaryRestriction
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.LocalZero
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.Conditional72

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

theorem source_binary_component_family (d q J r M : ℕ) (hd : 2 ≤ d) (hqd : q ≤ d)
    (s : ℝ) (f : (Fin d→ℝ)→ℝ) (alpha : Fin d→ℕ) (B : ℝ) (hB : 0 ≤ B)
    (L : Type) [Fintype L] [DecidableEq L] (hL : 0<Fintype.card L)
    (E : Finset (Fin q→ℕ)) (hE : ∀eta∈E,∀i,eta i ≤ 1)
    (c err : L→ℝ) (Dc : L→ℕ) (U : (Fin q→ℕ)→L→(Fin d→ℝ)→ℝ)
    (hc : ∀lam,0 ≤ c lam) (her : ∀lam,0 ≤ err lam) (hDc : ∀lam,1 ≤ Dc lam)
    (hcs : (∑lam,c lam) ≤ (Qds d s)^(d-1))
    (hes : (∑lam,err lam) ≤ (((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ))))
    (hdep : (∑lam,((Dc lam:ℝ)+1)) ≤
      B*((2:ℝ)^J)^d+B*((J:ℝ)+2)^(d-1)*((M:ℝ)+1))
    (hfun : ∀x∈unitCube d,TKalpha (2^J) f alpha x=∑eta∈E,∑lam,U eta lam x)
    (hComp : ∀eta∈E,∀lam,∃D : ℕ,∃N:ReLUNet (20*d*4^d) D,
      1 ≤ D ∧ D ≤ Dc lam ∧ N.rho d ≤ Gd d ∧
      (∀x∈unitCube d,|netFun N x| ≤ (4:ℝ)^d) ∧
      (∀x∈unitCube d,|c lam*netFun N x-U eta lam x| ≤ err lam)) :
∃n : ℕ,0<n ∧ ∃(D : Fin n→ℕ), (∀i,1 ≤ D i) ∧
      ∃(N : (i:Fin n)→ReLUNet (20*d*4^d) (D i))
        (c err : Fin n→ℝ) (U : Fin n→(Fin d→ℝ)→ℝ),
        (∀i,0 ≤ c i) ∧ (∀i,(N i).rho d ≤ Gd d) ∧
        (∀i,∀x∈unitCube d,|netFun (N i) x| ≤ (4:ℝ)^d) ∧
        (∑i,c i) ≤ (2:ℝ)^d*(Qds d s)^(d-1) ∧
        (∑i,((D i:ℝ)+1)) ≤ ((2:ℝ)^d*B)*((2:ℝ)^J)^d+((2:ℝ)^d*B)*((J:ℝ)+2)^(d-1)*((M:ℝ)+1) ∧
        (∀x∈unitCube d,TKalpha (2^J) f alpha x=∑i,U i x) ∧
        (∀i,∀x∈unitCube d,|c i*netFun (N i) x-U i x| ≤ err i) ∧
        (∑i,err i) ≤ (2:ℝ)^(3*d)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ))) := by
  classical
  let I := (Fin q→Fin 2)×L
  let eta : (Fin q→Fin 2)→(Fin q→ℕ) := fun b i=>(b i:ℕ)
  let cc : I→ℝ := fun v=>if eta v.1∈E then c v.2 else 0
  let ee : I→ℝ := fun v=>if eta v.1∈E then err v.2 else 0
  let UU : I→(Fin d→ℝ)→ℝ := fun v x=>if eta v.1∈E then U (eta v.1) v.2 x else 0
  have hchoices (v:I) : ∃D : ℕ,∃N:ReLUNet (20*d*4^d) D,
      1 ≤ D ∧ D ≤ Dc v.2 ∧ N.rho d ≤ Gd d ∧
      (∀x∈unitCube d,|netFun N x| ≤ (4:ℝ)^d) ∧
      (∀x∈unitCube d,|cc v*netFun N x-UU v x| ≤ ee v) := by
    by_cases hv : eta v.1∈E
    · simpa only [cc,ee,UU,if_pos hv] using hComp (eta v.1) hv v.2
    · obtain ⟨N,hR,hN⟩ := source_local_zero d (20*d*4^d)
      refine ⟨1,N,le_rfl,hDc v.2,?_,?_,?_⟩
      · rw [hR];exact (source_Gd_pos d (by omega)).le
      · intro x hx;rw [hN];simp
      · intro x hx;simp [cc,ee,UU,hv]
  choose D N hD hcap hR hBd he using hchoices
  have hI : 0<Fintype.card I := by
    obtain ⟨l⟩ := Fintype.card_pos_iff.mp hL
    exact Fintype.card_pos_iff.mpr ⟨⟨(fun _=>0),l⟩⟩
  apply source_family_reindex d s J r M f alpha ((2:ℝ)^d*B) I hI D hD N cc ee UU
  · intro v;dsimp [cc];split_ifs
    · exact hc v.2
    · exact le_rfl
  · exact hR
  · exact hBd
  · have hnon : 0 ≤ (Qds d s)^(d-1) := (Finset.sum_nonneg (fun l _=>hc l)).trans hcs
    apply source_binary_sum_bound d q hqd L (fun b l=>cc (b,l)) _ hnon
    intro b
    by_cases hb : eta b∈E
    · simpa [cc,hb] using hcs
    · simpa [cc,hb] using hnon
  · have hdLam (b:Fin q→Fin 2) : (∑l,((D (b,l):ℝ)+1)) ≤
        B*((2:ℝ)^J)^d+B*((J:ℝ)+2)^(d-1)*((M:ℝ)+1) := by
      apply (Finset.sum_le_sum (fun l (_:l∈(Finset.univ:Finset L))=>
        show (D (b,l):ℝ)+1 ≤ (Dc l:ℝ)+1 by
          have hh : (D (b,l):ℝ) ≤ (Dc l:ℝ) := by exact_mod_cast hcap (b,l)
          linarith)).trans hdep
    have hh := source_binary_sum_bound d q hqd L (fun b l=>(D (b,l):ℝ)+1)
      (B*((2:ℝ)^J)^d+B*((J:ℝ)+2)^(d-1)*((M:ℝ)+1)) (by positivity) hdLam
    dsimp [I] at *
    nlinarith [hh]
  · intro x hx
    rw [hfun x hx]
    change (∑eta∈E,∑l,U eta l x)=∑v:(Fin q→Fin 2)×L,UU v x
    rw [Fintype.sum_prod_type]
    rw [←source_binary_restrict_sum q E hE (fun e=>∑l,U e l x)]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases he : eta b∈E
    · simp [UU,eta] at he ⊢
    · simp [UU,eta] at he ⊢
  · exact he
  · apply source_binary_error_budget d q J r M hqd L (fun b l=>ee (b,l))
    intro b
    by_cases hb : eta b∈E
    · simpa [ee,hb] using hes
    · have hh : 0 ≤ (((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ))) := by positivity
      simpa [ee,hb] using hh
#print axioms source_binary_component_family
end
end Statlib.Imported

