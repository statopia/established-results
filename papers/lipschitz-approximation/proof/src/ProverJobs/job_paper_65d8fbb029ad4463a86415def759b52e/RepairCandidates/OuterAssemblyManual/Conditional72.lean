import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OuterAssemblyManual.PositiveSerial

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

theorem source_Gd_pos (d : ℕ) (hd : 1 ≤ d) : 0<Gd d := by
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  unfold Gd
  positivity

theorem source_outer72_from_family (d : ℕ) (hd : 2 ≤ d) (s : ℝ)
    (J r M : ℕ) (f : (Fin d→ℝ)→ℝ) (B : ℝ) (hB : 1 ≤ B)
    (ι : Type) [Fintype ι] [DecidableEq ι] (hι : 0<Fintype.card ι)
    (Wv Dv : ι→ℕ) (hdW : ∀ν,d ≤ Wv ν) (hDv : ∀ν,1 ≤ Dv ν)
    (Nv : (ν : ι)→ReLUNet (Wv ν) (Dv ν)) (c err : ι→ℝ)
    (U : ι→(Fin d→ℝ)→ℝ) (hc : ∀ν,0 ≤ c ν)
    (hwidth : Finset.univ.sup Wv+d+1 ≤ Wd d)
    (hrho : ∀ν,(Nv ν).rho d ≤ Gd d)
    (hbound : ∀ν,∀x∈unitCube d,|netFun (Nv ν) x| ≤ (4:ℝ)^d)
    (hcSum : (∑ν,c ν) ≤ (2:ℝ)^d*(Nd d:ℝ)*(Qds d s)^(d-1))
    (hdepth : (∑ν : ι,((Dv ν:ℝ)+1)) ≤
      B*((2:ℝ)^J)^d+B*((J:ℝ)+2)^(d-1)*((M:ℝ)+1))
    (hdecomp : ∀x∈unitCube d,TKr r (2^J) f x=∑ν,U ν x)
    (herror : ∀ν,∀x∈unitCube d,|c ν*netFun (Nv ν) x-U ν x| ≤ err ν)
    (herrSum : (∑ν,err ν) ≤ (2:ℝ)^(3*d)*(Nd d:ℝ)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ)))) :
    ∃(W D : ℕ)(N : ReLUNet W D),1 ≤ D ∧ W ≤ Wd d ∧
      (D:ℝ) ≤ (B+1)*((2:ℝ)^J)^d+(B+1)*((J:ℝ)+2)^(d-1)*((M:ℝ)+1) ∧
      N.rho d ≤ Gds d s ∧ ∀x∈unitCube d,
        |netFun N x-TKr r (2^J) f x| ≤
          (2:ℝ)^(3*d)*(Nd d:ℝ)*(((2:ℝ)^J)^r)⁻¹*(2:ℝ)^(-(2*(M:ℤ))) := by
  classical
  have hG := source_Gd_pos d (by omega)
  obtain ⟨W,D,N,hD,hW,hdepthN,hrhoN,hfun⟩ := source_positive_depth_serial d (by omega)
    ι hι Wv Dv hdW hDv Nv c hc (Gd d) hG hrho hbound
  refine ⟨W,D,N,hD,hW.trans hwidth,?_,?_,?_⟩
  · have hDr : (D:ℝ) ≤ (∑ν : ι,(Dv ν+1):ℕ)+1 := by exact_mod_cast hdepthN
    push_cast at hDr
    have hK : (1:ℝ) ≤ ((2:ℝ)^J)^d := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hT : 0 ≤ ((J:ℝ)+2)^(d-1)*((M:ℝ)+1) := by positivity
    nlinarith
  · have hp : (∏ν : ι,(1+c ν*Gd d)) ≤ Real.exp (Gd d*∑ν,c ν) := by
      calc
        _ ≤ ∏ν : ι,Real.exp (c ν*Gd d) := Finset.prod_le_prod
          (fun ν _=>by nlinarith [hc ν])
          (fun ν _=>by simpa only [add_comm] using Real.add_one_le_exp (c ν*Gd d))
        _ = Real.exp (Gd d*∑ν,c ν) := by
          rw [←Real.exp_sum,Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intros;ring
    apply (hrhoN.trans hp).trans
    rw [Gds,if_neg (show d≠1 by omega)]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hcSum hG.le
    nlinarith
  · intro x hx
    rw [hfun x hx,hdecomp x hx,←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun ν _=>herror ν x hx)).trans herrSum)
#print axioms source_outer72_from_family
end
end Statlib.Imported

