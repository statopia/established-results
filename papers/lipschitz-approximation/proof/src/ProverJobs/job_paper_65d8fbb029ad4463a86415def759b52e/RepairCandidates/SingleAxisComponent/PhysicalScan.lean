import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.NormalizedCoefficientScan
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.Affine
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.FixedCompose
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.CrossSSNPBridge

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
namespace Statlib.Imported.OneDimIntermediateManual
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.OneDimIntermediateManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.OneDimIntermediateManual))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct

theorem single_axis_physical_scan (J:ℕ) (C A:ℝ) (hC:1≤C) (hA:0<A)
    (c:ℕ→ℝ) (hc:∀k∈Finset.range (Kj J),|c k|≤A)
    (hmesh:A^2≤C^2*(hj J)^3) :
    ∃(T:CrossNet) (hin:T.dim 0=1) (hout:T.dim (T.depth+1)=8),
      T.depth=2*Kj J ∧ (∀j,j≤T.depth+1→T.dim j≤10) ∧
      crossRho T≤Real.exp (2*C^2) ∧
      ∀x∈Set.Icc (0:ℝ) 1,
        let y:=fun i:Fin 8=>T.eval (fun _=>x) (Fin.cast hout.symm i)
        y 0∈Set.Icc 0 A ∧ y 1∈Set.Icc 0 A ∧ y 7=x ∧
        (∀i:Fin 8,i≠0→i≠1→i≠7→y i=0) ∧
        y 0-y 1=(2/(hj J))*(∑k∈Finset.range (Kj J),c k*vTent (hj J) k x) := by
  classical
  have hCp:0<C:=by linarith
  obtain ⟨p,U,hinU,houtU,hwU,hposU,hrU,hvU⟩:=inter_one_normalized_coefficient_scan J C A hC hA c hc hmesh
  let B:Matrix (Fin 8) (Fin 4) ℝ:=fun i j=>
    if i=0 ∧ j=1 then 2*C else if i=1 ∧ j=2 then 2*C else if i=7 ∧ j=3 then 1 else 0
  have hBm (y:Fin 4→ℝ) (i:Fin 8) : B.mulVec y i=
      if i=0 then 2*C*y 1 else if i=1 then 2*C*y 2 else if i=7 then y 3 else 0:=by
    fin_cases i <;> simp [B,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  have hB:‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)‖≤2*C:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).1
    change ‖(Matrix.toEuclideanLin B) x‖^2≤(2*C*‖x‖)^2
    rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanLin_apply,hBm,Real.norm_eq_abs,sq_abs]
    rw [Fin.sum_univ_eight,Fin.sum_univ_four]
    simp only [show (1:Fin 8)≠0 by decide,show (2:Fin 8)≠0 by decide,show (2:Fin 8)≠1 by decide,show (2:Fin 8)≠7 by decide,show (3:Fin 8)≠0 by decide,show (3:Fin 8)≠1 by decide,show (3:Fin 8)≠7 by decide,show (4:Fin 8)≠0 by decide,show (4:Fin 8)≠1 by decide,show (4:Fin 8)≠7 by decide,show (5:Fin 8)≠0 by decide,show (5:Fin 8)≠1 by decide,show (5:Fin 8)≠7 by decide,show (6:Fin 8)≠0 by decide,show (6:Fin 8)≠1 by decide,show (6:Fin 8)≠7 by decide,show (7:Fin 8)≠0 by decide,show (7:Fin 8)≠1 by decide,ite_false,ite_true,add_zero]
    have hx0:=sq_nonneg (x.ofLp 0)
    have hx3:=sq_nonneg (x.ofLp 3)
    have hc2:(1:ℝ)≤(2*C)^2:=by nlinarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc2) hx3,mul_nonneg (sq_nonneg (2*C)) hx0]
  obtain ⟨pa,V,hinV,houtV,hwV,hrV,hvV⟩:=inter_one_univariate_affine_ssnp B (fun _=>0) (2*C) (by positivity) hB
  obtain ⟨pp,W,hinW,houtW,hwW,hrW,hvW⟩:=ssnp_fixed_compose 1 4 8 (0+2*Kj J) 0 10 8 p pa U V hinU houtU hinV houtV hwU (by simpa using hwV)
  obtain ⟨T,hTd,hTi,hTo,hTr,hTw,hTv⟩:=one_ssnp_cross_transport W
  have hbound:2*C*Real.exp (1/2)≤Real.exp (2*C^2):=by
    have ht:2*C-1≤Real.exp (2*C-1):=by exact (Real.add_one_le_exp (2*C-1)).trans' (by linarith)
    have hlog:2*C≤Real.exp (2*C-1):=by have :=Real.add_one_le_exp (2*C-1);linarith
    calc
      2*C*Real.exp (1/2)≤Real.exp (2*C-1)*Real.exp (1/2):=mul_le_mul_of_nonneg_right hlog (Real.exp_pos _).le
      _=Real.exp (2*C-1+1/2):=(Real.exp_add _ _).symm
      _≤Real.exp (2*C^2):=Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (C-1)])
  have hr:SSNP.rho W≤Real.exp (2*C^2):=hrW.trans ((mul_le_mul hrV hrU (by exact hposU.le) (by positivity)).trans hbound)
  refine ⟨T,hTi.trans hinW,hTo.trans houtW,by omega,hTw 10 (by simpa using hwW),hTr.le.trans hr,?_⟩
  intro x hx
  dsimp only
  obtain ⟨hu0,hu3,huP,huN,huD⟩:=hvU x hx
  let yy:Fin 4→ℝ:=fun i=>SSNP.netFun U (fun _=>x) (Fin.cast houtU.symm i)
  have hyy:∀i:Fin 8,T.eval (fun _=>x) (Fin.cast (hTo.trans houtW).symm i)=
      if i=0 then 2*C*yy 1 else if i=1 then 2*C*yy 2 else if i=7 then yy 3 else 0:=by
    intro i
    have ht:=hTv (fun _=>x) (Fin.cast houtW.symm i)
    have hw:=congrFun (hvW (fun _=>x)) i
    have hv:=congrFun (hvV yy) i
    simp only [ssnpFixedEval] at hw
    simp only [Fin.cast_cast] at ht
    rw [ht,hw]
    change SSNP.netFun V (fun j=>yy (Fin.cast hinV j)) (Fin.cast houtV.symm i)=_
    rw [hv]
    simpa only [Pi.add_apply,Pi.zero_apply,add_zero] using hBm yy i
  simp_rw [hyy]
  norm_num only [ite_true,show (1:Fin 8)≠0 by decide,show (7:Fin 8)≠0 by decide,show (7:Fin 8)≠1 by decide,ite_false]
  have hscale:0<2*C/A:=by positivity
  have hP:2*C*yy 1∈Set.Icc 0 A:=by
    constructor
    · have :=huP.1;dsimp only [yy];nlinarith [hA]
    · have :=huP.2
      dsimp only [yy]
      exact (div_le_one hA).1 (by simpa only [div_mul_eq_mul_div] using this)
  have hN:2*C*yy 2∈Set.Icc 0 A:=by
    constructor
    · have :=huN.1;dsimp only [yy];nlinarith [hA]
    · have :=huN.2
      dsimp only [yy]
      exact (div_le_one hA).1 (by simpa only [div_mul_eq_mul_div] using this)
  refine ⟨hP,hN,hu3,?_,?_⟩
  · intro i hi0 hi1 hi7;simp [hi0,hi1,hi7]
  · have hd:=congrArg (fun t:ℝ=>A*t) huD
    dsimp only [yy]
    have hh:hj J≠0:=by unfold hj Kj;positivity
    field_simp at hd ⊢
    nlinarith
end
end Statlib.Imported.OneDimIntermediateManual
#print axioms Statlib.Imported.OneDimIntermediateManual.single_axis_physical_scan

