import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.Finite
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.Affine
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.ZeroConstant
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix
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
theorem inter_one_seeded_coefficient_scan : ∀ (J : ℕ) (a : ℕ→ℝ)
    (ha : ∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),(a k)^2≤1),
    ∃ (p : ℕ→ℕ) (T : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation (0+2*Statlib.Imported.OneDimIntermediateManual.Kj J) p)
      (hin : p 0=1) (hout : p (0+2*Statlib.Imported.OneDimIntermediateManual.Kj J+1)=4),
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width (0+2*Statlib.Imported.OneDimIntermediateManual.Kj J) p≤10 ∧ 0<PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T ∧ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T≤Real.exp (1/2) ∧
      ∀x∈Set.Icc (0:ℝ) 1,
        (fun i : Fin 4=>PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T (fun _=>x) (Fin.cast hout.symm i))=
          Statlib.Imported.OneDimIntermediateManual.vec4 0 (∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (a k)*Statlib.Imported.vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x)
            (∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (-a k)*Statlib.Imported.vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x) x := by
  /- @proof-region region.native.InterOne.Seeded begin -/
  classical
  let ssnpFixedEval : ∀{D : ℕ}{p : ℕ→ℕ},PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p→∀{m n : ℕ},p 0=m→p (D+1)=n→(Fin m→ℝ)→Fin n→ℝ :=
    fun {D} {p} T {m} {n} hi ho x i=>PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)
  have univariate_frobenius_bound : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) (hc : 0≤c) (hA : (∑i,∑j,(A i j)^2)≤c^2),
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖≤c := by
    intro m n A c hc hA
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro x
    have hx : (∑ j : Fin n, x.ofLp j ^ 2) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs,sq_abs]
    have hmv : ∀ i : Fin m, (A.mulVec x.ofLp i)^2≤(∑j,(A i j)^2)*‖x‖^2 := by
      intro i
      simpa only [Matrix.mulVec,dotProduct,hx] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun j=>A i j) x.ofLp
    have hsq : ‖(Matrix.toEuclideanLin A) x‖^2≤(c*‖x‖)^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc (∑i:Fin m,‖((Matrix.toEuclideanLin A) x).ofLp i‖^2)
          ≤ ∑i:Fin m,(∑j,(A i j)^2)*‖x‖^2 := by
            apply Finset.sum_le_sum
            intro i hi
            rw [Real.norm_eq_abs,sq_abs,Matrix.ofLp_toEuclideanLin_apply]
            exact hmv i
        _ = (∑i,∑j,(A i j)^2)*‖x‖^2 := by rw [Finset.sum_mul]
        _ ≤ c^2*‖x‖^2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
        _ = (c*‖x‖)^2 := by ring
    simpa only [abs_of_nonneg (norm_nonneg _)] using
      abs_le_of_sq_le_sq hsq (mul_nonneg hc (norm_nonneg _))
  have ssnp_rho_nonneg : ∀ {D : ℕ} {p : ℕ→ℕ} (T : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p),
    0≤PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T := by
    intro D p T
    apply Finset.prod_nonneg
    intro j Statlib.Imported.OneDimIntermediateManual.hj
    apply Real.sSup_nonneg
    rintro y ⟨I,hI,J,hJ,rfl⟩
    exact norm_nonneg _
  have ssnp_fixed_compose : ∀ (m n k D1 D2 W1 W2 : ℕ) (p1 p2 : ℕ→ℕ)
    (T1 : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D1 p1) (T2 : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D2 p2)
    (hi1 : p1 0=m) (ho1 : p1 (D1+1)=n) (hi2 : p2 0=n) (ho2 : p2 (D2+1)=k)
    (hw1 : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width D1 p1≤W1) (hw2 : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width D2 p2≤W2),
    ∃ (p : ℕ→ℕ) (T : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation (D1+D2) p)
      (hi : p 0=m) (ho : p (D1+D2+1)=k),
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width (D1+D2) p≤ max W1 W2 ∧
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T≤PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T2*PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T1 ∧
      ∀x,ssnpFixedEval T hi ho x=ssnpFixedEval T2 hi2 ho2 (ssnpFixedEval T1 hi1 ho1 x) := by
    intro m n k D1 D2 W1 W2 p1 p2 T1 T2 hi1 ho1 hi2 ho2 hw1 hw2
    have hc : p1 (D1+1)=p2 0 := ho1.trans hi2.symm
    obtain ⟨p,T,hi',ho',hw,hv,hr⟩ :=
      (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.paper_33e631f4510547698aa6a79a62f1e3ce).2.1
        D1 D2 p1 p2 W1 W2 T1 T2 hw1 hw2 hc
    let hi : p 0=m := hi'.trans hi1
    let ho : p (D1+D2+1)=k := ho'.trans ho2
    refine ⟨p,T,hi,ho,hw,hr,?_⟩
    intro x
    funext i
    have h := congrFun (hv (fun j=>x (Fin.cast hi j))) (Fin.cast ho.symm i)
    unfold ssnpFixedEval
    change PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)=_
    rw [h]
    apply congrArg₂ (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T2)
    · funext j
      apply congrArg₂ (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T1)
      · funext l
        apply congrArg x
        exact Fin.ext rfl
      · exact Fin.ext rfl
    · exact Fin.ext rfl
  intro J a ha
  classical
  obtain ⟨p0,T0,hin0,hout0,hw0,hr0,hv0⟩ := inter_one_finite_coefficient_scan J a ha
  let A : Matrix (Fin 4) (Fin 1) ℝ := fun i j=>if i=3 then 1 else 0
  have hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖≤1 := by
    apply univariate_frobenius_bound A 1 (by norm_num)
    norm_num [A,Fin.sum_univ_succ]
  obtain ⟨ps,S,his,hos,hws,hrs,hvs⟩ := inter_one_univariate_affine_ssnp A 0 1 (by norm_num) hA
  have H := ssnp_fixed_compose 1 4 4 0 (2*Statlib.Imported.OneDimIntermediateManual.Kj J) 4 10
    ps p0 S T0 his hos hin0 hout0 (by simpa using hws) hw0
  obtain ⟨p,T,hin,hout,hw,hr,hv⟩ := H
  have hvalue : ∀x∈Set.Icc (0:ℝ) 1,
        ssnpFixedEval T hin hout (fun _ : Fin 1=>x)=
          Statlib.Imported.OneDimIntermediateManual.vec4 0 (∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (a k)*Statlib.Imported.vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x)
            (∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (-a k)*Statlib.Imported.vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x) x := by
    intro x hx
    rw [hv (fun _ : Fin 1=>x)]
    have hseed : ssnpFixedEval S his hos (fun _ : Fin 1=>x)=Statlib.Imported.OneDimIntermediateManual.vec4 0 0 0 x := by
      have he := hvs (fun _ : Fin 1=>x)
      change ssnpFixedEval S his hos (fun _ : Fin 1=>x)=_ at he
      rw [he]
      funext i
      fin_cases i <;> simp [A,Statlib.Imported.OneDimIntermediateManual.vec4,Matrix.mulVec,dotProduct,Fin.sum_univ_one]
    rw [hseed]
    exact hv0 x hx
  have hcarry : ∀x∈Set.Icc (0:ℝ) 1,
    PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T (fun j=>x) (Fin.cast hout.symm 3)=x := by
    intro x hx
    have he := congrFun (hvalue x hx) 3
    simpa [ssnpFixedEval,Statlib.Imported.OneDimIntermediateManual.vec4] using he
  have hpos : 0<PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T := by
    by_contra hnot
    have hz : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T=0 := le_antisymm (not_lt.mp hnot) (ssnp_rho_nonneg T)
    have he := congrFun (inter_one_ssnp_zero_constant T hz (fun _=>0) (fun _=>1)) (Fin.cast hout.symm 3)
    rw [hcarry 0 (by constructor <;> norm_num),hcarry 1 (by constructor <;> norm_num)] at he
    norm_num at he
  refine ⟨p,T,hin,hout,by simpa using hw,hpos,?_,hvalue⟩
  exact hr.trans ((mul_le_mul_of_nonneg_left hrs (ssnp_rho_nonneg T0)).trans (by simpa using hr0))
  /- @proof-region region.native.InterOne.Seeded end -/
end
end Statlib.Imported

