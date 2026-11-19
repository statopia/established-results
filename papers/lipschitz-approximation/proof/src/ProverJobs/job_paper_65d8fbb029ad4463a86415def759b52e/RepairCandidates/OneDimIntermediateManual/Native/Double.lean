import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.Seeded
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.BalancedParallel
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.Affine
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
theorem inter_one_double_coefficient_geometry_scan : ∀ (J : ℕ) (a : ℕ→ℝ)
    (ha : ∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),(a k)^2≤1),
    ∃ (D : ℕ) (p : ℕ→ℕ) (T : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p)
      (hin : p 0=1) (idxP idxN idxY : Fin (p (D+1))),
      D=2*Statlib.Imported.OneDimIntermediateManual.Kj J ∧ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width D p≤20 ∧ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho T≤Real.sqrt 2*Real.exp (1/2) ∧
      ∀x∈Set.Icc (0:ℝ) 1,
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T (fun _=>x) idxP=(∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (a k)*Statlib.Imported.vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x) ∧
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T (fun _=>x) idxN=(∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (-a k)*Statlib.Imported.vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x) ∧
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T (fun _=>x) idxY=Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J)*(∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k x) := by
  /- @proof-region region.native.InterOne.Double begin -/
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
  have geometric_scan_energy : ∀ (J : ℕ),
    (∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),(Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J))^2)=1 := by
    intro J
    have hh : 0≤Statlib.Imported.OneDimIntermediateManual.hj J := by unfold Statlib.Imported.OneDimIntermediateManual.hj Statlib.Imported.OneDimIntermediateManual.Kj;positivity
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [Real.sq_sqrt hh]
    unfold Statlib.Imported.OneDimIntermediateManual.hj
    have hK : (Statlib.Imported.OneDimIntermediateManual.Kj J:ℝ)≠0 := by unfold Statlib.Imported.OneDimIntermediateManual.Kj;positivity
    exact mul_inv_cancel₀ hK
  intro J a ha
  classical
  let D : ℕ := 0+2*Statlib.Imported.OneDimIntermediateManual.Kj J
  let coeff : Fin 2→ℕ→ℝ := Fin.cases a (fun _=>fun _=>Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J))
  have hco : ∀i : Fin 2,(∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),(coeff i k)^2)≤1 := by
    intro i
    fin_cases i
    · exact ha
    · exact (geometric_scan_energy J).le
  choose p S hin hout hw hrpos hr hv using fun i : Fin 2=>inter_one_seeded_coefficient_scan J (coeff i) (hco i)
  have hD : 1≤D := by
    have hK : 0<Statlib.Imported.OneDimIntermediateManual.Kj J := by unfold Statlib.Imported.OneDimIntermediateManual.Kj;positivity
    dsimp only [D]
    omega
  obtain ⟨pU,U,hiU,hoU,hwU,hrU,hvU⟩ := inter_one_balanced_parallel_ssnp D 2 hD (by norm_num)
    p S (fun _=>10) hw (Real.exp (1/2)) (by exact Real.one_le_exp (by norm_num)) hrpos hr
  have hpU : pU 0=2 := by rw [hiU];simp_rw [hin];norm_num
  let A : Matrix (Fin (pU 0)) (Fin 1) ℝ := fun _ _=>1
  have hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖≤Real.sqrt 2 := by
    apply univariate_frobenius_bound A (Real.sqrt 2) (Real.sqrt_nonneg _)
    simp [A,Fin.sum_univ_one,hpU,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  obtain ⟨pF,F,hiF,hoF,hwF,hrF,hvF⟩ := inter_one_univariate_affine_ssnp A 0 (Real.sqrt 2) (Real.sqrt_nonneg _) hA
  have H := ssnp_fixed_compose 1 (pU 0) (pU (D+1)) 0 D 2 20
    pF pU F U hiF hoF rfl rfl (by simpa [hpU] using hwF) hwU
  obtain ⟨q,T,hiT,hoT,hwT,hrT,hvT⟩ := H
  let idx (i : Fin 2) (k : Fin 4) : Fin (q (0+D+1)) :=
    Fin.cast hoT.symm (Fin.cast hoU.symm (finSigmaFinEquiv ⟨i,Fin.cast (hout i).symm k⟩))
  have hfun : ∀x∈Set.Icc (0:ℝ) 1,∀i : Fin 2,∀k : Fin 4,
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun T (fun _=>x) (idx i k)=
        Statlib.Imported.OneDimIntermediateManual.vec4 0 (∑n∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (coeff i n)*Statlib.Imported.vTent (Statlib.Imported.OneDimIntermediateManual.hj J) n x)
          (∑n∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (-coeff i n)*Statlib.Imported.vTent (Statlib.Imported.OneDimIntermediateManual.hj J) n x) x k := by
    intro x hx i k
    have hfork : ssnpFixedEval F hiF hoF (fun _ : Fin 1=>x)=(fun _ : Fin (pU 0)=>x) := by
      have he := hvF (fun _ : Fin 1=>x)
      change ssnpFixedEval F hiF hoF (fun _ : Fin 1=>x)=_ at he
      rw [he]
      funext j
      simp [A,Matrix.mulVec,dotProduct]
    let j : Fin (pU (D+1)) := Fin.cast hoU.symm (finSigmaFinEquiv ⟨i,Fin.cast (hout i).symm k⟩)
    have hcomp := congrFun (hvT (fun _ : Fin 1=>x)) j
    rw [hfork] at hcomp
    have hpar := hvU (fun _ _=>x) j
    have hleft : (fun t=>PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.flatten (fun _ _=>x) (Fin.cast hiU t))=(fun _=>x) := by
      funext t
      rfl
    rw [hleft] at hpar
    have hright : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.flatten (fun r=>PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun (S r) (fun _=>x)) (Fin.cast hoU j)=
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun (S i) (fun _=>x) (Fin.cast (hout i).symm k) := by
      let Fout : (Sigma fun r : Fin 2=>Fin (p r (D+1)))→ℝ := fun z=>PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun (S z.1) (fun _=>x) z.2
      change Fout (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i,Fin.cast (hout i).symm k⟩))=Fout ⟨i,Fin.cast (hout i).symm k⟩
      exact congrArg Fout ((finSigmaFinEquiv (m:=2) (n:=fun r=>p r (D+1))).symm_apply_apply _)
    rw [hright] at hpar
    have hsingle := congrFun (hv i x hx) k
    change PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun (S i) (fun _=>x) (Fin.cast (hout i).symm k)=_ at hsingle
    exact hcomp.trans (hpar.trans hsingle)
  refine ⟨0+D,q,T,hiT,idx 0 1,idx 0 2,idx 1 1,by simp [D],by simpa using hwT,?_,?_⟩
  · have he := mul_le_mul hrU hrF (ssnp_rho_nonneg F) (Real.exp_pos (1/2)).le
    exact hrT.trans (by simpa only [mul_comm] using he)
  · intro x hx
    refine ⟨?_,?_,?_⟩
    · simpa [coeff,Statlib.Imported.OneDimIntermediateManual.vec4] using hfun x hx 0 1
    · simpa [coeff,Statlib.Imported.OneDimIntermediateManual.vec4] using hfun x hx 0 2
    · have he := hfun x hx 1 1
      have hc : coeff 1=(fun _=>Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J)) := by funext n;rfl
      rw [hc] at he
      simpa [Statlib.Imported.OneDimIntermediateManual.vec4,Statlib.Imported.OneDimIntermediateManual.relu,max_eq_left (Real.sqrt_nonneg (Statlib.Imported.OneDimIntermediateManual.hj J)),Finset.mul_sum] using he
  /- @proof-region region.native.InterOne.Double end -/
end
end Statlib.Imported

