import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1987275892_cd8f780b_7bc34553
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3267085212_9a9f95d5_6c9bf355

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207


open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1402946170_340c3b87 : ∀ (d : ℕ) (hd : 1≤d) (ι : Type) [Fintype ι]
    (W M : ℕ) (hW : d+2≤W) (CD gd CS ES TS ε : ℝ)
    (hCD : 1≤CD) (hgd : 0≤gd) (hε : 0≤ε)
    (c E t : ι→ℝ) (U : ι→(Fin d→ℝ)→ℝ)
    (hc : ∀i,0<c i) (hE : ∀i,0≤E i) (ht : ∀i,0≤t i)
    (hcs : ∑i,c i≤CS) (hes : ∑i,E i≤ES) (hts : ∑i,t i≤TS)
    (hparts : ∀i,∃ K : ℕ,∃ P : LNN.FNNRep d K,
      P.width≤W-(d+2) ∧ (K:ℝ)≤CD*(1+(M:ℝ)+t i) ∧ P.rho≤gd ∧
      ∀x∈LNN.cube d,|P.toFun x-U i x/c i|≤CD*(E i/c i)*ε),
    ∃ K : ι→ℕ,
      ((∑i,(K i+1):ℕ):ℝ)≤(CD+1)*((Fintype.card ι:ℝ)*((M:ℝ)+1)+TS) ∧
      ∀ L : ℕ,(∑i,(K i+1))≤L→∃N : LNN.FNNRep d L,
        N.width≤W ∧ N.rho≤Real.exp (2*gd*CS) ∧
        ∀x∈LNN.cube d,|N.toFun x-∑i,U i x|≤CD*ES*ε := by
  /- @proof-region region.target-node.session.579da92b2a914505 begin -/
  classical
  intro d hd ι _ W M hW CD gd CS ES TS ε hCD hgd hε c E t U hc hE ht hcs hes hts hparts
  classical
  choose K P hw hdepth hrho herr using hparts
  choose Q hQw hQf hQr using (fun i=>statopia_math_node_3267085212_9a9f95d5 d (K i) (P i) (c i))
  have hQerr (i : ι) (x) (hx : x∈LNN.cube d) :
      |(Q i).toFun x-U i x|≤CD*E i*ε := by
    rw [hQf]
    have hid : c i*(P i).toFun x-U i x=c i*((P i).toFun x-U i x/c i) := by field_simp [(hc i).ne']
    rw [hid,abs_mul,abs_of_pos (hc i)]
    have hh := mul_le_mul_of_nonneg_left (herr i x hx) (hc i).le
    have heq : c i*(CD*(E i/c i)*ε)=CD*E i*ε := by field_simp [(hc i).ne']
    exact hh.trans_eq heq
  have hsumD : ((∑i,(K i+1):ℕ):ℝ)≤(CD+1)*((Fintype.card ι:ℝ)*((M:ℝ)+1)+TS) := by
    have hh : ∑i,((K i:ℝ)+1)≤∑i,(CD*(1+(M:ℝ)+t i)+1) :=
      Finset.sum_le_sum (fun i _=>by linarith [hdepth i])
    have heq : (∑i,(CD*(1+(M:ℝ)+t i)+1))=
        CD*((Fintype.card ι:ℝ)*((M:ℝ)+1)+∑i,t i)+(Fintype.card ι:ℝ) := by
      simp only [mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
      simp [mul_comm,mul_left_comm,mul_assoc];ring
    rw [heq] at hh
    have hcard : (0:ℝ)≤Fintype.card ι := Nat.cast_nonneg _
    have hTS : 0≤TS := (Finset.sum_nonneg (fun i _=>ht i)).trans hts
    have hCD0 : 0≤CD := by linarith
    have hbase : (Fintype.card ι:ℝ)≤(Fintype.card ι:ℝ)*((M:ℝ)+1)+TS := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) M]
    have htC := mul_le_mul_of_nonneg_left hts hCD0
    push_cast
    nlinarith
  refine ⟨K,hsumD,?_⟩
  intro L hL
  obtain ⟨N,hNf,hNw,hNr⟩ := statopia_math_node_1987275892_cd8f780b d hd ι K Q (fun i=>c i*gd)
    (fun i=>mul_nonneg (hc i).le hgd)
    (fun i=>(hQr i).trans (by rw [abs_of_pos (hc i)];exact mul_le_mul_of_nonneg_left (hrho i) (hc i).le))
    0 L hL
  refine ⟨N,hNw.trans ?_,hNr.trans ?_,?_⟩
  · have hh : (Finset.univ : Finset ι).sup (fun i=>(Q i).width)≤W-(d+2) := by
      apply Finset.sup_le
      intro i hi
      rw [hQw]
      exact hw i
    omega
  · calc
      _ ≤ ∏i,Real.exp (2*(c i*gd)) := Finset.prod_le_prod
        (fun i _=>by nlinarith [hc i])
        (fun i _=>by simpa only [add_comm] using Real.add_one_le_exp (2*(c i*gd)))
      _ = Real.exp (2*gd*∑i,c i) := by rw [←Real.exp_sum];congr 1;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intros;ring
      _ ≤ Real.exp (2*gd*CS) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcs (by positivity))
  · intro x hx
    rw [hNf x hx,zero_add,←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑i,|(Q i).toFun x-U i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑i,CD*E i*ε := Finset.sum_le_sum (fun i _=>hQerr i x hx)
      _ = CD*(∑i,E i)*ε := by simp only [Finset.mul_sum,Finset.sum_mul]
      _ ≤ CD*ES*ε := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hes (by linarith)) hε
  /- @proof-region region.target-node.session.579da92b2a914505 end -/

end

end Statlib.Imported

