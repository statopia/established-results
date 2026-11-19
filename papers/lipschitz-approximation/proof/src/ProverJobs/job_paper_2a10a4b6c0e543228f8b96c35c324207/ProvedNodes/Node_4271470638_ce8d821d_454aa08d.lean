import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1396985488_a75259a4_7f14df36
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1486206162_ae6163a2_fe669680
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1912291213_5faf8874_c5a8f47f
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2210809851_fdecac44_901b6445
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2971623466_fe6ba726_474f8c21
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3746690401_cb716de4_a7883793
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3810702606_e7da5aa6_30fb9d76
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3820125283_a6614794_29d0f753
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_688065802_4681595a_895e6e6b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207










open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator.ReluNet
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
theorem statopia_math_node_4271470638_ce8d821d : ∀ (d : ℕ) (hd : 1≤d) (n : ℕ) (K : Fin n → ℕ) (P : (i : Fin n) → LNN.FNNRep d (K i)) (C : Fin n → ℝ) (hC : ∀i,0≤C i) (hrho : ∀i,(P i).rho≤C i) (c0 : ℝ),
    ∃ (D : ℕ) (N : LNN.FNNRep d D),
      (∀x∈LNN.cube d,N.toFun x=c0+∑i : Fin n,(P i).toFun x) ∧
      N.width≤(Finset.univ : Finset (Fin n)).sup (fun i => (P i).width)+d+2 ∧
      D≤∑i : Fin n,(K i+1) ∧ N.rho≤∏i : Fin n,(1+2*C i) := by
  /- @proof-region region.target-node.session.546d0130bff88245 begin -/
  let ssnpFixedEval {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
      {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) : Fin n→ℝ :=
    fun i=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)
  intro d hd n K P C hC hrho c0
  classical
  let W := (Finset.univ : Finset (Fin n)).sup (fun i => (P i).width)+d+2
  have hWM : d+1≤W := by dsimp [W]; omega
  have hW : 1≤W := by omega
  choose Ds ps Ts his hos hds hws hrs hvs using (fun i => statopia_math_node_3820125283_a6614794 d (K i) (P i) (C i) (hC i) (hrho i))
  choose B hB hb using (fun i => statopia_math_node_1396985488_a75259a4 d (K i) (P i))
  let S : ℝ := ∑i : Fin n,B i
  let Codes := Σ D : ℕ, Σ p : ℕ → ℕ, SSNP.Representation D p
  let pack : Fin n → Codes := fun i => ⟨Ds i,ps i,Ts i⟩
  let IL := List.finRange n
  let L : List Codes := IL.map pack
  let step : (Fin (d+1) → ℝ) → Codes → (Fin (d+1) → ℝ) := fun x T => 
    if h : T.2.1 0=d+1 ∧ T.2.1 (T.1+1)=d+1 then
      fun i => SSNP.netFun T.2.2 (fun j => x (Fin.cast h.1 j)) (Fin.cast h.2.symm i)
    else x
  let U : Fin n → (Fin (d+1) → ℝ) → (Fin (d+1) → ℝ) := fun i v => ssnpFixedEval (Ts i) (his i) (hos i) v
  have hstep : ∀i v,step v (pack i)=U i v := by
    intro i v
    simp only [step,pack,dif_pos (show (ps i 0=d+1 ∧ ps i (Ds i+1)=d+1) from ⟨his i,hos i⟩),U,ssnpFixedEval]
    try rfl
  have hlend : ∀T∈L,T.2.1 0=d+1 ∧ T.2.1 (T.1+1)=d+1 := by
    intro T hT
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hT
    exact ⟨his i,hos i⟩
  have hlwidth : ∀T∈L,SSNP.width T.1 T.2.1≤W := by
    intro T hT
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hT
    exact (hws i).trans (by
      have hpi : (P i).width ≤ (Finset.univ : Finset (Fin n)).sup (fun i => (P i).width) := by
        simpa only using (Finset.le_sup (f := fun i : Fin n => (P i).width) (Finset.mem_univ i))
      dsimp [W]
      omega)
  have hn : ∀ (D : ℕ) (p : ℕ → ℕ) (T : SSNP.Representation D p),0≤SSNP.rho T := by
    intro D p T
    unfold SSNP.rho
    apply Finset.prod_nonneg
    intro j hj
    unfold SSNP.ssnp
    apply Real.sSup_nonneg
    rintro r ⟨I,hI,J,hJ,rfl⟩
    exact norm_nonneg _
  have hlist : ∃ (D : ℕ) (p : ℕ → ℕ) (T : SSNP.Representation D p) (hi : p 0=d+1) (ho : p (D+1)=d+1),
      D=(L.map (fun T => T.1)).sum ∧ SSNP.width D p≤W ∧
      SSNP.rho T≤(L.map (fun T => SSNP.rho T.2.2)).prod ∧
      ∀x i,ssnpFixedEval T hi ho x i=(L.foldl step x) i := by
    by_cases hL : L≠[]
    · exact statopia_math_node_1486206162_ae6163a2 (d+1) W L hL hlend hlwidth
    · have he : L=[] := by simpa only [not_not] using hL
      obtain ⟨p,T,hi,ho,hw,hr,hv⟩ := statopia_math_node_1912291213_5faf8874 d (fun _ => 0) 0 0 le_rfl (by simp; rfl)
      refine ⟨0,p,T,hi,ho,?_,hw.trans hWM,?_,?_⟩
      · simp only [he,List.map_nil,List.sum_nil]
      · simpa only [he,List.map_nil,List.prod_nil,add_zero] using hr
      · intro x i
        have hh := congrFun (hv x) i
        have hself : @Fin.cons d (fun _ => ℝ) (x 0) (fun j => x j.succ) = x := by
          funext q
          refine Fin.cases ?_ (fun j => ?_) q
          all_goals simp
        simpa [he,ssnpFixedEval,hself] using hh
  obtain ⟨D,p,T,hi,ho,hdepth,hwidth,hnorm,hval⟩ := hlist
  have hfold : ∀x∈LNN.cube d,
      ssnpFixedEval T hi ho (@Fin.cons d (fun _ => ℝ) S x)=
        @Fin.cons d (fun _ => ℝ) (S+∑i : Fin n,(P i).toFun x) x := by
    intro x hx
    funext i
    rw [hval]
    dsimp only [L]
    rw [List.foldl_map]
    simp_rw [hstep]
    have hU : ∀j v,(∀k,0≤v k)  →  0≤v 0+(P j).toFun (fun k => v k.succ)  → 
        U j v=@Fin.cons d (fun _ => ℝ) (v 0+(P j).toFun (fun k => v k.succ)) (fun k => v k.succ) := by
      intro j v hv hs
      funext q
      exact hvs j v hv hs q
    have hS : (IL.map B).sum≤S := by
      rw [←Fin.sum_univ_def]
    have hf := statopia_math_node_2210809851_fdecac44 IL (fun j x => (P j).toFun x) B hB hb U hU x hx S hS
    rw [hf]
    rw [←Fin.sum_univ_def]
  obtain ⟨pi,Ti,hii,hoi,hwi,hni,hvi⟩ := statopia_math_node_3746690401_cb716de4 d S
  obtain ⟨pr,Tr,hir,hor,hwr,hnr,hvr⟩ := statopia_math_node_688065802_4681595a d (c0-S)
  obtain ⟨pa,Ta,hia,hoa,hwa,hna,hva⟩ :=
    statopia_math_node_2971623466_fe6ba726 d (d+1) (d+1) 0 D W W pi p Ti T hii hoi hi ho (hwi.trans hWM) hwidth
  obtain ⟨pf,Tf,hif,hof,hwf,hnf,hvf⟩ :=
    statopia_math_node_2971623466_fe6ba726 d (d+1) 1 (0+D) 0 W W pa pr Ta Tr hia hoa hir hor
      (by simpa only [max_self] using hwa) (hwr.trans hWM)
  change ∀x, ssnpFixedEval Ta hia hoa x = ssnpFixedEval T hi ho (ssnpFixedEval Ti hii hoi x) at hva
  change ∀x, ssnpFixedEval Tf hif hof x = ssnpFixedEval Tr hir hor (ssnpFixedEval Ta hia hoa x) at hvf
  have hfwidth : SSNP.width (0+D+0) pf≤W := by simpa only [max_self] using hwf
  have hffun : ∀x∈LNN.cube d,ssnpFixedEval Tf hif hof x 0=c0+∑i : Fin n,(P i).toFun x := by
    intro x hx
    rw [hvf,hva]
    have hinit : ssnpFixedEval Ti hii hoi x=@Fin.cons d (fun _ => ℝ) S x := hvi x
    rw [hinit,hfold x hx]
    have hh := hvr (@Fin.cons d (fun _ => ℝ) (S+∑i : Fin n,(P i).toFun x) x)
    change ssnpFixedEval Tr hir hor _ 0=_ at hh
    rw [hh]
    simp only [Fin.cons_zero]
    ring
  have hnrho : SSNP.rho Tf≤∏i : Fin n,(1+2*C i) := by
    have ha : SSNP.rho Ta≤SSNP.rho T :=
      hna.trans ((mul_le_mul_of_nonneg_left hni (hn _ _ T)).trans_eq (mul_one _))
    have hf : SSNP.rho Tf≤SSNP.rho Ta :=
      hnf.trans ((mul_le_mul_of_nonneg_right hnr (hn _ _ Ta)).trans_eq (one_mul _))
    apply (hf.trans ha).trans
    apply hnorm.trans
    simp only [L,List.map_map]
    rw [←Fin.prod_univ_def]
    exact Finset.prod_le_prod (fun i _ => hn _ _ (Ts i)) (fun i _ => (hrs i).trans (by linarith [hC i]))
  have hD : 0+D+0≤∑i : Fin n,(K i+1) := by
    simp only [L,List.map_map] at hdepth
    rw [←Fin.sum_univ_def] at hdepth
    change D = ∑i : Fin n, Ds i at hdepth
    have hh := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin n))) => hds i)
    omega
  obtain ⟨R,hRw,hRrho,hRf⟩ := statopia_math_node_3810702606_e7da5aa6 d (0+D+0) W hd hW pf Tf hif hof hfwidth
  refine ⟨0+D+0,R,?_,hRw,hD,hRrho.trans hnrho⟩
  intro x hx
  exact (hRf x).trans (hffun x hx)
  /- @proof-region region.target-node.session.546d0130bff88245 end -/

end

end Statlib.Imported

