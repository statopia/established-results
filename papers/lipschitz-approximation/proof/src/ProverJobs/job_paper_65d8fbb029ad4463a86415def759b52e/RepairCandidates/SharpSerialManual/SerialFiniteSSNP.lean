import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.OneUpdate
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.FixedListComposition
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.FixedCompose
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.SerialFold
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.SerialEndcaps_zero_serial_init
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.SerialEndcaps_zero_serial_readout

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
namespace Statlib.Imported.SharpSerialManual
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SharpSerialManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SharpSerialManual))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem sharp_serial_finite_ssnp (d n : ℕ) (hd : 1≤d) (hn : 0<n)
    (Ws K : Fin n→ℕ) (hdW : ∀i,d≤Ws i) (hK : ∀i,1≤K i)
    (P : (i : Fin n)→ReLUNet (Ws i) (K i)) (c : Fin n→ℝ) (Γ : ℝ)
    (hc : ∀i,0≤c i) (hΓ : 0<Γ) (hrho : ∀i,(P i).rho d≤Γ)
    (hbound : ∀i,∀x∈unitCube d,|netFun (P i) x|≤(4:ℝ)^d) (c0 : ℝ) :
    ∃(D : ℕ)(p : ℕ→ℕ)(T : SSNP.Representation D p)(hi : p 0=d)(ho : p (D+1)=1),
      SSNP.width D p≤(Finset.univ.sup Ws)+d+1 ∧ D≤∑i : Fin n,(K i+1) ∧
      SSNP.rho T≤∏i : Fin n,(1+c i*Γ) ∧
      ∀x∈unitCube d,SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm 0)=
        c0+∑i : Fin n,c i*netFun (P i) x := by
  let ssnpFixedEval {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
      {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) : Fin n→ℝ :=
    fun i=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)
  classical
  classical
  let W := (Finset.univ : Finset (Fin n)).sup Ws+d+1
  have hWM : d+1≤W := by dsimp [W]; omega
  have hW : 1≤W := by omega
  choose Ds ps Ts his hos hds hws hrs hvs using (fun i => sharp_local_update d (Ws i) (K i) hd (hdW i) (hK i) (P i) (c i) Γ (hc i) hΓ (hrho i))
  let B : Fin n→ℝ := fun i=>c i*(4:ℝ)^d
  have hB : ∀i,0≤B i := fun i=>mul_nonneg (hc i) (by positivity)
  have hb : ∀i x,x∈unitCube d→|(fun x : Fin d→ℝ=>c i*netFun (P i) x) x|≤B i := by
    intro i x hx
    rw [abs_mul,abs_of_nonneg (hc i)]
    exact mul_le_mul_of_nonneg_left (hbound i x hx) (hc i)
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
      have hpi : Ws i ≤ (Finset.univ : Finset (Fin n)).sup Ws := by
        simpa only using (Finset.le_sup (f := fun i : Fin n => Ws i) (Finset.mem_univ i))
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
    have hL : L≠[] := by
      intro he
      have hh := congrArg List.length he
      simp only [L,IL,List.length_map,List.length_finRange,List.length_nil] at hh
      omega
    exact sharp_zero_fixed_list_compose (d+1) W L hL hlend hlwidth
  obtain ⟨D,p,T,hi,ho,hdepth,hwidth,hnorm,hval⟩ := hlist
  have hfold : ∀x∈unitCube d,
      ssnpFixedEval T hi ho (@Fin.cons d (fun _ => ℝ) S x)=
        @Fin.cons d (fun _ => ℝ) (S+∑i : Fin n,(fun x : Fin d→ℝ=>c i*netFun (P i) x) x) x := by
    intro x hx
    funext i
    rw [hval]
    dsimp only [L]
    rw [List.foldl_map]
    simp_rw [hstep]
    have hU : ∀j v,(∀k,0≤v k)  →  0≤v 0+(fun x : Fin d→ℝ=>c j*netFun (P j) x) (fun k => v k.succ)  → 
        U j v=@Fin.cons d (fun _ => ℝ) (v 0+(fun x : Fin d→ℝ=>c j*netFun (P j) x) (fun k => v k.succ)) (fun k => v k.succ) := by
      intro j v hv hs
      funext q
      exact hvs j v hv hs q
    have hS : (IL.map B).sum≤S := by
      rw [←Fin.sum_univ_def]
    have hf := sharp_zero_serial_fold IL (fun j x => (fun x : Fin d→ℝ=>c j*netFun (P j) x) x) B hB hb U hU x hx S hS
    rw [hf]
    rw [←Fin.sum_univ_def]
  obtain ⟨pi,Ti,hii,hoi,hwi,hni,hvi⟩ := sharp_zero_serial_init d S
  obtain ⟨pr,Tr,hir,hor,hwr,hnr,hvr⟩ := sharp_zero_serial_readout d (c0-S)
  obtain ⟨pa,Ta,hia,hoa,hwa,hna,hva⟩ :=
    sharp_ssnp_fixed_compose d (d+1) (d+1) 0 D W W pi p Ti T hii hoi hi ho (hwi.trans hWM) hwidth
  obtain ⟨pf,Tf,hif,hof,hwf,hnf,hvf⟩ :=
    sharp_ssnp_fixed_compose d (d+1) 1 (0+D) 0 W W pa pr Ta Tr hia hoa hir hor
      (by simpa only [max_self] using hwa) (hwr.trans hWM)
  change ∀x, ssnpFixedEval Ta hia hoa x = ssnpFixedEval T hi ho (ssnpFixedEval Ti hii hoi x) at hva
  change ∀x, ssnpFixedEval Tf hif hof x = ssnpFixedEval Tr hir hor (ssnpFixedEval Ta hia hoa x) at hvf
  have hfwidth : SSNP.width (0+D+0) pf≤W := by simpa only [max_self] using hwf
  have hffun : ∀x∈unitCube d,ssnpFixedEval Tf hif hof x 0=c0+∑i : Fin n,(fun x : Fin d→ℝ=>c i*netFun (P i) x) x := by
    intro x hx
    rw [hvf,hva]
    have hinit : ssnpFixedEval Ti hii hoi x=@Fin.cons d (fun _ => ℝ) S x := hvi x
    rw [hinit,hfold x hx]
    have hh := hvr (@Fin.cons d (fun _ => ℝ) (S+∑i : Fin n,(fun x : Fin d→ℝ=>c i*netFun (P i) x) x) x)
    change ssnpFixedEval Tr hir hor _ 0=_ at hh
    rw [hh]
    simp only [Fin.cons_zero]
    ring
  have hnrho : SSNP.rho Tf≤∏i : Fin n,(1+c i*Γ) := by
    have ha : SSNP.rho Ta≤SSNP.rho T :=
      hna.trans ((mul_le_mul_of_nonneg_left hni (hn _ _ T)).trans_eq (mul_one _))
    have hf : SSNP.rho Tf≤SSNP.rho Ta :=
      hnf.trans ((mul_le_mul_of_nonneg_right hnr (hn _ _ Ta)).trans_eq (one_mul _))
    apply (hf.trans ha).trans
    apply hnorm.trans
    simp only [L,List.map_map]
    rw [←Fin.prod_univ_def]
    exact Finset.prod_le_prod (fun i _ => hn _ _ (Ts i)) (fun i _ => hrs i)
  have hD : 0+D+0≤∑i : Fin n,(K i+1) := by
    simp only [L,List.map_map] at hdepth
    rw [←Fin.sum_univ_def] at hdepth
    change D = ∑i : Fin n, Ds i at hdepth
    have hh := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin n))) => hds i)
    omega
  exact ⟨0+D+0,pf,Tf,hif,hof,hfwidth,hD,hnrho,hffun⟩

#print axioms sharp_serial_finite_ssnp
end
end Statlib.Imported.SharpSerialManual

