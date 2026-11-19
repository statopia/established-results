import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1078507908_d411473e_908e3e83
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1402946170_340c3b87_60c09978
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2157481281_dc710255_cd29cfe7
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2310142917_fcc1ff7e_a58a0238
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2571417643_6a4c8d30_3e22f427
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3458149039_64512f7d_3e0d125c
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_583422437_f34926f8_b5431653
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_59596733_ab22c3f9_fa07202d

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
theorem statopia_math_node_2453863403_4f35538b : ∀ d : ℕ,2≤d→∃ B : ℝ,2≤B ∧
    ∀ s : ℝ,(d:ℝ)/2+1<s→∀ κ : ℝ,0<κ→κ<zetaExp d s→
    ∃ C G : ℝ,0<C ∧ 1≤G ∧
    ∀ (J M : ℕ),1≤J→1≤M→∀ f,LNN.holderClass d s 1 f→
    (∃ D : ℕ,∃ N : LNN.FNNRep d D,N.width≤W0 d ∧ N.rho≤G ∧
      LNN.supNormOn (LNN.cube d) (fun x=>N.toFun x-interp0 d (2^J) f x)≤C*Real.rpow 2 (-(2*(M:ℝ))) ∧
      (D:ℝ)≤B*((2:ℝ)^J)^d+B*((J:ℝ)+1)^d*((M:ℝ)+1)) ∧
    ∀ L : ℕ,B*((2:ℝ)^J)^d+B*((J:ℝ)+1)^d*((M:ℝ)+1)≤(L:ℝ)→
      ∃ N : LNN.FNNRep d L,N.width≤W0 d ∧ N.rho≤G ∧
      LNN.supNormOn (LNN.cube d) (fun x=>N.toFun x-interp0 d (2^J) f x)≤C*Real.rpow 2 (-(2*(M:ℝ))) := by
  /- @proof-region region.target-node.session.f487cf6c9c564d0e begin -/
  classical
  classical
  intro d hd
  obtain ⟨CD,gd,hCD,hgd,hdet⟩ := statopia_math_node_2310142917_fcc1ff7e d hd
  refine ⟨CD+1,by linarith,?_⟩
  intro s hs κ hκ hκζ
  obtain ⟨CE,hCE,hbud⟩ := statopia_math_node_583422437_f34926f8 d hd s hs κ hκ hκζ
  let C := CD*((2:ℝ)^d+CE)
  let G := Real.exp (2*gd*(1+CE))
  have hCDpos : 0<CD := by linarith
  have hgd0 : 0≤gd := by linarith
  have hC : 0<C := mul_pos hCDpos (by positivity)
  have hG : 1≤G := Real.one_le_exp (by positivity)
  refine ⟨C,G,hC,hG,?_⟩
  intro J M hJ hM f hf
  let V := Fin d→Option (Fin J)
  let A : V→Finset (Fin d) := fun v=>Finset.univ.filter (fun k=>v k≠none)
  let lev : V→Fin d→ℕ := fun v k=>(v k).elim 0 Fin.val
  let c : V→ℝ := fun v=>cLambda d (A v) (lev v) κ
  let E : V→ℝ := fun v=>dEnvelope d (A v) (lev v) f
  let t : V→ℝ := fun v=>∏k∈A v,(2:ℝ)^(lev v k)
  let U : V→(Fin d→ℝ)→ℝ := fun v=>ULambda d (A v) (lev v) f
  let ε : ℝ := Real.rpow 2 (-(2*(M:ℝ)))
  obtain ⟨hpos,hcs,hes⟩ := hbud J hJ f hf
  have hf' := statopia_math_node_59596733_ab22c3f9 d s 1 f hf
  have hcard : (Fintype.card V:ℝ)=((J:ℝ)+1)^d := by
    change (Fintype.card (Fin d→Option (Fin J)):ℝ)=_
    simp [Fintype.card_fun,Fintype.card_option,Nat.cast_add,Nat.cast_pow]
  have hts : ∑v : V,t v=((2:ℝ)^J)^d := by
    change (∑v : Fin d→Option (Fin J),∏k∈Finset.univ.filter (fun k=>v k≠none),
      (2:ℝ)^((v k).elim 0 Fin.val))=_
    simp_rw [statopia_math_node_3458149039_64512f7d]
    exact statopia_math_node_2157481281_dc710255 d J
  have hW : d+2≤W0 d := by
    unfold W0
    have hp : 1≤2^d := Nat.one_le_pow d 2 (by omega)
    nlinarith
  have hparts : ∀v : V,∃ K : ℕ,∃ P : LNN.FNNRep d K,
      P.width≤W0 d-(d+2) ∧ (K:ℝ)≤CD*(1+(M:ℝ)+t v) ∧ P.rho≤gd ∧
      ∀x∈LNN.cube d,|P.toFun x-U v x/c v|≤CD*(E v/c v)*ε := by
    intro v
    obtain ⟨D,P,hw,hD,hr,he⟩ := hdet s hs (A v) (lev v) f hf' κ hκ hκζ M hM
    refine ⟨D,P,hw,hD,hr,?_⟩
    intro x hx
    have hexp : (2:ℝ)^(-(2*(M:ℤ)))=ε := by
      dsimp [ε]
      rw [←Real.rpow_intCast]
      norm_cast
    simpa only [U,c,E,hexp] using he x ((statopia_math_node_1078507908_d411473e d) ▸ hx)
  obtain ⟨K,hK,hbuild⟩ := statopia_math_node_1402946170_340c3b87 d (by omega) V (W0 d) M hW
    CD gd (1+CE) ((2:ℝ)^d+CE) (((2:ℝ)^J)^d) ε hCD hgd0 (Real.rpow_nonneg (by norm_num) _)
    c E t U (fun v=>(hpos (A v) (lev v)).1) (fun v=>(hpos (A v) (lev v)).2)
    (fun v=>by dsimp [t];positivity) hcs hes hts.le hparts
  have hK' : ((∑v : V,(K v+1):ℕ):ℝ)≤
      (CD+1)*((2:ℝ)^J)^d+(CD+1)*((J:ℝ)+1)^d*((M:ℝ)+1) := by
    rw [hcard] at hK
    nlinarith [hK]
  have herror (L : ℕ) (N : LNN.FNNRep d L)
      (he : ∀x∈LNN.cube d,|N.toFun x-∑v : V,U v x|≤CD*((2:ℝ)^d+CE)*ε) :
      LNN.supNormOn (LNN.cube d) (fun x=>N.toFun x-interp0 d (2^J) f x)≤C*ε := by
    apply csSup_le
    · exact ⟨|(N.toFun (0:Fin d→ℝ)-interp0 d (2^J) f 0)|,0,by simp [LNN.cube,Set.mem_pi,Pi.le_def],rfl⟩
    · rintro r ⟨x,hx,rfl⟩
      change |N.toFun x-interp0 d (2^J) f x|≤C*ε
      rw [statopia_math_node_2571417643_6a4c8d30 d J (by omega) hJ f x ((statopia_math_node_1078507908_d411473e d) ▸ hx)]
      exact he x hx
  constructor
  · obtain ⟨N,hw,hr,he⟩ := hbuild (∑v : V,(K v+1)) le_rfl
    exact ⟨_,N,hw,hr,herror _ N he,hK'⟩
  · intro L hL
    have hn : ∑v : V,(K v+1)≤L := by exact_mod_cast hK'.trans hL
    obtain ⟨N,hw,hr,he⟩ := hbuild L hn
    exact ⟨N,hw,hr,herror _ N he⟩
  /- @proof-region region.target-node.session.f487cf6c9c564d0e end -/

end

end Statlib.Imported

