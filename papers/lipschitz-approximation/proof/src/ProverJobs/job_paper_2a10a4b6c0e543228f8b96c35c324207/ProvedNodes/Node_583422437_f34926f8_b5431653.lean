import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1036533028_151a05f8_f038ab58
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2103601645_98d54ee1_fa1968c9
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_32238878_1101724b_1fc15403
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
theorem statopia_math_node_583422437_f34926f8 : ∀ (d : ℕ) (hd : 2≤d) (s : ℝ) (hs : (d:ℝ)/2+1<s)
    (κ : ℝ) (hκ : 0<κ) (hκζ : κ<zetaExp d s),
    ∃ C : ℝ,0<C ∧ ∀ J : ℕ,1≤J → ∀ f,LNN.holderClass d s 1 f →
      (∀ A lev,0<cLambda d A lev κ ∧ 0≤dEnvelope d A lev f) ∧
      (∑v : Fin d→Option (Fin J),cLambda d (Finset.univ.filter (fun k=>v k≠none))
        (fun k=>(v k).elim 0 Fin.val) κ)≤1+C ∧
      (∑v : Fin d→Option (Fin J),dEnvelope d (Finset.univ.filter (fun k=>v k≠none))
        (fun k=>(v k).elim 0 Fin.val) f)≤(2:ℝ)^d+C := by
  /- @proof-region region.target-node.session.9121209d2df57c95 begin -/
  classical
  intro d hd s hs κ hκ hκζ
  classical
  obtain ⟨C,hC,h⟩ := statopia_math_node_2103601645_98d54ee1 d hd s hs κ hκ hκζ
  refine ⟨C,hC,?_⟩
  intro J hJ f hf
  have hf' := statopia_math_node_59596733_ab22c3f9 d s 1 f hf
  obtain ⟨_,he,hc,_,_⟩ := h J hJ f hf'
  have hpos (A : Finset (Fin d)) (lev : Fin d→ℕ) :
      0<cLambda d A lev κ ∧ 0≤dEnvelope d A lev f := by
    obtain ⟨hp,hn,_⟩ := statopia_math_node_32238878_1101724b d hd s hs f hf' κ hκ hκζ A lev
    exact ⟨hp,by simpa only [div_mul_cancel₀ _ hp.ne'] using mul_nonneg hn hp.le⟩
  refine ⟨hpos,?_,?_⟩
  · have hh := statopia_math_node_1036533028_151a05f8 d J (fun A lev=>cLambda d A lev κ)
      (fun A lev _ _=>(hpos A lev).1.le) hc.1
    simp only [cLambda,Finset.prod_empty] at hh
    simp only [cLambda] at hc
    exact hh.trans (by linarith only [hc.2])
  · have hh := statopia_math_node_1036533028_151a05f8 d J (fun A lev=>dEnvelope d A lev f)
      (fun A lev _ _=>(hpos A lev).2) he.1
    have hempty : dEnvelope d ∅ (fun _=>0) f≤(2:ℝ)^d := by
      have hh := (statopia_math_node_32238878_1101724b d hd s hs f hf' κ hκ hκζ ∅ (fun _=>0)).2.2.1
      simpa only [cLambda,Finset.prod_empty,div_one] using hh
    exact hh.trans (by linarith [he.2])
  /- @proof-region region.target-node.session.9121209d2df57c95 end -/

end

end Statlib.Imported

