import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.ScanProduct
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.Factorization
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3239156933_e576e76a_fc7a00aa
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_1549661607_58b3b237_ac612b35
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2876086105_aa060100_2ef160ef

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
theorem inter_one_one_dim_fixed_depth : ∀ (s : ℝ) (hs : 3/2<s) (J : ℕ) (hJ : 1≤J)
    (f : (Fin 1→ℝ)→ℝ) (hf : f∈HolderClass 1 s 1) (L : ℕ)
    (hL : (16:ℝ)*(2:ℝ)^J≤(L:ℝ)),
    ∃Phi : (Fin 1→ℝ)→ℝ,
      Phi∈Statlib.Imported.SSNN 1 (Wd 1) L (Gds 1 s) ∧
      sSup {t : ℝ | ∃x∈unitCube 1,t=|Phi x-TKr 1 (2^J) f x|}≤
        32*((2:ℝ)^J)⁻¹*(2:ℝ)^(-(L:ℝ)) := by
  /- @proof-region region.native.InterOne.FixedDepth begin -/
  classical
  have actual_first_increment_sqrt : ∀ (s : ℝ) (hs : 3/2<s)
    (f : (Fin 1→ℝ)→ℝ) (hf : f∈HolderClass 1 s 1) (J : ℕ) (hJ : 1≤J),
    ∀k∈Finset.range (2^J),
      |partialDeriv f (fun _ : Fin 1=>1) (fun _ : Fin 1=>(k:ℝ)*(1/((2^J:ℕ):ℝ)))-
        partialDeriv f (fun _ : Fin 1=>1) (fun _ : Fin 1=>((k+1:ℕ):ℝ)*(1/((2^J:ℕ):ℝ)))|≤
          Real.sqrt (1/((2^J:ℕ):ℝ)) := by
    intro s hs f hf J hJ
    obtain ⟨_,_,_,_,hDelta,_,_,_⟩ := statopia_math_node_3239156933_e576e76a s hs f hf J hJ
    intro k hk
    apply (hDelta k hk).trans
    have hh : (0:ℝ)<1/((2^J:ℕ):ℝ) := by positivity
    have hh1 : (1:ℝ)/((2^J:ℕ):ℝ)≤1 := by
      apply div_le_one_of_le₀ _ (by positivity)
      exact_mod_cast (Nat.one_le_pow _ _ (by norm_num))
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (le_min (by linarith) (by norm_num))
  intro s hs J hJ f hf L hL
  classical
  let K := Statlib.Imported.OneDimIntermediateManual.Kj J
  let M := L/2+1
  have hK : 2≤K := by
    show 2≤2^J
    calc 2=2^1 := by norm_num
         _ ≤2^J := Nat.pow_le_pow_right (by norm_num) hJ
  have hLn : 16*K≤L := by dsimp only [K,Statlib.Imported.OneDimIntermediateManual.Kj];exact_mod_cast hL
  have hM : 1≤M := by dsimp only [M];omega
  have hML : 2*M≥L := by dsimp only [M];omega
  have hDL : 2*K+M+8≤L := by dsimp only [M];omega
  let a : ℕ→ℝ := fun k=>
    partialDeriv f (fun _ : Fin 1=>1) (fun _ : Fin 1=>(k:ℝ)*(Statlib.Imported.OneDimIntermediateManual.hj J))-
      partialDeriv f (fun _ : Fin 1=>1) (fun _ : Fin 1=>((k+1:ℕ):ℝ)*(Statlib.Imported.OneDimIntermediateManual.hj J))
  have hfact := inter_one_actual_first_component_factorization s hs f hf J hJ
  dsimp only at hfact
  have hEnergy : (∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),(a k)^2)≤1 := by
    simpa [a,Statlib.Imported.OneDimIntermediateManual.Kj,Statlib.Imported.OneDimIntermediateManual.hj,one_div,sq_abs] using hfact.1
  have habs : ∀k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),|a k|≤Real.sqrt (Statlib.Imported.OneDimIntermediateManual.hj J) := by
    simpa [a,Statlib.Imported.OneDimIntermediateManual.Kj,Statlib.Imported.OneDimIntermediateManual.hj,one_div] using actual_first_increment_sqrt s hs f hf J hJ
  obtain ⟨T,hin,hout,hTpos,hTd,hTw,hTr,hTerr⟩ := inter_one_one_dim_scan_product J M hM a hEnergy habs
  let g : (Fin 1→ℝ)→ℝ := fun x=>T.eval (fun _=>x 0) (Fin.cast hout.symm 0)
  have hclass : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.InSSNNClass
      1 T.depth 90 (24*Real.exp (7/4)) g := by
    refine ⟨T,rfl,hin,hout,fun j hindex=>(hTw j hindex).trans (by norm_num),hTr,?_⟩
    intro x
    dsimp only [g]
    congr 1
    funext j
    have hindex : Fin.cast hin j=0 := Subsingleton.elim _ _
    simp only [hindex]
  obtain ⟨N,hNg,hNr⟩ := statopia_math_node_2876086105_aa060100 1 T.depth 90 (24*Real.exp (7/4)) g hclass
  have hTle : T.depth≤L := hTd.trans hDL
  obtain ⟨F,hFfun,hFr⟩ := statopia_math_node_1549661607_58b3b237 1 90 T.depth L N
    (by norm_num) (by norm_num) hTpos hTle
  have hG : F.rho 1≤Gds 1 s := by simpa [Gds] using hFr.trans hNr
  refine ⟨Statlib.Imported.netFun F,?_,?_⟩
  · exact ⟨F,rfl,by simpa [Wd] using hG⟩
  · have hh : 0≤Statlib.Imported.OneDimIntermediateManual.hj J := by unfold Statlib.Imported.OneDimIntermediateManual.hj Statlib.Imported.OneDimIntermediateManual.Kj;positivity
    have hP : (2:ℝ)^(-(2*(M:ℤ)))≤(2:ℝ)^(-(L:ℝ)) := by
      have he := Real.rpow_intCast (2:ℝ) (-(L:ℤ))
      push_cast at he
      rw [he]
      apply zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2)
      have hMM : (L:ℤ)≤2*(M:ℤ) := by exact_mod_cast hML
      omega
    have herr : ∀x∈unitCube 1,|Statlib.Imported.netFun F x-TKr 1 (2^J) f x|≤
        32*((2:ℝ)^J)⁻¹*(2:ℝ)^(-(L:ℝ)) := by
      intro x hx
      have hX : x 0∈Set.Icc (0:ℝ) 1 := ⟨hx.1 0,hx.2 0⟩
      have hxEq : x=(fun _ : Fin 1=>x 0) := by funext i;rw [Subsingleton.elim i 0]
      have htar := hfact.2 (x 0) hX
      have he := hTerr (x 0) hX
      have htarget : TKr 1 (Statlib.Imported.OneDimIntermediateManual.Kj J) f (fun _ : Fin 1=>x 0)=
          ((∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k (x 0))-
            (∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),Statlib.Imported.OneDimIntermediateManual.relu (-a k)*vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k (x 0)))*
              (1-(∑k∈Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj J),vTent (Statlib.Imported.OneDimIntermediateManual.hj J) k (x 0))/(Statlib.Imported.OneDimIntermediateManual.hj J)) := by
        simpa [a,Statlib.Imported.OneDimIntermediateManual.Kj,Statlib.Imported.OneDimIntermediateManual.hj,one_div,Statlib.Imported.relu,Statlib.Imported.OneDimIntermediateManual.relu] using htar
      rw [←htarget] at he
      have hNfun : Statlib.Imported.netFun F x=T.eval (fun _=>x 0) (Fin.cast hout.symm 0) := by
        rw [hFfun x hx,hNg]
      rw [hNfun,hxEq]
      calc
        _ ≤10*Statlib.Imported.OneDimIntermediateManual.hj J*(2:ℝ)^(-(2*(M:ℤ))) := he
        _ ≤32*Statlib.Imported.OneDimIntermediateManual.hj J*(2:ℝ)^(-(2*(M:ℤ))) := by gcongr;norm_num
        _ ≤32*Statlib.Imported.OneDimIntermediateManual.hj J*(2:ℝ)^(-(L:ℝ)) := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = _ := by simp [Statlib.Imported.OneDimIntermediateManual.hj,Statlib.Imported.OneDimIntermediateManual.Kj]
    apply csSup_le
    · refine ⟨|Statlib.Imported.netFun F 0-TKr 1 (2^J) f 0|,0,?_,rfl⟩
      constructor <;> intro i <;> norm_num
    · rintro t ⟨x,hx,rfl⟩
      exact herr x hx
  /- @proof-region region.native.InterOne.FixedDepth end -/
end
end Statlib.Imported

