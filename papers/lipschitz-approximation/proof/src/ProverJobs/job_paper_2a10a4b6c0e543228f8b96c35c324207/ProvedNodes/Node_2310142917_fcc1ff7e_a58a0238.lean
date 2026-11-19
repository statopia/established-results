import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2429087084_4aabdad2_332f4dc2
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2449423840_fef605f8_ada158dd
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_32238878_1101724b_1fc15403
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3377776551_72f637f8_2546ee54
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3825998749_6a119e2a_b3ce5b7e
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_4289418394_6e73732f_c7fc84c5

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207






open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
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
theorem statopia_math_node_2310142917_fcc1ff7e : ∀ (d : ℕ) (hd : 2≤d),
    ∃ Cd gd : ℝ,1≤Cd ∧ 1≤gd ∧
      ∀ (s : ℝ) (hs : (d:ℝ)/2+1<s),
      ∀ (A : Finset (Fin d)) (lev : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ),
        (ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) f (unitCube d) ∧
          (∀ w : Fin d → ℕ,(∑ j : Fin d,w j)≤smoothOrder s →
            ∀ x∈unitCube d,|mixedPartial d w f x|≤1) ∧
          (∀ w : Fin d → ℕ,(∑ j : Fin d,w j)=smoothOrder s →
            ∀ x∈unitCube d,∀ y∈unitCube d,x≠y →
              |mixedPartial d w f x-mixedPartial d w f y|≤
                (1:ℝ)*Real.rpow (euclidNorm (x-y)) (s-(smoothOrder s:ℝ)))) →
        ∀ (kappa : ℝ),0<kappa → kappa<zetaExp d s → ∀ (M : ℕ),1≤M →
          ∃ (D : ℕ) (N : FNNRep d D),
            N.width≤W0 d-(d+2) ∧
            (D:ℝ)≤Cd*(1+(M:ℝ)+∏ k∈A,(2:ℝ)^(lev k)) ∧
            N.rho≤gd ∧
            ∀ x : Fin d → ℝ,x∈unitCube d →
              |N.toFun x-ULambda d A lev f x/cLambda d A lev kappa|≤
                Cd*(dEnvelope d A lev f/cLambda d A lev kappa)*(2:ℝ)^(-(2*(M:ℤ))) := by
  /- @proof-region region.target-node.session.175b2110ec6398bf begin -/
  have zero_scanner_narrow_width : ∀ (d : ℕ) (hd : 2 ≤ d),
    10*d*2^d+2^d+3*d+2+(d+2) ≤ 12*d*2^d := statopia_math_node_3377776551_72f637f8.2.2.2.1
  classical
  classical
  intro d hd
  classical
  obtain ⟨CD,CE,GG,hCD,hCE,hGG,hPer⟩ := statopia_math_node_2429087084_4aabdad2 d hd
  obtain ⟨beta,hbeta,hBuild⟩ := statopia_math_node_2449423840_fef605f8 d (by omega)
  let B := 10*d*2^d+d
  let NN : ℝ := (2:ℝ)^d
  let Cd := NN*(beta*(1+CD)+1+CE)
  let gd := (1+2*(beta*GG))^(2^d)
  have hN1 : 1≤NN := one_le_pow₀ (by norm_num)
  have hbeta0 : 0≤beta := le_trans zero_le_one hbeta
  have hCD0 : 0≤CD := le_trans zero_le_one hCD
  have hCE0 : 0≤CE := le_trans zero_le_one hCE
  have hGG0 : 0≤GG := le_trans zero_le_one hGG
  have hCd1 : 1≤Cd := by
    apply le_trans _ (mul_le_mul hN1 (show (1:ℝ)≤beta*(1+CD)+1+CE by nlinarith)
      (by norm_num : (0:ℝ)≤1) (by positivity))
    norm_num
  have hBase : 1≤1+2*(beta*GG) := by nlinarith [mul_nonneg hbeta0 hGG0]
  have hgd1 : 1≤gd := one_le_pow₀ hBase
  have hDepthCoef : NN*(beta*(1+CD)+1)≤Cd :=
    mul_le_mul_of_nonneg_left (by linarith) (le_trans zero_le_one hN1)
  have hErrorCoef : NN*CE≤Cd :=
    mul_le_mul_of_nonneg_left (by nlinarith) (le_trans zero_le_one hN1)
  have hNarrow : B+2^d+2*d+2+(d+2)≤W0 d := by
    have hh := zero_scanner_narrow_width d hd
    convert hh using 1 <;> dsimp only [B,W0] <;> ring
  refine ⟨Cd,gd,hCd1,hgd1,?_⟩
  intro s hs A lev f hf kappa hk hkz M hM
  obtain ⟨hcpos,hEnn,hEcap,hMulti,hSingle⟩ :=
    statopia_math_node_32238878_1101724b d hd s hs f hf kappa hk hkz A lev
  let E := dEnvelope d A lev f/cLambda d A lev kappa
  let L : ℝ := 1+(M:ℝ)+∏ k∈A,(2:ℝ)^lev k
  have hL1 : 1≤L := by
    have hp : (0:ℝ)≤∏ k∈A,(2:ℝ)^lev k := Finset.prod_nonneg (fun _ _ => by positivity)
    dsimp only [L]
    have hm : (0:ℝ)≤(M:ℝ) := Nat.cast_nonneg _
    linarith
  have hCd0 : 0≤Cd := le_trans zero_le_one hCd1
  have heps : 0≤(2:ℝ)^(-(2*(M:ℤ))) := zpow_nonneg (by norm_num) _
  by_cases hE : 0<E
  · let ι : Type := {k : Fin d // k∉A} → Fin 2
    have each := hPer s hs A lev f hf kappa hk hkz M hM hE
    choose N hin hout hNd hNw hNrho hNerr using each
    obtain ⟨D,F,hFw,hFd,hFrho,hFfun⟩ := hBuild ι B GG hGG0 N hin hout hNw hNrho
    have hcard0 : Fintype.card {k : Fin d // k∉A}≤d := by
      simpa using Fintype.card_subtype_le (fun k : Fin d => k∉A)
    have hcard : Fintype.card ι≤2^d := by
      dsimp only [ι]
      rw [Fintype.card_fun,Fintype.card_fin]
      exact Nat.pow_le_pow_right (by norm_num : 1≤(2:ℕ)) hcard0
    have hcardR : (Fintype.card ι:ℝ)≤NN := by
      dsimp only [NN]
      exact_mod_cast hcard
    refine ⟨D,F,Nat.le_sub_of_add_le (le_trans (Nat.add_le_add_right hFw (d+2)) hNarrow),?_,?_,?_⟩
    · have hEach : ∀ i : ι,beta*(1+((N i).depth:ℝ))+1≤beta*(1+CD*L)+1 := by
        intro i
        simpa only [L,add_comm] using add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left (hNd i) 1) hbeta0) 1
      calc
        (D:ℝ)≤∑ i : ι,(beta*(1+((N i).depth:ℝ))+1) := hFd
        _ ≤ ∑ _i : ι,(beta*(1+CD*L)+1) := Finset.sum_le_sum (fun i _ => hEach i)
        _ = (Fintype.card ι:ℝ)*(beta*(1+CD*L)+1) := by simp; ring
        _ ≤ NN*(beta*(1+CD*L)+1) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ ≤ NN*((beta*(1+CD)+1)*L) := by
          apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one hN1)
          have hh := mul_le_mul_of_nonneg_left hL1 (show 0≤beta+1 by linarith)
          nlinarith
        _ = (NN*(beta*(1+CD)+1))*L := by ring
        _ ≤ Cd*L := mul_le_mul_of_nonneg_right hDepthCoef (le_trans zero_le_one hL1)
    · rw [max_eq_right hGG] at hFrho
      exact hFrho.trans (pow_le_pow_right₀ hBase hcard)
    · intro x hx
      have hDecomp := statopia_math_node_3825998749_6a119e2a d hd A lev f (cLambda d A lev kappa) x hx
      dsimp only at hDecomp
      rw [hFfun x hx,hDecomp,← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ i : ι,|(N i).eval (fun j => x (Fin.cast (hin i) j)) (Fin.cast (hout i).symm 0)-
          ((∑ a : ((k : Fin d) → Fin (2^levEff d A lev k)),
            (mixedCenterDiff d A lev f (epsVal (fun k => if h:k∈A then 0 else i ⟨k,h⟩)) (fun k => (a k).val)/
              cLambda d A lev kappa)*∏ k : Fin d,if k∈A then
                max (1-|(2:ℝ)^(lev k+1)*x k-((2:ℝ)*((a k).val:ℝ)+1)|) 0 else 1)*
            ∏ k : Fin d,if k∈A then 1 else rhoEndpoint (if h:k∈A then 0 else i ⟨k,h⟩) (x k))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι,CE*E*(2:ℝ)^(-(2*(M:ℤ))) := Finset.sum_le_sum (fun i _ => hNerr i x hx)
        _ = ((Fintype.card ι:ℝ)*CE)*E*(2:ℝ)^(-(2*(M:ℤ))) := by simp;ring
        _ ≤ (NN*CE)*E*(2:ℝ)^(-(2*(M:ℤ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcardR hCE0) hE.le) heps
        _ ≤ Cd*E*(2:ℝ)^(-(2*(M:ℤ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hErrorCoef hE.le) heps
  · have hEz : E=0 := le_antisymm (not_lt.mp hE) hEnn
    obtain ⟨D,F,hFw,hFd,hFrho,hFfun⟩ := hBuild (Fin 0) B GG hGG0
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    refine ⟨D,F,Nat.le_sub_of_add_le (le_trans (Nat.add_le_add_right hFw (d+2)) hNarrow),?_,?_,?_⟩
    · have hD0 : (D:ℝ)≤0 := by simpa using hFd
      exact hD0.trans (mul_nonneg hCd0 (le_trans zero_le_one hL1))
    · have hF1 : F.rho≤1 := by simpa using hFrho
      exact hF1.trans hgd1
    · intro x hx
      have hF0 : F.toFun x=0 := by simpa using hFfun x hx
      have hEnv0 : dEnvelope d A lev f=0 := by
        have hh := (div_eq_zero_iff).mp hEz
        exact hh.resolve_right hcpos.ne'
      have hU0 : ULambda d A lev f x=0 := by
        have hh := statopia_math_node_4289418394_6e73732f d A lev f x hx
        rw [hEnv0] at hh
        exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
      rw [hF0,hU0,zero_div,sub_zero,abs_zero]
      exact mul_nonneg (mul_nonneg hCd0 hEnn) heps
  /- @proof-region region.target-node.session.175b2110ec6398bf end -/

end

end Statlib.Imported

