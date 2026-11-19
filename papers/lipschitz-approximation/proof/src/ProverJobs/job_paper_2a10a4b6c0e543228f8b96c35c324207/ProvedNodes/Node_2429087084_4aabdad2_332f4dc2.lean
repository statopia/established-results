import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_130106188_bd1160f4_cc2036fa
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1302441326_b6bb662b_b1a141d8
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2516691340_02ac58a5_72d21c57
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_32238878_1101724b_1fc15403
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3377776551_72f637f8_2546ee54
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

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
theorem statopia_math_node_2429087084_4aabdad2 : ∀ (d : ℕ) (hd : 2≤d),
    ∃ CD CE GG : ℝ,1≤CD ∧ 1≤CE ∧ 1≤GG ∧
      ∀ (s : ℝ) (hs : (d:ℝ)/2+1<s) (A : Finset (Fin d)) (lev : Fin d → ℕ)
        (f : (Fin d → ℝ) → ℝ)
        (hf : ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) f (unitCube d) ∧
          (∀ w : Fin d → ℕ,(∑ j : Fin d,w j)≤smoothOrder s →
            ∀ x∈unitCube d,|mixedPartial d w f x|≤1) ∧
          (∀ w : Fin d → ℕ,(∑ j : Fin d,w j)=smoothOrder s →
            ∀ x∈unitCube d,∀ y∈unitCube d,x≠y →
              |mixedPartial d w f x-mixedPartial d w f y|≤
                (1:ℝ)*Real.rpow (euclidNorm (x-y)) (s-(smoothOrder s:ℝ))))
        (kappa : ℝ) (hk : 0<kappa) (hkz : kappa<zetaExp d s)
        (M : ℕ) (hM : 1≤M),
        let E := dEnvelope d A lev f/cLambda d A lev kappa
        let ext : ({k : Fin d // k∉A} → Fin 2) → Fin d → Fin 2 :=
          fun eps k => if h:k∈A then 0 else eps ⟨k,h⟩
        0<E → ∀ eps : {k : Fin d // k∉A} → Fin 2,
          ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=1),
            (T.depth:ℝ)≤CD*(1+(M:ℝ)+∏ k∈A,(2:ℝ)^(lev k)) ∧
            (∀ j,j≤T.depth+1 → T.dim j≤10*d*2^d+d) ∧
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤GG ∧
            ∀ x : Fin d → ℝ,x∈unitCube d →
              |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)-
                (∑ a : ((k : Fin d) → Fin (2^levEff d A lev k)),
                  (mixedCenterDiff d A lev f (epsVal (ext eps)) (fun k => (a k).val)/cLambda d A lev kappa)*
                    ∏ k : Fin d,if k∈A then
                      max (1-|(2:ℝ)^(lev k+1)*x k-((2:ℝ)*((a k).val:ℝ)+1)|) 0 else 1)*
                  ∏ k : Fin d,if k∈A then 1 else rhoEndpoint (ext eps k) (x k)|≤
                CE*E*(2:ℝ)^(-(2*(M:ℤ))) := by
  /- @proof-region region.target-node.session.20b450835da6e567 begin -/
  have zero_axis_profiles_uniform : ∀ (d : ℕ) (hd : 2≤d) (C : ℝ) (hC : 1≤C),
    ∃ cc gg : ℝ,1≤cc ∧ 1≤gg ∧
      ∀ (r : ℕ) (hrd : r≤d) (ell : Fin r → ℕ) (idx : Fin r → Fin d)
        (coef : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (E : ℝ) (hE : 0<E)
        (hc : ∀ a,|coef a|≤E)
        (hOne : r=1 → ∀ q : Fin r,E^2≤C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell q)^3)
        (hMany : 2≤r → ∀ q : Fin r,E^2≤C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell q)^2*∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)
        (M : ℕ) (hM : 1≤M),
        let F : (Fin d → ℝ) → ℝ := fun x => ∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
          coef a*∏ k : Fin r,max (1-|(2:ℝ)^(ell k+1)*x (idx k)-((2:ℝ)*((a k).val:ℝ)+1)|) 0
        ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=1),
          (T.depth:ℝ)≤cc*(1+(M:ℝ)+(∏ k : Fin r,(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k:ℝ))) ∧
          (∀ j,j≤T.depth+1 → T.dim j≤10*d*2^d) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤gg ∧
          ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
            (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)-F x|≤cc*E*(2:ℝ)^(-(2*(M:ℤ)))) ∧
            (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)|≤E*(1+cc)) := statopia_math_node_2516691340_02ac58a5
  have zero_uniform_endpoint_component : ∀ (d M : ℕ) (hd : 2≤d) (hM : 1≤M)
    (E Ecap K R : ℝ) (hE : 0<E) (hEcap : E≤Ecap) (hK : 0≤K) (hR : 0≤R)
    (G : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinG : G.dim 0=d) (houtG : G.dim (G.depth+1)=1)
    (hwidthG : ∀ j,j≤G.depth+1 → G.dim j≤10*d*2^d) (hRhoG : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G≤R)
    (F : (Fin d → ℝ) → ℝ)
    (hGammaBound : ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
      |G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)|≤E*(1+K))
    (hGammaError : ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
      |G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)-F x|≤K*E*(2:ℝ)^(-(2*(M:ℤ))))
    (A : Finset (Fin d)) (eps : Fin d → Fin 2),
    let B := 10*d*2^d
    let W := B+d
    let Hc := Real.sqrt (((2+d:ℕ):ℝ)*(W:ℝ))*Real.sqrt (((2+d:ℕ):ℝ)*((2+d:ℕ):ℝ))
    let Nc := Real.sqrt (((2*(d+1):ℕ):ℝ)*((2+d:ℕ):ℝ))
    let Pc := (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))
    let GC := (Real.sqrt ((W:ℝ)*(d:ℝ))*Hc*Nc*Pc*Real.sqrt 2)*
      max 1 (Real.sqrt (B:ℝ))*max (Ecap*(1+K)) R
    let EC := K+2*(1+K)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))-1))
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=1),
      T.depth=G.depth+1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+1) M ∧
      (∀ j,j≤T.depth+1 → T.dim j≤W) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤GC ∧
      ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)-
          F x*∏ j : Fin d,if j∈A then 1 else if eps j=0 then 1-x j else x j|≤
            EC*E*(2:ℝ)^(-(2*(M:ℤ))) := statopia_math_node_1302441326_b6bb662b
  have zero_scanner_total_depth_bound : ∀ (r M : ℕ) (ell : Fin r → ℕ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan r ell+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd r M ≤
      (2*r+6+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*(1+(Int.ceil (Real.logb 2 (90*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r)-1)))).toNat))*
        (1+M+∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k) := statopia_math_node_3377776551_72f637f8.2.1
  classical
  have zero_active_coefficient_bounds : ∀ (d : ℕ) (A : Finset (Fin d)) (lev : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (c : ℝ) (hc : 0<c),
    0 ≤ dEnvelope d A lev f/c ∧
    ∀ (eps : Fin d → Fin 2) (a : ((k : Fin d) → Fin (2^levEff d A lev k))),
      |mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val)/c| ≤ dEnvelope d A lev f/c := by
    intro d A lev f c hc
    classical
    let S : Set ℝ := {r : ℝ | ∃ (eps : Fin d → Fin 2)
      (a : ((k : Fin d) → Fin (2^levEff d A lev k))),
        r=|mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val)|}
    have hfinite : S.Finite := by
      have heq : S = Set.range (fun p : (Fin d → Fin 2) × ((k : Fin d) → Fin (2^levEff d A lev k)) =>
        |mixedCenterDiff d A lev f (epsVal p.1) (fun k => (p.2 k).val)|) := by
        ext r
        constructor
        · rintro ⟨eps,a,rfl⟩
          exact ⟨(eps,a),rfl⟩
        · rintro ⟨⟨eps,a⟩,rfl⟩
          exact ⟨eps,a,rfl⟩
      rw [heq]
      exact Set.finite_range _
    constructor
    · exact div_nonneg (Real.sSup_nonneg (by rintro r ⟨eps,a,rfl⟩;exact abs_nonneg _)) hc.le
    · intro eps a
      rw [abs_div,abs_of_pos hc]
      apply div_le_div_of_nonneg_right _ hc.le
      exact le_csSup hfinite.bddAbove (show |mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val)| ∈ S from ⟨eps,a,rfl⟩)
  have zero_active_prod_reindex : ∀ {M : Type} [CommMonoid M]
    (d : ℕ) (A : Finset (Fin d)) (e : Fin A.card ≃ {k : Fin d // k∈A}) (f : Fin d → M),
    (∏ i : Fin A.card,f (e i).val) = ∏ k∈A,f k := by
    intro M _ d A e f
    classical
    letI : Fintype {k : Fin d // k∈A} := Subtype.fintype (fun k => k∈A)
    calc
      (∏ i : Fin A.card,f (e i).val) = ∏ a : {k : Fin d // k∈A},f a.val := e.prod_comp (fun a : {k : Fin d // k∈A} => f a.val)
      _ = ∏ k∈A,f k := (Finset.prod_subtype A (fun _ => Iff.rfl) f).symm
  intro d hd
  classical
  let Cap : ℝ := (2:ℝ)^d
  have hCap : 1≤Cap := one_le_pow₀ (by norm_num)
  obtain ⟨cc,gg,hcc,hgg,hProfiles⟩ := zero_axis_profiles_uniform d hd Cap hCap
  let Q : ℕ := 2*(d+1)+6+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1)*(1+
    (Int.ceil (Real.logb 2 (90*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))-1)))).toNat)
  let CD : ℝ := max 1 (cc+2*(Q:ℝ)+1)
  let CE : ℝ := max 1 (cc+2*(1+cc)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))-1)))
  let B := 10*d*2^d
  let W := B+d
  let Hc := Real.sqrt (((2+d:ℕ):ℝ)*(W:ℝ))*Real.sqrt (((2+d:ℕ):ℝ)*((2+d:ℕ):ℝ))
  let Nc := Real.sqrt (((2*(d+1):ℕ):ℝ)*((2+d:ℕ):ℝ))
  let Pc := (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))
  let GG : ℝ := max 1 ((Real.sqrt ((W:ℝ)*(d:ℝ))*Hc*Nc*Pc*Real.sqrt 2)*
    max 1 (Real.sqrt (B:ℝ))*max (Cap*(1+cc)) gg)
  refine ⟨CD,CE,GG,le_max_left ..,le_max_left ..,le_max_left ..,?_⟩
  intro s hs A lev f hf kappa hk hkz M hM
  dsimp only
  intro hE eps
  let E := dEnvelope d A lev f/cLambda d A lev kappa
  let ext : ({k : Fin d // k∉A} → Fin 2) → Fin d → Fin 2 :=
    fun eps k => if h:k∈A then 0 else eps ⟨k,h⟩
  obtain ⟨hcpos,hEnn,hEcap,hMulti,hSingle⟩ :=
    statopia_math_node_32238878_1101724b d hd s hs f hf kappa hk hkz A lev
  let e : Fin A.card ≃ {k : Fin d // k∈A} := A.equivFin.symm
  obtain ⟨EI,hEI,hProfile⟩ := statopia_math_node_130106188_bd1160f4 d A lev e
  let ell : Fin A.card → ℕ := fun i => lev (e i).val
  let idx : Fin A.card → Fin d := fun i => (e i).val
  let cf : ((k : Fin d) → Fin (2^levEff d A lev k)) → ℝ := fun a =>
    mixedCenterDiff d A lev f (epsVal (ext eps)) (fun k => (a k).val)/cLambda d A lev kappa
  let ca : ((k : Fin A.card) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ := fun a => cf (EI.symm a)
  have hca : ∀ a,|ca a|≤E := by
    intro a
    exact (zero_active_coefficient_bounds d A lev f _ hcpos).2 (ext eps) (EI.symm a)
  have hMesh : ∀ i : Fin A.card,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell i=hScale (lev (e i).val) := by
    intro i
    simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK,hScale,ell]
  have hPow : (2:ℝ)^A.card≤Cap := by
    have hcard : A.card≤d := by simpa using A.card_le_univ
    exact pow_le_pow_right₀ (by norm_num) hcard
  have hOne : A.card=1 → ∀ q : Fin A.card,E^2≤Cap^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell q)^3 := by
    intro hcard q
    have hh := hSingle hcard (e q).val (e q).property
    rw [hMesh]
    have h2 : (2:ℝ)≤Cap := by
      have hp : (2:ℝ)^1≤(2:ℝ)^d := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using hp
    have hp : (4:ℝ)≤Cap^2 := by nlinarith
    exact hh.trans (mul_le_mul_of_nonneg_right hp (by unfold hScale; positivity))
  have hMany : 2≤A.card → ∀ q : Fin A.card,E^2≤Cap^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell q)^2*∏ k : Fin A.card,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k := by
    intro hcard q
    have hh := hMulti hcard e q
    simp_rw [hMesh]
    have hp : ((2:ℝ)^A.card)^2≤Cap^2 :=
      (sq_le_sq₀ (by positivity) (by dsimp only [Cap];positivity)).2 hPow
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
      (Finset.prod_nonneg (fun i _ => by unfold hScale;positivity)))
  obtain ⟨S,hinS,houtS,hSd,hSw,hSrho,hSerr⟩ := hProfiles A.card (by simpa using A.card_le_univ)
    ell idx ca E hE hca hOne hMany M hM
  let F : (Fin d → ℝ) → ℝ := fun x => ∑ a : ((k : Fin d) → Fin (2^levEff d A lev k)),
    cf a*∏ k : Fin d,if k∈A then
      max (1-|(2:ℝ)^(lev k+1)*x k-((2:ℝ)*((a k).val:ℝ)+1)|) 0 else 1
  have hFS : ∀ x : Fin d → ℝ,
      (∑ a : ((k : Fin A.card) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),ca a*
        ∏ k : Fin A.card,max (1-|(2:ℝ)^(ell k+1)*x (idx k)-((2:ℝ)*((a k).val:ℝ)+1)|) 0)=F x := by
    intro x
    exact (hProfile cf x).symm
  have hGammaBound : ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
      |S.eval (fun j => x (Fin.cast hinS j)) (Fin.cast houtS.symm 0)|≤E*(1+cc) :=
    fun x hx => (hSerr x hx).2
  have hGammaError : ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
      |S.eval (fun j => x (Fin.cast hinS j)) (Fin.cast houtS.symm 0)-F x|≤cc*E*(2:ℝ)^(-(2*(M:ℤ))) := by
    intro x hx
    have he := (hSerr x hx).1
    dsimp only at he
    rw [hFS] at he
    exact he
  obtain ⟨T,hin,hout,hTd,hTw,hTrho,hTerr⟩ := zero_uniform_endpoint_component d M hd hM
    E Cap cc gg hE hEcap (le_trans zero_le_one hcc) (le_trans zero_le_one hgg)
    S hinS houtS hSw hSrho F hGammaBound hGammaError A (ext eps)
  have hProduct : (∏ k : Fin A.card,(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k:ℝ))=∏ k∈A,(2:ℝ)^lev k := by
    have hp := zero_active_prod_reindex d A e (fun k => (2:ℝ)^lev k)
    simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK,ell,Nat.cast_pow,Nat.cast_ofNat] using hp
  have hDepthS : (S.depth:ℝ)≤cc*(1+(M:ℝ)+∏ k∈A,(2:ℝ)^lev k) := by
    simpa only [hProduct] using hSd
  refine ⟨T,hin,hout,?_,hTw,hTrho.trans (le_max_right ..),?_⟩
  · rw [hTd]
    have hPhase := zero_scanner_total_depth_bound (d+1) M (fun _ => 0)
    have hPhase' : ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+1) M:ℕ):ℝ)≤(Q:ℝ)*(2+(M:ℝ)) := by
      have hh : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+1) M≤Q*(2+M) := by
        have hprod : (∏ k : Fin (d+1),PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK (fun _ => 0) k)=1 := by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK]
        rw [hprod] at hPhase
        have hh2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan (d+1) (fun _ => 0) + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+1) M ≤ Q*(2+M) := by
          convert hPhase using 1 <;> dsimp only [Q] <;> ring
        omega
      exact_mod_cast hh
    have hCC : cc+2*(Q:ℝ)+1≤CD := le_max_right ..
    have hP0 : (0:ℝ)≤∏ k∈A,(2:ℝ)^lev k := Finset.prod_nonneg (fun _ _ => by positivity)
    push_cast at hPhase' ⊢
    apply le_trans _ (mul_le_mul_of_nonneg_right hCC (by positivity))
    have hQ0 : (0:ℝ)≤(Q:ℝ) := Nat.cast_nonneg _
    nlinarith
  · intro x hx
    have hxc : x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d := fun k => ⟨hx.1 k,hx.2 k⟩
    have he := hTerr x hxc
    have hEnd : ∀ k : Fin d,(if k∈A then (1:ℝ) else if ext eps k=0 then 1-x k else x k)=
        (if k∈A then (1:ℝ) else rhoEndpoint (ext eps k) (x k)) := by
      intro k
      by_cases hkA:k∈A
      · simp [hkA]
      · simp only [hkA,ite_false]
        generalize hz : ext eps k = z
        fin_cases z <;> norm_num [rhoEndpoint]
    simp_rw [hEnd] at he
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hE.le) (by positivity))
  /- @proof-region region.target-node.session.20b450835da6e567 end -/

end

end Statlib.Imported

