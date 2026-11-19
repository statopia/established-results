import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.LocalExecution
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_387de9b3c1e94973a7f5

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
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
local notation "RNet" => PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet

theorem local_trim_execution (d W D : ℕ) (hd : 1≤d) (hdW : d≤W) (hD : 1≤D)
    (N : ReLUNet W D) :
    ∃ (p : ℕ→ℕ) (hi : p 0=d) (ho : p (D+1)=1) (hp : ∀k,p k≤W) (R : RNet d D p),
      (∀k,1≤k→k≤D→p k=W) ∧
      (∀x : Fin d→ℝ,R.eval ho (fun i=>x (Fin.cast hi i))=netFun N x) ∧
      (∀(j : Fin (D+1)) i,R.b j i=N.bias j (Fin.castLE (hp (j.val+1)) i)) ∧
      (∀(j : Fin (D+1)) i k,
        R.W j i k=N.weight j (Fin.castLE (hp (j.val+1)) i) (Fin.castLE (hp j.val) k)) := by
  classical
  let p : ℕ→ℕ := fun k=>if k=0 then d else if k≤D then W else 1
  have hp : ∀k,p k≤W := by intro k;dsimp [p];split_ifs<;>omega
  have hi : p 0=d := by simp [p]
  have ho : p (D+1)=1 := by simp [p]
  have hm (k : ℕ) (hk : 1≤k) (hkD : k≤D) : p k=W := by simp [p,show k≠0 by omega,hkD]
  let R : RNet d D p :=
    ⟨fun j i k=>N.weight j (Fin.castLE (hp (j.val+1)) i) (Fin.castLE (hp j.val) k),
      fun j i=>N.bias j (Fin.castLE (hp (j.val+1)) i)⟩
  refine ⟨p,hi,ho,hp,R,hm,?_,(by intros;rfl),?_⟩
  · intro x
    let pad : (Fin d→ℝ)→Fin W→ℝ := fun x i=>if hi:i.val<d then x ⟨i.val,hi⟩ else 0
    let state : ℕ→Fin W→ℝ := Nat.rec (pad x)
      (fun k v=>if hk:k<D then reluVec (affineMap (N.weight ⟨k,by omega⟩) (N.bias ⟨k,by omega⟩) v) else v)
    have hzero : state 0=pad x := rfl
    have hstep (k : ℕ) (hk : k<D) : state (k+1)=
      reluVec (affineMap (N.weight ⟨k,by omega⟩) (N.bias ⟨k,by omega⟩) (state k)) := by
      dsimp only [state,Nat.rec];rw [dif_pos hk]
    have hsumPad (F : Fin W→ℝ) :
        (∑j : Fin d,F (Fin.castLE hdW j)*x j)=∑j : Fin W,F j*pad x j := by
      let g : ℕ→ℝ := fun j=>if hj:j<d then F ⟨j,by omega⟩*x ⟨j,hj⟩ else 0
      have ha : (∑j : Fin d,F (Fin.castLE hdW j)*x j)=∑j∈Finset.range d,g j := by
        rw [←Fin.sum_univ_eq_sum_range g d]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [g,dif_pos j.isLt,Fin.castLE_mk]
        rfl
      have hb : (∑j : Fin W,F j*pad x j)=∑j∈Finset.range W,g j := by
        rw [←Fin.sum_univ_eq_sum_range g W]
        apply Finset.sum_congr rfl
        intro j hj
        dsimp only [g,pad]
        split_ifs <;> simp_all
      rw [ha,hb]
      apply Finset.sum_subset (Finset.range_mono hdW)
      intro j hj hn
      simp only [g,dif_neg (by simpa only [Finset.mem_range] using hn)]
    have hhid : ∀k,k≤D→∀i : Fin (p k),
        R.hidVec k (fun i=>x (Fin.cast hi i)) i=state k (Fin.castLE (hp k) i) := by
      intro k
      induction k with
      | zero=>
        intro hk i
        change x (Fin.cast hi i)=pad x (Fin.castLE (hp 0) i)
        simp only [pad,Fin.val_castLE,dif_pos (show i.val<d from by simpa only [hi] using i.isLt)]
        rfl
      | succ k ih=>
        intro hk i
        have hkD : k<D := by omega
        simp only [PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet.hidVec,dif_pos hkD]
        rw [hstep k hkD]
        change relu ((∑j : Fin (p k),N.weight ⟨k,by omega⟩
            (Fin.castLE (hp (k+1)) i) (Fin.castLE (hp k) j)*
            R.hidVec k (fun i=>x (Fin.cast hi i)) j)+N.bias ⟨k,by omega⟩ (Fin.castLE (hp (k+1)) i))=
          relu ((∑j : Fin W,N.weight ⟨k,by omega⟩ (Fin.castLE (hp (k+1)) i) j*state k j)+
            N.bias ⟨k,by omega⟩ (Fin.castLE (hp (k+1)) i))
        congr 2
        simp_rw [ih (by omega)]
        by_cases hk0 : k=0
        · subst k
          change (∑j : Fin d,N.weight 0 (Fin.castLE (hp 1) i) (Fin.castLE hdW j)*
              (pad x) (Fin.castLE hdW j))=_
          have hpx : ∀j : Fin d,pad x (Fin.castLE hdW j)=x j := by
            intro j
            simp only [pad,Fin.val_castLE,dif_pos j.isLt]
          simp_rw [hpx]
          exact hsumPad (N.weight 0 (Fin.castLE (hp 1) i))
        · have hpk := hm k (by omega) (by omega)
          let e : Fin (p k) ≃ Fin W := finCongr hpk
          have he : ∀j,Fin.castLE (hp k) j=e j := by intro j;apply Fin.ext;rfl
          simp_rw [he]
          exact e.sum_comp (fun j=>N.weight ⟨k,by omega⟩ (Fin.castLE (hp (k+1)) i) j*state k j)
    have hprefix : ∀(k : ℕ) (hk : k≤D),
        (List.ofFn (fun j : Fin k=>(N.weight (Fin.castLE (by omega) j),N.bias (Fin.castLE (by omega) j)))).foldl
          (fun v p=>reluVec (affineMap p.1 p.2 v)) (pad x)=state k := by
      intro k
      induction k with
      | zero=>intro hk;rfl
      | succ k ih=>
        intro hk
        rw [List.ofFn_succ',List.concat_eq_append,List.foldl_append]
        change reluVec (affineMap (N.weight ⟨k,by omega⟩) (N.bias ⟨k,by omega⟩)
          ((List.ofFn (fun j : Fin k=>(N.weight (Fin.castLE (by omega) j),N.bias (Fin.castLE (by omega) j)))).foldl _ (pad x)))=_
        rw [ih (by omega),hstep k (by omega)]
    rw [netFun,local_hidden_execution]
    have hst := hprefix D le_rfl
    change (R.eval ho (fun i=>x (Fin.cast hi i)))=outCoord
      (affineMap (N.weight (Fin.last D)) (N.bias (Fin.last D))
        ((List.ofFn (fun j : Fin D=>(N.weight (Fin.castLE (by omega) j),N.bias (Fin.castLE (by omega) j)))).foldl
          (fun v p=>reluVec (affineMap p.1 p.2 v)) (pad x)))
    rw [hst]
    change (∑j : Fin (p D),N.weight (Fin.last D) (Fin.castLE (hp (D+1)) (Fin.cast ho.symm 0))
        (Fin.castLE (hp D) j)*R.hidVec D (fun i=>x (Fin.cast hi i)) j)+
      N.bias (Fin.last D) (Fin.castLE (hp (D+1)) (Fin.cast ho.symm 0)) =_
    simp_rw [hhid D le_rfl]
    have hpk := hm D hD le_rfl
    let e : Fin (p D)≃Fin W := finCongr hpk
    have he : ∀j,Fin.castLE (hp D) j=e j := by intro j;apply Fin.ext;rfl
    have hrow : Fin.castLE (hp (D+1)) (Fin.cast ho.symm 0)=(⟨0,by omega⟩ : Fin W) := by apply Fin.ext;rfl
    rw [hrow]
    simp_rw [he]
    rw [e.sum_comp (fun j=>N.weight (Fin.last D) ⟨0,by omega⟩ j*state D j)]
    simp only [outCoord,dif_pos (show 0<W by omega),affineMap,Matrix.mulVec,dotProduct]
  · intro j i k
    rfl
#print axioms local_trim_execution
end
end Statlib.Imported.SharpSerialManual

