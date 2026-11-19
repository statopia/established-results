import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.LocalTrimMatrix
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.LocalRhoProduct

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
local notation "oldIota" => PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota
local notation "oldOp" => PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm

theorem local_trim_rho (d W D : ℕ) (hd : 1≤d) (hD : 1≤D)
    (N : ReLUNet W D) (p : ℕ→ℕ) (hi : p 0=d) (ho : p (D+1)=1)
    (hp : ∀k,p k≤W) (R : RNet d D p)
    (hweight : ∀(j : Fin (D+1)) i k,
      R.W j i k=N.weight j (Fin.castLE (hp (j.val+1)) i) (Fin.castLE (hp j.val) k))
    (hbias : ∀(j : Fin (D+1)) i,R.b j i=N.bias j (Fin.castLE (hp (j.val+1)) i)) :
    R.rho≤N.rho d := by
  classical
  let A : ℕ→Set (Finset (Fin W)) := fun k=>
    if k=0 then {Finset.univ.filter (fun i : Fin W=>i.val<d)}
    else if hk:k≤D then admissibleSets (N.weight ⟨k-1,by omega⟩) (N.bias ⟨k-1,by omega⟩)
    else outSet W
  let P : ℕ→Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ) :=
    fun k=>(N.weight ⟨min k D,by omega⟩,N.bias ⟨min k D,by omega⟩)
  have hA0 : A 0={Finset.univ.filter (fun i : Fin W=>i.val<d)} := by simp [A]
  have hAmid (k : ℕ) (hk : k<D) : A (k+1)=admissibleSets (N.weight ⟨k,by omega⟩) (N.bias ⟨k,by omega⟩) := by
    simp [A,show k+1≠0 by omega,show k+1≤D by omega]
  have hAend : A (D+1)=outSet W := by simp [A]
  have hM (j : Fin (D+1)) : R.W j=(N.weight j).submatrix
      (Fin.castLE (hp (j.val+1))) (Fin.castLE (hp j.val)) := by funext i k;exact hweight j i k
  have hb (j : Fin (D+1)) : R.b j=fun i=>N.bias j (Fin.castLE (hp (j.val+1)) i) := by funext i;exact hbias j i
  have hcol : ∀j : Fin (D+1),∀J : Finset (Fin (p j.val)),J∈R.levelIdx j→
      J.image (Fin.castLE (hp j.val))∈A j.val := by
    intro j
    refine Fin.cases ?_ (fun j=>?_) j
    · intro J hJ
      change J=Finset.univ at hJ
      subst J
      change (Finset.univ : Finset (Fin (p 0))).image (Fin.castLE (hp 0))∈A 0
      rw [image_univ_castLE,hA0]
      simp [hi]
    · intro J hJ
      change J∈oldIota (R.W j.castSucc) (R.b j.castSucc) at hJ
      rw [hM j.castSucc,hb j.castSucc] at hJ
      have hh := trim_admissible_image (hp (j.val+1)) (hp j.val) (N.weight j.castSucc) (N.bias j.castSucc) J hJ
      simpa only [Fin.val_succ,hAmid j.val j.isLt] using hh
  have hnonneg (j : Fin (D+1)) :
      0≤layerNorm (N.weight j) (A j.val) (A (j.val+1)) := by
    apply Real.sSup_nonneg
    rintro r ⟨I,hI,J,hJ,rfl⟩
    exact (statopia_math_node_3684823609_89cb1bf8.1 _).1
  have hbdd (j : Fin (D+1)) : BddAbove {r : ℝ | ∃ I∈A (j.val+1),∃J∈A j.val,r=splitNorm (N.weight j) I J} := by
    have hh : {r : ℝ | ∃ I∈A (j.val+1),∃J∈A j.val,r=splitNorm (N.weight j) I J} ⊆
        Set.range (fun z : Finset (Fin W) × Finset (Fin W)=>splitNorm (N.weight j) z.1 z.2) := by
      rintro r ⟨I,hI,J,hJ,rfl⟩
      exact ⟨(I,J),rfl⟩
    exact ((Set.finite_range _).subset hh).bddAbove
  have hfactor (j : Fin (D+1)) :
      R.ssnpFactor j≤layerNorm (N.weight j) (A j.val) (A (j.val+1)) := by
    apply Real.sSup_le _ (hnonneg j)
    rintro r ⟨I,hI,J,hJ,rfl⟩
    change oldOp ((R.W j).submatrix (fun i : ↥I=>i.val) (fun k : ↥J=>k.val))≤_
    by_cases hIn : I.Nonempty
    · have himage : I.image (Fin.castLE (hp (j.val+1)))∈A (j.val+1) := by
        by_cases hj : j.val<D
        · rw [hM j,hb j] at hI
          simpa only [hAmid j.val hj] using
            trim_admissible_image (hp (j.val+1)) (hp j.val) (N.weight j) (N.bias j) I hI
        · have hjD : j.val=D := by have := j.isLt;omega
          have hpo : p (j.val+1)=1 := by rw [hjD];exact ho
          have hIall : I=Finset.univ := by
            apply Finset.eq_univ_of_forall
            intro i
            obtain ⟨i0,hi0⟩ := hIn
            have heq : i=i0 := by apply Fin.ext;have := i.isLt;have := i0.isLt;omega
            simpa only [heq] using hi0
          rw [hIall,image_univ_castLE,hjD,hAend]
          change _=Finset.univ.filter (fun i : Fin W=>i.val=0)
          ext i
          simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          omega
      rw [hM j,trim_submatrix_norm]
      exact le_csSup (hbdd j) ⟨_,himage,_,hcol j J hJ,rfl⟩
    · have hIe : I=∅ := Finset.not_nonempty_iff_eq_empty.mp hIn
      subst I
      have hz : (R.W j).submatrix (fun i : ↥(∅ : Finset (Fin (p (j.val+1))))=>i.val) (fun k : ↥J=>k.val)=0 := by
        funext i k
        have hh : (∅ : Finset (Fin (p (j.val+1)))).Nonempty := ⟨i.val,i.property⟩
        exact False.elim ((Finset.not_nonempty_iff_eq_empty.mpr rfl) hh)
      rw [hz]
      simpa [PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm] using hnonneg j
  have hmid (j : ℕ) (hj : j<D) : A (j+1)=admissibleSets (P j).1 (P j).2 := by
    rw [hAmid j hj]
    simp only [P,min_eq_left (show j≤D by omega)]
  have hprod := rhoList_prefix_product D P A hmid hAend (D+1) 0 (by omega)
  have hP (j : Fin (D+1)) : P j.val=(N.weight j,N.bias j) := by
    dsimp [P]
    have hh : min j.val D=j.val := min_eq_left (Nat.le_of_lt_succ j.isLt)
    simp only [hh]
  have hrho : N.rho d=∏j : Fin (D+1),layerNorm (N.weight j) (A j.val) (A (j.val+1)) := by
    simpa only [Nat.zero_add,hP,hA0] using hprod
  rw [hrho]
  apply Finset.prod_le_prod
  · intro j hj
    apply Real.sSup_nonneg
    rintro r ⟨I,hI,J,hJ,rfl⟩
    exact norm_nonneg _
  · intro j hj
    exact hfactor j
#print axioms local_trim_rho
end
end Statlib.Imported.SharpSerialManual

