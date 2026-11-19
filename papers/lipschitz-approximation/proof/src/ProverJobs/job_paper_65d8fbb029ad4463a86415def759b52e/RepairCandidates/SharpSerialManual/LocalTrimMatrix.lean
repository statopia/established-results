import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.LocalSpectral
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
local notation "oldIota" => PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota
local notation "oldOp" => PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm

theorem image_finset_equiv {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α→β) (hf : Function.Injective f) (s : Finset α) :
    ∃e : ↥s≃↥(s.image f),∀i,(e i).val=f i.val := by
  let F : ↥s→↥(s.image f) := fun i=>⟨f i.val,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro i j hij
      apply Subtype.ext
      exact hf (congrArg Subtype.val hij)
    · intro j
      obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp j.property
      exact ⟨⟨i,hi⟩,Subtype.ext hij⟩
  exact ⟨Equiv.ofBijective F hF,fun _=>rfl⟩

theorem trim_submatrix_norm {m n W : ℕ} (hm : m≤W) (hn : n≤W)
    (A : Matrix (Fin W) (Fin W) ℝ) (I : Finset (Fin m)) (J : Finset (Fin n)) :
    oldOp ((A.submatrix (Fin.castLE hm) (Fin.castLE hn)).submatrix
      (fun i : ↥I=>i.val) (fun j : ↥J=>j.val))=
      splitNorm A (I.image (Fin.castLE hm)) (J.image (Fin.castLE hn)) := by
  classical
  obtain ⟨er,her⟩ := image_finset_equiv (Fin.castLE hm) (Fin.castLE_injective hm) I
  obtain ⟨ec,hec⟩ := image_finset_equiv (Fin.castLE hn) (Fin.castLE_injective hn) J
  unfold splitNorm PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm
  rw [local_opNorm_spectral]
  have heq : ((A.submatrix (fun i : ↥(I.image (Fin.castLE hm))=>i.val)
      (fun j : ↥(J.image (Fin.castLE hn))=>j.val)).submatrix er ec)=
      (A.submatrix (Fin.castLE hm) (Fin.castLE hn)).submatrix (fun i : ↥I=>i.val) (fun j : ↥J=>j.val) := by
    funext i j
    simp only [Matrix.submatrix_apply,her,hec]
  rw [←heq]
  exact local_matrix_reindex er ec _

theorem trim_admissible_image {m n W : ℕ} (hm : m≤W) (hn : n≤W)
    (A : Matrix (Fin W) (Fin W) ℝ) (b : Fin W→ℝ)
    (I : Finset (Fin m))
    (hI : I∈oldIota (A.submatrix (Fin.castLE hm) (Fin.castLE hn)) (fun i=>b (Fin.castLE hm i))) :
    I.image (Fin.castLE hm)∈admissibleSets A b := by
  classical
  intro i hi j hj hij hopp
  obtain ⟨i',hi',rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j',hj',rfl⟩ := Finset.mem_image.mp hj
  have hne : i'≠j' := by intro h;subst j';exact hij rfl
  apply hI i' hi' j' hj' hne
  apply Prod.ext
  · funext k
    exact congrFun (congrArg Prod.fst hopp) (Fin.castLE hn k)
  · change b (Fin.castLE hm i') = -b (Fin.castLE hm j')
    exact congrArg (fun z : (Fin W→ℝ)×ℝ=>z.2) hopp

theorem image_univ_castLE (m W : ℕ) (hm : m≤W) :
    (Finset.univ : Finset (Fin m)).image (Fin.castLE hm)=Finset.univ.filter (fun i : Fin W => i.val < m) := by
  classical
  ext i
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter]
  constructor
  · rintro ⟨j,rfl⟩;exact j.isLt
  · intro hi
    exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
#print axioms trim_submatrix_norm
#print axioms trim_admissible_image
end
end Statlib.Imported.SharpSerialManual

