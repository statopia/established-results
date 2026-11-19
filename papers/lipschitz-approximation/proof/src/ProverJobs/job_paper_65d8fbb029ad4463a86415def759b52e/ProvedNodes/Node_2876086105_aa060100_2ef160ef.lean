import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_1825044008_ae90a331_ea1667da
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3684823609_89cb1bf8_97707194
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e



open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2876086105_aa060100 : ∀(d D W:ℕ)(G:ℝ)(g:(Fin d→ℝ)→ℝ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.InSSNNClass d D W G g →
      g∈Statlib.Imported.SSNN d W D G := by
  /- @proof-region region.target-node.session.765c68e4c5886d21 begin -/
  classical
  let widthPad {n W : ℕ} (v : Fin n→ℝ) : Fin W→ℝ :=
    fun i=>if hi:(i:ℕ)<n then v ⟨(i:ℕ),hi⟩ else 0
  let rectanglePad {m n W : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin W) (Fin W) ℝ :=
    fun i j=>if hi:(i:ℕ) < m then if hj:(j:ℕ)<n then M ⟨(i:ℕ),hi⟩ ⟨(j:ℕ),hj⟩ else 0 else 0

  have sum_widthPad {n W : ℕ} (hn:n≤W) (v : Fin n→ℝ) : (∑i:Fin W,widthPad v i)=∑i:Fin n,v i := by
    classical
    let g : ℕ→ℝ := fun i=>if hi:i<n then v ⟨i,hi⟩ else 0
    have h1 : (∑i:Fin W,widthPad v i)=∑i∈Finset.range W,g i :=
      Fin.sum_univ_eq_sum_range g W
    have h2 : (∑i∈Finset.range n,g i)=∑i∈Finset.range W,g i := by
      apply Finset.sum_subset (Finset.range_mono hn)
      intro i hi hnot
      exact dif_neg (fun hh=>hnot (Finset.mem_range.mpr hh))
    rw [h1,←h2,←Fin.sum_univ_eq_sum_range g n]
    apply Finset.sum_congr rfl
    intro i hi
    exact dif_pos i.isLt

  have rectanglePad_affine {m n W : ℕ} (hn:n≤W) (M : Matrix (Fin m) (Fin n) ℝ)
      (b : Fin m→ℝ) (v : Fin n→ℝ) :
      affineMap (rectanglePad (W:=W) M) (widthPad b) (widthPad v)=widthPad (M.mulVec v+b) := by
    classical
    funext i
    simp only [affineMap,Matrix.mulVec,dotProduct,widthPad,Pi.add_apply]
    by_cases hi:(i:ℕ) < m
    · simp only [dif_pos hi]
      have hs : (∑j:Fin W,rectanglePad M i j*(if hj:(j:ℕ)<n then v ⟨(j:ℕ),hj⟩ else 0))=
          ∑j:Fin n,M ⟨(i:ℕ),hi⟩ j*v j := by
        rw [←sum_widthPad hn (fun j=>M ⟨(i:ℕ),hi⟩ j*v j)]
        apply Finset.sum_congr rfl
        intro j hj
        unfold rectanglePad widthPad
        rw [dif_pos hi]
        split_ifs <;> ring
      rw [hs]
    · simp only [dif_neg hi]
      have hs : (∑j:Fin W,rectanglePad M i j*(if hj:(j:ℕ)<n then v ⟨(j:ℕ),hj⟩ else 0))=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp only [rectanglePad,dif_neg hi,zero_mul]
      rw [hs,add_zero]

  have widthPad_relu {n W : ℕ} (v : Fin n→ℝ) : reluVec (widthPad (W:=W) v)=widthPad (reluVec v) := by
    funext i
    simp only [reluVec,widthPad]
    split_ifs <;> simp [relu]


  let crossPadLayer (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (W j : ℕ) :
      Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ) :=
    (rectanglePad (Theta.weight j),widthPad (Theta.bias j))
  let crossPadNet (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (W : ℕ) : ReLUNet W Theta.depth :=
    { weight := fun l=>(crossPadLayer Theta W (l:ℕ)).1,
      bias := fun l=>(crossPadLayer Theta W (l:ℕ)).2 }
  let runHidden {W : ℕ} (y : Fin W→ℝ)
      (L : List (Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ))) : Fin W→ℝ :=
    L.foldl (fun y p=>reluVec (affineMap p.1 p.2 y)) y

  have runHidden_append {W : ℕ} (y : Fin W→ℝ)
      (L K : List (Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ))) :
      runHidden y (L++K)=runHidden (runHidden y L) K := by
    exact List.foldl_append

  have runLayers_append_last {W : ℕ} (L : List (Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ)))
      (last : Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ)) (y : Fin W→ℝ) :
      runLayers y (L++[last])=affineMap last.1 last.2 (runHidden y L) := by
    induction L generalizing y with
    | nil=>rfl
    | cons p L ih=>
      cases L with
      | nil=>rfl
      | cons q rest=>
        exact ih (reluVec (affineMap p.1 p.2 y))

  have crossPad_hidden_prefix (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (W : ℕ)
      (hw : ∀j,j≤Theta.depth+1→Theta.dim j≤W)
      (j : ℕ) (hj : j≤Theta.depth) (x : Fin (Theta.dim 0)→ℝ) :
      runHidden (widthPad x) (List.ofFn (fun l:Fin j=>crossPadLayer Theta W (l:ℕ)))=
        widthPad (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Theta j x) := by
    induction j with
    | zero=>rfl
    | succ j ih=>
      rw [List.ofFn_succ',List.concat_eq_append,runHidden_append]
      change reluVec (affineMap (crossPadLayer Theta W j).1 (crossPadLayer Theta W j).2
        (runHidden (widthPad x) (List.ofFn (fun l:Fin j=>crossPadLayer Theta W (l:ℕ)))))=_
      rw [ih (by omega)]
      dsimp only [crossPadLayer]
      rw [rectanglePad_affine (hw j (by omega)),widthPad_relu]
      have haux : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Theta (j+1) x=reluVec ((Theta.weight j).mulVec (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Theta j x)+Theta.bias j) := by
        funext i
        rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux,if_pos (by omega : j<Theta.depth)]
        rfl
      rw [haux]

  have crossPad_eval_state (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (W : ℕ)
      (hw : ∀j,j≤Theta.depth+1→Theta.dim j≤W) (x : Fin (Theta.dim 0)→ℝ) :
      runLayers (widthPad x) (crossPadNet Theta W).layers=widthPad (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.eval Theta x) := by
    change runLayers (widthPad x) (List.ofFn (fun l:Fin (Theta.depth+1)=>crossPadLayer Theta W (l:ℕ)))=_
    rw [List.ofFn_succ',List.concat_eq_append,runLayers_append_last]
    change affineMap (crossPadLayer Theta W Theta.depth).1 (crossPadLayer Theta W Theta.depth).2
      (runHidden (widthPad x) (List.ofFn (fun l:Fin Theta.depth=>crossPadLayer Theta W (l:ℕ))))=_
    rw [crossPad_hidden_prefix Theta W hw _ le_rfl x]
    dsimp only [crossPadLayer]
    rw [rectanglePad_affine (hw Theta.depth (by omega))]
    change widthPad ((Theta.weight Theta.depth).mulVec (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Theta Theta.depth x)+Theta.bias Theta.depth)=
      widthPad (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Theta (Theta.depth+1) x)
    congr 1
    funext i
    rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux,if_neg (lt_irrefl _)]
    rfl

  have crossPad_netFun (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (W : ℕ)
      (hw : ∀j,j≤Theta.depth+1→Theta.dim j≤W) (hout : Theta.dim (Theta.depth+1)=1)
      (x : Fin (Theta.dim 0)→ℝ) :
      netFun (crossPadNet Theta W) x=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.eval Theta x (Fin.cast hout.symm 0) := by
    have hW : 0<W := by have := hw (Theta.depth+1) le_rfl;rw [hout] at this;omega
    unfold netFun
    change outCoord (runLayers (widthPad x) (crossPadNet Theta W).layers)=_
    rw [crossPad_eval_state Theta W hw x]
    unfold outCoord widthPad
    rw [dif_pos hW,dif_pos (show (0:ℕ)<Theta.dim (Theta.depth+1) from by rw[hout];omega)]
    rfl



  have euclidean_norm_eq_l2norm {n : Type} [Fintype n] (v : EuclideanSpace ℝ n) :
      ‖v‖=l2norm v.ofLp := by
    rw [EuclideanSpace.norm_eq]
    simp only [l2norm,Real.norm_eq_abs,sq_abs]

  have opNorm_eq_crossMatOpNorm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
      (M : Matrix m n ℝ) : opNorm M=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M := by
    classical
    have hp := statopia_math_node_3684823609_89cb1bf8.1 M
    let L : EuclideanSpace ℝ n→L[ℝ]EuclideanSpace ℝ m := (Matrix.toEuclideanLin M).toContinuousLinearMap
    apply le_antisymm
    · change opNorm M≤‖L‖
      unfold opNorm
      apply Real.sSup_le
      · rintro r ⟨v,hv,rfl⟩
        apply (div_le_iff₀ (hp.2.2.1 v hv)).mpr
        have hh := L.le_opNorm (WithLp.toLp 2 v)
        change ‖(Matrix.toEuclideanLin M) (WithLp.toLp 2 v)‖≤‖L‖*‖(WithLp.toLp 2 v:EuclideanSpace ℝ n)‖ at hh
        simpa only [Matrix.toEuclideanLin_apply,euclidean_norm_eq_l2norm,WithLp.ofLp_toLp] using hh
      · exact norm_nonneg _
    · change ‖L‖≤opNorm M
      apply L.opNorm_le_bound hp.1
      intro v
      change ‖(Matrix.toEuclideanLin M) v‖≤opNorm M*‖v‖
      rw [Matrix.toEuclideanLin_apply,euclidean_norm_eq_l2norm,euclidean_norm_eq_l2norm]
      exact hp.2.2.2 v.ofLp

  have opNorm_zero {m n : Type} [Fintype m] [Fintype n] : opNorm (0:Matrix m n ℝ)=0 := by
    apply le_antisymm
    · unfold opNorm
      apply Real.sSup_le
      · rintro r ⟨v,hv,rfl⟩
        simp [l2norm]
      · exact le_rfl
    · exact (statopia_math_node_3684823609_89cb1bf8.1 (0:Matrix m n ℝ)).1

  have crossSubmatrixNorm_eq_opNorm (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℝ)
      (I : Finset (Fin p)) (J : Finset (Fin q)) :
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm M I J=opNorm (M.submatrix (fun i:I=>(i:Fin p)) (fun j:J=>(j:Fin q))) := by
    classical
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    by_cases hIJ:I.Nonempty ∧ J.Nonempty
    · rw [if_pos hIJ,opNorm_eq_crossMatOpNorm]
      rfl
    · rw [if_neg hIJ]
      have hz : M.submatrix (fun i:I=>(i:Fin p)) (fun j:J=>(j:Fin q))=0 := by
        ext i j
        exact False.elim (hIJ ⟨⟨i,i.2⟩,⟨j,j.2⟩⟩)
      rw [hz,opNorm_zero]

  let trimWidthSet {n W : ℕ} (hn:n≤W) (I : Finset (Fin W)) : Finset (Fin n) :=
    Finset.univ.filter (fun i=>Fin.castLE hn i∈I)

  have rectanglePad_submatrix_norm {m n W : ℕ} (hm:m≤W) (hn:n≤W)
      (M : Matrix (Fin m) (Fin n) ℝ) (I J : Finset (Fin W)) :
      opNorm ((rectanglePad (W:=W) M).submatrix (fun i:I=>(i:Fin W)) (fun j:J=>(j:Fin W)))≤
        opNorm (M.submatrix (fun i:trimWidthSet hm I=>(i:Fin m)) (fun j:trimWidthSet hn J=>(j:Fin n))) := by
    classical
    let TI := trimWidthSet hm I
    let TJ := trimWidthSet hn J
    let ri : TI→I := fun i=>⟨Fin.castLE hm i.1,(Finset.mem_filter.mp i.2).2⟩
    let cj : TJ→J := fun j=>⟨Fin.castLE hn j.1,(Finset.mem_filter.mp j.2).2⟩
    apply statopia_math_node_1825044008_ae90a331.2 TI TJ I J
      (M.submatrix (fun i:TI=>(i:Fin m)) (fun j:TJ=>(j:Fin n)))
      ((rectanglePad (W:=W) M).submatrix (fun i:I=>(i:Fin W)) (fun j:J=>(j:Fin W))) ri cj
    · intro i j hij
      apply Subtype.ext
      apply Fin.ext
      exact congrArg (fun v:I=>((v:Fin W):ℕ)) hij
    · intro i j hij
      apply Subtype.ext
      apply Fin.ext
      exact congrArg (fun v:J=>((v:Fin W):ℕ)) hij
    · intro i j
      change rectanglePad M (Fin.castLE hm i.1) (Fin.castLE hn j.1)=M i.1 j.1
      simp [rectanglePad,Fin.castLE]
    · intro i j hnot
      have hge : ¬((i:Fin W):ℕ) < m := by
        intro hi
        let io : Fin m := ⟨((i:Fin W):ℕ),hi⟩
        have hmem : io∈TI := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _,?_⟩
          have heq : Fin.castLE hm io=(i:Fin W) := Fin.ext rfl
          rw [heq]
          exact i.2
        apply hnot
        refine ⟨⟨io,hmem⟩,?_⟩
        apply Subtype.ext
        exact Fin.ext rfl
      change rectanglePad M (i:Fin W) (j:Fin W)=0
      simp only [rectanglePad,dif_neg hge]
    · intro i j hnot
      have hge : ¬((j:Fin W):ℕ)<n := by
        intro hj
        let jo : Fin n := ⟨((j:Fin W):ℕ),hj⟩
        have hmem : jo∈TJ := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _,?_⟩
          have heq : Fin.castLE hn jo=(j:Fin W) := Fin.ext rfl
          rw [heq]
          exact j.2
        apply hnot
        refine ⟨⟨jo,hmem⟩,?_⟩
        apply Subtype.ext
        exact Fin.ext rfl
      change rectanglePad M (i:Fin W) (j:Fin W)=0
      unfold rectanglePad
      split_ifs <;> simp_all

  have rectanglePad_admissible {m n W : ℕ} (hm:m≤W) (M : Matrix (Fin m) (Fin n) ℝ)
      (b : Fin m→ℝ) (I : Finset (Fin W))
      (hI : I∈admissibleSets (rectanglePad (W:=W) M) (widthPad b)) :
      ∀i∈trimWidthSet hm I,∀j∈trimWidthSet hm I,i≠j→(M i,b i)≠-(M j,b j) := by
    classical
    intro i hi j hj hij heq
    have hpadded : (rectanglePad (W:=W) M (Fin.castLE hm i),widthPad b (Fin.castLE hm i))=
        -(rectanglePad (W:=W) M (Fin.castLE hm j),widthPad b (Fin.castLE hm j)) := by
      apply Prod.ext
      · funext k
        change rectanglePad M (Fin.castLE hm i) k=-(rectanglePad M (Fin.castLE hm j) k)
        simp only [rectanglePad,Fin.castLE,Fin.val_mk,dif_pos i.isLt,dif_pos j.isLt]
        by_cases hk:(k:ℕ)<n
        · rw [dif_pos hk,dif_pos hk]
          exact congrFun (congrArg Prod.fst heq) ⟨(k:ℕ),hk⟩
        · rw [dif_neg hk,dif_neg hk,neg_zero]
      · change widthPad b (Fin.castLE hm i)=-(widthPad b (Fin.castLE hm j))
        simp only [widthPad,Fin.castLE,Fin.val_mk,dif_pos i.isLt,dif_pos j.isLt]
        exact congrArg Prod.snd heq
    apply hI (Fin.castLE hm i) (Finset.mem_filter.mp hi).2
      (Fin.castLE hm j) (Finset.mem_filter.mp hj).2 _ hpadded
    intro hh
    apply hij
    exact Fin.ext (show (i:ℕ)=(j:ℕ) from congrArg (fun v:Fin W=>(v:ℕ)) hh)


  let crossPadAdms (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (W : ℕ) (level : ℕ) : Set (Finset (Fin W)) :=
    match level with
    | 0=>{Finset.univ.filter (fun i:Fin W=>(i:ℕ)<Theta.dim 0)}
    | n+1=>if n=Theta.depth then outSet W else
        admissibleSets (crossPadLayer Theta W n).1 (crossPadLayer Theta W n).2

  have crossPad_trim_adms (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (W : ℕ)
      (hw : ∀j,j≤Theta.depth+1→Theta.dim j≤W) (hout : Theta.dim (Theta.depth+1)=1)
      (n : ℕ) (hn : n≤Theta.depth+1) (I : Finset (Fin W)) (hI : I∈crossPadAdms Theta W n) :
      trimWidthSet (hw n hn) I∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta n := by
    classical
    cases n with
    | zero=>
      change I=Finset.univ.filter (fun i:Fin W=>(i:ℕ)<Theta.dim 0) at hI
      subst I
      change trimWidthSet _ (Finset.univ.filter (fun i:Fin W=>(i:ℕ)<Theta.dim 0))=Finset.univ
      ext i
      simp [trimWidthSet,Fin.castLE]
    | succ n=>
      by_cases he:n=Theta.depth
      · subst n
        simp only [crossPadAdms,if_pos rfl,ite_true] at hI
        change I=Finset.univ.filter (fun i:Fin W=>(i:ℕ)=0) at hI
        subst I
        rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet,if_pos rfl]
        change trimWidthSet _ (Finset.univ.filter (fun i:Fin W=>(i:ℕ)=0))=Finset.univ
        ext i
        have hi0 : (i:ℕ)=0 := by have hh := i.isLt;omega
        simp [trimWidthSet,Fin.castLE,hi0]
      · simp only [crossPadAdms,if_neg he] at hI
        rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet,if_neg he]
        simpa only [crossPadLayer,
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair] using
          rectanglePad_admissible (hw (n+1) hn) (Theta.weight n) (Theta.bias n) I hI

  have crossFactor_bdd (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ) : BddAbove
      {r:ℝ|∃(I:Finset (Fin (Theta.dim (j+1))))(J:Finset (Fin (Theta.dim j))),
        I∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (j+1) ∧ J∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta j ∧ r=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight j) I J} := by
    classical
    apply (Set.finite_range (fun t:Finset (Fin (Theta.dim (j+1))) × Finset (Fin (Theta.dim j))=>
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight j) t.1 t.2)).bddAbove.mono
    rintro r ⟨I,J,hI,hJ,rfl⟩
    exact ⟨⟨I,J⟩,rfl⟩

  have crossFactor_nonneg (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ) : 0≤PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j := by
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    apply Real.sSup_nonneg
    rintro r ⟨I,J,hI,hJ,rfl⟩
    rw [crossSubmatrixNorm_eq_opNorm]
    exact (statopia_math_node_3684823609_89cb1bf8.1 _).1

  have crossPad_layerNorm_le (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (W : ℕ)
      (hw : ∀j,j≤Theta.depth+1→Theta.dim j≤W) (hout : Theta.dim (Theta.depth+1)=1)
      (j : ℕ) (hj : j≤Theta.depth) :
      layerNorm (crossPadLayer Theta W j).1 (crossPadAdms Theta W j) (crossPadAdms Theta W (j+1))≤PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j := by
    classical
    unfold layerNorm
    apply Real.sSup_le _ (crossFactor_nonneg Theta j)
    rintro r ⟨I,hI,J,hJ,rfl⟩
    have hrow : j+1≤Theta.depth+1 := by omega
    have hcol : j≤Theta.depth+1 := by omega
    calc splitNorm (crossPadLayer Theta W j).1 I J
        ≤opNorm ((Theta.weight j).submatrix (fun i:trimWidthSet (hw (j+1) hrow) I=>(i:Fin (Theta.dim (j+1))))
          (fun k:trimWidthSet (hw j hcol) J=>(k:Fin (Theta.dim j)))) :=
          rectanglePad_submatrix_norm (hw (j+1) hrow) (hw j hcol) (Theta.weight j) I J
      _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight j) (trimWidthSet (hw (j+1) hrow) I) (trimWidthSet (hw j hcol) J) :=
        (crossSubmatrixNorm_eq_opNorm _ _ _ _ _).symm
      _ ≤PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j := le_csSup (crossFactor_bdd Theta j)
        ⟨_,_,crossPad_trim_adms Theta W hw hout (j+1) hrow I hI,
          crossPad_trim_adms Theta W hw hout j hcol J hJ,rfl⟩


  have rhoList_cons_nonempty {W : ℕ} (A : Set (Finset (Fin W)))
      (p : Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ))
      (L : List (Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ))) (hL:L≠[]) :
      rhoList A (p::L)=layerNorm p.1 A (admissibleSets p.1 p.2)*rhoList (admissibleSets p.1 p.2) L := by
    cases L with
    | nil=>exact False.elim (hL rfl)
    | cons q rest=>rfl

  have rhoList_prefix_product {W : ℕ} (D : ℕ)
      (P : ℕ→Matrix (Fin W) (Fin W) ℝ × (Fin W→ℝ))
      (A : ℕ→Set (Finset (Fin W)))
      (hmid : ∀j,j<D→A (j+1)=admissibleSets (P j).1 (P j).2)
      (hend : A (D+1)=outSet W) :
      ∀(len off:ℕ),off+len=D+1→
        rhoList (A off) (List.ofFn (fun i:Fin len=>P (off+(i:ℕ))))=
        ∏i:Fin len,layerNorm (P (off+(i:ℕ))).1 (A (off+(i:ℕ))) (A (off+(i:ℕ)+1)) := by
    intro len
    induction len with
    | zero=>intro off hoff;simp [rhoList]
    | succ len ih=>
      intro off hoff
      cases len with
      | zero=>
        have ho:off=D := by omega
        subst off
        simp only [List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Nat.add_zero,
          rhoList,Fin.prod_univ_one]
        change layerNorm (P D).1 (A D) (outSet W)=
          ∏i:Fin 1,layerNorm (P (D+(i:ℕ))).1 (A (D+(i:ℕ))) (A (D+(i:ℕ)+1))
        rw [Fin.prod_univ_one (fun i:Fin 1=>layerNorm (P (D+(i:ℕ))).1 (A (D+(i:ℕ))) (A (D+(i:ℕ)+1)))]
        simp only [Fin.val_zero,Nat.add_zero,hend]
      | succ len=>
        rw [List.ofFn_succ,rhoList_cons_nonempty _ _ _ (by simp),Fin.prod_univ_succ]
        have ht : (fun i:Fin (len+1)=>P (off+(i.succ:ℕ)))=(fun i:Fin (len+1)=>P ((off+1)+(i:ℕ))) := by
          funext i
          simp only [Fin.val_succ]
          congr 1
          omega
        rw [ht]
        have ho : off<D := by omega
        simp only [Fin.val_zero,Nat.add_zero]
        rw [←hmid off ho,ih (off+1) (by omega)]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        simp only [Fin.val_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

  have layerNorm_nonneg {W : ℕ} (M : Matrix (Fin W) (Fin W) ℝ)
      (A B : Set (Finset (Fin W))) : 0≤layerNorm M A B := by
    unfold layerNorm
    apply Real.sSup_nonneg
    rintro r ⟨I,hI,J,hJ,rfl⟩
    exact (statopia_math_node_3684823609_89cb1bf8.1 _).1

  have crossPad_rho_le (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (W : ℕ)
      (hw : ∀j,j≤Theta.depth+1→Theta.dim j≤W) (hout : Theta.dim (Theta.depth+1)=1) :
      (crossPadNet Theta W).rho (Theta.dim 0)≤PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta := by
    have hmid : ∀j,j<Theta.depth→crossPadAdms Theta W (j+1)=
        admissibleSets (crossPadLayer Theta W j).1 (crossPadLayer Theta W j).2 := by
      intro j hj
      simp only [crossPadAdms,if_neg (Nat.ne_of_lt hj)]
    have hend : crossPadAdms Theta W (Theta.depth+1)=outSet W := by
      simp only [crossPadAdms,if_pos rfl,ite_true]
    have hprod := rhoList_prefix_product Theta.depth (crossPadLayer Theta W) (crossPadAdms Theta W)
      hmid hend (Theta.depth+1) 0 (by omega)
    calc (crossPadNet Theta W).rho (Theta.dim 0)
        = ∏i:Fin (Theta.depth+1),layerNorm (crossPadLayer Theta W (i:ℕ)).1
          (crossPadAdms Theta W (i:ℕ)) (crossPadAdms Theta W ((i:ℕ)+1)) := by
            change rhoList (crossPadAdms Theta W 0)
              (List.ofFn (fun i:Fin (Theta.depth+1)=>crossPadLayer Theta W (i:ℕ)))=_
            simpa only [Nat.zero_add] using hprod
      _ ≤ ∏i:Fin (Theta.depth+1),PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (i:ℕ) := by
        apply Finset.prod_le_prod
        · intro i hi;exact layerNorm_nonneg _ _ _
        · intro i hi;exact crossPad_layerNorm_le Theta W hw hout i (by have := i.isLt;omega)
      _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta := Fin.prod_univ_eq_prod_range (fun i:ℕ=>PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta i) (Theta.depth+1)

  have safe_cross_InSSNNClass_to_root (d D W : ℕ) (G : ℝ) (g : (Fin d→ℝ)→ℝ)
      (hg : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.InSSNNClass d D W G g) :
      g∈Statlib.Imported.SSNN d W D G := by
    rcases hg with ⟨Theta,hdepth,hin,hout,hw,hrho,heval⟩
    subst D
    subst d
    change ∃N:ReLUNet W Theta.depth,netFun N=g ∧ N.rho (Theta.dim 0)≤G
    refine ⟨crossPadNet Theta W,?_,le_trans (crossPad_rho_le Theta W hw hout) hrho⟩
    funext x
    have hh := crossPad_netFun Theta W hw hout x
    simpa using hh.trans (heval x).symm

  exact safe_cross_InSSNNClass_to_root
  /- @proof-region region.target-node.session.765c68e4c5886d21 end -/

end Statlib.Imported
end

