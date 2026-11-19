import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators Topology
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
theorem statopia_math_node_59596733_ab22c3f9 : ∀ (d : ℕ) (s B : ℝ) (f : (Fin d → ℝ) → ℝ) (hf : LNN.holderClass d s B f),
    ContDiffOn ℝ (LNN.smoothOrder s) f (unitCube d) ∧
      (∀w : Fin d → ℕ,(∑i,w i) ≤ LNN.smoothOrder s → ∀x∈unitCube d,|mixedPartial d w f x| ≤ B) ∧
      (∀w : Fin d → ℕ,(∑i,w i)=LNN.smoothOrder s → ∀x∈unitCube d,∀y∈unitCube d,x≠y →
        |mixedPartial d w f x-mixedPartial d w f y| ≤ B*Real.rpow (LNN.euclidNorm (x-y)) (s-(LNN.smoothOrder s:ℝ))) := by
  /- @proof-region region.target-node.session.8eca74fc48c103d8 begin -/
  classical
  have statopia_math_node_1078507908_d411473e : ∀ (d : ℕ),
    LNN.cube d=unitCube d := by
    intro d
    ext x;simp [LNN.cube,unitCube,Set.mem_Icc,Pi.le_def,Set.mem_pi]
  have zero_cube_uniqueDiff : ∀ (d : ℕ),
    UniqueDiffOn ℝ (LNN.cube d) := by
    intro d
    have he : LNN.cube d=Set.pi Set.univ (fun _ : Fin d=>Set.Icc (0:ℝ) 1) := by
      ext x;simp [LNN.cube,Set.mem_Icc,Pi.le_def,Set.mem_pi]
    rw [he]
    exact UniqueDiffOn.univ_pi (fun _=>uniqueDiffOn_Icc zero_lt_one)
  have zero_iterPartials_append : ∀ (d : ℕ) (s : Set (Fin d → ℝ)) (a b : List (Fin d)) (f : (Fin d → ℝ) → ℝ),
    LNN.iterPartials d s (a++b) f=LNN.iterPartials d s a (LNN.iterPartials d s b f) := by
    intro d s a b f
    induction a with
    | nil=>rfl
    | cons j l ih=>simp only [List.cons_append,LNN.iterPartials,ih]
  have zero_iterPartials_ofFn : ∀ (d n : ℕ) (f : (Fin d → ℝ) → ℝ)
    (hf : ContDiffOn ℝ n f (LNN.cube d)) (dirs : Fin n → Fin d)
    (x : Fin d → ℝ) (hx : x∈LNN.cube d),
    LNN.iterPartials d (LNN.cube d) (List.ofFn dirs) f x=
      iteratedFDerivWithin ℝ n f (LNN.cube d) x (fun i=>LNN.stdBasis (dirs i)) := by
    intro d n f hf dirs x hx
    induction n generalizing f with
    | zero=>simp [LNN.iterPartials]
    | succ n ih=>
      have hu := zero_cube_uniqueDiff d
      have hfd : ContDiffOn ℝ n (fderivWithin ℝ f (LNN.cube d)) (LNN.cube d) := hf.fderivWithin hu (by simp)
      have hdir : ContDiffOn ℝ n (LNN.partialWithin d (LNN.cube d) (dirs (Fin.last n)) f) (LNN.cube d) :=
        hfd.clm_apply contDiffOn_const
      rw [List.ofFn_succ']
      simp only [List.concat_eq_append,zero_iterPartials_append,LNN.iterPartials]
      rw [ih _ hdir (fun i=>dirs i.castSucc)]
      rw [iteratedFDerivWithin_succ_apply_right hu hx]
      simpa only [LNN.partialWithin,Fin.init_def] using
        (iteratedFDerivWithin_clm_apply_const_apply hu hfd (i:=n) (by simp) hx
          (u:=LNN.stdBasis (dirs (Fin.last n))) (m:=fun i=>LNN.stdBasis (dirs i.castSucc)))
  have zero_dirList_length : ∀ (d : ℕ) (w : Fin d → ℕ),
    (LNN.dirList d w).length=∑i,w i := by
    intro d w
    simp [LNN.dirList,List.length_flatMap,List.finRange,List.sum_ofFn]
  have zero_multiDeriv_frechet : ∀ {d : ℕ} (f : (Fin d → ℝ) → ℝ) (n : ℕ)
    (hf : ContDiffOn ℝ n f (LNN.cube d)) (w : Fin d → ℕ) (hw : (∑i,w i) ≤ n)
    (x : Fin d → ℝ) (hx : x∈LNN.cube d),
    LNN.multiDeriv d (LNN.cube d) w f x=mixedPartial d w f x := by
    intro d f n hf w hw x hx
    have hc : ContDiffOn ℝ (LNN.dirList d w).length f (LNN.cube d) := hf.of_le (by rw [zero_dirList_length];exact_mod_cast hw)
    have hb (j : Fin d) : LNN.stdBasis j=Pi.single j (1:ℝ) := by
      classical
      funext i
      by_cases hi : i=j <;> simp [LNN.stdBasis,Pi.single_apply,hi,Ne.symm]
    simpa only [List.ofFn_get,LNN.multiDeriv,LNN.dirList,multiIndexList,mixedPartial,hb,statopia_math_node_1078507908_d411473e] using
      zero_iterPartials_ofFn d (LNN.dirList d w).length f hc (LNN.dirList d w).get x hx
  intro d s B f hf
  refine ⟨by simpa only [statopia_math_node_1078507908_d411473e] using hf.1,?_,?_⟩
  · intro w hw x hx
    have hxx : x∈LNN.cube d := by simpa only [statopia_math_node_1078507908_d411473e] using hx
    rw [←zero_multiDeriv_frechet f _ hf.1 w hw x hxx]
    exact hf.2.1 w hw x hxx
  · intro w hw x hx y hy hxy
    have hxx : x∈LNN.cube d := by simpa only [statopia_math_node_1078507908_d411473e] using hx
    have hyy : y∈LNN.cube d := by simpa only [statopia_math_node_1078507908_d411473e] using hy
    rw [←zero_multiDeriv_frechet f _ hf.1 w hw.le x hxx,←zero_multiDeriv_frechet f _ hf.1 w hw.le y hyy]
    exact hf.2.2 w hw x hxx y hyy hxy
  /- @proof-region region.target-node.session.8eca74fc48c103d8 end -/

end

end Statlib.Imported

