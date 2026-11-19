import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.BlockBridge
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.FixedList
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.ScanSum
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0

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
theorem inter_one_dyadic_level_ssnp : ∀ (j : ℕ) (a : ℕ → ℝ),
    ∃ (D : ℕ) (p : ℕ → ℕ) (Theta : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p)
      (hin : p 0=4) (hout : p (D+1)=4),
      D=2*Statlib.Imported.OneDimIntermediateManual.Kj j ∧ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width D p ≤10 ∧
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho Theta ≤ ∏ k ∈ Finset.range (Statlib.Imported.OneDimIntermediateManual.Kj j), Real.sqrt (1+(a k)^2) ∧
      ∀ Ibar x : ℝ, 0≤Ibar → x∈Set.Icc (0:ℝ) 1 →
        (fun i : Fin 4 => PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun Theta
          (fun k=>Statlib.Imported.OneDimIntermediateManual.vec4 Ibar 0 0 x (Fin.cast hin k)) (Fin.cast hout.symm i)) =
          Statlib.Imported.OneDimIntermediateManual.vec4 Ibar (Statlib.Imported.OneDimIntermediateManual.dyadicPositiveScan j a x (Statlib.Imported.OneDimIntermediateManual.Kj j))
            (Statlib.Imported.OneDimIntermediateManual.dyadicPositiveScan j (fun k=> -(a k)) x (Statlib.Imported.OneDimIntermediateManual.Kj j)) x := by
  /- @proof-region region.native.InterOne.Level begin -/
  classical
  intro j a
  classical
  have hK : 0<Statlib.Imported.OneDimIntermediateManual.Kj j := by unfold Statlib.Imported.OneDimIntermediateManual.Kj; positivity
  choose p T hi ho hw hr hv using fun k : ℕ =>
    inter_one_dyadic_max_block_ssnp j (k % Statlib.Imported.OneDimIntermediateManual.Kj j) (Nat.mod_lt _ hK) (a k)
  let block : ℕ → (Σ D : ℕ, Σ p : ℕ→ℕ, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p) :=
    fun k=>⟨2,p k,T k⟩
  let L := (List.range (Statlib.Imported.OneDimIntermediateManual.Kj j)).map block
  have hend : ∀ B∈L, B.2.1 0=4 ∧ B.2.1 (B.1+1)=4 := by
    intro B hB
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hB
    exact ⟨hi k,ho k⟩
  have hwide : ∀ B∈L, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width B.1 B.2.1≤10 := by
    intro B hB
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hB
    exact hw k
  have hne : L ≠ [] := by simp [L,List.map_eq_nil_iff,ne_of_gt hK]
  obtain ⟨D,p',Theta,hin,hout,hD,hwidth,hrho,hval⟩ := inter_one_zero_fixed_list_compose 4 10 L hne hend hwide
  let step : (Fin 4→ℝ)→(Σ D : ℕ,Σ p : ℕ→ℕ,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p)→(Fin 4→ℝ) :=
    fun x B=>if h : B.2.1 0=4 ∧ B.2.1 (B.1+1)=4 then
      fun i=>PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun B.2.2 (fun k=>x (Fin.cast h.1 k)) (Fin.cast h.2.symm i)
      else x
  have hstep : ∀ k, k<Statlib.Imported.OneDimIntermediateManual.Kj j → ∀ Ibar P N x : ℝ,
      0≤Ibar → 0≤P → 0≤N → x∈Set.Icc (0:ℝ) 1 →
      step (Statlib.Imported.OneDimIntermediateManual.vec4 Ibar P N x) (block k) =
      Statlib.Imported.OneDimIntermediateManual.vec4 Ibar (max P (Statlib.Imported.OneDimIntermediateManual.qplus j k (a k) x)) (max N (Statlib.Imported.OneDimIntermediateManual.qminus j k (a k) x)) x := by
    intro k hk Ibar P N x hI hP hN hx
    have h := hv k Ibar P N x hP hN hI hx
    rw [Nat.mod_eq_of_lt hk] at h
    simpa only [step,block,dif_pos (show (p k 0=4 ∧ p k 3=4) from ⟨hi k,ho k⟩)] using h
  have hfold : ∀ n, n≤Statlib.Imported.OneDimIntermediateManual.Kj j → ∀ Ibar x : ℝ, 0≤Ibar → x∈Set.Icc (0:ℝ) 1 →
      (((List.range n).map block).foldl step (Statlib.Imported.OneDimIntermediateManual.vec4 Ibar 0 0 x)) =
      Statlib.Imported.OneDimIntermediateManual.vec4 Ibar (Statlib.Imported.OneDimIntermediateManual.dyadicPositiveScan j a x n) (Statlib.Imported.OneDimIntermediateManual.dyadicPositiveScan j (fun k=> -(a k)) x n) x := by
    intro n
    induction n with
    | zero => intro hn Ibar x hI hx; rfl
    | succ n ih =>
      intro hn Ibar x hI hx
      rw [List.range_succ,List.map_append,List.foldl_append,ih (by omega) Ibar x hI hx]
      simp only [List.map_singleton,List.foldl_cons,List.foldl_nil]
      rw [hstep n (by omega) Ibar _ _ x hI
        (by rw [inter_one_dyadic_positive_scan_sum]; exact Finset.sum_nonneg (fun _ _=>le_max_right _ _))
        (by rw [inter_one_dyadic_positive_scan_sum]; exact Finset.sum_nonneg (fun _ _=>le_max_right _ _)) hx]
      rfl
  have hdepth : ∀ n, (((List.range n).map block).map (fun B=>B.1)).sum = 2*n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
        List.sum_singleton,block,ih]; omega
  have hprod : ∀ n, (((List.range n).map block).map (fun B=>PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho B.2.2)).prod ≤
      ∏ k∈Finset.range n, Real.sqrt (1+(a k)^2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.range_succ,List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,
        Finset.prod_range_succ]
      apply mul_le_mul ih (hr n) ?_ (Finset.prod_nonneg (fun _ _=>Real.sqrt_nonneg _))
      exact Finset.prod_nonneg (fun _ _=>by unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp; apply Real.sSup_nonneg; rintro v ⟨I,_,J,_,rfl⟩; exact norm_nonneg _)
  refine ⟨D,p',Theta,hin,hout,hD.trans (hdepth _),hwidth,hrho.trans (hprod _),?_⟩
  intro Ibar x hI hx
  funext i
  exact (hval (Statlib.Imported.OneDimIntermediateManual.vec4 Ibar 0 0 x) i).trans (congrFun (hfold _ le_rfl Ibar x hI hx) i)
  /- @proof-region region.native.InterOne.Level end -/
end
end Statlib.Imported

