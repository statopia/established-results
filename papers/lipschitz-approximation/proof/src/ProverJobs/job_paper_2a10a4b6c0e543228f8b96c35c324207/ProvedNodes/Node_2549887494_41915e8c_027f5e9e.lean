import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1486206162_ae6163a2_fe669680
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2391350554_76ad87c5_d95e5b2c
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3023446305_6d4c945c_ad94cbec
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207




open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroUnivariate then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroUnivariate))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroUnivariate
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
theorem statopia_math_node_2549887494_41915e8c : (∀ (j : ℕ) (a : ℕ → ℝ),
∃ (D : ℕ) (p : ℕ → ℕ) (Theta : SSNP.Representation D p)
      (hin : p 0=4) (hout : p (D+1)=4),
      D=2*Kj j ∧ SSNP.width D p ≤10 ∧
      SSNP.rho Theta ≤ ∏ k ∈ Finset.range (Kj j), Real.sqrt (1+(a k)^2) ∧
      ∀ Ibar x : ℝ, 0≤Ibar → x∈Set.Icc (0:ℝ) 1 →
        (fun i : Fin 4 => SSNP.netFun Theta
          (fun k=>vec4 Ibar 0 0 x (Fin.cast hin k)) (Fin.cast hout.symm i)) =
          vec4 Ibar (dyadicPositiveScan j a x (Kj j))
            (dyadicPositiveScan j (fun k=> -(a k)) x (Kj j)) x) ∧
(∀ (j : ℕ) (a : ℕ→ℝ) (delta : ℝ),
∃ (D : ℕ) (p : ℕ→ℕ) (Theta : SSNP.Representation D p)
      (hin : p 0=4) (hout : p (D+1)=4),
      D=2*Kj j ∧ SSNP.width D p≤10 ∧
      SSNP.rho Theta ≤ Real.sqrt (1+2*delta^2)*(∏k∈Finset.range (Kj j),Real.sqrt (1+(a k)^2)) ∧
      ∀ Ibar x : ℝ, 0≤Ibar → x∈Set.Icc (0:ℝ) 1 →
        (fun i:Fin 4=>SSNP.netFun Theta
          (fun k=>vec4 Ibar 0 0 x (Fin.cast hin k)) (Fin.cast hout.symm i)) =
          vec4 (Ibar+delta*(∑k∈Finset.range (Kj j),a k*max (taujk j k x) 0)) 0 0 x) := by
  /- @proof-region region.target-node.session.4ebc9ba534f7df4c begin -/
    let ssnpFixedEval {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
        {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) : Fin n→ℝ :=
      fun i=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)
    have dyadic_max_block_ssnp : ∀ (j k : ℕ) (hk : k < Kj j) (a : ℝ),
  ∃ (p : ℕ → ℕ) (Θ : SSNP.Representation 2 p) (h0 : p 0=4) (hout : p 3=4),
        SSNP.width 2 p ≤ 10 ∧ SSNP.rho Θ ≤ Real.sqrt (1+a^2) ∧
        ∀ Ibar P N x : ℝ, 0≤P → 0≤N → 0≤Ibar → x∈Set.Icc (0:ℝ) 1 →
          (fun i : Fin 4 => SSNP.netFun Θ
            (fun i => vec4 Ibar P N x (Fin.cast h0 i)) (Fin.cast hout.symm i)) =
            vec4 Ibar (max P (qplus j k a x)) (max N (qminus j k a x)) x := statopia_math_node_3023446305_6d4c945c.1
    have dyadic_reset_ssnp : ∀ (delta : ℝ),
  ∃ Theta : SSNP.Representation 0 (fun _=>4),
        SSNP.rho Theta ≤ Real.sqrt (1+2*delta^2) ∧
        ∀ v : Fin 4 → ℝ, SSNP.netFun Theta v =
          vec4 (v 0+delta*v 1-delta*v 2) 0 0 (v 3) := statopia_math_node_3023446305_6d4c945c.2.1
    have dyadic_positive_scan_sum : ∀ (j : ℕ) (a : ℕ → ℝ) (x : ℝ) (n : ℕ),
  dyadicPositiveScan j a x n = ∑ k ∈ Finset.range n, max (qplus j k (a k) x) 0 := statopia_math_node_2391350554_76ad87c5.2.2.2.1
    have dyadic_scan_difference : ∀ (j : ℕ) (a : ℕ→ℝ) (x : ℝ) (n : ℕ),
  dyadicPositiveScan j a x n-dyadicPositiveScan j (fun k=> -(a k)) x n =
        ∑ k∈Finset.range n, a k * max (taujk j k x) 0 := statopia_math_node_2391350554_76ad87c5.2.2.2.2
    have dyadic_level_ssnp : ∀ (j : ℕ) (a : ℕ → ℝ),
  ∃ (D : ℕ) (p : ℕ → ℕ) (Theta : SSNP.Representation D p)
        (hin : p 0=4) (hout : p (D+1)=4),
        D=2*Kj j ∧ SSNP.width D p ≤10 ∧
        SSNP.rho Theta ≤ ∏ k ∈ Finset.range (Kj j), Real.sqrt (1+(a k)^2) ∧
        ∀ Ibar x : ℝ, 0≤Ibar → x∈Set.Icc (0:ℝ) 1 →
          (fun i : Fin 4 => SSNP.netFun Theta
            (fun k=>vec4 Ibar 0 0 x (Fin.cast hin k)) (Fin.cast hout.symm i)) =
            vec4 Ibar (dyadicPositiveScan j a x (Kj j))
              (dyadicPositiveScan j (fun k=> -(a k)) x (Kj j)) x := by
      intro j a
      classical
      have hK : 0<Kj j := by unfold Kj; positivity
      choose p T hi ho hw hr hv using fun k : ℕ =>
        dyadic_max_block_ssnp j (k % Kj j) (Nat.mod_lt _ hK) (a k)
      let block : ℕ → (Σ D : ℕ, Σ p : ℕ→ℕ, SSNP.Representation D p) :=
        fun k=>⟨2,p k,T k⟩
      let L := (List.range (Kj j)).map block
      have hend : ∀ B∈L, B.2.1 0=4 ∧ B.2.1 (B.1+1)=4 := by
        intro B hB
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hB
        exact ⟨hi k,ho k⟩
      have hwide : ∀ B∈L, SSNP.width B.1 B.2.1≤10 := by
        intro B hB
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hB
        exact hw k
      have hne : L ≠ [] := by simp [L,List.map_eq_nil_iff,ne_of_gt hK]
      obtain ⟨D,p',Theta,hin,hout,hD,hwidth,hrho,hval⟩ := statopia_math_node_1486206162_ae6163a2 4 10 L hne hend hwide
      let step : (Fin 4→ℝ)→(Σ D : ℕ,Σ p : ℕ→ℕ,SSNP.Representation D p)→(Fin 4→ℝ) :=
        fun x B=>if h : B.2.1 0=4 ∧ B.2.1 (B.1+1)=4 then
          fun i=>SSNP.netFun B.2.2 (fun k=>x (Fin.cast h.1 k)) (Fin.cast h.2.symm i)
          else x
      have hstep : ∀ k, k<Kj j → ∀ Ibar P N x : ℝ,
          0≤Ibar → 0≤P → 0≤N → x∈Set.Icc (0:ℝ) 1 →
          step (vec4 Ibar P N x) (block k) =
          vec4 Ibar (max P (qplus j k (a k) x)) (max N (qminus j k (a k) x)) x := by
        intro k hk Ibar P N x hI hP hN hx
        have h := hv k Ibar P N x hP hN hI hx
        rw [Nat.mod_eq_of_lt hk] at h
        simpa only [step,block,dif_pos (show (p k 0=4 ∧ p k 3=4) from ⟨hi k,ho k⟩)] using h
      have hfold : ∀ n, n≤Kj j → ∀ Ibar x : ℝ, 0≤Ibar → x∈Set.Icc (0:ℝ) 1 →
          (((List.range n).map block).foldl step (vec4 Ibar 0 0 x)) =
          vec4 Ibar (dyadicPositiveScan j a x n) (dyadicPositiveScan j (fun k=> -(a k)) x n) x := by
        intro n
        induction n with
        | zero => intro hn Ibar x hI hx; rfl
        | succ n ih =>
          intro hn Ibar x hI hx
          rw [List.range_succ,List.map_append,List.foldl_append,ih (by omega) Ibar x hI hx]
          simp only [List.map_singleton,List.foldl_cons,List.foldl_nil]
          rw [hstep n (by omega) Ibar _ _ x hI
            (by rw [dyadic_positive_scan_sum]; exact Finset.sum_nonneg (fun _ _=>le_max_right _ _))
            (by rw [dyadic_positive_scan_sum]; exact Finset.sum_nonneg (fun _ _=>le_max_right _ _)) hx]
          rfl
      have hdepth : ∀ n, (((List.range n).map block).map (fun B=>B.1)).sum = 2*n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
            List.sum_singleton,block,ih]; omega
      have hprod : ∀ n, (((List.range n).map block).map (fun B=>SSNP.rho B.2.2)).prod ≤
          ∏ k∈Finset.range n, Real.sqrt (1+(a k)^2) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          simp only [List.range_succ,List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,
            Finset.prod_range_succ]
          apply mul_le_mul ih (hr n) ?_ (Finset.prod_nonneg (fun _ _=>Real.sqrt_nonneg _))
          exact Finset.prod_nonneg (fun _ _=>by unfold SSNP.ssnp; apply Real.sSup_nonneg; rintro v ⟨I,_,J,_,rfl⟩; exact norm_nonneg _)
      refine ⟨D,p',Theta,hin,hout,hD.trans (hdepth _),hwidth,hrho.trans (hprod _),?_⟩
      intro Ibar x hI hx
      funext i
      exact (hval (vec4 Ibar 0 0 x) i).trans (congrFun (hfold _ le_rfl Ibar x hI hx) i)
    have dyadic_level_reset_ssnp : ∀ (j : ℕ) (a : ℕ→ℝ) (delta : ℝ),
  ∃ (D : ℕ) (p : ℕ→ℕ) (Theta : SSNP.Representation D p)
        (hin : p 0=4) (hout : p (D+1)=4),
        D=2*Kj j ∧ SSNP.width D p≤10 ∧
        SSNP.rho Theta ≤ Real.sqrt (1+2*delta^2)*(∏k∈Finset.range (Kj j),Real.sqrt (1+(a k)^2)) ∧
        ∀ Ibar x : ℝ, 0≤Ibar → x∈Set.Icc (0:ℝ) 1 →
          (fun i:Fin 4=>SSNP.netFun Theta
            (fun k=>vec4 Ibar 0 0 x (Fin.cast hin k)) (Fin.cast hout.symm i)) =
            vec4 (Ibar+delta*(∑k∈Finset.range (Kj j),a k*max (taujk j k x) 0)) 0 0 x := by
      intro j a delta
      obtain ⟨D,p,T,hi,ho,hD,hw,hr,hf⟩ := dyadic_level_ssnp j a
      obtain ⟨R,hR,hRv⟩ := dyadic_reset_ssnp delta
      have hwidthR : SSNP.width 0 (fun _=>4)≤10 := by norm_num [SSNP.width]
      obtain ⟨p',T',hi',ho',hw',hf',hr'⟩ :=
        (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.paper_33e631f4510547698aa6a79a62f1e3ce).2.1
          D 0 p (fun _=>4) 10 10 T R hw hwidthR ho
      let hin : p' 0=4 := hi'.trans hi
      let hout : p' (D+1)=4 := ho'
      have hnn : 0≤SSNP.rho T := by
        unfold SSNP.rho
        apply Finset.prod_nonneg
        intro l hl
        unfold SSNP.ssnp
        apply Real.sSup_nonneg
        rintro v ⟨I,_,J,_,rfl⟩
        exact norm_nonneg _
      refine ⟨D,p',T',hin,hout,hD,by simpa using hw',
        hr'.trans (mul_le_mul hR hr hnn (Real.sqrt_nonneg _)),?_⟩
      intro Ibar x hI hx
      have hev := hf Ibar x hI hx
      have hmid : (fun k=>SSNP.netFun T
          (fun i=>vec4 Ibar 0 0 x (Fin.cast hin (Fin.cast hi'.symm i)))
          (Fin.cast ho.symm k)) =
          vec4 Ibar (dyadicPositiveScan j a x (Kj j))
            (dyadicPositiveScan j (fun k=> -(a k)) x (Kj j)) x := by
        convert hev using 1
      funext i
      have he := congrFun (hf' (fun k=>vec4 Ibar 0 0 x (Fin.cast hin k))) (Fin.cast hout.symm i)
      change SSNP.netFun T' (fun k=>vec4 Ibar 0 0 x (Fin.cast hin k)) (Fin.cast hout.symm i) = _
      rw [he,hmid,hRv]
      have hd := dyadic_scan_difference j a x (Kj j)
      have hindex : Fin.cast ho' (Fin.cast hout.symm i)=i := Fin.ext rfl
      rw [hindex]
      change vec4 (Ibar+delta*dyadicPositiveScan j a x (Kj j)-
          delta*dyadicPositiveScan j (fun k=> -(a k)) x (Kj j)) 0 0 x i = _
      have heq : Ibar+delta*dyadicPositiveScan j a x (Kj j)-
          delta*dyadicPositiveScan j (fun k=> -(a k)) x (Kj j) =
          Ibar+delta*(∑k∈Finset.range (Kj j),a k*max (taujk j k x) 0) := by
        rw [←hd]
        ring
      rw [heq]
    exact ⟨dyadic_level_ssnp,dyadic_level_reset_ssnp⟩
  /- @proof-region region.target-node.session.4ebc9ba534f7df4c end -/

end

end Statlib.Imported

