import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3418861964_c66976b6_0cea2ee8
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
theorem statopia_math_node_1390780488_50dabf10 : (∀ (x h t : ℝ), 0 ≤ h →
    max (t - x) 0 - 2 * max (t - (x + h / 2)) 0 + max (t - (x + h)) 0
      = max (h / 2 - |t - (x + h / 2)|) 0) ∧
(∀ (j k : ℕ) (x : ℝ),
max (taujk j k x) 0 = max (x-(k:ℝ)*hj j) 0-
      2*max (x-((k:ℝ)+1/2)*hj j) 0+max (x-((k:ℝ)+1)*hj j) 0) ∧
(∀ (f : (Fin 1→ℝ)→ℝ) (x : Fin 1→ℝ) (hx : x∈unitCube 1),
interp0 1 1 f x=f (fun _=>0)+(f (fun _=>1)-f (fun _=>0))*x 0) ∧
(∀ (f : (Fin 1→ℝ)→ℝ) (J : ℕ)
    (x : Fin 1→ℝ) (hx : x∈unitCube 1),
interp0 1 (2^J) f x=f (fun _=>0)+(f (fun _=>1)-f (fun _=>0))*x 0+
      ∑j∈Finset.range J,∑k∈Finset.range (Kj j),dyadicDetailCoeff f j k*max (taujk j k (x 0)) 0) ∧
(∀ (s : ℝ) (f : (Fin 1→ℝ)→ℝ)
    (hf : LNN.holderClass 1 s 1 f) (x : Fin 1→ℝ) (hx : x∈LNN.cube 1),
|f x|≤1) := by
  /- @proof-region region.target-node.session.e1871bad59477afa begin -/
    let ssnpFixedEval {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
        {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) : Fin n→ℝ :=
      fun i=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)
    have dyadic_tent_hinge_identity : ∀ (x h t : ℝ), 0 ≤ h →
      max (t - x) 0 - 2 * max (t - (x + h / 2)) 0 + max (t - (x + h)) 0
        = max (h / 2 - |t - (x + h / 2)|) 0 := by
      intro x h t hh
      rcases le_total t x with h1 | h1
      · have e1 : max (t - x) 0 = 0 := max_eq_right (by linarith)
        have e2 : max (t - (x + h / 2)) 0 = 0 := max_eq_right (by linarith)
        have e3 : max (t - (x + h)) 0 = 0 := max_eq_right (by linarith)
        have e4 : |t - (x + h / 2)| = -(t - (x + h / 2)) := abs_of_nonpos (by linarith)
        rw [e1, e2, e3, e4, max_eq_right (by linarith)]
        ring
      · rcases le_total t (x + h / 2) with h2 | h2
        · have e1 : max (t - x) 0 = t - x := max_eq_left (by linarith)
          have e2 : max (t - (x + h / 2)) 0 = 0 := max_eq_right (by linarith)
          have e3 : max (t - (x + h)) 0 = 0 := max_eq_right (by linarith)
          have e4 : |t - (x + h / 2)| = -(t - (x + h / 2)) := abs_of_nonpos (by linarith)
          rw [e1, e2, e3, e4, max_eq_left (by linarith)]
          ring
        · rcases le_total t (x + h) with h3 | h3
          · have e1 : max (t - x) 0 = t - x := max_eq_left (by linarith)
            have e2 : max (t - (x + h / 2)) 0 = t - (x + h / 2) := max_eq_left (by linarith)
            have e3 : max (t - (x + h)) 0 = 0 := max_eq_right (by linarith)
            have e4 : |t - (x + h / 2)| = t - (x + h / 2) := abs_of_nonneg (by linarith)
            rw [e1, e2, e3, e4, max_eq_left (by linarith)]
            ring
          · have e1 : max (t - x) 0 = t - x := max_eq_left (by linarith)
            have e2 : max (t - (x + h / 2)) 0 = t - (x + h / 2) := max_eq_left (by linarith)
            have e3 : max (t - (x + h)) 0 = t - (x + h) := max_eq_left (by linarith)
            have e4 : |t - (x + h / 2)| = t - (x + h / 2) := abs_of_nonneg (by linarith)
            rw [e1, e2, e3, e4, max_eq_right (by linarith)]
            ring
    have dyadic_tau_hinge : ∀ (j k : ℕ) (x : ℝ),
  max (taujk j k x) 0 = max (x-(k:ℝ)*hj j) 0-
        2*max (x-((k:ℝ)+1/2)*hj j) 0+max (x-((k:ℝ)+1)*hj j) 0 := by
      intro j k x
      have h := dyadic_tent_hinge_identity ((k:ℝ)*hj j) (hj j) x (by unfold hj Kj; positivity)
      have hm : ((k:ℝ)+1/2)*hj j=(k:ℝ)*hj j+hj j/2 := by ring
      have he : ((k:ℝ)+1)*hj j=(k:ℝ)*hj j+hj j := by ring
      simpa only [taujk,mjk,hm,he] using h.symm
    have interp0_one_affine : ∀ (f : (Fin 1→ℝ)→ℝ) (x : Fin 1→ℝ) (hx : x∈unitCube 1),
  interp0 1 1 f x=f (fun _=>0)+(f (fun _=>1)-f (fun _=>0))*x 0 := by
      intro f x hx
      classical
      have hpi : Fintype.piFinset (fun _:Fin 1=>Finset.range 2)=
          ({fun _:Fin 1=>0,fun _:Fin 1=>1}:Finset (Fin 1→ℕ)) := by
        ext t
        simp only [Fintype.mem_piFinset,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
        constructor
        · intro ht
          have ht0 := ht 0
          have hform : t=fun _=>t 0 := by ext i; exact congrArg t (Subsingleton.elim i 0)
          rcases (by omega : t 0=0 ∨ t 0=1) with h | h
          · exact Or.inl (hform.trans (by rw [h]))
          · exact Or.inr (hform.trans (by rw [h]))
        · rintro (rfl|rfl) <;> intro i <;> norm_num
      have hn : (fun _:Fin 1=>0)≠(fun _:Fin 1=>1:Fin 1→ℕ) := by
        intro h
        have := congrFun h 0
        norm_num at this
      have hx0 : 0≤x 0 := hx.1 0
      have hx1 : x 0≤1 := hx.2 0
      have hn' : (fun _:Fin 1=>0) ∉ ({fun _:Fin 1=>1}:Finset (Fin 1→ℕ)) := by simpa only [Finset.mem_singleton] using hn
      rw [interp0,hpi,Finset.sum_insert hn',Finset.sum_singleton]
      have hv0 : LNN.gridVertex 1 1 (fun _:Fin 1=>0)=(fun _:Fin 1=>0) := by ext i; simp [LNN.gridVertex]
      have hv1 : LNN.gridVertex 1 1 (fun _:Fin 1=>1)=(fun _:Fin 1=>1) := by ext i; simp [LNN.gridVertex]
      rw [hv0,hv1]
      simp [LNN.gridWeight,Fin.prod_univ_one,abs_of_nonneg hx0,
        abs_of_nonpos (by linarith : x 0-1≤0),max_eq_right (by linarith : 0≤1-x 0),max_eq_right hx0]
      ring
    have interp0_dyadic_tents : ∀ (f : (Fin 1→ℝ)→ℝ) (J : ℕ)
      (x : Fin 1→ℝ) (hx : x∈unitCube 1),
  interp0 1 (2^J) f x=f (fun _=>0)+(f (fun _=>1)-f (fun _=>0))*x 0+
        ∑j∈Finset.range J,∑k∈Finset.range (Kj j),dyadicDetailCoeff f j k*max (taujk j k (x 0)) 0 := by
      intro f J x hx
      induction J with
      | zero => simpa using interp0_one_affine f x hx
      | succ n ih =>
        have hK : 1≤2^n := by have h : 0<(2:ℕ)^n := pow_pos (by norm_num) n; omega
        have hs := statopia_math_node_3418861964_c66976b6 (2^n) hK f x hx
        simp only [Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv] at hs
        have ht : ∀k:ℕ,max (taujk n k (x ⟨0, Nat.zero_lt_one⟩)) 0=
          max (x ⟨0, Nat.zero_lt_one⟩-(k:ℝ)*(2^n:ℝ)⁻¹) 0-
            2*max (x ⟨0, Nat.zero_lt_one⟩-((k:ℝ)+1/2)*(2^n:ℝ)⁻¹) 0+
            max (x ⟨0, Nat.zero_lt_one⟩-((k:ℝ)+1)*(2^n:ℝ)⁻¹) 0 := by
          intro k
          simpa only [hj,Kj,Nat.cast_pow,Nat.cast_ofNat] using dyadic_tau_hinge n k (x ⟨0, Nat.zero_lt_one⟩)
        simp only [div_eq_mul_inv,one_mul] at ht hs
        simp_rw [←ht] at hs
        change interp0 1 (2*2^n) f x=interp0 1 (2^n) f x+
          ∑k∈Finset.range (Kj n),dyadicDetailCoeff f n k*max (taujk n k (x ⟨0, Nat.zero_lt_one⟩)) 0 at hs
        have hxzero : x ⟨0,Nat.zero_lt_one⟩=x 0 := congrArg x (Fin.ext rfl)
        simp only [hxzero] at hs
        have hp : 2^(n+1)=2*2^n := by rw [pow_succ,Nat.mul_comm]
        rw [hp,hs,ih,Finset.sum_range_succ]
        ring
    have univariate_holder_value_bound : ∀ (s : ℝ) (f : (Fin 1→ℝ)→ℝ)
      (hf : LNN.holderClass 1 s 1 f) (x : Fin 1→ℝ) (hx : x∈LNN.cube 1),
  |f x|≤1 := by
      intro s f hf x hx
      have h:=hf.2.1 (fun _=>0) (by simp) x hx
      simpa [LNN.multiDeriv,LNN.dirList,LNN.iterPartials] using h
    exact ⟨dyadic_tent_hinge_identity,dyadic_tau_hinge,interp0_one_affine,interp0_dyadic_tents,univariate_holder_value_bound⟩
  /- @proof-region region.target-node.session.e1871bad59477afa end -/

end

end Statlib.Imported

