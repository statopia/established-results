import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_4087059092_f769c11a_bacbf3dc
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_941bf1ae4dae4d2c9a97

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2926205744_38ed9f9d : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s) (B : ℝ) (hB : 0 < B) (f : (Fin d → ℝ) → ℝ)
    (hf : LNN.holderClass d s B f),
    PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.holderClass d s 1
      (fun x => f x / B) := by
  /- @proof-region region.target-node.session.3d97ca500840897e begin -/
  intro d hd s hs B hB f hf
  have hf' : LNN.holderClass d s B f := hf
  unfold LNN.holderClass at hf'
  obtain ⟨hC, hsup, hhold⟩ := hf'
  have hcube : PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.cube d = LNN.cube d := rfl
  have hsm : PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.smoothOrder s
      = Nat.ceil s - 1 := rfl
  have hmd : ∀ (w : Fin d → ℕ) (g : (Fin d → ℝ) → ℝ),
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.multiDeriv d
        (LNN.cube d) w g
      = PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.iterPartials d
          (LNN.cube d)
          (PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.dirList d w) g :=
    fun w g => rfl
  have hdir : ∀ (w : Fin d → ℕ),
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.dirList d w
      = (List.finRange d).flatMap (fun j => List.replicate (w j) j) := fun w => rfl
  have hpw : ∀ (j : Fin d) (g : (Fin d → ℝ) → ℝ),
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.partialWithin d
        (LNN.cube d) j g
      = LNN.partialWithin j (LNN.cube d) g := fun j g => rfl
  have hipf : ∀ (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.iterPartials d
        (LNN.cube d) l g
      = l.foldr (fun j acc => LNN.partialWithin j (LNN.cube d) acc) g := by
    intro l
    induction l with
    | nil => intro g; rfl
    | cons j js ih =>
      intro g
      rw [show PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.iterPartials d
            (LNN.cube d) (j :: js) g
          = PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.partialWithin d
              (LNN.cube d) j
              (PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.iterPartials d
                (LNN.cube d) js g)
          from rfl, hpw j, ih g]
      rfl
  have happ : ∀ (a b : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
      (a ++ b).foldr (fun j acc => LNN.partialWithin j (LNN.cube d) acc) g
      = a.foldr (fun j acc => LNN.partialWithin j (LNN.cube d) acc)
          (b.foldr (fun j acc => LNN.partialWithin j (LNN.cube d) acc) g) := by
    intro a
    induction a with
    | nil => intro b g; rfl
    | cons x xs ih =>
      intro b g
      rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih b g]
  have hrep : ∀ (n : ℕ) (j : Fin d) (g : (Fin d → ℝ) → ℝ),
      (List.replicate n j).foldr (fun j acc => LNN.partialWithin j (LNN.cube d) acc) g
      = ((LNN.partialWithin j (LNN.cube d))^[n]) g := by
    intro n
    induction n with
    | zero => intro j g; rfl
    | succ n ih =>
      intro j g
      rw [List.replicate_succ, List.foldr_cons, ih j g]
      rw [Function.iterate_succ_apply']
  have hbridge : ∀ (w : Fin d → ℕ) (g : (Fin d → ℝ) → ℝ),
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.multiDeriv d
        (LNN.cube d) w g = LNN.multiDeriv w (LNN.cube d) g := by
    intro w g
    have hflat : ∀ (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
        (l.flatMap (fun j => List.replicate (w j) j)).foldr
            (fun j acc => LNN.partialWithin j (LNN.cube d) acc) g
        = l.foldr (fun j acc => ((LNN.partialWithin j (LNN.cube d))^[w j]) acc) g := by
      intro l
      induction l with
      | nil => intro g; rfl
      | cons x xs ih =>
        intro g
        rw [List.flatMap_cons,
          happ (List.replicate (w x) x) (xs.flatMap (fun j => List.replicate (w j) j)) g,
          hrep (w x) x
            ((xs.flatMap (fun j => List.replicate (w j) j)).foldr
              (fun j acc => LNN.partialWithin j (LNN.cube d) acc) g),
          ih g]
        rfl
    calc PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.multiDeriv d
          (LNN.cube d) w g
        = PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.iterPartials d
            (LNN.cube d)
            (PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.dirList d w) g :=
          hmd w g
      _ = PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.iterPartials d
            (LNN.cube d)
            ((List.finRange d).flatMap (fun j => List.replicate (w j) j)) g := by rw [hdir w]
      _ = ((List.finRange d).flatMap (fun j => List.replicate (w j) j)).foldr
            (fun j acc => LNN.partialWithin j (LNN.cube d) acc) g := hipf _ g
      _ = (List.finRange d).foldr
            (fun j acc => ((LNN.partialWithin j (LNN.cube d))^[w j]) acc) g :=
          hflat (List.finRange d) g
      _ = LNN.multiDeriv w (LNN.cube d) g := rfl
  obtain ⟨hud, hpt⟩ := statopia_math_node_4087059092_f769c11a d hd
  have hstep : ∀ (k : Fin d) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ), x ∈ LNN.cube d →
      LNN.partialWithin k (LNN.cube d) (fun y => u y / B) x
        = LNN.partialWithin k (LNN.cube d) u x / B := by
    intro k u x hx
    have hlin : fderivWithin ℝ (fun y : Fin d → ℝ => B⁻¹ • u y) (LNN.cube d) x
        = B⁻¹ • fderivWithin ℝ u (LNN.cube d) x :=
      fderivWithin_const_smul_of_field (𝕜 := ℝ) (f := u) (s := LNN.cube d) (x := x) B⁻¹
        (hud.uniqueDiffWithinAt hx)
    have hfun : (fun y : Fin d → ℝ => u y / B) = fun y => B⁻¹ • u y := by
      funext y
      rw [smul_eq_mul, div_eq_inv_mul]
    calc LNN.partialWithin k (LNN.cube d) (fun y => u y / B) x
        = (fderivWithin ℝ (fun y => u y / B) (LNN.cube d) x) (LNN.stdBasis k) := rfl
      _ = (fderivWithin ℝ (fun y => B⁻¹ • u y) (LNN.cube d) x) (LNN.stdBasis k) := by rw [hfun]
      _ = (B⁻¹ • fderivWithin ℝ u (LNN.cube d) x) (LNN.stdBasis k) := by rw [hlin]
      _ = B⁻¹ * ((fderivWithin ℝ u (LNN.cube d) x) (LNN.stdBasis k)) := by
            rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
      _ = LNN.partialWithin k (LNN.cube d) u x / B := by
            rw [div_eq_inv_mul]
            rfl
  have hresp : ∀ (k : Fin d) (g h : (Fin d → ℝ) → ℝ), Set.EqOn g h (LNN.cube d) →
      ∀ x ∈ LNN.cube d, LNN.partialWithin k (LNN.cube d) g x
        = LNN.partialWithin k (LNN.cube d) h x := by
    intro k g h hgh x hx
    have hcongr : fderivWithin ℝ g (LNN.cube d) x = fderivWithin ℝ h (LNN.cube d) x :=
      fderivWithin_congr hgh (hgh hx)
    simp only [LNN.partialWithin, hcongr]
  have hresp_iter : ∀ (k : Fin d) (n : ℕ) (g h : (Fin d → ℝ) → ℝ),
      Set.EqOn g h (LNN.cube d) → ∀ x ∈ LNN.cube d,
        (((LNN.partialWithin k (LNN.cube d))^[n]) g) x
          = (((LNN.partialWithin k (LNN.cube d))^[n]) h) x := by
    intro k n
    induction n with
    | zero => intro g h hgh x hx; exact hgh hx
    | succ n ih =>
      intro g h hgh x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hresp k _ _ (ih g h hgh) x hx
  have hiter : ∀ (k : Fin d) (n : ℕ) (u : (Fin d → ℝ) → ℝ), ∀ x ∈ LNN.cube d,
      ((((LNN.partialWithin k (LNN.cube d))^[n]) (fun y => u y / B)) x)
        = ((((LNN.partialWithin k (LNN.cube d))^[n]) u) x) / B := by
    intro k n
    induction n with
    | zero => intro u x hx; rfl
    | succ n ih =>
      intro u x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [hresp k (((LNN.partialWithin k (LNN.cube d))^[n]) (fun y => u y / B))
        (fun y => (((LNN.partialWithin k (LNN.cube d))^[n]) u) y / B)
        (fun y hy => ih u y hy) x hx]
      exact hstep k (((LNN.partialWithin k (LNN.cube d))^[n]) u) x hx
  have hlist : ∀ (w : Fin d → ℕ) (l : List (Fin d)) (u : (Fin d → ℝ) → ℝ),
      ∀ x ∈ LNN.cube d,
      (l.foldr (fun k acc => ((LNN.partialWithin k (LNN.cube d))^[w k]) acc)
          (fun y => u y / B)) x
        = ((l.foldr (fun k acc => ((LNN.partialWithin k (LNN.cube d))^[w k]) acc) u) x) / B := by
    intro w l
    induction l with
    | nil => intro u x hx; rfl
    | cons k ks ih =>
      intro u x hx
      show (((LNN.partialWithin k (LNN.cube d))^[w k])
          (ks.foldr (fun k acc => ((LNN.partialWithin k (LNN.cube d))^[w k]) acc)
            (fun y => u y / B))) x
        = (((LNN.partialWithin k (LNN.cube d))^[w k])
          (ks.foldr (fun k acc => ((LNN.partialWithin k (LNN.cube d))^[w k]) acc) u)) x / B
      rw [hresp_iter k (w k)
        (ks.foldr (fun k acc => ((LNN.partialWithin k (LNN.cube d))^[w k]) acc)
          (fun y => u y / B))
        (fun y => (ks.foldr (fun k acc => ((LNN.partialWithin k (LNN.cube d))^[w k]) acc) u) y / B)
        (fun y hy => ih u y hy) x hx]
      exact hiter k (w k)
        (ks.foldr (fun k acc => ((LNN.partialWithin k (LNN.cube d))^[w k]) acc) u) x hx
  have hscale : ∀ (w : Fin d → ℕ) (x : Fin d → ℝ), x ∈ LNN.cube d →
      LNN.multiDeriv w (LNN.cube d) (fun y => f y / B) x
        = LNN.multiDeriv w (LNN.cube d) f x / B := by
    intro w x hx
    exact hlist w (List.finRange d) f x hx
  unfold PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.holderClass
  rw [hcube, hsm]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (fun x : Fin d → ℝ => f x / B) = fun x => B⁻¹ • f x := by
      funext x
      rw [smul_eq_mul, div_eq_inv_mul]
    rw [h1]
    exact hC.const_smul B⁻¹
  · intro w hw x hx
    have h1 : PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.multiDeriv d
        (LNN.cube d) w (fun y => f y / B) x = LNN.multiDeriv w (LNN.cube d) f x / B := by
      rw [hbridge w (fun y => f y / B), hscale w x hx]
    rw [h1, abs_div, abs_of_pos hB]
    have hle : |LNN.multiDeriv w (LNN.cube d) f x| ≤ B :=
      le_trans (hpt (Nat.ceil s - 1) f hC w hw x hx) (hsup w hw)
    calc |LNN.multiDeriv w (LNN.cube d) f x| / B
        = |LNN.multiDeriv w (LNN.cube d) f x| * B⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ B * B⁻¹ := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos.mpr hB))
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hB)
  · intro w hw x hx y hy hxy
    have h1 : PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.multiDeriv d
        (LNN.cube d) w (fun z => f z / B) x = LNN.multiDeriv w (LNN.cube d) f x / B := by
      rw [hbridge w (fun z => f z / B), hscale w x hx]
    have h2 : PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.multiDeriv d
        (LNN.cube d) w (fun z => f z / B) y = LNN.multiDeriv w (LNN.cube d) f y / B := by
      rw [hbridge w (fun z => f z / B), hscale w y hy]
    have hhold' := hhold w hw x hx y hy hxy
    rw [h1, h2]
    have hsub : LNN.multiDeriv w (LNN.cube d) f x / B - LNN.multiDeriv w (LNN.cube d) f y / B
        = (LNN.multiDeriv w (LNN.cube d) f x - LNN.multiDeriv w (LNN.cube d) f y) / B :=
      (sub_div _ _ _).symm
    rw [hsub, abs_div, abs_of_pos hB,
      show PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.euclidNorm = LNN.euclidNorm
        from rfl]
    calc |LNN.multiDeriv w (LNN.cube d) f x - LNN.multiDeriv w (LNN.cube d) f y| / B
        = |LNN.multiDeriv w (LNN.cube d) f x - LNN.multiDeriv w (LNN.cube d) f y| * B⁻¹ :=
          by rw [div_eq_mul_inv]
      _ ≤ (B * (LNN.euclidNorm (x - y)) ^ (s - ↑(Nat.ceil s - 1))) * B⁻¹ :=
          mul_le_mul_of_nonneg_right hhold' (le_of_lt (inv_pos.mpr hB))
      _ = (B * B⁻¹) * (LNN.euclidNorm (x - y)) ^ (s - ↑(Nat.ceil s - 1)) := by ring
      _ = 1 * (LNN.euclidNorm (x - y)) ^ (s - ↑(Nat.ceil s - 1)) := by
          rw [mul_inv_cancel₀ (ne_of_gt hB)]
  /- @proof-region region.target-node.session.3d97ca500840897e end -/

end Statlib.Imported

