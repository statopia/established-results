import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_3167624159_c5dcb570_e98e4f32
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_4087059092_f769c11a_bacbf3dc
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_1c32c16b8c6f451dadb7
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_941bf1ae4dae4d2c9a97
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_a560fb48608b4fa9877f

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
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2065202925_8f83fef0 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (B : ℝ) (hB : 0 < B) (g : (Fin d → ℝ) → ℝ) (hg : LNN.holderClass d s B g)
    (J : ℕ) (hJ : 1 ≤ J),
    LNN.holderClass d s 1 (fun z => g z / B) ∧
      ∀ x : Fin d → ℝ, x ∈ LNN.cube d →
        (∑ τ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range ((2 ^ J) + 1)),
            LNN.gridWeight d (2 ^ J) τ x *
              (∑ α ∈ (Fintype.piFinset (fun _ : Fin d =>
                    Finset.range (Nat.ceil s - 1 + 1))).filter
                  (fun α => (∑ j, α j) ≤ Nat.ceil s - 1),
                (LNN.multiDeriv α (LNN.cube d) (fun z => g z / B)
                      (LNN.gridVertex d (2 ^ J) τ) /
                    (∏ j, (Nat.factorial (α j) : ℝ))) *
                  (∏ j, (x j - LNN.gridVertex d (2 ^ J) τ j) ^ (α j))))
          = PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.interp0
              d (2 ^ J) (fun z => g z / B) x
            + (∑ r ∈ Finset.Icc 1 (min (Nat.ceil s - 1) d),
                PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.TKr
                  r (2 ^ J) (fun z => g z / B) x)
            + (∑ α ∈ (Fintype.piFinset (fun _ : Fin d =>
                    Finset.range (Nat.ceil s - 1 + 1))).filter
                  (fun α => d + 1 ≤ ∑ j, α j ∧ ∑ j, α j ≤ Nat.ceil s - 1),
                PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.TKalpha
                  (2 ^ J) (fun z => g z / B) α x) := by
  /- @proof-region region.target-node.session.30c559be8a222a24 begin -/
  intro d hd s hs B hB g hg J hJ
  constructor
  · unfold LNN.holderClass at hg ⊢
    dsimp only at hg ⊢
    obtain ⟨hg1, hg2, hg3⟩ := hg
    have hUDall : UniqueDiffOn ℝ (LNN.cube d) := by
      unfold LNN.cube
      exact UniqueDiffOn.pi (I := Set.univ) (s := fun _ : Fin d => Set.Icc (0 : ℝ) 1)
        (fun i _ => uniqueDiffOn_Icc zero_lt_one)
    have hUD : ∀ x ∈ LNN.cube d, UniqueDiffWithinAt ℝ (LNN.cube d) x :=
      fun x hx => hUDall.uniqueDiffWithinAt hx
    have hEqOn_step : ∀ (k : Fin d) {φ ψ : (Fin d → ℝ) → ℝ},
        Set.EqOn φ ψ (LNN.cube d) →
        Set.EqOn (LNN.partialWithin k (LNN.cube d) φ)
          (LNN.partialWithin k (LNN.cube d) ψ) (LNN.cube d) := by
      intro k φ ψ hφψ x hx
      have hev : φ =ᶠ[nhdsWithin x (LNN.cube d)] ψ := by
        filter_upwards [self_mem_nhdsWithin] with y hy using hφψ hy
      have hfd : fderivWithin ℝ φ (LNN.cube d) x = fderivWithin ℝ ψ (LNN.cube d) x :=
        hev.fderivWithin_eq (hφψ hx)
      exact congrArg (fun (L : (Fin d → ℝ) →L[ℝ] ℝ) => L (stdBasis k)) hfd
    have hstep_scale : ∀ (k : Fin d) (φ : (Fin d → ℝ) → ℝ),
        Set.EqOn (LNN.partialWithin k (LNN.cube d) (B⁻¹ • φ))
          (fun x => B⁻¹ * LNN.partialWithin k (LNN.cube d) φ x) (LNN.cube d) := by
      intro k φ x hx
      simp only [LNN.partialWithin]
      rw [fderivWithin_const_smul_field (B⁻¹) (hUD x hx), ContinuousLinearMap.smul_apply,
        smul_eq_mul]
    have hiter_preserves : ∀ (k : Fin d) (n : ℕ) {φ ψ : (Fin d → ℝ) → ℝ},
        Set.EqOn φ ψ (LNN.cube d) →
        Set.EqOn ((LNN.partialWithin k (LNN.cube d))^[n] φ)
          ((LNN.partialWithin k (LNN.cube d))^[n] ψ) (LNN.cube d) := by
      intro k n
      induction n with
      | zero => intro φ ψ h; simpa using h
      | succ n ih =>
        intro φ ψ h
        simp only [Function.iterate_succ, Function.comp_apply]
        exact ih (hEqOn_step k h)
    have hiter_scale : ∀ (k : Fin d) (n : ℕ) (φ : (Fin d → ℝ) → ℝ),
        Set.EqOn ((LNN.partialWithin k (LNN.cube d))^[n] (B⁻¹ • φ))
          (fun x => B⁻¹ * ((LNN.partialWithin k (LNN.cube d))^[n] φ) x) (LNN.cube d) := by
      intro k n
      induction n with
      | zero => intro φ x hx; simp [Pi.smul_apply, smul_eq_mul]
      | succ n ih =>
        intro φ x hx
        simp only [Function.iterate_succ, Function.comp_apply]
        have hstep' : Set.EqOn (LNN.partialWithin k (LNN.cube d) (B⁻¹ • φ))
            (B⁻¹ • (LNN.partialWithin k (LNN.cube d) φ)) (LNN.cube d) := by
          intro y hy
          have := hstep_scale k φ hy
          simpa only [Pi.smul_apply, smul_eq_mul] using this
        exact (hiter_preserves k n hstep' hx).trans
          (ih (LNN.partialWithin k (LNN.cube d) φ) hx)
    have hfold : ∀ (w : Fin d → ℕ) (L : List (Fin d)) (φ : (Fin d → ℝ) → ℝ),
        Set.EqOn (L.foldr (fun k g => ((LNN.partialWithin k (LNN.cube d))^[w k]) g) (B⁻¹ • φ))
          (fun x => B⁻¹ * (L.foldr (fun k g => ((LNN.partialWithin k (LNN.cube d))^[w k]) g) φ) x)
          (LNN.cube d) := by
      intro w L
      induction L with
      | nil => intro φ x hx; simp [Pi.smul_apply, smul_eq_mul]
      | cons k L' ih =>
        intro φ x hx
        have ih' : Set.EqOn (L'.foldr (fun k g => ((LNN.partialWithin k (LNN.cube d))^[w k]) g) (B⁻¹ • φ))
            (B⁻¹ • (L'.foldr (fun k g => ((LNN.partialWithin k (LNN.cube d))^[w k]) g) φ)) (LNN.cube d) := by
          intro y hy
          have := ih φ hy
          simpa only [Pi.smul_apply, smul_eq_mul] using this
        exact (hiter_preserves k (w k) ih' hx).trans
          (hiter_scale k (w k) (L'.foldr (fun k g => ((LNN.partialWithin k (LNN.cube d))^[w k]) g) φ) hx)
    have hscale : ∀ (w : Fin d → ℕ),
        Set.EqOn (LNN.multiDeriv w (LNN.cube d) (fun z => g z / B))
          (fun x => B⁻¹ * LNN.multiDeriv w (LNN.cube d) g x) (LNN.cube d) := by
      intro w
      have hγ : (fun z => g z / B) = (B⁻¹ • g) := by
        funext z
        rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rw [hγ]
      have hfw := hfold w (List.finRange d) g
      simpa only [LNN.multiDeriv] using hfw
    refine ⟨hg1.div_const B, ?_, ?_⟩
    · intro w hw
      have hbound : ∀ x ∈ LNN.cube d,
          |LNN.multiDeriv w (LNN.cube d) (fun z => g z / B) x| ≤ 1 := by
        intro x hx
        have hpoint := (statopia_math_node_4087059092_f769c11a d hd).2 (Nat.ceil s - 1) g hg1 w hw x hx
        have hleB : |LNN.multiDeriv w (LNN.cube d) g x| ≤ B := le_trans hpoint (hg2 w hw)
        have hBinv : 0 < B⁻¹ := inv_pos.mpr hB
        have hxs : LNN.multiDeriv w (LNN.cube d) (fun z => g z / B) x
            = B⁻¹ * LNN.multiDeriv w (LNN.cube d) g x := by
          simpa using hscale w hx
        rw [hxs, abs_mul, abs_of_pos hBinv]
        calc B⁻¹ * |LNN.multiDeriv w (LNN.cube d) g x| ≤ B⁻¹ * B :=
              mul_le_mul_of_nonneg_left hleB (le_of_lt hBinv)
          _ = 1 := by rw [inv_mul_cancel₀ (ne_of_gt hB)]
      unfold LNN.supNormOn
      apply Real.sSup_le
      · intro y hy
        obtain ⟨x, hx, hxy⟩ := hy
        rw [← hxy]
        exact hbound x hx
      · exact zero_le_one
    · intro w hw x hx y hy hne
      have hg3' := hg3 w hw x hx y hy hne
      have hBinv : 0 < B⁻¹ := inv_pos.mpr hB
      rw [hscale w hx, hscale w hy]
      calc |B⁻¹ * LNN.multiDeriv w (LNN.cube d) g x - B⁻¹ * LNN.multiDeriv w (LNN.cube d) g y|
          = |B⁻¹| * |LNN.multiDeriv w (LNN.cube d) g x - LNN.multiDeriv w (LNN.cube d) g y| := by
              rw [← abs_mul, mul_sub]
          _ = B⁻¹ * |LNN.multiDeriv w (LNN.cube d) g x - LNN.multiDeriv w (LNN.cube d) g y| := by
              rw [abs_of_pos hBinv]
          _ ≤ B⁻¹ * (B * (LNN.euclidNorm (x - y)) ^ (s - ↑(Nat.ceil s - 1))) :=
              mul_le_mul_of_nonneg_left hg3' (le_of_lt hBinv)
          _ = 1 * (LNN.euclidNorm (x - y)) ^ (s - ↑(Nat.ceil s - 1)) := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hB), one_mul]
  · intro x hx
    exact statopia_math_node_3167624159_c5dcb570 d hd s hs B hB g hg J hJ x hx
  /- @proof-region region.target-node.session.30c559be8a222a24 end -/

end Statlib.Imported

