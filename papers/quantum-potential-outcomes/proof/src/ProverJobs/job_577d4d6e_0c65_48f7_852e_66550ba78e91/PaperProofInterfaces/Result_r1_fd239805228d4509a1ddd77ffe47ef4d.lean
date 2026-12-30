import Lean
import ProverJobs.job_paper_3f9958a560764a4d9e6b23ad90f922ac.Vocabulary
import ProverJobs.job_paper_3f9958a560764a4d9e6b23ad90f922ac.ProvedNodes
import ProverJobs.job_paper_3f9958a560764a4d9e6b23ad90f922ac.Base

namespace PaperProofTasks.job_paper_3f9958a560764a4d9e6b23ad90f922ac

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumInterior then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumInterior))
open _root_.PaperProofTasks.job_paper_3f9958a560764a4d9e6b23ad90f922ac.Statlib.Imported.QuantumInterior

lemma paper_3f9958a560764a4d9e6b23ad90f922ac {d m : ℕ} {S R : Type*} [Fintype S] [Fintype R]
    {Y : R → Type*} [∀ r : R, Fintype (Y r)]
    (G : Set (S × R)) (s : S) (hs : (settings G s).Nonempty)
    (M : (r : R) → POVM d (Y r))
    (E : Fin m → Square d) (hE : ∀ j : Fin m, E j ∈ availableEffects G s M)
    (hIndependent : LinearIndependent ℝ (withIdentity E))
    (hSpan : Submodule.span ℝ (Set.range (withIdentity E)) = measurementSpan G s M)
    (F : Square d) (hF : F.IsHermitian)
    (p : Fin m → ℝ) (hp : p ∈ measurementMap E '' densityStates d) :
    (lowerBound E F p = upperBound E F p ↔
      ∀ H : Square d, H ∈ Submodule.span ℝ (compatibleDifferences E p) →
        response F H = 0) ∧
    (lowerBound E F p = upperBound E F p ↔
      ∀ (rho1 rho2 : Square d), rho1 ∈ compatibleStates E p → rho2 ∈ compatibleStates E p →
        response F (rho1 - rho2) = 0)
:= by
  /- @proof-region region.root.78585196e514 begin -/
  have hcont (A : Square d) : Continuous (response A) := by
    have hm : Continuous (fun X : Square d => A * X) :=
      continuous_const.matrix_mul continuous_id
    exact Complex.continuous_re.comp hm.matrix_trace
  have hmeas : Continuous (measurementMap E) := by
    exact continuous_pi (fun j => hcont (E j))
  have hc : IsCompact (compatibleStates E p) := by
    change IsCompact (densityStates d ∩ (measurementMap E ⁻¹' {p}))
    exact (density_states_compact_827c3a88 d).inter_right
      (isClosed_singleton.preimage hmeas)
  let T : Set ℝ := response F '' compatibleStates E p
  have ht : IsCompact T := hc.image (hcont F)
  obtain ⟨rho0, hrho0, hp0⟩ := hp
  have h0 : rho0 ∈ compatibleStates E p := ⟨hrho0, hp0⟩
  have hbounds (rho : Square d) (hr : rho ∈ compatibleStates E p) :
      lowerBound E F p ≤ response F rho ∧ response F rho ≤ upperBound E F p := by
    have hrT : response F rho ∈ T := ⟨rho, hr, rfl⟩
    exact ⟨csInf_le ht.bddBelow hrT, le_csSup ht.bddAbove hrT⟩
  let f : Square d →ₗ[ℝ] ℝ :=
    { toFun := response F
      map_add' := by
        intro X Z
        simp only [response, mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := by
        intro a X
        simp only [response, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re]
        rfl }
  have hsub (X Z : Square d) : response F (X - Z) = response F X - response F Z :=
    f.map_sub X Z
  have hdiff : lowerBound E F p = upperBound E F p ↔
      ∀ X Z : Square d, X ∈ compatibleStates E p → Z ∈ compatibleStates E p →
        response F (X - Z) = 0 := by
    constructor
    · intro heq X Z hX hZ
      rw [hsub, sub_eq_zero]
      apply le_antisymm
      · exact (hbounds X hX).2.trans (heq ▸ (hbounds Z hZ).1)
      · exact (hbounds Z hZ).2.trans (heq ▸ (hbounds X hX).1)
    · intro hz
      have hT : T = {response F rho0} := by
        ext x
        constructor
        · rintro ⟨X, hX, rfl⟩
          have h := hz X rho0 hX h0
          rw [hsub, sub_eq_zero] at h
          exact h
        · intro hx
          change x = response F rho0 at hx
          subst x
          exact ⟨rho0, h0, rfl⟩
      change sInf T = sSup T
      rw [hT, csInf_singleton, csSup_singleton]
  have hspan :
      (∀ X Z : Square d, X ∈ compatibleStates E p → Z ∈ compatibleStates E p →
        response F (X - Z) = 0) ↔
      ∀ H ∈ Submodule.span ℝ (compatibleDifferences E p), response F H = 0 := by
    constructor
    · intro hz
      have hk : Submodule.span ℝ (compatibleDifferences E p) ≤ f.ker := by
        apply Submodule.span_le.mpr
        rintro H ⟨X, Z, hX, hZ, rfl⟩
        exact LinearMap.mem_ker.mpr (hz X Z hX hZ)
      intro H hH
      exact LinearMap.mem_ker.mp (hk hH)
    · intro hz X Z hX hZ
      have hgen : X - Z ∈ compatibleDifferences E p := ⟨X, Z, hX, hZ, rfl⟩
      exact hz _ (Submodule.subset_span hgen)
  exact ⟨hdiff.trans hspan, hdiff⟩
  /- @proof-region region.root.78585196e514 end -/

end Statlib.Imported

