import Statlib.HighDim.MatrixCompletion.TangentRankoneVectorization
import Lean
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Vocabulary
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Base

namespace PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Theorem21 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Theorem21))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported.Theorem21
open Theorem21
open TopologicalSpace

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Theorem21 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Theorem21))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported.Theorem21

set_option autoImplicit false in
theorem measurable_section_fin_matrix_closed_box_c29b3cef : ∀ (n : ℕ) {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (R : Set (X × Matrix (Fin n) (Fin n) ℝ)) (hClosed : IsClosed R)
    (hFeasible : ∀ x : X, ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j : Fin n, Q i j ∈ Set.Icc (-1 : ℝ) 1) ∧ (x, Q) ∈ R),
    ∃ q : X → Matrix (Fin n) (Fin n) ℝ, Measurable q ∧
      ∀ x : X, (∀ i j : Fin n, q x i j ∈ Set.Icc (-1 : ℝ) 1) ∧ (x, q x) ∈ R := by
  /- @proof-region region.target-node.session.f45bd2c09e520ac3 begin -/
  classical
  intro n X _ _ _ _ R hClosed hFeasible
  let M := Matrix (Fin n) (Fin n) ℝ
  let K : Set M := {Q | ∀ i j : Fin n, Q i j ∈ Set.Icc (-1 : ℝ) 1}
  have hK : IsCompact K := by
    change IsCompact {Q : Fin n → Fin n → ℝ | ∀ i j, Q i j ∈ Set.Icc (-1 : ℝ) 1}
    have hRow : IsCompact (Set.univ.pi (fun _ : Fin n => Set.Icc (-1 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hBox : IsCompact (Set.univ.pi
        (fun _ : Fin n => Set.univ.pi (fun _ : Fin n => Set.Icc (-1 : ℝ) 1))) :=
      isCompact_univ_pi (fun _ : Fin n => hRow)
    convert hBox using 1
    ext Q
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hC (i j : Fin n) : Continuous (fun Q : M => Q i j) := continuous_apply_apply i j
  have hFeas (x : X) : ∃ Q : K, (x, (Q : M)) ∈ R := by
    obtain ⟨Q, hQ, hR⟩ := hFeasible x
    exact ⟨⟨Q, hQ⟩, hR⟩
  have hSelect (s : Finset (Fin n × Fin n)) :
      ∃ a : X → M, Measurable a ∧ ∀ x, ∃ Q : K,
        (x, (Q : M)) ∈ R ∧ ∀ c ∈ s, (Q : M) c.1 c.2 = a x c.1 c.2 := by
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨fun _ => 0, measurable_const, fun x => ?_⟩
        obtain ⟨Q, hQ⟩ := hFeas x
        exact ⟨Q, hQ, by simp⟩
    | insert d s hd ih =>
        obtain ⟨a, ha, hA⟩ := ih
        let T : Set ((X × M) × K) :=
          {z | (z.1.1, (z.2 : M)) ∈ R ∧
            ∀ c ∈ s, (z.2 : M) c.1 c.2 = z.1.2 c.1 c.2}
        have hT : IsClosed T := by
          have h₁ : Continuous (fun z : (X × M) × K => (z.1.1, (z.2 : M))) :=
            (continuous_fst.comp continuous_fst).prodMk
              (continuous_subtype_val.comp continuous_snd)
          have h₂ (c : Fin n × Fin n) : IsClosed
              {z : (X × M) × K | (z.2 : M) c.1 c.2 = z.1.2 c.1 c.2} :=
            isClosed_eq ((hC c.1 c.2).comp (continuous_subtype_val.comp continuous_snd))
              ((hC c.1 c.2).comp (continuous_snd.comp continuous_fst))
          convert (hClosed.preimage h₁).inter
            (isClosed_iInter (fun c : s => h₂ c.val)) using 1
          ext z
          simp [T]
        let F (x : X) : Set K := (fun Q => ((x, a x), Q)) ⁻¹' T
        let g (Q : K) : ℝ := (Q : M) d.1 d.2
        have hg : Continuous g := (hC d.1 d.2).comp continuous_subtype_val
        have hmin (x : X) : ∃ Q ∈ F x, IsMinOn g (F x) Q := by
          have hFc : IsClosed (F x) := hT.preimage (continuous_const.prodMk continuous_id)
          obtain ⟨Q, hQ, hcoord⟩ := hA x
          exact hFc.isCompact.exists_isMinOn ⟨Q, hQ, hcoord⟩ hg.continuousOn
        choose Q hQ hLeast using hmin
        let b : X → ℝ := fun x => g (Q x)
        have hb : Measurable b := by
          apply measurable_of_Iic
          intro t
          let U : Set ((X × M) × K) := T ∩ {z | g z.2 ≤ t}
          have hU : IsClosed U := hT.inter (isClosed_le (hg.comp continuous_snd) continuous_const)
          have hp : IsClosed (Prod.fst '' U) := isClosedMap_fst_of_compactSpace U hU
          have heq : b ⁻¹' Set.Iic t = (fun x => (x, a x)) ⁻¹' (Prod.fst '' U) := by
            ext x
            constructor
            · intro hx
              exact ⟨((x, a x), Q x), ⟨hQ x, hx⟩, rfl⟩
            · rintro ⟨⟨p, W⟩, ⟨hW, ht⟩, hpW⟩
              change p = (x, a x) at hpW
              subst p
              change g W ≤ t at ht
              change b x ≤ t
              exact (show b x ≤ g W from hLeast x (show W ∈ F x from hW)).trans ht
          rw [heq]
          exact hp.measurableSet.preimage (measurable_id.prodMk ha)
        let a' (x : X) : M := fun i j => if (i, j) = d then b x else a x i j
        have ha' : Measurable a' := by
          apply measurable_pi_iff.mpr
          intro i
          apply measurable_pi_iff.mpr
          intro j
          by_cases h : (i, j) = d
          · simpa [a', h] using hb
          · simpa [a', h] using (measurable_pi_iff.mp (measurable_pi_iff.mp ha i) j)
        refine ⟨a', ha', fun x => ⟨Q x, (hQ x).1, ?_⟩⟩
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · simp [a', b, g]
        · have hcd : c ≠ d := fun h => hd (h ▸ hc)
          simpa [a', hcd] using (hQ x).2 c hc
  obtain ⟨a, ha, hA⟩ := hSelect Finset.univ
  refine ⟨a, ha, fun x => ?_⟩
  obtain ⟨Q, hQ, hcoord⟩ := hA x
  have hEq : (Q : M) = a x := by
    funext i j
    exact hcoord (i, j) (by simp)
  rw [← hEq]
  exact ⟨Q.property, hQ⟩
  /- @proof-region region.target-node.session.f45bd2c09e520ac3 end -/

end Statlib.Imported

