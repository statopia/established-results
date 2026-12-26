import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem masked_subset_expected_norm_le_2b5c1f9e : ∀ {Ω : Type*} {ΩB : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩB]
    (P : Measure Ω) (Q : Measure ΩB) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n d : ℕ) (delta : ℝ) (eta : Fin n → Ω → Fin d → ℝ)
    (hdelta : 0 ≤ delta) (heta_meas : ∀ i : Fin n, Measurable (eta i))
    (heta_indep : iIndepFun eta P)
    (heta_centered : ∀ i : Fin n, (∫ ω : Ω, eta i ω ∂P) = 0)
    (heta_bound : ∀ i : Fin n, ∀ᵐ ω : Ω ∂P, ‖eta i ω‖ ≤ delta)
    (J : Finset (Fin n)) (B : Fin n → ΩB → ℝ)
    (hB_meas : ∀ i : Fin n, Measurable (B i))
    (hB_binary : ∀ (i : Fin n) (b : ΩB), B i b = 0 ∨ B i b = 1),
    (∫ pair : Ω × ΩB, ‖∑ i ∈ J, B i pair.2 • eta i pair.1‖ ∂(P.prod Q)) ≤
      (∫ ω : Ω, ‖∑ i : Fin n, eta i ω‖ ∂P) := by
  /- @proof-region region.target-node.session.8423831cff6ef90f begin -/
  classical
  intro Ω ΩB mΩ mΩB P Q _ _ n d delta eta hdelta heta_meas heta_indep
    heta_centered heta_bound J B hB_meas hB_binary
  have hEtaInt (i : Fin n) : Integrable (eta i) P :=
    Integrable.of_bound (heta_meas i).aestronglyMeasurable delta (heta_bound i)
  have hAdd (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
      (∫ ω, ‖∑ j ∈ S, eta j ω‖ ∂P) ≤
        ∫ ω, ‖∑ j ∈ insert i S, eta j ω‖ ∂P := by
    let A : Ω → Fin d → ℝ := ∑ j ∈ S, eta j
    have hInd : IndepFun A (eta i) P :=
      heta_indep.indepFun_finset_sum_of_notMem heta_meas hi
    let E := Fin d → ℝ
    have hAeq : A = fun ω => ∑ j ∈ S, eta j ω := by
      funext ω
      exact Finset.sum_apply ω S eta
    have hAm : Measurable A := by
      rw [hAeq]
      exact S.measurable_fun_sum fun j _ => heta_meas j
    have hAi : Integrable A P := by
      rw [hAeq]
      exact integrable_finset_sum S fun j _ => hEtaInt j
    have hLaw : P.map (fun ω => (A ω, eta i ω)) = (P.map A).prod (P.map (eta i)) :=
      (indepFun_iff_map_prod_eq_prod_map_map hAm.aemeasurable
        (heta_meas i).aemeasurable).mp hInd
    let F : E × E → ℝ := fun z => ‖z.1 + z.2‖
    have hFm : Measurable F := by
      dsimp [F]
      fun_prop
    have hPair : Measurable (fun ω => (A ω, eta i ω)) := by fun_prop
    have hFi : Integrable F ((P.map A).prod (P.map (eta i))) := by
      rw [← hLaw, integrable_map_measure hFm.aestronglyMeasurable hPair.aemeasurable]
      exact (hAi.add (hEtaInt i)).norm
    have hSlice (x : E) : ‖x‖ ≤ ∫ y, F (x, y) ∂P.map (eta i) := by
      have hm : Measurable (fun y : E => ‖x + y‖) := by fun_prop
      change ‖x‖ ≤ ∫ y, ‖x + y‖ ∂P.map (eta i)
      rw [integral_map (heta_meas i).aemeasurable hm.aestronglyMeasurable]
      have hc : (∫ ω, x + eta i ω ∂P) = x := by
        rw [integral_add (show Integrable (fun _ : Ω => x) P by fun_prop) (hEtaInt i),
          heta_centered i, add_zero]
        simp [integral_const]
      simpa only [hc] using
        (norm_integral_le_integral_norm (μ := P) (fun ω => x + eta i ω))
    have hNm : Measurable (fun x : E => ‖x‖) := by fun_prop
    have hNi : Integrable (fun x : E => ‖x‖) (P.map A) :=
      (integrable_map_measure hNm.aestronglyMeasurable hAm.aemeasurable).mpr hAi.norm
    have hLe := integral_mono hNi hFi.integral_prod_left hSlice
    rw [integral_map hAm.aemeasurable hNm.aestronglyMeasurable,
      ← integral_prod F hFi, ← hLaw, integral_map hPair.aemeasurable hFm.aestronglyMeasurable] at hLe
    simpa only [F, A, Finset.sum_apply, Finset.sum_insert hi, add_comm] using hLe
  have hSubset (S : Finset (Fin n)) :
      (∫ ω, ‖∑ j ∈ S, eta j ω‖ ∂P) ≤ ∫ ω, ‖∑ j, eta j ω‖ ∂P := by
    have hUnion (T : Finset (Fin n)) (hT : ∀ i ∈ T, i ∉ S) :
        (∫ ω, ‖∑ j ∈ S, eta j ω‖ ∂P) ≤ ∫ ω, ‖∑ j ∈ T ∪ S, eta j ω‖ ∂P := by
      induction T using Finset.induction with
      | empty => simp
      | insert i T hi ih =>
        have hiS : i ∉ S := hT i (by simp)
        have hTS : ∀ j ∈ T, j ∉ S := fun j hj => hT j (by simp [hj])
        have hiTS : i ∉ T ∪ S := by simp [hi, hiS]
        have hEq : insert i T ∪ S = insert i (T ∪ S) := by
          ext j
          simp
        rw [hEq]
        exact (ih hTS).trans (hAdd (T ∪ S) i hiTS)
    have hT : ∀ i ∈ Finset.univ \ S, i ∉ S := by
      intro i hi
      simpa using hi
    simpa only [Finset.sdiff_union_of_subset (show S ⊆ Finset.univ by simp)] using
      hUnion (Finset.univ \ S) hT
  let G : Ω × ΩB → ℝ := fun z => ‖∑ i ∈ J, B i z.2 • eta i z.1‖
  have hGi : Integrable G (P.prod Q) := by
    have hTerm (i : Fin n) : Integrable (fun z : Ω × ΩB => B i z.2 • eta i z.1) (P.prod Q) := by
      have hm : Measurable (fun z : Ω × ΩB => B i z.2 • eta i z.1) := by
        have hm₁ := heta_meas i
        have hm₂ := hB_meas i
        fun_prop
      exact ((hEtaInt i).comp_fst Q).norm.mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          rcases hB_binary i z.2 with h | h
          · simp [h]
          · simp [h])
    exact (integrable_finset_sum J fun i _ => hTerm i).norm
  let C : ℝ := ∫ ω, ‖∑ j, eta j ω‖ ∂P
  have hEach (b : ΩB) : (∫ ω, G (ω, b) ∂P) ≤ C := by
    let S := J.filter fun i => B i b = 1
    have hEq (ω : Ω) : (∑ i ∈ J, B i b • eta i ω) = ∑ i ∈ S, eta i ω := by
      dsimp [S]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rcases hB_binary i b with h | h
      · simp [h]
      · simp [h]
    simpa only [C, G, hEq] using hSubset S
  change (∫ z, G z ∂(P.prod Q)) ≤ C
  rw [integral_prod_symm G hGi]
  calc
    (∫ b, ∫ ω, G (ω, b) ∂P ∂Q) ≤ ∫ _ : ΩB, C ∂Q :=
      integral_mono hGi.integral_prod_right (integrable_const C) hEach
    _ = C := by simp [integral_const]
  /- @proof-region region.target-node.session.8423831cff6ef90f end -/

end Statlib.Imported

