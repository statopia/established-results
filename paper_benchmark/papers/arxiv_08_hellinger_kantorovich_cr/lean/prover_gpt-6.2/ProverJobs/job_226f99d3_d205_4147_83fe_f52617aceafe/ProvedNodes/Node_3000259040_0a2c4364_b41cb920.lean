import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe

open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem hk_uniform_convolution_quadrature_0a2c4364 : ∀ {d n : ℕ} (hn : 0 < n)
    (G Phi : HKSample d n → ℝ) (D : HKSample d n → (HKSample d n →L[ℝ] ℝ))
    (hG_cont : Continuous G) (hG_comp : HasCompactSupport G)
    (hPhi_cont : Continuous Phi) (hPhi_comp : HasCompactSupport Phi)
    (hD_cont : Continuous D) (hD_comp : HasCompactSupport D)
    (eta : ℝ) (heta : 0 < eta),
    let m : Measure (HKSample d n) := hkIIDLaw n (volume : Measure (HKSpace d))
    ∃ (N : ℕ) (z : Fin N → HKSample d n) (c : Fin N → ℝ),
      ∀ x : HKSample d n,
        |(∑ a : Fin N, c a * Phi (x - z a)) -
          (∫ y : HKSample d n, G y * Phi (x - y) ∂m)| ≤ eta ∧
        ‖(∑ a : Fin N, c a • D (x - z a)) -
          (∫ y : HKSample d n, G y • D (x - y) ∂m)‖ ≤ eta := by
  /- @proof-region region.target-node.session.a3b7ab28d34f43e7 begin -/
  classical
  intro d n hn G Phi D hG_cont hG_comp hPhi_cont hPhi_comp hD_cont hD_comp eta heta
  let X := HKSample d n
  let m : Measure X := hkIIDLaw n (volume : Measure (HKSpace d))
  change ∃ (N : ℕ) (z : Fin N → X) (c : Fin N → ℝ), ∀ x : X, _ ∧ _
  letI : IsFiniteMeasureOnCompacts m := by
    dsimp [m, hkIIDLaw, X]
    infer_instance
  let Q : Set X := tsupport G
  have hQc : IsCompact Q := hG_comp
  have hQm : MeasurableSet Q := hQc.isClosed.measurableSet
  have hQfin : m Q < ⊤ := hQc.measure_lt_top
  obtain ⟨B, hB⟩ := hG_comp.exists_bound_of_continuous hG_cont
  have hBp : 0 < max B 0 + 1 := by positivity
  let e : ℝ := eta / ((m.real Q + 1) * (max B 0 + 1))
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.uniformContinuous_iff.mp
    (hPhi_comp.uniformContinuous_of_continuous hPhi_cont) e he
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.uniformContinuous_iff.mp
    (hD_comp.uniformContinuous_of_continuous hD_cont) e he
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hcover : Q ⊆ ⋃ z : X, Metric.ball z r := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, by simpa using hr⟩
  obtain ⟨t, ht⟩ := hQc.elim_finite_subcover (fun z => Metric.ball z r)
    (fun _ => Metric.isOpen_ball) hcover
  let z : Fin t.card → X := fun a => (t.equivFin.symm a : X)
  have hz : ∀ y ∈ Q, ∃ a : Fin t.card, y ∈ Metric.ball (z a) r := by
    intro y hy
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (ht hy)
    obtain ⟨hwt, hwy⟩ := Set.mem_iUnion.mp hw
    refine ⟨t.equivFin ⟨w, hwt⟩, ?_⟩
    simpa [z] using hwy
  let A : Fin t.card → Set X := fun a =>
    (Q ∩ Metric.ball (z a) r) \ (⋃ b : Fin t.card, ⋃ _ : b < a, Metric.ball (z b) r)
  have hAm : ∀ a, MeasurableSet (A a) := by
    intro a
    exact (hQm.inter Metric.isOpen_ball.measurableSet).diff
      (MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
        Metric.isOpen_ball.measurableSet)
  have hAcover : (⋃ a, A a) = Q := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hy
      exact ha.1.1
    · intro hy
      let s := Finset.univ.filter (fun a : Fin t.card => y ∈ Metric.ball (z a) r)
      have hs : s.Nonempty := by
        obtain ⟨a, ha⟩ := hz y hy
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
      let a := s.min' hs
      have ha : a ∈ s := s.min'_mem hs
      refine Set.mem_iUnion.mpr ⟨a, ⟨⟨hy, (Finset.mem_filter.mp ha).2⟩, ?_⟩⟩
      intro h
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp h
      obtain ⟨hba, hby⟩ := Set.mem_iUnion.mp hb
      have hbs : b ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hby⟩
      exact (not_lt_of_ge (s.min'_le b hbs)) hba
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro y ha hb
    rcases lt_or_gt_of_ne hab with h | h
    · exact hb.2 (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨h, ha.1.2⟩⟩)
    · exact ha.2 (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨h, hb.1.2⟩⟩)
  have hAfin : ∀ a, m (A a) < ⊤ := fun a =>
    lt_of_le_of_lt (measure_mono (fun _ hy => hy.1.1)) hQfin
  have hAsum : ∑ a, m.real (A a) = m.real Q := by
    rw [← hAcover]
    exact (measureReal_iUnion_fintype hAd hAm (fun a => (hAfin a).ne)).symm
  have hGzero : ∀ y ∉ Q, G y = 0 := by
    intro y hy
    by_contra hne
    exact hy (subset_closure (show y ∈ Function.support G from hne))
  let c : Fin t.card → ℝ := fun a => ∫ y in A a, G y ∂m
  have hGi : Integrable G m := hG_cont.integrable_of_hasCompactSupport hG_comp
  have hquad (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (L : X → E) (hL : Continuous L)
      (hnear : ∀ u v, dist u v < r → ‖L u - L v‖ ≤ e) (x : X) :
      ‖(∑ a, c a • L (x - z a)) - (∫ y, G y • L (x - y) ∂m)‖ ≤ eta := by
    let F : X → E := fun y => G y • L (x - y)
    let T : Fin t.card → X → E := fun a y => G y • L (x - z a)
    have hFzero : ∀ y ∉ Q, F y = 0 := by
      intro y hy
      simp [F, hGzero y hy]
    have hFi : Integrable F m := by
      have hFc : Continuous F := hG_cont.smul (hL.comp (continuous_const.sub continuous_id))
      apply hFc.integrable_of_hasCompactSupport
      apply hQc.of_isClosed_subset isClosed_closure
      apply closure_minimal _ hQc.isClosed
      intro y hy
      by_contra h
      exact hy (hFzero y h)
    have hT (a : Fin t.card) : IntegrableOn (T a) (A a) m ∧
        (∫ y in A a, T a y ∂m) = c a • L (x - z a) := by
      let M : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight (L (x - z a))
      have hM (s : ℝ) : M s = s • L (x - z a) := by simp [M]
      have hGiA : Integrable G (m.restrict (A a)) := hGi.integrableOn
      exact ⟨by simpa only [hM, T] using M.integrable_comp hGiA,
        by simpa only [hM, T, c] using M.integral_comp_comm hGiA⟩
    have hsplit : (∫ y, F y ∂m) = ∑ a, ∫ y in A a, F y ∂m := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFzero, ← hAcover]
      exact integral_iUnion_fintype hAm hAd (fun _ => hFi.integrableOn)
    have hcell (a : Fin t.card) :
        ‖c a • L (x - z a) - ∫ y in A a, F y ∂m‖ ≤
          ((max B 0 + 1) * e) * m.real (A a) := by
      rw [← (hT a).2, ← integral_sub (hT a).1 hFi.integrableOn]
      apply norm_setIntegral_le_of_norm_le_const (hAfin a)
      intro y hy
      have hdist : dist (x - z a) (x - y) < r := by
        rw [dist_sub_left, dist_comm (z a) y]
        exact hy.1.2
      change ‖G y • L (x - z a) - G y • L (x - y)‖ ≤ (max B 0 + 1) * e
      rw [← smul_sub, norm_smul]
      exact mul_le_mul (by linarith [hB y, le_max_left B 0])
        (hnear _ _ hdist) (norm_nonneg _) hBp.le
    change ‖(∑ a, c a • L (x - z a)) - (∫ y, F y ∂m)‖ ≤ eta
    rw [hsplit, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a, ‖c a • L (x - z a) - ∫ y in A a, F y ∂m‖ := norm_sum_le _ _
      _ ≤ ∑ a, ((max B 0 + 1) * e) * m.real (A a) :=
        Finset.sum_le_sum fun a _ => hcell a
      _ = ((max B 0 + 1) * e) * m.real Q := by rw [← Finset.mul_sum, hAsum]
      _ ≤ eta := by
        have hmass : 0 < m.real Q + 1 := by positivity
        have hden : ((m.real Q + 1) * (max B 0 + 1)) ≠ 0 :=
          (mul_pos hmass hBp).ne'
        have heq : e * ((m.real Q + 1) * (max B 0 + 1)) = eta :=
          (div_mul_cancel₀ eta hden)
        calc
          _ ≤ ((max B 0 + 1) * e) * (m.real Q + 1) := by gcongr; linarith
          _ = eta := by rw [← heq]; ring
  refine ⟨t.card, z, c, fun x => ⟨?_, ?_⟩⟩
  · simpa only [Real.norm_eq_abs, smul_eq_mul] using
      hquad ℝ Phi hPhi_cont (fun u v huv => by
        rw [← dist_eq_norm]
        exact (h₁ (lt_of_lt_of_le huv (min_le_left _ _))).le) x
  · exact hquad _ D hD_cont (fun u v huv => by
      rw [← dist_eq_norm]
      exact (h₂ (lt_of_lt_of_le huv (min_le_right _ _))).le) x
  /- @proof-region region.target-node.session.a3b7ab28d34f43e7 end -/

end

end Statlib.Imported

