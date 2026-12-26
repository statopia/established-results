import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base

namespace PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix
open LogisticMatrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix

set_option autoImplicit false in
theorem standard_gaussian_max_projection_sq_c3e9b1c0 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d p : ℕ) (G : Ω → Support d) (u : Matrix (Fin (p + p)) (Fin d) ℝ)
    (hd : 1 ≤ d) (hp : 1 ≤ p)
    (hu : ∀ j : Fin (p + p), (∑ i : Fin d, u j i ^ 2) = 1)
    (hG : Measurable G) (hLaw : Measure.map G P = standardLaw d),
    let Z : Support d → ℝ := fun x =>
      Finset.sup' (Finset.univ : Finset (Fin (p + p)))
        (by exact ⟨(⟨0, by omega⟩ : Fin (p + p)), Finset.mem_univ _⟩)
        (fun j : Fin (p + p) => (∑ i : Fin d, u j i * EuclideanSpace.equiv (Fin d) ℝ x i) ^ 2)
    Integrable (Z ∘ G) P ∧ (∫ omega : Ω, Z (G omega) ∂P) ≤ 12 * L p := by
  /- @proof-region region.target-node.session.e91915653f4b8047 begin -/
  classical
  intro Ω _ P _ d p G u hd hp hu hG hLaw Z
  let Y : Fin (p + p) → Ω → ℝ := fun j ω =>
    ∑ i : Fin d, u j i * EuclideanSpace.equiv (Fin d) ℝ (G ω) i
  let Q : Fin (p + p) → (Fin d → ℝ) → ℝ := fun j z => ∑ i, u j i * z i
  let e : Support d ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hQ (j : Fin (p + p)) : Measurable (Q j) := by
    dsimp [Q]
    fun_prop
  have hY (j : Fin (p + p)) : Measurable (Y j) := by
    change Measurable (Q j ∘ e ∘ G)
    exact (hQ j).comp (e.measurable.comp hG)
  have hproj (j : Fin (p + p)) : Measure.map (Y j) P = gaussianReal 0 1 := by
    have hR : Measurable (Q j ∘ e) := (hQ j).comp e.measurable
    change Measure.map ((Q j ∘ e) ∘ G) P = _
    rw [← Measure.map_map hR hG, hLaw]
    change Measure.map (Q j ∘ e) (Measure.map e.symm
      (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) = _
    rw [Measure.map_map hR e.symm.measurable]
    have heq : (Q j ∘ e) ∘ e.symm = Q j := by
      funext x
      change Q j (e (e.symm x)) = Q j x
      rw [e.apply_symm_apply]
    rw [heq]
    have hnorm : (∑ i : Fin d, (⟨u j i ^ 2, sq_nonneg _⟩ : NNReal)) = 1 := by
      apply Subtype.ext
      change ((↑(∑ i : Fin d, (⟨u j i ^ 2, sq_nonneg _⟩ : NNReal)) : ℝ) = 1)
      exact (NNReal.coe_sum Finset.univ (fun i : Fin d => ⟨u j i ^ 2, sq_nonneg _⟩)).trans (hu j)
    change Measure.map (fun z : Fin d → ℝ => ∑ i, u j i * z i)
      (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) = _
    rw [Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian d
      (by omega) (u j), hnorm]
  have hpcast : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hppos : (0 : ℝ) < p := by linarith
  have hL : 1 ≤ L p := by
    unfold L
    rw [Real.log_mul (by positivity) (ne_of_gt hppos), Real.log_exp]
    linarith [Real.log_nonneg hpcast]
  let a := Real.sqrt (2 * L p)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha2 : a ^ 2 = 2 * L p := Real.sq_sqrt (by linarith)
  have hquad (r : ℝ) (hr : a ≤ r) : r ^ 2 ≤ a ^ 2 + 2 * Real.exp (a * r - a ^ 2) := by
    let s := a * r - a ^ 2
    have hs : s = a * (r - a) := by dsimp [s]; ring
    have hs0 : 0 ≤ s := by rw [hs]; exact mul_nonneg ha (sub_nonneg.mpr hr)
    have hsq : 2 * (r - a) ^ 2 ≤ s ^ 2 := by
      rw [hs]
      calc
        _ ≤ a ^ 2 * (r - a) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = _ := by ring
    have hexp : (1 + s / 2) ^ 2 ≤ Real.exp s := by
      have h := Real.add_one_le_exp (s / 2)
      have h0 : 0 ≤ 1 + s / 2 := by linarith
      calc
        _ ≤ Real.exp (s / 2) ^ 2 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h), sq_nonneg (Real.exp (s / 2) - (1 + s / 2))]
        _ = _ := by rw [pow_two, ← Real.exp_add]; congr 1; ring
    change r ^ 2 ≤ a ^ 2 + 2 * Real.exp s
    have he : r ^ 2 = a ^ 2 + 2 * s + (r - a) ^ 2 := by dsimp [s]; ring
    nlinarith only [he, hexp, hsq]
  have hpoint (y : ℝ) : y ^ 2 ≤ a ^ 2 + 2 *
      (Real.exp (a * y - a ^ 2) + Real.exp (-a * y - a ^ 2)) := by
    by_cases h₁ : a ≤ y
    · linarith [hquad y h₁, Real.exp_pos (-a * y - a ^ 2)]
    by_cases h₂ : a ≤ -y
    · have hh := hquad (-y) h₂
      rw [show a * (-y) = -a * y by ring] at hh
      linarith [show (-y)^2 = y^2 by ring, Real.exp_pos (a * y - a ^ 2)]
    · have hsq : y ^ 2 ≤ a ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ a - y by linarith) (show 0 ≤ a + y by linarith)]
      linarith [Real.exp_pos (a * y - a ^ 2), Real.exp_pos (-a * y - a ^ 2)]
  let n : Finset (Fin (p + p)) := Finset.univ
  have hn : n.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let F : Ω → ℝ := Z ∘ G
  have hF (ω : Ω) : F ω = n.sup' hn (fun j => Y j ω ^ 2) := rfl
  have hFm : Measurable F := by
    have hh : F = n.sup' hn (fun j ω => Y j ω ^ 2) := by
      funext ω
      rw [Finset.sup'_apply, hF]
    rw [hh]
    exact Finset.measurable_sup' hn (fun j _ => (hY j).pow_const 2)
  have hF0 (ω : Ω) : 0 ≤ F ω := by
    obtain ⟨j, hj⟩ := hn
    rw [hF]
    exact (sq_nonneg (Y j ω)).trans (Finset.le_sup' (fun k => Y k ω ^ 2) hj)
  have hEint (j : Fin (p + p)) (t : ℝ) : Integrable
      (fun ω => Real.exp (t * Y j ω - a ^ 2)) P := by
    have h : Integrable (fun ω => Real.exp (t * Y j ω)) P := by
      have hm : Measurable (fun x : ℝ => Real.exp (t * x)) := by fun_prop
      apply (integrable_map_measure hm.aestronglyMeasurable (hY j).aemeasurable).mp
      rw [hproj j]
      exact integrable_exp_mul_gaussianReal t
    simpa only [sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp _) (Real.exp (-(a ^ 2)))] using
      h.const_mul (Real.exp (-(a ^ 2)))
  have hEmean (j : Fin (p + p)) (t : ℝ) (ht : t ^ 2 = a ^ 2) :
      (∫ ω, Real.exp (t * Y j ω - a ^ 2) ∂P) = Real.exp (-L p) := by
    have hm : (∫ ω, Real.exp (t * Y j ω) ∂P) = Real.exp (t ^ 2 / 2) := by
      simpa [mgf] using mgf_gaussianReal (hproj j) t
    simp_rw [sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp _) (Real.exp (-(a ^ 2)))]
    rw [integral_const_mul, hm, ← Real.exp_add, ht, ha2]
    congr 1
    ring
  let B (j : Fin (p + p)) (ω : Ω) :=
    Real.exp (a * Y j ω - a ^ 2) + Real.exp (-a * Y j ω - a ^ 2)
  let S (ω : Ω) := ∑ j ∈ n, B j ω
  let M (ω : Ω) := a ^ 2 + 2 * S ω
  have hBi (j : Fin (p + p)) : Integrable (B j) P := (hEint j a).add (hEint j (-a))
  have hSi : Integrable S P := integrable_finset_sum n (fun j _ => hBi j)
  have hMi : Integrable M P := (integrable_const (a ^ 2)).add (hSi.const_mul 2)
  have hFM : F ≤ M := by
    intro ω
    rw [hF]
    apply Finset.sup'_le
    intro j hj
    have hBS : B j ω ≤ S ω :=
      Finset.single_le_sum (f := fun k => B k ω) (fun k _ => by dsimp [B]; positivity) hj
    have hb := hpoint (Y j ω)
    change Y j ω ^ 2 ≤ a ^ 2 + 2 * B j ω at hb
    change Y j ω ^ 2 ≤ a ^ 2 + 2 * S ω
    linarith
  have hFi : Integrable F P := hMi.mono' hFm.aestronglyMeasurable (Filter.Eventually.of_forall (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 ω)]
    exact hFM ω))
  refine ⟨hFi, (integral_mono hFi hMi hFM).trans ?_⟩
  have hBm (j : Fin (p + p)) : (∫ ω, B j ω ∂P) = 2 * Real.exp (-L p) := by
    unfold B
    rw [integral_add (hEint j a) (hEint j (-a)), hEmean j a rfl,
      hEmean j (-a) (by ring)]
    ring
  have hSm : (∫ ω, S ω ∂P) = (p + p : ℕ) * (2 * Real.exp (-L p)) := by
    unfold S
    rw [integral_finset_sum n (fun j _ => hBi j)]
    simp [hBm, n, Finset.sum_const, nsmul_eq_mul]
  have hMmean : (∫ ω, M ω ∂P) = 2 * L p + 8 * ((p : ℝ) * Real.exp (-L p)) := by
    unfold M
    rw [integral_add (integrable_const (a ^ 2)) (hSi.const_mul 2), integral_const_mul, hSm]
    simp [integral_const, ha2, Nat.cast_add]
    ring
  have hcancel : (p : ℝ) * Real.exp (-L p) ≤ 1 := by
    have hxp : Real.exp (L p) = Real.exp 1 * (p : ℝ) := Real.exp_log (by positivity)
    rw [show -L p = 0 - L p by ring, Real.exp_sub, Real.exp_zero, hxp, mul_one_div]
    apply (div_le_iff₀ (by positivity)).2
    rw [one_mul]
    exact le_mul_of_one_le_left (le_of_lt hppos) (Real.one_le_exp (by norm_num))
  rw [hMmean]
  linarith
  /- @proof-region region.target-node.session.e91915653f4b8047 end -/

end

end Statlib.Imported

