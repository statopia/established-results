import Lean
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Vocabulary
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Base
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.ProvedNodes.Node_1038613545_2010ed2c_f24a0f4a
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.ProvedNodes.Node_3189898321_3608590e_71925500
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.ExternalNodes.Node_daa8bf08ef3f46979270

namespace PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported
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

set_option autoImplicit false in
theorem bounded_shell_unit_intrinsic_8f067b71 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p r n : ℕ) (hp : 0 < p) (hr : 0 < r) (hn : 0 < n)
    (Gamma : Matrix (Fin p) (Fin r) ℝ)
    (hInjective : Function.Injective (Matrix.mulVec Gamma))
    (hRows : ∀ j : Fin p, (∑ k : Fin r, (Gamma j k) ^ 2) = 1)
    (X : Fin n → Ω → Fin r → ℝ) (eta : ℝ) (heta : 0 ≤ eta)
    (hMeas : ∀ i : Fin n, Measurable (X i))
    (hIndep : iIndepFun X P)
    (hCentered : ∀ i : Fin n, (∫ ω, X i ω ∂P) = 0)
    (hBound : ∀ i : Fin n, ∀ᵐ ω ∂P, rectangleFaceNorm Gamma (X i ω) ≤ eta)
    (hVariance : ∀ alpha : Fin (2 * p),
      variance (fun ω => rectangleFaceProjection Gamma alpha (∑ i : Fin n, X i ω)) P = 1)
    (a : Fin (2 * p) → ℝ) (s : ℝ) (hs : 0 < s),
    let V : Ω → Fin r → ℝ := fun ω => ∑ i : Fin n, X i ω
    P.real {ω | V ω ∈ rectangleShiftedRegion Gamma a s \ rectangleShiftedRegion Gamma a (-s)} ≤
      64 * (s + eta) * (∫ ω, rectangleFaceNorm Gamma (V ω) ∂P) := by
  /- @proof-region region.target-node.session.5cf645598c76c26d begin -/
  classical
  intro Ω _ P _ p r n hp hr hn Gamma hInjective hRows X eta heta hMeas hIndep
    hCentered hBound hVariance a s hs
  dsimp only
  let G : (Fin r → ℝ) →L[ℝ] (Fin p → ℝ) := Gamma.mulVecLin.toContinuousLinearMap
  let f := rectangleFaceProjection Gamma
  let left : Fin p → Fin (2 * p) := fun j => Fin.cast (two_mul p).symm (Fin.castAdd p j)
  let right : Fin p → Fin (2 * p) := fun j => Fin.cast (two_mul p).symm (Fin.natAdd p j)
  have hl (j : Fin p) (x : Fin r → ℝ) : f (left j) x = G x j := by
    simp [f, left, rectangleFaceProjection, G]
  have hr' (j : Fin p) (x : Fin r → ℝ) : f (right j) x = -G x j := by
    simp only [f, right, rectangleFaceProjection, Fin.cast_cast]
    exact Fin.addCases_right j
  have hcases (alpha : Fin (2 * p)) : (∃ j, alpha = left j) ∨ (∃ j, alpha = right j) := by
    have hh : ∀ k : Fin (p + p),
        (∃ j : Fin p, k = Fin.castAdd p j) ∨ (∃ j : Fin p, k = Fin.natAdd p j) :=
      Fin.addCases (fun j => Or.inl ⟨j, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩)
    rcases hh (Fin.cast (two_mul p) alpha) with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨j, by simpa [left] using congrArg (Fin.cast (two_mul p).symm) hj⟩
    · exact Or.inr ⟨j, by simpa [right] using congrArg (Fin.cast (two_mul p).symm) hj⟩
  let L (alpha : Fin (2 * p)) : (Fin r → ℝ) →L[ℝ] ℝ :=
    Fin.addCases (motive := fun _ : Fin (p + p) => (Fin r → ℝ) →L[ℝ] ℝ)
      (fun j : Fin p => (ContinuousLinearMap.proj j).comp G)
      (fun j : Fin p => -((ContinuousLinearMap.proj j).comp G))
      (Fin.cast (two_mul p) alpha)
  have hL (alpha : Fin (2 * p)) (x : Fin r → ℝ) : L alpha x = f alpha x := by
    rcases hcases alpha with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [hl]; simp [L, left]
    · rw [hr']
      simp only [L, right, Fin.cast_cast]
      exact congrArg (fun T : (Fin r → ℝ) →L[ℝ] ℝ => T x)
        (Fin.addCases_right (m := p) (motive := fun _ => (Fin r → ℝ) →L[ℝ] ℝ)
          (left := fun k => (ContinuousLinearMap.proj k).comp G)
          (right := fun k => -((ContinuousLinearMap.proj k).comp G)) j)
  have hface (alpha : Fin (2 * p)) (x : Fin r → ℝ) : |L alpha x| ≤ ‖G x‖ := by
    rw [hL]
    rcases hcases alpha with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [hl, ← Real.norm_eq_abs]; exact norm_le_pi_norm _ j
    · rw [hr', abs_neg, ← Real.norm_eq_abs]; exact norm_le_pi_norm _ j
  have hm : 0 < 2 * p := by omega
  letI : Nonempty (Fin (2 * p)) := ⟨⟨0, hm⟩⟩
  have hsup (x : Fin r → ℝ) : (⨆ alpha, L alpha x) = ‖G x‖ := by
    apply le_antisymm
    · exact ciSup_le fun alpha => (le_abs_self _).trans (hface alpha x)
    · have hb : BddAbove (Set.range (fun alpha => L alpha x)) :=
        ⟨‖G x‖, by rintro _ ⟨alpha, rfl⟩; exact (le_abs_self _).trans (hface alpha x)⟩
      have hcoord (j : Fin p) : |G x j| ≤ ⨆ alpha, L alpha x := by
        apply abs_le.mpr
        constructor
        · have hj := le_ciSup hb (right j)
          rw [hL, hr'] at hj
          linarith
        · simpa only [hL, hl] using le_ciSup hb (left j)
      have hnonneg : 0 ≤ ⨆ alpha, L alpha x :=
        (abs_nonneg _).trans (hcoord ⟨0, hp⟩)
      exact (pi_norm_le_iff_of_nonneg hnonneg).mpr fun j => by simpa only [Real.norm_eq_abs] using hcoord j
  have hsupabs (x : Fin r → ℝ) : (⨆ alpha, |L alpha x|) = ‖G x‖ := by
    apply le_antisymm (ciSup_le (fun alpha => hface alpha x))
    rw [← hsup]
    exact ciSup_le fun alpha => (le_abs_self _).trans
      (le_ciSup ⟨‖G x‖, by rintro _ ⟨k, rfl⟩; exact hface k x⟩ alpha)
  let R := P.prod P
  let V (w : Ω) : Fin r → ℝ := ∑ i, X i w
  let D (w : Ω × Ω) (i : Fin n) : Fin r → ℝ := (1 / 2 : ℝ) • (X i w.1 - X i w.2)
  let C (w : Ω × Ω) : Fin r → ℝ := (1 / 2 : ℝ) • (V w.1 + V w.2)
  let B (w : Ω × Ω) (alpha : Fin (2 * p)) (i : Fin n) : ℝ := L alpha (D w i)
  let Y (t : Fin n → Bool) (w : Ω × Ω) (i : Fin n) : (Fin r → ℝ) × (Fin r → ℝ) :=
    if t i then (X i w.1, X i w.2) else (X i w.2, X i w.1)
  have hY := independent_pair_array_swap_law_3608590e P n hn X hMeas hIndep
  have hYm (t : Fin n → Bool) : Measurable (Y t) := by
    apply measurable_pi_lambda
    intro i
    cases ht : t i <;> simp only [Y, ht, Bool.false_eq_true, if_false, if_true]
    · exact ((hMeas i).comp measurable_snd).prodMk ((hMeas i).comp measurable_fst)
    · exact ((hMeas i).comp measurable_fst).prodMk ((hMeas i).comp measurable_snd)
  have hYlaw (t : Fin n → Bool) : R.map (Y t) = R.map (Y fun _ => true) :=
    (hY.1 t).trans (hY.1 (fun _ => true)).symm
  have hVm : Measurable V := Finset.measurable_sum _ fun i _ => hMeas i
  have hDm (i : Fin n) : Measurable (fun w => D w i) := by
    exact measurable_const.smul (((hMeas i).comp measurable_fst).sub ((hMeas i).comp measurable_snd))
  have hBm (i : Fin n) : Measurable (fun w alpha => B w alpha i) :=
    measurable_pi_lambda _ fun alpha => (L alpha).continuous.measurable.comp (hDm i)
  have hBi : iIndepFun (fun i w alpha => B w alpha i) R := by
    exact hY.2.comp (fun _ z alpha => L alpha ((1 / 2 : ℝ) • (z.1 - z.2)))
      (fun _ => measurable_pi_lambda _ fun alpha => (L alpha).continuous.measurable.comp
        (measurable_const.smul (measurable_fst.sub measurable_snd)))
  have hBnd (alpha : Fin (2 * p)) (i : Fin n) : ∀ᵐ w ∂ R, |B w alpha i| ≤ eta := by
    have h1 := (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae (hBound i)
    have h2 := (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae (hBound i)
    filter_upwards [h1, h2] with w h1 h2
    change ‖G (X i w.1)‖ ≤ eta at h1
    change ‖G (X i w.2)‖ ≤ eta at h2
    refine (hface alpha (D w i)).trans ?_
    change ‖G ((1 / 2 : ℝ) • (X i w.1 - X i w.2))‖ ≤ eta
    rw [map_smul, map_sub, norm_smul]
    have hh := norm_sub_le (G (X i w.1)) (G (X i w.2))
    norm_num [Real.norm_eq_abs] at *
    linarith
  have hEnergy (alpha : Fin (2 * p)) : (∫ w, ∑ i, (B w alpha i)^2 ∂ R) = (1 : ℝ) / 2 := by
    let Z (i : Fin n) (w : Ω) := L alpha (X i w)
    have hZm (i : Fin n) : Measurable (Z i) := (L alpha).continuous.measurable.comp (hMeas i)
    have hZb (i : Fin n) : ∀ᵐ w ∂ P, ‖Z i w‖ ≤ eta := by
      filter_upwards [hBound i] with w hw
      exact (by simpa only [Z, Real.norm_eq_abs] using hface alpha (X i w) : ‖Z i w‖ ≤ ‖G (X i w)‖).trans hw
    have hZlp (i : Fin n) : MemLp (Z i) 2 P := MemLp.of_bound (hZm i).aestronglyMeasurable eta (hZb i)
    have hZi : iIndepFun Z P := hIndep.comp (fun _ => L alpha) (fun _ => (L alpha).continuous.measurable)
    have hVar : (∑ i, variance (Z i) P) = 1 := by
      rw [← IndepFun.variance_sum (fun i _ => hZlp i) (fun i _ j _ hij => hZi.indepFun hij)]
      convert hVariance alpha using 2
      ext w
      simp only [Finset.sum_apply, Z]
      rw [← map_sum, hL]
    have hSqInt (i : Fin n) : Integrable (fun w => (B w alpha i)^2) R := by
      apply MemLp.integrable_sq
      apply MemLp.of_bound ((L alpha).continuous.measurable.comp (hDm i)).aestronglyMeasurable eta
      simpa only [Real.norm_eq_abs] using hBnd alpha i
    have hterm (i : Fin n) : (∫ w, (B w alpha i)^2 ∂ R) = (1 / 2 : ℝ) * variance (Z i) P := by
      let z := Z i
      let q : Ω → ℝ := fun w => (z w)^2
      have hqm : Measurable q := (hZm i).pow_const _
      have hF := measurePreserving_fst (μ := P) (ν := P)
      have hS := measurePreserving_snd (μ := P) (ν := P)
      have hi1 : Integrable (fun w : Ω × Ω => q w.1) R :=
        (hF.integrable_comp hqm.aestronglyMeasurable).mpr (hZlp i).integrable_sq
      have hi2 : Integrable (fun w : Ω × Ω => q w.2) R :=
        (hS.integrable_comp hqm.aestronglyMeasurable).mpr (hZlp i).integrable_sq
      have hc (w : Ω × Ω) : B w alpha i = (1 / 2 : ℝ) * (z w.1 - z w.2) := by
        simp only [B, D, z, Z, map_smul, map_sub, smul_eq_mul]
      have hi3 : Integrable (fun w : Ω × Ω => z w.1 * z w.2) R := by
        refine (MemLp.of_bound (p := 1) (((hZm i).comp measurable_fst).mul
          ((hZm i).comp measurable_snd)).aestronglyMeasurable (eta * eta) ?_).integrable (by norm_num)
        filter_upwards [hF.quasiMeasurePreserving.ae (hZb i), hS.quasiMeasurePreserving.ae (hZb i)] with w hw hw'
        change ‖z w.1‖ ≤ eta at hw
        change ‖z w.2‖ ≤ eta at hw'
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using hw) (by simpa [Real.norm_eq_abs] using hw') (abs_nonneg _) heta
      have hInt1 : (∫ w : Ω × Ω, q w.1 ∂ R) = ∫ w, q w ∂ P := by
        have hh := integral_map (μ := R) hF.measurable.aemeasurable (f := q) hqm.aestronglyMeasurable
        rw [hF.map_eq] at hh
        exact hh.symm
      have hInt2 : (∫ w : Ω × Ω, q w.2 ∂ R) = ∫ w, q w ∂ P := by
        have hh := integral_map (μ := R) hS.measurable.aemeasurable (f := q) hqm.aestronglyMeasurable
        rw [hS.map_eq] at hh
        exact hh.symm
      calc
        (∫ w, (B w alpha i)^2 ∂ R) = ∫ w : Ω × Ω, (1 / 4 : ℝ) * (q w.1 + q w.2 - 2 * (z w.1 * z w.2)) ∂ R := by
          congr 1
          funext w
          rw [hc]
          dsimp [q]
          ring
        _ = (1 / 2 : ℝ) * variance (Z i) P := by
          have hi12 : Integrable (fun w : Ω × Ω => q w.1 + q w.2) R := hi1.add hi2
          rw [integral_const_mul, integral_sub hi12 (hi3.const_mul 2), integral_add hi1 hi2,
            hInt1, hInt2, integral_const_mul, integral_prod_mul, variance_eq_sub (hZlp i)]
          change (1 / 4 : ℝ) * ((∫ w, q w ∂ P) + (∫ w, q w ∂ P) - 2 * ((∫ w, z w ∂ P) * (∫ w, z w ∂ P))) =
            (1 / 2 : ℝ) * ((∫ w, q w ∂ P) - (∫ w, z w ∂ P)^2)
          ring
    rw [integral_finset_sum _ (fun i _ => hSqInt i)]
    simp only [hterm, ← Finset.mul_sum, hVar, mul_one]
  let T := Fin n → Bool
  let S : Measure T := (PMF.uniformOfFintype T).toMeasure
  let eps (t : T) (i : Fin n) := Statlib.StatFoundation.Vocabulary.rademacherSign (t i)
  have heps (t : T) (i : Fin n) : eps t i = if t i then 1 else -1 := by
    simp only [eps, Statlib.StatFoundation.Vocabulary.rademacherSign]
  let W (w : Ω × Ω) (t : T) : Fin r → ℝ := ∑ i, eps t i • D w i
  have hW_eq (w : Ω × Ω) (t : T) :
      W w t = ∑ i, (1 / 2 : ℝ) • ((Y t w i).1 - (Y t w i).2) := by
    apply Finset.sum_congr rfl
    intro i _
    ext j
    cases ht : t i <;> simp [heps, ht, D, Y] <;> ring
  have hCW_eq (w : Ω × Ω) (t : T) : C w + W w t = ∑ i, (Y t w i).1 := by
    have hc : C w = ∑ i, (1 / 2 : ℝ) • (X i w.1 + X i w.2) := by
      simp only [C, V, ← Finset.sum_add_distrib, Finset.smul_sum]
    rw [hc, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ext j
    cases ht : t i <;> simp [heps, ht, D, Y] <;> ring
  have hWL (w : Ω × Ω) (t : T) (alpha : Fin (2 * p)) :
      L alpha (W w t) = ∑ i, B w alpha i * eps t i := by
    simp only [W, B, map_sum, map_smul, smul_eq_mul, mul_comm]
  have hEm : Measurable eps := Measurable.of_discrete
  have hElaw : S.map eps = uniformOn {x : Fin n → ℝ | ∀ i, x i = -1 ∨ x i = 1} := by
    let K : Set (Fin n → ℝ) := {x | ∀ i, x i = -1 ∨ x i = 1}
    have hval (t : T) : eps t ∈ K := by
      intro i
      cases ht : t i <;> simp [heps, ht]
    let e : T ≃ K := Equiv.ofBijective (fun t => ⟨eps t, hval t⟩) (by
      constructor
      · intro t u htu
        funext i
        have he := congrArg (fun x : K => x.1 i) htu
        change eps t i = eps u i at he
        cases ht : t i <;> cases hu : u i <;> (try rfl) <;> norm_num [heps, ht, hu] at he
      · intro x
        refine ⟨fun i => decide (x.1 i = 1), Subtype.ext (funext fun i => ?_)⟩
        rcases x.2 i with hi | hi <;> norm_num [heps, hi])
    have heK (t : T) : (e t : Fin n → ℝ) = eps t := rfl
    letI : Fintype K := Fintype.ofEquiv T e
    change S.map eps = uniformOn K
    apply Measure.ext
    intro U hU
    have hUm : MeasurableSet (eps ⁻¹' U) := hEm hU
    let eU : (eps ⁻¹' U : Set T) ≃ (U ∩ K : Set (Fin n → ℝ)) := Equiv.ofBijective
      (fun t => ⟨eps t.1, t.2, hval t.1⟩) (by
        constructor
        · intro t u htu
          apply Subtype.ext
          apply e.injective
          apply Subtype.ext
          change eps t.1 = eps u.1
          exact congrArg (fun v : (U ∩ K : Set (Fin n → ℝ)) => v.1) htu
        · intro x
          obtain ⟨t, ht⟩ := e.surjective ⟨x.1, x.2.2⟩
          have hh : eps t = x.1 := congrArg Subtype.val ht
          have hmem : t ∈ eps ⁻¹' U := by
            change eps t ∈ U
            rw [hh]
            exact x.2.1
          exact ⟨⟨t, hmem⟩, Subtype.ext hh⟩)
    letI : Fintype (U ∩ K : Set (Fin n → ℝ)) := Fintype.ofEquiv (eps ⁻¹' U : Set T) eU
    rw [Measure.map_apply hEm hU, PMF.toMeasure_uniformOfFintype_apply _ hUm]
    unfold uniformOn
    rw [cond_apply' hU Measure.count, Set.inter_comm K U]
    rw [Measure.count_apply (hU.inter (Set.toFinite K).measurableSet),
      Measure.count_apply (Set.toFinite K).measurableSet]
    simp only [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, ENat.toENNReal_coe,
      ← Fintype.card_congr e, ← Fintype.card_congr eU, div_eq_mul_inv, mul_comm]
  let A := rectangleShiftedRegion Gamma a s \ rectangleShiftedRegion Gamma a (-s)
  have hAm : MeasurableSet A := by
    have hregion (v : ℝ) : MeasurableSet (rectangleShiftedRegion Gamma a v) := by
      have heq : rectangleShiftedRegion Gamma a v = ⋂ alpha, {x | L alpha x ≤ a alpha + v} := by
        ext x
        simp [rectangleShiftedRegion, ← hL, f]
      rw [heq]
      exact MeasurableSet.iInter fun alpha => measurableSet_le (L alpha).continuous.measurable measurable_const
    exact (hregion s).diff (hregion (-s))
  let H : Set ((Ω × Ω) × T) := {x | C x.1 + W x.1 x.2 ∈ A}
  let Nw (x : (Ω × Ω) × T) := ‖G (W x.1 x.2)‖
  let Bad : Set (Ω × Ω) := {w | ∃ alpha, ∑ i, (B w alpha i)^2 < (1 : ℝ) / 4}
  have hBadm : MeasurableSet Bad := by
    have heq : Bad = ⋃ alpha, {w | ∑ i, (B w alpha i)^2 < (1 : ℝ) / 4} := by
      ext w; simp [Bad]
    rw [heq]
    exact MeasurableSet.iUnion fun alpha => measurableSet_lt
      (Finset.measurable_sum _ fun i _ => ((L alpha).continuous.measurable.comp (hDm i)).pow_const _)
      measurable_const
  have hWm : Measurable (fun x : (Ω × Ω) × T => W x.1 x.2) :=
    Finset.measurable_sum _ fun i _ =>
      (Measurable.of_discrete (f := fun t : T => eps t i)).comp measurable_snd |>.smul ((hDm i).comp measurable_fst)
  have hCm : Measurable C := measurable_const.smul ((hVm.comp measurable_fst).add (hVm.comp measurable_snd))
  have hHm : MeasurableSet H := (hCm.comp measurable_fst |>.add hWm) hAm
  have hNm : Measurable Nw := (G.continuous.measurable.comp hWm).norm
  have hsignbound (w : Ω × Ω) (hb : ∀ alpha i, |B w alpha i| ≤ eta) :
      S.real (Prod.mk w ⁻¹' H) ≤ (8 * s + 32 * eta) * (∫ t, Nw (w, t) ∂ S) + Bad.indicator 1 w := by
    have hnon : 0 ≤ ∫ t, Nw (w, t) ∂ S := integral_nonneg fun t => norm_nonneg _
    by_cases hbad : w ∈ Bad
    · rw [Set.indicator_of_mem hbad]
      exact (measureReal_le_one (μ := S)).trans (by dsimp; nlinarith [mul_nonneg (show 0 ≤ 8 * s + 32 * eta by linarith) hnon])
    · rw [Set.indicator_of_notMem hbad, add_zero]
      let a' (alpha : Fin (2 * p)) := a alpha - L alpha (C w)
      let F (t : T) := ⨆ alpha, (∑ i, B w alpha i * eps t i) - a' alpha
      have hQ (alpha : Fin (2 * p)) : (1 : ℝ) / 4 ≤ ∑ i, (B w alpha i)^2 :=
        le_of_not_gt (fun hlt => hbad ⟨alpha, hlt⟩)
      have hlem := (PaperProofTasks.job_paper_33dfce6398b44bebb59676e6705fdbb9.Statlib.Imported.paper_33dfce6398b44bebb59676e6705fdbb9
        S n (2 * p) hn hm eps hEm hElaw (B w) (1 / 4) eta (by norm_num) hQ hb a').1 (-s) (2 * s) (by linarith)
      change S.real {t | -s ≤ F t ∧ F t ≤ -s + 2 * s} ≤
        ((2 * s + 8 * eta) / (1 / 4)) * (∫ t, max 0 (⨆ alpha, ∑ i, B w alpha i * eps t i) ∂ S) at hlem
      have hmax (t : T) : max 0 (⨆ alpha, ∑ i, B w alpha i * eps t i) = Nw (w, t) := by
        simp only [← hWL, hsup, max_eq_right (norm_nonneg _), Nw]
      have hsub : Prod.mk w ⁻¹' H ⊆ {t | -s ≤ F t ∧ F t ≤ -s + 2 * s} := by
        intro t ht
        change C w + W w t ∈ A at ht
        have hf (alpha : Fin (2 * p)) : (∑ i, B w alpha i * eps t i) - a' alpha =
            f alpha (C w + W w t) - a alpha := by
          rw [← hWL, ← hL, map_add]
          dsimp [a']; ring
        have hout : ∀ alpha, f alpha (C w + W w t) ≤ a alpha + s := ht.1
        have hin : ¬ ∀ alpha, f alpha (C w + W w t) ≤ a alpha + -s := ht.2
        push_neg at hin
        obtain ⟨alpha, ha⟩ := hin
        constructor
        · have hh := le_ciSup (Set.finite_range (fun alpha => (∑ i, B w alpha i * eps t i) - a' alpha)).bddAbove alpha
          rw [hf] at hh
          change _ ≤ F t at hh
          linarith
        · apply ciSup_le
          intro k
          rw [hf]
          linarith [hout k]
      have hconst : (2 * s + 8 * eta) / (1 / 4) = 8 * s + 32 * eta := by ring
      simp only [hmax, hconst] at hlem
      exact (measureReal_mono hsub).trans hlem
  have hAll : ∀ᵐ w ∂ R, ∀ alpha i, |B w alpha i| ≤ eta :=
    Filter.eventually_all.mpr fun alpha => Filter.eventually_all.mpr fun i => hBnd alpha i
  have hNint : Integrable Nw (R.prod S) := by
    refine (MemLp.of_bound (p := 1) hNm.aestronglyMeasurable (∑ _i : Fin n, eta) ?_).integrable (by norm_num)
    filter_upwards [(measurePreserving_fst (μ := R) (ν := S)).quasiMeasurePreserving.ae hAll] with x hx
    change ‖‖G (W x.1 x.2)‖‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← hsupabs]
    apply ciSup_le
    intro alpha
    rw [hWL]
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le Finset.univ (fun i : Fin n => B x.1 alpha i * eps x.2 i)).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have he : |eps x.2 i| = 1 := by cases ht : x.2 i <;> norm_num [heps, ht]
    rw [he, mul_one]
    exact hx alpha i
  have hVnormm : Measurable (fun w => ‖G (V w)‖) := (G.continuous.measurable.comp hVm).norm
  have hVint : Integrable (fun w => ‖G (V w)‖) P := by
    refine (MemLp.of_bound (p := 1) hVnormm.aestronglyMeasurable (∑ _i : Fin n, eta) ?_).integrable (by norm_num)
    have hb : ∀ᵐ w ∂ P, ∀ i, ‖G (X i w)‖ ≤ eta := Filter.eventually_all.mpr hBound
    filter_upwards [hb] with w hw
    change ‖‖G (∑ i, X i w)‖‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), map_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hw i)
  have hPush (g : (Fin n → (Fin r → ℝ) × (Fin r → ℝ)) → (Fin r → ℝ))
      (hg : Measurable g) (t : T) : R.map (g ∘ Y t) = R.map (g ∘ Y fun _ => true) := by
    rw [← Measure.map_map hg (hYm t), ← Measure.map_map hg (hYm (fun _ => true)), hYlaw]
  have hChosen (t : T) : R.map (fun w => C w + W w t) = P.map V := by
    let g (y : Fin n → (Fin r → ℝ) × (Fin r → ℝ)) : Fin r → ℝ := ∑ i, (y i).1
    have hg : Measurable g := Finset.measurable_sum _ fun i _ => measurable_fst.comp (measurable_pi_apply i)
    have hh (u : T) : (fun w => C w + W w u) = g ∘ Y u := funext fun w => hCW_eq w u
    rw [hh t, hPush g hg t]
    have hf : g ∘ Y (fun _ => true) = V ∘ Prod.fst := by
      funext w
      simp [g, Y, V]
    rw [hf, ← Measure.map_map hVm measurable_fst, (measurePreserving_fst (μ := P) (ν := P)).map_eq]
  let U (w : Ω × Ω) : Fin r → ℝ := (1 / 2 : ℝ) • (V w.1 - V w.2)
  have hUm : Measurable U := measurable_const.smul ((hVm.comp measurable_fst).sub (hVm.comp measurable_snd))
  have hDif (t : T) : R.map (fun w => W w t) = R.map U := by
    let g (y : Fin n → (Fin r → ℝ) × (Fin r → ℝ)) : Fin r → ℝ :=
      ∑ i, (1 / 2 : ℝ) • ((y i).1 - (y i).2)
    have hg : Measurable g := Finset.measurable_sum _ fun i _ => measurable_const.smul
      ((measurable_fst.comp (measurable_pi_apply i)).sub (measurable_snd.comp (measurable_pi_apply i)))
    have hh : (fun w => W w t) = g ∘ Y t := funext fun w => hW_eq w t
    rw [hh, hPush g hg t]
    congr 1
    funext w
    simp only [Function.comp_def, g, Y, if_true, U, V, ← Finset.smul_sum, Finset.sum_sub_distrib]
  have hHi : Integrable (H.indicator (1 : ((Ω × Ω) × T) → ℝ)) (R.prod S) :=
    (integrable_const 1).indicator hHm
  have hsection (w : Ω × Ω) : (∫ t, H.indicator (1 : ((Ω × Ω) × T) → ℝ) (w, t) ∂ S) =
      S.real (Prod.mk w ⁻¹' H) := by
    have hm' : MeasurableSet (Prod.mk w ⁻¹' H) := (measurable_const.prodMk measurable_id) hHm
    rw [← integral_indicator_one hm']
    congr 1
  have hchosenProb : (R.prod S).real H = P.real (V ⁻¹' A) := by
    rw [← integral_indicator_one hHm, integral_prod_symm _ hHi]
    have ht (t : T) : (∫ w, H.indicator (1 : ((Ω × Ω) × T) → ℝ) (w, t) ∂ R) = P.real (V ⁻¹' A) := by
      let k (w : Ω × Ω) := C w + W w t
      have hkm : Measurable k := (hCm.comp measurable_fst |>.add hWm).comp (measurable_id.prodMk measurable_const)
      have hh : (fun w => H.indicator (1 : ((Ω × Ω) × T) → ℝ) (w, t)) =
          (k ⁻¹' A).indicator 1 := by
        funext w
        by_cases hw : (w, t) ∈ H <;> simp [Set.indicator, H, k] at hw ⊢ <;> simp [hw]
      rw [hh, integral_indicator_one (hkm hAm), Measure.real_def, Measure.real_def,
        ← Measure.map_apply hkm hAm, ← Measure.map_apply hVm hAm, hChosen t]
    simp only [ht, integral_const, probReal_univ, one_smul]
  let M := ∫ x, Nw x ∂ (R.prod S)
  have hM0 : 0 ≤ M := integral_nonneg fun x => norm_nonneg _
  have hTail : R.real Bad ≤ 32 * eta * M := by
    have hh := conditional_face_energy_tail_2010ed2c R (2 * p) n hm hn eta heta B hBm hBi hBnd hEnergy
    have heq (x : (Ω × Ω) × T) : (⨆ alpha : Fin (2 * p), |∑ i, eps x.2 i * B x.1 alpha i|) = Nw x := by
      simp only [mul_comm (eps x.2 _), ← hWL, hsupabs, Nw]
    change R.real Bad ≤ 32 * eta * (∫ x : (Ω × Ω) × T,
      (⨆ alpha : Fin (2 * p), |∑ i, eps x.2 i * B x.1 alpha i|) ∂ (R.prod S)) at hh
    simpa only [heq, M] using hh
  have hUpper : (R.prod S).real H ≤ (8 * s + 32 * eta) * M + R.real Bad := by
    have hF := integral_prod Nw hNint
    rw [← integral_indicator_one hHm, integral_prod _ hHi]
    have h1 : Integrable (fun w => (8 * s + 32 * eta) * ∫ t, Nw (w, t) ∂ S) R :=
      hNint.integral_prod_left.const_mul _
    have h2 : Integrable (Bad.indicator (1 : (Ω × Ω) → ℝ)) R := (integrable_const 1).indicator hBadm
    have h3 : Integrable (fun w => (8 * s + 32 * eta) * (∫ t, Nw (w, t) ∂ S) + Bad.indicator 1 w) R := h1.add h2
    calc
      _ ≤ ∫ w, (8 * s + 32 * eta) * (∫ t, Nw (w, t) ∂ S) + Bad.indicator 1 w ∂ R := by
        apply integral_mono_ae hHi.integral_prod_left h3
        filter_upwards [hAll] with w hw
        rw [hsection]
        exact hsignbound w hw
      _ = _ := by
        rw [integral_add h1 h2, integral_const_mul, ← hF, integral_indicator_one hBadm]
  have hMlaw : M = ∫ w, ‖G (U w)‖ ∂ R := by
    let g : (Fin r → ℝ) → ℝ := fun v => ‖G v‖
    have hg : Measurable g := G.continuous.measurable.norm
    have hi (t : T) : (∫ w, Nw (w, t) ∂ R) = ∫ w, ‖G (U w)‖ ∂ R := by
      have hw : Measurable (fun w => W w t) := hWm.comp (measurable_id.prodMk measurable_const)
      have h1 := integral_map (μ := R) hw.aemeasurable (f := g) hg.aestronglyMeasurable
      have h2 := integral_map (μ := R) hUm.aemeasurable (f := g) hg.aestronglyMeasurable
      rw [hDif t] at h1
      exact h1.symm.trans h2
    change (∫ x, Nw x ∂ (R.prod S)) = _
    rw [integral_prod_symm _ hNint]
    simp only [hi, integral_const, probReal_univ, one_smul]
  have hMbound : M ≤ ∫ w, ‖G (V w)‖ ∂ P := by
    have hf := measurePreserving_fst (μ := P) (ν := P)
    have hg := measurePreserving_snd (μ := P) (ν := P)
    have h1 : Integrable (fun w : Ω × Ω => ‖G (V w.1)‖) R :=
      (hf.integrable_comp hVnormm.aestronglyMeasurable).mpr hVint
    have h2 : Integrable (fun w : Ω × Ω => ‖G (V w.2)‖) R :=
      (hg.integrable_comp hVnormm.aestronglyMeasurable).mpr hVint
    have h1' := integral_map (μ := R) hf.measurable.aemeasurable (f := fun w => ‖G (V w)‖) hVnormm.aestronglyMeasurable
    have h2' := integral_map (μ := R) hg.measurable.aemeasurable (f := fun w => ‖G (V w)‖) hVnormm.aestronglyMeasurable
    rw [hf.map_eq] at h1'
    rw [hg.map_eq] at h2'
    have h12 : Integrable (fun w : Ω × Ω => (1 / 2 : ℝ) * (‖G (V w.1)‖ + ‖G (V w.2)‖)) R :=
      (h1.add h2).const_mul _
    rw [hMlaw]
    calc
      _ ≤ ∫ w : Ω × Ω, (1 / 2 : ℝ) * (‖G (V w.1)‖ + ‖G (V w.2)‖) ∂ R := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => norm_nonneg (G (U w))) h12
        filter_upwards with w
        change ‖G ((1 / 2 : ℝ) • (V w.1 - V w.2))‖ ≤ _
        rw [map_smul, map_sub, norm_smul]
        norm_num [Real.norm_eq_abs]
        exact norm_sub_le _ _
      _ = _ := by
        rw [integral_const_mul, integral_add h1 h2, ← h1', ← h2']
        ring
  change P.real (V ⁻¹' A) ≤ 64 * (s + eta) * (∫ w, ‖G (V w)‖ ∂ P)
  rw [← hchosenProb]
  calc
    _ ≤ (8 * s + 32 * eta) * M + R.real Bad := hUpper
    _ ≤ 64 * (s + eta) * M := by nlinarith [mul_nonneg hs.le hM0]
    _ ≤ _ := mul_le_mul_of_nonneg_left hMbound (by positivity)
  /- @proof-region region.target-node.session.5cf645598c76c26d end -/

end Statlib.Imported

