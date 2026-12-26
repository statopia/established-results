import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ProvedNodes.Node_2293291990_b7425a8f_e053a6a8

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem u_statistic_pair_cross_integral_zero_308699db : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → ℝ)
    (p : ℕ)
    (ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin (p + 1)))
    (hX_meas : ∀ i : ℕ, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_law : ∀ i : ℕ, ProbabilityTheory.HasLaw (X i) ν μ)
    (hψ_meas : Measurable ψ)
    (hψ_sq : Integrable
      (fun ω : Ω => ‖ψ (X 0 ω, X 1 ω)‖ ^ (2 : ℕ)) μ)
    (hslice_left : ∀ z : ℝ,
      Integrable (fun w : ℝ => ψ (w, z)) ν ∧
      (∫ w : ℝ, ψ (w, z) ∂ν) = 0)
    (hslice_right : ∀ y : ℝ,
      Integrable (fun w : ℝ => ψ (y, w)) ν ∧
      (∫ w : ℝ, ψ (y, w) ∂ν) = 0),
    ∀ i j k l : ℕ, i < j → k < l → (i, j) ≠ (k, l) →
      Integrable
        (fun ω : Ω =>
          inner ℝ (ψ (X i ω, X j ω)) (ψ (X k ω, X l ω))) μ ∧
      (∫ ω : Ω,
          inner ℝ (ψ (X i ω, X j ω)) (ψ (X k ω, X l ω)) ∂μ) = 0 := by
  /- @proof-region region.target-node.session.c2d127ff6247451b begin -/
  intro Ω _ μ _ ν _ X p ψ hX_meas hX_indep hX_law hψ_meas
    hψ_sq hslice_left hslice_right i j k l hij hkl hne
  have hψ_left_int : ∀ z : ℝ, Integrable (fun w : ℝ => ψ (w, z)) ν :=
    fun z => (hslice_left z).1
  have hψ_left_zero : ∀ z : ℝ, (∫ w : ℝ, ψ (w, z) ∂ν) = 0 :=
    fun z => (hslice_left z).2
  have hψ_right_int : ∀ y : ℝ, Integrable (fun w : ℝ => ψ (y, w)) ν :=
    fun y => (hslice_right y).1
  have hψ_right_zero : ∀ y : ℝ, (∫ w : ℝ, ψ (y, w) ∂ν) = 0 :=
    fun y => (hslice_right y).2
  let pairIdx : ℕ → ℕ → Fin 2 → ℕ := fun a b r => if r = 0 then a else b
  let pairTuple : ℕ → ℕ → Ω → Fin 2 → ℝ :=
    fun a b ω r => X (pairIdx a b r) ω
  let pairNormSq : (Fin 2 → ℝ) → ℝ :=
    fun x => ‖ψ (x 0, x 1)‖ ^ (2 : ℕ)
  have h_pairLaw : ∀ a b, a ≠ b →
      HasLaw (pairTuple a b) (Measure.pi (fun _ : Fin 2 => ν)) μ := by
    intro a b hab
    refine finite_joint_law_product_b7425a8f μ ν X hX_meas hX_indep hX_law
      2 (pairIdx a b) ?_
    intro r s hrs
    fin_cases r <;> fin_cases s <;> simp [pairIdx] at hrs ⊢
    · exact hab hrs
    · exact hab hrs.symm
  have h_pairMeas : ∀ a b, Measurable (pairTuple a b) := by
    intro a b
    exact measurable_pi_iff.mpr (fun r => hX_meas (pairIdx a b r))
  have h_pairNormSq_ae : AEStronglyMeasurable pairNormSq
      (Measure.pi (fun _ : Fin 2 => ν)) := by
    have hproj : Measurable (fun x : Fin 2 → ℝ => (x 0, x 1)) :=
      (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
    have hcoord : Measurable (fun x : Fin 2 → ℝ => ψ (x 0, x 1)) :=
      hψ_meas.comp hproj
    exact (hcoord.norm.pow_const 2).aestronglyMeasurable
  have h_pairNormSq_int : ∀ a b, a ≠ b →
      Integrable (fun ω : Ω => ‖ψ (X a ω, X b ω)‖ ^ (2 : ℕ)) μ := by
    intro a b hab
    let prodν2 : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => ν)
    have hmp01 : MeasurePreserving (pairTuple 0 1) μ prodν2 :=
      (h_pairLaw 0 1 (by norm_num)).measurePreserving (h_pairMeas 0 1)
    have hprod : Integrable pairNormSq prodν2 := by
      refine (hmp01.integrable_comp h_pairNormSq_ae).mp ?_
      simpa [Function.comp, pairTuple, pairIdx, pairNormSq] using hψ_sq
    have hmpab : MeasurePreserving (pairTuple a b) μ prodν2 :=
      (h_pairLaw a b hab).measurePreserving (h_pairMeas a b)
    have hcomp : Integrable (pairNormSq ∘ pairTuple a b) μ :=
      (hmpab.integrable_comp h_pairNormSq_ae).mpr hprod
    simpa [Function.comp, pairTuple, pairIdx, pairNormSq] using hcomp
  have hsq_ij := h_pairNormSq_int i j hij.ne
  have hsq_kl := h_pairNormSq_int k l hkl.ne
  have hψ_pair_meas : ∀ a b : ℕ, Measurable (fun ω : Ω => ψ (X a ω, X b ω)) :=
    fun a b => hψ_meas.comp ((hX_meas a).prodMk (hX_meas b))
  have hinner_meas : Measurable (fun ω : Ω =>
      inner ℝ (ψ (X i ω, X j ω)) (ψ (X k ω, X l ω))) :=
    (hψ_pair_meas i j).inner (hψ_pair_meas k l)
  have h_cross_bound : ∀ ω : Ω,
      ‖inner ℝ (ψ (X i ω, X j ω)) (ψ (X k ω, X l ω))‖ ≤
        (‖ψ (X i ω, X j ω)‖ ^ (2 : ℕ) + ‖ψ (X k ω, X l ω)‖ ^ (2 : ℕ)) / 2 := by
    intro ω
    have h1 := norm_inner_le_norm (𝕜 := ℝ)
      (ψ (X i ω, X j ω)) (ψ (X k ω, X l ω))
    have h2 : ‖ψ (X i ω, X j ω)‖ * ‖ψ (X k ω, X l ω)‖ ≤
        (‖ψ (X i ω, X j ω)‖ ^ (2 : ℕ) + ‖ψ (X k ω, X l ω)‖ ^ (2 : ℕ)) / 2 := by
      nlinarith [sq_nonneg (‖ψ (X i ω, X j ω)‖ - ‖ψ (X k ω, X l ω)‖)]
    linarith
  have h_bound_int : Integrable (fun ω : Ω =>
      (‖ψ (X i ω, X j ω)‖ ^ (2 : ℕ) + ‖ψ (X k ω, X l ω)‖ ^ (2 : ℕ)) / 2) μ := by
    have hsum := hsq_ij.add hsq_kl
    have hmul := hsum.const_mul (1 / 2 : ℝ)
    convert hmul using 1
    ext ω
    simp only [Pi.add_apply]
    ring
  have h_cross_int : Integrable (fun ω : Ω =>
      inner ℝ (ψ (X i ω, X j ω)) (ψ (X k ω, X l ω))) μ :=
    Integrable.mono' h_bound_int hinner_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall h_cross_bound)
  have h_int_zero_tuple : ∀ (m : ℕ) (idx : Fin (m + 1) → ℕ),
      Function.Injective idx →
      ∀ (G : (Fin (m + 1) → ℝ) → ℝ),
        Measurable G →
        Integrable (fun ω : Ω => G (fun r => X (idx r) ω)) μ →
        (∀ rest : Fin m → ℝ,
          (∫ x0 : ℝ, G (Fin.cons x0 rest) ∂ν) = 0) →
        (∫ ω : Ω, G (fun r => X (idx r) ω) ∂μ) = 0 := by
    intro m idx hidx G hGmeas hGint hzero
    let T : Ω → (Fin (m + 1) → ℝ) := fun ω r => X (idx r) ω
    let prod : Measure (Fin (m + 1) → ℝ) :=
      Measure.pi (fun _ : Fin (m + 1) => ν)
    have hTmeas : Measurable T :=
      measurable_pi_iff.mpr (fun r => hX_meas (idx r))
    have hLaw : HasLaw T prod μ :=
      finite_joint_law_product_b7425a8f μ ν X hX_meas hX_indep hX_law
        (m + 1) idx hidx
    have hmp : MeasurePreserving T μ prod := hLaw.measurePreserving hTmeas
    have hGint_prod : Integrable G prod := by
      refine (hmp.integrable_comp hGmeas.aestronglyMeasurable).mp ?_
      simpa [Function.comp, T] using hGint
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ)
      (0 : Fin (m + 1))
    let restProd : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => ν)
    let g : ℝ × (Fin m → ℝ) → ℝ := fun y => G (Fin.cons y.1 y.2)
    have hconsMeas : Measurable
        (fun y : ℝ × (Fin m → ℝ) => (Fin.cons y.1 y.2 : Fin (m + 1) → ℝ)) := by
      refine measurable_pi_iff.mpr ?_
      intro j
      refine Fin.cases ?_ ?_ j
      · simpa [Fin.cons] using measurable_fst
      · intro r
        simpa [Fin.cons] using (measurable_pi_apply r).comp measurable_snd
    have hg_meas : Measurable g := hGmeas.comp hconsMeas
    have hsplitMP : MeasurePreserving (e : (Fin (m + 1) → ℝ) → ℝ × (Fin m → ℝ))
        prod (ν.prod restProd) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν)
        (0 : Fin (m + 1))
    have hge : (fun x : Fin (m + 1) → ℝ => g (e x)) = G := by
      funext x
      have ht : Fin.cons (e x).1 (e x).2 = x := by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [e, Fin.cons, MeasurableEquiv.piFinSuccAbove_apply]
        · intro r
          simp [e, Fin.cons, Fin.tail, MeasurableEquiv.piFinSuccAbove_apply]
      simpa [g, ht]
    have hg_int : Integrable g (ν.prod restProd) := by
      refine (hsplitMP.integrable_comp hg_meas.aestronglyMeasurable).mp ?_
      rw [show g ∘ e = G from hge]
      exact hGint_prod
    have hsplit_int : (∫ x, G x ∂prod) =
        ∫ y : ℝ × (Fin m → ℝ), g y ∂(ν.prod restProd) := by
      have h := hsplitMP.integral_comp' g
      simpa [hge] using h
    have hfubini : (∫ y : ℝ × (Fin m → ℝ), g y ∂(ν.prod restProd)) =
        ∫ rest : Fin m → ℝ, (∫ x0 : ℝ, g (x0, rest) ∂ν) ∂restProd :=
      MeasureTheory.integral_prod_symm g hg_int
    have hrestzero : ∀ rest : Fin m → ℝ,
        (∫ x0 : ℝ, g (x0, rest) ∂ν) = 0 := by
      intro rest
      simpa [g] using hzero rest
    calc
      (∫ ω : Ω, G (fun r => X (idx r) ω) ∂μ)
          = ∫ x, G x ∂prod := by
              simpa [Function.comp, T] using
                (hLaw.integral_comp hGmeas.aestronglyMeasurable)
      _ = ∫ y : ℝ × (Fin m → ℝ), g y ∂(ν.prod restProd) := hsplit_int
      _ = ∫ rest : Fin m → ℝ,
            (∫ x0 : ℝ, g (x0, rest) ∂ν) ∂restProd := hfubini
      _ = 0 := by simp [hrestzero]
  refine ⟨h_cross_int, ?_⟩
  have hzero_int : (∫ ω : Ω,
      inner ℝ (ψ (X i ω, X j ω)) (ψ (X k ω, X l ω)) ∂μ) = 0 := by
    by_cases hi_shared : i = k ∨ i = l
    · rcases hi_shared with hik | hil
      · let idx3 : Fin 3 → ℕ := ![j, i, l]
        have hjl : j ≠ l := by
          intro h
          exact hne (Prod.ext hik h)
        have hidx3 : Function.Injective idx3 := by
          intro r s hrs
          fin_cases r <;> fin_cases s <;> simp [idx3] at hrs ⊢ <;> omega
        let G3 : (Fin 3 → ℝ) → ℝ := fun x =>
          inner ℝ (ψ (x 1, x 0)) (ψ (x 1, x 2))
        have hG3_meas : Measurable G3 := by
          have hψ1 : Measurable (fun x : Fin 3 → ℝ => ψ (x 1, x 0)) :=
            hψ_meas.comp ((measurable_pi_apply (1 : Fin 3)).prodMk
              (measurable_pi_apply (0 : Fin 3)))
          have hψ2 : Measurable (fun x : Fin 3 → ℝ => ψ (x 1, x 2)) :=
            hψ_meas.comp ((measurable_pi_apply (1 : Fin 3)).prodMk
              (measurable_pi_apply (2 : Fin 3)))
          exact hψ1.inner hψ2
        have hG3_comp : (fun ω : Ω => G3 (fun r : Fin 3 => X (idx3 r) ω)) =
            (fun ω : Ω =>
              inner ℝ (ψ (X i ω, X j ω)) (ψ (X k ω, X l ω))) := by
          funext ω
          simp [G3, idx3, hik]
        have hG3_int : Integrable (fun ω : Ω =>
            G3 (fun r : Fin 3 => X (idx3 r) ω)) μ := by
          simpa [hG3_comp] using h_cross_int
        have hzero0 : ∀ rest : Fin 2 → ℝ,
            (∫ x0 : ℝ, G3 (Fin.cons x0 rest) ∂ν) = 0 := by
          intro rest
          have hcongr : (fun x0 : ℝ => G3 (Fin.cons x0 rest)) =
              (fun x0 : ℝ =>
                inner ℝ (ψ (rest 0, rest 1)) (ψ (rest 0, x0))) := by
            funext x0
            have h0 : (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (0 : Fin 3) = x0 := rfl
            have h1 : (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (1 : Fin 3) = rest 0 := by
              change (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (Fin.succ (0 : Fin 2)) = rest 0
              rfl
            have h2 : (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (2 : Fin 3) = rest 1 := by
              change (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (Fin.succ (1 : Fin 2)) = rest 1
              rfl
            simp only [G3, h0, h1, h2]
            rw [real_inner_comm]
          rw [hcongr, integral_inner (hψ_right_int (rest 0)) (ψ (rest 0, rest 1)),
            hψ_right_zero (rest 0)]
          simp
        have hz := h_int_zero_tuple 2 idx3 hidx3 G3
          hG3_meas hG3_int hzero0
        simpa [idx3, G3, hik] using hz
      · let idx3 : Fin 3 → ℕ := ![j, i, k]
        have hidx3 : Function.Injective idx3 := by
          intro r s hrs
          fin_cases r <;> fin_cases s <;> simp [idx3] at hrs ⊢ <;> omega
        let G3 : (Fin 3 → ℝ) → ℝ := fun x =>
          inner ℝ (ψ (x 1, x 0)) (ψ (x 2, x 1))
        have hG3_meas : Measurable G3 := by
          have hψ1 : Measurable (fun x : Fin 3 → ℝ => ψ (x 1, x 0)) :=
            hψ_meas.comp ((measurable_pi_apply (1 : Fin 3)).prodMk
              (measurable_pi_apply (0 : Fin 3)))
          have hψ2 : Measurable (fun x : Fin 3 → ℝ => ψ (x 2, x 1)) :=
            hψ_meas.comp ((measurable_pi_apply (2 : Fin 3)).prodMk
              (measurable_pi_apply (1 : Fin 3)))
          exact hψ1.inner hψ2
        have hG3_comp : (fun ω : Ω => G3 (fun r : Fin 3 => X (idx3 r) ω)) =
            (fun ω : Ω =>
              inner ℝ (ψ (X i ω, X j ω)) (ψ (X k ω, X l ω))) := by
          funext ω
          simp [G3, idx3, hil]
        have hG3_int : Integrable (fun ω : Ω =>
            G3 (fun r : Fin 3 => X (idx3 r) ω)) μ := by
          simpa [hG3_comp] using h_cross_int
        have hzero0 : ∀ rest : Fin 2 → ℝ,
            (∫ x0 : ℝ, G3 (Fin.cons x0 rest) ∂ν) = 0 := by
          intro rest
          have hcongr : (fun x0 : ℝ => G3 (Fin.cons x0 rest)) =
              (fun x0 : ℝ =>
                inner ℝ (ψ (rest 1, rest 0)) (ψ (rest 0, x0))) := by
            funext x0
            have h0 : (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (0 : Fin 3) = x0 := rfl
            have h1 : (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (1 : Fin 3) = rest 0 := by
              change (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (Fin.succ (0 : Fin 2)) = rest 0
              rfl
            have h2 : (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (2 : Fin 3) = rest 1 := by
              change (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (Fin.succ (1 : Fin 2)) = rest 1
              rfl
            simp only [G3, h0, h1, h2]
            rw [real_inner_comm]
          rw [hcongr, integral_inner (hψ_right_int (rest 0)) (ψ (rest 1, rest 0)),
            hψ_right_zero (rest 0)]
          simp
        have hz := h_int_zero_tuple 2 idx3 hidx3 G3
          hG3_meas hG3_int hzero0
        simpa [idx3, G3, hil] using hz
    · have hi_free : i ≠ k ∧ i ≠ l := by
        simpa [not_or] using hi_shared
      by_cases hj_shared : j = k ∨ j = l
      · rcases hj_shared with hjk | hjl
        · let idx3 : Fin 3 → ℕ := ![i, j, l]
          have hidx3 : Function.Injective idx3 := by
            intro r s hrs
            fin_cases r <;> fin_cases s <;> simp [idx3] at hrs ⊢ <;> omega
          let G3 : (Fin 3 → ℝ) → ℝ := fun x =>
            inner ℝ (ψ (x 0, x 1)) (ψ (x 1, x 2))
          have hG3_meas : Measurable G3 := by
            have hψ1 : Measurable (fun x : Fin 3 → ℝ => ψ (x 0, x 1)) :=
              hψ_meas.comp ((measurable_pi_apply (0 : Fin 3)).prodMk
                (measurable_pi_apply (1 : Fin 3)))
            have hψ2 : Measurable (fun x : Fin 3 → ℝ => ψ (x 1, x 2)) :=
              hψ_meas.comp ((measurable_pi_apply (1 : Fin 3)).prodMk
                (measurable_pi_apply (2 : Fin 3)))
            exact hψ1.inner hψ2
          have hG3_comp : (fun ω : Ω => G3 (fun r : Fin 3 => X (idx3 r) ω)) =
              (fun ω : Ω =>
                inner ℝ (ψ (X i ω, X j ω)) (ψ (X k ω, X l ω))) := by
            funext ω
            simp [G3, idx3, hjk]
          have hG3_int : Integrable (fun ω : Ω =>
              G3 (fun r : Fin 3 => X (idx3 r) ω)) μ := by
            simpa [hG3_comp] using h_cross_int
          have hzero0 : ∀ rest : Fin 2 → ℝ,
              (∫ x0 : ℝ, G3 (Fin.cons x0 rest) ∂ν) = 0 := by
            intro rest
            have hcongr : (fun x0 : ℝ => G3 (Fin.cons x0 rest)) =
                (fun x0 : ℝ =>
                  inner ℝ (ψ (rest 0, rest 1)) (ψ (x0, rest 0))) := by
              funext x0
              have h0 : (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (0 : Fin 3) = x0 := rfl
              have h1 : (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (1 : Fin 3) = rest 0 := by
                change (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (Fin.succ (0 : Fin 2)) = rest 0
                rfl
              have h2 : (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (2 : Fin 3) = rest 1 := by
                change (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (Fin.succ (1 : Fin 2)) = rest 1
                rfl
              simp only [G3, h0, h1, h2]
              rw [real_inner_comm]
            rw [hcongr, integral_inner (hψ_left_int (rest 0)) (ψ (rest 0, rest 1)),
              hψ_left_zero (rest 0)]
            simp
          have hz := h_int_zero_tuple 2 idx3 hidx3 G3
            hG3_meas hG3_int hzero0
          simpa [idx3, G3, hjk] using hz
        · let idx3 : Fin 3 → ℕ := ![i, j, k]
          have hik_ne : i ≠ k := hi_free.1
          have hidx3 : Function.Injective idx3 := by
            intro r s hrs
            fin_cases r <;> fin_cases s <;> simp [idx3] at hrs ⊢ <;> omega
          let G3 : (Fin 3 → ℝ) → ℝ := fun x =>
            inner ℝ (ψ (x 0, x 1)) (ψ (x 2, x 1))
          have hG3_meas : Measurable G3 := by
            have hψ1 : Measurable (fun x : Fin 3 → ℝ => ψ (x 0, x 1)) :=
              hψ_meas.comp ((measurable_pi_apply (0 : Fin 3)).prodMk
                (measurable_pi_apply (1 : Fin 3)))
            have hψ2 : Measurable (fun x : Fin 3 → ℝ => ψ (x 2, x 1)) :=
              hψ_meas.comp ((measurable_pi_apply (2 : Fin 3)).prodMk
                (measurable_pi_apply (1 : Fin 3)))
            exact hψ1.inner hψ2
          have hG3_comp : (fun ω : Ω => G3 (fun r : Fin 3 => X (idx3 r) ω)) =
              (fun ω : Ω =>
                inner ℝ (ψ (X i ω, X j ω)) (ψ (X k ω, X l ω))) := by
            funext ω
            simp [G3, idx3, hjl]
          have hG3_int : Integrable (fun ω : Ω =>
              G3 (fun r : Fin 3 => X (idx3 r) ω)) μ := by
            simpa [hG3_comp] using h_cross_int
          have hzero0 : ∀ rest : Fin 2 → ℝ,
              (∫ x0 : ℝ, G3 (Fin.cons x0 rest) ∂ν) = 0 := by
            intro rest
            have hcongr : (fun x0 : ℝ => G3 (Fin.cons x0 rest)) =
                (fun x0 : ℝ =>
                  inner ℝ (ψ (rest 1, rest 0)) (ψ (x0, rest 0))) := by
              funext x0
              have h0 : (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (0 : Fin 3) = x0 := rfl
              have h1 : (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (1 : Fin 3) = rest 0 := by
                change (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (Fin.succ (0 : Fin 2)) = rest 0
                rfl
              have h2 : (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (2 : Fin 3) = rest 1 := by
                change (Fin.cons (α := fun _ : Fin 3 => ℝ) x0 rest) (Fin.succ (1 : Fin 2)) = rest 1
                rfl
              simp only [G3, h0, h1, h2]
              rw [real_inner_comm]
            rw [hcongr, integral_inner (hψ_left_int (rest 0)) (ψ (rest 1, rest 0)),
              hψ_left_zero (rest 0)]
            simp
          have hz := h_int_zero_tuple 2 idx3 hidx3 G3
            hG3_meas hG3_int hzero0
          simpa [idx3, G3, hjl] using hz
      · have hj_free : j ≠ k ∧ j ≠ l := by
          simpa [not_or] using hj_shared
        let idx4 : Fin 4 → ℕ := ![i, j, k, l]
        have hidx4 : Function.Injective idx4 := by
          intro r s hrs
          fin_cases r <;> fin_cases s <;> simp [idx4] at hrs ⊢ <;> omega
        let G4 : (Fin 4 → ℝ) → ℝ := fun x =>
          inner ℝ (ψ (x 0, x 1)) (ψ (x 2, x 3))
        have hG4_meas : Measurable G4 := by
          have hψ1 : Measurable (fun x : Fin 4 → ℝ => ψ (x 0, x 1)) :=
            hψ_meas.comp ((measurable_pi_apply (0 : Fin 4)).prodMk
              (measurable_pi_apply (1 : Fin 4)))
          have hψ2 : Measurable (fun x : Fin 4 → ℝ => ψ (x 2, x 3)) :=
            hψ_meas.comp ((measurable_pi_apply (2 : Fin 4)).prodMk
              (measurable_pi_apply (3 : Fin 4)))
          exact hψ1.inner hψ2
        have hG4_comp : (fun ω : Ω => G4 (fun r : Fin 4 => X (idx4 r) ω)) =
            (fun ω : Ω =>
              inner ℝ (ψ (X i ω, X j ω)) (ψ (X k ω, X l ω))) := by
          funext ω
          simp [G4, idx4]
        have hG4_int : Integrable (fun ω : Ω =>
            G4 (fun r : Fin 4 => X (idx4 r) ω)) μ := by
          simpa [hG4_comp] using h_cross_int
        have hzero0 : ∀ rest : Fin 3 → ℝ,
            (∫ x0 : ℝ, G4 (Fin.cons x0 rest) ∂ν) = 0 := by
          intro rest
          have hvec_int : Integrable (fun w : ℝ => ψ (w, rest 0)) ν :=
            hψ_left_int (rest 0)
          have hvec_zero : (∫ w : ℝ, ψ (w, rest 0) ∂ν) = 0 :=
            hψ_left_zero (rest 0)
          have hcongr : (fun x0 : ℝ => G4 (Fin.cons x0 rest)) =
              (fun x0 : ℝ =>
                inner ℝ (ψ (rest 1, rest 2)) (ψ (x0, rest 0))) := by
            funext x0
            have h0 : (Fin.cons (α := fun _ : Fin 4 => ℝ) x0 rest) (0 : Fin 4) = x0 := rfl
            have h1 : (Fin.cons (α := fun _ : Fin 4 => ℝ) x0 rest) (1 : Fin 4) = rest 0 := by
              change (Fin.cons (α := fun _ : Fin 4 => ℝ) x0 rest) (Fin.succ (0 : Fin 3)) = rest 0
              rfl
            have h2 : (Fin.cons (α := fun _ : Fin 4 => ℝ) x0 rest) (2 : Fin 4) = rest 1 := by
              change (Fin.cons (α := fun _ : Fin 4 => ℝ) x0 rest) (Fin.succ (1 : Fin 3)) = rest 1
              rfl
            have h3 : (Fin.cons (α := fun _ : Fin 4 => ℝ) x0 rest) (3 : Fin 4) = rest 2 := by
              change (Fin.cons (α := fun _ : Fin 4 => ℝ) x0 rest) (Fin.succ (2 : Fin 3)) = rest 2
              rfl
            simp only [G4, h0, h1, h2, h3]
            rw [real_inner_comm]
          rw [hcongr, integral_inner hvec_int (ψ (rest 1, rest 2)), hvec_zero]
          simp
        have hz := h_int_zero_tuple 3 idx4 hidx4 G4
          hG4_meas hG4_int hzero0
        simpa [idx4, G4] using hz
  exact hzero_int
  /- @proof-region region.target-node.session.c2d127ff6247451b end -/

end Statlib.Imported

