import Lean
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Vocabulary
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Base

import Statlib.StatFoundation.Convergence.CentralLimitTheorem.LindebergFeller

namespace PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound
open CategoricalLowerBound

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound

set_option autoImplicit false in
theorem statopia_math_node_569403535_223ec797 : ∀ {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    (Theta : Set (Vec p)) (theta0 : Vec p) (hzero : theta0 ∈ interior Theta)
    (P : Vec p → ProbabilityMeasure (Fin k))
    (hpi : ∀ j : Fin k, 0 < cellVector (P theta0) j)
    (B : Vec p →L[ℝ] Vec k)
    (hB : HasFDerivWithinAt (fun theta : Vec p => cellVector (P theta)) B Theta theta0)
    (H : Set (Vec p)) (hHnonempty : H.Nonempty) (hHcompact : IsCompact H)
    (gammaSeq : ℕ → ℝ) (hgammaPos : ∀ n : ℕ, 0 < n → 0 < gammaSeq n)
    (hgamma : Tendsto gammaSeq atTop (𝓝 0))
    (htau : Tendsto (fun n : ℕ => (n : ℝ) * gammaSeq n) atTop atTop)
    (lam : ℝ≥0∞) (hlam : lam < ⊤)
    (hlambda : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) * gammaSeq n ^ 2))
      atTop (𝓝 lam)),
    let pi0 : Vec k := cellVector (P theta0)
    let limitLaw : Vec p → Measure (CountSpace k) := gaussianCount pi0 B lam.toReal
    let countLaw : ℕ → Vec p → Measure (CountSpace k) := fun n h =>
      let s : ℝ := Real.sqrt ((n : ℝ)⁻¹ + (((n : ℝ) * gammaSeq n) ^ 2)⁻¹)
      let sample : Measure (Fin n → Fin k) :=
        Measure.pi (fun _ : Fin n => (P (theta0 + s • h) : Measure (Fin k)))
      Measure.comap (fun a : CountSpace k => a.val) <|
        Measure.map (fun x : Fin n → Fin k => fun j : Fin k =>
          gammaSeq n * ((∑ i : Fin n, if x i = j then (1 : ℝ) else 0) - (n : ℝ) * pi0 j))
          sample
    (∀ f : BoundedContinuousFunction (CountSpace k) ℝ,
      Tendsto (fun n : ℕ => ⨆ h : {h : Vec p // h ∈ H},
        |(∫ a, f a ∂(countLaw n h.val)) - (∫ a, f a ∂(limitLaw h.val))|)
        atTop (𝓝 0)) ∧
    (lam = 0 → ∀ h : {h : Vec p // h ∈ H},
      ∃ a : CountSpace k, a.val = (B h.val).ofLp ∧ limitLaw h.val = Measure.dirac a) := by
  /- @proof-region region.external.82e455c96ba05745ddff12addc54c299 begin -/
  intro k p hk hp Theta theta0 hzero P hpi B hB H hHnonempty hHcompact
    gammaSeq hgammaPos hgamma htau lam hlam hlambda
  dsimp only
  have hcell : ∀ θ : Vec p, ∑ j : Fin k, cellVector (P θ) j = 1 := by
    intro θ
    change ∑ j : Fin k, (P θ : Measure (Fin k)).real {j} = 1
    rw [sum_measureReal_singleton]
    simp
  have hder := hB.hasFDerivAt (mem_interior_iff_mem_nhds.mp hzero)
  let S : Vec k →L[ℝ] ℝ :=
    ∑ j : Fin k, (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).toContinuousLinearMap
  have hS (v : Vec k) : S v = ∑ j : Fin k, v j := by
    simp [S]
  have hBsum (h : Vec p) : ∑ j : Fin k, B h j = 0 := by
    have hd := S.hasFDerivAt.comp theta0 hder
    have he : S ∘ (fun θ : Vec p => cellVector (P θ)) = fun _ => (1 : ℝ) := by
      funext θ
      exact (hS _).trans (hcell θ)
    rw [he] at hd
    have hz := hd.unique (hasFDerivAt_const (1 : ℝ) theta0)
    rw [← hS]
    change (S.comp B) h = 0
    rw [hz]
    rfl
  have hsub : MeasurableEmbedding (fun a : CountSpace k => a.val) := by
    apply MeasurableEmbedding.subtype_coe
    exact (show Continuous (fun v : Fin k → ℝ => ∑ j : Fin k, v j) by fun_prop).measurable
      (measurableSet_singleton (0 : ℝ))
  constructor
  · intro f
    let s (n : ℕ) : ℝ := Real.sqrt ((n : ℝ)⁻¹ + (((n : ℝ) * gammaSeq n) ^ 2)⁻¹)
    let Y (n : ℕ) (x : Fin n → Fin k) : CountSpace k :=
      ⟨fun j => gammaSeq n * ((∑ i : Fin n, if x i = j then (1 : ℝ) else 0) -
        (n : ℝ) * cellVector (P theta0) j), by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hcell theta0,
          Finset.sum_comm]
        simp⟩
    let Z (h : Vec p) (u : Fin k → ℝ) : CountSpace k :=
      ⟨fun i => Real.sqrt (1 + lam.toReal) * B h i +
        Real.sqrt lam.toReal * (u i - cellVector (P theta0) i * ∑ j : Fin k, u j), by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hBsum,
          Finset.sum_sub_distrib, ← Finset.sum_mul, hcell theta0]
        ring⟩
    have hY (n : ℕ) : Measurable (Y n) := by
      exact Measurable.of_discrete
    have hZ (h : Vec p) : Continuous (Z h) := by
      apply Continuous.subtype_mk
      fun_prop
    let U : Measure (Fin k → ℝ) :=
      Measure.pi (fun j : Fin k => gaussianReal 0 (Real.toNNReal (cellVector (P theta0) j)))
    let M (n : ℕ) (h : Vec p) : Measure (Fin n → Fin k) :=
      Measure.pi (fun _ : Fin n => (P (theta0 + s n • h) : Measure (Fin k)))
    letI : IsProbabilityMeasure U := by dsimp [U]; infer_instance
    letI (n : ℕ) (h : Vec p) : IsProbabilityMeasure (M n h) := by dsimp [M]; infer_instance
    have hmapY (n : ℕ) (h : Vec p) :
        Measure.comap (fun a : CountSpace k => a.val)
          (Measure.map (fun x : Fin n → Fin k => (Y n x).val) (M n h)) =
        Measure.map (Y n) (M n h) := by
      change Measure.comap (fun a : CountSpace k => a.val)
        (Measure.map ((fun a : CountSpace k => a.val) ∘ Y n) (M n h)) = _
      rw [← Measure.map_map hsub.measurable (hY n), hsub.comap_map]
    have hmapZ (h : Vec p) : gaussianCount (cellVector (P theta0)) B lam.toReal h =
        Measure.map (Z h) U := by
      unfold gaussianCount
      change Measure.comap (fun a : CountSpace k => a.val)
        (Measure.map ((fun a : CountSpace k => a.val) ∘ Z h) U) = _
      rw [← Measure.map_map hsub.measurable (hZ h).measurable, hsub.comap_map]
    change Tendsto (fun n : ℕ => ⨆ h : {h : Vec p // h ∈ H},
      |(∫ a, f a ∂(Measure.comap (fun a : CountSpace k => a.val)
        (Measure.map (fun x => (Y n x).val) (M n h.val)))) -
        (∫ a, f a ∂(gaussianCount (cellVector (P theta0)) B lam.toReal h.val))|)
      atTop (𝓝 0)
    simp only [hmapY, hmapZ]
    let A (n : ℕ) (h : Vec p) := ∫ a, f a ∂(Measure.map (Y n) (M n h))
    let D (h : Vec p) := ∫ a, f a ∂(Measure.map (Z h) U)
    change Tendsto (fun n => ⨆ h : {h : Vec p // h ∈ H}, |A n h.val - D h.val|)
      atTop (𝓝 0)
    have hD (x : ℕ → Vec p) (h : Vec p) (hx : Tendsto x atTop (𝓝 h)) :
        Tendsto (D ∘ x) atTop (𝓝 (D h)) := by
      simp only [D,
        integral_map (hZ _).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      · intro n
        exact (f.continuous.comp (hZ (x n))).measurable.aestronglyMeasurable
      · exact integrable_const _
      · exact fun n => Eventually.of_forall fun u => f.norm_coe_le_norm _
      · apply Eventually.of_forall
        intro u
        have hc : Continuous (fun v => Z v u) := by
          apply Continuous.subtype_mk
          fun_prop
        exact (f.continuous.comp hc).continuousAt.tendsto.comp hx
    have hA (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (x : ℕ → Vec p)
        (h : Vec p) (hx : Tendsto x atTop (𝓝 h)) :
        Tendsto (fun n => A (m n) (x n)) atTop (𝓝 (D h)) := by
      let τ (n : ℕ) : ℝ := (n : ℝ) * gammaSeq n
      let L (n : ℕ) : ℝ := (n : ℝ) * gammaSeq n ^ 2
      have hL : Tendsto L atTop (𝓝 lam.toReal) := by
        have ht := (ENNReal.tendsto_toReal hlam.ne).comp hlambda
        have he (n : ℕ) : (ENNReal.ofReal (L n)).toReal = L n :=
          ENNReal.toReal_ofReal (by dsimp [L]; positivity)
        exact ht.congr (fun n => he n)
      have hs : Tendsto s atTop (𝓝 0) := by
        have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hi : Tendsto (fun n => (τ n ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp htau)
        simpa only [s, τ, add_zero, Real.sqrt_zero] using (hn.add hi).sqrt
      have hscale : Tendsto (fun n => τ n * s n) atTop (𝓝 (Real.sqrt (1 + lam.toReal))) := by
        have ht := (tendsto_const_nhds.add hL : Tendsto (fun n => 1 + L n) atTop _).sqrt
        apply ht.congr'
        filter_upwards [eventually_atTop.2 ⟨1, fun n hn => hn⟩] with n (hn : 1 ≤ n)
        have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
        have hg := hgammaPos n (by omega)
        have hτ : 0 < τ n := mul_pos hn' hg
        have hsq : τ n ^ 2 * ((n : ℝ)⁻¹ + (τ n ^ 2)⁻¹) = 1 + L n := by
          rw [mul_add, mul_inv_cancel₀ (by positivity : τ n ^ 2 ≠ 0)]
          dsimp [τ, L]
          field_simp
          <;> ring
        calc
          Real.sqrt (1 + L n) = Real.sqrt (τ n ^ 2 * ((n : ℝ)⁻¹ + (τ n ^ 2)⁻¹)) := by rw [hsq]
          _ = τ n * s n := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ.le]
      let w (n : ℕ) := theta0 + s (m n) • x n
      let q (n : ℕ) := cellVector (P (w n))
      have hw : Tendsto w atTop (𝓝 theta0) := by
        simpa only [w, zero_smul, add_zero] using tendsto_const_nhds.add ((hs.comp hm).smul hx)
      have hq : Tendsto q atTop (𝓝 (cellVector (P theta0))) := hder.continuousAt.tendsto.comp hw
      let π₀ := cellVector (P theta0)
      let r (n : ℕ) := q n - π₀ - B (w n - theta0)
      have hr : Tendsto (fun n => τ (m n) • r n) atTop (𝓝 0) := by
        have hd : HasFDerivAtFilter (fun v => cellVector (P v)) B theta0 (𝓝 theta0) := hder
        have ho := (hasFDerivAtFilter_iff_isLittleO.mp hd).comp_tendsto hw
        have he (n : ℕ) : w n - theta0 = s (m n) • x n := by dsimp [w]; abel
        let R := Real.sqrt (1 + lam.toReal) * ‖h‖ + 1
        have hR : 0 < R := by dsimp [R]; positivity
        have hnorm : Tendsto (fun n => ‖τ (m n) * s (m n)‖ * ‖x n‖) atTop
            (𝓝 (Real.sqrt (1 + lam.toReal) * ‖h‖)) := by
          have ht := ((hscale.comp hm).norm.mul hx.norm)
          simpa only [Real.norm_eq_abs (Real.sqrt _), abs_of_nonneg (Real.sqrt_nonneg _)] using ht
        have hev : ∀ᶠ n in atTop, ‖τ (m n) * s (m n)‖ * ‖x n‖ < R := by
          exact hnorm.eventually (p := fun y => y < R) (eventually_lt_nhds (by dsimp [R]; linarith))
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [ho.bound (div_pos hε hR), hev] with n hn hn'
        change ‖r n‖ ≤ (ε / R) * ‖w n - theta0‖ at hn
        rw [he, norm_smul] at hn
        rw [dist_zero_right, norm_smul]
        have hb' := mul_le_mul_of_nonneg_left hn (norm_nonneg (τ (m n)))
        have he' : ‖τ (m n)‖ * (ε / R * (‖s (m n)‖ * ‖x n‖)) =
            ε / R * (‖τ (m n) * s (m n)‖ * ‖x n‖) := by
          rw [norm_mul (τ (m n)) (s (m n))]
          ring
        rw [he'] at hb'
        exact hb'.trans_lt ((mul_lt_mul_of_pos_left hn' (div_pos hε hR)).trans_eq
          (by field_simp))
      have hshift : Tendsto (fun n => τ (m n) • (q n - π₀)) atTop
          (𝓝 (Real.sqrt (1 + lam.toReal) • B h)) := by
        have ht := ((hscale.comp hm).smul (B.continuous.continuousAt.tendsto.comp hx)).add hr
        simp only [add_zero] at ht
        apply ht.congr
        intro n
        have he : w n - theta0 = s (m n) • x n := by dsimp [w]; abel
        dsimp [r]
        rw [he, B.map_smul, mul_smul, smul_sub]
        abel
      let C (v : CountSpace k) : Vec k := WithLp.toLp 2 v.val
      have hC : Continuous C := by
        change Continuous ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm ∘
          (fun a : CountSpace k => a.val))
        fun_prop
      let R (v : Vec k) : CountSpace k := ⟨fun j => v j - (S v) * π₀ j, by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, show ∑ j : Fin k, π₀ j = 1 from hcell theta0,
          mul_one, hS, sub_self]⟩
      have hR : Continuous R := by
        apply Continuous.subtype_mk
        change Continuous (fun v : Vec k => fun j : Fin k =>
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)) v j - (S v) * π₀ j)
        fun_prop
      have hRC (a : CountSpace k) : R (C a) = a := by
        have hz : S (C a) = 0 := (hS _).trans a.property
        apply Subtype.ext
        funext j
        change a.val j - S (C a) * π₀ j = a.val j
        rw [hz, zero_mul, sub_zero]
      let ν (n : ℕ) : ProbabilityMeasure (Vec k) :=
        ⟨Measure.map (C ∘ Y (m n)) (M (m n) (x n)),
          Measure.isProbabilityMeasure_map ((hC.measurable.comp (hY _)).aemeasurable)⟩
      let ν₀ : ProbabilityMeasure (Vec k) :=
        ⟨Measure.map (C ∘ Z h) U,
          Measure.isProbabilityMeasure_map ((hC.comp (hZ h)).measurable.aemeasurable)⟩
      have hcF (t : Vec k) : Tendsto (fun n => charFun (ν n : Measure (Vec k)) t) atTop
          (𝓝 (charFun (ν₀ : Measure (Vec k)) t)) := by
        let a (v : Vec k) : ℝ := ∑ j : Fin k, t j * v j
        have ha (v : Vec k) : inner ℝ v t = a v := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [a, dotProduct]
        let E (y : ℝ) := Complex.exp ((y : ℂ) * Complex.I)
        have hE (v z : ℝ) : E (v + z) = E v * E z := by
          simp only [E, Complex.ofReal_add, add_mul, Complex.exp_add]
        have hEsum {ι : Type} [Fintype ι] (g : ι → ℝ) : E (∑ j, g j) = ∏ j, E (g j) := by
          simp only [E, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
        have hcont : Continuous E := by dsimp [E]; fun_prop
        let μ (n : ℕ) := (P (w n) : Measure (Fin k))
        let b (n : ℕ) (j : Fin k) : ℝ := t j - a (q n)
        let d (n : ℕ) : ℝ := a (τ (m n) • (q n - π₀))
        let F (n : ℕ) : ℂ := ∑ j : Fin k, (q n j : ℂ) * E (gammaSeq (m n) * b n j)
        have hYinner (n : ℕ) (u : Fin (m n) → Fin k) :
            a (C (Y (m n) u)) = d n + ∑ i : Fin (m n), gammaSeq (m n) * b n (u i) := by
          have hh (j : Fin k) : (C (Y (m n) u)) j = gammaSeq (m n) *
              ((∑ i : Fin (m n), if u i = j then (1 : ℝ) else 0) - (m n : ℝ) * π₀ j) := rfl
          have hd (j : Fin k) : (τ (m n) • (q n - π₀)) j = τ (m n) * (q n j - π₀ j) := rfl
          simp only [a, hh, d, hd, b]
          have hl (j : Fin k) : t j * (gammaSeq (m n) *
              ((∑ i : Fin (m n), if u i = j then (1 : ℝ) else 0) - (m n : ℝ) * π₀ j)) =
              gammaSeq (m n) * (∑ i : Fin (m n), if u i = j then t j else 0) -
                τ (m n) * (t j * π₀ j) := by
            have he : (∑ i : Fin (m n), if u i = j then t j else 0) =
                t j * ∑ i : Fin (m n), if u i = j then (1 : ℝ) else 0 := by
              rw [Finset.mul_sum]
              simp only [mul_ite, mul_one, mul_zero]
            rw [he]
            dsimp [τ]
            ring
          simp_rw [hl]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
          have hd' : (∑ j : Fin k, t j * (τ (m n) * (q n j - π₀ j))) =
              τ (m n) * ((∑ j : Fin k, t j * q n j) - ∑ j : Fin k, t j * π₀ j) := by
            rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun j _ => by ring)
          rw [hd', ← Finset.mul_sum, Finset.sum_sub_distrib]
          simp [τ]
          ring
        have hCFY (n : ℕ) : charFun (ν n : Measure (Vec k)) t = E (d n) * (F n) ^ (m n) := by
          rw [charFun_eq_integral_probChar]
          simp only [Real.probChar_apply, ha]
          change (∫ v, (E ∘ a) v ∂Measure.map (C ∘ Y (m n)) (M (m n) (x n))) = _
          have hca : Continuous a := by
            change Continuous (fun v : Vec k => ∑ j : Fin k, t j *
              (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)) v j)
            fun_prop
          rw [integral_map (hC.measurable.comp (hY _)).aemeasurable
            (hcont.comp hca).measurable.aestronglyMeasurable]
          simp only [Function.comp_apply, hYinner, hE, hEsum]
          rw [integral_const_mul]
          change E (d n) * (∫ u : Fin (m n) → Fin k, ∏ i, E (gammaSeq (m n) * b n (u i))
            ∂(Measure.pi (fun _ => μ n))) = _
          letI : IsProbabilityMeasure (μ n) := (P (w n)).property
          have hprod := integral_fintype_prod_eq_pow (ι := Fin (m n)) (μ := μ n)
            (fun j : Fin k => E (gammaSeq (m n) * b n j))
          rw [Fintype.card_fin] at hprod
          rw [hprod]
          congr 2
          rw [integral_fintype]
          · simp only [F, Complex.real_smul]
            rfl
          · apply Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
            exact Eventually.of_forall (fun j => (Complex.norm_exp_ofReal_mul_I _).le)
        have hca : Continuous a := by
          change Continuous (fun v : Vec k => ∑ j : Fin k, t j *
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)) v j)
          fun_prop
        let d₀ := a (Real.sqrt (1 + lam.toReal) • B h)
        let b₀ (j : Fin k) := t j - a π₀
        let V₀ := ∑ j : Fin k, π₀ j * (b₀ j) ^ 2
        have hD₀ : Tendsto (fun n => E (d n)) atTop (𝓝 (E d₀)) :=
          (hcont.comp hca).continuousAt.tendsto.comp hshift
        have hZinner (u : Fin k → ℝ) : a (C (Z h u)) =
            d₀ + ∑ j : Fin k, (Real.sqrt lam.toReal * b₀ j) * u j := by
          have he (j : Fin k) : (C (Z h u)) j = Real.sqrt (1 + lam.toReal) * B h j +
              Real.sqrt lam.toReal * (u j - π₀ j * ∑ l : Fin k, u l) := rfl
          have hd (j : Fin k) : (Real.sqrt (1 + lam.toReal) • B h) j =
              Real.sqrt (1 + lam.toReal) * B h j := rfl
          simp only [a, he, d₀, hd, b₀]
          rw [← Finset.sum_add_distrib]
          have hl (j : Fin k) : t j * (Real.sqrt (1 + lam.toReal) * B h j +
              Real.sqrt lam.toReal * (u j - π₀ j * ∑ l : Fin k, u l)) =
              t j * (Real.sqrt (1 + lam.toReal) * B h j) +
                Real.sqrt lam.toReal * (t j * u j - (t j * π₀ j) * ∑ l : Fin k, u l) := by ring
          have hr' (j : Fin k) : Real.sqrt lam.toReal * (t j - ∑ l : Fin k, t l * π₀ l) * u j =
              Real.sqrt lam.toReal * (t j * u j - (∑ l : Fin k, t l * π₀ l) * u j) := by ring
          simp_rw [hl, hr', Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hCFZ : charFun (ν₀ : Measure (Vec k)) t =
            E d₀ * Complex.exp (-(↑(lam.toReal * V₀) : ℂ) / 2) := by
          rw [charFun_eq_integral_probChar]
          simp only [Real.probChar_apply, ha]
          change (∫ v, (E ∘ a) v ∂Measure.map (C ∘ Z h) U) = _
          rw [integral_map (hC.comp (hZ h)).measurable.aemeasurable
            (hcont.comp hca).measurable.aestronglyMeasurable]
          simp only [Function.comp_apply, hZinner, hE, hEsum]
          rw [integral_const_mul]
          dsimp only [U]
          have hp' := integral_fintype_prod_eq_prod
            (μ := fun j : Fin k => gaussianReal 0 (Real.toNNReal (π₀ j)))
            (fun j (v : ℝ) => E (Real.sqrt lam.toReal * b₀ j * v))
          change E d₀ * (∫ u : Fin k → ℝ, ∏ j, E (Real.sqrt lam.toReal * b₀ j * u j)
            ∂Measure.pi (fun j => gaussianReal 0 (Real.toNNReal (π₀ j)))) = _
          rw [hp']
          have hc (j : Fin k) :
              (∫ v : ℝ, E (Real.sqrt lam.toReal * b₀ j * v)
                ∂gaussianReal 0 (Real.toNNReal (π₀ j))) =
                Complex.exp (-(↑(lam.toReal * (π₀ j * b₀ j ^ 2)) : ℂ) / 2) := by
            have hg := charFun_gaussianReal (μ := 0) (v := Real.toNNReal (π₀ j))
              (Real.sqrt lam.toReal * b₀ j)
            rw [charFun_eq_integral_probChar] at hg
            simp only [Real.probChar_apply] at hg
            have hl : (∫ v : ℝ, E (Real.sqrt lam.toReal * b₀ j * v)
                ∂gaussianReal 0 (Real.toNNReal (π₀ j))) = _ := hg
            rw [hl]
            congr 1
            rw [Real.coe_toNNReal _ (hpi j).le]
            simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_mul,
              Complex.ofReal_pow, mul_pow]
            rw [← Complex.ofReal_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
            ring
          simp_rw [hc, ← Complex.exp_sum]
          congr 2
          simp only [V₀, Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_div,
            ← Finset.sum_neg_distrib]
        rw [hCFZ]
        simp only [hCFY]
        apply hD₀.mul
        let g (n : ℕ) := gammaSeq (m n)
        let V (n : ℕ) := ∑ j : Fin k, q n j * (b n j) ^ 2
        let δ (n : ℕ) := F n - 1
        have hg : Tendsto g atTop (𝓝 0) := hgamma.comp hm
        have hqj (j : Fin k) : Tendsto (fun n => q n j) atTop (𝓝 (π₀ j)) := by
          have hc : Continuous (fun v : Vec k => v j) := by
            change Continuous (fun v : Vec k =>
              (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)) v j)
            fun_prop
          exact hc.continuousAt.tendsto.comp hq
        have hb (j : Fin k) : Tendsto (fun n => b n j) atTop (𝓝 (b₀ j)) :=
          tendsto_const_nhds.sub (hca.continuousAt.tendsto.comp hq)
        have hsum {K : Type} [AddCommMonoid K] [TopologicalSpace K] [ContinuousAdd K]
            (u : Fin k → ℕ → K) (v : Fin k → K)
            (hu : ∀ j, Tendsto (u j) atTop (𝓝 (v j))) :
            Tendsto (fun n => ∑ j, u j n) atTop (𝓝 (∑ j, v j)) := by
          classical
          have haux (J : Finset (Fin k)) :
              Tendsto (fun n => ∑ j ∈ J, u j n) atTop (𝓝 (∑ j ∈ J, v j)) := by
            induction J using Finset.induction_on with
            | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
            | insert j J hj ih =>
              simpa only [Finset.sum_insert hj] using (hu j).add ih
          exact haux Finset.univ
        have hV : Tendsto V atTop (𝓝 V₀) :=
          hsum _ _ (fun j => (hqj j).mul ((hb j).pow 2))
        have hcenter (n : ℕ) : ∑ j : Fin k, q n j * b n j = 0 := by
          simp only [b, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          rw [show (∑ j : Fin k, q n j) = 1 from hcell (w n), one_mul]
          simp [a, mul_comm]
        let e (n : ℕ) (j : Fin k) : ℂ := E (g n * b n j) -
          (1 + (↑(g n * b n j) : ℂ) * Complex.I - (↑((g n * b n j) ^ 2) : ℂ) / 2)
        have he (n : ℕ) (j : Fin k) : ‖e n j‖ ≤ ‖g n * b n j‖ ^ 3 * Real.exp ‖g n * b n j‖ := by
          have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp ((↑(g n * b n j) : ℂ) * Complex.I) 3
          have hp' (z : ℝ) :
              (∑ l ∈ Finset.range 3, ((z : ℂ) * Complex.I) ^ l / (l.factorial : ℂ)) =
                1 + (z : ℂ) * Complex.I - (↑(z ^ 2) : ℂ) / 2 := by
            norm_num [Finset.sum_range_succ, mul_pow, Complex.I_sq, Complex.ofReal_pow]
            ring
          simpa only [e, E, hp', norm_mul, Complex.norm_I, mul_one, Complex.norm_real] using hh
        have hδ (n : ℕ) : δ n = -(↑(g n ^ 2 * V n) : ℂ) / 2 +
            ∑ j : Fin k, (q n j : ℂ) * e n j := by
          have h1 : (∑ j : Fin k, (q n j : ℂ)) = 1 := by
            exact_mod_cast hcell (w n)
          have h0 : (∑ j : Fin k, (q n j : ℂ) * (b n j : ℂ)) = 0 := by
            exact_mod_cast hcenter n
          have h2 : (∑ j : Fin k, (q n j : ℂ) * (b n j : ℂ) ^ 2) = (V n : ℂ) := by
            simp only [V, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul]
          have heq (j : Fin k) : (q n j : ℂ) * e n j = (q n j : ℂ) * E (g n * b n j) -
              (q n j : ℂ) - ((g n : ℂ) * Complex.I) * ((q n j : ℂ) * (b n j : ℂ)) +
              ((g n : ℂ) ^ 2 / 2) * ((q n j : ℂ) * (b n j : ℂ) ^ 2) := by
            simp only [e, Complex.ofReal_mul, Complex.ofReal_pow]
            ring
          simp_rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [h1, h0, h2]
          change (∑ j, (q n j : ℂ) * E (g n * b n j)) - 1 = _
          push_cast
          ring
        have hδlim : Tendsto δ atTop (𝓝 0) := by
          have hh : Tendsto F atTop (𝓝 (∑ j : Fin k, (π₀ j : ℂ) * E 0)) := by
            apply hsum
            intro j
            have ht := (Complex.ofRealCLM.continuous.continuousAt.tendsto.comp (hqj j)).mul
              (hcont.continuousAt.tendsto.comp (hg.mul (hb j)))
            simpa only [Complex.ofRealCLM_apply, zero_mul, Function.comp_apply] using ht
          have h1 : (∑ j : Fin k, (π₀ j : ℂ)) = 1 := by exact_mod_cast hcell theta0
          simpa only [δ, E, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, h1, sub_self]
            using hh.sub (tendsto_const_nhds (x := (1 : ℂ)))
        have hscaled : Tendsto (fun n => (m n : ℂ) * δ n) atTop
            (𝓝 (-(↑(lam.toReal * V₀) : ℂ) / 2)) := by
          have hh (j : Fin k) : Tendsto (fun n => (m n : ℂ) * (q n j : ℂ) * e n j)
              atTop (𝓝 0) := by
            apply tendsto_zero_iff_norm_tendsto_zero.mpr
            let W (n : ℕ) := L (m n) * ‖g n‖ * ‖q n j‖ * ‖b n j‖ ^ 3 *
              Real.exp ‖g n * b n j‖
            have hW : Tendsto W atTop (𝓝 0) := by
              have ht := (((hL.comp hm).mul hg.norm).mul (hqj j).norm).mul ((hb j).norm.pow 3)
              have hv := Real.continuous_exp.continuousAt.tendsto.comp (hg.mul (hb j)).norm
              simpa only [W, norm_zero, zero_mul, mul_zero, Function.comp_apply] using ht.mul hv
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW
              (fun n => norm_nonneg _)
            intro n
            have hm' : 0 ≤ (m n : ℝ) := by positivity
            have hg' : ‖g n‖ ^ 2 = g n ^ 2 := by simp [Real.norm_eq_abs]
            calc
              ‖(m n : ℂ) * (q n j : ℂ) * e n j‖ =
                  (m n : ℝ) * ‖q n j‖ * ‖e n j‖ := by
                simp only [norm_mul, ← Complex.ofReal_natCast, Complex.norm_real,
                  Real.norm_eq_abs (m n : ℝ), abs_of_nonneg hm']
              _ ≤ (m n : ℝ) * ‖q n j‖ * (‖g n * b n j‖ ^ 3 * Real.exp ‖g n * b n j‖) :=
                mul_le_mul_of_nonneg_left (he n j) (by positivity)
              _ = W n := by
                have hpow : ‖g n‖ ^ 3 = g n ^ 2 * ‖g n‖ := by rw [← hg']; ring
                unfold W L
                rw [norm_mul (g n) (b n j), mul_pow, hpow]
                change _ = (m n : ℝ) * g n ^ 2 * ‖g n‖ * ‖q n j‖ * ‖b n j‖ ^ 3 * _
                ring
          have hrem := hsum (fun j n => (m n : ℂ) * (q n j : ℂ) * e n j) (fun _ => 0) hh
          simp only [Finset.sum_const_zero] at hrem
          have hlead : Tendsto (fun n => -(↑(L (m n) * V n) : ℂ) / 2) atTop
              (𝓝 (-(↑(lam.toReal * V₀) : ℂ) / 2)) := by
            exact ((Complex.ofRealCLM.continuous.continuousAt.tendsto.comp
              ((hL.comp hm).mul hV)).neg).div_const 2
          have ht := hlead.add hrem
          rw [add_zero] at ht
          apply ht.congr
          intro n
          simp only [hδ, mul_add, Finset.mul_sum]
          have heq : (m n : ℂ) * (-(↑(g n ^ 2 * V n) : ℂ) / 2) =
              -(↑(L (m n) * V n) : ℂ) / 2 := by
            simp only [L, g, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
            ring
          simp only [heq, mul_assoc]
        let l (n : ℕ) := Complex.log (1 + δ n)
        have hsmall : ∀ᶠ n in atTop, ‖δ n‖ < (1 / 2 : ℝ) := by
          exact hδlim.norm.eventually (p := fun y => y < (1 / 2 : ℝ))
            (eventually_lt_nhds (by norm_num))
        have hlog (z : ℂ) (hz : ‖z‖ < (1 / 2 : ℝ)) :
            ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
          have h₁ : Complex.logTaylor 2 z = z := by
            rw [show (2 : ℕ) = 1 + 1 by rfl, Complex.logTaylor_succ,
              show (1 : ℕ) = 0 + 1 by rfl, Complex.logTaylor_succ, Complex.logTaylor_zero]
            norm_num
          have hb' := Complex.norm_log_sub_logTaylor_le 1 (show ‖z‖ < 1 by linarith)
          rw [h₁] at hb'
          norm_num at hb'
          have hi : (1 - ‖z‖)⁻¹ ≤ 2 :=
            (inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)).2 (by norm_num; linarith)
          calc
            _ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hb'
            _ ≤ ‖z‖ ^ 2 * 2 / 2 := by gcongr
            _ = _ := by ring
        have hrem : Tendsto (fun n => (m n : ℂ) * (l n - δ n)) atTop (𝓝 0) := by
          apply tendsto_zero_iff_norm_tendsto_zero.mpr
          have hh := hscaled.norm.mul hδlim.norm
          rw [norm_zero, mul_zero] at hh
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
            (Eventually.of_forall fun n => norm_nonneg _)
          filter_upwards [hsmall] with n hn
          rw [norm_mul (m n : ℂ) (l n - δ n), norm_mul (m n : ℂ) (δ n), mul_assoc,
            ← pow_two]
          exact mul_le_mul_of_nonneg_left (hlog (δ n) hn) (norm_nonneg _)
        have ht := hscaled.add hrem
        rw [add_zero] at ht
        have hl : Tendsto (fun n => (m n : ℂ) * l n) atTop
            (𝓝 (-(↑(lam.toReal * V₀) : ℂ) / 2)) := by
          exact ht.congr (fun n => by ring)
        apply (Complex.continuous_exp.continuousAt.tendsto.comp hl).congr'
        filter_upwards [hsmall] with n hn
        have hne : 1 + δ n ≠ 0 := by
          intro hz
          have heq : δ n = -1 := by linear_combination hz
          rw [heq, norm_neg] at hn
          norm_num at hn
        change Complex.exp ((m n : ℂ) * l n) = F n ^ m n
        rw [Complex.exp_nat_mul, show Complex.exp (l n) = 1 + δ n from Complex.exp_log hne]
        simp only [δ, add_sub_cancel]
      have ht : Tendsto ν atTop (𝓝 ν₀) := by
        obtain ⟨ν', hν', ht⟩ :=
          Statlib.StatFoundation.Convergence.CramerWold.cramer_wold_charFun hcF
            (by rw [charFun_zero]; simp [Measure.real])
            (Statlib.StatFoundation.Convergence.CramerWold.continuous_charFun _).continuousAt
        have heq : ν' = ν₀ := ProbabilityMeasure.toMeasure_injective
          (Measure.ext_of_charFun (funext hν'))
        simpa only [heq] using ht
      have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
        (f.compContinuous ⟨R, hR⟩)
      have heY (n : ℕ) : (∫ a, (f.compContinuous ⟨R, hR⟩) a ∂(ν n : Measure (Vec k))) =
          A (m n) (x n) := by
        change (∫ a, (⇑f ∘ R) a ∂Measure.map (C ∘ Y (m n)) (M (m n) (x n))) = _
        rw [integral_map (hC.measurable.comp (hY _)).aemeasurable
          (f.continuous.comp hR).measurable.aestronglyMeasurable]
        unfold A
        rw [integral_map (hY _).aemeasurable f.continuous.measurable.aestronglyMeasurable]
        simp only [Function.comp_apply, hRC]
      have heZ : (∫ a, (f.compContinuous ⟨R, hR⟩) a ∂(ν₀ : Measure (Vec k))) = D h := by
        change (∫ a, (⇑f ∘ R) a ∂Measure.map (C ∘ Z h) U) = _
        rw [integral_map (hC.comp (hZ h)).measurable.aemeasurable
          (f.continuous.comp hR).measurable.aestronglyMeasurable]
        unfold D
        rw [integral_map (hZ h).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
        simp only [Function.comp_apply, hRC]
      simpa only [heY, heZ] using hi
    have hbound (n : ℕ) (h : Vec p) : |A n h - D h| ≤ ‖f‖ + ‖f‖ := by
      letI := Measure.isProbabilityMeasure_map (μ := M n h) (hY n).aemeasurable
      letI := Measure.isProbabilityMeasure_map (μ := U) (hZ h).measurable.aemeasurable
      have hi (μ : Measure (CountSpace k)) [IsProbabilityMeasure μ] :
          |∫ a, f a ∂μ| ≤ ‖f‖ := by
        simpa [Real.norm_eq_abs, Measure.real] using
          (norm_integral_le_of_norm_le_const (μ := μ)
            (Eventually.of_forall f.norm_coe_le_norm))
      exact (abs_sub ..).trans (add_le_add (hi _) (hi _))
    let E (n : ℕ) (h : {h : Vec p // h ∈ H}) := |A n h.val - D h.val|
    change Tendsto (fun n => ⨆ h, E n h) atTop (𝓝 0)
    obtain ⟨h₀, hh₀⟩ := hHnonempty
    letI : Nonempty {h : Vec p // h ∈ H} := ⟨⟨h₀, hh₀⟩⟩
    have hb (n : ℕ) : BddAbove (Set.range (E n)) := by
      refine ⟨‖f‖ + ‖f‖, ?_⟩
      rintro _ ⟨h, rfl⟩
      exact hbound n h.val
    have hn (n : ℕ) : 0 ≤ ⨆ h, E n h :=
      (abs_nonneg _).trans (le_ciSup (hb n) ⟨h₀, hh₀⟩)
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra! hbad
    have hchoose (N : ℕ) : ∃ n ≥ N, ∃ h, ε / 2 < E n h := by
      obtain ⟨n, hnN, he⟩ := hbad N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn n)] at he
      refine ⟨n, hnN, ?_⟩
      by_contra! hh
      have := ciSup_le hh
      linarith
    choose m hm x hx using hchoose
    have hm' : Tendsto m atTop atTop := by
      exact Filter.tendsto_atTop.2 fun N => eventually_atTop.2
        ⟨N, fun n hnN => hnN.trans (hm n)⟩
    obtain ⟨h, _, φ, hφ, hlim⟩ := hHcompact.tendsto_subseq (fun n => (x n).property)
    have htA := hA (m ∘ φ) (hm'.comp hφ.tendsto_atTop) (fun n => (x (φ n)).val) h hlim
    have htD := hD (fun n => (x (φ n)).val) h hlim
    have htE : Tendsto (fun n => E (m (φ n)) (x (φ n))) atTop (𝓝 0) := by
      simpa [E, Function.comp_def] using (htA.sub htD).abs
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htE (ε / 2) (by positivity)
    have hf := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hf
    exact (not_lt_of_ge (hx (φ N)).le) hf
  · intro hz h
    let a : CountSpace k := ⟨(B h.val).ofLp, hBsum h.val⟩
    refine ⟨a, rfl, ?_⟩
    subst lam
    unfold gaussianCount
    simp only [ENNReal.toReal_zero, add_zero, Real.sqrt_one, one_mul, Real.sqrt_zero,
      zero_mul]
    rw [Measure.map_const]
    simp only [measure_univ, one_smul]
    change Measure.comap (fun a : CountSpace k => a.val) (Measure.dirac a.val) = _
    rw [← Measure.map_dirac hsub.measurable a, hsub.comap_map]
  /- @proof-region region.external.82e455c96ba05745ddff12addc54c299 end -/

end Statlib.Imported

