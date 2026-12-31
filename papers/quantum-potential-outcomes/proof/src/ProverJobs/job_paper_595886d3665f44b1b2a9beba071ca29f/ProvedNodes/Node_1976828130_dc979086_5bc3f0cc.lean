import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Vocabulary
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base

import Statlib.StatFoundation.Convergence.CentralLimitTheorem.LindebergFeller

namespace PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1976828130_dc979086 : ∀ {Ω : ℕ → Type*} [∀ n : ℕ, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → ProbabilityMeasure (Ω n))
    (X : (n : ℕ) → Fin n → Ω n → ℝ)
    (hX : ∀ (n : ℕ) (m : Fin n), Measurable (X n m))
    (hIndep : ∀ n : ℕ, 0 < n → iIndepFun (X n) (P n).toMeasure)
    (hCenter : ∀ (n : ℕ) (m : Fin n),
      Integrable (X n m) (P n).toMeasure ∧
        (∫ ω : Ω n, X n m ω ∂(P n).toMeasure) = 0)
    (sigmaSq : ℝ) (hSigma : 0 < sigmaSq)
    (hSecond : Tendsto (fun n : ℕ => ∑ m : Fin n,
      ∫⁻ ω : Ω n, ENNReal.ofReal ((X n m ω) ^ (2 : ℕ)) ∂(P n).toMeasure)
      atTop (𝓝 (ENNReal.ofReal sigmaSq)))
    (hLindeberg : ∀ eps : ℝ, 0 < eps → Tendsto (fun n : ℕ => ∑ m : Fin n,
      ∫⁻ ω : Ω n in {ω : Ω n | eps < |X n m ω|},
        ENNReal.ofReal ((X n m ω) ^ (2 : ℕ)) ∂(P n).toMeasure) atTop (𝓝 0)),
    Tendsto (fun n : ℕ => (P n).map
      (f := fun ω : Ω n => ∑ m : Fin n, X n m ω)
      ((Finset.measurable_sum Finset.univ (fun m _ => hX n m)).aemeasurable))
      atTop (𝓝 (⟨gaussianReal 0 (Real.toNNReal sigmaSq), inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
  /- @proof-region region.external.5f0f218b0e7a81b75bcbbb2f1a9713eb begin -/
  classical
  intro Ω _ P X hX hIndep hCenter sigmaSq hSigma hSecond hLindeberg
  let A (n : ℕ) (m : Fin n) : ENNReal :=
    ∫⁻ ω, ENNReal.ofReal (X n m ω ^ 2) ∂(P n).toMeasure
  let V (n : ℕ) : ENNReal := ∑ m, A n m
  change Tendsto V atTop (𝓝 (ENNReal.ofReal sigmaSq)) at hSecond
  have hVfin : ∀ᶠ n in atTop, V n < ⊤ :=
    hSecond.eventually (gt_mem_nhds ENNReal.ofReal_lt_top)
  have hVpos : ∀ᶠ n in atTop, 0 < V n :=
    hSecond.eventually (lt_mem_nhds (ENNReal.ofReal_pos.mpr hSigma))
  have htail : ∀ᶠ n in atTop, 0 < n ∧ 0 < V n ∧ V n < ⊤ := by
    filter_upwards [hVpos, hVfin, show ∀ᶠ n : ℕ in atTop, 1 ≤ n by exact eventually_ge_atTop 1]
      with n hp hf hn
    exact ⟨hn, hp, hf⟩
  obtain ⟨N, hN⟩ := (eventually_atTop.1 htail)
  let k (n : ℕ) := N + n
  have hkN (n : ℕ) : N ≤ k n := by dsimp [k]; omega
  have hk (n : ℕ) : 0 < k n := (hN _ (hkN n)).1
  have hAk (n : ℕ) (m : Fin (k n)) : A (k n) m ≠ ⊤ := by
    apply ne_of_lt
    exact (ENNReal.sum_lt_top.mp (hN _ (hkN n)).2.2) m (Finset.mem_univ m)
  have hSq (n : ℕ) (m : Fin (k n)) :
      Integrable (fun ω => X (k n) m ω ^ 2) (P (k n)).toMeasure := by
    apply (lintegral_ofReal_ne_top_iff_integrable ((hX (k n) m).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun ω => sq_nonneg (X (k n) m ω)))).mp
    exact hAk n m
  let μ : Measure ((n : ℕ) → Ω n) := Measure.infinitePi (fun n => (P n).toMeasure)
  have hp (n : ℕ) : MeasurePreserving (Function.eval n) μ (P n).toMeasure :=
    measurePreserving_eval_infinitePi (fun n => (P n).toMeasure) n
  let Y (n : ℕ) (m : Fin (k n)) (ω : (i : ℕ) → Ω i) := X (k n) m (ω (k n))
  have hY (n : ℕ) (m : Fin (k n)) : Measurable (Y n m) :=
    (hX (k n) m).comp (hp (k n)).measurable
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hmap (n : ℕ) {β : Type} [MeasurableSpace β]
      (f : Ω (k n) → β) (hf : Measurable f) :
      Measure.map (fun ω => f (ω (k n))) μ = Measure.map f (P (k n)).toMeasure := by
    change Measure.map (f ∘ Function.eval (k n)) μ = _
    rw [← Measure.map_map hf (hp (k n)).measurable, (hp (k n)).2]
  have hYi (n : ℕ) : iIndepFun (Y n) μ := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun m => (hY n m).aemeasurable)).2
    have hm : Measurable (fun (ω : Ω (k n)) (m : Fin (k n)) => X (k n) m ω) := by
      fun_prop
    rw [show (fun ω m => Y n m ω) = (fun ω m => X (k n) m (ω (k n))) from rfl,
      hmap n _ hm, (iIndepFun_iff_map_fun_eq_pi_map (fun m => (hX (k n) m).aemeasurable)).1
        (hIndep _ (hk n))]
    congr 1
    funext m
    exact (hmap n _ (hX (k n) m)).symm
  have hint (n : ℕ) (f : Ω (k n) → ℝ) (hf : Measurable f) :
      (∫ ω, f (ω (k n)) ∂μ) = ∫ ω, f ω ∂(P (k n)).toMeasure := by
    have he := integral_map (μ := μ) (hp (k n)).measurable.aemeasurable hf.aestronglyMeasurable
    rw [(hp (k n)).2] at he
    exact he.symm
  have hYc (n : ℕ) (m : Fin (k n)) : ∫ ω, Y n m ω ∂μ = 0 :=
    (hint n _ (hX (k n) m)).trans (hCenter (k n) m).2
  have hYlp (n : ℕ) (m : Fin (k n)) : MemLp (Y n m) 2 μ :=
    ((memLp_two_iff_integrable_sq (hX (k n) m).aestronglyMeasurable).2
      (hSq n m)).comp_measurePreserving (hp (k n))
  let s (n : ℕ) := Real.sqrt (V (k n)).toReal
  have hVr (n : ℕ) : 0 < (V (k n)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (hN _ (hkN n)).2.1) (ne_of_lt (hN _ (hkN n)).2.2)
  have hs (n : ℕ) : 0 < s n := by
    have hh := hVr n
    dsimp [s]
    positivity
  have hYv (n : ℕ) : ∑ m, ∫ ω, Y n m ω ^ 2 ∂μ = s n ^ 2 := by
    rw [show s n ^ 2 = (V (k n)).toReal from Real.sq_sqrt (hVr n).le]
    change _ = (∑ m, A (k n) m).toReal
    rw [ENNReal.toReal_sum (fun m _ => hAk n m)]
    apply Finset.sum_congr rfl
    intro m _
    rw [show (∫ ω, Y n m ω ^ 2 ∂μ) = ∫ ω, X (k n) m ω ^ 2 ∂(P (k n)).toMeasure from
      hint n _ ((hX (k n) m).pow_const 2)]
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun ω => sq_nonneg _))
      ((hX (k n) m).pow_const 2).aestronglyMeasurable
  have hshift {β : Type} {f : ℕ → β} {l : Filter β} :
      Tendsto (fun n => f (k n)) atTop l ↔ Tendsto f atTop l := by
    simpa only [k, Nat.add_comm] using (tendsto_add_atTop_iff_nat (f := f) (l := l) N)
  have hVs : Tendsto (fun n => (V (k n)).toReal) atTop (𝓝 sigmaSq) := by
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal hSigma.le] using
      (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (hshift.mpr hSecond)
  have hst : Tendsto s atTop (𝓝 (Real.sqrt sigmaSq)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hVs
  let B (n : ℕ) (m : Fin (k n)) (r : ℝ) : ENNReal :=
    ∫⁻ ω in {ω | r < |X (k n) m ω|}, ENNReal.ofReal (X (k n) m ω ^ 2) ∂(P (k n)).toMeasure
  have hBfin (n : ℕ) (m : Fin (k n)) (r : ℝ) : B n m r ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) (lt_top_iff_ne_top.mpr (hAk n m))
  have htrunc (n : ℕ) (m : Fin (k n)) (r : ℝ) :
      (∫ ω in {ω | r < |Y n m ω|}, Y n m ω ^ 2 ∂μ) = (B n m r).toReal := by
    let E : Set (Ω (k n)) := {ω | r < |X (k n) m ω|}
    have hE : MeasurableSet E := by apply measurableSet_lt <;> fun_prop
    let f : Ω (k n) → ℝ := fun ω => X (k n) m ω ^ 2
    have hf : Measurable f := (hX (k n) m).pow_const 2
    have hEY : MeasurableSet {ω | r < |Y n m ω|} := hE.preimage (hp (k n)).measurable
    rw [← integral_indicator hEY]
    calc
      _ = ∫ ω, E.indicator f (ω (k n)) ∂μ := by
        congr 1
      _ = ∫ ω, E.indicator f ω ∂(P (k n)).toMeasure := hint n _ (hf.indicator hE)
      _ = _ := by
        rw [integral_indicator hE]
        exact integral_eq_lintegral_of_nonneg_ae (.of_forall (fun ω => sq_nonneg _)) hf.aestronglyMeasurable
  have hL (ε : ℝ) (hε : 0 < ε) : Tendsto
      (fun n => Statlib.StatFoundation.Convergence.LindebergFeller.LindebergSum μ (Y n) (s n) ε)
      atTop (𝓝 0) := by
    let a := Real.sqrt sigmaSq / 2
    have hroot : 0 < Real.sqrt sigmaSq := by positivity
    have ha : 0 < a := by dsimp [a]; positivity
    have has : ∀ᶠ n in atTop, a < s n := hst.eventually (lt_mem_nhds (by dsimp [a]; linarith))
    have hb : Tendsto (fun n => ∑ m, B n m (ε * a)) atTop (𝓝 0) :=
      hshift.mpr (hLindeberg _ (mul_pos hε ha))
    have hbr : Tendsto (fun n => (∑ m, B n m (ε * a)).toReal) atTop (𝓝 0) := by
      simpa using (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hb
    have hu : Tendsto (fun n => (∑ m, B n m (ε * a)).toReal / s n ^ 2) atTop (𝓝 0) := by
      simpa only [zero_div, Pi.div_apply] using hbr.div (hst.pow 2) (by positivity)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 0) tendsto_const_nhds hu
    · apply Eventually.of_forall
      intro n
      unfold Statlib.StatFoundation.Convergence.LindebergFeller.LindebergSum
      simp only [htrunc]
      positivity
    · filter_upwards [has] with n hn
      unfold Statlib.StatFoundation.Convergence.LindebergFeller.LindebergSum
      simp only [htrunc]
      rw [ENNReal.toReal_sum (fun m _ => hBfin n m (ε * a))]
      have hdiv (x : ℝ) : 1 / s n ^ 2 * x = x / s n ^ 2 := by ring
      rw [hdiv]
      apply div_le_div_of_nonneg_right _ (sq_nonneg (s n))
      apply Finset.sum_le_sum
      intro m _
      apply ENNReal.toReal_mono (hBfin n m (ε * a))
      apply lintegral_mono_set
      intro ω hω
      exact lt_trans (mul_lt_mul_of_pos_left hn hε) hω
  obtain ⟨Q, hQcf, hQt⟩ :=
    Statlib.StatFoundation.Convergence.LindebergFeller.lindeberg_feller_central_limit_theorem
      hk hs hY hYi hYc hYlp hYv hL
  let G : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hQ : Q = G := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFun
    funext t
    exact hQcf t
  rw [hQ] at hQt
  let Z (n : ℕ) (ω : (i : ℕ) → Ω i) := (∑ m, Y n m ω) / s n
  have hZm (n : ℕ) : Measurable (Z n) := by dsimp [Z]; fun_prop
  let U : ProbabilityMeasure ((i : ℕ) → Ω i) := ⟨μ, inferInstance⟩
  let W (n : ℕ) := U.map (hZm n).aemeasurable
  have hWt : Tendsto W atTop (𝓝 G) := hQt
  have hDt : Tendsto (fun n => diracProba (s n)) atTop (𝓝 (diracProba (Real.sqrt sigmaSq))) :=
    continuous_diracProba.continuousAt.tendsto.comp hst
  let M (z : ℝ × ℝ) := z.1 * z.2
  have hMc : Continuous M := by dsimp [M]; fun_prop
  have hPt : Tendsto (fun n => (W n).prod (diracProba (s n))) atTop
      (𝓝 (G.prod (diracProba (Real.sqrt sigmaSq)))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hWt.prodMk_nhds hDt)
  have hMt := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPt hMc
  have hscale (ν : ProbabilityMeasure ℝ) (c : ℝ) :
      ((ν.prod (diracProba c)).map hMc.measurable.aemeasurable).toMeasure =
      Measure.map (fun x => x * c) ν.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    change Measure.map M (ν.toMeasure.prod (Measure.dirac c)) = _
    rw [Measure.prod_dirac, Measure.map_map hMc.measurable (by fun_prop)]
    rfl
  have hlimit : (G.prod (diracProba (Real.sqrt sigmaSq))).map hMc.measurable.aemeasurable =
      (⟨gaussianReal 0 (Real.toNNReal sigmaSq), inferInstance⟩ : ProbabilityMeasure ℝ) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [hscale]
    change Measure.map (fun x => x * Real.sqrt sigmaSq) (gaussianReal 0 1) = _
    rw [gaussianReal_map_mul_const, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    rw [Real.toNNReal_of_nonneg hSigma.le]
    exact Real.sq_sqrt hSigma.le
  rw [hlimit] at hMt
  apply hshift.mp
  convert hMt using 1
  funext n
  apply ProbabilityMeasure.toMeasure_injective
  rw [hscale, ProbabilityMeasure.toMeasure_map]
  change Measure.map _ (P (k n)).toMeasure = Measure.map _ (Measure.map (Z n) μ)
  rw [Measure.map_map (by fun_prop : Measurable (fun x : ℝ => x * s n)) (hZm n)]
  have he : (fun x : ℝ => x * s n) ∘ Z n =
      (fun ω : (i : ℕ) → Ω i => ∑ m, X (k n) m (ω (k n))) := by
    funext ω
    have hh := (hs n).ne'
    simp [Z, Y, hh]
  rw [he, hmap n (fun ω => ∑ m, X (k n) m ω) (by fun_prop)]
  /- @proof-region region.external.5f0f218b0e7a81b75bcbbb2f1a9713eb end -/

end

end Statlib.Imported

