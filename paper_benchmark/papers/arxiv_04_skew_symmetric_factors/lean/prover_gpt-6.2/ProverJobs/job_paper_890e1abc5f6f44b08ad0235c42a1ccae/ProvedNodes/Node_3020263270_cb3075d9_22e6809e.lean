import Lean
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Vocabulary
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Base
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ProvedNodes.Node_1073778275_eed9d6be_5a2ec772

namespace PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae
open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem bounded_independent_replacement_fourth_tail_cb3075d9 : ∀ {I : Type*} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : I → Ω → ℝ) (hUmeas : ∀ j : I, Measurable (U j))
    (hUindep : iIndepFun U μ)
    (B : ℝ) (hB : 0 ≤ B) (hUbound : ∀ (j : I) (ω : Ω), |U j ω| ≤ B)
    (F : (I → ℝ) → ℝ) (hFmeas : Measurable F)
    (hFbound : Bornology.IsBounded
      (F '' Set.pi Set.univ (fun _ : I => Set.Icc (-B) B)))
    (C : ℝ) (hC : 0 ≤ C)
    (hReplacement :
      letI : DecidableEq I := Classical.decEq I
      let Q : Set (I → ℝ) := Set.pi Set.univ (fun _ : I => Set.Icc (-B) B)
      ∀ (u v : I → ℝ), u ∈ Q → v ∈ Q →
        (∑ j : I, (max (F u - F (Function.update u j (v j))) 0) ^ (2 : ℕ)) ≤ C)
    (a : ℝ) (ha : μ {ω : Ω | a < F (fun j : I => U j ω)} ≤ (1 : ENNReal) / 2)
    (t : ℝ) (ht : 0 < t),
    μ {ω : Ω | a + t < F (fun j : I => U j ω)} ≤
      ENNReal.ofReal (16 * C ^ (2 : ℕ) / t ^ (4 : ℕ)) := by
  /- @proof-region region.target-node.session.b804f6bb0298a6e1 begin -/
  classical
  intro I _ Ω _ μ _ U hUmeas hUindep B hB hUbound F hFmeas hFbound C hC hReplacement a ha t ht
  let Q : Set (I → ℝ) := Set.pi Set.univ (fun _ : I => Set.Icc (-B) B)
  let X : Ω → (I → ℝ) := fun ω j => U j ω
  have hX : Measurable X := measurable_pi_lambda _ hUmeas
  have hXQ (ω : Ω) : X ω ∈ Q := by
    intro j _
    exact abs_le.mp (hUbound j ω)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hFbound
  have hFQ (u : I → ℝ) (hu : u ∈ Q) : |F u| ≤ R := by
    have h := hR (Set.mem_image_of_mem F hu)
    simpa [Metric.mem_closedBall, Real.dist_eq] using h
  let G : (I → ℝ) → ℝ := fun u => max (F u - a) 0
  have hG : Measurable G := (hFmeas.sub measurable_const).max measurable_const
  have hG0 (u : I → ℝ) : 0 ≤ G u := le_max_right _ _
  have hGQ (u : I → ℝ) (hu : u ∈ Q) : ‖G u‖ ≤ |R| + |a| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 u)]
    apply max_le
    · linarith [le_abs_self (F u), neg_abs_le a, hFQ u hu, le_abs_self R]
    · positivity
  let Y : Ω → ℝ := G ∘ X
  have hY : Measurable Y := hG.comp hX
  have hY0 (ω : Ω) : 0 ≤ Y ω := hG0 (X ω)
  let Z (j : I) (p : Ω × Ω) : I → ℝ := Function.update (X p.1) j (U j p.2)
  have hZ (j : I) : Measurable (Z j) :=
    measurable_update'.comp ((hX.comp measurable_fst).prodMk ((hUmeas j).comp measurable_snd))
  have hGdiff (u v : I → ℝ) : max (G u - G v) 0 ≤ max (F u - F v) 0 := by
    apply max_le _ (le_max_right _ _)
    by_cases hu : 0 ≤ F u - a
    · change max (F u - a) 0 - G v ≤ _
      rw [max_eq_left hu]
      linarith [show F v - a ≤ G v from le_max_left _ _, le_max_left (F u - F v) 0]
    · change max (F u - a) 0 - G v ≤ _
      rw [max_eq_right (le_of_not_ge hu)]
      linarith [hG0 v, le_max_right (F u - F v) 0]
  have hGsqdiff (u v : I → ℝ) :
      max (G u ^ 2 - G v ^ 2) 0 ≤ 2 * G u * max (F u - F v) 0 := by
    have hk : 0 ≤ max (F u - F v) 0 := le_max_right _ _
    have hgu := hG0 u
    have hgv := hG0 v
    apply max_le _ (by positivity)
    by_cases huv : G v ≤ G u
    · calc
        G u ^ 2 - G v ^ 2 = (G u + G v) * (G u - G v) := by ring
        _ ≤ (2 * G u) * max (F u - F v) 0 :=
          mul_le_mul (by linarith) ((le_max_left _ _).trans (hGdiff u v)) (sub_nonneg.mpr huv) (by positivity)
    · have hsq : G u ^ 2 ≤ G v ^ 2 := by gcongr <;> linarith
      linarith [mul_nonneg (show 0 ≤ 2 * G u by positivity) hk]
  have hES (f : (I → ℝ) → ℝ) (hf : Measurable f) (K : ℝ)
      (hfK : ∀ u ∈ Q, |f u| ≤ K) (b : Ω × Ω → ℝ) (hb : Integrable b (μ.prod μ))
      (hle : ∀ p : Ω × Ω, (∑ j : I, (max (f (X p.1) - f (Z j p)) 0)^2) ≤ b p) :
      (∫ ω, (f (X ω) - ∫ z, f (X z) ∂μ)^2 ∂μ) ≤ ∫ p, b p ∂(μ.prod μ) := by
    let L : Ω × Ω → ℝ := fun p => ∑ j : I, (max (f (X p.1) - f (Z j p)) 0)^2
    have hL : Measurable L := Finset.measurable_sum _ fun j _ =>
      ((((hf.comp (hX.comp measurable_fst)).sub (hf.comp (hZ j))).max measurable_const).pow_const _)
    have hiL : Integrable L (μ.prod μ) := hb.mono' hL.aestronglyMeasurable <|
      Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
        exact hle p
    have hbound (u : I → ℝ) (hu : ∀ j : I, u j ∈ Set.Icc (-B) B) : |f u| ≤ K :=
      hfK u (fun j _ => hu j)
    exact (one_sided_efron_stein_bounded_box_eed9d6be μ U hUmeas hUindep B hB hUbound f hf K hbound).trans
      (integral_mono hiL hb hle)
  have hVar₁ : (∫ ω, (Y ω - ∫ z, Y z ∂μ)^2 ∂μ) ≤ C := by
    have h := hES G hG (|R| + |a|) (fun u hu => by simpa [Real.norm_eq_abs] using hGQ u hu)
      (fun _ => C) (integrable_const _) (fun p => by
        calc
          _ ≤ ∑ j : I, (max (F (X p.1) - F (Z j p)) 0)^2 := by
            apply Finset.sum_le_sum
            intro j _
            exact pow_le_pow_left₀ (le_max_right _ _) (hGdiff _ _) 2
          _ ≤ C := hReplacement (X p.1) (X p.2) (hXQ _) (hXQ _))
    simpa using h
  have hYpow (k : ℕ) : Integrable (fun ω => Y ω ^ k) μ := by
    refine Integrable.of_bound (hY.pow_const k).aestronglyMeasurable ((|R| + |a|)^k) ?_
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hY0 ω) _)]
      exact pow_le_pow_left₀ (hY0 ω)
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hGQ (X ω) (hXQ ω))) k
  have hVar₂ : (∫ ω, (Y ω ^ 2 - ∫ z, Y z ^ 2 ∂μ)^2 ∂μ) ≤
      4 * C * ∫ ω, Y ω ^ 2 ∂μ := by
    let b : Ω × Ω → ℝ := fun p => (4 * C) * Y p.1 ^ 2
    have hfst : Measure.map Prod.fst (μ.prod μ) = μ := by simp [Measure.map_fst_prod]
    have hmb : Measurable (fun ω => (4 * C) * Y ω ^ 2) := measurable_const.mul (hY.pow_const 2)
    have hib : Integrable b (μ.prod μ) := by
      apply Integrable.of_bound (hmb.comp measurable_fst).aestronglyMeasurable
        ((4*C) * (|R|+|a|)^2)
      apply Filter.Eventually.of_forall
      intro p
      rw [Real.norm_eq_abs, abs_of_nonneg (by change 0 ≤ (4 * C) * Y p.1 ^ 2; positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (hY0 p.1) (by
        simpa [Y, Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hG0 (X p.1))]
          using hGQ (X p.1) (hXQ p.1)) 2
    have h := hES (fun u => G u ^ 2) (hG.pow_const 2) ((|R| + |a|)^2)
      (fun u hu => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hG0 u) (by
          simpa [Real.norm_eq_abs, abs_of_nonneg (hG0 u)] using hGQ u hu) 2) b hib (fun p => by
        calc
          _ ≤ ∑ j : I, (2 * G (X p.1) * max (F (X p.1) - F (Z j p)) 0)^2 := by
            apply Finset.sum_le_sum
            intro j _
            exact pow_le_pow_left₀ (le_max_right _ _) (hGsqdiff _ _) 2
          _ = (4 * G (X p.1)^2) * ∑ j : I, (max (F (X p.1) - F (Z j p)) 0)^2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ ≤ (4 * G (X p.1)^2) * C :=
            mul_le_mul_of_nonneg_left (hReplacement (X p.1) (X p.2) (hXQ _) (hXQ _)) (by positivity)
          _ = b p := by dsimp [b, Y]; ring)
    have hm := integral_map (μ := μ.prod μ) measurable_fst.aemeasurable hmb.aestronglyMeasurable
    rw [hfst, integral_const_mul] at hm
    exact h.trans_eq hm.symm
  let S : Set Ω := {ω | a < F (X ω)}
  have hS : μ.real S ≤ 1 / 2 := by
    have h := ENNReal.toReal_mono (ENNReal.div_ne_top (by norm_num) (by norm_num)) ha
    simpa [Measure.real_def, S, X, ENNReal.toReal_div] using h
  have hYoff (ω : Ω) (hω : ω ∉ S) : Y ω = 0 := by
    have h : F (X ω) ≤ a := le_of_not_gt hω
    change max (F (X ω) - a) 0 = 0
    exact max_eq_right (sub_nonpos.mpr h)
  have hLower (f : Ω → ℝ) (hf : Integrable f μ) (hf₂ : Integrable (fun ω => f ω ^ 2) μ)
      (hzero : ∀ ω ∉ S, f ω = 0) :
      (∫ ω, f ω ^ 2 ∂μ) / 2 ≤ ∫ ω, (f ω - ∫ z, f z ∂μ)^2 ∂μ := by
    let m : ℝ := ∫ ω, f ω ∂μ
    let q : ℝ := ∫ ω, f ω ^ 2 ∂μ
    have hm : ∫ ω in S, f ω ∂μ = m := setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    have hq : ∫ ω in S, f ω ^ 2 ∂μ = q :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω => by simp [hzero ω hω]
    have hcalc (ν : Measure Ω) [IsFiniteMeasure ν] (hνf : Integrable f ν)
        (hνf₂ : Integrable (fun ω => f ω ^ 2) ν) (b : ℝ) :
        (∫ ω, (f ω - b)^2 ∂ν) = (∫ ω, f ω ^ 2 ∂ν) - 2 * b * (∫ ω, f ω ∂ν) +
          (∫ _ : Ω, b ^ 2 ∂ν) := by
      calc
        _ = ∫ ω, (f ω ^ 2 - (2*b) * f ω) + b ^ 2 ∂ν :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
        _ = _ := by
          have hsub : Integrable (fun ω => f ω ^ 2 - (2*b) * f ω) ν :=
            hνf₂.sub (hνf.const_mul (2*b))
          rw [integral_add hsub (integrable_const (b ^ 2)),
            integral_sub hνf₂ (hνf.const_mul _), integral_const_mul]
    have hn : 0 ≤ ∫ ω in S, (f ω - 2*m)^2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    rw [hcalc (μ.restrict S) hf.restrict hf₂.restrict, hm, hq, setIntegral_const] at hn
    change 0 ≤ q - 2 * (2*m) * m + μ.real S * (2*m)^2 at hn
    have hmul : μ.real S * (2*m)^2 ≤ (1/2) * (2*m)^2 :=
      mul_le_mul_of_nonneg_right hS (sq_nonneg _)
    change q / 2 ≤ ∫ ω, (f ω - m)^2 ∂μ
    rw [hcalc μ hf hf₂, integral_const, measureReal_univ_eq_one]
    change q / 2 ≤ q - 2 * m * m + 1 * m^2
    nlinarith only [hn, hmul]
  have hMoment₂ : (∫ ω, Y ω ^ 2 ∂μ) ≤ 2 * C := by
    have h := hLower Y (by simpa using hYpow 1) (hYpow 2) hYoff
    linarith only [h, hVar₁]
  have hpow (ω : Ω) : (Y ω ^ 2)^2 = Y ω ^ 4 := by ring
  have hMoment₄ : (∫ ω, Y ω ^ 4 ∂μ) ≤ 16 * C ^ 2 := by
    have hi : Integrable (fun ω => (Y ω ^ 2)^2) μ := by simpa only [hpow] using hYpow 4
    have h := hLower (fun ω => Y ω ^ 2) (hYpow 2) hi (fun ω hω => by simp [hYoff ω hω])
    simp only [hpow] at h
    have hmul := mul_le_mul_of_nonneg_left hMoment₂ (show 0 ≤ 4*C by positivity)
    nlinarith only [h, hVar₂, hmul]
  let T : Set Ω := {ω | a + t < F (fun j : I => U j ω)}
  have hsub : T ⊆ {ω | t ^ 4 ≤ Y ω ^ 4} := by
    intro ω hω
    have h₁ : a + t < F (X ω) := hω
    have h₂ : t ≤ Y ω := by
      change t ≤ max (F (X ω) - a) 0
      exact (show t ≤ F (X ω) - a by linarith).trans (le_max_left _ _)
    exact pow_le_pow_left₀ ht.le h₂ 4
  have hMark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => pow_nonneg (hY0 ω) 4) (hYpow 4) (t ^ 4)
  have htail : μ.real T ≤ 16 * C ^ 2 / t ^ 4 := by
    apply (le_div_iff₀ (pow_pos ht 4)).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg ht.le 4)).trans
      (hMark.trans hMoment₄)
  change μ T ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ T)]
  exact ENNReal.ofReal_le_ofReal htail
  /- @proof-region region.target-node.session.b804f6bb0298a6e1 end -/

end Statlib.Imported

