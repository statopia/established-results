import Lean
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Vocabulary
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Base
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.ProvedNodes.Node_1724128689_f4e6798a_eefb272c
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.ExternalNodes.Node_f9016d0889b0c03e9436

namespace PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5


open MeasureTheory ProbabilityTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem calibrated_comparison_dc09e50a : ∀ {A : Type*} [MeasurableSpace A]
    (PX : Measure A) [IsProbabilityMeasure PX]
    (F : Set (A → ℝ))
    (hF : ∀ u : A → ℝ, u ∈ F → Measurable u ∧ MemLp u 2 PX)
    (L sigma : ℝ) (hL : 0 < L) (hSigma : 0 < sigma)
    (hBernstein : T311Bernstein PX F L)
    (fStar f g : A → ℝ) (hStarMem : fStar ∈ F) (hf : f ∈ F) (hg : g ∈ F)
    (C delta : ℝ) (hC : 3 ≤ C) (hDelta : 0 < delta)
    (hScale : delta ^ (2 : ℕ) ≤ L)
    (hNear : t311Dist PX g fStar ≤ delta)
    (hSep : C * delta ≤ t311Dist PX f g)
    (n : ℕ) (hn : 0 < n) (hnEven : Even n)
    (eps : ℝ) (hEps : 0 ≤ eps) (hEpsUpper : eps ≤ 1 / 64)
    (hFeasible : eps ≤ (1 / 100000 : ℝ) * delta ^ (2 : ℕ) / (L + sigma ^ (2 : ℕ)))
    (P : Measure (A × ℝ)) (hNoise : T311NoiseLaw PX sigma P)
    (K : Kernel (T311Sample A n) (T311Sample A n))
    (hContam : T311Contamination eps (t311CleanLaw n fStar P) K),
    let a : ℝ := 1 / 100000
    let D := t311Dist PX
    let Pclean := t311CleanLaw n fStar P
    let mu := Pclean.compProd K
    let zeta := t311Zeta eps a L sigma delta
    mu {z : T311Sample A n × T311Sample A n | ¬ T311Dominated D zeta z.2 f g} ≤
      ENNReal.ofReal (4 * Real.exp (-(a * (n : ℝ) * delta ^ (2 : ℕ)) / (L + sigma ^ (2 : ℕ)))) := by
  /- @proof-region region.target-node.session.3efb328582b829d1 begin -/
  classical
  intro A _ PX _ F hF L sigma hL hSigma hBernstein fStar f g hStarMem hf hg
    C delta hC hDelta hScale hNear hSep n hn hnEven eps hEps hEpsUpper hFeasible
    P hNoise K hContam a D Pclean mu zeta
  letI : IsProbabilityMeasure P := hNoise.1
  letI : IsMarkovKernel K := hContam.1
  let Y : A × ℝ → A × ℝ := fun z => (z.1, fStar z.1 + z.2)
  let W : A × ℝ → ℝ := fun z => ((z.2 - f z.1)^2 - (z.2 - g z.1)^2) / D f g
  let Z : A × ℝ → ℝ := W ∘ Y
  let S : ℝ := L + sigma^2
  let r : ℝ := a * delta^2 / S
  let rho : ℝ := 4 * Real.exp (-(r * (n : ℝ)))
  have hY : Measurable Y := measurable_fst.prodMk
    (((hF fStar hStarMem).1.comp measurable_fst).add measurable_snd)
  have hW : Measurable W :=
    (((measurable_snd.sub ((hF f hf).1.comp measurable_fst)).pow_const 2).sub
      ((measurable_snd.sub ((hF g hg).1.comp measurable_fst)).pow_const 2)).div_const _
  have hZ : Measurable Z := hW.comp hY
  letI : IsProbabilityMeasure Pclean := by
    unfold Pclean t311CleanLaw
    exact Measure.isProbabilityMeasure_map (measurable_pi_lambda _ (fun i => hY.comp (measurable_pi_apply i))).aemeasurable
  letI : IsProbabilityMeasure mu := by unfold mu; infer_instance
  have hS : 0 < S := by dsimp [S]; positivity
  have ha : 0 < a := by norm_num [a]
  have hr : 0 < r := by dsimp [r]; positivity
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrho : 0 < rho := by dsimp [rho]; positivity
  have hrhoForm : rho = 4 * Real.exp (-(a * (n : ℝ) * delta ^ (2 : ℕ)) / S) := by
    dsimp [rho, r]; congr 1; congr 1; ring
  change mu _ ≤ ENNReal.ofReal (4 * Real.exp (-(a * (n : ℝ) * delta ^ (2 : ℕ)) / S))
  rw [← hrhoForm]
  by_cases hLarge : 1 ≤ rho
  · calc
      _ ≤ mu Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal rho := by simpa using ENNReal.ofReal_le_ofReal hLarge
  have hrhoOne : rho < 1 := lt_of_not_ge hLarge
  have hrLe : r ≤ a := by
    apply (div_le_iff₀ hS).2
    apply mul_le_mul_of_nonneg_left _ ha.le
    dsimp [S]
    linarith [sq_nonneg sigma]
  have hrHalf : r ≤ 1 / 2 := hrLe.trans (by norm_num [a])
  have hrhoLower : Real.exp (-(n : ℝ) / 2) / 4 ≤ rho := by
    have hexp : Real.exp (-(n : ℝ) / 2) ≤ Real.exp (-(r * (n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hrHalf) hnR.le]
    dsimp [rho]
    linarith [Real.exp_pos (-(r * (n : ℝ)))]
  have hLog : Real.log (4 / rho) = r * (n : ℝ) := by
    have hq : 4 / rho = Real.exp (r * (n : ℝ)) := by
      rw [div_eq_iff (ne_of_gt hrho)]
      dsimp [rho]
      rw [← mul_assoc, mul_comm (Real.exp _) (4 : ℝ), mul_assoc, ← Real.exp_add]
      rw [add_neg_cancel, Real.exp_zero, mul_one]
    rw [hq, Real.log_exp]
  have hzeta : zeta = 8 * eps + 24 * r := rfl
  have hTrim : 8 * eps + 24 * Real.log (4 / rho) / (n : ℝ) = zeta := by
    rw [hLog, hzeta]; field_simp
  have hzPos : 0 < zeta := by rw [hzeta]; linarith
  have hzUpper : zeta < 1 / 4 := by rw [hzeta]; norm_num [a] at hrLe; linarith
  have hEpsR : eps ≤ r := hFeasible
  have hzFeasible : zeta * S ≤ (32 * a) * delta^2 := by
    have hzR : zeta ≤ 32 * r := by rw [hzeta]; linarith
    calc
      zeta * S ≤ (32 * r) * S := mul_le_mul_of_nonneg_right hzR hS.le
      _ = (32 * a) * delta^2 := by dsimp [r]; field_simp
  have hConf : 4 * Real.exp (-zeta * (n : ℝ) / 24) ≤ rho := by
    dsimp [rho]
    gcongr
    rw [hzeta]
    nlinarith [mul_nonneg hEps hnR.le]
  obtain ⟨hZLp, hMean, hVariance⟩ :=
    clean_comparison_moments_f4e6798a PX F hF L sigma hL hSigma hBernstein
      P hNoise fStar f g hStarMem hf hg C delta hC hDelta hNear hSep
  change MemLp Z 2 P at hZLp
  let mean : ℝ := ∫ z, Z z ∂P
  change mean = (D f fStar ^ 2 - D g fStar ^ 2) / D f g at hMean
  change variance Z P ≤ 2 * L * (1 + 2 / C) + 4 * sigma ^ 2 at hVariance
  have hCPos : 0 < C := by linarith
  have hs : 0 < D f g := lt_of_lt_of_le (mul_pos hCPos hDelta) hSep
  have hVarBound : variance Z P ≤ 4 * S := by
    have hFrac : 2 / C ≤ 1 := (div_le_iff₀ hCPos).2 (by linarith)
    apply hVariance.trans
    dsimp [S]
    nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hFrac)]
  have hDnonneg (u v : A → ℝ) : 0 ≤ D u v := Real.sqrt_nonneg _
  have hNorm (u v : A → ℝ) (huv : MemLp (u - v) 2 PX) :
      eLpNorm (u - v) 2 PX = ENNReal.ofReal (D u v) := by
    rw [huv.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    unfold D t311Dist
    rw [Real.sqrt_eq_rpow]
    norm_num [Real.norm_eq_abs, Real.rpow_two, sq_abs, Pi.sub_apply]
  have hTri : D f g ≤ D f fStar + D g fStar := by
    have h₁ := (hF f hf).2.sub (hF fStar hStarMem).2
    have h₂ := (hF fStar hStarMem).2.sub (hF g hg).2
    have h₃ := (hF f hf).2.sub (hF g hg).2
    have h := eLpNorm_add_le h₁.aestronglyMeasurable h₂.aestronglyMeasurable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have heq : (f - fStar) + (fStar - g) = f - g := by
      ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [heq, hNorm f g h₃, hNorm f fStar h₁, hNorm fStar g h₂,
      ← ENNReal.ofReal_add (hDnonneg _ _) (hDnonneg _ _)] at h
    have hSym : D fStar g = D g fStar := by
      unfold D t311Dist
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      ring
    rw [hSym] at h
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hDnonneg f fStar) (hDnonneg g fStar))).1 h
  have hMargin : delta ≤ mean := by
    rw [hMean, le_div_iff₀ hs]
    have hThree : 3 * delta ≤ D f g := by
      exact (mul_le_mul_of_nonneg_right hC hDelta.le).trans hSep
    have hGap : 0 ≤ D f g - D g fStar := by linarith
    have hSq : (D f g - D g fStar)^2 ≤ D f fStar ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ D f fStar - (D f g - D g fStar))
        (add_nonneg (hDnonneg f fStar) hGap)]
    nlinarith [mul_nonneg hs.le (by linarith : 0 ≤ D f g - 2 * D g fStar - delta)]
  have hDev : 10 * Real.sqrt zeta * Real.sqrt (variance Z P) < delta := by
    have hvar0 : 0 ≤ variance Z P := variance_nonneg _ _
    have hProd := mul_le_mul_of_nonneg_left hVarBound hzPos.le
    have hTarget : 400 * (32 * a * delta ^ 2) < delta ^ 2 := by
      norm_num [a]
      nlinarith [sq_pos_of_pos hDelta]
    have hSq : (10 * Real.sqrt zeta * Real.sqrt (variance Z P)) ^ 2 < delta ^ 2 := by
      calc
        _ = 100 * (zeta * variance Z P) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hzPos.le, Real.sq_sqrt hvar0]; ring
        _ ≤ 100 * (zeta * (4 * S)) := by linarith
        _ = 400 * (zeta * S) := by ring
        _ ≤ 400 * (32 * a * delta ^ 2) := by linarith
        _ < _ := hTarget
    nlinarith [mul_nonneg (Real.sqrt_nonneg zeta) (Real.sqrt_nonneg (variance Z P))]
  let T : T311Sample A n → (Fin n → ℝ) := fun x i => W (x i)
  let J : T311Sample A n × T311Sample A n → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun x => (T x.1, T x.2)
  have hT : Measurable T := measurable_pi_lambda _ (fun i => hW.comp (measurable_pi_apply i))
  have hJ : Measurable J := (hT.comp measurable_fst).prodMk (hT.comp measurable_snd)
  let nu := mu.map J
  letI : IsProbabilityMeasure nu := Measure.isProbabilityMeasure_map hJ.aemeasurable
  have hMarginal : nu.fst = Measure.pi (fun _ : Fin n => P.map Z) := by
    change (mu.map J).map Prod.fst = _
    rw [Measure.map_map measurable_fst hJ]
    change mu.map (T ∘ Prod.fst) = _
    rw [← Measure.map_map hT measurable_fst]
    change mu.fst.map T = _
    unfold mu
    rw [Measure.fst_compProd]
    change ((Measure.pi (fun _ : Fin n => P)).map
      (fun (x : T311Sample A n) i => (Y ∘ fun q : T311Sample A n => q i) x)).map T = _
    rw [Measure.map_map hT (measurable_pi_lambda _ (fun i => hY.comp (measurable_pi_apply i)))]
    letI : IsProbabilityMeasure (P.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
    exact Measure.pi_map_pi (fun _ : Fin n => hZ.aemeasurable)
  let budget : (Fin n → ℝ) × (Fin n → ℝ) → Prop := fun z =>
    (Finset.univ.filter (fun i : Fin n => z.1 i ≠ z.2 i)).card ≤ Nat.floor (eps * (n : ℝ))
  have hBudget_pre : ∀ᵐ z ∂mu, budget (J z) := by
    filter_upwards [hContam.2] with z hz
    refine le_trans (Finset.card_le_card ?_) hz
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun heq => hi (congrArg W heq)
  have hBudget_meas : MeasurableSet {z | budget z} := by
    let coord (i : Fin n) (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℕ :=
      if z.1 i ≠ z.2 i then 1 else 0
    have hc (i : Fin n) : Measurable (coord i) := by
      have h₁ := (measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst :
        (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)))
      have h₂ := (measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd :
        (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)))
      apply Measurable.ite _ measurable_const measurable_const
      convert ((measurableSet_le h₁ h₂).inter (measurableSet_le h₂ h₁)).compl using 1
      ext z
      simp [le_antisymm_iff]
    have hsum : Measurable (fun z => ∑ i : Fin n, coord i z) :=
      Finset.measurable_sum _ (fun i _ => hc i)
    change MeasurableSet {z : (Fin n → ℝ) × (Fin n → ℝ) |
      (Finset.univ.filter (fun i : Fin n => z.1 i ≠ z.2 i)).card ≤ _}
    simp only [Finset.card_filter]
    exact measurableSet_le hsum measurable_const
  have hBudget_nu : ∀ᵐ z ∂nu, budget z := (ae_map_iff hJ.aemeasurable hBudget_meas).2 hBudget_pre
  let K' := nu.condKernel
  letI : IsMarkovKernel K' := by unfold K'; infer_instance
  have hJoint : (Measure.pi (fun _ : Fin n => P.map Z)).compProd K' = nu := by
    rw [← hMarginal]
    exact nu.disintegrate K'
  have hBudget' : ∀ᵐ z ∂((Measure.pi (fun _ : Fin n => P.map Z)).compProd K'), budget z := by
    rwa [hJoint]
  have hEpsHalf : eps < 1 / 2 := by linarith
  have hDeviation := (ext_lemma_3_6_trimmed_mean_lugosi_and_mendelson_2021_f9016d08
    P Z hZ hZLp n hn hnEven eps hEps hEpsHalf K' hBudget' rho hrho hrhoOne hrhoLower
    (hTrim.trans_lt hzUpper)).2
  rw [hJoint, hTrim] at hDeviation
  rw [variance_eq_integral hZ.aemeasurable] at hDev
  let good : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {z |
    |t311Trim zeta z.2 - mean| ≤ 10 * Real.sqrt zeta *
      Real.sqrt (∫ w, (Z w - mean) ^ 2 ∂P)}
  change 1 - 4 * Real.exp (-zeta * ↑n / 24) ≤ nu.real good at hDeviation
  have hSub : {z : T311Sample A n × T311Sample A n | ¬ T311Dominated D zeta z.2 f g} ⊆
      J ⁻¹' goodᶜ := by
    intro z hz hgood
    apply hz
    refine ⟨hs, ?_⟩
    change 0 < t311Trim zeta (T z.2)
    have h := (abs_le.mp (show |t311Trim zeta (T z.2) - mean| ≤ _ from hgood)).1
    linarith [hDev, hMargin]
  have hTrimMeas : Measurable (t311Trim (n := n) zeta) := by
    let m := n / 2
    let ids : List (Fin n) := List.ofFn id
    let lo := Nat.ceil (zeta * (m : ℝ)) - 1
    let hi := Nat.floor ((1 - zeta) * (m : ℝ)) - 1
    let cell (b : Fin n → Fin n → Bool) : Set (Fin n → ℝ) :=
      ⋂ i, ⋂ j, {x | b i j = decide (x i ≤ x j)}
    have hcell (b : Fin n → Fin n → Bool) : MeasurableSet (cell b) := by
      apply MeasurableSet.iInter; intro i
      apply MeasurableSet.iInter; intro j
      have hLe : MeasurableSet {x : Fin n → ℝ | x i ≤ x j} :=
        measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
      cases h : b i j
      · convert hLe.compl using 1
        ext x
        simp [h]
      · simpa [h] using hLe
    let cut (l : List (Fin n)) (k : ℕ) (x : Fin n → ℝ) := (l.map x).getD k 0
    have hcut (l : List (Fin n)) (k : ℕ) : Measurable (cut l k) := by
      induction l generalizing k with
      | nil => simp only [cut, List.map_nil, List.getD_nil]; exact measurable_const
      | cons i l ih =>
        cases k with
        | zero => simpa only [cut, List.map_cons, List.getD_cons_zero] using measurable_pi_apply i
        | succ k => simpa only [cut, List.map_cons, List.getD_cons_succ] using ih k
    let clip (a₁ b₁ : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :=
      if x i ≤ a₁ x then a₁ x else if x i ≤ b₁ x then x i else b₁ x
    have hclip (a₁ b₁ : (Fin n → ℝ) → ℝ) (ha₁ : Measurable a₁) (hb₁ : Measurable b₁)
        (i : Fin n) : Measurable (clip a₁ b₁ i) :=
      ha₁.ite (measurableSet_le (measurable_pi_apply i) ha₁)
        ((measurable_pi_apply i).ite (measurableSet_le (measurable_pi_apply i) hb₁) hb₁)
    have hsum (a₁ b₁ : (Fin n → ℝ) → ℝ) (ha₁ : Measurable a₁) (hb₁ : Measurable b₁)
        (l : List (Fin n)) : Measurable (fun x => (l.map (fun i => clip a₁ b₁ i x)).sum) := by
      induction l with
      | nil => simp only [List.map_nil, List.sum_nil]; exact measurable_const
      | cons i l ih => simp only [List.map_cons, List.sum_cons]; exact (hclip a₁ b₁ ha₁ hb₁ i).add ih
    let piece (b : Fin n → Fin n → Bool) (x : Fin n → ℝ) :=
      (2 / (n : ℝ)) * ((ids.drop m).map (fun i =>
        clip (cut ((ids.take m).mergeSort b) lo) (cut ((ids.take m).mergeSort b) hi) i x)).sum
    have hpiece (b : Fin n → Fin n → Bool) : Measurable (piece b) :=
      measurable_const.mul (hsum _ _ (hcut _ _) (hcut _ _) _)
    have heq (b : Fin n → Fin n → Bool) (x : Fin n → ℝ) (hx : x ∈ cell b) :
        t311Trim zeta x = piece b x := by
      have hrel : ∀ i j, b i j = decide (x i ≤ x j) := by
        simpa only [cell, Set.mem_iInter, Set.mem_setOf_eq] using hx
      have hOf : ids.map x = List.ofFn x := by
        unfold ids
        rw [List.map_ofFn]
        rfl
      have hsort : (((ids.take m).mergeSort b).map x) =
          ((List.ofFn x).take m).mergeSort (fun u v : ℝ => decide (u ≤ v)) := by
        rw [List.map_mergeSort (s := fun u v : ℝ => decide (u ≤ v))
          (fun i _ j _ => hrel i j), List.map_take, hOf]
      have hdrop : (ids.drop m).map x = (List.ofFn x).drop m := by rw [List.map_drop, hOf]
      unfold t311Trim piece cut
      dsimp only
      change (2 / (n : ℝ)) * (((List.ofFn x).drop m).map (fun u =>
        if u ≤ (((List.ofFn x).take m).mergeSort (fun u v : ℝ => decide (u ≤ v))).getD lo 0 then _
        else if u ≤ (((List.ofFn x).take m).mergeSort (fun u v : ℝ => decide (u ≤ v))).getD hi 0 then u else _)).sum = _
      rw [← hsort, ← hdrop, List.map_map]
      rfl
    intro s hs'
    have hPre : t311Trim zeta ⁻¹' s = ⋃ b, cell b ∩ (piece b ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hx
        let b := fun i j => decide (x i ≤ x j)
        have hxb : x ∈ cell b := by simp [cell, b]
        exact ⟨b, hxb, heq b x hxb ▸ hx⟩
      · rintro ⟨b, hxb, hx⟩
        rwa [heq b x hxb]
    rw [hPre]
    exact MeasurableSet.iUnion (fun b => (hcell b).inter (hpiece b hs'))
  have hGoodMeas : MeasurableSet good := by
    exact measurableSet_le (((hTrimMeas.comp measurable_snd).sub measurable_const).abs) measurable_const
  have hReal : nu.real goodᶜ ≤ rho := by
    rw [measureReal_compl hGoodMeas, measureReal_univ_eq_one]
    linarith [hDeviation, hConf]
  calc
    _ ≤ mu (J ⁻¹' goodᶜ) := measure_mono hSub
    _ = nu goodᶜ := (Measure.map_apply hJ hGoodMeas.compl).symm
    _ = ENNReal.ofReal (nu.real goodᶜ) := (ENNReal.ofReal_toReal (by finiteness)).symm
    _ ≤ ENNReal.ofReal rho := ENNReal.ofReal_le_ofReal hReal
  /- @proof-region region.target-node.session.3efb328582b829d1 end -/

end Statlib.Imported

