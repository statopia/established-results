import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1435966830_b85b9082_bcd54e3e
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_3396788258_bdd32813_d72df45f
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalNodes.Node_7ea1fb34675429f4cdcc

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem model_kkt_tail_9242fb52 : ∀ (delta eps : ℝ) (hDelta : 0 < delta)
    (hEpsPos : 0 < eps) (hEpsLt : eps < 1) (n p : ℕ → ℕ)
    (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior) (s : ℝ≥0)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m)),
    let law := fun m : ℕ => lassoWorkingLaw (n m) (p m) prior s
    let signalFraction := fun (m : ℕ) (sample : LassoSample (n m) (p m)) =>
      ((lassoSupport sample.2.1).card : ℝ) / (p m : ℝ)
    let responseEnergy := fun (m : ℕ) (sample : LassoSample (n m) (p m)) =>
      (∑ i : Fin (n m), (lassoResponse sample i) ^ 2) / (p m : ℝ)
    let energyLimit := (∫ b : ℝ, b ^ 2 ∂prior) + delta * (s : ℝ) ^ 2
    (∃ G : ∀ m : ℕ, Set (LassoDesign (n m) (p m)),
      (∀ m : ℕ,
        MeasurableSet (G m) ∧
        ((law m).map (fun sample : LassoSample (n m) (p m) => sample.1)) (G m) = 1 ∧
        (∀ (X : LassoDesign (n m) (p m)), X ∈ G m →
          ∀ (y : LassoVec (n m)) (lam : ℝ), 0 < lam →
          ∀ b : LassoVec (p m),
            (∀ b' : LassoVec (p m),
              lassoObjective X y lam b ≤ lassoObjective X y lam b') ↔
              b = (fitPath m).fit X y lam) ∧
        ContinuousOn
          (fun data : LassoDesign (n m) (p m) × (LassoVec (n m) × ℝ) =>
            (fitPath m).fit data.1 data.2.1 data.2.2)
          {data | data.1 ∈ G m ∧ 0 < data.2.2}) ∧
      (∀ c : ℝ, 0 < c → ∃ L : ℝ, 0 < L ∧
        ∃ E : ∀ m : ℕ, Set (LassoSample (n m) (p m)),
          (∀ m : ℕ, MeasurableSet (E m)) ∧
          Tendsto (fun m : ℕ => (law m).real (E m)) atTop (𝓝 (1 : ℝ)) ∧
          (∀ (m : ℕ) (sample : LassoSample (n m) (p m)), sample ∈ E m →
            sample.1 ∈ G m ∧ eps / 2 ≤ signalFraction m sample ∧
            ∀ lam : ℝ, L < lam →
              ((lassoSupport ((fitPath m).fit sample.1 (lassoResponse sample) lam)).card : ℝ) /
                (p m : ℝ) ≤ c))) ∧
    (∀ (m : ℕ) (X : LassoDesign (n m) (p m)) (y : LassoVec (n m)) (lam : ℝ),
      0 < lam →
      let b := (fitPath m).fit X y lam
      let r : LassoVec (n m) := y - Matrix.mulVec X b
      let g : LassoVec (p m) := fun j : Fin (p m) =>
        Matrix.mulVec (Matrix.transpose X) r j / lam
      ∀ j : Fin (p m), |g j| ≤ 1 ∧ (j ∈ lassoSupport b → g j = Real.sign (b j))) ∧
    (∀ tol : ℝ, 0 < tol →
      Tendsto (fun m : ℕ => (law m).real
        {sample : LassoSample (n m) (p m) | tol < |responseEnergy m sample - energyLimit|})
        atTop (𝓝 (0 : ℝ))) ∧
    (∀ tol : ℝ, 0 < tol →
      Tendsto (fun m : ℕ => (law m).real
        {sample : LassoSample (n m) (p m) | tol < |signalFraction m sample - eps|})
        atTop (𝓝 (0 : ℝ))) := by
  /- @proof-region region.target-node.session.229dab5e56b78682 begin -/
  classical
  intro delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior s fitPath
  intro law signalFraction responseEnergy energyLimit
  letI : IsProbabilityMeasure prior := hPrior.1
  letI (m : ℕ) : IsProbabilityMeasure (law m) := by
    dsimp [law, lassoWorkingLaw]
    infer_instance
  have hDesign (m : ℕ) : (law m).map (fun a : LassoSample (n m) (p m) => a.1) =
      Measure.pi (fun _ : Fin (n m) => Measure.pi (fun _ : Fin (p m) =>
        gaussianReal 0 ((n m : ℝ≥0)⁻¹))) := by
    dsimp [law, lassoWorkingLaw]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hSpectral := ext_gaussian_largest_singular_value_limit_7ea1fb34
    delta hDelta n p hnPos hpPos hn hp hRatio law
    (fun m (a : LassoSample (n m) (p m)) => a.1) (fun _ => measurable_fst) hDesign
  have hGeneric : ∃ G : ∀ m, Set (LassoDesign (n m) (p m)),
      ∀ m, MeasurableSet (G m) ∧
        ((law m).map (fun a : LassoSample (n m) (p m) => a.1)) (G m) = 1 ∧
        (∀ X ∈ G m, ∀ y lam, 0 < lam → ∀ b,
          (∀ b', lassoObjective X y lam b ≤ lassoObjective X y lam b') ↔
            b = (fitPath m).fit X y lam) ∧
        ContinuousOn
          (fun data : LassoDesign (n m) (p m) × (LassoVec (n m) × ℝ) =>
            (fitPath m).fit data.1 data.2.1 data.2.2)
          {data | data.1 ∈ G m ∧ 0 < data.2.2} := by
    have hg (m : ℕ) := lasso_generic_design_path_b85b9082 (n m) (p m)
      (hnPos m) (hpPos m) (fitPath m)
    choose G hgm using hg
    refine ⟨G, fun m => ?_⟩
    obtain ⟨hm, hpG, hu, hc⟩ := hgm m
    refine ⟨hm, ?_, hu, ?_⟩
    · rw [hDesign m]
      exact hpG
    · convert hc using 1
      ext a
      simp
  have hEnergy : ∀ tol : ℝ, 0 < tol →
      Tendsto (fun m => (law m).real {a | tol < |responseEnergy m a - energyLimit|})
        atTop (𝓝 0) :=
    lasso_response_energy_limit_bdd32813 delta hDelta n p hnPos hpPos hn hp hRatio
      prior hPrior.1 hPrior.2.1 s
  have hSignal : ∀ tol : ℝ, 0 < tol →
      Tendsto (fun m => (law m).real {a | tol < |signalFraction m a - eps|})
        atTop (𝓝 0) := by
    let J : Set ℝ := {x | x ≠ 0}
    have hJ : MeasurableSet J := (measurableSet_singleton (0 : ℝ)).compl
    let f : ℝ → ℝ := J.indicator (fun _ => 1)
    have hf : Measurable f := measurable_const.indicator hJ
    have hmean : ∫ x, f x ∂prior = eps := by
      change (∫ x : ℝ, J.indicator 1 x ∂prior) = eps
      rw [integral_indicator_one hJ]
      change (prior J).toReal = eps
      rw [show prior J = ENNReal.ofReal eps from hPrior.2.2, ENNReal.toReal_ofReal hEpsPos.le]
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ => prior)
    let X (i : ℕ) (w : ℕ → ℝ) := f (w i)
    have hX (i : ℕ) : Measurable (X i) := hf.comp (measurable_pi_apply i)
    have hEval (i : ℕ) : P.map (fun w : ℕ → ℝ => w i) = prior :=
      Measure.infinitePi_map_eval (fun _ : ℕ => prior) i
    have hi : Integrable (X 0) P := by
      apply (integrable_map_measure (f := fun w : ℕ → ℝ => w 0)
        hf.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable).mp
      rw [hEval]
      exact (integrable_const (1 : ℝ)).indicator hJ
    have hd (i : ℕ) : IdentDistrib (X i) (X 0) P P := by
      refine ⟨(hX i).aemeasurable, (hX 0).aemeasurable, ?_⟩
      change P.map (f ∘ fun w : ℕ → ℝ => w i) = P.map (f ∘ fun w : ℕ → ℝ => w 0)
      rw [← Measure.map_map hf (measurable_pi_apply i),
        ← Measure.map_map hf (measurable_pi_apply 0), hEval, hEval]
    have hind : Pairwise (Function.onFun (fun x1 x2 => x1 ⟂ᵢ[P] x2) X) := by
      have h := iIndepFun_infinitePi (P := fun _ : ℕ => prior) (X := fun _ => f) (fun _ => hf)
      intro i j hij
      exact h.indepFun hij
    let avg (k : ℕ) (w : ℕ → ℝ) := (∑ i ∈ Finset.range k, X i w) / (k : ℝ)
    have hInt : (∫ w, X 0 w ∂P) = eps := by
      change (∫ w : ℕ → ℝ, f (w 0) ∂P) = eps
      rw [← integral_map (μ := P) (φ := fun w : ℕ → ℝ => w 0)
        (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable, hEval]
      exact hmean
    have hae : ∀ᵐ w ∂P, Tendsto (fun m => avg (p m) w) atTop (𝓝 eps) := by
      have hh := strong_law_ae_real X hi hind hd
      rw [hInt] at hh
      filter_upwards [hh] with w hw
      exact hw.comp hp
    have hprob : TendstoInMeasure P (fun m => avg (p m)) atTop (fun _ => eps) := by
      apply tendstoInMeasure_of_tendsto_ae _ hae
      intro m
      exact ((Finset.measurable_sum _ (fun i _ => hX i)).div measurable_const).aestronglyMeasurable
    intro tol htol
    have hlim := (tendstoInMeasure_iff_measureReal_norm.mp hprob) tol htol
    apply squeeze_zero (fun _ => measureReal_nonneg) (g := fun m =>
      P.real {w | tol ≤ ‖avg (p m) w - eps‖}) _ hlim
    intro m
    have heq : (law m).real {a | tol < |signalFraction m a - eps|} =
        P.real {w | tol < |avg (p m) w - eps|} := by
      let proj : LassoSample (n m) (p m) → LassoVec (p m) := fun a => a.2.1
      have hpj : Measurable proj := measurable_fst.comp measurable_snd
      have hmap : (law m).map proj = Measure.pi (fun _ : Fin (p m) => prior) := by
        change (law m).map (Prod.fst ∘ Prod.snd) = _
        rw [← Measure.map_map measurable_fst measurable_snd]
        dsimp [law, lassoWorkingLaw]
        let μ : Measure (LassoDesign (n m) (p m)) :=
          Measure.pi (fun _ : Fin (n m) => Measure.pi (fun _ : Fin (p m) =>
            gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
        let ν : Measure (LassoVec (p m)) := Measure.pi (fun _ => prior)
        let η : Measure (LassoVec (n m)) := Measure.pi (fun _ => gaussianReal 0 (s^2))
        have hμ : μ Set.univ = 1 := by dsimp [μ]; exact measure_univ
        have hη : η Set.univ = 1 := by dsimp [η]; exact measure_univ
        change ((μ.prod (ν.prod η)).map Prod.snd).map Prod.fst = ν
        rw [Measure.map_snd_prod, hμ, one_smul, Measure.map_fst_prod, hη, one_smul]
      let I := Finset.range (p m)
      let e : ↥I ≃ Fin (p m) :=
        { toFun := fun i => ⟨i.1, Finset.mem_range.mp i.2⟩
          invFun := fun i => ⟨i.1, Finset.mem_range.mpr i.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let R := MeasurableEquiv.piCongrLeft (fun _ : Fin (p m) => ℝ) e
      let take : (ℕ → ℝ) → LassoVec (p m) := R ∘ I.restrict
      have ht : Measurable take := R.measurable.comp I.measurable_restrict
      have ht_apply (w : ℕ → ℝ) (j : Fin (p m)) : take w j = w j := rfl
      have htmap : P.map take = Measure.pi (fun _ : Fin (p m) => prior) := by
        change P.map (R ∘ I.restrict) = _
        rw [← Measure.map_map R.measurable I.measurable_restrict]
        rw [Measure.infinitePi_map_restrict (fun _ : ℕ => prior)]
        exact (measurePreserving_piCongrLeft (fun _ : Fin (p m) => prior) e).map_eq
      let stat (b : LassoVec (p m)) := (∑ j : Fin (p m), f (b j)) / (p m : ℝ)
      have hs : Measurable stat :=
        (Finset.measurable_sum _ (fun j _ => hf.comp (measurable_pi_apply j))).div measurable_const
      have hs_proj (a : LassoSample (n m) (p m)) : stat (proj a) = signalFraction m a := by
        dsimp [stat, proj, signalFraction]
        have hval (x : ℝ) : f x = if x ≠ 0 then 1 else 0 := by
          by_cases hx : x = 0 <;> simp [f, J, hx]
        simp only [hval, Finset.sum_boole]
        rfl
      have hs_take (w : ℕ → ℝ) : stat (take w) = avg (p m) w := by
        dsimp [stat, avg, X]
        simp only [ht_apply]
        rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => f (w i)) (p m)]
      let T : Set (LassoVec (p m)) := {b | tol < |stat b - eps|}
      have hT : MeasurableSet T := measurableSet_lt measurable_const (hs.sub measurable_const).abs
      have hleft : proj ⁻¹' T = {a | tol < |signalFraction m a - eps|} := by
        ext a
        change (tol < |stat (proj a) - eps|) ↔ _
        rw [hs_proj]
        rfl
      have hright : take ⁻¹' T = {w | tol < |avg (p m) w - eps|} := by
        ext w
        change (tol < |stat (take w) - eps|) ↔ _
        rw [hs_take]
        rfl
      unfold Measure.real
      rw [← hleft, ← hright, ← Measure.map_apply hpj hT, ← Measure.map_apply ht hT, hmap, htmap]
    rw [heq]
    refine measureReal_mono ?_ (measure_ne_top P _)
    intro w hw
    change tol ≤ ‖avg (p m) w - eps‖
    rw [Real.norm_eq_abs]
    exact hw.le
  have hKKT (m : ℕ) (X : LassoDesign (n m) (p m)) (y : LassoVec (n m)) (lam : ℝ)
      (hlam : 0 < lam) :
      let b := (fitPath m).fit X y lam
      let r : LassoVec (n m) := y - Matrix.mulVec X b
      let g : LassoVec (p m) := fun j => Matrix.mulVec (Matrix.transpose X) r j / lam
      ∀ j, |g j| ≤ 1 ∧ (j ∈ lassoSupport b → g j = Real.sign (b j)) := by
    intro b r g j
    let C : ℝ := ∑ i : Fin (n m), X i j * r i
    let A : ℝ := (∑ i : Fin (n m), (X i j)^2) / 2
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hg : g j = C / lam := rfl
    have hpert (t : ℝ) : 0 ≤ A * t^2 - C * t + lam * (|b j + t| - |b j|) := by
      let v : LassoVec (p m) := b + Pi.single j t
      have hi (i : Fin (n m)) : y i - (∑ k : Fin (p m), X i k * v k) =
          r i - X i j * t := by
        change y i - (X.mulVec v) i = r i - X i j * t
        dsimp [v]
        rw [Matrix.mulVec_add, Matrix.mulVec_single]
        change y i - ((X.mulVec b) i + MulOpposite.op t • X i j) =
          (y i - (X.mulVec b) i) - X i j * t
        rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring
      have hpen : (∑ k : Fin (p m), |v k|) - (∑ k : Fin (p m), |b k|) =
          |b j + t| - |b j| := by
        have he : (∑ k ∈ (Finset.univ.erase j), |v k|) =
            (∑ k ∈ (Finset.univ.erase j), |b k|) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          simp [v, hkj]
        have hvj : v j = b j + t := by simp [v]
        rw [← Finset.sum_erase_add Finset.univ (fun k => |v k|) (Finset.mem_univ j),
          ← Finset.sum_erase_add Finset.univ (fun k => |b k|) (Finset.mem_univ j), he, hvj]
        ring
      have hs : (∑ i : Fin (n m), (r i - X i j * t)^2) =
          (∑ i : Fin (n m), (r i)^2) +
          (∑ i : Fin (n m), (X i j)^2) * t^2 - 2 * C * t := by
        simp only [C, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hm := (fitPath m).minimizes X y lam hlam.le v
      change lassoObjective X y lam b ≤ lassoObjective X y lam v at hm
      unfold lassoObjective at hm
      simp only [hi, hs] at hm
      change (1 / 2 : ℝ) * (∑ i : Fin (n m), (r i)^2) +
          lam * (∑ k : Fin (p m), |b k|) ≤ _ at hm
      dsimp [A]
      linear_combination hm + lam * hpen
    have hslope (d a : ℝ) (ha : 0 < a)
        (h : ∀ t : ℝ, 0 < t → t ≤ a → 0 ≤ A * t^2 + d * t) : 0 ≤ d := by
      by_contra! hd
      let t := min a ((-d) / (A + 1))
      have hA1 : 0 < A + 1 := by linarith
      have ht : 0 < t := lt_min_iff.mpr ⟨ha, div_pos (by linarith) hA1⟩
      have ht' : t * (A + 1) ≤ -d :=
        (le_div_iff₀ hA1).mp (min_le_right _ _)
      have hneg : A * t + d < 0 := by linarith
      have hh := h t ht (min_le_left _ _)
      have hh' := mul_neg_of_neg_of_pos hneg ht
      nlinarith only [hh, hh']
    have hub : C ≤ lam := by
      have hh := hslope (lam - C) 1 (by norm_num) (fun t ht _ => by
        have hadd := abs_add_le (b j) t
        rw [abs_of_pos ht] at hadd
        have := mul_le_mul_of_nonneg_left hadd hlam.le
        linarith [hpert t])
      linarith
    have hlb : -lam ≤ C := by
      have hh := hslope (lam + C) 1 (by norm_num) (fun t ht _ => by
        have hadd := abs_add_le (b j) (-t)
        rw [abs_neg, abs_of_pos ht] at hadd
        have := mul_le_mul_of_nonneg_left hadd hlam.le
        nlinarith only [this, hpert (-t)])
      linarith
    rw [hg]
    refine ⟨abs_le.mpr ⟨(le_div_iff₀ hlam).mpr (by linarith),
      (div_le_iff₀ hlam).mpr (by linarith)⟩, ?_⟩
    intro hj
    have hb : b j ≠ 0 := by simpa [lassoSupport] using hj
    rcases lt_or_gt_of_ne hb with hn | hp
    · rw [Real.sign_of_neg hn]
      apply (div_eq_iff hlam.ne').mpr
      have hh := hslope (-C - lam) (-b j) (by linarith) (fun t ht ha => by
        have hh := hpert t
        rw [abs_of_nonpos (show b j + t ≤ 0 by linarith), abs_of_neg hn] at hh
        linarith)
      linarith
    · rw [Real.sign_of_pos hp]
      apply (div_eq_iff hlam.ne').mpr
      have hh := hslope (C - lam) (b j) hp (fun t ht ha => by
        have hh := hpert (-t)
        rw [abs_of_nonneg (show 0 ≤ b j + -t by linarith), abs_of_pos hp] at hh
        nlinarith only [hh])
      linarith
  let op (m : ℕ) (X : LassoDesign (n m) (p m)) : ℝ :=
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)‖
  have hCorr (m : ℕ) (X : LassoDesign (n m) (p m)) (r : LassoVec (n m)) :
      (∑ j, (X.transpose.mulVec r j)^2) ≤ (op m X)^2 * ∑ i, (r i)^2 := by
    let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)
    let U := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X.transpose)
    let v : EuclideanSpace ℝ (Fin (n m)) := WithLp.toLp 2 r
    have hnorm (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
        ‖w‖^2 = ∑ i, (w.ofLp i)^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    have hU : (U v).ofLp = X.transpose.mulVec r :=
      Matrix.ofLp_toEuclideanLin_apply X.transpose v
    have hadj : U = ContinuousLinearMap.adjoint T := by
      change (Matrix.toEuclideanLin X.transpose).toContinuousLinearMap = _
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      rfl
    have hop : ‖U‖ = op m X := by
      rw [hadj, ContinuousLinearMap.adjoint.norm_map]
    have hb := (sq_le_sq₀ (norm_nonneg (U v))
      (mul_nonneg (norm_nonneg U) (norm_nonneg v))).mpr (U.le_opNorm v)
    rw [mul_pow, hnorm, hU, hnorm, hop] at hb
    exact hb
  have hSize (m : ℕ) (X : LassoDesign (n m) (p m)) (y : LassoVec (n m)) (lam : ℝ)
      (hlam : 0 < lam) :
      lam ^ 2 * ((lassoSupport ((fitPath m).fit X y lam)).card : ℝ) ≤
        (op m X)^2 * ∑ i, (y i)^2 := by
    let b := (fitPath m).fit X y lam
    let r : LassoVec (n m) := y - X.mulVec b
    have hr : (∑ i, (r i)^2) ≤ ∑ i, (y i)^2 := by
      have hm := (fitPath m).minimizes X y lam hlam.le (0 : LassoVec (p m))
      change lassoObjective X y lam b ≤ lassoObjective X y lam 0 at hm
      unfold lassoObjective at hm
      have hzero (i : Fin (n m)) : (∑ j : Fin (p m), X i j * (0 : LassoVec (p m)) j) = 0 := by
        simp
      simp only [hzero, sub_zero] at hm
      have hp : 0 ≤ lam * (∑ j, |b j|) := by positivity
      have hz : (∑ j : Fin (p m), |(0 : LassoVec (p m)) j|) = 0 := by simp
      rw [hz, mul_zero, add_zero] at hm
      change (1 / 2 : ℝ) * (∑ i, (r i)^2) + lam * (∑ j, |b j|) ≤ _ at hm
      linarith
    have hactive (j : Fin (p m)) (hj : j ∈ lassoSupport b) :
        (X.transpose.mulVec r j)^2 = lam^2 := by
      have h := (hKKT m X y lam hlam j).2 hj
      change X.transpose.mulVec r j / lam = Real.sign (b j) at h
      have hh := (div_eq_iff hlam.ne').mp h
      have hb : b j ≠ 0 := by simpa [lassoSupport] using hj
      rcases lt_or_gt_of_ne hb with hneg | hpos
      · rw [Real.sign_of_neg hneg] at hh
        rw [hh]
        ring
      · rw [Real.sign_of_pos hpos] at hh
        rw [hh]
        ring
    calc
      lam ^ 2 * ((lassoSupport b).card : ℝ) = ∑ j ∈ lassoSupport b, lam^2 := by simp [mul_comm]
      _ = ∑ j ∈ lassoSupport b, (X.transpose.mulVec r j)^2 := by
        exact Finset.sum_congr rfl (fun j hj => (hactive j hj).symm)
      _ ≤ ∑ j, (X.transpose.mulVec r j)^2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro j _ _
        positivity
      _ ≤ (op m X)^2 * ∑ i, (r i)^2 := hCorr m X r
      _ ≤ (op m X)^2 * ∑ i, (y i)^2 := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
  refine ⟨?_, hKKT, hEnergy, hSignal⟩
  obtain ⟨G, hG⟩ := hGeneric
  refine ⟨G, hG, ?_⟩
  intro c hc
  let K : ℝ := (1 + (Real.sqrt delta)⁻¹) + 1
  let D : ℝ := |energyLimit| + 1
  let L : ℝ := Real.sqrt (K ^ 2 * D / c) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hCut : K ^ 2 * D ≤ c * L ^ 2 := by
    have hval : 0 ≤ K ^ 2 * D / c := by positivity
    have hsq := Real.sq_sqrt hval
    have hroot := Real.sqrt_nonneg (K ^ 2 * D / c)
    have hle : K ^ 2 * D / c ≤ L ^ 2 := by dsimp [L]; nlinarith
    exact (div_le_iff₀ hc).mp hle |>.trans_eq (mul_comm _ _)
  let A (m : ℕ) : Set (LassoSample (n m) (p m)) := {a | a.1 ∉ G m}
  let B (m : ℕ) : Set (LassoSample (n m) (p m)) :=
    {a | 1 < |op m a.1 - (1 + (Real.sqrt delta)⁻¹)|}
  let C (m : ℕ) : Set (LassoSample (n m) (p m)) := {a | 1 < |responseEnergy m a - energyLimit|}
  let S (m : ℕ) : Set (LassoSample (n m) (p m)) := {a | eps / 2 < |signalFraction m a - eps|}
  let bad (m : ℕ) := A m ∪ (B m ∪ (C m ∪ S m))
  have hAmeas (m : ℕ) : MeasurableSet (A m) :=
    ((hG m).1.preimage measurable_fst).compl
  have hBmeas (m : ℕ) : MeasurableSet (B m) := by
    have hm : Measurable (fun a : LassoSample (n m) (p m) => op m a.1) := by
      let T : LassoDesign (n m) (p m) →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin (p m)) →L[ℝ] EuclideanSpace ℝ (Fin (n m))) :=
        { toFun := fun X => (Matrix.toEuclideanLin X).toContinuousLinearMap
          map_add' := by
            intro X Y
            apply ContinuousLinearMap.coe_injective
            exact (Matrix.toEuclideanLin : LassoDesign (n m) (p m) ≃ₗ[ℝ] _).map_add X Y
          map_smul' := by
            intro k X
            apply ContinuousLinearMap.coe_injective
            exact (Matrix.toEuclideanLin : LassoDesign (n m) (p m) ≃ₗ[ℝ] _).map_smul k X }
      exact T.continuous_of_finiteDimensional.norm.measurable.comp measurable_fst
    exact measurableSet_lt measurable_const (hm.sub measurable_const).abs
  have hCmeas (m : ℕ) : MeasurableSet (C m) := by
    have hm : Measurable (responseEnergy m) := by
      dsimp [responseEnergy, lassoResponse]
      fun_prop
    exact measurableSet_lt measurable_const (hm.sub measurable_const).abs
  have hSmeas (m : ℕ) : MeasurableSet (S m) := by
    have hm : Measurable (signalFraction m) := by
      have heq (a : LassoSample (n m) (p m)) : signalFraction m a =
          (∑ j : Fin (p m), if a.2.1 j ≠ 0 then (1 : ℝ) else 0) / (p m : ℝ) := by
        rw [Finset.sum_boole]
        rfl
      rw [show signalFraction m = _ from funext heq]
      apply Measurable.div _ measurable_const
      apply Finset.measurable_sum
      intro j _
      apply Measurable.ite _ measurable_const measurable_const
      exact (((measurableSet_singleton (0 : ℝ)).preimage
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)))).compl
    exact measurableSet_lt measurable_const (hm.sub measurable_const).abs
  have hbadmeas (m : ℕ) : MeasurableSet (bad m) :=
    (hAmeas m).union ((hBmeas m).union ((hCmeas m).union (hSmeas m)))
  refine ⟨L, hL, fun m => (bad m)ᶜ, fun m => (hbadmeas m).compl, ?_, ?_⟩
  · have hAz (m : ℕ) : (law m).real (A m) = 0 := by
      have h1 := (hG m).2.1
      rw [Measure.map_apply measurable_fst (hG m).1] at h1
      have hcomp : A m = (Prod.fst ⁻¹' (G m))ᶜ := rfl
      rw [hcomp, measureReal_compl ((hG m).1.preimage measurable_fst), probReal_univ]
      simp [Measure.real, h1]
    have hBz : Tendsto (fun m => (law m).real (B m)) atTop (𝓝 0) :=
      hSpectral 1 (by norm_num)
    have hCz : Tendsto (fun m => (law m).real (C m)) atTop (𝓝 0) :=
      hEnergy 1 (by norm_num)
    have hSz : Tendsto (fun m => (law m).real (S m)) atTop (𝓝 0) :=
      hSignal (eps / 2) (by positivity)
    have ht : Tendsto (fun m => (law m).real (bad m)) atTop (𝓝 0) := by
      apply squeeze_zero (fun _ => measureReal_nonneg) (g := fun m =>
        (law m).real (B m) + ((law m).real (C m) + (law m).real (S m)))
      · intro m
        have h1 := measureReal_union_le (μ := law m) (A m) (B m ∪ (C m ∪ S m))
        have h2 := measureReal_union_le (μ := law m) (B m) (C m ∪ S m)
        have h3 := measureReal_union_le (μ := law m) (C m) (S m)
        rw [hAz m, zero_add] at h1
        dsimp [bad]
        linarith only [h1, h2, h3]
      · simpa using hBz.add (hCz.add hSz)
    simpa only [measureReal_compl (hbadmeas _), probReal_univ, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  · intro m a ha
    have hgood : a.1 ∈ G m ∧ |op m a.1 - (1 + (Real.sqrt delta)⁻¹)| ≤ 1 ∧
        |responseEnergy m a - energyLimit| ≤ 1 ∧ |signalFraction m a - eps| ≤ eps / 2 := by
      simpa [bad, A, B, C, S, not_or, not_lt] using ha
    have hX : op m a.1 ≤ K := by
      have hh := (abs_le.mp hgood.2.1).2
      dsimp [K]
      linarith
    have hY : responseEnergy m a ≤ D := by
      have hh := (abs_le.mp hgood.2.2.1).2
      dsimp [D]
      linarith [le_abs_self energyLimit]
    refine ⟨hgood.1, ?_, ?_⟩
    · linarith [(abs_le.mp hgood.2.2.2).1]
    · intro lam hlam
      have hll : 0 < lam := hL.trans hlam
      have hpR : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
      let q : ℝ := ((lassoSupport ((fitPath m).fit a.1 (lassoResponse a) lam)).card : ℝ)
      have hY0 : 0 ≤ responseEnergy m a := by dsimp [responseEnergy]; positivity
      have hX0 : 0 ≤ op m a.1 := norm_nonneg _
      have hmain : lam ^ 2 * (q / (p m : ℝ)) ≤ (op m a.1)^2 * responseEnergy m a := by
        have hh := div_le_div_of_nonneg_right (hSize m a.1 (lassoResponse a) lam hll) hpR.le
        dsimp [responseEnergy, q]
        simpa only [mul_div_assoc] using hh
      have hfin : lam^2 * (q / (p m : ℝ)) ≤ c * lam^2 := calc
        _ ≤ (op m a.1)^2 * responseEnergy m a := hmain
        _ ≤ K^2 * D := mul_le_mul ((sq_le_sq₀ hX0 hK.le).mpr hX) hY hY0 (sq_nonneg K)
        _ ≤ c * L^2 := hCut
        _ ≤ c * lam^2 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hL.le hll.le).mpr hlam.le) hc.le
      exact le_of_mul_le_mul_left (hfin.trans_eq (mul_comm c _)) (by positivity : 0 < lam^2)
  /- @proof-region region.target-node.session.229dab5e56b78682 end -/

end

end Statlib.Imported

