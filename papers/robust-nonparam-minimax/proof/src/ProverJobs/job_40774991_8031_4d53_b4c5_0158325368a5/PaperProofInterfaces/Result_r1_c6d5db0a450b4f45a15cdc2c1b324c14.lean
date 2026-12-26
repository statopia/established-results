import Lean
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Vocabulary
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.ProvedNodes
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Base

namespace PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_3_11 :
    ∃ a cMin : ℝ, 0 < a ∧ a ≤ 1 / 192 ∧ 8 ≤ cMin ∧
      ∀ (L sigma c : ℝ), 0 < L → 0 < sigma → cMin ≤ c →
      ∃ B : ℝ, 0 < B ∧
        ∀ (p n : ℕ), 0 < n → Even n →
        ∀ (eps : ℝ), 0 ≤ eps → eps ≤ 1 / 64 →
        ∀ (X : Set (EuclideanSpace ℝ (Fin p))), MeasurableSet X →
        ∀ (PX : Measure (T311X X)) [IsProbabilityMeasure PX],
        ∀ (F : Set (T311X X → ℝ)), T311Star F →
          (∀ (f : T311X X → ℝ), f ∈ F → Measurable f ∧ MemLp f 2 PX) →
          T311Bernstein PX F L →
        ∀ (d : ℝ), IsLUB {r : ℝ | ∃ (f g : T311X X → ℝ),
            f ∈ F ∧ g ∈ F ∧ r = t311Dist PX f g} d →
        ∀ (root : T311X X → ℝ), root ∈ F →
          let D := t311Dist PX
          let J := t311Stop D F d c a L sigma n
          (∃ G : T311Tree (T311X X), T311IsPrunedTree D F d c root J G) ∧
          ∀ (G : T311Tree (T311X X)), T311IsPrunedTree D F d c root J G →
            t311Risk (n := n) PX F sigma eps (t311Estimate D d c a L sigma eps root J G) ≤
              ENNReal.ofReal (B * min (max (t311Eta d c a L sigma J ^ (2 : ℕ)) eps)
                (d ^ (2 : ℕ)))
:= by
  /- @proof-region region.root.5556588f1a9a begin -/
  classical
  let a : ℝ := 1 / 100000
  have ha : 0 < a := by norm_num [a]
  refine ⟨a, 8, ha, by norm_num [a], le_rfl, ?_⟩
  intro L sigma c hL hSigma hc
  let S := L + sigma ^ (2 : ℕ)
  have hS : 0 < S := by dsimp [S]; positivity
  have hc0 : 0 < c := by linarith
  let kappa := (1 + 3 * c) * Real.sqrt (S / a) / 2
  let Q := kappa ^ (2 : ℕ) * (1 + 256 / (Real.log 2) ^ (2 : ℕ))
  let R := c ^ (2 : ℕ) * S / (4 * a)
  let B := max (1 : ℝ) (4 * max Q R)
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨B, by linarith, ?_⟩
  intro p n hn hnEven eps hEps hEpsUpper X hX PX hPX F hStar hF hBernstein d hDiam root hRoot
  let D := t311Dist PX
  let J := t311Stop D F d c a L sigma n
  let eta := t311Eta d c a L sigma
  let M (j : ℕ) := t311LocalPacking D F (t311Radius d j) (2 * c)
  change (∃ G, T311IsPrunedTree D F d c root J G) ∧ _
  obtain ⟨hJ, hExists, hZero, hEntropy⟩ :=
    stopped_tree_construction_ed3fa270 p X hX PX F hStar hF d hDiam root hRoot
      a L sigma c ha hL hSigma hc n hn
  change 1 ≤ J at hJ
  refine ⟨hExists, ?_⟩
  intro G hTree
  have hDistNonneg (f g : T311X X → ℝ) : 0 ≤ D f g := Real.sqrt_nonneg _
  have hBound (f g : T311X X → ℝ) (hf : f ∈ F) (hg : g ∈ F) : D f g ≤ d :=
    hDiam.1 ⟨f, g, hf, hg, rfl⟩
  have hd0 : 0 ≤ d := (hDistNonneg root root).trans (hBound root root hRoot hRoot)
  have hScale : d ^ 2 ≤ L := by
    apply (Real.le_sqrt hd0 hL.le).mp
    apply hDiam.2
    rintro s ⟨u,v,hu,hv,rfl⟩
    let Y := fun x => (u x - v x) ^ (2 : ℕ)
    have hm := (hF u hu).1.sub (hF v hv).1
    have hmY : Measurable Y := hm.pow_const _
    have hiY : Integrable Y PX :=
      (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp ((hF u hu).2.sub (hF v hv).2)
    have heq : D u v ^ 2 = ∫ x, Y x ∂PX :=
      Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
    have h4 : (∫⁻ x, ENNReal.ofReal (Y x ^ 2) ∂PX) ≤ ENNReal.ofReal (L * D u v ^ 2) := by
      have h4' := hBernstein 2 le_rfl u v hu hv
      norm_num at h4'
      convert h4' using 2
      funext x
      have hh : Y x ^ 2 = |u x - v x| ^ 4 := by
        rcases le_total 0 (u x - v x) with hx | hx
        · rw [abs_of_nonneg hx]; dsimp [Y]; ring
        · rw [abs_of_nonpos hx]; dsimp [Y]; ring
      rw [hh, ENNReal.ofReal_pow (abs_nonneg _)]
    have hInt4 : Integrable (fun x => Y x ^ 2) PX :=
      ⟨(hmY.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg (Y x))).mpr
          (h4.trans_lt (by simp))⟩
    have hReal4 : (∫ x, Y x ^ 2 ∂PX) ≤ L * D u v ^ 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg (Y x))
        (hmY.pow_const 2).aestronglyMeasurable]
      simpa [ENNReal.toReal_ofReal (show 0 ≤ L * D u v ^ 2 by positivity)] using
        ENNReal.toReal_mono (by simp) h4
    have hjens : (∫ x, Y x ∂PX) ^ 2 ≤ ∫ x, Y x ^ 2 ∂PX :=
      (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (by fun_prop) isClosed_Ici
        (Filter.Eventually.of_forall fun x => sq_nonneg (u x - v x)) hiY hInt4
    apply (Real.le_sqrt (hDistNonneg u v) hL.le).mpr
    rw [← heq] at hjens
    by_contra! hbad
    have hpos := mul_pos (sub_pos.mpr hbad) (show 0 < D u v ^ 2 by linarith)
    nlinarith
  change t311Risk PX F sigma eps (t311Estimate D d c a L sigma eps root J G) ≤
    ENNReal.ofReal (B * min (max (eta J ^ 2) eps) (d ^ 2))
  unfold t311Risk
  refine iSup_le fun f => iSup_le fun P => iSup_le fun K => ?_
  let mu := (t311CleanLaw n f.val P.val).compProd K.val
  let T (z : T311Sample (T311X X) n × T311Sample (T311X X) n) :=
    D (t311Estimate D d c a L sigma eps root J G z.2) f.val
  change (∫⁻ z, ENNReal.ofReal (T z ^ 2) ∂mu) ≤ _
  letI : IsProbabilityMeasure P.val := P.property.1
  letI : IsMarkovKernel K.val := K.property.1
  have hClean : IsProbabilityMeasure (t311CleanLaw n f.val P.val) := by
    constructor
    have hf := (hF f.val f.property).1
    unfold t311CleanLaw
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  letI := hClean
  letI : IsProbabilityMeasure mu := by dsimp [mu]; infer_instance
  let h (i : ℕ) := t311Estimate D d c a L sigma eps root i G (n := n)
  have hRootEst (w : T311Sample (T311X X) n) : h 1 w = root := by
    simp [h, t311Estimate, t311Path, hTree.1]
  have hT0 (z) : 0 ≤ T z := hDistNonneg _ _
  have hTcap (z) : T z ≤ d := by
    by_cases hOne : J = 1
    · change D (h J z.2) f.val ≤ d
      rw [hOne, hRootEst]
      exact hBound _ _ hRoot f.property
    · have hTwo : 2 ≤ J := by omega
      have hd := (hEntropy 2 le_rfl hTwo).1
      have hPath := finite_path_displacement_8f68640d PX F hF d c hd hc root hRoot
        J hJ G hTree n a L sigma eps z.2
      exact hBound _ _ (hPath.1 J hJ le_rfl) f.property
  let loss := ∫⁻ z, ENNReal.ofReal (T z ^ 2) ∂mu
  have hLossCap : loss ≤ ENNReal.ofReal (d ^ 2) := by
    calc
      loss ≤ ∫⁻ _z, ENNReal.ofReal (d ^ 2) ∂mu :=
        lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (by nlinarith [hT0 z, hTcap z]))
      _ = _ := by simp
  have hEtaSq (i : ℕ) : eta i ^ 2 = a * t311Delta d c i ^ 2 / S := by
    change (Real.sqrt (a / S) * t311Delta d c i) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (div_nonneg ha.le hS.le)]
    ring
  have hRootRate : d ^ 2 = R * eta 1 ^ 2 := by
    rw [hEtaSq]
    simp [t311Delta, t311Radius, R]
    field_simp
    <;> ring
  have hEtaStep (i : ℕ) (hi : 1 ≤ i) : eta i = 2 * eta (i + 1) := by
    dsimp [eta, t311Eta, t311Delta, t311Radius]
    have hp : (2 : ℝ) ^ i = 2 ^ (i - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hi, pow_succ]
    rw [hp]
    field_simp
    <;> ring
  have hEta0 (i : ℕ) : 0 ≤ eta i := by
    dsimp [eta, t311Eta, t311Delta, t311Radius]; positivity
  have hFeasibleMono (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : eta j ≤ eta i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have heq := hEtaStep j (hi.trans hj)
      linarith [hEta0 (j + 1)]
  have hLossScale : loss ≤ ENNReal.ofReal (B * max (eta J ^ 2) eps) := by
    let levels := (Finset.range (J + 1)).filter (fun i => i = 1 ∨ 2 ≤ i ∧ eps ≤ eta i ^ 2)
    have hOneMem : 1 ∈ levels := by simp [levels]; omega
    let k := levels.max' ⟨1, hOneMem⟩
    have hkMem : k ∈ levels := Finset.max'_mem _ _
    have hkUpper : k ≤ J := by
      have hk := (Finset.mem_filter.mp hkMem).1
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkLower : 1 ≤ k := Finset.le_max' _ _ hOneMem
    have hkRate : eta k ^ 2 ≤ 4 * max (eta J ^ 2) eps := by
      by_cases hkJ : k = J
      · rw [hkJ]
        nlinarith [le_max_left (eta J ^ 2) eps, sq_nonneg (eta J)]
      · have hklt : k + 1 ≤ J := by omega
        have hnfeas : ¬ eps ≤ eta (k + 1) ^ 2 := by
          intro hh
          have hm : k + 1 ∈ levels := by
            apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_range.mpr (by omega), Or.inr ⟨by omega, hh⟩⟩
          have := Finset.le_max' levels _ hm
          change k + 1 ≤ k at this
          omega
        rw [hEtaStep k hkLower]
        nlinarith [lt_of_not_ge hnfeas, le_max_right (eta J ^ 2) eps]
    have hR0 : 0 ≤ R := by dsimp [R]; positivity
    have hRle : 4 * R ≤ B := by
      have hr : R ≤ max Q R := le_max_right _ _
      have hb : 4 * max Q R ≤ B := le_max_right _ _
      linarith
    by_cases hk1 : k = 1
    · apply hLossCap.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hRootRate]
      have h := mul_le_mul_of_nonneg_left hkRate hR0
      rw [hk1] at h
      calc
        R * eta 1 ^ 2 ≤ (4 * R) * max (eta J ^ 2) eps := by linarith
        _ ≤ B * max (eta J ^ 2) eps := mul_le_mul_of_nonneg_right hRle (hEps.trans (le_max_right _ _))
    · have hk2 : 2 ≤ k := by omega
      have hJ2 : 2 ≤ J := hk2.trans hkUpper
      have hd : 0 < d := (hEntropy 2 le_rfl hJ2).1
      have hkFeas : eps ≤ eta k ^ 2 := by
        rcases (Finset.mem_filter.mp hkMem).2 with hh | hh
        · exact (hk1 hh).elim
        · exact hh.2
      let bad (i : ℕ) : Set (T311Sample (T311X X) n × T311Sample (T311X X) n) :=
        {z | d / (2 : ℝ) ^ (i - 1) < D (h i z.2) f.val}
      let jump (i : ℕ) := (bad (i - 1))ᶜ ∩ bad i
      have hBad1 (z) : z ∉ bad 1 := by
        change ¬ d / (2 : ℝ) ^ (1 - 1 : ℕ) < D (h 1 z.2) f.val
        rw [hRootEst]
        simpa using not_lt_of_ge (hBound _ _ hRoot f.property)
      have hLog (i : ℕ) (hi : 2 ≤ i) (hik : i ≤ k) :
          Real.log 2 < (n : ℝ) * eta i ^ 2 := by
        obtain ⟨_, m, hm, hMi, ht⟩ := hEntropy i hi (hik.trans hkUpper)
        exact (le_max_right _ _).trans_lt ht
      have hJump (i : ℕ) (hi : 2 ≤ i) (hik : i ≤ k) :
          mu (jump i) ≤ ENNReal.ofReal (4 * Real.exp (-((n : ℝ) * eta i ^ 2) / 2)) := by
        obtain ⟨_, m, hm, hMi, ht⟩ := hEntropy i hi (hik.trans hkUpper)
        change M i = (m : ℕ∞) at hMi
        have hFin : M i ≠ ⊤ := by rw [hMi]; simp
        have hFeas : eps ≤ (1 / 100000 : ℝ) * t311Delta d c i ^ 2 / (L + sigma ^ 2) := by
          have hle := hFeasibleMono i k (by omega) hik
          change eps ≤ a * t311Delta d c i ^ 2 / S
          rw [← hEtaSq]
          exact hkFeas.trans (by nlinarith [hEta0 i, hEta0 k])
        have htr := fixed_offspring_transition_c0f19adf PX F hStar hF L sigma hL hSigma
          hBernstein d c hd hScale hc hDiam root f.val hRoot f.property n hn hnEven eps
          hEps hEpsUpper J hJ2 G hTree i hi (hik.trans hkUpper) hFin hFeas P.val P.property K.val K.property
        change mu (jump i) ≤ ENNReal.ofReal (4 * (M i).toNat ^ (2 : ℕ) *
          Real.exp (-(n : ℝ) * eta i ^ 2)) at htr
        rw [hMi] at htr
        simp only [ENat.toNat_coe] at htr
        apply htr.trans (ENNReal.ofReal_le_ofReal ?_)
        have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
        have hlog : 4 * Real.log (m : ℝ) < (n : ℝ) * eta i ^ 2 :=
          (le_max_left _ _).trans_lt ht
        calc
          4 * (m : ℝ) ^ 2 * Real.exp (-(n : ℝ) * eta i ^ 2) =
              4 * Real.exp (2 * Real.log (m : ℝ) - (n : ℝ) * eta i ^ 2) := by
            rw [show 2 * Real.log (m : ℝ) - (n : ℝ) * eta i ^ 2 =
              (Real.log (m : ℝ) + Real.log (m : ℝ)) + (-(n : ℝ) * eta i ^ 2) by ring]
            rw [Real.exp_add, Real.exp_add, Real.exp_log hm0]
            ring
          _ ≤ _ := by gcongr; linarith
      let v (u : T311X X → ℝ) (hu : u ∈ F) := (hF u hu).2.toLp u
      have hMetric (u w : T311X X → ℝ) (hu : u ∈ F) (hw : w ∈ F) :
          dist (v u hu) (v w hw) = D u w := by
        have hlp := (hF u hu).2.sub (hF w hw).2
        have hm := (hF u hu).1.sub (hF w hw).1
        rw [dist_eq_norm, show v u hu - v w hw = hlp.toLp (u - w) from
          ((hF u hu).2.toLp_sub (hF w hw).2).symm, Lp.norm_def,
          eLpNorm_congr_ae hlp.coeFn_toLp,
          eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
        unfold D t311Dist
        rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun x => sq_nonneg (u x - w x))
          (hm.pow_const 2).aestronglyMeasurable, Real.sqrt_eq_rpow, ENNReal.toReal_rpow]
        norm_num
        congr 3
        funext x
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        have he : |u x - w x| ^ 2 = (u x - w x) ^ 2 := by
          rcases le_total 0 (u x - w x) with hp | hp
          · rw [abs_of_nonneg hp]
          · rw [abs_of_nonpos hp]; ring
        exact congrArg ENNReal.ofReal he
      have hKappa : 0 < kappa := by dsimp [kappa]; positivity
      have hRadiusCalc (i : ℕ) (hi : 1 ≤ i) :
          kappa * eta i = (1 + 3 * c) * d / (c * (2 : ℝ) ^ (i - 1)) := by
        have hs : Real.sqrt (S / a) * Real.sqrt (a / S) = 1 := by
          rw [← Real.sqrt_mul (div_nonneg hS.le ha.le)]
          have he : S / a * (a / S) = 1 := by field_simp
          rw [he]; norm_num
        change (1 + 3 * c) * Real.sqrt (S / a) / 2 *
          (Real.sqrt (a / S) * (2 * d / (2 : ℝ) ^ (i - 1) / c)) = _
        linear_combination (1 + 3*c) * d / (c * (2 : ℝ) ^ (i - 1)) * hs
      have hGood (i : ℕ) (hi : 2 ≤ i) (hik : i ≤ k) (z) (hz : z ∉ bad i) : T z ≤ kappa * eta i := by
        have hp := finite_path_displacement_8f68640d PX F hF d c hd hc root hRoot
          J hJ G hTree n a L sigma eps z.2
        have hiJ := hik.trans hkUpper
        have hiF := hp.1 i (by omega) hiJ
        have hJF := hp.1 J hJ le_rfl
        change h i z.2 ∈ F at hiF
        change h J z.2 ∈ F at hJF
        have htri := dist_triangle (v (h J z.2) hJF) (v (h i z.2) hiF) (v f.val f.property)
        rw [dist_comm (v (h J z.2) hJF) (v (h i z.2) hiF),
          hMetric (h J z.2) f.val hJF f.property, hMetric (h i z.2) (h J z.2) hiF hJF,
          hMetric (h i z.2) f.val hiF f.property] at htri
        have hmove : D (h i z.2) (h J z.2) ≤ d * (2 + 4*c) / (c * (2:ℝ)^i) := hp.2 i J hi hiJ le_rfl
        have hclose : D (h i z.2) f.val ≤ d / (2:ℝ)^(i-1) := le_of_not_gt hz
        change T z ≤ _ at htri
        have he : d * (2 + 4*c) / (c * (2:ℝ)^i) + d / (2:ℝ)^(i-1) = kappa * eta i := by
          rw [hRadiusCalc i (by omega)]
          have hp2 : (2:ℝ)^i = (2:ℝ)^(i-1)*2 := by
            conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ i by omega), pow_succ]
          rw [hp2]
          field_simp
          <;> ring
        linarith
      have hGood1 (z) : T z ≤ kappa * eta 1 := by
        rw [hRadiusCalc 1 le_rfl]
        norm_num
        refine (hTcap z).trans ?_
        apply (le_div_iff₀ hc0).mpr
        nlinarith [mul_nonneg hd0 hc0.le]
      let W (i : ℕ) : ℝ := (2 * kappa * eta i) ^ 2
      let V (i : ℕ) := (toMeasurable mu (jump i)).indicator (fun _ => ENNReal.ofReal (W i))
      let I := Finset.Icc 2 k
      have hPoint (z) : ENNReal.ofReal (T z ^ 2) ≤
          ENNReal.ofReal ((kappa * eta k) ^ 2) + ∑ i ∈ I, V i z := by
        by_cases hkGood : z ∉ bad k
        · have hle := hGood k hk2 le_rfl z hkGood
          calc
            ENNReal.ofReal (T z ^ 2) ≤ ENNReal.ofReal ((kappa * eta k) ^ 2) :=
              ENNReal.ofReal_le_ofReal (by nlinarith [hT0 z])
            _ ≤ _ := by simp
        · have hex : ∃ i, 2 ≤ i ∧ i ≤ k ∧ z ∈ bad i := ⟨k, hk2, le_rfl, not_not.mp hkGood⟩
          let i := Nat.find hex
          have hi := Nat.find_spec hex
          change 2 ≤ i ∧ i ≤ k ∧ z ∈ bad i at hi
          have hprev : z ∉ bad (i - 1) := by
            by_cases hi2 : i = 2
            · simpa [hi2] using hBad1 z
            · intro hz
              exact Nat.find_min hex (show i - 1 < i by omega) ⟨by omega, by omega, hz⟩
          have ht : T z ≤ kappa * eta (i - 1) := by
            by_cases hi2 : i = 2
            · simpa [hi2] using hGood1 z
            · exact hGood (i - 1) (by omega) (by omega) z hprev
          have he := hEtaStep (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at he
          rw [he] at ht
          have hVz : V i z = ENNReal.ofReal (W i) := by
            have hz : z ∈ toMeasurable mu (jump i) := subset_toMeasurable mu _ ⟨hprev, hi.2.2⟩
            simp [V, hz]
          have him : i ∈ I := Finset.mem_Icc.mpr ⟨hi.1, hi.2.1⟩
          calc
            ENNReal.ofReal (T z ^ 2) ≤ ENNReal.ofReal (W i) :=
              ENNReal.ofReal_le_ofReal (by dsimp [W]; nlinarith [hT0 z])
            _ = V i z := hVz.symm
            _ ≤ ∑ j ∈ I, V j z := Finset.single_le_sum (f := fun j => V j z) (fun _ _ => zero_le _) him
            _ ≤ _ := by simp
      have hV (i : ℕ) (hi : i ∈ I) :
          (∫⁻ z, V i z ∂mu) ≤ ENNReal.ofReal (W i * (4 * Real.exp (-((n : ℝ) * eta i ^ 2) / 2))) := by
        obtain ⟨hi2, hik⟩ := Finset.mem_Icc.mp hi
        rw [show V i = _ from rfl, lintegral_indicator (measurableSet_toMeasurable mu _),
          lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, measure_toMeasurable,
          ENNReal.ofReal_mul (sq_nonneg _)]
        gcongr
        exact hJump i hi2 hik
      have hLoss1 : loss ≤ ENNReal.ofReal ((kappa * eta k) ^ 2) +
          ∑ i ∈ I, ENNReal.ofReal (W i * (4 * Real.exp (-((n : ℝ) * eta i ^ 2) / 2))) := by
        refine (lintegral_mono hPoint).trans ?_
        rw [lintegral_add_left measurable_const, lintegral_finset_sum I
          (fun i _ => measurable_const.indicator (measurableSet_toMeasurable mu (jump i))), lintegral_const]
        simp only [measure_univ, mul_one]
        gcongr with i hi
        exact hV i hi
      have hLog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
      have hEtaPos (i : ℕ) : 0 < eta i := by
        dsimp [eta, t311Eta, t311Delta, t311Radius]; positivity
      let U := 128 * kappa ^ 2 / (n : ℝ) ^ 2
      have hU : 0 ≤ U := by dsimp [U]; positivity
      have hTerm (i : ℕ) : W i * (4 * Real.exp (-((n : ℝ) * eta i ^ 2) / 2)) ≤
          U * (eta i ^ 2)⁻¹ := by
        let t := (n : ℝ) * eta i ^ 2
        have ht : 0 < t := mul_pos hn0 (pow_pos (hEtaPos i) 2)
        have hExp : Real.exp (-t / 2) ≤ 8 / t ^ 2 := by
          rw [show -t / 2 = -(t / 2) by ring, Real.exp_neg]
          apply (le_div_iff₀ (show 0 < t ^ 2 by positivity)).mpr
          calc
            (Real.exp (t / 2))⁻¹ * t ^ 2 = t ^ 2 / Real.exp (t / 2) := by ring
            _ ≤ 8 := by
              apply (div_le_iff₀ (Real.exp_pos _)).mpr
              nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ t / 2 by positivity)]
        calc
          W i * (4 * Real.exp (-t / 2)) ≤ W i * (4 * (8 / t ^ 2)) := by
            have hw : 0 ≤ W i := sq_nonneg _
            gcongr
          _ = U * (eta i ^ 2)⁻¹ := by
            dsimp [W, U, t]
            field_simp [(hEtaPos i).ne', hn0.ne']
            <;> ring
      have hInvSum (m : ℕ) (hm : 2 ≤ m) :
          (∑ i ∈ Finset.Icc 2 m, (eta i ^ 2)⁻¹) ≤ 2 * (eta m ^ 2)⁻¹ := by
        induction m, hm using Nat.le_induction with
        | base =>
          simp
          linarith [show 0 ≤ (eta 2 ^ 2)⁻¹ by positivity]
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega)]
          have he : (eta m ^ 2)⁻¹ = (eta (m + 1) ^ 2)⁻¹ / 4 := by
            rw [hEtaStep m (by omega)]
            field_simp [(hEtaPos (m + 1)).ne']
            <;> ring
          rw [he] at ih
          linarith [show 0 ≤ (eta (m + 1) ^ 2)⁻¹ by positivity]
      have hTail : U * (2 * (eta k ^ 2)⁻¹) ≤ kappa ^ 2 * (256 / Real.log 2 ^ 2) * eta k ^ 2 := by
        have ht := hLog k hk2 le_rfl
        have ht2 : Real.log 2 ^ 2 ≤ ((n : ℝ) * eta k ^ 2) ^ 2 := by nlinarith
        have hden : 0 < ((n : ℝ) * eta k ^ 2) ^ 2 := by
          exact pow_pos (hLog0.trans ht) 2
        have he : 1 / ((n : ℝ) * eta k ^ 2) ^ 2 ≤ 1 / Real.log 2 ^ 2 := by
          gcongr
        calc
          _ = (256 * kappa ^ 2 * eta k ^ 2) * (1 / ((n : ℝ) * eta k ^ 2) ^ 2) := by
            dsimp [U]
            field_simp [(hEtaPos k).ne', hn0.ne']
            <;> ring
          _ ≤ (256 * kappa ^ 2 * eta k ^ 2) * (1 / Real.log 2 ^ 2) :=
            mul_le_mul_of_nonneg_left he (by positivity)
          _ = _ := by ring
      have hQ : loss ≤ ENNReal.ofReal (Q * eta k ^ 2) := by
        apply hLoss1.trans
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by dsimp [W]; positivity),
          ← ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg (fun i _ => by dsimp [W]; positivity))]
        apply ENNReal.ofReal_le_ofReal
        have hsum : (∑ i ∈ I, W i * (4 * Real.exp (-((n : ℝ) * eta i ^ 2) / 2))) ≤
            U * (2 * (eta k ^ 2)⁻¹) := by
          calc
            _ ≤ ∑ i ∈ I, U * (eta i ^ 2)⁻¹ := Finset.sum_le_sum (fun i _ => hTerm i)
            _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hInvSum k hk2) hU
        calc
          _ ≤ (kappa * eta k) ^ 2 + kappa ^ 2 * (256 / Real.log 2 ^ 2) * eta k ^ 2 := by linarith
          _ = _ := by dsimp [Q]; ring
      have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
      have hQle : 4 * Q ≤ B := by
        have hq : Q ≤ max Q R := le_max_left _ _
        have hb : 4 * max Q R ≤ B := le_max_right _ _
        linarith
      apply hQ.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        Q * eta k ^ 2 ≤ (4 * Q) * max (eta J ^ 2) eps := by
          calc
            _ ≤ Q * (4 * max (eta J ^ 2) eps) := mul_le_mul_of_nonneg_left hkRate hQ0
            _ = _ := by ring
        _ ≤ B * max (eta J ^ 2) eps := mul_le_mul_of_nonneg_right hQle (hEps.trans (le_max_right _ _))
  by_cases hMin : max (eta J ^ 2) eps ≤ d ^ 2
  · rw [min_eq_left hMin]
    exact hLossScale
  · rw [min_eq_right (le_of_not_ge hMin)]
    exact hLossCap.trans (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg d]))
  /- @proof-region region.root.5556588f1a9a end -/

end Statlib.Imported

