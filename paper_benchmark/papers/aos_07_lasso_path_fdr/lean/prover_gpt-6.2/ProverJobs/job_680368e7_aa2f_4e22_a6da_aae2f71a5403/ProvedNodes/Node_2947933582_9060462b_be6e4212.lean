import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1929077745_c193304f_9fa0c521
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_2833335878_d17efaf6_b0cea8ea
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_4160962828_0b9b119c_674266ed
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_713255634_9242fb52_0fbd3e14
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_857842466_5d24d087_205515ea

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
theorem lasso_small_noise_anchor_comparison_9060462b : ∀ (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m)),
    let law := fun (s : ℝ≥0) (m : ℕ) => lassoWorkingLaw (n m) (p m) prior s
    let counts := fun (m : ℕ) (sample : LassoSample (n m) (p m)) (lam : ℝ) =>
      let fitted := lassoSupport ((fitPath m).fit sample.1 (lassoResponse sample) lam)
      let signal := lassoSupport sample.2.1
      (((fitted \ signal).card : ℝ) / (p m : ℝ),
        ((fitted ∩ signal).card : ℝ) / (p m : ℝ))
    let normal : Measure ℝ := gaussianReal 0 1
    let joint : Measure (ℝ × ℝ) := prior.prod normal
    let soft := Statlib.HighDim.MatrixAnalysis.soft
    let u := fun (t : ℝ) (bw : ℝ × ℝ) => bw.1 + t * bw.2
    let selection := fun (a t : ℝ) => joint.real {bw : ℝ × ℝ | a * t < |u t bw|}
    let rates := fun z : ℝ × ℝ =>
      (2 * (1 - eps) * lassoPhi (-z.1),
        joint.real {bw : ℝ × ℝ | bw.1 ≠ 0 ∧ z.1 * z.2 < |u z.2 bw|})
    let calibrated := fun (s : ℝ≥0) (ell : ℝ) (z : ℝ × ℝ) =>
      let a := z.1
      let t := z.2
      0 < a ∧ 0 < t ∧
        t ^ 2 = (s : ℝ) ^ 2 +
          (∫ bw : ℝ × ℝ, (soft (u t bw) (a * t) - bw.1) ^ 2 ∂joint) / delta ∧
        ell = a * t * (1 - selection a t / delta)
    ∀ (L H eta : ℝ), 0 < L → L ≤ H → 0 < eta →
      ∃ r : ℝ, 0 < r ∧ r ≤ L / 2 ∧
        ∀ (s : ℝ≥0) (ell : ℝ) (z : ℝ × ℝ),
          0 < s → (s : ℝ) < r → ell ∈ Set.Icc L H → calibrated s ell z →
          ∃ E : ∀ m : ℕ, Set (LassoSample (n m) (p m)),
            (∀ m : ℕ, MeasurableSet (E m)) ∧
            Tendsto (fun m : ℕ => (law 0 m).real (E m)) atTop (𝓝 (1 : ℝ)) ∧
            (∀ (m : ℕ) (sample : LassoSample (n m) (p m)), sample ∈ E m →
              ∀ lam : ℝ, lam ∈ Set.Icc (ell - r / 2) (ell + r / 2) →
                ‖counts m sample lam - rates z‖ ≤ eta) := by
  /- @proof-region region.target-node.session.da0227e3c46b9f8a begin -/
  classical
  intro delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior fitPath
  intro law counts normal joint soft u selection rates calibrated L H eta hL hLH hEta
  have hex (s : ℝ≥0) (ell : ℝ) (hs : 0 < s) (he : 0 < ell) :
      ∃ z, calibrated s ell z ∧ ∀ w, calibrated s ell w → w = z := by
    obtain ⟨a, t, ht, _, hu, _⟩ :=
      noisy_anchor_bands_c193304f delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos
        hn hp hRatio prior hPrior s hs fitPath ell he
    exact ⟨(a, t), ht, hu⟩
  let state (q : ℝ≥0 × ℝ) : ℝ × ℝ :=
    if h : 0 < q.1 ∧ 0 < q.2 then (hex q.1 q.2 h.1 h.2).choose else (0, 0)
  have hstate (s : ℝ≥0) (ell : ℝ) (hs : 0 < s) (he : 0 < ell) :
      calibrated s ell (state (s, ell)) ∧
        ∀ w, calibrated s ell w → w = state (s, ell) := by
    simpa only [state, dif_pos (And.intro hs he)] using (hex s ell hs he).choose_spec
  obtain ⟨hcompact, _, _⟩ :=
    state_compactness_5d24d087 delta eps hDelta hEpsPos hEpsLt prior hPrior state hstate
  obtain ⟨⟨aMin, A, tMin, tMax, kappa, haMin, haA, htMin, htMax, hkappa, hwindow⟩, _⟩ :=
    hcompact 1 L H (by norm_num) hL hLH
  have hbounds (s : ℝ≥0) (ell : ℝ) (z : ℝ × ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
      (he : ell ∈ Set.Icc L H) (hz : calibrated s ell z) :
      z.1 ≤ A ∧ tMin ≤ z.2 ∧ selection z.1 z.2 ≤ delta - kappa := by
    rw [(hstate s ell hs (hL.trans_le he.1)).2 z hz]
    have h := hwindow (s, ell) ⟨⟨hs, hs1⟩, he⟩
    exact ⟨h.1.1.2, h.1.2.1, h.2⟩
  let rho : ℝ := (max 0 (delta - kappa) + delta) / 2
  have hmax : max 0 (delta - kappa) < delta := max_lt hDelta (by linarith)
  have hrhoPos : 0 < rho := by
    dsimp [rho]
    linarith [le_max_left (0 : ℝ) (delta - kappa)]
  have hrhoLt : rho < delta := by dsimp [rho]; linarith
  have hgap : delta - kappa < rho := by
    dsimp [rho]
    linarith [le_max_right (0 : ℝ) (delta - kappa)]
  let K : ℝ := 2 + (Real.sqrt delta)⁻¹
  have hK : 1 + (Real.sqrt delta)⁻¹ < K := by dsimp [K]; linarith
  letI : IsProbabilityMeasure prior := hPrior.1
  letI (s : ℝ≥0) (m : ℕ) : IsProbabilityMeasure (law s m) := by
    dsimp [law, lassoWorkingLaw]
    infer_instance
  let X (m : ℕ) (sample : LassoSample (n m) (p m)) := sample.1
  have hX (m : ℕ) : Measurable (X m) := measurable_fst
  have hMapX (s : ℝ≥0) (m : ℕ) : (law s m).map (X m) =
      Measure.pi (fun _ : Fin (n m) =>
        Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹))) := by
    dsimp [law, lassoWorkingLaw, X]
    rw [Measure.map_fst_prod]
    simp
  obtain ⟨b0, hb0, hdesignMeas, hdesignZero⟩ :=
    gaussian_sparse_conditioning_d17efaf6 delta hDelta n p hnPos hpPos hn hp hRatio
      (law 0) X hX (hMapX 0) rho K hrhoPos hrhoLt hK
  let design (m : ℕ) := {A : LassoDesign (n m) (p m) |
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ≤ K ∧
      ∀ v : EuclideanSpace ℝ (Fin (p m)),
        ((lassoSupport (WithLp.ofLp v)).card : ℝ) ≤ rho * (p m : ℝ) →
          b0 * ‖v‖ ≤ ‖Matrix.toEuclideanLin A v‖}
  have hdesign (s : ℝ≥0) :
      Tendsto (fun m => (law s m).real (X m ⁻¹' design m)) atTop (𝓝 1) := by
    convert hdesignZero using 1
    funext m
    simp only [Measure.real_def]
    rw [← Measure.map_apply (hX m) (hdesignMeas m),
        ← Measure.map_apply (hX m) (hdesignMeas m), hMapX s, hMapX 0]
  obtain ⟨⟨G, hG, _⟩, hKKT, hEnergyZero, _⟩ :=
    model_kkt_tail_9242fb52 delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos
      hn hp hRatio prior hPrior 0 fitPath
  let generic (m : ℕ) := X m ⁻¹' G m
  have hGenericMeas (m : ℕ) : MeasurableSet (generic m) := (hG m).1.preimage (hX m)
  have hGenericFull (s : ℝ≥0) (m : ℕ) : (law s m).real (generic m) = 1 := by
    simp only [Measure.real_def]
    have hm : (law s m) (generic m) = 1 := by
      change (law s m) (X m ⁻¹' G m) = 1
      rw [← Measure.map_apply (hX m) (hG m).1, hMapX s, ← hMapX 0]
      exact (hG m).2.1
    rw [hm]
    norm_num
  let Z (m : ℕ) (x : LassoSample (n m) (p m)) : LassoSample (n m) (p m) :=
    (x.1, (x.2.1, 0))
  have hZ (m : ℕ) : Measurable (Z m) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd |>.prodMk measurable_const)
  have hZMap (s : ℝ≥0) (m : ℕ) : (law s m).map (Z m) = law 0 m := by
    have hc : Measure.map (fun _ : LassoVec (n m) => (0 : LassoVec (n m)))
        (Measure.pi (fun _ : Fin (n m) => gaussianReal 0 (s ^ 2))) =
          Measure.pi (fun _ : Fin (n m) => gaussianReal 0 ((0 : ℝ≥0) ^ 2)) := by
      rw [Measure.map_const]
      simp only [measure_univ, one_smul, zero_pow (by decide : 2 ≠ 0), gaussianReal_zero_var]
      symm
      apply Measure.pi_eq
      intro S hS
      rw [Measure.dirac_apply' _ (MeasurableSet.pi Set.countable_univ fun i _ => hS i)]
      by_cases h : ∀ i, (0 : ℝ) ∈ S i
      · have hm : (0 : LassoVec (n m)) ∈ Set.univ.pi S := fun i _ => h i
        rw [Set.indicator_of_mem hm]
        simp [fun i => Measure.dirac_apply_of_mem (h i)]
      · push_neg at h
        obtain ⟨i, hi⟩ := h
        have hm : (0 : LassoVec (n m)) ∉ Set.univ.pi S := fun hh => hi (hh i (Set.mem_univ i))
        rw [Set.indicator_of_notMem hm]
        have hz : Measure.dirac (0 : ℝ) (S i) = 0 := by
          rw [Measure.dirac_apply' _ (hS i), Set.indicator_of_notMem hi]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) hz).symm
    change Measure.map (Prod.map id (Prod.map id (fun _ : LassoVec (n m) => 0))) _ = _
    dsimp [law, lassoWorkingLaw]
    have hg : Measurable (Prod.map id (fun _ : LassoVec (n m) => (0 : LassoVec (n m))) :
        LassoVec (p m) × LassoVec (n m) → LassoVec (p m) × LassoVec (n m)) :=
      measurable_fst.prodMk measurable_const
    let DX : Measure (LassoDesign (n m) (p m)) := Measure.pi (fun _ : Fin (n m) =>
      Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
    let DB : Measure (LassoVec (p m)) := Measure.pi (fun _ : Fin (p m) => prior)
    let DW (v : ℝ≥0) : Measure (LassoVec (n m)) := Measure.pi (fun _ : Fin (n m) => gaussianReal 0 (v ^ 2))
    letI : IsProbabilityMeasure DX := by
      rw [show DX = (law 0 m).map (X m) from (hMapX 0 m).symm]
      exact Measure.isProbabilityMeasure_map (hX m).aemeasurable
    letI : IsProbabilityMeasure DB := by dsimp [DB]; infer_instance
    letI (v : ℝ≥0) : IsProbabilityMeasure (DW v) := by dsimp [DW]; infer_instance
    change Measure.map _ (DX.prod (DB.prod (DW s))) = DX.prod (DB.prod (DW 0))
    rw [← Measure.map_prod_map DX (DB.prod (DW s)) measurable_id hg, Measure.map_id]
    rw [← Measure.map_prod_map (f := id) (g := fun _ : LassoVec (n m) => (0 : LassoVec (n m)))
      _ _ measurable_id measurable_const, Measure.map_id, hc]
  have hZReal (s : ℝ≥0) (m : ℕ) (E : Set (LassoSample (n m) (p m)))
      (hE : MeasurableSet E) : (law s m).real (Z m ⁻¹' E) = (law 0 m).real E := by
    simp only [Measure.real_def, ← Measure.map_apply (hZ m) hE, hZMap]
  letI : IsProbabilityMeasure normal := by dsimp [normal]; infer_instance
  letI : NoAtoms normal := noAtoms_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hRates (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
      (rates (a, t)).1 + (rates (a, t)).2 = selection a t := by
    have hl (x : ℝ) : normal.real (Set.Iio x) = normal.real (Set.Iic x) := by
      have hset : Set.Iio x ∪ {x} = Set.Iic x := by
        ext y
        simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Iic]
        constructor
        · rintro (h | h) <;> linarith
        · intro h
          rcases lt_or_eq_of_le h with h | h
          · exact Or.inl h
          · exact Or.inr h
      have hd : Disjoint (Set.Iio x) ({x} : Set ℝ) := by
        rw [Set.disjoint_left]
        intro y hy hy'
        have he : y = x := by simpa using hy'
        exact (ne_of_lt hy) he
      calc
        normal.real (Set.Iio x) = normal.real (Set.Iio x) + normal.real {x} := by simp [Measure.real_def]
        _ = normal.real (Set.Iio x ∪ {x}) := (measureReal_union hd (measurableSet_singleton x)).symm
        _ = _ := by rw [hset]
    have hupp : normal.real (Set.Ioi a) = normal.real (Set.Iio (-a)) := by
      have hm : normal.map (fun x : ℝ => -x) = normal := by
        simpa [normal] using (gaussianReal_map_neg (μ := 0) (v := 1))
      have hset : (fun x : ℝ => -x) ⁻¹' Set.Iio (-a) = Set.Ioi a := by ext x; simp
      rw [← hset, Measure.real_def, ← Measure.map_apply measurable_neg measurableSet_Iio, hm]
      rfl
    have habs : normal.real {x : ℝ | a < |x|} = 2 * lassoPhi (-a) := by
      have hset : {x : ℝ | a < |x|} = Set.Ioi a ∪ Set.Iio (-a) := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by linarith)
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by linarith)
      rw [hset, measureReal_union _ measurableSet_Iio, hupp, hl, lassoPhi, cdf_eq_real]
      · change _ = 2 * normal.real _
        ring
      · rw [Set.disjoint_left]
        intro x hx hy
        exact (not_lt_of_ge (show -a ≤ a by linarith)) ((show a < x from hx).trans (show x < -a from hy))
    have hpzero : prior.real ({0} : Set ℝ) = 1 - eps := by
      have hh := measureReal_add_measureReal_compl (μ := prior) (measurableSet_singleton (0 : ℝ))
      have hpc : prior.real ({0} : Set ℝ)ᶜ = eps := by
        change (prior {b : ℝ | b ≠ 0}).toReal = eps
        rw [hPrior.2.2, ENNReal.toReal_ofReal hEpsPos.le]
      rw [measureReal_univ_eq_one, hpc] at hh
      linarith
    let D : Set (ℝ × ℝ) := {bw | bw.1 ≠ 0 ∧ a * t < |u t bw|}
    let F : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ {x : ℝ | a < |x|}
    have hmD : MeasurableSet D := by
      exact ((measurableSet_singleton (0 : ℝ)).preimage measurable_fst).compl.inter
        (measurableSet_lt measurable_const (measurable_fst.add (measurable_const.mul measurable_snd)).abs)
    have hDF : Disjoint F D := by
      rw [Set.disjoint_left]
      intro bw hf hd
      exact hd.1 hf.1
    have hpart : {bw : ℝ × ℝ | a * t < |u t bw|} = F ∪ D := by
      ext bw
      by_cases hb : bw.1 = 0
      · have hiff : a * t < |u t bw| ↔ a < |bw.2| := by
          dsimp [u]
          rw [hb, zero_add, abs_mul, abs_of_pos ht, mul_comm t |bw.2|]
          exact mul_lt_mul_iff_left₀ ht
        simp [F, D, hb, hiff]
      · simp [F, D, hb]
    have hF : joint.real F = (1 - eps) * (2 * lassoPhi (-a)) := by
      change (prior.prod normal).real (({0} : Set ℝ) ×ˢ {x : ℝ | a < |x|}) = _
      simp only [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
      change prior.real {0} * normal.real {x : ℝ | a < |x|} = _
      rw [hpzero, habs]
    change 2 * (1 - eps) * lassoPhi (-a) + joint.real D = joint.real _
    rw [hpart, measureReal_union hDF hmD, hF]
    ring
  let eNorm (d : ℕ) (v : LassoVec d) : ℝ := ‖(EuclideanSpace.equiv (Fin d) ℝ).symm v‖
  have hNormSq (d : ℕ) (v : LassoVec d) : eNorm d v ^ 2 = ∑ i, v i ^ 2 := by
    change ‖(EuclideanSpace.equiv (Fin d) ℝ).symm v‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hResponse (m : ℕ) : Continuous (lassoResponse : LassoSample (n m) (p m) → _) := by
    unfold lassoResponse
    fun_prop
  have hNorm (d : ℕ) : Continuous (eNorm d) := by
    change Continuous (fun v => ‖(EuclideanSpace.equiv (Fin d) ℝ).symm v‖)
    fun_prop
  have hZCont (m : ℕ) : Continuous (Z m) := by unfold Z; fun_prop
  have hMonoOne (s : ℝ≥0) (E F : ∀ m, Set (LassoSample (n m) (p m)))
      (hEF : ∀ᶠ m in atTop, E m ⊆ F m)
      (hE : Tendsto (fun m => (law s m).real (E m)) atTop (𝓝 1)) :
      Tendsto (fun m => (law s m).real (F m)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hE tendsto_const_nhds
      (hEF.mono fun _ h => measureReal_mono h) (Eventually.of_forall fun _ => measureReal_le_one)
  have hGood (s : ℝ≥0) (E : ∀ m, Set (LassoSample (n m) (p m)))
      (hm : ∀ m, MeasurableSet (E m))
      (hE : Tendsto (fun m => (law s m).real ((E m)ᶜ)) atTop (𝓝 0)) :
      Tendsto (fun m => (law s m).real (E m)) atTop (𝓝 1) := by
    have hh := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hE
    simpa only [measureReal_compl (hm _), measureReal_univ_eq_one, sub_sub_cancel, sub_zero] using hh
  have hInter (s : ℝ≥0) (E F : ∀ m, Set (LassoSample (n m) (p m)))
      (hmE : ∀ m, MeasurableSet (E m)) (hmF : ∀ m, MeasurableSet (F m))
      (hE : Tendsto (fun m => (law s m).real (E m)) atTop (𝓝 1))
      (hF : Tendsto (fun m => (law s m).real (F m)) atTop (𝓝 1)) :
      Tendsto (fun m => (law s m).real (E m ∩ F m)) atTop (𝓝 1) := by
    apply hGood s _ (fun m => (hmE m).inter (hmF m))
    have h' : Tendsto (fun m => (law s m).real (E m)ᶜ + (law s m).real (F m)ᶜ) atTop (𝓝 0) := by
      simp only [measureReal_compl (hmE _), measureReal_compl (hmF _), measureReal_univ_eq_one]
      convert ((tendsto_const_nhds (x := (1 : ℝ))).sub hE).add
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hF) using 1 <;> norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall fun m => ?_)
    rw [Set.compl_inter]
    exact measureReal_union_le _ _
  let moment : ℝ := ∫ b : ℝ, b ^ 2 ∂prior
  have hMoment : 0 ≤ moment := integral_nonneg fun b => sq_nonneg b
  let C : ℝ := Real.sqrt (moment + 1)
  let C1 : ℝ := Real.sqrt (moment + delta + 1)
  let D : ℝ := C + C1
  have hC : 0 < C := Real.sqrt_pos.2 (by linarith)
  have hC1 : 0 < C1 := Real.sqrt_pos.2 (by linarith)
  have hD : 0 < D := add_pos hC hC1
  have hRespTail (s : ℝ≥0) (c : ℝ) (hc : 0 ≤ c)
      (he : c ^ 2 = moment + delta * (s : ℝ) ^ 2 + 1) :
      Tendsto (fun m => (law s m).real {x : LassoSample (n m) (p m) |
        eNorm (n m) (lassoResponse x) ≤ c * Real.sqrt (p m : ℝ)}) atTop (𝓝 1) := by
    let F (m : ℕ) := {x : LassoSample (n m) (p m) |
        eNorm (n m) (lassoResponse x) ≤ c * Real.sqrt (p m : ℝ)}
    have hm (m : ℕ) : MeasurableSet (F m) :=
      measurableSet_le ((hNorm _).comp (hResponse m)).measurable measurable_const
    refine hGood s F hm ?_
    let Bad (m : ℕ) := {x : LassoSample (n m) (p m) |
      1 < |(∑ i, (lassoResponse x i) ^ 2) / (p m : ℝ) - (moment + delta * (s : ℝ) ^ 2)|}
    have ht : Tendsto (fun m => (law s m).real (Bad m)) atTop (𝓝 0) :=
      (model_kkt_tail_9242fb52 delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos
        hn hp hRatio prior hPrior s fitPath).2.2.1 1 (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall fun m => ?_)
    refine measureReal_mono ?_ (measure_lt_top (law s m) (Bad m)).ne
    intro x hx
    have hp' : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
    have hsqrt := Real.sq_sqrt hp'.le
    have hbad : c * Real.sqrt (p m : ℝ) < eNorm (n m) (lassoResponse x) := lt_of_not_ge hx
    have hsq : (c * Real.sqrt (p m : ℝ)) ^ 2 < eNorm (n m) (lassoResponse x) ^ 2 :=
      (sq_lt_sq₀ (mul_nonneg hc (Real.sqrt_nonneg _)) (norm_nonneg _)).mpr hbad
    rw [mul_pow, hsqrt, he, hNormSq] at hsq
    change 1 < |(∑ i, (lassoResponse x i) ^ 2) / (p m : ℝ) - (moment + delta * (s : ℝ) ^ 2)|
    apply lt_of_lt_of_le _ (le_abs_self _)
    have hh := (lt_div_iff₀ hp').2 hsq
    linarith
  let ZeroGood (m : ℕ) := {x : LassoSample (n m) (p m) |
    eNorm (n m) (lassoResponse (Z m x)) ≤ C * Real.sqrt (p m : ℝ)}
  have hZeroMeas (m : ℕ) : MeasurableSet (ZeroGood m) :=
    measurableSet_le (((hNorm _).comp (hResponse m)).comp (hZCont m)).measurable measurable_const
  have hZeroGood (s : ℝ≥0) : Tendsto (fun m => (law s m).real (ZeroGood m)) atTop (𝓝 1) := by
    convert hRespTail 0 C hC.le (by simp [C, Real.sq_sqrt (show 0 ≤ moment + 1 by linarith)]) using 1
    funext m
    exact hZReal s m _ (measurableSet_le ((hNorm _).comp (hResponse m)).measurable measurable_const)
  have hDiff (m : ℕ) (x : LassoSample (n m) (p m)) :
      lassoResponse x - lassoResponse (Z m x) = x.2.2 := by
    funext i
    simp [lassoResponse, Z]
  let NoiseGood (s : ℝ≥0) (m : ℕ) := {x : LassoSample (n m) (p m) |
    eNorm (n m) x.2.2 ≤ D * (s : ℝ) * Real.sqrt (p m : ℝ)}
  have hNoiseMeas (s : ℝ≥0) (m : ℕ) : MeasurableSet (NoiseGood s m) :=
    measurableSet_le ((hNorm _).measurable.comp (measurable_snd.comp measurable_snd)) measurable_const
  have hNoiseOne : Tendsto (fun m => (law 1 m).real (NoiseGood 1 m)) atTop (𝓝 1) := by
    let F (m : ℕ) := {x : LassoSample (n m) (p m) |
        eNorm (n m) (lassoResponse x) ≤ C1 * Real.sqrt (p m : ℝ)}
    refine hMonoOne 1 (fun m => F m ∩ ZeroGood m) _ (Eventually.of_forall fun m x hx => ?_) ?_
    · change eNorm (n m) x.2.2 ≤ _
      rw [← hDiff m x]
      have h := norm_sub_le ((EuclideanSpace.equiv (Fin (n m)) ℝ).symm (lassoResponse x))
        ((EuclideanSpace.equiv (Fin (n m)) ℝ).symm (lassoResponse (Z m x)))
      change ‖_ - _‖ ≤ eNorm (n m) (lassoResponse x) + eNorm (n m) (lassoResponse (Z m x)) at h
      rw [← map_sub] at h
      have hh := add_le_add (show _ ≤ C1 * Real.sqrt (p m : ℝ) from hx.1)
        (show _ ≤ C * Real.sqrt (p m : ℝ) from hx.2)
      change eNorm _ _ ≤ _ at h
      calc
        _ ≤ _ := h.trans hh
        _ = _ := by simp [D]; ring
    · exact hInter 1 F ZeroGood (fun m => measurableSet_le
        ((hNorm _).comp (hResponse m)).measurable measurable_const) hZeroMeas
        (hRespTail 1 C1 hC1.le (by
          simp [C1, Real.sq_sqrt (show 0 ≤ moment + delta + 1 by linarith)])) (hZeroGood 1)
  have hNoiseMarginal (s : ℝ≥0) (m : ℕ) :
      (law s m).map (fun x : LassoSample (n m) (p m) => x.2.2) =
        Measure.pi (fun _ : Fin (n m) => gaussianReal 0 (s ^ 2)) := by
    rw [show (fun x : LassoSample (n m) (p m) => x.2.2) = Prod.snd ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_snd measurable_snd]
    let DX : Measure (LassoDesign (n m) (p m)) := Measure.pi (fun _ : Fin (n m) =>
      Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
    let DB : Measure (LassoVec (p m)) := Measure.pi (fun _ : Fin (p m) => prior)
    let DW : Measure (LassoVec (n m)) := Measure.pi (fun _ : Fin (n m) => gaussianReal 0 (s ^ 2))
    letI : IsProbabilityMeasure DX := by
      rw [show DX = (law 0 m).map (X m) from (hMapX 0 m).symm]
      exact Measure.isProbabilityMeasure_map (hX m).aemeasurable
    letI : IsProbabilityMeasure DB := by dsimp [DB]; infer_instance
    change ((DX.prod (DB.prod DW)).map Prod.snd).map Prod.snd = DW
    rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hNoiseGood (s : ℝ≥0) (hs : 0 < s) : Tendsto (fun m => (law s m).real (NoiseGood s m)) atTop (𝓝 1) := by
    convert hNoiseOne using 1
    funext m
    let F (t : ℝ≥0) := {v : LassoVec (n m) |
      eNorm (n m) v ≤ D * (t : ℝ) * Real.sqrt (p m : ℝ)}
    have hmF (t : ℝ≥0) : MeasurableSet (F t) :=
      measurableSet_le (hNorm _).measurable measurable_const
    let scale (v : LassoVec (n m)) : LassoVec (n m) := (s : ℝ) • v
    have hmScale : Measurable scale := measurable_const.smul measurable_id
    have hmap : (Measure.pi (fun _ : Fin (n m) => gaussianReal 0 (1 : ℝ≥0))).map scale =
        Measure.pi (fun _ : Fin (n m) => gaussianReal 0 (s ^ 2)) := by
      have hcoord : (gaussianReal 0 1).map (fun x : ℝ => x * (s : ℝ)) = gaussianReal 0 (s ^ 2) := by
        rw [gaussianReal_map_mul_const]
        simp only [mul_zero, mul_one]
        congr 1
      letI : ∀ i : Fin (n m), SigmaFinite ((gaussianReal 0 1).map (fun x : ℝ => x * (s : ℝ))) :=
        fun _ => by rw [hcoord]; infer_instance
      have hh := Measure.pi_map_pi (μ := fun _ : Fin (n m) => gaussianReal 0 1)
        (f := fun _ x => x * (s : ℝ)) (fun _ => (measurable_id.mul measurable_const).aemeasurable)
      have hfun : (fun (v : LassoVec (n m)) i => v i * (s : ℝ)) = scale := by
        funext v i
        change v i * (s : ℝ) = (s : ℝ) * v i
        ring
      rw [hfun] at hh
      simpa only [hcoord] using hh
    have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
    have hpull : scale ⁻¹' F s = F 1 := by
      ext v
      change eNorm (n m) ((s : ℝ) • v) ≤ D * (s : ℝ) * Real.sqrt (p m : ℝ) ↔
        eNorm (n m) v ≤ D * ((1 : ℝ≥0) : ℝ) * Real.sqrt (p m : ℝ)
      dsimp [eNorm]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs']
      rw [show D * (s : ℝ) * Real.sqrt (p m : ℝ) = (s : ℝ) * (D * Real.sqrt (p m : ℝ)) by ring]
      simpa using (mul_le_mul_iff_right₀ hs' : (s : ℝ) * _ ≤ (s : ℝ) * _ ↔ _ ≤ _)
    have hcalc (t : ℝ≥0) : (law t m).real (NoiseGood t m) =
        (Measure.pi (fun _ : Fin (n m) => gaussianReal 0 (t ^ 2))).real (F t) := by
      change (law t m).real ((fun x : LassoSample (n m) (p m) => x.2.2) ⁻¹' F t) = _
      have hf : Measurable (fun x : LassoSample (n m) (p m) => x.2.2) :=
        measurable_snd.comp measurable_snd
      simp only [Measure.real_def, ← Measure.map_apply hf (hmF t), hNoiseMarginal]
    simp only [hcalc s, hcalc 1, one_pow]
    conv_lhs => rw [← hmap]
    simp only [Measure.real_def, Measure.map_apply hmScale (hmF s), hpull]
  let xi : ℝ := min (eta / 14) ((rho - (delta - kappa)) / 10)
  have hXi : 0 < xi := lt_min (by linarith) (by linarith)
  have hXiE : 7 * xi < eta := by
    have hh : xi ≤ eta / 14 := min_le_left _ _
    linarith
  have hXiGap : delta - kappa + 5 * xi ≤ rho := by
    have hh : xi ≤ (rho - (delta - kappa)) / 10 := min_le_right _ _
    linarith
  let q : ℝ := Real.sqrt (2 * Real.pi)
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hA : 0 < A := haMin.trans_le haA
  let a : ℝ := min (1 / 2) (xi * q / (2 * A))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have haBand : 2 * a * A / q ≤ xi := by
    have hh : a ≤ xi * q / (2 * A) := min_le_right _ _
    have hh' := (le_div_iff₀ (show 0 < 2 * A by positivity)).1 hh
    apply (div_le_iff₀ hq).2
    linarith
  let nu : ℝ := xi * (tMin * q) / 2
  have hNu : 0 < nu := by dsimp [nu]; positivity
  have hNuBand : 2 * nu / (tMin * q) = xi := by
    apply (div_eq_iff (ne_of_gt (mul_pos htMin hq))).2
    dsimp [nu]
    ring
  let M : ℝ := D + C / L
  have hM : 0 < M := by dsimp [M]; positivity
  have hKpos : 0 < K := by dsimp [K]; positivity
  let r : ℝ := min (min 1 (L / 2)) (min (a * L)
    (min ((a * L / 2) * Real.sqrt xi / (K * M)) ((b0 * nu) * Real.sqrt xi / M)))
  have hr : 0 < r := by dsimp [r]; repeat' apply lt_min <;> positivity
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hrL : r ≤ L / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hra : r ≤ a * L := (min_le_right _ _).trans (min_le_left _ _)
  have hrc : K * (M * r) ≤ (a * L / 2) * Real.sqrt xi := by
    have hh : r ≤ (a * L / 2) * Real.sqrt xi / (K * M) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh' := (le_div_iff₀ (mul_pos hKpos hM)).1 hh
    linarith
  have hrb : M * r ≤ (b0 * nu) * Real.sqrt xi := by
    have hh : r ≤ (b0 * nu) * Real.sqrt xi / M :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ hM).1 hh
    linarith
  refine ⟨r, hr, hrL, ?_⟩
  intro s ell z hs hsR hell hz
  have hs1 : s ≤ 1 := by exact_mod_cast (hsR.le.trans hr1)
  have hEll : 0 < ell := hL.trans_le hell.1
  obtain ⟨hza, hzt, hzsel⟩ := hbounds s ell z hs hs1 hell hz
  obtain ⟨alpha, tau, hcalib, _, hUniq, hFD, hTD, hBand, hSmall⟩ :=
    noisy_anchor_bands_c193304f delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos
      hn hp hRatio prior hPrior s hs fitPath ell hEll
  have hzEq : z = (alpha, tau) := hUniq z hz
  subst z
  have hsum : (rates (alpha, tau)).1 + (rates (alpha, tau)).2 ≤ delta - kappa :=
    (hRates alpha tau hcalib.1 hcalib.2.1).trans_le hzsel
  obtain ⟨hBandLim, hBandSize⟩ := hBand a ha ha1
  obtain ⟨hSmallLim, hSmallSize⟩ := hSmall nu hNu
  have hdBand : 2 * a * alpha / q ≤ xi :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hza (by positivity)) hq.le).trans haBand
  have hdSmall : 2 * nu / (tau * q) ≤ xi := by
    rw [← hNuBand]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos htMin hq)
      (mul_le_mul_of_nonneg_right hzt hq.le)
  let I := Set.Icc (ell - r / 2) (ell + r / 2)
  have hIpos (lam : ℝ) (hlam : lam ∈ I) : 0 < lam := by
    have hh := hlam.1
    linarith [hell.1]
  have hIabs (lam : ℝ) (hlam : lam ∈ I) : |lam - ell| ≤ r / 2 := by
    have h1 := hlam.1
    have h2 := hlam.2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  let Bfit (m : ℕ) (x : LassoSample (n m) (p m)) (l : ℝ) :=
    (fitPath m).fit x.1 (lassoResponse x) l
  have hBfit (m : ℕ) (J : Set ℝ) (hJ : ∀ l ∈ J, 0 < l) :
      Continuous (fun v : (generic m) × J => Bfit m v.1.1 v.2.1) := by
    let param (v : (generic m) × J) : LassoDesign (n m) (p m) × (LassoVec (n m) × ℝ) :=
      (v.1.1.1, (lassoResponse v.1.1, v.2.1))
    have hparam : Continuous param := by
      unfold param
      fun_prop
    exact (hG m).2.2.2.comp_continuous hparam (fun v => ⟨v.1.2, hJ _ v.2.2⟩)
  have hBell (m : ℕ) : Continuous (fun x : generic m => Bfit m x.1 ell) := by
    let f (x : generic m) : (generic m) × ({ell} : Set ℝ) := (x, ⟨ell, by simp⟩)
    have hf : Continuous f := continuous_id.prodMk continuous_const
    exact (hBfit m {ell} (by intro l hl; simpa using (show l = ell from hl) ▸ hEll)).comp hf
  let S (m : ℕ) (x : LassoSample (n m) (p m)) := lassoSupport (Bfit m x ell)
  let T (m : ℕ) (x : LassoSample (n m) (p m)) := lassoSupport x.2.1
  let Near (m : ℕ) (x : LassoSample (n m) (p m)) := Finset.univ.filter (fun j : Fin (p m) =>
    1 - a ≤ |(x.1.transpose.mulVec (lassoResponse x - x.1.mulVec (Bfit m x ell))) j / ell|)
  let Small (m : ℕ) (x : LassoSample (n m) (p m)) := Finset.univ.filter (fun j : Fin (p m) =>
    0 < |Bfit m x ell j| ∧ |Bfit m x ell j| < nu)
  have hmemSupport {d : ℕ} (v : LassoVec d) (i : Fin d) : i ∈ lassoSupport v ↔ v i ≠ 0 := by
    simp [lassoSupport]
  have hFilterMeas {Y : Type} [MeasurableSpace Y] {d : ℕ}
      (f : Y → Finset (Fin d)) (hm : ∀ j, MeasurableSet {x | j ∈ f x})
      (U : Finset (Fin d)) : MeasurableSet {x | f x = U} := by
    have heq : {x | f x = U} = ⋂ j : Fin d, {x | j ∈ f x ↔ j ∈ U} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      exact ⟨fun h j => by rw [h], fun h => Finset.ext h⟩
    rw [heq]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j ∈ U
    · simpa [hj] using hm j
    · have he : {x | j ∈ f x ↔ j ∈ U} = {x | j ∈ f x}ᶜ := by
        ext x
        simp [hj]
      rw [he]
      exact (hm j).compl
  have hPred {Y F : Type} [MeasurableSpace Y] [Countable F] (f : Y → F)
      (hm : ∀ k, MeasurableSet {x | f x = k}) (P : F → Prop) :
      MeasurableSet {x | P (f x)} := by
    have heq : {x | P (f x)} = ⋃ k : {k : F // P k}, {x | f x = k.1} := by
      ext x
      constructor
      · intro hx
        exact Set.mem_iUnion.2 ⟨⟨f x, hx⟩, rfl⟩
      · intro hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
        change f x = k.1 at hk
        change P (f x)
        rw [hk]
        exact k.2
    rw [heq]
    exact MeasurableSet.iUnion fun k => hm k.1
  have hSigFiber (m : ℕ) (U : Finset (Fin (p m))) : MeasurableSet {x | T m x = U} := by
    apply hFilterMeas
    intro j
    simp only [T, hmemSupport]
    exact (measurableSet_eq_fun ((measurable_pi_apply j).comp
      (measurable_fst.comp measurable_snd)) measurable_const).compl
  have hAnchorFiber (m : ℕ) (U : Finset (Fin (p m))) :
      MeasurableSet {x : generic m | S m x.1 = U} := by
    apply hFilterMeas
    intro j
    simp only [S, hmemSupport]
    exact (measurableSet_eq_fun ((measurable_pi_apply j).comp (hBell m).measurable)
      measurable_const).compl
  have hNearFiber (m : ℕ) (U : Finset (Fin (p m))) :
      MeasurableSet {x : generic m | Near m x.1 = U} := by
    apply hFilterMeas
    intro j
    simp only [Near, Finset.mem_filter, Finset.mem_univ, true_and]
    have hh : Continuous (fun x : generic m =>
        (x.1.1.transpose.mulVec (lassoResponse x.1 - x.1.1.mulVec (Bfit m x.1 ell))) j) := by
      have hb (i : Fin (p m)) : Continuous (fun x : generic m => Bfit m x.1 ell i) :=
        (continuous_apply i).comp (hBell m)
      have hy (i : Fin (n m)) : Continuous (fun x : generic m => lassoResponse x.1 i) :=
        (continuous_apply i).comp ((hResponse m).comp continuous_subtype_val)
      have hsum {ι : Type} (F : ι → generic m → ℝ) (A : Finset ι)
          (hf : ∀ i, Continuous (F i)) : Continuous (fun x => ∑ i ∈ A, F i x) := by
        classical
        induction A using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous (fun _ : generic m => (0 : ℝ)))
        | insert i A hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih
      have hXc (i : Fin (n m)) (k : Fin (p m)) : Continuous (fun x : generic m => x.1.1 i k) :=
        (continuous_apply k).comp ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.sub_apply]
      exact hsum _ _ fun i => (hXc i j).mul ((hy i).sub (hsum _ _ fun k => (hXc i k).mul (hb k)))
    exact measurableSet_le measurable_const (hh.measurable.div_const ell).abs
  have hSmallFiber (m : ℕ) (U : Finset (Fin (p m))) :
      MeasurableSet {x : generic m | Small m x.1 = U} := by
    apply hFilterMeas
    intro j
    simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and]
    have hh := ((measurable_pi_apply j).comp (hBell m).measurable).abs
    exact (measurableSet_lt measurable_const hh).inter (measurableSet_lt hh measurable_const)
  have hPairFiber {Y F Q : Type} [MeasurableSpace Y] (f : Y → F) (g : Y → Q)
      (hf : ∀ U, MeasurableSet {y | f y = U}) (hg : ∀ V, MeasurableSet {y | g y = V})
      (UV : F × Q) : MeasurableSet {y | (f y, g y) = UV} := by
    rcases UV with ⟨U, V⟩
    simpa only [Prod.mk.injEq] using (hf U).inter (hg V)
  let frac (m : ℕ) (U : Finset (Fin (p m))) : ℝ := (U.card : ℝ) / (p m : ℝ)
  have hRestrict (m : ℕ) (P : LassoSample (n m) (p m) → Prop)
      (hm : MeasurableSet {x : generic m | P x.1}) :
      MeasurableSet {x | x ∈ generic m ∧ P x} := by
    have he : Subtype.val '' {x : generic m | P x.1} = {x | x ∈ generic m ∧ P x} := by
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, hp, rfl⟩
        exact ⟨hy, hp⟩
      · rintro ⟨hx, hp⟩
        exact ⟨⟨x, hx⟩, hp, rfl⟩
    rw [← he]
    exact (hGenericMeas m).subtype_image hm
  have hAnchorGood (f : ∀ m, LassoSample (n m) (p m) → Finset (Fin (p m))) (v : ℝ)
      (hm : ∀ m U, MeasurableSet {x : generic m | f m x.1 = U})
      (ht : Tendsto (fun m => (law s m).real {x | xi < |frac m (f m x) - v|}) atTop (𝓝 0)) :
      (∀ m, MeasurableSet {x | x ∈ generic m ∧ |frac m (f m x) - v| ≤ xi}) ∧
      Tendsto (fun m => (law s m).real {x | x ∈ generic m ∧ |frac m (f m x) - v| ≤ xi}) atTop (𝓝 1) := by
    let F (m : ℕ) := {x | x ∈ generic m ∧ |frac m (f m x) - v| ≤ xi}
    have hmF (m : ℕ) : MeasurableSet (F m) := hRestrict m _
      (hPred (fun x : generic m => f m x.1) (hm m) (fun U => |frac m U - v| ≤ xi))
    refine ⟨hmF, hGood s F hmF ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall fun m => ?_)
    let Bad := {x : LassoSample (n m) (p m) | xi < |frac m (f m x) - v|}
    have hsub : (F m)ᶜ ⊆ (generic m)ᶜ ∪ Bad := by
      intro x hx
      change ¬ (x ∈ generic m ∧ |frac m (f m x) - v| ≤ xi) at hx
      by_cases hg : x ∈ generic m
      · exact Or.inr (lt_of_not_ge fun hh => hx ⟨hg, hh⟩)
      · exact Or.inl hg
    calc
      _ ≤ (law s m).real ((generic m)ᶜ ∪ Bad) := measureReal_mono hsub
      _ ≤ (law s m).real (generic m)ᶜ + (law s m).real Bad := measureReal_union_le _ _
      _ = _ := by
        rw [measureReal_compl (hGenericMeas m), measureReal_univ_eq_one, hGenericFull, sub_self, zero_add]
  have hSTFiber (m : ℕ) (U : Finset (Fin (p m)) × Finset (Fin (p m))) :
      MeasurableSet {x : generic m | (S m x.1, T m x.1) = U} :=
    hPairFiber _ _ (hAnchorFiber m) (fun V => (hSigFiber m V).preimage continuous_subtype_val.measurable) U
  have hNSFiber (m : ℕ) (U : Finset (Fin (p m)) × Finset (Fin (p m))) :
      MeasurableSet {x : generic m | (Near m x.1, S m x.1) = U} :=
    hPairFiber _ _ (hNearFiber m) (hAnchorFiber m) U
  let fD (m : ℕ) (x : LassoSample (n m) (p m)) := S m x \ T m x
  let tD (m : ℕ) (x : LassoSample (n m) (p m)) := S m x ∩ T m x
  let band (m : ℕ) (x : LassoSample (n m) (p m)) := Near m x \ S m x
  let vBand := joint.real {bw | (1 - a) * (alpha * tau) ≤ |u tau bw| ∧ |u tau bw| < alpha * tau}
  let vSmall := joint.real {bw | alpha * tau < |u tau bw| ∧ |u tau bw| < alpha * tau + nu}
  let eFD (m : ℕ) := {x | x ∈ generic m ∧ |frac m (fD m x) - (rates (alpha, tau)).1| ≤ xi}
  let eTD (m : ℕ) := {x | x ∈ generic m ∧ |frac m (tD m x) - (rates (alpha, tau)).2| ≤ xi}
  let eBand (m : ℕ) := {x | x ∈ generic m ∧ |frac m (band m x) - vBand| ≤ xi}
  let eSmall (m : ℕ) := {x | x ∈ generic m ∧ |frac m (Small m x) - vSmall| ≤ xi}
  have hgFD : (∀ m, MeasurableSet (eFD m)) ∧ Tendsto (fun m => (law s m).real (eFD m)) atTop (𝓝 1) :=
    hAnchorGood fD _ (fun m U => hPred _ (hSTFiber m) (fun V => V.1 \ V.2 = U)) (hFD xi hXi)
  have hgTD : (∀ m, MeasurableSet (eTD m)) ∧ Tendsto (fun m => (law s m).real (eTD m)) atTop (𝓝 1) :=
    hAnchorGood tD _ (fun m U => hPred _ (hSTFiber m) (fun V => V.1 ∩ V.2 = U)) (hTD xi hXi)
  have hgBand : (∀ m, MeasurableSet (eBand m)) ∧ Tendsto (fun m => (law s m).real (eBand m)) atTop (𝓝 1) :=
    hAnchorGood band vBand (fun m U => hPred _ (hNSFiber m) (fun V => V.1 \ V.2 = U)) (hBandLim xi hXi)
  have hgSmall : (∀ m, MeasurableSet (eSmall m)) ∧ Tendsto (fun m => (law s m).real (eSmall m)) atTop (𝓝 1) :=
    hAnchorGood Small vSmall hSmallFiber (hSmallLim xi hXi)
  let E (m : ℕ) := {x : LassoSample (n m) (p m) | x ∈ generic m ∧
    ∀ l ∈ I, ‖counts m x l - rates (alpha, tau)‖ ≤ eta}
  have hmE (m : ℕ) : MeasurableSet (E m) := by
    letI : CompactSpace I := isCompact_iff_compactSpace.mp CompactIccSpace.isCompact_Icc
    let Occ (U : Finset (Fin (p m))) : Set (generic m) :=
      {x | ∃ l : I, lassoSupport (Bfit m x.1 l.1) = U}
    have hmOcc (U : Finset (Fin (p m))) : MeasurableSet (Occ U) := by
      let R (k : ℕ) : Set ((generic m) × I) :=
        ⋂ j : Fin (p m), if j ∈ U then
          {v | 1 / ((k : ℝ) + 1) ≤ |Bfit m v.1.1 v.2.1 j|}
        else {v | Bfit m v.1.1 v.2.1 j = 0}
      have hclosed (k : ℕ) : IsClosed (R k) := by
        apply isClosed_iInter
        intro j
        have hc := (continuous_apply j).comp (hBfit m I hIpos)
        by_cases hj : j ∈ U
        · simpa only [hj, if_true] using (isClosed_le continuous_const hc.abs :
            IsClosed {v : (generic m) × I | 1 / ((k : ℝ) + 1) ≤ |Bfit m v.1.1 v.2.1 j|})
        · simpa only [hj, if_false] using (isClosed_eq hc continuous_const :
            IsClosed {v : (generic m) × I | Bfit m v.1.1 v.2.1 j = 0})
      have hR : Occ U = ⋃ k : ℕ, Prod.fst '' R k := by
        ext x
        constructor
        · rintro ⟨l, hl⟩
          have hj (j : Fin (p m)) (hjU : j ∈ U) : 0 < |Bfit m x.1 l.1 j| := by
            apply abs_pos.mpr
            apply (hmemSupport _ j).1
            rw [hl]
            exact hjU
          let k (j : Fin (p m)) : ℕ := if h : j ∈ U then (exists_nat_one_div_lt (hj j h)).choose else 0
          let K' := ∑ j : Fin (p m), k j
          apply Set.mem_iUnion.2
          refine ⟨K', (x, l), Set.mem_iInter.2 (fun j => ?_), rfl⟩
          by_cases hjU : j ∈ U
          · simp only [hjU, if_true, Set.mem_setOf_eq]
            have hk : 1 / ((k j : ℝ) + 1) < |Bfit m x.1 l.1 j| := by
              simpa only [k, dif_pos hjU] using (exists_nat_one_div_lt (hj j hjU)).choose_spec
            have hle : (k j : ℝ) ≤ (K' : ℝ) := by
              exact_mod_cast (Finset.single_le_sum (fun i _ => Nat.zero_le (k i)) (Finset.mem_univ j))
            exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)).trans hk.le
          · simp only [hjU, if_false, Set.mem_setOf_eq]
            by_contra hh
            exact hjU (hl ▸ (hmemSupport _ j).2 hh)
        · intro hx
          obtain ⟨k, ⟨v, l⟩, hv, he⟩ := Set.mem_iUnion.1 hx
          change v = x at he
          subst v
          refine ⟨l, Finset.ext fun j => ?_⟩
          have hj := Set.mem_iInter.1 hv j
          rw [hmemSupport]
          by_cases h : j ∈ U
          · simp only [h, iff_true]
            simp only [h, if_true, Set.mem_setOf_eq] at hj
            exact abs_pos.mp (lt_of_lt_of_le (by positivity) hj)
          · simp only [h, iff_false, not_not]
            simpa only [h, if_false, Set.mem_setOf_eq] using hj
      rw [hR]
      exact MeasurableSet.iUnion fun k => (isClosedMap_fst_of_compactSpace _ (hclosed k)).measurableSet
    let DC (U V : Finset (Fin (p m))) : ℝ × ℝ := (frac m (U \ V), frac m (U ∩ V))
    let Fail := ⋃ UV : {UV : Finset (Fin (p m)) × Finset (Fin (p m)) //
        eta < ‖DC UV.1 UV.2 - rates (alpha, tau)‖},
      Occ UV.1.1 ∩ {x : generic m | T m x.1 = UV.1.2}
    have hmFail : MeasurableSet Fail := MeasurableSet.iUnion fun UV =>
      (hmOcc UV.1.1).inter ((hSigFiber m UV.1.2).preimage continuous_subtype_val.measurable)
    apply hRestrict
    have he : {x : generic m | ∀ l ∈ I, ‖counts m x.1 l - rates (alpha, tau)‖ ≤ eta} = Failᶜ := by
      ext x
      change (∀ l ∈ I, ‖counts m x.1 l - rates (alpha, tau)‖ ≤ eta) ↔ x ∉ Fail
      constructor
      · intro hh hx
        obtain ⟨⟨⟨U, V⟩, hbad⟩, ⟨l, hl⟩, hv⟩ := Set.mem_iUnion.1 hx
        change T m x.1 = V at hv
        have hval : counts m x.1 l.1 = DC U V := by
          change DC (lassoSupport (Bfit m x.1 l.1)) (T m x.1) = _
          rw [hl, hv]
        exact (not_lt_of_ge (hh l.1 l.2)) (hval.symm ▸ hbad)
      · intro hx l hl
        apply le_of_not_gt
        intro hbad
        apply hx
        let U := lassoSupport (Bfit m x.1 l)
        exact Set.mem_iUnion.2 ⟨⟨(U, T m x.1), hbad⟩, ⟨⟨l, hl⟩, rfl⟩, rfl⟩
    rw [he]
    exact hmFail.compl
  let F (m : ℕ) := (((eFD m ∩ eTD m) ∩ (eBand m ∩ eSmall m)) ∩
    ((X m ⁻¹' design m) ∩ (ZeroGood m ∩ NoiseGood s m)))
  have hf12 := hInter s eFD eTD hgFD.1 hgTD.1 hgFD.2 hgTD.2
  have hf34 := hInter s eBand eSmall hgBand.1 hgSmall.1 hgBand.2 hgSmall.2
  have hf1234 := hInter s (fun m => eFD m ∩ eTD m) (fun m => eBand m ∩ eSmall m)
    (fun m => (hgFD.1 m).inter (hgTD.1 m)) (fun m => (hgBand.1 m).inter (hgSmall.1 m)) hf12 hf34
  have hdesMeas (m : ℕ) : MeasurableSet (X m ⁻¹' design m) := (hdesignMeas m).preimage (hX m)
  have hf67 := hInter s ZeroGood (NoiseGood s) hZeroMeas (hNoiseMeas s) (hZeroGood s) (hNoiseGood s hs)
  have hf567 := hInter s (fun m => X m ⁻¹' design m) (fun m => ZeroGood m ∩ NoiseGood s m)
    hdesMeas (fun m => (hZeroMeas m).inter (hNoiseMeas s m)) (hdesign s) hf67
  have hF : Tendsto (fun m => (law s m).real (F m)) atTop (𝓝 1) :=
    hInter s (fun m => (eFD m ∩ eTD m) ∩ (eBand m ∩ eSmall m))
      (fun m => (X m ⁻¹' design m) ∩ (ZeroGood m ∩ NoiseGood s m))
      (fun m => ((hgFD.1 m).inter (hgTD.1 m)).inter ((hgBand.1 m).inter (hgSmall.1 m)))
      (fun m => (hdesMeas m).inter ((hZeroMeas m).inter (hNoiseMeas s m))) hf1234 hf567
  have hsubF (m : ℕ) : F m ⊆ Z m ⁻¹' E m := by
    intro x hx
    have hfd : |frac m (fD m x) - (rates (alpha, tau)).1| ≤ xi := hx.1.1.1.2
    have htd : |frac m (tD m x) - (rates (alpha, tau)).2| ≤ xi := hx.1.1.2.2
    have hbd : frac m (band m x) ≤ 2 * xi := by
      have h := (abs_le.mp hx.1.2.1.2).2
      have h' : vBand ≤ xi := hBandSize.trans hdBand
      linarith
    have hsm : frac m (Small m x) ≤ 2 * xi := by
      have h := (abs_le.mp hx.1.2.2.2).2
      have h' : vSmall ≤ xi := hSmallSize.trans hdSmall
      linarith
    have hdes : x.1 ∈ design m := hx.2.1
    have hy' : eNorm (n m) (lassoResponse (Z m x)) ≤ C * Real.sqrt (p m : ℝ) := hx.2.2.1
    have hw : eNorm (n m) x.2.2 ≤ D * (s : ℝ) * Real.sqrt (p m : ℝ) := hx.2.2.2
    have hcap : frac m (S m x) + 3 * xi ≤ rho := by
      have hc : frac m (fD m x) + frac m (tD m x) = frac m (S m x) := by
        dsimp [frac, fD, tD]
        rw [← add_div, ← Nat.cast_add, Finset.card_sdiff_add_card_inter]
      linarith [(abs_le.mp hfd).2, (abs_le.mp htd).2]
    have hAnchor : ‖counts m x ell - rates (alpha, tau)‖ ≤ xi := by
      rw [Prod.norm_def]
      apply max_le
      · simpa only [counts, frac, fD, S, T, Bfit, Prod.fst_sub, Real.norm_eq_abs] using hfd
      · simpa only [counts, frac, tD, S, T, Bfit, Prod.snd_sub, Real.norm_eq_abs] using htd
    change Z m x ∈ E m
    refine ⟨hx.1.1.1.1, fun lam hlam => ?_⟩
    let B : ℝ := M * r * Real.sqrt (p m : ℝ)
    have hp' : 0 ≤ (p m : ℝ) := by positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hP : |lam - ell| ≤ a * ell / 2 := by
      have h1 := hIabs lam hlam
      have h2 := mul_le_mul_of_nonneg_left hell.1 ha.le
      linarith
    have hPerturb : eNorm (n m) (lassoResponse x - lassoResponse (Z m x)) +
        2 * |lam - ell| * eNorm (n m) (lassoResponse (Z m x)) / ell ≤ B := by
      rw [hDiff]
      have hNoise : eNorm (n m) x.2.2 ≤ D * r * Real.sqrt (p m : ℝ) :=
        hw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsR.le hD.le) (Real.sqrt_nonneg _))
      have hCoeff : 2 * |lam - ell| ≤ r := by linarith [hIabs lam hlam]
      have hCterm : 2 * |lam - ell| * eNorm (n m) (lassoResponse (Z m x)) / ell ≤
          r * (C * Real.sqrt (p m : ℝ)) / L := by
        apply (div_le_iff₀ hEll).2
        calc
          _ ≤ r * (C * Real.sqrt (p m : ℝ)) :=
            mul_le_mul hCoeff hy' (norm_nonneg _) hr.le
          _ = (r * (C * Real.sqrt (p m : ℝ)) / L) * L := by field_simp
          _ ≤ (r * (C * Real.sqrt (p m : ℝ)) / L) * ell :=
            mul_le_mul_of_nonneg_left hell.1 (by positivity)
      calc
        _ ≤ D * r * Real.sqrt (p m : ℝ) + r * (C * Real.sqrt (p m : ℝ)) / L := add_le_add hNoise hCterm
        _ = B := by dsimp [B, M]; ring
    have hCorr : (K * B) ^ 2 ≤ (a * ell / 2) ^ 2 * xi * (p m : ℝ) := by
      have hh : K * B ≤ (a * ell / 2 * Real.sqrt xi) * Real.sqrt (p m : ℝ) := by
        have h := mul_le_mul_of_nonneg_right
          (hrc.trans (mul_le_mul_of_nonneg_right (show a * L / 2 ≤ a * ell / 2 by
            have h := mul_le_mul_of_nonneg_left hell.1 ha.le
            linarith) (Real.sqrt_nonneg xi))) (Real.sqrt_nonneg (p m : ℝ))
        convert h using 1 <;> dsimp [B] <;> ring
      have hsquare := (sq_le_sq₀ (mul_nonneg hKpos.le hB) (by positivity)).2 hh
      simpa only [mul_pow, Real.sq_sqrt hXi.le, Real.sq_sqrt hp'] using hsquare
    have hCoef : B ^ 2 ≤ (b0 * nu) ^ 2 * xi * (p m : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hrb (Real.sqrt_nonneg (p m : ℝ))
      change B ≤ (b0 * nu * Real.sqrt xi) * Real.sqrt (p m : ℝ) at hh
      have hsquare := (sq_le_sq₀ hB (by positivity)).2 hh
      simpa only [mul_pow, Real.sq_sqrt hXi.le, Real.sq_sqrt hp'] using hsquare
    have hOp : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin x.1)‖ ≤ K := hdes.1
    have hSparse (v : LassoVec (p m)) (hv : ((lassoSupport v).card : ℝ) ≤ rho * (p m : ℝ)) :
        b0 * eNorm (p m) v ≤ eNorm (n m) (x.1.mulVec v) := by
      have hh := hdes.2 ((EuclideanSpace.equiv (Fin (p m)) ℝ).symm v) hv
      simpa only [Matrix.toEuclideanLin_apply] using hh
    have hcompare : ‖counts m (Z m x) lam - counts m x ell‖ ≤ 6 * xi := by
      exact (open scoped Matrix.Norms.L2Operator in lasso_deterministic_support_stability_0b9b119c) (n m) (p m) (hpPos m) x.1 (fitPath m)
        (hKKT m x.1) (lassoResponse x) (lassoResponse (Z m x)) ell lam hEll (hIpos lam hlam)
        a nu xi b0 K B rho ha ha1 hNu hXi hb0 hKpos.le hB hP hPerturb
        (by rw [Matrix.l2_opNorm_def]; exact hOp) hSparse hcap hbd hsm hCorr hCoef (T m x)
    calc
      ‖counts m (Z m x) lam - rates (alpha, tau)‖ =
          ‖(counts m (Z m x) lam - counts m x ell) + (counts m x ell - rates (alpha, tau))‖ := by
            rw [sub_add_sub_cancel]
      _ ≤ ‖counts m (Z m x) lam - counts m x ell‖ + ‖counts m x ell - rates (alpha, tau)‖ := norm_add_le _ _
      _ ≤ eta := by linarith
  refine ⟨E, hmE, ?_, fun m x hx l hl => hx.2 l hl⟩
  have ht := hMonoOne s F (fun m => Z m ⁻¹' E m) (Eventually.of_forall hsubF) hF
  simpa only [hZReal s _ _ (hmE _)] using ht
  /- @proof-region region.target-node.session.da0227e3c46b9f8a end -/

end

end Statlib.Imported

