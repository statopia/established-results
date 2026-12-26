import Lean
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Vocabulary
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Base
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ProvedNodes.Node_2729479922_4afeb4b3_829ed5a1
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ProvedNodes.Node_9156368_a09698f0_577e2685
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ExternalNodes.Node_103826e30030eda123b2


import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ExternalNodes.Node_f9016d0889b0c03e9436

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
theorem noise_gap_trace_09174eb2 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (eps : (n : ℕ) → SkewSpikeNoiseIndexAt n → Ω → ℝ)
    (hMeasurable : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n), Measurable (eps n p))
    (hIndependent : ∀ n : ℕ, iIndepFun (eps n) μ)
    (hIdentical : ∀ (n m : ℕ) (p : SkewSpikeNoiseIndexAt n)
      (q : SkewSpikeNoiseIndexAt m), IdentDistrib (eps n p) (eps m q) μ μ)
    (hMean : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n), (∫ ω, eps n p ω ∂μ) = 0)
    (hVariance : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n), variance (eps n p) μ = 1)
    (hMoments : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n) (k : ℕ),
      Integrable (fun ω : Ω => |eps n p ω| ^ k) μ)
    (x : ℂ) (hx : x ∉ Complex.ofReal '' Set.Icc (-2 : ℝ) 2),
    let W (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
      fun a b => Complex.I * (skewSpikeNoiseAt n (eps n) ω a b : ℂ) /
        (Real.sqrt (n : ℝ) : ℂ)
    let aStd (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))
    let WStd (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ := (aStd n : ℂ) • W n ω
    let sc : Measure ℝ := volume.withDensity (fun t : ℝ =>
      ENNReal.ofReal (if t ∈ Set.Icc (-2 : ℝ) 2 then
        (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ (2 : ℕ)) else 0))
    let mSc (z : ℂ) : ℂ := ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂sc
    let d : ℝ := Metric.infDist x (Complex.ofReal '' Set.Icc (-2 : ℝ) 2)
    let shifted (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ := W n ω - x • 1
    let G (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ := (shifted n ω)⁻¹
    let m (n : ℕ) (ω : Ω) : ℂ := (n : ℂ)⁻¹ * (G n ω).trace
    ∀ᵐ ω : Ω ∂μ,
      (∀ᶠ n : ℕ in atTop,
        2 ≤ n ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W n ω)‖ ≤ 3 ∧
        (∀ z : ℂ, z ∈ spectrum ℂ (W n ω) → d / 2 ≤ ‖z - x‖) ∧
        (∀ z : ℂ, z ∈ spectrum ℂ (WStd n ω) → d / 2 ≤ ‖z - x‖)) ∧
      Tendsto (fun n : ℕ => m n ω) atTop (𝓝 (mSc x)) := by
  /- @proof-region region.target-node.session.d43d4a2fcdaac213 begin -/
  intro Ω _ μ _ eps hMeasurable hIndependent hIdentical hMean hVariance hMoments x hx
  dsimp only
  let X (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
    fun a b => Complex.I * (skewSpikeNoiseAt n (eps n) ω a b : ℂ)
  have hskew (n : ℕ) (ω : Ω) (i j : Fin n) :
      skewSpikeNoiseAt n (eps n) ω j i = -skewSpikeNoiseAt n (eps n) ω i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [skewSpikeNoiseAt, hij, not_lt_of_gt hij]
    · simp [skewSpikeNoiseAt]
    · simp [skewSpikeNoiseAt, hji, not_lt_of_gt hji]
  have hX (n : ℕ) (ω : Ω) : (X n ω).IsHermitian := by
    change (X n ω).conjTranspose = X n ω
    ext i j
    change star (Complex.I * (skewSpikeNoiseAt n (eps n) ω j i : ℂ)) =
      Complex.I * (skewSpikeNoiseAt n (eps n) ω i j : ℂ)
    rw [hskew]
    simp
  have hXmeas (n : ℕ) (i j : Fin n) : Measurable (fun ω => X n ω i j) := by
    have hm : Measurable (fun ω => skewSpikeNoiseAt n (eps n) ω i j) := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simpa [skewSpikeNoiseAt, hij] using hMeasurable n ⟨(i,j), hij⟩
      · simp [skewSpikeNoiseAt]
      · simpa [skewSpikeNoiseAt, hji, not_lt_of_gt hji] using
          (hMeasurable n ⟨(j,i), hji⟩).neg
    exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm)
  let W (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
    fun i j => X n ω i j / (Real.sqrt (n : ℝ) : ℂ)
  have htail (η : ℝ) (hη : 0 < η) :
      ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W n ω)‖ ≤ 2 + η := by
    have hs := sizewise_skew_noise_norm_summable_a09698f0 μ eps hMeasurable hIndependent
      hIdentical hMean hVariance hMoments η hη
    have he := ae_eventually_notMem hs.ne
    filter_upwards [he] with ω hω
    have hp : ∀ᶠ n : ℕ in atTop, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W (n + 2) ω)‖ ≤ 2 + η := by
      filter_upwards [hω] with n hn
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact le_of_not_gt hn
    obtain ⟨N, hN⟩ := eventually_atTop.1 hp
    refine eventually_atTop.2 ⟨N + 2, fun n hn => ?_⟩
    have h := hN (n - 2) (by omega)
    rwa [show n - 2 + 2 = n by omega] at h
  let f (t : ℝ) : ℂ := Complex.I * (t : ℂ)
  have hf : Measurable f := measurable_const.mul Complex.continuous_ofReal.measurable
  have hu (n : ℕ) (p : SkewSpikeNoiseIndexAt n) (ω : Ω) :
      X n ω p.val.1 p.val.2 = f (eps n p ω) := by
    simp [X, skewSpikeNoiseAt, p.property, f]
  have hd (n : ℕ) (i : Fin n) (ω : Ω) : X n ω i i = 0 := by
    simp [X, skewSpikeNoiseAt]
  have hlaw (n m : ℕ) (p : SkewSpikeNoiseIndexAt n) (q : SkewSpikeNoiseIndexAt m) :
      IdentDistrib (fun ω => X n ω p.val.1 p.val.2) (fun ω => X m ω q.val.1 q.val.2) μ μ := by
    simp only [hu]
    exact (hIdentical n m p q).comp hf
  have hdiag (n m : ℕ) (i : Fin n) (j : Fin m) :
      IdentDistrib (fun ω => (X n ω i i).re) (fun ω => (X m ω j j).re) μ μ := by
    simp only [hd]
    exact IdentDistrib.refl measurable_const.aemeasurable
  have hnorm (t : ℝ) : ‖f t‖ = |t| := by simp [f]
  have hLp (n : ℕ) (p : SkewSpikeNoiseIndexAt n) :
      MemLp (fun ω => X n ω p.val.1 p.val.2) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hXmeas n _ _).aestronglyMeasurable).2
    simpa only [hu, hnorm] using hMoments n p 2
  have hv (n : ℕ) (p : SkewSpikeNoiseIndexAt n) :
      (∫ ω, ‖X n ω p.val.1 p.val.2 - (∫ s, X n s p.val.1 p.val.2 ∂μ)‖ ^ (2 : ℕ) ∂μ) = 1 := by
    have hi : Integrable (eps n p) μ := by
      apply (integrable_norm_iff (hMeasurable n p).aestronglyMeasurable).1
      simpa using hMoments n p 1
    have hc := Complex.ofRealCLM.integral_comp_comm hi
    change (∫ s, (eps n p s : ℂ) ∂μ) = Complex.ofReal (∫ s, eps n p s ∂μ) at hc
    simp only [hu]
    have hz : (∫ s, f (eps n p s) ∂μ) = 0 := by
      simp [f, integral_const_mul, hc, hMean n p]
    simp only [hz, sub_zero, hnorm, sq_abs]
    rw [← variance_of_integral_eq_zero (hMeasurable n p).aemeasurable (hMean n p)]
    exact hVariance n p
  have hind (n : ℕ) : iIndepFun
      (fun (p : {p : Fin n × Fin n // p.1 ≤ p.2}) ω => X n ω p.val.1 p.val.2) μ := by
    classical
    let emb : SkewSpikeNoiseIndexAt n ↪ {p : Fin n × Fin n // p.1 ≤ p.2} :=
      ⟨fun p => ⟨p.val, p.property.le⟩, fun p q h =>
        Subtype.ext (congrArg (fun a : {a : Fin n × Fin n // a.1 ≤ a.2} => a.val) h)⟩
    have hupper := (hIndependent n).comp (fun _ => f) (fun _ => hf)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S T hT
    let R : Finset (SkewSpikeNoiseIndexAt n) := Finset.univ.filter (fun p => emb p ∈ S)
    by_cases hbad : ∃ p ∈ S, p.val.1 = p.val.2 ∧ (0 : ℂ) ∉ T p
    · obtain ⟨p, hp, he, hz⟩ := hbad
      have hempty : (fun ω => X n ω p.val.1 p.val.2) ⁻¹' T p = ∅ := by
        ext ω
        simp [he, hd, hz]
      have hleft : (⋂ p ∈ S, (fun ω => X n ω p.val.1 p.val.2) ⁻¹' T p) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hω
        have h := Set.mem_iInter.mp (Set.mem_iInter.mp hω p) hp
        simpa [hempty] using h
      rw [hleft, measure_empty]
      symm
      apply Finset.prod_eq_zero hp
      rw [hempty, measure_empty]
    · have hgood (p : {p : Fin n × Fin n // p.1 ≤ p.2}) (hp : p ∈ S)
          (he : p.val.1 = p.val.2) : (0 : ℂ) ∈ T p := by
        by_contra hz
        exact hbad ⟨p, hp, he, hz⟩
      have hR := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hupper) R
        (sets := fun p => T (emb p)) (fun p hp => hT _ (Finset.mem_filter.mp hp).2)
      have hinter : (⋂ p ∈ S, (fun ω => X n ω p.val.1 p.val.2) ⁻¹' T p) =
          ⋂ p ∈ R, (f ∘ eps n p) ⁻¹' T (emb p) := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Function.comp_apply]
        constructor
        · intro h p hp
          have he := h (emb p) (Finset.mem_filter.mp hp).2
          exact (hu n p ω) ▸ he
        · intro h p hp
          rcases lt_or_eq_of_le p.property with hlt | he
          · let q : SkewSpikeNoiseIndexAt n := ⟨p.val, hlt⟩
            have hq : emb q = p := Subtype.ext rfl
            have hh := h q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq ▸ hp⟩)
            simpa only [hq, ← hu] using hh
          · simpa only [he, hd] using hgood p hp he
      rw [hinter, hR]
      have hmap : R.map emb = S.filter (fun p => p.val.1 < p.val.2) := by
        ext p
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, R]
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨hq, q.property⟩
        · rintro ⟨hp, hlt⟩
          exact ⟨⟨p.val, hlt⟩, hp, Subtype.ext rfl⟩
      calc
        _ = ∏ p ∈ R.map emb, μ ((fun ω => X n ω p.val.1 p.val.2) ⁻¹' T p) := by
          simp [Finset.prod_map, show ∀ q : SkewSpikeNoiseIndexAt n,
            (fun ω => X n ω (emb q).val.1 (emb q).val.2) = f ∘ eps n q from
              fun q => funext (hu n q)]
        _ = _ := by
          rw [hmap, Finset.prod_filter]
          apply Finset.prod_congr rfl
          intro p hp
          rcases lt_or_eq_of_le p.property with hlt | he
          · simp [hlt]
          · have hh : (fun ω => X n ω p.val.1 p.val.2) ⁻¹' T p = Set.univ := by
              ext ω
              simp [he, hd, hgood p hp he]
            rw [hh, measure_univ, if_neg (not_lt_of_ge he.ge)]
  have hweak := ext_bai_and_silverstein_2010_theorem_2_5_103826e3 μ X hX hXmeas hind
    hdiag hlaw hLp hv
  let a (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))
  let d := Metric.infDist x (Complex.ofReal '' Set.Icc (-2 : ℝ) 2)
  let eig (n : ℕ) (ω : Ω) (i : Fin n) := (Real.sqrt (n : ℝ))⁻¹ * (hX n ω).eigenvalues i
  have hWs (n : ℕ) (ω : Ω) : W n ω = ((Real.sqrt (n : ℝ))⁻¹ : ℝ) • X n ω := by
    ext i j
    change _ / (Real.sqrt (n : ℝ) : ℂ) = _
    push_cast
    simp [div_eq_mul_inv, mul_comm]
  have hW (n : ℕ) (ω : Ω) : (W n ω).IsHermitian := by
    have he : W n ω = ((Real.sqrt (n : ℝ))⁻¹ : ℝ) • X n ω := hWs n ω
    change (W n ω).conjTranspose = W n ω
    rw [he, Matrix.conjTranspose_smul]
    change _ • (X n ω).conjTranspose = _
    rw [show (X n ω).conjTranspose = X n ω from hX n ω]
    rfl
  have hspec (n : ℕ) (ω : Ω) (r : ℂ) :
      spectrum ℂ (r • W n ω) = Set.range (fun i => r * (eig n ω i : ℂ)) := by
    let U := (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ)) (hX n ω).eigenvectorUnitary
    have hm : r • W n ω = U (Matrix.diagonal (fun i => r * (eig n ω i : ℂ))) := by
      have hC : W n ω = (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) • X n ω := by
        rw [hWs]
        rfl
      rw [hC, smul_smul, show X n ω = U (Matrix.diagonal (RCLike.ofReal ∘ (hX n ω).eigenvalues)) from
        (hX n ω).spectral_theorem, ← map_smul]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst j
        simp [eig, mul_assoc]
      · simp [Matrix.diagonal, hij]
    rw [hm, AlgEquiv.spectrum_eq, spectrum_diagonal]
  have hspecW (n : ℕ) (ω : Ω) :
      spectrum ℂ (W n ω) = Set.range (fun i => (eig n ω i : ℂ)) := by
    simpa using hspec n ω 1
  have hdpos : 0 < d := by
    apply ((isCompact_Icc.image Complex.continuous_ofReal).isClosed.notMem_iff_infDist_pos _).1 hx
    exact ⟨Complex.ofReal 0, ⟨0, by norm_num, rfl⟩⟩
  have ha : Tendsto a atTop (𝓝 1) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hi : Tendsto (fun n : ℕ => ((n : ℝ) - 1)⁻¹) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop := by
        refine tendsto_atTop.2 (fun b => ?_)
        filter_upwards [tendsto_atTop.1 hn (b + 1)] with n hn'
        linarith
      exact ht.inv_tendsto_atTop
    have ht : Tendsto (fun n : ℕ => Real.sqrt (1 + ((n : ℝ) - 1)⁻¹)) atTop (𝓝 1) := by
      simpa using (Real.continuous_sqrt.tendsto (1 + (0 : ℝ))).comp (tendsto_const_nhds.add hi)
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn'
    have hn'' : (2 : ℝ) ≤ n := by exact_mod_cast hn'
    unfold a
    congr 1
    field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]
    ring
  let η := min (1 : ℝ) (d / 8)
  let L := 2 + d / 4
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη₁ : η ≤ 1 := min_le_left ..
  have hη₂ : η ≤ d / 8 := min_le_right ..
  have hL : 0 < L := by dsimp [L]; linarith
  let clip (b t : ℝ) := max (-b) (min b t)
  have hclip (b t : ℝ) (hb : 0 ≤ b) : |clip b t| ≤ b := by
    apply abs_le.mpr
    exact ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
  have hclip_eq (b t : ℝ) (ht : |t| ≤ b) : clip b t = t := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp ht
    simp [clip, min_eq_right h₂, max_eq_right h₁]
  have hgap (t : ℝ) (ht : |t| ≤ L) : d / 2 ≤ ‖(t : ℂ) - x‖ := by
    have hp := abs_le.mp (hclip 2 t (by norm_num))
    have he : |t - clip 2 t| ≤ d / 4 := by
      obtain ⟨hl, hr⟩ := abs_le.mp ht
      dsimp [L] at hl hr
      rcases le_total t (-2) with h | h
      · have hc : clip 2 t = -2 := by dsimp [clip]; rw [min_eq_right (by linarith), max_eq_left h]
        rw [hc, abs_le]; constructor <;> linarith
      · rcases le_total t 2 with h' | h'
        · rw [hclip_eq 2 t (abs_le.mpr ⟨h,h'⟩), sub_self, abs_zero]; linarith
        · have hc : clip 2 t = 2 := by simp [clip, min_eq_left h']
          rw [hc, abs_le]; constructor <;> linarith
    have hdist : d ≤ ‖(clip 2 t : ℂ) - x‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact Metric.infDist_le_dist_of_mem ⟨clip 2 t, hp, rfl⟩
    have htri := norm_add_le ((clip 2 t : ℂ) - (t : ℂ)) ((t : ℂ) - x)
    rw [sub_add_sub_cancel, ← Complex.ofReal_sub] at htri
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm (clip 2 t) t] at htri
    linarith
  have has : ∀ᶠ n : ℕ in atTop, a n * (2 + η) < L := by
    have ht : Tendsto (fun n => a n * (2 + η)) atTop (𝓝 (2 + η)) := by
      simpa using ha.mul (tendsto_const_nhds (x := 2 + η))
    exact ht.eventually_lt_const (by dsimp [L]; linarith)
  let sc : Measure ℝ := volume.withDensity (fun t : ℝ =>
    ENNReal.ofReal (if t ∈ Set.Icc (-2 : ℝ) 2 then
      (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ (2 : ℕ)) else 0))
  let F (t : ℝ) : ℂ := ((clip L t : ℂ) - x)⁻¹
  have hFcont : Continuous F := by
    have hc : Continuous (clip L) := continuous_const.max (continuous_const.min continuous_id)
    apply ((Complex.continuous_ofReal.comp hc).sub continuous_const).inv₀
    intro t ht
    have h := hgap _ (hclip L t hL.le)
    change (clip L t : ℂ) - x = 0 at ht
    rw [ht, norm_zero] at h
    linarith
  have hFbound (t : ℝ) : ‖F t‖ ≤ (d / 2)⁻¹ := by
    dsimp [F]
    rw [norm_inv]
    have hh := hgap _ (hclip L t hL.le)
    exact (inv_le_inv₀ (lt_of_lt_of_le (by linarith) hh) (by linarith)).2 hh
  let Fr : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (F t).re)
      (Complex.continuous_re.comp hFcont) (d / 2)⁻¹
      (fun t => (Complex.abs_re_le_norm _).trans (hFbound t))
  let Fi : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (F t).im)
      (Complex.continuous_im.comp hFcont) (d / 2)⁻¹
      (fun t => (Complex.abs_im_le_norm _).trans (hFbound t))
  have hweak' : ∀ᵐ ω ∂μ, ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, g (eig n ω i)) atTop (𝓝 (∫ t, g t ∂sc)) := by
    dsimp only at hweak
    filter_upwards [hweak] with ω hw
    exact hw.1
  filter_upwards [hweak', htail η hη] with ω hw hn
  have hconf : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W n ω)‖ ≤ 3 ∧
      (∀ i : Fin n, |eig n ω i| ≤ L) ∧ (∀ i : Fin n, |a n * eig n ω i| ≤ L) := by
    filter_upwards [hn, has, eventually_ge_atTop (2 : ℕ)] with n hn' hs hn2
    have hlam (i : Fin n) : |eig n ω i| ≤ 2 + η := by
      have hm : (eig n ω i : ℂ) ∈ spectrum ℂ (W n ω) := by
        rw [hspecW]
        exact Set.mem_range_self i
      haveI : Nonempty (Fin n) := ⟨i⟩
      have hm' : (eig n ω i : ℂ) ∈ spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (W n ω)) := by
        rwa [AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (𝕜 := ℂ))]
      have h : ‖(eig n ω i : ℂ)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (W n ω)‖ :=
        spectrum.norm_le_norm_of_mem hm'
      simpa only [Complex.norm_real, Real.norm_eq_abs] using h.trans hn'
    refine ⟨hn2, by linarith, ?_, ?_⟩
    · intro i
      exact (hlam i).trans (by dsimp [L]; linarith)
    · intro i
      rw [abs_mul, abs_of_nonneg (show 0 ≤ a n from Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hlam i) (show 0 ≤ a n from Real.sqrt_nonneg _)).trans hs.le
  constructor
  · filter_upwards [hconf] with n ⟨hn2, hn3, hlam, hlam'⟩
    refine ⟨hn2, hn3, ?_, ?_⟩
    · intro z hz
      change z ∈ spectrum ℂ (W n ω) at hz
      rw [hspecW] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hgap _ (hlam i)
    · intro z hz
      change z ∈ spectrum ℂ ((a n : ℂ) • W n ω) at hz
      rw [hspec] at hz
      obtain ⟨i, rfl⟩ := hz
      simpa only [Complex.ofReal_mul] using hgap _ (hlam' i)
  · let avg (n : ℕ) := (n : ℂ)⁻¹ * ∑ i : Fin n, F (eig n ω i)
    have havgEq : avg =ᶠ[atTop] (fun n : ℕ => (n : ℂ)⁻¹ * ((W n ω - x • 1)⁻¹).trace) := by
      filter_upwards [hconf] with n ⟨_, _, hlam, _⟩
      let U := (Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ)) (hX n ω).eigenvectorUnitary
      let D (i : Fin n) : ℂ := (eig n ω i : ℂ) - x
      have hWU : W n ω = U (Matrix.diagonal (fun i => (eig n ω i : ℂ))) := by
        have hC : W n ω = (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) • X n ω := by
          rw [hWs]
          rfl
        rw [hC, show X n ω = U (Matrix.diagonal (RCLike.ofReal ∘ (hX n ω).eigenvalues)) from
          (hX n ω).spectral_theorem, ← map_smul]
        congr 1
        ext i j
        by_cases hij : i = j
        · subst j
          simp [eig]
        · simp [Matrix.diagonal, hij]
      have hshift : W n ω - x • 1 = U (Matrix.diagonal D) := by
        have hD : Matrix.diagonal D = Matrix.diagonal (fun i => (eig n ω i : ℂ)) - x • 1 := by
          ext i j
          by_cases hij : i = j
          · subst j
            simp [D]
          · simp [D, Matrix.diagonal, Matrix.one_apply, hij]
        rw [hD, map_sub, map_smul, map_one, ← hWU]
      have hDnz (i : Fin n) : D i ≠ 0 := by
        have h := hgap _ (hlam i)
        change d / 2 ≤ ‖D i‖ at h
        intro hz
        rw [hz, norm_zero] at h
        linarith
      have hI : (W n ω - x • 1)⁻¹ = U (Matrix.diagonal (fun i => (D i)⁻¹)) := by
        apply Matrix.inv_eq_left_inv
        rw [hshift, ← map_mul, Matrix.diagonal_mul_diagonal, ← map_one U]
        congr 1
        ext i j
        by_cases hij : i = j
        · subst j
          simp [hDnz]
        · simp [Matrix.diagonal, Matrix.one_apply, hij]
      change avg n = _
      rw [hI]
      let V := (hX n ω).eigenvectorUnitary
      let M : Matrix (Fin n) (Fin n) ℂ := V
      let B := Matrix.diagonal (fun i => (D i)⁻¹)
      have hV : star M * M = 1 := Matrix.UnitaryGroup.star_mul_self V
      have hTr : (U B).trace = B.trace := by
        change (M * B * star M).trace = B.trace
        rw [Matrix.trace_mul_comm (M * B) (star M), ← mul_assoc, hV, one_mul]
      rw [hTr, Matrix.trace_diagonal]
      unfold avg
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp [F, D, hclip_eq _ _ (hlam i)]
    have hsupport : ∀ᵐ t ∂sc, t ∈ Set.Icc (-2 : ℝ) 2 := by
      rw [ae_iff]
      change sc (Set.Icc (-2 : ℝ) 2)ᶜ = 0
      unfold sc
      rw [withDensity_apply _ measurableSet_Icc.compl]
      rw [setLIntegral_congr_fun measurableSet_Icc.compl (g := fun _ => 0)]
      · simp
      · intro t ht
        simp [show t ∉ Set.Icc (-2 : ℝ) 2 from ht]
    have hint : (∫ t, F t ∂sc) = ∫ t : ℝ, ((t : ℂ) - x)⁻¹ ∂sc := by
      apply integral_congr_ae
      filter_upwards [hsupport] with t ht
      have hb : |t| ≤ L := (abs_le.mpr ht).trans (by dsimp [L]; linarith)
      simp [F, hclip_eq _ _ hb]
    haveI : IsFiniteMeasure sc := by
      constructor
      have hzero : sc (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := ae_iff.mp hsupport
      rw [← measure_add_measure_compl measurableSet_Icc, hzero, add_zero]
      change (volume.withDensity _) (Set.Icc (-2 : ℝ) 2) < ⊤
      rw [withDensity_apply _ measurableSet_Icc]
      refine lt_of_le_of_lt (setLIntegral_mono (g := fun _ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * 2)) measurable_const ?_) ?_
      · intro t ht
        rw [if_pos ht]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg t]⟩
      · rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_Icc.measure_lt_top)
    have hInt : Integrable F sc := Integrable.of_bound hFcont.aestronglyMeasurable _
      (Eventually.of_forall hFbound)
    have hFrInt : (∫ t, Fr t ∂sc) = (∫ t, F t ∂sc).re :=
      Complex.reCLM.integral_comp_comm hInt
    have hFiInt : (∫ t, Fi t ∂sc) = (∫ t, F t ∂sc).im :=
      Complex.imCLM.integral_comp_comm hInt
    have hr : Tendsto (fun n => (avg n).re) atTop (𝓝 (∫ t, F t ∂sc).re) := by
      rw [← hFrInt]
      convert hw Fr using 1
      funext n
      unfold avg
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      exact map_sum Complex.reCLM _ _
    have hi : Tendsto (fun n => (avg n).im) atTop (𝓝 (∫ t, F t ∂sc).im) := by
      rw [← hFiInt]
      convert hw Fi using 1
      funext n
      unfold avg
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      congr 1
      exact map_sum Complex.imCLM _ _
    have havg : Tendsto avg atTop (𝓝 (∫ t, F t ∂sc)) := by
      have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul (tendsto_const_nhds (x := Complex.I)))
      simpa only [Function.comp_apply, Complex.re_add_im] using ht
    rw [hint] at havg
    exact havg.congr' havgEq
  /- @proof-region region.target-node.session.d43d4a2fcdaac213 end -/

end Statlib.Imported

