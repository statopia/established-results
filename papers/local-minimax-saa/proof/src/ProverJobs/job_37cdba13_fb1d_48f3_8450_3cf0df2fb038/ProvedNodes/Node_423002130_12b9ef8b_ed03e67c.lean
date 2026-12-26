import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_1234220777_640b7a34_1429e02d
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_2016718267_bb87e3cf_66a6a697
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_3217825192_57e27bfe_dd2dbf3b
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_3247503478_a148e83f_35e0de88




open Filter MeasureTheory Topology
open scoped BigOperators
open Statlib.Imported
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

open Filter MeasureTheory Topology
open scoped BigOperators
namespace Statlib.Imported
open LocalGaussianRegret

set_option autoImplicit false in
theorem saa_uniform_bound_12b9ef8b : ∀ (d : ℕ) (Omega : Set (Vec d)) (hCompact : IsCompact Omega)
    (hConvex : Convex ℝ Omega) (hZero : (0 : Vec d) ∈ Omega)
    (w : Vec d → Vec d) (hMeasurable : Measurable w)
    (hSelected : ∀ z : Vec d, w z ∈ LocalGaussianRegret.argmax Omega z)
    (mu : Vec d)
    (hSmooth : ∃ U : Set (Vec d), IsOpen U ∧ mu ∈ U ∧
      ContDiffOn ℝ 2 (LocalGaussianRegret.support Omega) U)
    (lower upper : ℝ) (hLower : 0 < lower) (hBounds : lower ≤ upper),
    let H : Mat d := LocalGaussianRegret.hessian (LocalGaussianRegret.support Omega) mu
    let D : ℝ → ℝ := fun u => upper *
      (∫ g in {g : Vec d | u / Real.sqrt upper < ‖g‖},
        ‖g‖ ^ (2 : ℕ) ∂(gaussianLaw (0 : Vec d) (1 : Mat d)))
    ∃ (r C R : ℝ) (eta : ℝ → ℝ),
      0 < r ∧ 0 ≤ C ∧ 0 ≤ R ∧
      (∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) r → 0 ≤ eta a) ∧
      Tendsto eta (nhdsWithin (0 : ℝ) (Set.Ioc (0 : ℝ) r)) (𝓝 (0 : ℝ)) ∧
      (∀ (M L : ℝ), 0 < M → 0 < L →
        ∀ n : ℕ, 1 ≤ n → M / Real.sqrt (n : ℝ) ≤ r / 2 →
          (M + L) / Real.sqrt (n : ℝ) ≤ r →
        ∀ A : Mat d, A ∈ covClass d lower upper →
        ∀ t : Vec d, ‖t‖ ≤ M →
          |(n : ℝ) * expectedRegret Omega n (localMean n mu t) A
              (fun x : Fin n → Vec d => w (sampleMean x)) - Matrix.trace (A * H) / 2| ≤
            (L ^ (2 : ℕ) / 2) * eta ((M + L) / Real.sqrt (n : ℝ)) + C * D L +
            2 * (n : ℝ) * R * (‖mu‖ + M / Real.sqrt (n : ℝ)) *
              Real.rpow 2 ((d : ℝ) / 2) *
              Real.exp (-(r ^ (2 : ℕ) * (n : ℝ)) / (16 * upper)) +
            (C / 2) * D (r * Real.sqrt (n : ℝ) / 2)) := by
  /- @proof-region region.target-node.session.f2d6baed79409029 begin -/
  intro d Omega hCompact hConvex hZero w hw hSel mu hSmooth lower upper hLower hBounds H D
  obtain ⟨U, hU, hmu, hSmooth⟩ := hSmooth
  obtain ⟨_, r, C, eta, hr, hC, _, hEta, hLim, hFine, hCoarse, hQuad⟩ :=
    smooth_support_remainder_640b7a34 d Omega ⟨0, hZero⟩ hCompact hConvex w hSel mu U hU hmu hSmooth
  obtain ⟨R, hR⟩ := hCompact.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg (0 : Vec d)).trans (hR 0 hZero)
  have hGlobal (m x : Vec d) : |regret Omega m (w x)| ≤ 2 * R * ‖m‖ := by
    have hx := (hSel x).1
    have hm := (hSel m).1
    have he := (hSel m).2
    change inner ℝ (w m) m = support Omega m at he
    unfold regret
    rw [← he, ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hR _ hm, hR _ hx])) (norm_nonneg _))
  refine ⟨r, C, R, eta, hr, hC, hR0, hEta, hLim, ?_⟩
  intro M L hM hL n hn hMr hMLr A hA t ht
  let s : ℝ := Real.sqrt (n : ℝ)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hs : 0 < s := Real.sqrt_pos.2 hn0
  have hs2 : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
  let m : Vec d := localMean n mu t
  let x : Vec d → Vec d := fun z => m + s⁻¹ • z
  let P := gaussianLaw (0 : Vec d) A
  let F : Vec d → ℝ := fun z => regret Omega m (w (x z))
  have hdif (z : Vec d) : m - x z = (-s⁻¹) • z := by simp [x, neg_smul]
  have hnormscale (z : Vec d) : (n : ℝ) * ‖m - x z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [hdif, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), ← hs2]
    field_simp
  have hqscale (z : Vec d) : (n : ℝ) * quadratic H (m - x z) = quadratic H z := by
    have hhom (a : ℝ) (v : Vec d) : quadratic H (a • v) = a ^ 2 * quadratic H v := by
      unfold quadratic
      simp only [Finset.mul_sum]
      congr 1
      ext i
      congr 1
      ext j
      change (a * v.ofLp i) * H i j * (a * v.ofLp j) = _
      ring
    rw [hdif, hhom, ← hs2]
    field_simp
  have hmDist : ‖m - mu‖ ≤ M / s := by
    have hm' : m - mu = s⁻¹ • t := by simp [m, localMean, s]
    rw [hm', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hs.le)
  have hxm (z : Vec d) : ‖x z - mu‖ ≤ M / s + ‖z‖ / s := by
    have he : x z - mu = (m - mu) + s⁻¹ • z := by dsimp [x]; abel
    rw [he]
    calc
      _ ≤ ‖m - mu‖ + ‖s⁻¹ • z‖ := norm_add_le _ _
      _ ≤ M / s + ‖z‖ / s := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), div_eq_inv_mul ‖z‖]
        exact add_le_add_left hmDist _
  have hmNorm : ‖m‖ ≤ ‖mu‖ + M / s := by
    calc
      ‖m‖ = ‖mu + (m - mu)‖ := by simp
      _ ≤ ‖mu‖ + ‖m - mu‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right hmDist _
  have hUpper : 0 < upper := hLower.trans_le hBounds
  have hA0 : A ∈ covClass d 0 upper :=
    ⟨hA.1, fun z => ⟨by simpa using (mul_nonneg hLower.le (sq_nonneg ‖z‖)).trans (hA.2 z).1,
      (hA.2 z).2⟩⟩
  have hPos : A.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · change A.conjTranspose = A
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hA.1
    · intro u hu
      let z : Vec d := WithLp.toLp 2 u
      have hz : z ≠ 0 := by
        intro hz
        apply hu
        simpa [z] using congrArg WithLp.ofLp hz
      have he : star u ⬝ᵥ A.mulVec u = quadratic A z := by
        unfold Matrix.mulVec quadratic
        simp [dotProduct, z, Finset.mul_sum, mul_assoc]
      rw [he]
      exact (mul_pos hLower (pow_pos (norm_pos_iff.mpr hz) _)).trans_le (hA.2 z).1
  let Y : (Fin n → Vec d) → Vec d := fun y => s • (sampleMean y - mu)
  let V : (Fin n → Vec d) → (Fin n → Vec d) := fun y i => y i - sampleMean y
  have hSample : Measurable (sampleMean : (Fin n → Vec d) → Vec d) := by
    unfold sampleMean
    fun_prop
  have hY : Measurable Y := by dsimp [Y]; fun_prop
  have hV : Measurable V := by dsimp [V]; fun_prop
  obtain ⟨ν, hLaw, _, _⟩ := gaussian_sample_reduction_a148e83f d n hn mu A hPos
  have hYlaw : Measure.map Y (sampleLaw n m A) = Measure.map (fun z : Vec d => t + z) P := by
    have he : Measure.map (fun y => (Y y, V y)) (sampleLaw n m A) =
        (Measure.map (fun z : Vec d => t + z) P).prod (ν : Measure (Fin n → Vec d)) := hLaw t
    have hf := congrArg (Measure.map Prod.fst) he
    rw [Measure.map_map measurable_fst (hY.prodMk hV)] at hf
    exact hf.trans measurePreserving_fst.map_eq
  let G : Vec d → ℝ := fun y => regret Omega m (w (mu + s⁻¹ • y))
  have hG : Measurable G := by
    unfold G regret
    fun_prop
  have hF : Measurable F := by
    dsimp [F, x]; unfold regret; fun_prop
  have hReduction : expectedRegret Omega n m A (fun y => w (sampleMean y)) = ∫ z, F z ∂P := by
    have h1 := integral_map (μ := sampleLaw n m A) hY.aemeasurable hG.aestronglyMeasurable
    have htrans : Measurable (fun z : Vec d => t + z) := by fun_prop
    have h2 := integral_map (μ := P) htrans.aemeasurable hG.aestronglyMeasurable
    rw [hYlaw] at h1
    have hYS (y : Fin n → Vec d) : mu + s⁻¹ • Y y = sampleMean y := by
      simp [Y, smul_smul, hs.ne']
    have htS (z : Vec d) : mu + s⁻¹ • (t + z) = x z := by
      simp [x, m, localMean, s, smul_add, add_assoc]
    change (∫ y, regret Omega m (w (sampleMean y)) ∂sampleLaw n m A) = _
    simpa only [G, hYS, htS, F] using h1.symm.trans h2
  have hMom : MemLp (id : Vec d → Vec d) 2 P ∧
      (∫ z, quadratic H z ∂P) = Matrix.trace (A * H) := by
    let μ₀ : Measure ℝ := Measure.dirac 0
    let X : Fin 0 → ℝ → Vec d := fun i => Fin.elim0 i
    let b₀ : Unit → Vec d := fun _ => 0
    have hI : ProbabilityTheory.iIndepFun X μ₀ := ProbabilityTheory.iIndepFun.of_subsingleton
    have h := gaussian_linear_blocks_bb87e3cf d (Fin 0) Unit μ₀ X
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      hI (fun _ i => Fin.elim0 i) b₀
    exact h.2.2.2 A H hPos.posSemidef P id ProbabilityTheory.HasLaw.id
  have hInt2 : Integrable (fun z : Vec d => ‖z‖ ^ 2) P :=
    hMom.1.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hMeasQ : Measurable (quadratic H : Vec d → ℝ) := by
    unfold quadratic
    fun_prop
  have hIntQ : Integrable (quadratic H) P := by
    apply (hInt2.const_mul C).mono' hMeasQ.aestronglyMeasurable
    filter_upwards [] with z
    rw [Real.norm_of_nonneg (hQuad z).1]
    exact (hQuad z).2
  haveI hProb : IsProbabilityMeasure P := by
    unfold P gaussianLaw
    haveI : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d).ofLp A) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      have he : (1 / 2 : ℝ) • (A + A.transpose) = A := by
        rw [hA.1]
        ext i j
        rw [Matrix.smul_apply, Matrix.add_apply]
        change (1 / 2 : ℝ) * (A i j + A i j) = A i j
        ring
      have hp : ((1 / 2 : ℝ) • (A + A.transpose)).PosSemidef := by
        rw [he]
        exact hPos.posSemidef
      rw [dif_pos hp]
      apply Measure.isProbabilityMeasure_map
      apply Measurable.aemeasurable
      unfold Matrix.mulVec
      simp only [dotProduct]
      fun_prop
    exact Measure.isProbabilityMeasure_map (WithLp.measurable_toLp 2 _).aemeasurable
  have hIntF : Integrable F P := by
    apply (integrable_const (2 * R * ‖m‖)).mono' hF.aestronglyMeasurable
    filter_upwards [] with z
    exact hGlobal m (x z)
  let a : ℝ := (M + L) / s
  let u : ℝ := r * s / 2
  let K : ℝ := (L ^ 2 / 2) * eta a
  let B : ℝ := 2 * (n : ℝ) * R * (‖mu‖ + M / s)
  let E : Vec d → ℝ := fun z => (n : ℝ) * F z - quadratic H z / 2
  have ha : a ∈ Set.Icc 0 r := ⟨by dsimp [a]; positivity, hMLr⟩
  have hmIn : m ∈ Metric.closedBall mu a := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply hmDist.trans
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have hmInR : m ∈ Metric.closedBall mu r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hmDist.trans (hMr.trans (by linarith))
  have hFar (z : Vec d) (hz : x z ∉ Metric.closedBall mu r) : u < ‖z‖ := by
    have hz' : r < ‖x z - mu‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hd : r / 2 < ‖z‖ / s := by linarith [hxm z]
    have he := (lt_div_iff₀ hs).mp hd
    dsimp [u]
    linarith
  have hFineE (z : Vec d) (hz : ‖z‖ ≤ L) : |E z| ≤ K := by
    have hxIn : x z ∈ Metric.closedBall mu a := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      apply (hxm z).trans
      dsimp [a]
      rw [add_div]
      gcongr
    have hf := mul_le_mul_of_nonneg_left (hFine a ha (x z) m hxIn hmIn) hn0.le
    have he : E z = (n : ℝ) * (F z - quadratic H (m - x z) / 2) := by
      dsimp [E]
      linarith [hqscale z]
    rw [he, abs_mul, abs_of_nonneg hn0.le]
    calc
      _ ≤ (n : ℝ) * (eta a * ‖m - x z‖ ^ 2 / 2) := hf
      _ = eta a * ‖z‖ ^ 2 / 2 := by rw [← hnormscale z]; ring
      _ ≤ K := by
        dsimp [K]
        rw [show L ^ 2 / 2 * eta a = eta a * L ^ 2 / 2 by ring]
        gcongr <;> first | exact hEta a ha | exact norm_nonneg _
  have hQuadDiv (z : Vec d) : |quadratic H z / 2| ≤ C / 2 * ‖z‖ ^ 2 := by
    have hq : 0 ≤ quadratic H z := (hQuad z).1
    rw [abs_of_nonneg (div_nonneg hq (by norm_num))]
    linarith [(hQuad z).2]
  have hCoarseE (z : Vec d) (hz : x z ∈ Metric.closedBall mu r) : |E z| ≤ C * ‖z‖ ^ 2 := by
    have h := hCoarse (x z) m hz hmInR
    have hF0 : 0 ≤ F z := h.1
    have hFbound := mul_le_mul_of_nonneg_left h.2 hn0.le
    change (n : ℝ) * F z ≤ (n : ℝ) * (C * ‖m - x z‖ ^ 2 / 2) at hFbound
    have hb : (n : ℝ) * F z ≤ C * ‖z‖ ^ 2 / 2 := by
      rw [← hnormscale z]
      linarith
    dsimp [E]
    calc
      _ ≤ |(n : ℝ) * F z| + |quadratic H z / 2| := by simpa [sub_eq_add_neg] using abs_add_le ((n : ℝ) * F z) (-(quadratic H z / 2))
      _ ≤ C * ‖z‖ ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg hn0.le hF0)]
        linarith [hQuadDiv z]
  have hGlobalE (z : Vec d) : |E z| ≤ B + C / 2 * ‖z‖ ^ 2 := by
    have hb : |(n : ℝ) * F z| ≤ B := by
      rw [abs_mul, abs_of_nonneg hn0.le]
      calc
        _ ≤ (n : ℝ) * (2 * R * ‖m‖) := mul_le_mul_of_nonneg_left (hGlobal m (x z)) hn0.le
        _ = 2 * (n : ℝ) * R * ‖m‖ := by ring
        _ ≤ B := by dsimp [B]; gcongr
    dsimp [E]
    calc
      _ ≤ |(n : ℝ) * F z| + |quadratic H z / 2| := by simpa [sub_eq_add_neg] using abs_add_le ((n : ℝ) * F z) (-(quadratic H z / 2))
      _ ≤ _ := add_le_add hb (hQuadDiv z)
  let T (c : ℝ) : Set (Vec d) := {z | c < ‖z‖}
  let N : Vec d → ℝ := fun z => ‖z‖ ^ 2
  let I₁ : Vec d → ℝ := fun z => C * (T L).indicator N z
  let I₂ : Vec d → ℝ := (T u).indicator (fun _ => B)
  let I₃ : Vec d → ℝ := fun z => (C / 2) * (T u).indicator N z
  have hT (c : ℝ) : MeasurableSet (T c) := by
    apply measurableSet_lt <;> fun_prop
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := mul_nonneg (by positivity) (hEta a ha)
  have hI₁ (z : Vec d) : 0 ≤ I₁ z :=
    mul_nonneg hC (Set.indicator_nonneg (fun y _ => sq_nonneg ‖y‖) z)
  have hI₂ (z : Vec d) : 0 ≤ I₂ z := Set.indicator_nonneg (fun _ _ => hB) z
  have hI₃ (z : Vec d) : 0 ≤ I₃ z :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun y _ => sq_nonneg ‖y‖) z)
  have hDom (z : Vec d) : |E z| ≤ K + I₁ z + I₂ z + I₃ z := by
    by_cases hsmall : ‖z‖ ≤ L
    · linarith [hFineE z hsmall, hI₁ z, hI₂ z, hI₃ z]
    · by_cases hnear : x z ∈ Metric.closedBall mu r
      · have hmem : z ∈ T L := lt_of_not_ge hsmall
        have he : I₁ z = C * ‖z‖ ^ 2 := by simp [I₁, Set.indicator, hmem, N]
        linarith [hCoarseE z hnear, hI₂ z, hI₃ z]
      · have hmem : z ∈ T u := hFar z hnear
        have he₂ : I₂ z = B := by simp [I₂, hmem]
        have he₃ : I₃ z = (C / 2) * ‖z‖ ^ 2 := by simp [I₃, Set.indicator, hmem, N]
        linarith [hGlobalE z, hI₁ z]
  have hEInt : Integrable E P := (hIntF.const_mul (n : ℝ)).sub (hIntQ.div_const 2)
  have hJ₀ : Integrable (fun _ : Vec d => K) P := integrable_const _
  have hJ₁ : Integrable I₁ P := (hInt2.indicator (hT L)).const_mul C
  have hJ₂ : Integrable I₂ P := (integrable_const B).indicator (hT u)
  have hJ₃ : Integrable I₃ P := (hInt2.indicator (hT u)).const_mul (C / 2)
  have hIntDom := integral_mono hEInt.abs (((hJ₀.add hJ₁).add hJ₂).add hJ₃) hDom
  have hSplit : (∫ z, (K + I₁ z + I₂ z + I₃ z) ∂P) =
      K + C * (∫ z in T L, N z ∂P) + B * P.real (T u) + (C / 2) * (∫ z in T u, N z ∂P) := by
    have h01 : Integrable (fun z => K + I₁ z) P := hJ₀.add hJ₁
    have h012 : Integrable (fun z => K + I₁ z + I₂ z) P := h01.add hJ₂
    rw [integral_add h012 hJ₃, integral_add h01 hJ₂, integral_add hJ₀ hJ₁]
    simp only [I₁, I₂, I₃, integral_const_mul, integral_indicator (hT L), integral_indicator (hT u),
      integral_const, probReal_univ, one_smul, measureReal_restrict_apply_univ, smul_eq_mul]
    ring
  have hIdentity : (∫ z, E z ∂P) = (n : ℝ) *
      expectedRegret Omega n m A (fun y => w (sampleMean y)) - Matrix.trace (A * H) / 2 := by
    dsimp only [E]
    rw [integral_sub (hIntF.const_mul (n : ℝ)) (hIntQ.div_const 2), integral_const_mul, ← hReduction]
    simp only [div_eq_mul_inv, mul_comm (quadratic H _) _, integral_const_mul, hMom.2]
    ring
  have htail := (gaussian_uniform_tails_57e27bfe d upper hUpper).1 A hA0
  have htailL : (∫ z in T L, N z ∂P) ≤ D L := (htail L hL.le).1
  have htailu : (∫ z in T u, N z ∂P) ≤ D u := (htail u (by dsimp [u]; positivity)).1
  have hprobU : P.real (T u) ≤
      Real.rpow 2 ((d : ℝ) / 2) * Real.exp (-(r ^ 2 * (n : ℝ)) / (16 * upper)) := by
    have hp := (htail u (by dsimp [u]; positivity)).2
    change P.real (T u) ≤ Real.rpow 2 ((d : ℝ) / 2) * Real.exp (-(u ^ 2) / (4 * upper)) at hp
    have he : -(u ^ 2) / (4 * upper) = -(r ^ 2 * (n : ℝ)) / (16 * upper) := by
      rw [← hs2]
      dsimp [u]
      ring
    rwa [he] at hp
  change |(n : ℝ) * expectedRegret Omega n m A (fun y => w (sampleMean y)) - Matrix.trace (A * H) / 2| ≤ _
  rw [← hIdentity]
  calc
    _ ≤ ∫ z, |E z| ∂P := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) E
    _ ≤ _ := hIntDom
    _ = _ := hSplit
    _ ≤ K + C * D L + B * (Real.rpow 2 ((d : ℝ) / 2) *
        Real.exp (-(r ^ 2 * (n : ℝ)) / (16 * upper))) + (C / 2) * D u := by
      gcongr
    _ = _ := by dsimp [K, a, u, B, s]; ring
  /- @proof-region region.target-node.session.f2d6baed79409029 end -/

end Statlib.Imported
