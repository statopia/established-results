import MediationModel

open MeasureTheory ProbabilityTheory Filter Matrix Set
open scoped Topology BigOperators ENNReal Real Matrix

noncomputable section
namespace Mediation

set_option maxHeartbeats 1500000

instance wishart_prob (r p : ℕ → ℕ) (n : ℕ) : IsProbabilityMeasure (wishartMeasure r p n) := stdMatrix_prob _ _

/-- Lemma B.26 of [3], Gaussian specialization of the k=2 case of D.1.
    The cited moment bound is used before applying the elementary Markov inequality. -/
axiom quadratic_moment_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) (A : Mat p p),
      Integrable (fun x => (bil x A x - A.trace)^2) (stdGaussian (Fin p)) ∧
      (∫ x, (bil x A x - A.trace)^2 ∂stdGaussian (Fin p)) ≤ C * (A * Aᵀ).trace

lemma quadratic_tail {p : ℕ} (A : Mat p p) {ε : ℝ} (hε : 0 < ε)
    {C : ℝ} (hC : ∀ (p : ℕ) (A : Mat p p),
      Integrable (fun x => (bil x A x - A.trace)^2) (stdGaussian (Fin p)) ∧
      (∫ x, (bil x A x - A.trace)^2 ∂stdGaussian (Fin p)) ≤ C * (A * Aᵀ).trace) :
    (stdGaussian (Fin p)) {x | ε ≤ |bil x A x - A.trace|} ≤
      ENNReal.ofReal (C * (A*Aᵀ).trace / ε^2) := by
  have hm : Measurable (fun x : Vec p => bil x A x - A.trace) := by
    unfold bil
    exact (measurable_dotProduct.comp (measurable_id.prodMk
      (measurable_mulVec.comp (measurable_const.prodMk measurable_id)))).sub_const _
  exact (measure_abs_tail_le hm hε (hC p A).1).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hC p A).2 (sq_nonneg _)))

lemma pconv_sqrt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {X : ∀ n, Ω n → ℝ} {a : ℝ} (h : PConv μ X a) :
    PConv μ (fun n ω => Real.sqrt (X n ω)) (Real.sqrt a) :=
  pconv_continuous₂ (f := fun z : ℝ × ℝ => Real.sqrt z.1) (by fun_prop) h (pconv_const μ (a := 0))

/-- C.8 and C.9: concentration of the OLS Gaussian noise after the conditional scaling. -/
lemma gaussian_noise_concentration {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    (N p : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (hNt : Tendsto (fun n => (N n:ℝ)⁻¹) atTop (𝓝 0))
    {c : ℝ} (hpN : Tendsto (fun n => (p n:ℝ)/(N n:ℝ)) atTop (𝓝 c))
    (K : ∀ n, Ω n → Mat (p n) (p n)) (hKm : ∀ n, Measurable (K n))
    (β : ∀ n, Vec (p n)) {L U : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hK : ∀ n x, (K n x).PosSemidef)
    (hKb : ∀ n x, (L • (1 : Mat (p n) (p n)) - K n x).PosSemidef)
    (hβ : ∀ n, sqnorm (β n) ≤ U) :
    PConv (fun n => (μ n).prod (stdGaussian (Fin (p n))))
      (fun n z => (Real.sqrt (N n:ℝ))⁻¹ * bil (β n) (K n z.1) z.2) 0 ∧
    PConv (fun n => (μ n).prod (stdGaussian (Fin (p n))))
      (fun n z => (bil z.2 (K n z.1) z.2 - (K n z.1).trace) / (N n:ℝ)) 0 := by
  constructor
  · apply pconv_conditional_bound
    · intro n
      unfold bil
      exact measurable_const.mul (measurable_dotProduct.comp
        (measurable_const.prodMk (measurable_mulVec.comp
          (((hKm n).comp measurable_fst).prodMk measurable_snd))))
    · intro ε hε
      refine ⟨fun _ => ∅, fun n => ENNReal.ofReal (L^2*U*(N n:ℝ)⁻¹/ε^2),
        fun _ => MeasurableSet.empty, by simpa using tendsto_const_nhds,
        ?_, ?_⟩
      · simpa using ENNReal.tendsto_ofReal ((hNt.const_mul (L^2*U)).div_const (ε^2))
      · intro n x _
        let a := (Real.sqrt (N n:ℝ))⁻¹
        let u : Vec (p n) := a • (K n x *ᵥ β n)
        have hEq (y : Vec (p n)) : a * bil (β n) (K n x) y = ∑ i, u i * y i := by
          change _ = u ⬝ᵥ y
          rw [bil_symm (real_hermitian_symm (hK n x).isHermitian)]
          rw [bil, dotProduct_comm, smul_dotProduct]
          rfl
        change stdGaussian _ {y | ε ≤ |a * bil (β n) (K n x) y|} ≤ _
        simp_rw [hEq]
        have ht := gaussian_linear_tail u hε
        apply ht.trans
        apply ENNReal.ofReal_le_ofReal
        apply div_le_div_of_nonneg_right _ (sq_nonneg ε)
        simp only [pow_two]
        change sqnorm u ≤ _
        rw [sqnorm_smul, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (N n:ℝ))]
        have h := psd_bound_sqnorm (hK n x) (hKb n x) hL (β n)
        have hh := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (hβ n) (sq_nonneg L)))
          (inv_nonneg.mpr (by positivity : (0:ℝ) ≤ N n))
        convert hh using 1 <;> ring
  · obtain ⟨C,hC,hC'⟩ := quadratic_moment_bound
    apply pconv_conditional_bound
    · intro n
      unfold bil
      exact ((measurable_dotProduct.comp (measurable_snd.prodMk
        (measurable_mulVec.comp (((hKm n).comp measurable_fst).prodMk measurable_snd)))).sub
          (measurable_trace.comp ((hKm n).comp measurable_fst))).div_const _
    · intro ε hε
      refine ⟨fun _ => ∅, fun n => ENNReal.ofReal (C*L^2*((p n:ℝ)/(N n:ℝ))*(N n:ℝ)⁻¹/ε^2),
        fun _ => MeasurableSet.empty, by simpa using tendsto_const_nhds, ?_, ?_⟩
      · have h := ((hpN.const_mul (C*L^2)).mul hNt).div_const (ε^2)
        simpa using ENNReal.tendsto_ofReal h
      · intro n x _
        have hN' : 0 < (N n : ℝ) := by exact_mod_cast hN n
        have hEq : {y : Vec (p n) | ε ≤ |(bil y (K n x) y - (K n x).trace)/(N n:ℝ)|} =
            {y | ε*(N n:ℝ) ≤ |bil y (K n x) y - (K n x).trace|} := by
          ext y
          simp [abs_div, abs_of_pos hN', le_div_iff₀ hN']
        rw [hEq]
        apply (quadratic_tail (K n x) (mul_pos hε hN') hC').trans
        apply ENNReal.ofReal_le_ofReal
        have hh := psd_bound_trace (hK n x) (hKb n x) hL
        calc
          _ ≤ C * (L^2 * p n) / (ε * (N n:ℝ))^2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC) (sq_nonneg _)
          _ = _ := by field_simp <;> ring

namespace ReducedModel
variable (M : ReducedModel)

lemma cnlim : Tendsto M.cN atTop (𝓝 M.cB) :=
  biasN_convergence _ _ _ _ M.rinf M.rpos M.ppos M.hk M.hc₁ M.aspect

lemma αlim : Tendsto M.αN atTop (𝓝 M.α) := by
  have h := M.residual.inv₀ (by linarith [M.hc₂.2] : 1-M.c₂ ≠ 0)
  simpa [α, αN, inv_div] using h

lemma pNlim : Tendsto (fun n => (M.p n:ℝ)/(M.N n:ℝ)) atTop (𝓝 (M.c₁*(1-M.c₂))) := by
  convert M.aspect.mul M.residual using 1
  funext n
  field_simp [show (M.r n:ℝ) ≠ 0 by exact_mod_cast (M.rpos n).ne', show (M.N n:ℝ) ≠ 0 by exact_mod_cast (M.Npos n).ne']

lemma Ninvlim : Tendsto (fun n => (M.N n:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp M.Ninf)

lemma Qlim : PConv M.μ₀ M.Q M.F := by
  have hQ := pconv_fst (ν := fun n => stdMatrix (M.r n) (M.p n)) (fun _ => measurable_id) M.qLimit
  have h := pconv_continuous₂ (f := fun z => max 0 z.1) (by fun_prop) hQ (pconv_const M.μ₀ (a := 0))
  simpa [Q, max_eq_right M.hF.le] using h

/-- (B.1) exact decomposition. -/
lemma decomposition (n) (z : M.Ω₂ n) :
    Real.sqrt (M.N n:ℝ) * (M.gammaHat n z - M.gamma n) =
      M.Δ1 n z + (M.Δ2 n z.1 + M.Δ3 n z.1.1) := by
  have hG := resolvent_symm (sampleGram_psd z.1.1.2) M.hk
  unfold gammaHat Δ1 Δ2 Δ3 coef1 coef2 betaHat
  simp only [dotProduct_smul, dotProduct_add, add_dotProduct, smul_dotProduct]
  have he (x : Vec (M.p n)) :
      x ⬝ᵥ M.G n z.1.1 *ᵥ z.1.1.2ᵀ *ᵥ z.2 =
        z.1.1.2 *ᵥ (M.G n z.1.1 *ᵥ x) ⬝ᵥ z.2 := by
    rw [dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul]
    have hh := vecMul_transpose (z.1.1.2 * M.G n z.1.1) x
    rw [transpose_mul, show (M.G n z.1.1)ᵀ = M.G n z.1.1 from hG] at hh
    rw [hh, ← mulVec_mulVec]
  rw [he (M.β n), he z.1.2]
  simp [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_comm z.1.2]
  ring

lemma V1_formula (n) (z : M.Ω₁ n) :
    M.V1 n z = M.αN n * (M.cN n)^2 *
      bil (M.betaHat n z) (M.K n z.1) (M.betaHat n z) := by
  unfold V1 coef1
  rw [sqnorm_smul, mulVec_mulVec, sqnorm_mulVec, transpose_mul]
  have hG : (M.G n z.1)ᵀ = M.G n z.1 := resolvent_symm (sampleGram_psd z.1.2) M.hk
  rw [hG]
  have hK : M.K n z.1 = (M.r n:ℝ)⁻¹ • ((M.G n z.1 * z.1.2ᵀ) * (z.1.2 * M.G n z.1)) := by
    unfold K ridgeVar sampleGram gram G
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc, sampleGram, gram]
  rw [hK, bil_smul, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold αN
  ring

lemma W2_formula (n) (z : M.Ω₀ n) :
    M.W2 n z = M.cN n ^ 2 * M.Q n z * sqnorm (M.signal n z) := by
  unfold W2 coef2
  rw [sqnorm_smul, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (show 0 ≤ M.Q n z/(M.N n:ℝ) from div_nonneg (le_max_left _ _) (by positivity))]
  field_simp [show (M.N n:ℝ) ≠ 0 by exact_mod_cast (M.Npos n).ne']

lemma conditional2 :
    ConditionalNormalCF M.μ₂ (fun n z => M.Δ2 n z.1) (fun n z => M.Δ3 n z.1.1)
      (fun n z => M.W2 n z.1.1) := by
  intro n t
  have hF (f : M.Ω₁ n → ℂ) : (∫ z : M.Ω₂ n, f z.1 ∂M.μ₂ n) = ∫ z, f z ∂M.μ₁ n := by
    unfold μ₂
    simpa using integral_fun_fst (ν := stdGaussian (Fin (M.r n))) f
  have hF0 (f : M.Ω₀ n → ℂ) : (∫ z : M.Ω₁ n, f z.1 ∂M.μ₁ n) = ∫ z, f z ∂M.μ₀ n := by
    unfold μ₁
    simpa using integral_fun_fst (ν := stdGaussian (Fin (M.p n))) f
  unfold cf
  rw [hF (fun z => cexpR t (M.Δ2 n z + M.Δ3 n z.1)),
    hF (fun z => cexpR t (M.Δ3 n z.1) * normalCF (M.W2 n z.1) t),
    hF0 (fun z => cexpR t (M.Δ3 n z) * normalCF (M.W2 n z) t)]
  have h := integral_conditional_normal (μ := M.μ₀ n) (u := M.coef2 n)
    (Y := M.Δ3 n) (M.coef2m n) (M.Δ3m n) t
  simpa [cf, Δ2, dotProduct, W2, sqnorm, pow_two, μ₁] using h

lemma conditional1 :
    ConditionalNormalCF M.μ₂ M.Δ1 (fun n z => M.Δ2 n z.1 + M.Δ3 n z.1.1)
      (fun n z => M.V1 n z.1) := by
  intro n t
  have hF (f : M.Ω₁ n → ℂ) : (∫ z : M.Ω₂ n, f z.1 ∂M.μ₂ n) = ∫ z, f z ∂M.μ₁ n := by
    unfold μ₂
    simpa using integral_fun_fst (ν := stdGaussian (Fin (M.r n))) f
  rw [hF (fun z => cexpR t (M.Δ2 n z + M.Δ3 n z.1) * normalCF (M.V1 n z) t)]
  have h := integral_conditional_normal (μ := M.μ₁ n) (u := M.coef1 n)
    (Y := fun z => M.Δ2 n z + M.Δ3 n z.1) (M.coef1m n)
    ((M.Δ2m n).add ((M.Δ3m n).comp measurable_fst)) t
  simpa [μ₂, Δ1, dotProduct, V1, sqnorm, pow_two] using h

lemma traceKlim : PConv M.μ₀ (fun n z => (M.K n z).trace/(M.p n:ℝ)) (f2 M.κ M.c₁) := by
  have h (k : ℝ) (hk : 0 < k) := (marchenkoPastur_resolvent M.r M.p M.c₁ k M.rinf M.ppos M.hc₁ hk M.aspect).1
  have h' := ridgeVar_limit M.r M.p M.hk M.hc₁ (fun n => normTraceLinear (M.p n))
    (fun n A hA => traceLinear_positive A hA) (b := 1) (fun k hk => by
      simpa [normTraceLinear, div_eq_mul_inv, mul_comm] using h k hk)
  have h'' := pconv_snd (μ := M.qLaw) (fun n =>
    (measurable_trace.comp ((measurable_ridgeVar M.κ).comp measurable_sampleGram)).div_const (M.p n:ℝ)) (by
      simpa [normTraceLinear, div_eq_mul_inv, mul_comm] using h')
  exact h''

lemma betaKlim : PConv M.μ₀ (fun n z => bil (M.β n) (M.K n z) (M.β n)) (f2 M.κ M.c₁*M.b) := by
  have h := ridgeVar_limit M.r M.p M.hk M.hc₁ (fun n => bilLinear (M.β n))
    (fun n A hA => bil_nonneg hA (M.β n)) (fun k hk =>
      quadratic_resolvent_limit M.r M.p M.c₁ k M.rinf M.ppos M.hc₁ hk M.aspect M.β M.beta_norm)
  exact pconv_snd (μ := M.qLaw) (fun n => measurable_bil.comp
    (measurable_const.prodMk (((measurable_ridgeVar M.κ).comp measurable_sampleGram).prodMk measurable_const))) h

def V2 (n : ℕ) (z : M.Ω₀ n) : ℝ :=
  M.αN n * (M.cN n)^2 *
    (bil (M.β n) (M.K n z) (M.β n) +
      M.Q n z * ((M.p n:ℝ)/(M.N n:ℝ)) * ((M.K n z).trace/(M.p n:ℝ)))
def V3 (n : ℕ) (z : M.Ω₀ n) : ℝ :=
  M.αN n * (M.cN n)^2 *
    (bil (M.β n) (M.K n z) (M.β n) +
      M.F * ((M.p n:ℝ)/(M.N n:ℝ)) * ((M.K n z).trace/(M.p n:ℝ)))

lemma V2m (n) : Measurable (M.V2 n) := by
  unfold V2
  exact measurable_const.mul ((measurable_bil.comp (measurable_const.prodMk
    ((M.Km n).prodMk measurable_const))).add (((M.Qm n).mul_const _).mul
      ((measurable_trace.comp (M.Km n)).div_const _)))
lemma V3m (n) : Measurable (M.V3 n) := by
  unfold V3
  exact measurable_const.mul ((measurable_bil.comp (measurable_const.prodMk
    ((M.Km n).prodMk measurable_const))).add (measurable_const.mul
      ((measurable_trace.comp (M.Km n)).div_const _)))

/-- B.1: the two terms involving centered OLS errors vanish in probability. -/
lemma lemma_B1 : PConv M.μ₁ (fun n z => M.V1 n z - M.V2 n z.1) 0 := by
  obtain ⟨C,hC⟩ := bounded_of_tendsto M.beta_norm
  have hC0 := le_trans (sqnorm_nonneg (M.β 0)) (hC 0)
  have hnoise := gaussian_noise_concentration (μ := M.μ₀) M.N M.p M.Npos M.Ninvlim M.pNlim M.K M.Km M.β
    (L := 1/(4*M.κ)) (U := C) (by positivity [M.hk]) hC0
    (fun n z => ridgeVar_psd (sampleGram_psd z.2) M.hk)
    (fun n z => ridgeVar_bound (sampleGram_psd z.2) M.hk) hC
  have hq := pconv_fst (ν := fun n => stdGaussian (Fin (M.p n))) M.Qm M.Qlim
  have hcross := pconv_mul (pconv_mul (pconv_const M.μ₁ (a := 2)) (pconv_sqrt hq)) hnoise.1
  have hquad := pconv_mul hq hnoise.2
  have ha := pconv_deterministic M.μ₁ (M.αlim.mul (M.cnlim.pow 2))
  have hh := pconv_mul ha (pconv_add hcross hquad)
  convert hh using 1
  · funext n z
    rw [V1_formula]
    unfold V2 betaHat
    have hsym : (M.K n z.1)ᵀ = M.K n z.1 := real_hermitian_symm (ridgeVar_psd (sampleGram_psd z.1.2) M.hk).isHermitian
    let a := Real.sqrt (M.Q n z.1/(M.N n:ℝ))
    have ha2 : a^2 = M.Q n z.1/(M.N n:ℝ) := Real.sq_sqrt (show 0 ≤ M.Q n z.1/(M.N n:ℝ) from div_nonneg (le_max_left _ _) (by positivity))
    have ha' : a = Real.sqrt (M.Q n z.1) * (Real.sqrt (M.N n:ℝ))⁻¹ := by
      unfold a
      rw [Real.sqrt_div (show 0 ≤ M.Q n z.1 from le_max_left _ _), div_eq_mul_inv]
    change M.αN n * M.cN n^2 * bil (M.β n + a • z.2) _ (M.β n + a • z.2) - _ = _
    rw [bil_add_vec]
    have he (x y : Vec (M.p n)) (s t : ℝ) :
      bil (s • x) (M.K n z.1) (t • y) = s*t*bil x (M.K n z.1) y := bil_smul_vec _ _ _ _ _
    have he1 : bil (M.β n) (M.K n z.1) (a • z.2) = a * bil (M.β n) (M.K n z.1) z.2 := by
      simp [bil, mulVec_smul, dotProduct_smul]
    have he2 : bil (a • z.2) (M.K n z.1) (M.β n) = a * bil (M.β n) (M.K n z.1) z.2 := by
      rw [bil_symm hsym, he1]
    rw [he1, he2, he, ← pow_two, ha2, ha']
    field_simp [show (M.N n:ℝ) ≠ 0 by exact_mod_cast (M.Npos n).ne', show (M.p n:ℝ) ≠ 0 by exact_mod_cast (M.ppos n).ne']
    ring
  · ring

/-- B.2: substitution of the limiting design precision. -/
lemma lemma_B2 : PConv M.μ₀ (fun n z => M.V2 n z - M.V3 n z) 0 := by
  have hq := pconv_sub M.Qlim (pconv_const M.μ₀ (a := M.F))
  have hh := pconv_mul (pconv_deterministic M.μ₀ (M.αlim.mul (M.cnlim.pow 2)))
    (pconv_mul (pconv_mul hq (pconv_deterministic M.μ₀ M.pNlim)) M.traceKlim)
  convert hh using 1
  · funext n z
    unfold V2 V3
    ring
  · ring

/-- B.3: the deterministic equivalents yield V4. -/
lemma lemma_B3 : PConv M.μ₀ M.V3 M.V4 := by
  have hh := pconv_mul (pconv_deterministic M.μ₀ (M.αlim.mul (M.cnlim.pow 2)))
    (pconv_add M.betaKlim (pconv_mul (pconv_mul (pconv_const M.μ₀ (a := M.F))
      (pconv_deterministic M.μ₀ M.pNlim)) M.traceKlim))
  convert hh using 1
  unfold V4 α
  field_simp [show 1-M.c₂ ≠ 0 by linarith [M.hc₂.2]]
  ring

lemma V1lim : PConv M.μ₁ M.V1 M.V4 := by
  have h23 := pconv_add M.lemma_B2 M.lemma_B3
  have hv2 : PConv M.μ₀ M.V2 M.V4 := by
    convert h23 using 1
    · funext n z; ring
    · ring
  have h := pconv_add M.lemma_B1 (pconv_fst (ν := fun n => stdGaussian (Fin (M.p n))) M.V2m hv2)
  convert h using 1
  · funext n z; ring
  · ring

lemma signal_norm_formula (n) (z : M.Ω₀ n) :
    sqnorm (M.signal n z) = sqnorm (M.θ n) -
      2*M.κ*bil (M.θ n) (M.G n z) (M.θ n) +
      M.κ^2*bil (M.θ n) (M.G n z*M.G n z) (M.θ n) := by
  have hG : (M.G n z)ᵀ = M.G n z := resolvent_symm (sampleGram_psd z.2) M.hk
  have hsq : (M.G n z *ᵥ M.θ n) ⬝ᵥ (M.G n z *ᵥ M.θ n) =
      bil (M.θ n) (M.G n z*M.G n z) (M.θ n) := by
    change sqnorm (M.G n z *ᵥ M.θ n) = _
    rw [sqnorm_mulVec, hG]
  unfold signal sqnorm
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (M.G n z *ᵥ M.θ n), hsq]
  unfold bil
  ring

/-- B.4: conditional variance of the OLS contribution. -/
lemma W2lim : PConv M.μ₀ M.W2 M.W4 := by
  have hQ (k : ℝ) (hk : 0 < k) :=
    quadratic_resolvent_limit M.r M.p M.c₁ k M.rinf M.ppos M.hc₁ hk M.aspect M.θ M.theta_norm
  have hG := pconv_snd (μ := M.qLaw) (fun n => measurable_bil.comp
    (measurable_const.prodMk (((measurable_resolvent M.κ).comp measurable_sampleGram).prodMk measurable_const))) (hQ M.κ M.hk)
  have hSq := resolvent_square_limit M.r M.p M.hk M.hc₁ (fun n => bilLinear (M.θ n))
    (fun n A hA => bil_nonneg hA (M.θ n)) hQ
  have hSq' := pconv_snd (μ := M.qLaw) (fun n => measurable_bil.comp
    (measurable_const.prodMk ((measurable_mat_mul.comp
      (((measurable_resolvent M.κ).comp measurable_sampleGram).prodMk
        ((measurable_resolvent M.κ).comp measurable_sampleGram))).prodMk measurable_const))) hSq
  have hS := pconv_add (pconv_sub (pconv_deterministic M.μ₀ M.theta_norm)
    (pconv_mul (pconv_const M.μ₀ (a := 2*M.κ)) hG))
    (pconv_mul (pconv_const M.μ₀ (a := M.κ^2)) hSq')
  have hh := pconv_mul (pconv_mul (pconv_deterministic M.μ₀ (M.cnlim.pow 2)) M.Qlim) hS
  convert hh using 1
  · funext n z
    rw [W2_formula, signal_norm_formula]
    rfl
  · unfold W4
    ring

/-- B.5: centered resolvent bilinear form, with fold-to-mediator normalization. -/
lemma lemma_B5 : GaussianLimit M.μ₀ M.Δ3 M.V := by
  have h := bilinear_resolvent_CLT M.r M.p M.κ M.c₁ M.b M.t M.g M.rinf M.rpos M.ppos
    M.hk M.hc₁ M.hb M.ht M.aspect M.β M.θ M.beta_norm M.theta_norm M.overlap
  have hpos : 0 < M.c₁*(1-M.c₂) := mul_pos M.hc₁ (by linarith [M.hc₂.2])
  have hcoef : Tendsto (fun n => -M.κ*M.cN n*(Real.sqrt ((M.p n:ℝ)/(M.N n:ℝ)))⁻¹) atTop
      (𝓝 (-M.κ*M.cB*(Real.sqrt (M.c₁*(1-M.c₂)))⁻¹)) :=
    ((M.cnlim.const_mul (-M.κ)).mul (M.pNlim.sqrt.inv₀ (Real.sqrt_ne_zero'.mpr hpos)))
  have h' := h.scale hcoef
  have hm (n : ℕ) : Measurable (fun E : Mat (M.r n) (M.p n) =>
      -M.κ * M.cN n * (Real.sqrt ((M.p n:ℝ)/(M.N n:ℝ)))⁻¹ *
        (Real.sqrt (M.p n:ℝ) * (bil (M.β n) (resolvent (sampleGram E) M.κ) (M.θ n) -
          f1n (M.r n) (M.p n) M.κ * (M.β n ⬝ᵥ M.θ n)))) := by
    have hh : Measurable (fun E : Mat (M.r n) (M.p n) =>
        bil (M.β n) (resolvent (sampleGram E) M.κ) (M.θ n)) :=
      measurable_bil.comp (measurable_const.prodMk
        (((measurable_resolvent M.κ).comp measurable_sampleGram).prodMk measurable_const))
    exact measurable_const.mul (measurable_const.mul (hh.sub_const _))
  have h'' := h'.snd (μ := M.qLaw) hm
  convert h'' using 1
  · funext n z
    have hd := biasN_denom_pos (M.rpos n) (M.ppos n) M.hk
    have hn : 0 < (M.N n:ℝ) := by exact_mod_cast M.Npos n
    have hp : 0 < (M.p n:ℝ) := by exact_mod_cast M.ppos n
    have hnp : Real.sqrt (M.N n:ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn
    have hpp : Real.sqrt (M.p n:ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hp
    unfold Δ3 signal gamma cN biasN G bil
    rw [dotProduct_sub, dotProduct_smul, Real.sqrt_div hp.le]
    simp only [smul_eq_mul]
    field_simp [hd.ne', hnp, hpp]
    ring
  · unfold V
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
    ring

/-- Theorem 3.1 in the exact residual-coordinate sampling experiment.
    The original sample representation is linked to this result in Mediation.lean. -/
theorem reduced_Theorem3_1 :
    GaussianLimit M.μ₂ (fun n z => Real.sqrt (2*(M.N n:ℝ))*(M.gammaHat n z-M.gamma n)) (2*M.σ2) := by
  have h3 := M.lemma_B5.fst (ν := fun n => stdGaussian (Fin (M.p n))) M.Δ3m
  have h3' := h3.fst (ν := fun n => stdGaussian (Fin (M.r n))) ((fun n => (M.Δ3m n).comp measurable_fst))
  have hw := pconv_fst (ν := fun n => stdGaussian (Fin (M.p n))) M.W2m M.W2lim
  have hw' := pconv_fst (ν := fun n => stdGaussian (Fin (M.r n))) (fun n => (M.W2m n).comp measurable_fst) hw
  have h23 := conditional_gaussian_add M.conditional2 hw'
    (fun n => (M.W2m n).comp (measurable_fst.comp measurable_fst))
    (fun n z => sqnorm_nonneg _) (fun n => (M.Δ3m n).comp (measurable_fst.comp measurable_fst)) h3'
  have hv := pconv_fst (ν := fun n => stdGaussian (Fin (M.r n))) M.V1m M.V1lim
  have hall := conditional_gaussian_add M.conditional1 hv
    (fun n => (M.V1m n).comp measurable_fst) (fun n z => sqnorm_nonneg _)
    (fun n => ((M.Δ2m n).comp measurable_fst).add ((M.Δ3m n).comp (measurable_fst.comp measurable_fst))) h23
  have hscale := hall.scale (a := fun _ => Real.sqrt 2) tendsto_const_nhds
  convert hscale using 1
  · funext n z
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), mul_assoc, decomposition]
  · unfold σ2
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring

end ReducedModel
end Mediation
