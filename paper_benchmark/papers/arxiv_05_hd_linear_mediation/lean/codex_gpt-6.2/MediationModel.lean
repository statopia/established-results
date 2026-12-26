import MediationFluctuation

open MeasureTheory ProbabilityTheory Filter Matrix Set
open scoped Topology BigOperators ENNReal Real Matrix

noncomputable section
namespace Mediation

/-- The distribution after conditioning on the two designs and rotating the
    residualized regression onto its residual degrees of freedom. -/
structure ReducedModel where
  N : ℕ → ℕ
  r : ℕ → ℕ
  p : ℕ → ℕ
  Npos : ∀ n, 0 < N n
  rpos : ∀ n, 0 < r n
  ppos : ∀ n, 0 < p n
  Ninf : Tendsto N atTop atTop
  rinf : Tendsto r atTop atTop
  c₁ : ℝ
  c₂ : ℝ
  κ : ℝ
  F : ℝ
  b : ℝ
  t : ℝ
  g : ℝ
  hc₁ : 0 < c₁
  hc₂ : 0 < c₂ ∧ c₂ < 1
  hk : 0 < κ
  hF : 0 < F
  hb : 0 < b
  ht : 0 < t
  aspect : Tendsto (fun n => (p n:ℝ)/(r n:ℝ)) atTop (𝓝 c₁)
  residual : Tendsto (fun n => (r n:ℝ)/(N n:ℝ)) atTop (𝓝 (1-c₂))
  β : ∀ n, Vec (p n)
  θ : ∀ n, Vec (p n)
  beta_norm : Tendsto (fun n => sqnorm (β n)) atTop (𝓝 b)
  theta_norm : Tendsto (fun n => sqnorm (θ n)) atTop (𝓝 t)
  overlap : Tendsto (fun n => β n ⬝ᵥ θ n) atTop (𝓝 g)
  /- Distribution of the normalized exposure-direction inverse Gram. -/
  qLaw : ℕ → Measure ℝ
  qProb : ∀ n, IsProbabilityMeasure (qLaw n)
  qNonneg : ∀ n, ∀ᵐ q ∂qLaw n, 0 ≤ q
  qLimit : PConv qLaw (fun _ q => q) F

namespace ReducedModel
variable (M : ReducedModel)
instance qprob (n : ℕ) : IsProbabilityMeasure (M.qLaw n) := M.qProb n

abbrev Ω₀ (n : ℕ) := ℝ × Mat (M.r n) (M.p n)
abbrev Ω₁ (n : ℕ) := M.Ω₀ n × Vec (M.p n)
abbrev Ω₂ (n : ℕ) := M.Ω₁ n × Vec (M.r n)


def μ₀ (n : ℕ) : Measure (M.Ω₀ n) := (M.qLaw n).prod (stdMatrix (M.r n) (M.p n))
def μ₁ (n : ℕ) : Measure (M.Ω₁ n) := (M.μ₀ n).prod (stdGaussian (Fin (M.p n)))
def μ₂ (n : ℕ) : Measure (M.Ω₂ n) := (M.μ₁ n).prod (stdGaussian (Fin (M.r n)))
instance (n : ℕ) : IsProbabilityMeasure (M.μ₀ n) := by unfold μ₀; infer_instance
instance (n : ℕ) : IsProbabilityMeasure (M.μ₁ n) := by unfold μ₁; infer_instance
instance (n : ℕ) : IsProbabilityMeasure (M.μ₂ n) := by unfold μ₂; infer_instance

def G (n : ℕ) (z : M.Ω₀ n) : Mat (M.p n) (M.p n) := resolvent (sampleGram z.2) M.κ
def K (n : ℕ) (z : M.Ω₀ n) : Mat (M.p n) (M.p n) := ridgeVar (sampleGram z.2) M.κ
def cN (n : ℕ) := biasN (M.r n) (M.p n) M.κ
def cB : ℝ := biasLimit M.κ M.c₁
def α : ℝ := (1-M.c₂)⁻¹
def αN (n : ℕ) := (M.N n:ℝ)/(M.r n:ℝ)
def signal (n : ℕ) (z : M.Ω₀ n) := M.θ n - M.κ • (M.G n z *ᵥ M.θ n)
def Q (n : ℕ) (z : M.Ω₀ n) : ℝ := max 0 z.1
def betaHat (n : ℕ) (z : M.Ω₁ n) : Vec (M.p n) :=
  M.β n + Real.sqrt (M.Q n z.1 / (M.N n:ℝ)) • z.2

def gammaHat (n : ℕ) (z : M.Ω₂ n) : ℝ :=
  M.betaHat n z.1 ⬝ᵥ (M.cN n • (M.signal n z.1.1 +
    (M.r n:ℝ)⁻¹ • (M.G n z.1.1 *ᵥ (z.1.1.2ᵀ *ᵥ z.2))))

def gamma (n : ℕ) := M.β n ⬝ᵥ M.θ n

def Δ3 (n : ℕ) (z : M.Ω₀ n) : ℝ :=
  Real.sqrt (M.N n:ℝ) * (M.cN n * (M.β n ⬝ᵥ M.signal n z) - M.gamma n)

def coef2 (n : ℕ) (z : M.Ω₀ n) : Vec (M.p n) :=
  (Real.sqrt (M.N n:ℝ) * M.cN n * Real.sqrt (M.Q n z/(M.N n:ℝ))) • M.signal n z

def Δ2 (n : ℕ) (z : M.Ω₁ n) : ℝ := M.coef2 n z.1 ⬝ᵥ z.2

def coef1 (n : ℕ) (z : M.Ω₁ n) : Vec (M.r n) :=
  (Real.sqrt (M.N n:ℝ) * M.cN n * (M.r n:ℝ)⁻¹) •
    (z.1.2 *ᵥ (M.G n z.1 *ᵥ M.betaHat n z))

def Δ1 (n : ℕ) (z : M.Ω₂ n) : ℝ := M.coef1 n z.1 ⬝ᵥ z.2

def V1 (n : ℕ) (z : M.Ω₁ n) : ℝ := sqnorm (M.coef1 n z)
def W2 (n : ℕ) (z : M.Ω₀ n) : ℝ := sqnorm (M.coef2 n z)

def V4 : ℝ := M.cB^2 * f2 M.κ M.c₁ * (M.c₁*M.F + M.α*M.b)
def W4 : ℝ := M.cB^2 * (1-2*M.κ*f1 M.κ M.c₁-M.κ^2*deriv (fun k => f1 k M.c₁) M.κ) * M.F*M.t
def V : ℝ := M.κ^2*M.cB^2*(M.κ*f1 M.κ M.c₁)^4*h1 (-M.κ) M.c₁ *
  (M.g^2 + M.b*M.t) / (M.c₁*(1-M.c₂))

def σ2 := M.V4 + M.W4 + M.V

lemma Gm (n) : Measurable (M.G n) := (measurable_resolvent _).comp (measurable_sampleGram.comp measurable_snd)
lemma Km (n) : Measurable (M.K n) := (measurable_ridgeVar _).comp (measurable_sampleGram.comp measurable_snd)
lemma Qm (n) : Measurable (M.Q n) := measurable_const.max measurable_fst
lemma signalm (n) : Measurable (M.signal n) := by
  unfold signal
  apply measurable_const.sub
  have h : Measurable (fun z : M.Ω₀ n => M.G n z *ᵥ M.θ n) := measurable_mulVec.comp ((M.Gm n).prodMk measurable_const)
  exact h.const_smul M.κ
lemma betaHatm (n) : Measurable (M.betaHat n) := by
  unfold betaHat
  exact measurable_const.add ((((M.Qm n).comp measurable_fst).div_const _).sqrt.smul measurable_snd)
lemma coef2m (n) : Measurable (M.coef2 n) := by
  unfold coef2
  exact (measurable_const.mul ((M.Qm n).div_const _).sqrt).smul (M.signalm n)
lemma coef1m (n) : Measurable (M.coef1 n) := by
  unfold coef1
  have h : Measurable (fun z : M.Ω₁ n => z.1.2 *ᵥ (M.G n z.1 *ᵥ M.betaHat n z)) :=
    measurable_mulVec.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_mulVec.comp (((M.Gm n).comp measurable_fst).prodMk (M.betaHatm n))))
  exact h.const_smul (Real.sqrt (M.N n:ℝ)*M.cN n*(M.r n:ℝ)⁻¹)
lemma Δ3m (n) : Measurable (M.Δ3 n) := by
  unfold Δ3
  exact measurable_const.mul ((measurable_const.mul (measurable_dotProduct.comp
    (measurable_const.prodMk (M.signalm n)))).sub_const _)
lemma Δ2m (n) : Measurable (M.Δ2 n) := measurable_dotProduct.comp
  (((M.coef2m n).comp measurable_fst).prodMk measurable_snd)
lemma V1m (n) : Measurable (M.V1 n) := measurable_sqnorm.comp (M.coef1m n)
lemma W2m (n) : Measurable (M.W2 n) := measurable_sqnorm.comp (M.coef2m n)

lemma gammaHatm (n) : Measurable (M.gammaHat n) := by
  have hD : Measurable (fun z : M.Ω₂ n => z.1.1.2ᵀ *ᵥ z.2) :=
    measurable_mulVec.comp ((measurable_mat_transpose.comp
      (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd)
  have hNoise : Measurable (fun z : M.Ω₂ n => M.G n z.1.1 *ᵥ (z.1.1.2ᵀ *ᵥ z.2)) :=
    measurable_mulVec.comp (((M.Gm n).comp (measurable_fst.comp measurable_fst)).prodMk hD)
  have ht : Measurable (fun z : M.Ω₂ n => M.signal n z.1.1 +
      (M.r n:ℝ)⁻¹ • (M.G n z.1.1 *ᵥ (z.1.1.2ᵀ *ᵥ z.2))) :=
    ((M.signalm n).comp (measurable_fst.comp measurable_fst)).add (hNoise.const_smul ((M.r n:ℝ)⁻¹))
  exact measurable_dotProduct.comp (((M.betaHatm n).comp measurable_fst).prodMk (ht.const_smul (M.cN n)))

end ReducedModel
end Mediation
