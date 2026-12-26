import MediationModel
import MediationRegression
import MediationGaussian

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology BigOperators ENNReal Real Matrix

noncomputable section
namespace Mediation

set_option maxHeartbeats 1500000

/-- The triangular-array model on the two independent folds, with the first
    column of B the exposure, as in (2.1)-(2.4) and Assumptions 1-4.
    Outcome noise is standardized to variance one as in Remark 2.2. -/
structure PaperModel where
  N : ℕ → ℕ
  p : ℕ → ℕ
  q : ℕ → ℕ
  Ninf : Tendsto N atTop atTop
  qpos : ∀ n, 0 < q n
  qlt : ∀ n, q n < N n
  ppos : ∀ n, 0 < p n
  c₁ : ℝ
  c₂ : ℝ
  κ : ℝ
  τ : ℝ
  b : ℝ
  t : ℝ
  g : ℝ
  a₀ : ℝ
  b₀ : ℝ
  hc₁ : 0 < c₁
  hc₂ : 0 < c₂ ∧ c₂ < 1
  tune : 0 < a₀ ∧ a₀ < b₀ ∧ a₀ ≤ κ ∧ κ ≤ b₀
  hτ : 0 < τ
  hb : 0 < b
  ht : 0 < t
  aspect : Tendsto (fun n => (p n:ℝ)/((N n-q n:ℕ):ℝ)) atTop (𝓝 c₁)
  covar_aspect : Tendsto (fun n => (q n:ℝ)/(N n:ℝ)) atTop (𝓝 c₂)
  rowLaw : ∀ n, Measure (Vec (q n))
  rowProb : ∀ n, IsProbabilityMeasure (rowLaw n)
  rowMean : ∀ n j, ∫ x, x j ∂rowLaw n = 0
  rowSecond : ∀ n j, Integrable (fun x => (x j)^2) (rowLaw n)
  spectral : ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ ∀ n,
    let Sigma : Mat (q n) (q n) := fun i j => ∫ x, x i*x j ∂rowLaw n
    (Sigma - lo • 1).PosSemidef ∧ (hi • 1 - Sigma).PosSemidef
  population_limit : Tendsto (fun n =>
    let Sigma : Mat (q n) (q n) := fun i j => ∫ x, x i*x j ∂rowLaw n
    let e : Vec (q n) := Pi.single ⟨0,qpos n⟩ 1
    bil e Sigma⁻¹ e) atTop (𝓝 τ)
  sample_precision : PConv
    (fun n => (Measure.pi (fun _ : Fin (N n) => rowLaw n) : Measure (Mat (N n) (q n))))
    (fun n B =>
      let e : Vec (q n) := Pi.single ⟨0,qpos n⟩ 1
      let Sigma : Mat (q n) (q n) := fun i j => ∫ x, x i*x j ∂rowLaw n
      (N n:ℝ)*bil e (gram B)⁻¹ e - bil e Sigma⁻¹ e/(1-c₂)) 0
  rank_event : Tendsto (fun n =>
    (Measure.pi (fun _ : Fin (N n) => rowLaw n) : Measure (Mat (N n) (q n)))
      {B | ¬fullRank B}) atTop (𝓝 0)
  ρ : ∀ n, Mat (p n) (q n)
  θ : ∀ n, Vec (p n)
  θB : ∀ n, Vec (q n)
  beta_norm : Tendsto (fun n => sqnorm (ρ n *ᵥ (Pi.single ⟨0,qpos n⟩ 1 : Vec (q n)))) atTop (𝓝 b)
  theta_norm : Tendsto (fun n => sqnorm (θ n)) atTop (𝓝 t)
  overlap : Tendsto (fun n => (ρ n *ᵥ (Pi.single ⟨0,qpos n⟩ 1 : Vec (q n))) ⬝ᵥ θ n) atTop (𝓝 g)

namespace PaperModel
variable (P : PaperModel)
def r (n : ℕ) := P.N n - P.q n
def e (n : ℕ) : Vec (P.q n) := Pi.single ⟨0,P.qpos n⟩ 1
def β (n : ℕ) : Vec (P.p n) := P.ρ n *ᵥ P.e n
def designLaw (n : ℕ) : Measure (Mat (P.N n) (P.q n)) := Measure.pi (fun _ => P.rowLaw n)
instance rowprob (n) : IsProbabilityMeasure (P.rowLaw n) := P.rowProb n
instance designprob (n) : IsProbabilityMeasure (P.designLaw n) := by
  letI (i : Fin (P.N n)) : IsProbabilityMeasure (P.rowLaw n) := P.rowProb n
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin (P.N n) => P.rowLaw n))
  infer_instance

def Qraw (n : ℕ) (B : Mat (P.N n) (P.q n)) : ℝ :=
  (P.N n:ℝ)*bil (P.e n) (gram B)⁻¹ (P.e n)
def Qlaw (n : ℕ) : Measure ℝ := (P.designLaw n).map (P.Qraw n)
lemma Qrawm (n) : Measurable (P.Qraw n) := by
  unfold Qraw
  exact measurable_const.mul (measurable_bil.comp (measurable_const.prodMk
    ((measurable_mat_inv.comp measurable_gram).prodMk measurable_const)))
instance (n) : IsProbabilityMeasure (P.Qlaw n) := Measure.isProbabilityMeasure_map (P.Qrawm n).aemeasurable
lemma Qraw_nonneg (n) (B) : 0 ≤ P.Qraw n B :=
  mul_nonneg (by positivity) (bil_nonneg (gram_psd B).inv (P.e n))

lemma reslim : Tendsto (fun n => (P.r n:ℝ)/(P.N n:ℝ)) atTop (𝓝 (1-P.c₂)) := by
  convert tendsto_const_nhds.sub P.covar_aspect using 1
  funext n
  rw [r, Nat.cast_sub (P.qlt n).le, sub_div, div_self (by exact_mod_cast (Nat.zero_lt_of_lt (P.qlt n)).ne' : (P.N n:ℝ) ≠ 0)]

lemma Qlim : PConv P.Qlaw (fun _ q => q) (P.τ/(1-P.c₂)) := by
  have h := pconv_add P.sample_precision (pconv_deterministic P.designLaw (P.population_limit.div_const (1-P.c₂)))
  have hh : PConv P.designLaw P.Qraw (P.τ/(1-P.c₂)) := by
    convert h using 1
    · funext n B; unfold Qraw e; ring
    · ring
  intro ε hε
  convert hh ε hε using 1
  funext n
  unfold Qlaw
  rw [Measure.map_apply (P.Qrawm n) (measurableSet_le measurable_const (by fun_prop))]
  rfl

def reduced : ReducedModel where
  N := P.N
  r := P.r
  p := P.p
  Npos n := Nat.zero_lt_of_lt (P.qlt n)
  rpos n := Nat.sub_pos_of_lt (P.qlt n)
  ppos := P.ppos
  Ninf := P.Ninf
  rinf := aspect_p_inf P.N P.r P.Ninf (fun n => Nat.zero_lt_of_lt (P.qlt n)) (by linarith [P.hc₂.2]) P.reslim
  c₁ := P.c₁
  c₂ := P.c₂
  κ := P.κ
  F := P.τ/(1-P.c₂)
  b := P.b
  t := P.t
  g := P.g
  hc₁ := P.hc₁
  hc₂ := P.hc₂
  hk := lt_of_lt_of_le P.tune.1 P.tune.2.2.1
  hF := div_pos P.hτ (by linarith [P.hc₂.2])
  hb := P.hb
  ht := P.ht
  aspect := P.aspect
  residual := P.reslim
  β := P.β
  θ := P.θ
  beta_norm := P.beta_norm
  theta_norm := P.theta_norm
  overlap := P.overlap
  qLaw := P.Qlaw
  qProb := fun _ => inferInstance
  qNonneg := by
    intro n
    exact (ae_map_iff (μ := P.designLaw n) (P.Qrawm n).aemeasurable (p := fun q : ℝ => 0 ≤ q) (measurableSet_le measurable_const measurable_id)).2
      (ae_of_all _ (P.Qraw_nonneg n))
  qLimit := P.Qlim

abbrev Design (n : ℕ) := Mat (P.N n) (P.q n) × Mat (P.N n) (P.q n)
abbrev Raw₀ (n : ℕ) := P.Design n × Mat (P.N n) (P.p n)
abbrev Raw₁ (n : ℕ) := P.Raw₀ n × Mat (P.N n) (P.p n)
abbrev Raw (n : ℕ) := P.Raw₁ n × Vec (P.N n)

def designs (n : ℕ) : Measure (P.Design n) := (P.designLaw n).prod (P.designLaw n)
def raw₀Law (n : ℕ) : Measure (P.Raw₀ n) := (P.designs n).prod (stdMatrix (P.N n) (P.p n))
def raw₁Law (n : ℕ) : Measure (P.Raw₁ n) := (P.raw₀Law n).prod (stdMatrix (P.N n) (P.p n))
def rawLaw (n : ℕ) : Measure (P.Raw n) := (P.raw₁Law n).prod (stdGaussian (Fin (P.N n)))
instance (n) : IsProbabilityMeasure (P.designs n) := by unfold designs; infer_instance
instance (n) : IsProbabilityMeasure (P.raw₀Law n) := by unfold raw₀Law; infer_instance
instance (n) : IsProbabilityMeasure (P.raw₁Law n) := by unfold raw₁Law; infer_instance
instance (n) : IsProbabilityMeasure (P.rawLaw n) := by unfold rawLaw; infer_instance

def good (n) (z : P.Design n) : Prop := fullRank z.1 ∧ fullRank z.2
instance (n) (z : P.Design n) : Decidable (P.good n z) := Classical.propDecidable _

lemma measurable_fullRank (n) : MeasurableSet {B : Mat (P.N n) (P.q n) | fullRank B} := by
  simp only [fullRank, isUnit_iff_ne_zero]
  exact (measurableSet_eq_fun (continuous_id.matrix_det.measurable.comp measurable_gram) measurable_const).compl

lemma goodm (n) : MeasurableSet {z : P.Design n | P.good n z} :=
  ((P.measurable_fullRank n).preimage measurable_fst).inter ((P.measurable_fullRank n).preimage measurable_snd)

lemma badlim : Tendsto (fun n => P.designs n {z | ¬P.good n z}) atTop (𝓝 0) := by
  have hle (n) : P.designs n {z | ¬P.good n z} ≤
      2 * P.designLaw n {B | ¬fullRank B} := by
    have hm : MeasurableSet {B : Mat (P.N n) (P.q n) | ¬fullRank B} := (P.measurable_fullRank n).compl
    have hEq : {z : P.Design n | ¬P.good n z} =
        Prod.fst ⁻¹' {B | ¬fullRank B} ∪ Prod.snd ⁻¹' {B | ¬fullRank B} := by
      ext z
      simp only [good, mem_setOf_eq, mem_union, mem_preimage]
      tauto
    rw [hEq]
    apply (measure_union_le _ _).trans
    rw [← Measure.map_apply measurable_fst hm, ← Measure.map_apply measurable_snd hm]
    simp [designs, two_mul]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [two_mul] using P.rank_event.add P.rank_event) (fun _ => zero_le _) hle

/-- Algorithm 1: actual sample estimators (3.1), (3.5), (3.7),
    with zero estimator on the complementary rank event. -/
def gammaHat (n : ℕ) (z : P.Raw n) : ℝ :=
  let Ba := z.1.1.1.1
  let Bb := z.1.1.1.2
  let Ea := z.1.1.2
  let Eb := z.1.2
  let Da := z.2
  let Ma := Ba * (P.ρ n)ᵀ + Ea
  let Mb := Bb * (P.ρ n)ᵀ + Eb
  let Ya := Ba *ᵥ P.θB n + Ma *ᵥ P.θ n + Da
  if P.good n (Ba,Bb) then
    olsBeta Bb Mb (P.e n) ⬝ᵥ
      (biasN (P.r n) (P.p n) P.κ • partialRidge Ba Ma Ya ((P.r n:ℝ)*P.κ))
  else 0

def gamma (n : ℕ) : ℝ := P.β n ⬝ᵥ P.θ n

lemma ols_precision_norm (n) {B : Mat (P.N n) (P.q n)} (hB : fullRank B) :
    sqnorm (B *ᵥ ((gram B)⁻¹ *ᵥ P.e n)) = bil (P.e n) (gram B)⁻¹ (P.e n) := by
  rw [sqnorm_mulVec]
  change bil ((gram B)⁻¹ *ᵥ P.e n) (gram B) ((gram B)⁻¹ *ᵥ P.e n) = _
  unfold bil
  rw [mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec, dotProduct_comm]

lemma gammaHat_frame (n) (B : P.Design n) (hB : P.good n B) (U : Mat (P.N n) (P.r n))
    (hU : U * Uᵀ = projection B.1) (Ea Eb : Mat (P.N n) (P.p n)) (Da : Vec (P.N n)) :
    P.gammaHat n (((B,Ea),Eb),Da) =
      (P.β n + Ebᵀ *ᵥ (B.2 *ᵥ ((gram B.2)⁻¹ *ᵥ P.e n))) ⬝ᵥ
        (biasN (P.r n) (P.p n) P.κ •
          (P.θ n - P.κ • (resolvent (sampleGram (Uᵀ*Ea)) P.κ *ᵥ P.θ n) +
            (P.r n:ℝ)⁻¹ • (resolvent (sampleGram (Uᵀ*Ea)) P.κ *ᵥ
              ((Uᵀ*Ea)ᵀ *ᵥ (Uᵀ *ᵥ Da))))) := by
  simp only [gammaHat, hB, if_pos]
  have hk : 0 < P.κ := P.reduced.hk
  have hr : 0 < P.r n := P.reduced.rpos n
  rw [ols_structural hB.2, partialRidge_residual hB.1, partialRidge_frame _ _ hU,
    ridge_shrinkage (Uᵀ*Ea) (P.θ n) (Uᵀ *ᵥ Da) hk hr]
  rfl


lemma gammaHatm (n) : Measurable (P.gammaHat n) := by
  let Ba : P.Raw n → Mat (P.N n) (P.q n) := fun z => z.1.1.1.1
  let Bb : P.Raw n → Mat (P.N n) (P.q n) := fun z => z.1.1.1.2
  let Ea : P.Raw n → Mat (P.N n) (P.p n) := fun z => z.1.1.2
  let Eb : P.Raw n → Mat (P.N n) (P.p n) := fun z => z.1.2
  let Da : P.Raw n → Vec (P.N n) := fun z => z.2
  let Ma := fun z => Ba z * (P.ρ n)ᵀ + Ea z
  let Mb := fun z => Bb z * (P.ρ n)ᵀ + Eb z
  let Ya := fun z => Ba z *ᵥ P.θB n + Ma z *ᵥ P.θ n + Da z
  have hBa : Measurable Ba := by unfold Ba; fun_prop
  have hBb : Measurable Bb := by unfold Bb; fun_prop
  have hEa : Measurable Ea := by unfold Ea; fun_prop
  have hEb : Measurable Eb := by unfold Eb; fun_prop
  have hDa : Measurable Da := by unfold Da; fun_prop
  have hMa : Measurable Ma := measurable_mat_add.comp ((measurable_mat_mul.comp
    (hBa.prodMk measurable_const)).prodMk hEa)
  have hMb : Measurable Mb := measurable_mat_add.comp ((measurable_mat_mul.comp
    (hBb.prodMk measurable_const)).prodMk hEb)
  have hYa : Measurable Ya := ((measurable_mulVec.comp (hBa.prodMk measurable_const)).add
    (measurable_mulVec.comp (hMa.prodMk measurable_const))).add hDa
  have hProj : Measurable (fun z => projection (Ba z)) := by
    unfold projection
    exact measurable_mat_sub.comp (measurable_const.prodMk (measurable_mat_mul.comp
      ((measurable_mat_mul.comp (hBa.prodMk (measurable_mat_inv.comp (measurable_gram.comp hBa)))).prodMk
        (measurable_mat_transpose.comp hBa))))
  have hA : Measurable (fun z => (Ma z)ᵀ * projection (Ba z)) :=
    measurable_mat_mul.comp ((measurable_mat_transpose.comp hMa).prodMk hProj)
  have hθ : Measurable (fun z => partialRidge (Ba z) (Ma z) (Ya z) ((P.r n:ℝ)*P.κ)) := by
    unfold partialRidge
    exact measurable_mulVec.comp ((measurable_mat_inv.comp (measurable_mat_add.comp
      ((measurable_mat_mul.comp (hA.prodMk hMa)).prodMk measurable_const))).prodMk
      (measurable_mulVec.comp (hA.prodMk hYa)))
  have hβ : Measurable (fun z => olsBeta (Bb z) (Mb z) (P.e n)) := by
    unfold olsBeta
    exact measurable_mulVec.comp ((measurable_mat_mul.comp ((measurable_mat_mul.comp
      ((measurable_mat_transpose.comp hMb).prodMk hBb)).prodMk (measurable_mat_inv.comp
        (measurable_gram.comp hBb)))).prodMk measurable_const)
  change Measurable (fun z => if P.good n z.1.1.1 then
    olsBeta (Bb z) (Mb z) (P.e n) ⬝ᵥ
      (biasN (P.r n) (P.p n) P.κ • partialRidge (Ba z) (Ma z) (Ya z) ((P.r n:ℝ)*P.κ))
    else 0)
  exact Measurable.ite ((P.goodm n).preimage (measurable_fst.comp (measurable_fst.comp measurable_fst)))
    (measurable_dotProduct.comp (hβ.prodMk (hθ.const_smul (biasN (P.r n) (P.p n) P.κ)))) measurable_const

def rawStatistic (n) (z : P.Raw n) : ℝ :=
  Real.sqrt (2*(P.N n:ℝ))*(P.gammaHat n z-P.gamma n)

def redStatistic (n) (z : P.reduced.Ω₂ n) : ℝ :=
  Real.sqrt (2*(P.N n:ℝ))*(P.reduced.gammaHat n z-P.gamma n)

lemma rawStatisticm (n) : Measurable (P.rawStatistic n) :=
  measurable_const.mul ((P.gammaHatm n).sub_const _)

lemma redStatisticm (n) : Measurable (P.redStatistic n) :=
  measurable_const.mul ((P.reduced.gammaHatm n).sub_const _)

end PaperModel
end Mediation
