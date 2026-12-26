import MediationKernel

open MeasureTheory ProbabilityTheory Filter Matrix Set
open scoped Topology BigOperators ENNReal Real Matrix

noncomputable section
namespace Mediation

def radialNorm (p : ℕ) : ℝ := Real.sqrt (1+2/(p:ℝ))

def radialLaw (p : ℕ) : Measure ℝ :=
  (stdGaussian (Fin p)).map (fun x => sqnorm x / Real.sqrt ((p:ℝ)^2+2*p))

/-- The finite system (D.3) in the identity-covariance Gaussian case.
    The positive solution is the restriction to the negative real axis of the
    deterministic system in [64]. -/
def finiteSystem (r p : ℕ) (κ g : ℝ) : Prop :=
  0 < g ∧ κ*g =
    ∫ x, x / (1 + ((p:ℝ)/(r:ℝ)/(κ*(1+g))) * x) ∂radialLaw p

/-- [64], deterministic-equivalent equations (existence of their positive branch). -/
axiom finite_system_solution (r p : ℕ) (κ : ℝ) (hr : 0 < r) (hp : 0 < p) (hk : 0 < κ) :
    ∃! g, finiteSystem r p κ g

def finiteG2 (r p : ℕ) (κ : ℝ) : ℝ :=
  if h : 0 < r ∧ 0 < p ∧ 0 < κ
  then Classical.choose (finite_system_solution r p κ h.1 h.2.1 h.2.2).exists
  else 0

lemma finiteG2_pos {r p : ℕ} {κ : ℝ} (hr : 0 < r) (hp : 0 < p) (hk : 0 < κ) :
    0 < finiteG2 r p κ := by
  rw [finiteG2, dif_pos ⟨hr,hp,hk⟩]
  exact (Classical.choose_spec (finite_system_solution r p κ hr hp hk).exists).1

def f1n (r p : ℕ) (κ : ℝ) : ℝ := (κ*(1+finiteG2 r p κ))⁻¹

def biasN (r p : ℕ) (κ : ℝ) : ℝ := (1-κ*f1n r p κ)⁻¹

lemma biasN_denom_pos {r p : ℕ} {κ : ℝ} (hr : 0 < r) (hp : 0 < p) (hk : 0 < κ) :
    0 < 1-κ*f1n r p κ := by
  have hg := finiteG2_pos hr hp hk
  unfold f1n
  have h : κ * (κ*(1+finiteG2 r p κ))⁻¹ = (1+finiteG2 r p κ)⁻¹ := by field_simp
  rw [h]
  have h : (1+finiteG2 r p κ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  linarith

/-- [64], Theorem 2.2: convergence of the finite deterministic-equivalent
    system to its limiting system, in the Gaussian identity-covariance case.
    The limiting equation is (D.3) with both radial and spectral laws collapsed
    to unit mass. -/
axiom finite_system_limit (r p : ℕ → ℕ) (κ c : ℝ)
    (hr : Tendsto r atTop atTop) (hrp : ∀ n, 0 < r n) (hp : ∀ n, 0 < p n)
    (hk : 0 < κ) (hc : 0 < c)
    (ha : Tendsto (fun n => (p n:ℝ)/(r n:ℝ)) atTop (𝓝 c)) :
    ∃ g : ℝ, 0 < g ∧ Tendsto (fun n => finiteG2 (r n) (p n) κ) atTop (𝓝 g) ∧
      κ*g = (1+c/(κ*(1+g)))⁻¹

lemma finite_center_convergence (r p : ℕ → ℕ) (κ c : ℝ)
    (hr : Tendsto r atTop atTop) (hrp : ∀ n, 0 < r n) (hp : ∀ n, 0 < p n)
    (hk : 0 < κ) (hc : 0 < c)
    (ha : Tendsto (fun n => (p n:ℝ)/(r n:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => f1n (r n) (p n) κ) atTop (𝓝 (f1 κ c)) := by
  obtain ⟨g,hg,hconv,he⟩ := finite_system_limit r p κ c hr hrp hp hk hc ha
  rw [← finite_limit_center_eq hk hc hg he]
  exact ((hconv.const_add 1).const_mul κ).inv₀ (by positivity)


lemma biasN_convergence (r p : ℕ → ℕ) (κ c : ℝ)
    (hr : Tendsto r atTop atTop) (hrp : ∀ n, 0 < r n) (hp : ∀ n, 0 < p n)
    (hk : 0 < κ) (hc : 0 < c)
    (ha : Tendsto (fun n => (p n:ℝ)/(r n:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => biasN (r n) (p n) κ) atTop (𝓝 (biasLimit κ c)) := by
  unfold biasN biasLimit
  exact (tendsto_const_nhds.sub ((finite_center_convergence r p κ c hr hrp hp hk hc ha).const_mul κ)).inv₀
    (by linarith [f1_mul_lt_one hk hc])

/-- [64], Theorem 2.3, specialized to Gaussian rows and identity population
    covariance, with two deterministic unit directions. The covariance is
    expressed using the two diagonal kernels of [64]. The sample matrix is
    scaled by (1+2/p)^(-1/2) as in [64]. -/
axiom elliptical_resolvent_fluctuation (r p : ℕ → ℕ) (κ c ρ : ℝ)
    (hr : Tendsto r atTop atTop) (hrp : ∀ n, 0 < r n) (hp : ∀ n, 0 < p n)
    (hk : 0 < κ) (hc : 0 < c)
    (ha : Tendsto (fun n => (p n:ℝ)/(r n:ℝ)) atTop (𝓝 c))
    (u v : ∀ n, Vec (p n))
    (hu : ∀ n, sqnorm (u n) = 1) (hv : ∀ n, sqnorm (v n) = 1)
    (hρ : Tendsto (fun n => u n ⬝ᵥ v n) atTop (𝓝 ρ)) :
    GaussianLimit (wishartMeasure r p)
      (fun n E => Real.sqrt (p n:ℝ) *
        (bil (u n) (resolvent ((radialNorm (p n))⁻¹ • sampleGram E) κ) (v n) -
          f1n (r n) (p n) κ * (u n ⬝ᵥ v n)))
      (h1 (-κ) c * ((1+g2 (-κ) c)⁻¹)^4 * (1+ρ^2) +
        h2 (-κ) c * ((1+g2 (-κ) c)⁻¹)^4 * ρ^2)

lemma sqnorm_smul {p : ℕ} (a : ℝ) (x : Vec p) : sqnorm (a • x) = a^2 * sqnorm x := by
  simp [sqnorm, smul_dotProduct, dotProduct_smul, pow_two, mul_assoc]

lemma sqnorm_eq_zero {p : ℕ} {x : Vec p} : sqnorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hp : ∀ j : Fin p, 0 ≤ x j * x j := fun j => mul_self_nonneg _
    have hi := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    change ∑ j, x j * x j = 0 at h
    rw [h] at hi
    have hh := le_antisymm hi (hp i)
    exact (mul_eq_zero.mp hh).elim id id
  · intro h; simp [h, sqnorm]

def unitDirection {p : ℕ} (hp : 0 < p) (x : Vec p) : Vec p :=
  if sqnorm x = 0 then Pi.single ⟨0,hp⟩ 1 else (Real.sqrt (sqnorm x))⁻¹ • x

lemma unitDirection_unit {p : ℕ} (hp : 0 < p) (x : Vec p) :
    sqnorm (unitDirection hp x) = 1 := by
  unfold unitDirection
  split_ifs with h
  · simp [sqnorm, single_dotProduct, Pi.single_eq_same]
  · rw [sqnorm_smul, inv_pow, Real.sq_sqrt (sqnorm_nonneg x), inv_mul_cancel₀ h]

lemma unitDirection_restore {p : ℕ} (hp : 0 < p) (x : Vec p) :
    Real.sqrt (sqnorm x) • unitDirection hp x = x := by
  unfold unitDirection
  split_ifs with h
  · simp [sqnorm_eq_zero.mp h, sqnorm]
  · rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (sqnorm_nonneg x) (Ne.symm h))), one_smul]

lemma normalization_overlap {p : ℕ → ℕ} (hp : ∀ n, 0 < p n) (u v : ∀ n, Vec (p n))
    {b t g : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hU : Tendsto (fun n => sqnorm (u n)) atTop (𝓝 b))
    (hV : Tendsto (fun n => sqnorm (v n)) atTop (𝓝 t))
    (hG : Tendsto (fun n => u n ⬝ᵥ v n) atTop (𝓝 g)) :
    Tendsto (fun n => unitDirection (hp n) (u n) ⬝ᵥ unitDirection (hp n) (v n)) atTop
      (𝓝 (g / (Real.sqrt b * Real.sqrt t))) := by
  have h := hG.div (hU.sqrt.mul hV.sqrt) (by positivity)
  apply h.congr'
  filter_upwards [hU.eventually (lt_mem_nhds hb), hV.eventually (lt_mem_nhds ht)] with n h1 h2
  simp [unitDirection, h1.ne', h2.ne', smul_dotProduct, dotProduct_smul]
  ring

lemma resolvent_upper {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {κ : ℝ} (hk : 0 < κ) :
    ((κ⁻¹ : ℝ) • (1 : Mat p p) - resolvent S κ).PosSemidef := by
  let G := resolvent S κ
  have hs2 := (hS.pow 2).add (hS.smul hk.le)
  have hp := hs2.conjTranspose_mul_mul_same G
  have hG : Gᴴ = G := (resolvent_psd hS hk).isHermitian.eq
  rw [hG] at hp
  have hbase := base_mul_resolvent hS hk
  have hbase' := resolvent_mul_base hS hk
  have hh : G * (S ^ 2 + κ • S) * G = 1 - κ • G := by
    calc
      _ = G * ((S + κ • 1) * S) * G := by
        simp [pow_two, add_mul, Matrix.smul_mul]
      _ = S * G := by rw [← mul_assoc G, hbase', one_mul]
      _ = _ := by
        rw [add_mul, Matrix.smul_mul, one_mul] at hbase
        exact eq_sub_of_add_eq hbase
  rw [hh] at hp
  have h := hp.smul (inv_nonneg.mpr hk.le)
  convert h using 1
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

lemma resolvent_scaled {p : ℕ} {S : Mat p p} (hS : S.PosSemidef) {κ a : ℝ}
    (hk : 0 < κ) (ha : 0 < a) :
    resolvent (a • S) κ = a⁻¹ • resolvent S (κ/a) := by
  unfold resolvent
  apply Matrix.inv_eq_right_inv
  have h := base_mul_resolvent hS (div_pos hk ha)
  unfold resolvent at h
  rw [Matrix.mul_smul, ← Matrix.smul_mul, smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  rw [smul_smul, ← div_eq_inv_mul]
  exact h

lemma bil_bound_psd_unit {p : ℕ} {A : Mat p p} {C : ℝ} (hA : A.PosSemidef)
    (hC : (C • (1 : Mat p p)-A).PosSemidef) (hc : 0 ≤ C)
    {x y : Vec p} (hx : sqnorm x = 1) (hy : sqnorm y = 1) :
    |bil x A y| ≤ C := by
  have h := psd_bound_sqnorm hA hC hc y
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (A *ᵥ y)
  have hcs' : (bil x A y)^2 ≤ sqnorm x * sqnorm (A *ᵥ y) := by
    simpa [bil, sqnorm, dotProduct, pow_two] using hcs
  rw [hx, one_mul] at hcs'
  rw [hy, mul_one] at h
  exact (sq_le_sq₀ (abs_nonneg _) hc).mp (by rw [sq_abs]; exact hcs'.trans h)

lemma bil_product_bound_unit {p : ℕ} {A B : Mat p p} {C D : ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hCA : (C • (1 : Mat p p)-A).PosSemidef)
    (hDB : (D • (1 : Mat p p)-B).PosSemidef) (hc : 0 ≤ C) (hd : 0 ≤ D)
    {x y : Vec p} (hx : sqnorm x = 1) (hy : sqnorm y = 1) :
    |bil x (A*B) y| ≤ C*D := by
  have ha := psd_bound_sqnorm hA hCA hc (B *ᵥ y)
  have hb := psd_bound_sqnorm hB hDB hd y
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x ((A*B) *ᵥ y)
  have he : (bil x (A*B) y)^2 ≤ sqnorm x * sqnorm ((A*B) *ᵥ y) := by
    simpa [bil, sqnorm, dotProduct, pow_two] using hcs
  rw [hx, one_mul, ← mulVec_mulVec] at he
  rw [hy, mul_one] at hb
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hc hd)).mp
  rw [sq_abs, mul_pow]
  exact he.trans (ha.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg C)))

lemma scaled_bilinear_bound {p : ℕ} {S : Mat p p} (hS : S.PosSemidef)
    {κ a : ℝ} (hk : 0 < κ) (ha : 0 < a) (ha1 : a ≤ 1)
    {u v : Vec p} (hu : sqnorm u = 1) (hv : sqnorm v = 1) :
    |bil u (resolvent (a • S) κ) v - bil u (resolvent S κ) v| ≤
      2*(a⁻¹-1)/κ := by
  have hb : 0 < κ/a := div_pos hk ha
  have hc : κ ≤ κ/a := by
    apply (le_div_iff₀ ha).mpr
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr ha1)]
  have hdiff := resolvent_difference hS hk hb
  have hP := bil_product_bound_unit (resolvent_psd hS hk) (resolvent_psd hS hb)
    (resolvent_upper hS hk) (resolvent_upper hS hb) (by positivity) (by positivity) hu hv
  have hB := bil_bound_psd_unit (resolvent_psd hS hb) (resolvent_upper hS hb)
    (by positivity) hu hv
  have hnon : 0 ≤ a⁻¹-1 := by
    rw [sub_nonneg, one_le_inv₀ ha]
    exact ha1
  have hEq : bil u (resolvent (a • S) κ) v - bil u (resolvent S κ) v =
      (a⁻¹-1)*bil u (resolvent S (κ/a)) v -
        (κ/a-κ)*bil u (resolvent S κ * resolvent S (κ/a)) v := by
    have he := congrArg (fun A => bil u A v) hdiff
    simp only [bil_sub, bil_smul] at he
    rw [resolvent_scaled hS hk ha, bil_smul]
    linarith
  rw [hEq]
  calc
    _ ≤ |(a⁻¹-1)*bil u (resolvent S (κ/a)) v| +
        |(κ/a-κ)*bil u (resolvent S κ * resolvent S (κ/a)) v| := abs_sub _ _
    _ ≤ (a⁻¹-1)*(κ/a)⁻¹ + (κ/a-κ)*(κ⁻¹*(κ/a)⁻¹) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hnon, abs_of_nonneg (sub_nonneg.mpr hc)]
      exact add_le_add (mul_le_mul_of_nonneg_left hB hnon) (mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hc))
    _ ≤ _ := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr ha1)]


lemma cexpR_lipschitz (t x y : ℝ) :
    ‖cexpR t x - cexpR t y‖ ≤ |t| * |x-y| := by
  have h := cexpR_add t (x-y) y
  rw [sub_add_cancel] at h
  rw [h, ← sub_one_mul, norm_mul, norm_cexpR, mul_one]
  unfold cexpR
  rw [mul_comm (↑(t * (x-y)) : ℂ) Complex.I, ← abs_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma GaussianLimit.uniform_close {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X Y : ∀ n, Ω n → ℝ} {v : ℝ} (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n))
    {bound : ℕ → ℝ} (hb : Tendsto bound atTop (𝓝 0))
    (hclose : ∀ n ω, |X n ω - Y n ω| ≤ bound n) (hY : GaussianLimit μ Y v) :
    GaussianLimit μ X v := by
  refine ⟨hY.1, ?_⟩
  intro t t₀ ht
  have hle (n) : ‖cf (μ n) (X n) (t n) - cf (μ n) (Y n) (t n)‖ ≤ |t n| * bound n := by
    unfold cf
    rw [← integral_sub (integrable_cexpR (hx n) _) (integrable_cexpR (hy n) _)]
    have hh := norm_integral_le_of_norm_le_const (μ := μ n) (ae_of_all _ fun ω => (cexpR_lipschitz (t n) (X n ω) (Y n ω)).trans (mul_le_mul_of_nonneg_left (hclose n ω) (abs_nonneg _)))
    simpa using hh
  have hdiff : Tendsto (fun n => cf (μ n) (X n) (t n) - cf (μ n) (Y n) (t n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := ht.abs.mul hb
    simp only [mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => norm_nonneg _) hle
  simpa using hdiff.add (hY.2 t t₀ ht)

lemma aspect_p_inf (r p : ℕ → ℕ) {c : ℝ} (hr : Tendsto r atTop atTop)
    (hrp : ∀ n, 0 < r n) (hc : 0 < c)
    (ha : Tendsto (fun n => (p n:ℝ)/(r n:ℝ)) atTop (𝓝 c)) : Tendsto p atTop atTop := by
  rw [tendsto_atTop]
  intro m
  have hr' : Tendsto (fun n => (r n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  filter_upwards [ha.eventually (lt_mem_nhds (show c/2 < c by linarith)),
    (tendsto_atTop.mp hr') ((m:ℝ)/(c/2))] with n h1 h2
  have hr0 : 0 < (r n:ℝ) := by exact_mod_cast hrp n
  have ha' := (lt_div_iff₀ hr0).mp h1
  have hb := (div_le_iff₀ (by positivity : 0 < c/2)).mp h2
  exact_mod_cast (show (m:ℝ) ≤ p n by nlinarith)

lemma radialNorm_bound {p : ℕ} (hp : 0 < p) :
    1 ≤ radialNorm p ∧ radialNorm p - 1 ≤ (p:ℝ)⁻¹ := by
  unfold radialNorm
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  constructor
  · rw [Real.one_le_sqrt]
    norm_num
    positivity
  · apply sub_le_iff_le_add.mpr
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [div_eq_mul_inv]
      nlinarith [sq_nonneg ((p:ℝ)⁻¹)]

lemma wishart_unit_CLT (r p : ℕ → ℕ) (κ c ρ : ℝ)
    (hr : Tendsto r atTop atTop) (hrp : ∀ n, 0 < r n) (hp : ∀ n, 0 < p n)
    (hk : 0 < κ) (hc : 0 < c)
    (ha : Tendsto (fun n => (p n:ℝ)/(r n:ℝ)) atTop (𝓝 c))
    (u v : ∀ n, Vec (p n)) (hu : ∀ n, sqnorm (u n) = 1) (hv : ∀ n, sqnorm (v n) = 1)
    (hρ : Tendsto (fun n => u n ⬝ᵥ v n) atTop (𝓝 ρ)) :
    GaussianLimit (wishartMeasure r p)
      (fun n E => Real.sqrt (p n:ℝ) *
        (bil (u n) (resolvent (sampleGram E) κ) (v n) -
          f1n (r n) (p n) κ * (u n ⬝ᵥ v n)))
      (h1 (-κ) c * ((1+g2 (-κ) c)⁻¹)^4 * (1+ρ^2)) := by
  have h := elliptical_resolvent_fluctuation r p κ c ρ hr hrp hp hk hc ha u v hu hv hρ
  rw [gaussian_h2_zero (by linarith : -κ < 0) hc, zero_mul, zero_mul, add_zero] at h
  have hpinf := aspect_p_inf r p hr hrp hc ha
  have hpinfR : Tendsto (fun n => (p n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hpinf
  have hsinf := Real.tendsto_sqrt_atTop.comp hpinfR
  have hbound : Tendsto (fun n => (2/κ)*(Real.sqrt (p n:ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsinf).const_mul (2/κ)
  letI (n : ℕ) : IsProbabilityMeasure (wishartMeasure r p n) := stdMatrix_prob _ _
  apply GaussianLimit.uniform_close (bound := fun n => (2/κ)*(Real.sqrt (p n:ℝ))⁻¹) _ _ hbound _ h
  · intro n
    unfold bil
    exact measurable_const.mul ((measurable_dotProduct.comp (measurable_const.prodMk
      (measurable_mulVec.comp (((measurable_resolvent κ).comp measurable_sampleGram).prodMk measurable_const)))).sub_const _)
  · intro n
    unfold bil
    exact measurable_const.mul ((measurable_dotProduct.comp (measurable_const.prodMk
      (measurable_mulVec.comp (((measurable_resolvent κ).comp
        (measurable_mat_smul.comp (measurable_const.prodMk measurable_sampleGram))).prodMk measurable_const)))).sub_const _)
  · intro n E
    have hp' : 0 < (p n:ℝ) := by exact_mod_cast hp n
    have hh := radialNorm_bound (hp n)
    have ha0 : 0 < (radialNorm (p n))⁻¹ := inv_pos.mpr (by linarith [hh.1])
    have ha1 : (radialNorm (p n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh.1
    have hscale := scaled_bilinear_bound (sampleGram_psd E) hk ha0 ha1 (hu n) (hv n)
    rw [inv_inv] at hscale
    have hEq :
      Real.sqrt (p n:ℝ) * (bil (u n) (resolvent (sampleGram E) κ) (v n) -
        f1n (r n) (p n) κ * (u n ⬝ᵥ v n)) -
      Real.sqrt (p n:ℝ) * (bil (u n) (resolvent ((radialNorm (p n))⁻¹ • sampleGram E) κ) (v n) -
        f1n (r n) (p n) κ * (u n ⬝ᵥ v n)) =
      -(Real.sqrt (p n:ℝ) * (bil (u n) (resolvent ((radialNorm (p n))⁻¹ • sampleGram E) κ) (v n) -
        bil (u n) (resolvent (sampleGram E) κ) (v n))) := by ring
    rw [hEq, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt (p n:ℝ) * (2*(radialNorm (p n)-1)/κ) :=
        mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (p n:ℝ) * (2*(p n:ℝ)⁻¹/κ) := by
        gcongr
        exact hh.2
      _ = _ := by
        field_simp [Real.sqrt_ne_zero'.mpr hp']
        exact Real.sq_sqrt hp'.le

lemma g2_factor {κ c : ℝ} (hk : 0 < κ) (hc : 0 < c) :
    (1+g2 (-κ) c)⁻¹ = κ*f1 κ c := by
  unfold g2
  simp only [neg_inv, neg_neg, add_sub_cancel_left]
  rw [← mul_inv]
  simp

/-- D.2 for the positive limiting squared norms required by Assumption 3.
    Unit-vector normalization, scale transfer (D.2), and the substitution (D.12)
    are carried out explicitly. -/
lemma bilinear_resolvent_CLT (r p : ℕ → ℕ) (κ c b t g : ℝ)
    (hr : Tendsto r atTop atTop) (hrp : ∀ n, 0 < r n) (hp : ∀ n, 0 < p n)
    (hk : 0 < κ) (hc : 0 < c) (hb : 0 < b) (ht : 0 < t)
    (ha : Tendsto (fun n => (p n:ℝ)/(r n:ℝ)) atTop (𝓝 c))
    (u v : ∀ n, Vec (p n))
    (hU : Tendsto (fun n => sqnorm (u n)) atTop (𝓝 b))
    (hV : Tendsto (fun n => sqnorm (v n)) atTop (𝓝 t))
    (hG : Tendsto (fun n => u n ⬝ᵥ v n) atTop (𝓝 g)) :
    GaussianLimit (wishartMeasure r p)
      (fun n E => Real.sqrt (p n:ℝ) *
        (bil (u n) (resolvent (sampleGram E) κ) (v n) -
          f1n (r n) (p n) κ * (u n ⬝ᵥ v n)))
      ((κ*f1 κ c)^4*h1 (-κ) c*(g^2+b*t)) := by
  let u' := fun n => unitDirection (hp n) (u n)
  let v' := fun n => unitDirection (hp n) (v n)
  have h := wishart_unit_CLT r p κ c (g/(Real.sqrt b*Real.sqrt t)) hr hrp hp hk hc ha u' v'
    (fun n => unitDirection_unit (hp n) (u n)) (fun n => unitDirection_unit (hp n) (v n))
    (normalization_overlap hp u v hb ht hU hV hG)
  have hscaled := h.scale (hU.sqrt.mul hV.sqrt)
  convert hscaled using 1
  · funext n E
    have h1 := unitDirection_restore (hp n) (u n)
    have h2 := unitDirection_restore (hp n) (v n)
    change Real.sqrt (p n:ℝ) * (bil (u n) _ (v n) - f1n _ _ _ * (u n ⬝ᵥ v n)) = _
    nth_rw 1 [← h1, ← h2]
    rw [bil_smul_vec]
    have hd : u n ⬝ᵥ v n = Real.sqrt (sqnorm (u n)) * Real.sqrt (sqnorm (v n)) *
      (u' n ⬝ᵥ v' n) := by
      nth_rw 1 [← h1, ← h2]
      simp [u', v', smul_dotProduct, dotProduct_smul, mul_assoc]
      ring
    rw [hd]
    change _ = Real.sqrt (sqnorm (u n))*Real.sqrt (sqnorm (v n))*_
    ring
  · rw [g2_factor hk hc]
    have hb' : Real.sqrt b ≠ 0 := Real.sqrt_ne_zero'.mpr hb
    have ht' : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
    field_simp
    rw [Real.sq_sqrt hb.le, Real.sq_sqrt ht.le]
    ring

end Mediation
