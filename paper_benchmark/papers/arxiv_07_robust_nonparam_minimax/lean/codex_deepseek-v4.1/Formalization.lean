import Mathlib

set_option maxHeartbeats 1000000

open scoped MeasureTheory ENNReal NNReal
open MeasureTheory

noncomputable section

namespace RobustNonparamMinimax

variable {α : Type*} [MeasurableSpace α]

/-- The ambient Hilbert space `L²(P_X)`. -/
abbrev L2 (PX : Measure α) := MeasureTheory.Lp ℝ 2 PX

lemma lp_norm_sq_eq_integral {PX : Measure α} (f : L2 PX) :
    ‖f‖ ^ 2 = ∫ x, ((f : α → ℝ) x) ^ 2 ∂PX := by
  have hinner := L2.inner_def (μ := PX) (𝕜 := ℝ) f f
  have hsq := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) f
  rw [hsq] at hinner
  have hre : ((‖f‖ ^ 2 : ℝ) : ℝ) = ‖f‖ ^ 2 := rfl
  have hint : ∫ x, inner ℝ ((f : α → ℝ) x) ((f : α → ℝ) x) ∂PX =
      ∫ x, ((f : α → ℝ) x) ^ 2 ∂PX := by
    congr 1
    ext x
    simp [sq]
  rw [hint] at hinner
  exact hinner

lemma lp_norm_sq_eq_integral_sub {PX : Measure α} (f g : L2 PX) :
    ‖f - g‖ ^ 2 = ∫ x, ((f : α → ℝ) x - (g : α → ℝ) x) ^ 2 ∂PX := by
  rw [lp_norm_sq_eq_integral (PX := PX) (f - g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (p := 2) (μ := PX) f g] with x hx
  rw [hx]
  simp [Pi.sub_apply]

lemma abs_pow_four (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]

/-- `L^{2q}` norm condition from (3.1), written as an integral of the `2q`-th power. -/
def BernsteinCondition (PX : Measure α) (L : ℝ) (f g : L2 PX) : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    Integrable (fun x => |(f : α → ℝ) x - (g : α → ℝ) x| ^ (2 * q)) PX ∧
    (∫ x, |(f : α → ℝ) x - (g : α → ℝ) x| ^ (2 * q) ∂PX) ≤
      ((Nat.factorial q : ℝ) / 2) * L ^ (q - 1) * ‖f - g‖ ^ 2

/-- A star-shaped function class satisfying the Bernstein moment condition (3.1). -/
structure FunctionClass (PX : Measure α) where
  F : Set (L2 PX)
  nonempty : F.Nonempty
  prob : IsProbabilityMeasure PX
  starCenter : L2 PX
  starCenter_mem : starCenter ∈ F
  star_shaped : ∀ f ∈ F, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • starCenter + t • f ∈ F
  L : ℝ
  L_pos : 0 < L
  bernstein : ∀ f ∈ F, ∀ g ∈ F, BernsteinCondition PX L f g

/-- `L²(P_X)` diameter of the class. -/
def FunctionClass.diam (PX : Measure α) (C : FunctionClass PX) : ℝ :=
  sSup {r : ℝ | ∃ f ∈ C.F, ∃ g ∈ C.F, r = ‖f - g‖}

lemma FunctionClass.norm_sq_le_L {PX : Measure α} (C : FunctionClass PX)
    {f g : L2 PX} (hf : f ∈ C.F) (hg : g ∈ C.F) :
    ‖f - g‖ ^ 2 ≤ C.L := by
  let u : α → ℝ := fun x => (f : α → ℝ) x - (g : α → ℝ) x
  have hbern := C.bernstein f hf g hg 2 (by omega)
  have h4 := hbern.2
  have hpow : (fun x => |u x| ^ (2 * 2)) = fun x => (u x) ^ 4 := by
    funext x
    norm_num
    exact abs_pow_four (u x)
  rw [hpow] at h4
  have hfac : (((Nat.factorial 2 : ℕ) : ℝ) / 2) * C.L ^ (2 - 1) * ‖f - g‖ ^ 2 =
      C.L * ‖f - g‖ ^ 2 := by norm_num
  rw [hfac] at h4
  have hint4 : Integrable (fun x => (u x) ^ 4) PX := by
    have h1 : Integrable (fun x => |u x| ^ (2 * 2)) PX := hbern.1
    have heq : (fun x => |u x| ^ (2 * 2)) = fun x => (u x) ^ 4 := hpow
    simpa [heq] using h1
  letI : IsProbabilityMeasure PX := C.prob
  have hmem : MemLp (fun x => (u x) ^ 2) 2 PX := by
    refine (memLp_two_iff_integrable_sq ?_).2 ?_
    · fun_prop
    · have hp : (fun x => ((u x) ^ 2) ^ 2) = fun x => (u x) ^ 4 := by
        funext x
        ring
      simpa [hp] using hint4
  have hvar := ProbabilityTheory.variance_nonneg (fun x => (u x) ^ 2) PX
  have hvar_eq := ProbabilityTheory.variance_eq_sub (μ := PX) (X := fun x => (u x) ^ 2) hmem
  have hmean_sq_nonneg : 0 ≤ ∫ x, (u x) ^ 2 ∂PX := integral_nonneg (fun x => sq_nonneg _)
  have hsq_integral : (∫ x, (u x) ^ 2 ∂PX) ^ 2 ≤ ∫ x, (u x) ^ 4 ∂PX := by
    have hp : (fun x => ((u x) ^ 2) ^ 2) = fun x => (u x) ^ 4 := by
      funext x
      ring
    have hvar_eq' : ProbabilityTheory.variance (fun x => (u x) ^ 2) PX =
        (∫ x, (u x) ^ 4 ∂PX) - (∫ x, (u x) ^ 2 ∂PX) ^ 2 := by
      simpa [hp] using hvar_eq
    rw [hvar_eq'] at hvar
    linarith
  have hnorm : ‖f - g‖ ^ 2 = ∫ x, (u x) ^ 2 ∂PX := by
    simpa [u] using lp_norm_sq_eq_integral_sub (PX := PX) f g
  rw [hnorm] at h4
  have hE_nonneg : 0 ≤ ∫ x, (u x) ^ 2 ∂PX := hmean_sq_nonneg
  have hE2le : (∫ x, (u x) ^ 2 ∂PX) ^ 2 ≤ C.L * ∫ x, (u x) ^ 2 ∂PX := by
    exact hsq_integral.trans h4
  have hE_le_L : ∫ x, (u x) ^ 2 ∂PX ≤ C.L := by
    by_cases hzero : ∫ x, (u x) ^ 2 ∂PX = 0
    · rw [hzero]
      exact C.L_pos.le
    · have hpos : 0 < ∫ x, (u x) ^ 2 ∂PX := lt_of_le_of_ne hE_nonneg (Ne.symm hzero)
      nlinarith
  rw [hnorm]
  exact hE_le_L

lemma FunctionClass.norm_le_sqrt_L {PX : Measure α} (C : FunctionClass PX)
    {f g : L2 PX} (hf : f ∈ C.F) (hg : g ∈ C.F) :
    ‖f - g‖ ≤ Real.sqrt C.L := by
  have h := C.norm_sq_le_L hf hg
  have hn : 0 ≤ ‖f - g‖ := norm_nonneg _
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq hn] at this

lemma FunctionClass.diam_nonneg {PX : Measure α} (C : FunctionClass PX) :
    0 ≤ C.diam PX := by
  rcases C.nonempty with ⟨f, hf⟩
  have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ f ∈ C.F, ∃ g ∈ C.F, r = ‖f - g‖} :=
    ⟨f, hf, f, hf, by simp⟩
  exact le_csSup ⟨Real.sqrt C.L, by
    rintro r ⟨a, ha, b, hb, rfl⟩
    exact C.norm_le_sqrt_L ha hb⟩ hmem

lemma FunctionClass.norm_le_diam {PX : Measure α} (C : FunctionClass PX)
    {f g : L2 PX} (hf : f ∈ C.F) (hg : g ∈ C.F) :
    ‖f - g‖ ≤ C.diam PX := by
  apply le_csSup
  · refine ⟨Real.sqrt C.L, ?_⟩
    rintro r ⟨a, ha, b, hb, rfl⟩
    exact C.norm_le_sqrt_L ha hb
  · exact ⟨f, hf, g, hg, rfl⟩

lemma FunctionClass.diam_le_sqrt_L {PX : Measure α} (C : FunctionClass PX) :
    C.diam PX ≤ Real.sqrt C.L := by
  apply csSup_le
  · exact ⟨0, ⟨C.starCenter, C.starCenter_mem, C.starCenter, C.starCenter_mem, by simp⟩⟩
  · rintro r ⟨f, hf, g, hg, rfl⟩
    exact C.norm_le_sqrt_L hf hg

lemma FunctionClass.diam_sq_le_L {PX : Measure α} (C : FunctionClass PX) :
    C.diam PX ^ 2 ≤ C.L := by
  have hd : C.diam PX ≤ Real.sqrt C.L := C.diam_le_sqrt_L
  have hnonneg : 0 ≤ C.diam PX := C.diam_nonneg
  calc
    C.diam PX ^ 2 ≤ (Real.sqrt C.L) ^ 2 := by
      exact sq_le_sq' (by linarith) hd
    _ = C.L := Real.sq_sqrt C.L_pos.le

/-- Two samples differ only on a set of at most `m` coordinates. -/
def ChangedAtMost {β : Type*} (n m : ℕ) (s t : Fin n → β) : Prop :=
  ∃ I : Finset (Fin n), I.card ≤ m ∧ ∀ i, i ∉ I → s i = t i

lemma changedAtMost_trans {β : Type*} {n m₁ m₂ : ℕ} {s t u : Fin n → β}
    (hst : ChangedAtMost n m₁ s t) (htu : ChangedAtMost n m₂ t u) :
    ChangedAtMost n (m₁ + m₂) s u := by
  rcases hst with ⟨I, hI, hIeq⟩
  rcases htu with ⟨J, hJ, hJeq⟩
  refine ⟨I ∪ J, ?_, ?_⟩
  · exact (Finset.card_union_le I J).trans (add_le_add hI hJ)
  · intro i hi
    have hiI : i ∉ I := fun h => hi (Finset.mem_union_left J h)
    have hiJ : i ∉ J := fun h => hi (Finset.mem_union_right I h)
    exact (hIeq i hiI).trans (hJeq i hiJ)

lemma changedAtMost_comp {β γ : Type*} (f : β → γ) {n m : ℕ} {s t : Fin n → β}
    (hst : ChangedAtMost n m s t) :
    ChangedAtMost n m (fun i => f (s i)) (fun i => f (t i)) := by
  rcases hst with ⟨I, hI, hIeq⟩
  refine ⟨I, hI, ?_⟩
  intro i hi
  simp [hIeq i hi]

lemma changedAtMost_symm {β : Type*} {n m : ℕ} {s t : Fin n → β}
    (hst : ChangedAtMost n m s t) : ChangedAtMost n m t s := by
  rcases hst with ⟨I, hI, hIeq⟩
  refine ⟨I, hI, ?_⟩
  intro i hi
  exact (hIeq i hi).symm

/-- The measurable σ-algebra generated by the first coordinate `X`. -/
def xSigma (α : Type*) [MeasurableSpace α] : MeasurableSpace (α × ℝ) :=
  MeasurableSpace.comap (Prod.fst : α × ℝ → α) inferInstance

lemma xSigma_le (α : Type*) [MeasurableSpace α] :
    xSigma α ≤ (inferInstance : MeasurableSpace (α × ℝ)) :=
  measurable_fst.comap_le

/-- A joint law of `(X, ξ)` with mean-zero, conditional second-moment-controlled noise. -/
structure NoiseLaw (PX : Measure α) (σ : ℝ) where
  Q : Measure (α × ℝ)
  prob : IsProbabilityMeasure Q
  sigma_pos : 0 < σ
  first_marginal : Q.map Prod.fst = PX
  noise_integrable : Integrable (fun z : α × ℝ => z.2) Q
  noise_sq_integrable : Integrable (fun z : α × ℝ => z.2 ^ 2) Q
  cond_mean : (Q[fun z : α × ℝ => z.2 | xSigma α]) =ᵐ[Q] 0
  cond_second : (Q[fun z : α × ℝ => z.2 ^ 2 | xSigma α]) ≤ᵐ[Q] fun _ => σ ^ 2

lemma xSigma_comp_aestronglyMeasurable {PX : Measure α} {Q : Measure (α × ℝ)}
    (hmap : Q.map Prod.fst = PX) {u : α → ℝ} (hu : AEStronglyMeasurable u PX) :
    AEStronglyMeasurable[xSigma α] (fun z : α × ℝ => u z.1) Q := by
  rw [← hmap] at hu
  exact AEStronglyMeasurable.comp_ae_measurable'
    (mα := (inferInstance : MeasurableSpace α)) (g := Prod.fst) (f := u) hu
    measurable_fst.aemeasurable

lemma memLp_comp_fst {PX : Measure α} {Q : Measure (α × ℝ)}
    (hmap : Q.map Prod.fst = PX) {u : α → ℝ} (hu : MemLp u 2 PX) :
    MemLp (fun z : α × ℝ => u z.1) 2 Q := by
  rw [← hmap] at hu
  exact hu.comp_of_map measurable_fst.aemeasurable

lemma noise_memLp_two {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ) :
    MemLp (fun z : α × ℝ => z.2) 2 Q.Q := by
  exact (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).2
    Q.noise_sq_integrable

lemma integral_noise_mul_eq_zero {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    (u : L2 PX) :
    ∫ z : α × ℝ, ((u : α → ℝ) z.1) * z.2 ∂Q.Q = 0 := by
  haveI : IsProbabilityMeasure Q.Q := Q.prob
  let h : α × ℝ → ℝ := fun z => (u : α → ℝ) z.1
  have hh_xsigma : AEStronglyMeasurable[xSigma α] h Q.Q :=
    xSigma_comp_aestronglyMeasurable Q.first_marginal
      (MeasureTheory.Lp.aestronglyMeasurable u)
  have hh_meas : AEStronglyMeasurable h Q.Q := hh_xsigma.mono (xSigma_le α)
  have huQ : MemLp h 2 Q.Q :=
    memLp_comp_fst Q.first_marginal (MeasureTheory.Lp.memLp u)
  have hξQ : MemLp (fun z : α × ℝ => z.2) 2 Q.Q := noise_memLp_two Q
  have hprod : Integrable (h * fun z : α × ℝ => z.2) Q.Q :=
    huQ.integrable_mul hξQ
  have hξint : Integrable (fun z : α × ℝ => z.2) Q.Q := Q.noise_integrable
  have hce := condExp_mul_of_aestronglyMeasurable_left (m := xSigma α) (μ := Q.Q)
    hh_xsigma hprod hξint
  calc
    ∫ z : α × ℝ, h z * z.2 ∂Q.Q
        = ∫ z : α × ℝ, (Q.Q[(h * fun z : α × ℝ => z.2) | xSigma α]) z ∂Q.Q := by
          exact (integral_condExp (μ := Q.Q) (m := xSigma α) (xSigma_le α)).symm
    _ = ∫ z : α × ℝ, h z * (Q.Q[fun z : α × ℝ => z.2 | xSigma α]) z ∂Q.Q := by
          refine integral_congr_ae ?_
          filter_upwards [hce] with z hz
          rw [hz]
          rfl
    _ = ∫ z : α × ℝ, h z * 0 ∂Q.Q := by
          refine integral_congr_ae ?_
          filter_upwards [Q.cond_mean] with z hz
          rw [hz]
          simp
    _ = 0 := by simp

lemma integral_noise_mul_eq_zero_of_aestronglyMeasurable {PX : Measure α} {σ : ℝ}
    (Q : NoiseLaw PX σ) {h : α → ℝ} (hh_sm : AEStronglyMeasurable h PX)
    (hprod : Integrable (fun z : α × ℝ => h z.1 * z.2) Q.Q) :
    ∫ z : α × ℝ, h z.1 * z.2 ∂Q.Q = 0 := by
  haveI : IsProbabilityMeasure Q.Q := Q.prob
  have hh_xsigma : AEStronglyMeasurable[xSigma α] (fun z : α × ℝ => h z.1) Q.Q :=
    xSigma_comp_aestronglyMeasurable Q.first_marginal hh_sm
  have hce := condExp_mul_of_aestronglyMeasurable_left (m := xSigma α) (μ := Q.Q)
    hh_xsigma hprod Q.noise_integrable
  calc
    ∫ z : α × ℝ, h z.1 * z.2 ∂Q.Q
        = ∫ z : α × ℝ, (Q.Q[(fun z : α × ℝ => h z.1) * (fun z : α × ℝ => z.2) |
            xSigma α]) z ∂Q.Q := by
          exact (integral_condExp (μ := Q.Q) (m := xSigma α) (xSigma_le α)).symm
    _ = ∫ z : α × ℝ, h z.1 * (Q.Q[fun z : α × ℝ => z.2 | xSigma α]) z ∂Q.Q := by
          refine integral_congr_ae ?_
          filter_upwards [hce] with z hz
          rw [hz]
          rfl
    _ = ∫ z : α × ℝ, h z.1 * 0 ∂Q.Q := by
          refine integral_congr_ae ?_
          filter_upwards [Q.cond_mean] with z hz
          rw [hz]
          simp
    _ = 0 := by simp

lemma aeStronglyMeasurable_min_const {β : Type*} [MeasurableSpace β]
    {m m₀ : MeasurableSpace β} {μ : Measure β} {f : β → ℝ}
    (hf : AEStronglyMeasurable[m] f μ) (c : ℝ) :
    AEStronglyMeasurable[m] (fun z => min (f z) c) μ := by
  refine ⟨fun z => min (hf.mk f z) c, ?_, ?_⟩
  · have hmk : Measurable[m] (hf.mk f) := hf.stronglyMeasurable_mk.measurable
    have hc : Measurable[m] (fun _ : β => c) :=
      (stronglyMeasurable_const (b := c)).measurable
    exact (hmk.min hc).stronglyMeasurable
  · filter_upwards [hf.ae_eq_mk] with z hz
    simp [hz]

lemma noise_second_moment_mul_le {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    {h : α → ℝ} (hh_nonneg : ∀ x, 0 ≤ h x) (hh_mem : MemLp h 2 PX) :
    Integrable (fun z : α × ℝ => h z.1 * z.2 ^ 2) Q.Q ∧
      ∫ z : α × ℝ, h z.1 * z.2 ^ 2 ∂Q.Q ≤
        σ ^ 2 * ∫ x, h x ∂PX := by
  haveI : IsProbabilityMeasure Q.Q := Q.prob
  have hhQ_mem : MemLp (fun z : α × ℝ => h z.1) 2 Q.Q :=
    memLp_comp_fst Q.first_marginal hh_mem
  have hhQ_int : Integrable (fun z : α × ℝ => h z.1) Q.Q :=
    hhQ_mem.integrable (by norm_num)
  have hhQ_aesm : AEStronglyMeasurable (fun z : α × ℝ => h z.1) Q.Q := hhQ_mem.1
  have hhQ_xsigma : AEStronglyMeasurable[xSigma α] (fun z : α × ℝ => h z.1) Q.Q :=
    xSigma_comp_aestronglyMeasurable Q.first_marginal hh_mem.1
  have hprod_ae_nonneg : 0 ≤ᵐ[Q.Q] (fun z : α × ℝ => h z.1 * z.2 ^ 2) := by
    filter_upwards with z
    exact mul_nonneg (hh_nonneg z.1) (sq_nonneg z.2)
  have hprod_aesm : AEStronglyMeasurable (fun z : α × ℝ => h z.1 * z.2 ^ 2) Q.Q :=
    hhQ_aesm.mul (measurable_snd.pow_const 2).aestronglyMeasurable
  let q : α × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (h z.1) * ENNReal.ofReal (z.2 ^ 2)
  have hqn_aem : ∀ n : ℕ, AEMeasurable (fun z : α × ℝ =>
      ENNReal.ofReal (min (h z.1) (n : ℝ)) * ENNReal.ofReal (z.2 ^ 2)) Q.Q := by
    intro n
    have h1 : AEMeasurable (fun z : α × ℝ => min (h z.1) (n : ℝ)) Q.Q :=
      (hhQ_aesm.aemeasurable).min (aemeasurable_const (μ := Q.Q) (b := (n : ℝ)))
    exact (h1.ennreal_ofReal).mul
      ((measurable_snd.pow_const 2).aemeasurable.ennreal_ofReal)
  have hsup_point : ∀ z : α × ℝ,
      (⨆ n : ℕ, ENNReal.ofReal (min (h z.1) (n : ℝ)) * ENNReal.ofReal (z.2 ^ 2)) =
        ENNReal.ofReal (h z.1) * ENNReal.ofReal (z.2 ^ 2) := by
    intro z
    apply le_antisymm
    · refine iSup_le ?_
      intro n
      gcongr
      exact min_le_left _ _
    · obtain ⟨n, hn⟩ := exists_nat_ge (h z.1)
      have hmn : min (h z.1) (n : ℝ) = h z.1 := min_eq_left (by exact_mod_cast hn)
      calc
        ENNReal.ofReal (h z.1) * ENNReal.ofReal (z.2 ^ 2) =
            ENNReal.ofReal (min (h z.1) (n : ℝ)) * ENNReal.ofReal (z.2 ^ 2) := by
              rw [hmn]
        _ ≤ ⨆ m : ℕ, ENNReal.ofReal (min (h z.1) (m : ℝ)) *
            ENNReal.ofReal (z.2 ^ 2) := le_iSup (fun m : ℕ => ENNReal.ofReal
              (min (h z.1) (m : ℝ)) * ENNReal.ofReal (z.2 ^ 2)) n
  have htrunc_bound : ∀ n : ℕ,
      ∫ z : α × ℝ, min (h z.1) (n : ℝ) * z.2 ^ 2 ∂Q.Q ≤
        σ ^ 2 * ∫ x, h x ∂PX := by
    intro n
    let hn : α × ℝ → ℝ := fun z => min (h z.1) (n : ℝ)
    have hn_nonneg : ∀ z, 0 ≤ hn z := fun z =>
      le_min (hh_nonneg z.1) (Nat.cast_nonneg n)
    have hn_aesm : AEStronglyMeasurable hn Q.Q :=
      aeStronglyMeasurable_min_const hhQ_aesm (n : ℝ)
    have hn_xsigma : AEStronglyMeasurable[xSigma α] hn Q.Q :=
      aeStronglyMeasurable_min_const hhQ_xsigma (n : ℝ)
    have hn_bound : ∀ᵐ z : α × ℝ ∂Q.Q, ‖hn z‖ ≤ (n : ℝ) := by
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (hn_nonneg z)]
      exact min_le_right _ _
    have hn_int : Integrable hn Q.Q := by
      have hconst : Integrable (fun _ : α × ℝ => (1 : ℝ)) Q.Q := integrable_const 1
      have h := hconst.bdd_mul (f := hn) hn_aesm (c := (n : ℝ)) hn_bound
      simpa using h
    have hprod_n : Integrable (fun z : α × ℝ => hn z * z.2 ^ 2) Q.Q :=
      Q.noise_sq_integrable.bdd_mul hn_aesm hn_bound
    have hce := condExp_mul_of_aestronglyMeasurable_left (m := xSigma α) (μ := Q.Q)
      hn_xsigma hprod_n Q.noise_sq_integrable
    have hcond_int : Integrable
        (fun z : α × ℝ => Q.Q[fun z : α × ℝ => z.2 ^ 2 | xSigma α] z) Q.Q :=
      integrable_condExp
    have hright_int : Integrable (fun z : α × ℝ => hn z * σ ^ 2) Q.Q :=
      hn_int.mul_const (σ ^ 2)
    have hleft_int : Integrable (fun z : α × ℝ =>
        hn z * (Q.Q[fun z : α × ℝ => z.2 ^ 2 | xSigma α]) z) Q.Q := by
      have hbdd : ∀ᵐ z : α × ℝ ∂Q.Q, ‖hn z‖ ≤ (n : ℝ) := hn_bound
      exact hcond_int.bdd_mul hn_aesm hbdd
    have hstep : ∫ z : α × ℝ, hn z * z.2 ^ 2 ∂Q.Q =
        ∫ z : α × ℝ, hn z * (Q.Q[fun z : α × ℝ => z.2 ^ 2 | xSigma α]) z ∂Q.Q := by
      calc
        ∫ z : α × ℝ, hn z * z.2 ^ 2 ∂Q.Q
            = ∫ z : α × ℝ, (Q.Q[hn * fun z : α × ℝ => z.2 ^ 2 | xSigma α]) z ∂Q.Q := by
              exact (integral_condExp (μ := Q.Q) (m := xSigma α) (xSigma_le α)).symm
        _ = ∫ z : α × ℝ, hn z * (Q.Q[fun z : α × ℝ => z.2 ^ 2 | xSigma α]) z ∂Q.Q := by
              refine integral_congr_ae ?_
              filter_upwards [hce] with z hz
              rw [hz]
              rfl
    have hmono_int : ∫ z : α × ℝ, hn z *
        (Q.Q[fun z : α × ℝ => z.2 ^ 2 | xSigma α]) z ∂Q.Q ≤
        ∫ z : α × ℝ, hn z * σ ^ 2 ∂Q.Q := by
      refine integral_mono_ae hleft_int hright_int ?_
      filter_upwards [Q.cond_second] with z hz
      exact mul_le_mul_of_nonneg_left hz (hn_nonneg z)
    have hhn_le_h : ∫ z : α × ℝ, hn z ∂Q.Q ≤ ∫ z : α × ℝ, h z.1 ∂Q.Q := by
      refine integral_mono_ae hn_int hhQ_int ?_
      filter_upwards with z
      exact min_le_left _ _
    have hhhQ : ∫ z : α × ℝ, h z.1 ∂Q.Q = ∫ x, h x ∂PX :=
      by
        have h' : AEStronglyMeasurable h (Measure.map Prod.fst Q.Q) := by
          rw [Q.first_marginal]
          exact hh_mem.aestronglyMeasurable
        have hi := integral_map (μ := Q.Q) measurable_fst.aemeasurable
          (f := h) h'
        simpa [Q.first_marginal] using hi.symm
    calc
      ∫ z : α × ℝ, min (h z.1) (n : ℝ) * z.2 ^ 2 ∂Q.Q
          = ∫ z : α × ℝ, hn z * z.2 ^ 2 ∂Q.Q := rfl
      _ = ∫ z : α × ℝ, hn z * (Q.Q[fun z : α × ℝ => z.2 ^ 2 | xSigma α]) z ∂Q.Q := hstep
      _ ≤ ∫ z : α × ℝ, hn z * σ ^ 2 ∂Q.Q := hmono_int
      _ = σ ^ 2 * ∫ z : α × ℝ, hn z ∂Q.Q := by
            rw [integral_mul_const, mul_comm]
      _ ≤ σ ^ 2 * ∫ z : α × ℝ, h z.1 ∂Q.Q := by
            exact mul_le_mul_of_nonneg_left hhn_le_h (sq_nonneg σ)
      _ = σ ^ 2 * ∫ x, h x ∂PX := by rw [hhhQ]
  have hq_eq : ∫⁻ z : α × ℝ, ENNReal.ofReal (h z.1 * z.2 ^ 2) ∂Q.Q =
      ⨆ n : ℕ, ∫⁻ z : α × ℝ, ENNReal.ofReal (min (h z.1) (n : ℝ) * z.2 ^ 2) ∂Q.Q := by
    calc
      ∫⁻ z : α × ℝ, ENNReal.ofReal (h z.1 * z.2 ^ 2) ∂Q.Q
          = ∫⁻ z : α × ℝ, q z ∂Q.Q := by
              refine lintegral_congr ?_
              intro z
              exact ENNReal.ofReal_mul (hh_nonneg z.1)
      _ = ∫⁻ z : α × ℝ, ⨆ n : ℕ, ENNReal.ofReal (min (h z.1) (n : ℝ)) *
            ENNReal.ofReal (z.2 ^ 2) ∂Q.Q := by
              refine lintegral_congr_ae ?_
              filter_upwards with z
              exact (hsup_point z).symm
      _ = ⨆ n : ℕ, ∫⁻ z : α × ℝ, ENNReal.ofReal (min (h z.1) (n : ℝ)) *
            ENNReal.ofReal (z.2 ^ 2) ∂Q.Q := by
              exact lintegral_iSup' hqn_aem (by
                filter_upwards with z n m hnm
                exact mul_le_mul_left
                  (ENNReal.ofReal_le_ofReal
                    (min_le_min_left (h z.1) (by exact_mod_cast hnm)))
                  (ENNReal.ofReal (z.2 ^ 2)))
      _ = ⨆ n : ℕ, ∫⁻ z : α × ℝ, ENNReal.ofReal (min (h z.1) (n : ℝ) * z.2 ^ 2) ∂Q.Q := by
              apply iSup_congr
              intro n
              refine lintegral_congr ?_
              intro z
              rw [ENNReal.ofReal_mul (le_min (hh_nonneg z.1) (Nat.cast_nonneg n))]
  have hq_le : ∫⁻ z : α × ℝ, ENNReal.ofReal (h z.1 * z.2 ^ 2) ∂Q.Q ≤
      ENNReal.ofReal (σ ^ 2 * ∫ x, h x ∂PX) := by
    rw [hq_eq]
    refine iSup_le ?_
    intro n
    let hn : α × ℝ → ℝ := fun z => min (h z.1) (n : ℝ)
    have hn_nonneg : ∀ z, 0 ≤ hn z := fun z =>
      le_min (hh_nonneg z.1) (Nat.cast_nonneg n)
    have hn_aesm : AEStronglyMeasurable hn Q.Q :=
      aeStronglyMeasurable_min_const hhQ_aesm (n : ℝ)
    have hn_int : Integrable hn Q.Q := by
      have hn_bound : ∀ᵐ z : α × ℝ ∂Q.Q, ‖hn z‖ ≤ (n : ℝ) := by
        filter_upwards with z
        rw [Real.norm_eq_abs, abs_of_nonneg (hn_nonneg z)]
        exact min_le_right _ _
      have hconst : Integrable (fun _ : α × ℝ => (1 : ℝ)) Q.Q := integrable_const 1
      have h := hconst.bdd_mul (f := hn) hn_aesm (c := (n : ℝ)) hn_bound
      simpa using h
    have hprod_int : Integrable (fun z : α × ℝ => hn z * z.2 ^ 2) Q.Q := by
      have hn_bound : ∀ᵐ z : α × ℝ ∂Q.Q, ‖hn z‖ ≤ (n : ℝ) := by
        filter_upwards with z
        rw [Real.norm_eq_abs, abs_of_nonneg (hn_nonneg z)]
        exact min_le_right _ _
      exact Q.noise_sq_integrable.bdd_mul hn_aesm hn_bound
    have hof := ofReal_integral_eq_lintegral_ofReal hprod_int
      (ae_of_all _ (fun z => mul_nonneg (hn_nonneg z) (sq_nonneg z.2)))
    rw [← hof]
    exact ENNReal.ofReal_le_ofReal (htrunc_bound n)
  have hq_finite : ∫⁻ z : α × ℝ, ENNReal.ofReal (h z.1 * z.2 ^ 2) ∂Q.Q < ⊤ :=
    lt_of_le_of_lt hq_le ENNReal.ofReal_lt_top
  have hint_q : Integrable (fun z : α × ℝ => h z.1 * z.2 ^ 2) Q.Q := by
    exact (lintegral_ofReal_ne_top_iff_integrable hprod_aesm hprod_ae_nonneg).mp
      (ne_of_lt hq_finite)
  refine ⟨hint_q, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hprod_ae_nonneg hprod_aesm]
  calc
    (∫⁻ z : α × ℝ, ENNReal.ofReal (h z.1 * z.2 ^ 2) ∂Q.Q).toReal
        ≤ (ENNReal.ofReal (σ ^ 2 * ∫ x, h x ∂PX)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hq_le
    _ = σ ^ 2 * ∫ x, h x ∂PX := by
          rw [ENNReal.toReal_ofReal]
          exact mul_nonneg (sq_nonneg σ) (integral_nonneg hh_nonneg)

/-- Observed response law corresponding to a noiseless regression function `f`. -/
def responseLaw (Q : Measure (α × ℝ)) (f : α → ℝ) : Measure (α × ℝ) :=
  Q.map (fun z => (z.1, f z.1 + z.2))

lemma isProbabilityMeasure_responseLaw {PX : Measure α} {σ : ℝ}
    (Q : NoiseLaw PX σ) (f : L2 PX) :
    IsProbabilityMeasure (responseLaw Q.Q (f : α → ℝ)) := by
  haveI : IsProbabilityMeasure Q.Q := Q.prob
  have hfst : Measure.QuasiMeasurePreserving Prod.fst Q.Q PX :=
    ⟨measurable_fst, by rw [Q.first_marginal]⟩
  have hf_aem : AEMeasurable (fun z : α × ℝ => (f : α → ℝ) z.1) Q.Q :=
    (MeasureTheory.Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hfst |>.aemeasurable
  have hY : AEMeasurable (fun z : α × ℝ => (f : α → ℝ) z.1 + z.2) Q.Q :=
    hf_aem.add measurable_snd.aemeasurable
  have hpair : AEMeasurable (fun z : α × ℝ => (z.1, (f : α → ℝ) z.1 + z.2)) Q.Q :=
    measurable_fst.aemeasurable.prodMk hY
  exact Measure.isProbabilityMeasure_map hpair

/-- The empirical squared-loss difference (3.7), made total by assigning zero when `f = g`. -/
def zDiff {PX : Measure α} (f g : L2 PX) (z : α × ℝ) : ℝ :=
  if ‖f - g‖ = 0 then 0 else
    ((z.2 - (f : α → ℝ) z.1) ^ 2 - (z.2 - (g : α → ℝ) z.1) ^ 2) / ‖f - g‖

def responseMap (f : α → ℝ) (z : α × ℝ) : α × ℝ :=
  (z.1, f z.1 + z.2)

lemma responseLaw_eq_map (Q : Measure (α × ℝ)) (f : α → ℝ) :
    responseLaw Q f = Q.map (responseMap f) := rfl

lemma responseMap_aemeasurable {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    (f : L2 PX) : AEMeasurable (responseMap (f : α → ℝ)) Q.Q := by
  have hfst : Measure.QuasiMeasurePreserving Prod.fst Q.Q PX :=
    ⟨measurable_fst, by rw [Q.first_marginal]⟩
  have hf_aem : AEMeasurable (fun z : α × ℝ => (f : α → ℝ) z.1) Q.Q :=
    (MeasureTheory.Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hfst |>.aemeasurable
  have hY : AEMeasurable (fun z : α × ℝ => (f : α → ℝ) z.1 + z.2) Q.Q :=
    hf_aem.add measurable_snd.aemeasurable
  exact measurable_fst.aemeasurable.prodMk hY

lemma responseLaw_fst_marginal {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    (f : L2 PX) : (responseLaw Q.Q (f : α → ℝ)).map Prod.fst = PX := by
  rw [responseLaw_eq_map]
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
    (responseMap_aemeasurable Q f)]
  simpa [responseMap, Function.comp_def] using Q.first_marginal

lemma memLp_l2_sub_coeff {PX : Measure α} (f g : L2 PX) :
    MemLp (fun x => (f : α → ℝ) x - (g : α → ℝ) x) 2 PX :=
  (MeasureTheory.Lp.memLp f).sub (MeasureTheory.Lp.memLp g)

lemma memLp_l2_add_sub_coeff {PX : Measure α} (fstar f g : L2 PX) :
    MemLp (fun x =>
      ((fstar : α → ℝ) x - (f : α → ℝ) x) +
      ((fstar : α → ℝ) x - (g : α → ℝ) x)) 2 PX :=
  (MeasureTheory.Lp.memLp fstar).sub (MeasureTheory.Lp.memLp f) |>.add
    ((MeasureTheory.Lp.memLp fstar).sub (MeasureTheory.Lp.memLp g))

lemma integral_comp_fst_of_map {PX : Measure α} {Q : Measure (α × ℝ)}
    (hmap : Q.map Prod.fst = PX) {u : α → ℝ} (hu : AEStronglyMeasurable u PX) :
    ∫ z : α × ℝ, u z.1 ∂Q = ∫ x, u x ∂PX := by
  have hu' : AEStronglyMeasurable u (Measure.map Prod.fst Q) := by rwa [hmap]
  have h := integral_map (μ := Q) measurable_fst.aemeasurable (f := u) hu'
  simpa [hmap] using h.symm

lemma integrable_mul_comp_fst {PX : Measure α} {Q : Measure (α × ℝ)}
    (hmap : Q.map Prod.fst = PX) {u v : α → ℝ}
    (hu : MemLp u 2 PX) (hv : MemLp v 2 PX) :
    Integrable (fun z : α × ℝ => u z.1 * v z.1) Q := by
  have huQ : MemLp (fun z : α × ℝ => u z.1) 2 Q := memLp_comp_fst hmap hu
  have hvQ : MemLp (fun z : α × ℝ => v z.1) 2 Q := memLp_comp_fst hmap hv
  exact huQ.integrable_mul hvQ

lemma integrable_mul_noise {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    {u : α → ℝ} (hu : MemLp u 2 PX) :
    Integrable (fun z : α × ℝ => u z.1 * z.2) Q.Q := by
  have huQ : MemLp (fun z : α × ℝ => u z.1) 2 Q.Q :=
    memLp_comp_fst Q.first_marginal hu
  exact huQ.integrable_mul (noise_memLp_two Q)

lemma bernstein_four {PX : Measure α} (C : FunctionClass PX) {f g : L2 PX}
    (hf : f ∈ C.F) (hg : g ∈ C.F) :
    Integrable (fun x => ((f : α → ℝ) x - (g : α → ℝ) x) ^ 4) PX ∧
      (∫ x, ((f : α → ℝ) x - (g : α → ℝ) x) ^ 4 ∂PX) ≤
        C.L * ‖f - g‖ ^ 2 := by
  let u : α → ℝ := fun x => (f : α → ℝ) x - (g : α → ℝ) x
  have hbern := C.bernstein f hf g hg 2 (by norm_num)
  have hpow : (fun x => |u x| ^ (2 * 2)) = fun x => (u x) ^ 4 := by
    funext x
    norm_num
    exact abs_pow_four (u x)
  have hint : Integrable (fun x => (u x) ^ 4) PX := by
    simpa [u, hpow] using hbern.1
  have hb : (∫ x, (u x) ^ 4 ∂PX) ≤ C.L * ‖f - g‖ ^ 2 := by
    have h := hbern.2
    have hfac : (((Nat.factorial 2 : ℕ) : ℝ) / 2) * C.L ^ (2 - 1) * ‖f - g‖ ^ 2 =
        C.L * ‖f - g‖ ^ 2 := by norm_num
    rw [hpow, hfac] at h
    simpa [u] using h
  exact ⟨hint, hb⟩

lemma integrable_sq_of_four {μ : Measure α} [IsFiniteMeasure μ] {u : α → ℝ}
    (hu : AEStronglyMeasurable u μ)
    (h4 : Integrable (fun x => (u x) ^ 4) μ) :
    Integrable (fun x => (u x) ^ 2) μ := by
  have hsum : Integrable (fun x => (1 : ℝ) + (u x) ^ 4) μ :=
    (integrable_const (1 : ℝ)).add h4
  refine hsum.mono' (hu.pow 2) ?_
  filter_upwards with x
  have hx : 0 ≤ (u x) ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hx]
  nlinarith [sq_nonneg ((u x) ^ 2 - 1)]

lemma memLp_square_two_of_four {μ : Measure α} {u : α → ℝ}
    (hu : AEStronglyMeasurable u μ)
    (h4 : Integrable (fun x => (u x) ^ 4) μ) :
    MemLp (fun x => (u x) ^ 2) 2 μ := by
  refine (memLp_two_iff_integrable_sq (hu.pow 2)).2 ?_
  have hfun : (fun x => ((u ^ 2) x) ^ 2) = fun x => (u x) ^ 4 := by
    funext x
    simp [pow_two]
    ring
  rw [hfun]
  exact h4

lemma memLp_two_of_four {μ : Measure α} [IsFiniteMeasure μ] {u : α → ℝ}
    (hu : AEStronglyMeasurable u μ)
    (h4 : Integrable (fun x => (u x) ^ 4) μ) :
    MemLp u 2 μ :=
  (memLp_two_iff_integrable_sq hu).2 (integrable_sq_of_four hu h4)

lemma integral_sq_mul_sq_le_sqrt {μ : Measure α} {u v : α → ℝ}
    (hu2 : MemLp (fun x => (u x) ^ 2) 2 μ)
    (hv2 : MemLp (fun x => (v x) ^ 2) 2 μ) :
    (∫ x, (u x) ^ 2 * (v x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, (u x) ^ 4 ∂μ) * Real.sqrt (∫ x, (v x) ^ 4 ∂μ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hu2' : MemLp (fun x => (u x) ^ 2) (ENNReal.ofReal 2) μ := by simpa using hu2
  have hv2' : MemLp (fun x => (v x) ^ 2) (ENNReal.ofReal 2) μ := by simpa using hv2
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ)
    (f := fun x => (u x) ^ 2) (g := fun x => (v x) ^ 2)
    (p := 2) (q := 2) hpq hu2' hv2'
  have hL : (∫ x, ‖(u x) ^ 2‖ * ‖(v x) ^ 2‖ ∂μ) =
      ∫ x, (u x) ^ 2 * (v x) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (sq_nonneg _)]
  rw [hL] at h
  simpa [Real.sqrt_eq_rpow, ← pow_mul, show (4 : ℕ) = 2 * 2 by norm_num] using h

lemma zDiff_aemeasurable {PX : Measure α} {P : Measure (α × ℝ)}
    (hmap : P.map Prod.fst = PX) (f g : L2 PX) :
    AEMeasurable (zDiff f g) P := by
  have hfst : Measure.QuasiMeasurePreserving Prod.fst P PX :=
    ⟨measurable_fst, by rw [hmap]⟩
  have hf : AEMeasurable (fun z : α × ℝ => (f : α → ℝ) z.1) P :=
    (MeasureTheory.Lp.aestronglyMeasurable f).aemeasurable.comp_quasiMeasurePreserving hfst
  have hg : AEMeasurable (fun z : α × ℝ => (g : α → ℝ) z.1) P :=
    (MeasureTheory.Lp.aestronglyMeasurable g).aemeasurable.comp_quasiMeasurePreserving hfst
  by_cases hr : ‖f - g‖ = 0
  · have hconst : AEMeasurable (fun _ : α × ℝ => (0 : ℝ)) P :=
      aemeasurable_const (μ := P) (b := (0 : ℝ))
    have hz : zDiff f g = fun _ : α × ℝ => (0 : ℝ) := by
      funext z
      simp [zDiff, hr]
    rw [hz]
    exact hconst
  · have h1 : AEMeasurable (fun z : α × ℝ => (z.2 - (f : α → ℝ) z.1) ^ 2) P :=
      (measurable_snd.aemeasurable.sub hf).pow_const 2
    have h2 : AEMeasurable (fun z : α × ℝ => (z.2 - (g : α → ℝ) z.1) ^ 2) P :=
      (measurable_snd.aemeasurable.sub hg).pow_const 2
    have hq := (h1.sub h2).div_const ‖f - g‖
    have hz : zDiff f g = fun z : α × ℝ =>
        ((z.2 - (f : α → ℝ) z.1) ^ 2 - (z.2 - (g : α → ℝ) z.1) ^ 2) / ‖f - g‖ := by
      funext z
      simp [zDiff, hr]
    rw [hz]
    exact hq

lemma zDiff_responseMap_eq {PX : Measure α} (fstar f g : L2 PX)
    (z : α × ℝ) (hr : ‖f - g‖ ≠ 0) :
    zDiff f g (responseMap (fstar : α → ℝ) z) =
      (((g : α → ℝ) z.1 - (f : α → ℝ) z.1) *
        (((fstar : α → ℝ) z.1 - (f : α → ℝ) z.1) +
         ((fstar : α → ℝ) z.1 - (g : α → ℝ) z.1))) / ‖f - g‖ +
      2 * (((g : α → ℝ) z.1 - (f : α → ℝ) z.1) * z.2) / ‖f - g‖ := by
  unfold zDiff responseMap
  rw [if_neg hr]
  ring

lemma zDiff_expectation_responseLaw {PX : Measure α} {σ : ℝ}
    (Q : NoiseLaw PX σ) (fstar f g : L2 PX)
    (hr : ‖f - g‖ ≠ 0) :
    ∫ z : α × ℝ, zDiff f g z ∂responseLaw Q.Q (fstar : α → ℝ) =
      (‖fstar - f‖ ^ 2 - ‖fstar - g‖ ^ 2) / ‖f - g‖ := by
  haveI : IsProbabilityMeasure Q.Q := Q.prob
  have hmarg : (responseLaw Q.Q (fstar : α → ℝ)).map Prod.fst = PX :=
    responseLaw_fst_marginal Q fstar
  have hmap_aem := responseMap_aemeasurable Q fstar
  have hz_aem : AEStronglyMeasurable (zDiff f g)
      (responseLaw Q.Q (fstar : α → ℝ)) :=
    (zDiff_aemeasurable hmarg f g).aestronglyMeasurable
  have hd_mem : MemLp (fun x => (g : α → ℝ) x - (f : α → ℝ) x) 2 PX := by
    simpa [sub_eq_add_neg] using memLp_l2_sub_coeff g f
  have hsum_mem : MemLp (fun x =>
      ((fstar : α → ℝ) x - (f : α → ℝ) x) +
      ((fstar : α → ℝ) x - (g : α → ℝ) x)) 2 PX :=
    memLp_l2_add_sub_coeff fstar f g
  have hint_cross : Integrable (fun z : α × ℝ =>
      ((g : α → ℝ) z.1 - (f : α → ℝ) z.1) *
      (((fstar : α → ℝ) z.1 - (f : α → ℝ) z.1) +
       ((fstar : α → ℝ) z.1 - (g : α → ℝ) z.1))) Q.Q :=
    integrable_mul_comp_fst Q.first_marginal hd_mem hsum_mem
  have hint_noise : Integrable (fun z : α × ℝ =>
      ((g : α → ℝ) z.1 - (f : α → ℝ) z.1) * z.2) Q.Q :=
    integrable_mul_noise Q hd_mem
  change ∫ y : α × ℝ, zDiff f g y ∂(Q.Q.map (responseMap (fstar : α → ℝ))) =
    (‖fstar - f‖ ^ 2 - ‖fstar - g‖ ^ 2) / ‖f - g‖
  rw [integral_map hmap_aem hz_aem]
  have hfun : (fun z : α × ℝ => zDiff f g (responseMap (fstar : α → ℝ) z)) =
      fun z => (1 / ‖f - g‖) *
        ((((g : α → ℝ) z.1 - (f : α → ℝ) z.1) *
          (((fstar : α → ℝ) z.1 - (f : α → ℝ) z.1) +
           ((fstar : α → ℝ) z.1 - (g : α → ℝ) z.1))) +
        2 * (((g : α → ℝ) z.1 - (f : α → ℝ) z.1) * z.2)) := by
    funext z
    rw [zDiff_responseMap_eq fstar f g z hr]
    field_simp [hr]
  rw [hfun]
  rw [integral_const_mul]
  rw [integral_add hint_cross (hint_noise.const_mul 2)]
  rw [integral_const_mul]
  have hnoise_zero : ∫ z : α × ℝ,
      ((g : α → ℝ) z.1 - (f : α → ℝ) z.1) * z.2 ∂Q.Q = 0 := by
    have hu : ∫ z : α × ℝ, ((g - f : L2 PX) : α → ℝ) z.1 * z.2 ∂Q.Q = 0 :=
      integral_noise_mul_eq_zero Q (g - f)
    have hfst : Measure.QuasiMeasurePreserving Prod.fst Q.Q PX :=
      ⟨measurable_fst, by rw [Q.first_marginal]⟩
    have hsub_ae : (fun z : α × ℝ => ((g - f : L2 PX) : α → ℝ) z.1) =ᵐ[Q.Q]
        fun z : α × ℝ => (g : α → ℝ) z.1 - (f : α → ℝ) z.1 := by
      have h := hfst.ae_eq_comp (Lp.coeFn_sub (p := 2) (μ := PX) g f)
      simpa [Function.comp_def, Pi.sub_apply] using h
    refine (integral_congr_ae ?_).trans hu
    filter_upwards [hsub_ae] with z hz
    rw [hz]
  rw [hnoise_zero]
  simp only [mul_zero, add_zero]
  have hxint : ∫ z : α × ℝ,
      ((g : α → ℝ) z.1 - (f : α → ℝ) z.1) *
      (((fstar : α → ℝ) z.1 - (f : α → ℝ) z.1) +
       ((fstar : α → ℝ) z.1 - (g : α → ℝ) z.1)) ∂Q.Q =
      ∫ x, ((g : α → ℝ) x - (f : α → ℝ) x) *
      (((fstar : α → ℝ) x - (f : α → ℝ) x) +
       ((fstar : α → ℝ) x - (g : α → ℝ) x)) ∂PX := by
    exact integral_comp_fst_of_map Q.first_marginal
      (hd_mem.1.mul hsum_mem.1)
  rw [hxint]
  have hp : (fun x => ((g : α → ℝ) x - (f : α → ℝ) x) *
      (((fstar : α → ℝ) x - (f : α → ℝ) x) +
       ((fstar : α → ℝ) x - (g : α → ℝ) x))) =
      fun x => ((fstar : α → ℝ) x - (f : α → ℝ) x) ^ 2 -
        ((fstar : α → ℝ) x - (g : α → ℝ) x) ^ 2 := by
    funext x
    ring
  rw [hp]
  have hsub_int : Integrable (fun x => ((fstar : α → ℝ) x - (f : α → ℝ) x) ^ 2) PX :=
    (memLp_l2_sub_coeff fstar f).integrable_sq
  have hsubg_int : Integrable (fun x => ((fstar : α → ℝ) x - (g : α → ℝ) x) ^ 2) PX :=
    (memLp_l2_sub_coeff fstar g).integrable_sq
  rw [integral_sub hsub_int hsubg_int]
  rw [lp_norm_sq_eq_integral_sub (PX := PX) fstar f,
    lp_norm_sq_eq_integral_sub (PX := PX) fstar g]
  field_simp [hr]

lemma zDiff_expectation_ge {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    (fstar f g : L2 PX) {Ccoef δ : ℝ} (hC : 3 ≤ Ccoef) (hδ : 0 < δ)
    (hr : ‖f - g‖ ≠ 0) (hgclose : ‖fstar - g‖ ≤ δ)
    (hfar : Ccoef * δ ≤ ‖f - g‖) :
    (Ccoef - 2) * δ ≤
      ∫ z : α × ℝ, zDiff f g z ∂responseLaw Q.Q (fstar : α → ℝ) := by
  let A : ℝ := ‖f - g‖
  let B : ℝ := ‖fstar - f‖
  let C : ℝ := ‖fstar - g‖
  have hApos : 0 < A := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
  have htri : A ≤ B + C := by
    have h := norm_add_le (f - fstar) (fstar - g)
    have heq : (f - fstar) + (fstar - g) = f - g := by abel
    rw [heq, norm_sub_rev f fstar] at h
    simpa [A, B, C] using h
  have hBgeC : C ≤ B := by
    have hfar' : Ccoef * δ ≤ A := hfar
    have hCδ : δ ≤ Ccoef * δ := by nlinarith
    have hC' : C ≤ δ := hgclose
    nlinarith
  have hBmC : 0 ≤ B - C := by linarith
  have hratio : 1 ≤ (B + C) / A := by
    rw [one_le_div hApos]
    exact htri
  have hfactor : (B ^ 2 - C ^ 2) / A = (B - C) * ((B + C) / A) := by
    field_simp [hApos.ne']
    ring
  have hmain : B - C ≤ (B ^ 2 - C ^ 2) / A := by
    rw [hfactor]
    have hm := mul_le_mul_of_nonneg_left hratio hBmC
    nlinarith
  have hfinal : (Ccoef - 2) * δ ≤ B - C := by
    have hC' : C ≤ δ := hgclose
    have hfar' : Ccoef * δ ≤ A := hfar
    nlinarith
  calc
    (Ccoef - 2) * δ ≤ B - C := hfinal
    _ ≤ ∫ z : α × ℝ, zDiff f g z ∂responseLaw Q.Q (fstar : α → ℝ) := by
      rw [zDiff_expectation_responseLaw Q fstar f g hr]
      simpa [A, B, C] using hmain

lemma zDiff_memLp_two_and_variance_le {PX : Measure α} {σ : ℝ}
    (Q : NoiseLaw PX σ) (C : FunctionClass PX)
    {fstar f g : L2 PX} (hfstar : fstar ∈ C.F) (hf : f ∈ C.F) (hg : g ∈ C.F)
    {Ccoef δ : ℝ} (hC : 3 ≤ Ccoef) (hδ : 0 < δ)
    (hr : ‖f - g‖ ≠ 0)
    (hgclose : ‖fstar - g‖ ≤ δ)
    (hfar : Ccoef * δ ≤ ‖f - g‖) :
    MemLp (zDiff f g) 2 (responseLaw Q.Q (fstar : α → ℝ)) ∧
      ProbabilityTheory.variance (zDiff f g) (responseLaw Q.Q (fstar : α → ℝ)) ≤
        2 * C.L * (1 + 2 / Ccoef) + 4 * σ ^ 2 := by
  letI : IsProbabilityMeasure PX := C.prob
  letI : IsProbabilityMeasure Q.Q := Q.prob
  let P : Measure (α × ℝ) := responseLaw Q.Q (fstar : α → ℝ)
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_responseLaw Q fstar
  let anorm : ℝ := ‖f - g‖
  let a : α → ℝ := fun x => (g : α → ℝ) x - (f : α → ℝ) x
  let b : α → ℝ := fun x => (fstar : α → ℝ) x - (f : α → ℝ) x
  let c : α → ℝ := fun x => (fstar : α → ℝ) x - (g : α → ℝ) x
  let u : α → ℝ := fun x => a x / anorm
  let xBase : α → ℝ := fun x => u x * (b x + c x)
  let xQ : α × ℝ → ℝ := fun z => xBase z.1
  let yQ : α × ℝ → ℝ := fun z => 2 * u z.1 * z.2
  let w : L2 PX := anorm⁻¹ • (g - f)
  have hanorm_pos : 0 < anorm := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul]
    change ‖anorm⁻¹‖ * ‖g - f‖ = 1
    have hgf : ‖g - f‖ = anorm := norm_sub_rev g f
    rw [hgf, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hanorm_pos.le)]
    field_simp [hanorm_pos.ne']
  have hw_coe : (w : α → ℝ) =ᵐ[PX] u := by
    filter_upwards [Lp.coeFn_smul anorm⁻¹ (g - f),
      Lp.coeFn_sub (p := 2) (μ := PX) g f] with x hsm hsub
    simp only [Pi.smul_apply] at hsm
    rw [hsm, hsub]
    simp [u, a, anorm, Pi.smul_apply, Pi.sub_apply, div_eq_mul_inv, mul_comm]
  have hw_sm : AEStronglyMeasurable (w : α → ℝ) PX :=
    MeasureTheory.Lp.aestronglyMeasurable w
  have hu_sm : AEStronglyMeasurable u PX := hw_sm.congr hw_coe

  have h4a0 := bernstein_four C hg hf
  have h4a : Integrable (fun x => (a x) ^ 4) PX := by simpa [a] using h4a0.1
  have h4a_bound : (∫ x, (a x) ^ 4 ∂PX) ≤ C.L * anorm ^ 2 := by
    have := h4a0.2
    simpa [a, anorm, norm_sub_rev] using this
  have h4b0 := bernstein_four C hfstar hf
  have h4b : Integrable (fun x => (b x) ^ 4) PX := by simpa [b] using h4b0.1
  have h4b_bound : (∫ x, (b x) ^ 4 ∂PX) ≤ C.L * ‖fstar - f‖ ^ 2 := by
    simpa [b] using h4b0.2
  have h4c0 := bernstein_four C hfstar hg
  have h4c : Integrable (fun x => (c x) ^ 4) PX := by simpa [c] using h4c0.1
  have h4c_bound : (∫ x, (c x) ^ 4 ∂PX) ≤ C.L * ‖fstar - g‖ ^ 2 := by
    simpa [c] using h4c0.2

  have hb_sm : AEStronglyMeasurable b PX :=
    (MeasureTheory.Lp.aestronglyMeasurable fstar).sub
      (MeasureTheory.Lp.aestronglyMeasurable f)
  have hc_sm : AEStronglyMeasurable c PX :=
    (MeasureTheory.Lp.aestronglyMeasurable fstar).sub
      (MeasureTheory.Lp.aestronglyMeasurable g)

  have hu4_eq : (fun x => (u x) ^ 4) = fun x => anorm⁻¹ ^ 4 * (a x) ^ 4 := by
    funext x
    simp [u, div_eq_mul_inv]
    ring
  have hu4 : Integrable (fun x => (u x) ^ 4) PX := by
    rw [hu4_eq]
    exact h4a.const_mul (anorm⁻¹ ^ 4)
  have hu2sq : MemLp (fun x => (u x) ^ 2) 2 PX :=
    memLp_square_two_of_four hu_sm hu4
  have hb2sq : MemLp (fun x => (b x) ^ 2) 2 PX :=
    memLp_square_two_of_four hb_sm h4b
  have hc2sq : MemLp (fun x => (c x) ^ 2) 2 PX :=
    memLp_square_two_of_four hc_sm h4c
  have hxBase_sm : AEStronglyMeasurable xBase PX :=
    hu_sm.mul (hb_sm.add hc_sm)
  have hub2_int : Integrable (fun x => (u x) ^ 2 * (b x) ^ 2) PX :=
    hu2sq.integrable_mul hb2sq
  have huc2_int : Integrable (fun x => (u x) ^ 2 * (c x) ^ 2) PX :=
    hu2sq.integrable_mul hc2sq
  have hbase2_sm : AEStronglyMeasurable (fun x => (xBase x) ^ 2) PX := hxBase_sm.pow 2
  have hbase2_int : Integrable (fun x => (xBase x) ^ 2) PX := by
    have hrhs : Integrable (fun x =>
        2 * ((u x) ^ 2 * (b x) ^ 2) + 2 * ((u x) ^ 2 * (c x) ^ 2)) PX :=
      (hub2_int.const_mul 2).add (huc2_int.const_mul 2)
    refine hrhs.mono' hbase2_sm ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hbc : (b x + c x) ^ 2 ≤ 2 * (b x) ^ 2 + 2 * (c x) ^ 2 := by
      nlinarith [sq_nonneg (b x - c x)]
    have hux : 0 ≤ (u x) ^ 2 := sq_nonneg _
    calc
      (xBase x) ^ 2 = (u x) ^ 2 * (b x + c x) ^ 2 := by simp [xBase, mul_pow]
      _ ≤ (u x) ^ 2 * (2 * (b x) ^ 2 + 2 * (c x) ^ 2) :=
        mul_le_mul_of_nonneg_left hbc hux
      _ = 2 * ((u x) ^ 2 * (b x) ^ 2) + 2 * ((u x) ^ 2 * (c x) ^ 2) := by ring
  have hxBase_mem : MemLp xBase 2 PX :=
    (memLp_two_iff_integrable_sq hxBase_sm).2 hbase2_int

  have hxQ : MemLp xQ 2 Q.Q := memLp_comp_fst Q.first_marginal hxBase_mem
  have huQ_sm : AEStronglyMeasurable (fun z : α × ℝ => u z.1) Q.Q :=
    (memLp_comp_fst Q.first_marginal
      ((memLp_two_iff_integrable_sq hu_sm).2 (integrable_sq_of_four hu_sm hu4))).aestronglyMeasurable
  have hyQ_sm : AEStronglyMeasurable yQ Q.Q :=
    ((huQ_sm.const_mul 2).mul measurable_snd.aestronglyMeasurable)
  have hnoise_usq := noise_second_moment_mul_le Q (fun x => sq_nonneg (u x)) hu2sq
  have hy2_int : Integrable (fun z : α × ℝ => (yQ z) ^ 2) Q.Q := by
    have h4 : Integrable (fun z : α × ℝ => 4 * ((u z.1) ^ 2 * z.2 ^ 2)) Q.Q :=
      hnoise_usq.1.const_mul 4
    convert h4 using 1
    simp [yQ]
    ring
  have hyQ : MemLp yQ 2 Q.Q :=
    (memLp_two_iff_integrable_sq hyQ_sm).2 hy2_int
  have hcomp_sm : AEStronglyMeasurable (fun z : α × ℝ =>
      zDiff f g (responseMap (fstar : α → ℝ) z)) Q.Q := by
    have hmap_aem := responseMap_aemeasurable Q fstar
    have hzsm : AEStronglyMeasurable (zDiff f g) (Q.Q.map (responseMap (fstar : α → ℝ))) :=
      (zDiff_aemeasurable (responseLaw_fst_marginal Q fstar) f g).aestronglyMeasurable
    exact hzsm.comp_aemeasurable hmap_aem
  have hcomp_mem : MemLp (fun z : α × ℝ =>
      zDiff f g (responseMap (fstar : α → ℝ) z)) 2 Q.Q := by
    have hxy : MemLp (fun z => xQ z + yQ z) 2 Q.Q := hxQ.add hyQ
    have hfun : (fun z : α × ℝ => zDiff f g (responseMap (fstar : α → ℝ) z)) =
        fun z => xQ z + yQ z := by
      funext z
      rw [zDiff_responseMap_eq fstar f g z hr]
      simp [xQ, yQ, xBase, u, a, b, c]
      field_simp [hanorm_pos.ne']
      ring
    rw [hfun]
    exact hxy
  have hP_sm : AEStronglyMeasurable (zDiff f g) P :=
    (zDiff_aemeasurable (responseLaw_fst_marginal Q fstar) f g).aestronglyMeasurable
  have hz_mem : MemLp (zDiff f g) 2 P := by
    have hmap_aem := responseMap_aemeasurable Q fstar
    have hmap_eq : Q.Q.map (responseMap (fstar : α → ℝ)) = P := rfl
    exact (memLp_map_measure_iff (hmap_eq ▸ hP_sm) hmap_aem).2 (by simpa [hmap_eq] using hcomp_mem)

  have hw_sq_integral : (∫ x, (u x) ^ 2 ∂PX) = 1 := by
    have hcong : (∫ x, ((w : α → ℝ) x) ^ 2 ∂PX) = ∫ x, (u x) ^ 2 ∂PX := by
      refine integral_congr_ae ?_
      filter_upwards [hw_coe] with x hx
      simp [hx]
    rw [← hcong, ← lp_norm_sq_eq_integral (PX := PX) w, hw_norm]
    norm_num

  have hu2_b_int : Integrable (fun x => (u x) ^ 2) PX :=
    integrable_sq_of_four hu_sm hu4
  have hu4_int_eq : (∫ x, (u x) ^ 4 ∂PX) = anorm⁻¹ ^ 4 * ∫ x, (a x) ^ 4 ∂PX := by
    rw [hu4_eq, integral_const_mul]
  have hu4_bound : (∫ x, (u x) ^ 4 ∂PX) ≤ C.L / anorm ^ 2 := by
    rw [hu4_int_eq]
    have h := mul_le_mul_of_nonneg_left h4a_bound (by positivity : 0 ≤ anorm⁻¹ ^ 4)
    calc
      anorm⁻¹ ^ 4 * ∫ x, (a x) ^ 4 ∂PX
          ≤ anorm⁻¹ ^ 4 * (C.L * anorm ^ 2) := h
      _ = C.L / anorm ^ 2 := by
        field_simp [hanorm_pos.ne']
  have hsqrt_u : Real.sqrt (∫ x, (u x) ^ 4 ∂PX) ≤ Real.sqrt C.L / anorm := by
    refine (Real.sqrt_le_sqrt hu4_bound).trans_eq ?_
    rw [Real.sqrt_div C.L_pos.le, Real.sqrt_sq hanorm_pos.le]
  have hsqrt_b : Real.sqrt (∫ x, (b x) ^ 4 ∂PX) ≤ Real.sqrt C.L * ‖fstar - f‖ := by
    refine (Real.sqrt_le_sqrt h4b_bound).trans_eq ?_
    rw [Real.sqrt_mul C.L_pos.le, Real.sqrt_sq (norm_nonneg _)]
  have hsqrt_c : Real.sqrt (∫ x, (c x) ^ 4 ∂PX) ≤ Real.sqrt C.L * ‖fstar - g‖ := by
    refine (Real.sqrt_le_sqrt h4c_bound).trans_eq ?_
    rw [Real.sqrt_mul C.L_pos.le, Real.sqrt_sq (norm_nonneg _)]
  have hub_bound : (∫ x, (u x) ^ 2 * (b x) ^ 2 ∂PX) ≤
      C.L * ‖fstar - f‖ / anorm := by
    have hcs := integral_sq_mul_sq_le_sqrt hu2sq hb2sq
    have hmul := mul_le_mul hsqrt_u hsqrt_b (Real.sqrt_nonneg _)
      (div_nonneg (Real.sqrt_nonneg _) hanorm_pos.le)
    calc
      (∫ x, (u x) ^ 2 * (b x) ^ 2 ∂PX)
          ≤ Real.sqrt (∫ x, (u x) ^ 4 ∂PX) *
              Real.sqrt (∫ x, (b x) ^ 4 ∂PX) := hcs
      _ ≤ (Real.sqrt C.L / anorm) * (Real.sqrt C.L * ‖fstar - f‖) := hmul
      _ = C.L * ‖fstar - f‖ / anorm := by
        rw [div_mul_eq_mul_div, ← mul_assoc, Real.mul_self_sqrt C.L_pos.le]
  have huc_bound : (∫ x, (u x) ^ 2 * (c x) ^ 2 ∂PX) ≤
      C.L * ‖fstar - g‖ / anorm := by
    have hcs := integral_sq_mul_sq_le_sqrt hu2sq hc2sq
    have hmul := mul_le_mul hsqrt_u hsqrt_c (Real.sqrt_nonneg _)
      (div_nonneg (Real.sqrt_nonneg _) hanorm_pos.le)
    calc
      (∫ x, (u x) ^ 2 * (c x) ^ 2 ∂PX)
          ≤ Real.sqrt (∫ x, (u x) ^ 4 ∂PX) *
              Real.sqrt (∫ x, (c x) ^ 4 ∂PX) := hcs
      _ ≤ (Real.sqrt C.L / anorm) * (Real.sqrt C.L * ‖fstar - g‖) := hmul
      _ = C.L * ‖fstar - g‖ / anorm := by
        rw [div_mul_eq_mul_div, ← mul_assoc, Real.mul_self_sqrt C.L_pos.le]
  have hbase2_bound : (∫ x, (xBase x) ^ 2 ∂PX) ≤
      2 * C.L * (1 + 2 / Ccoef) := by
    have hrhs : Integrable (fun x =>
        2 * ((u x) ^ 2 * (b x) ^ 2) + 2 * ((u x) ^ 2 * (c x) ^ 2)) PX :=
      (hub2_int.const_mul 2).add (huc2_int.const_mul 2)
    have hmono : (∫ x, (xBase x) ^ 2 ∂PX) ≤
        ∫ x, 2 * ((u x) ^ 2 * (b x) ^ 2) + 2 * ((u x) ^ 2 * (c x) ^ 2) ∂PX := by
      refine integral_mono_ae hbase2_int hrhs ?_
      filter_upwards with x
      have hbc : (b x + c x) ^ 2 ≤ 2 * (b x) ^ 2 + 2 * (c x) ^ 2 := by
        nlinarith [sq_nonneg (b x - c x)]
      have hux : 0 ≤ (u x) ^ 2 := sq_nonneg _
      calc
        (xBase x) ^ 2 = (u x) ^ 2 * (b x + c x) ^ 2 := by simp [xBase, mul_pow]
        _ ≤ (u x) ^ 2 * (2 * (b x) ^ 2 + 2 * (c x) ^ 2) :=
          mul_le_mul_of_nonneg_left hbc hux
        _ = 2 * ((u x) ^ 2 * (b x) ^ 2) + 2 * ((u x) ^ 2 * (c x) ^ 2) := by ring
    have hsplit : (∫ x, 2 * ((u x) ^ 2 * (b x) ^ 2) +
        2 * ((u x) ^ 2 * (c x) ^ 2) ∂PX) =
        2 * (∫ x, (u x) ^ 2 * (b x) ^ 2 ∂PX) +
        2 * (∫ x, (u x) ^ 2 * (c x) ^ 2 ∂PX) := by
      rw [integral_add (hub2_int.const_mul 2) (huc2_int.const_mul 2),
        integral_const_mul, integral_const_mul]
    have htri : ‖fstar - f‖ ≤ anorm + δ := by
      calc
        ‖fstar - f‖ = ‖(fstar - g) + (g - f)‖ := by abel
        _ ≤ ‖fstar - g‖ + ‖g - f‖ := norm_add_le _ _
        _ ≤ δ + anorm := add_le_add hgclose (le_of_eq (norm_sub_rev g f))
        _ = anorm + δ := add_comm _ _
    have hratio : (‖fstar - f‖ + ‖fstar - g‖) / anorm ≤ 1 + 2 / Ccoef := by
      have hnum : ‖fstar - f‖ + ‖fstar - g‖ ≤ anorm + 2 * δ := by linarith
      have hδle : δ ≤ anorm / Ccoef := by
        have hCpos : 0 < Ccoef := by linarith
        rw [le_div_iff₀ hCpos]
        nlinarith [hfar]
      calc
        (‖fstar - f‖ + ‖fstar - g‖) / anorm
            ≤ (anorm + 2 * δ) / anorm := by
              exact div_le_div_of_nonneg_right hnum hanorm_pos.le
        _ ≤ (anorm + 2 * (anorm / Ccoef)) / anorm := by
              gcongr
        _ = 1 + 2 / Ccoef := by
              field_simp [hanorm_pos.ne']
    calc
      (∫ x, (xBase x) ^ 2 ∂PX)
          ≤ ∫ x, 2 * ((u x) ^ 2 * (b x) ^ 2) +
              2 * ((u x) ^ 2 * (c x) ^ 2) ∂PX := hmono
      _ = 2 * (∫ x, (u x) ^ 2 * (b x) ^ 2 ∂PX) +
            2 * (∫ x, (u x) ^ 2 * (c x) ^ 2 ∂PX) := hsplit
      _ ≤ 2 * (C.L * ‖fstar - f‖ / anorm) +
            2 * (C.L * ‖fstar - g‖ / anorm) := by gcongr
      _ = 2 * C.L * ((‖fstar - f‖ + ‖fstar - g‖) / anorm) := by
            field_simp [hanorm_pos.ne']
      _ ≤ 2 * C.L * (1 + 2 / Ccoef) := by
            exact mul_le_mul_of_nonneg_left hratio (by nlinarith [C.L_pos])

  have hxQ2_int : Integrable (fun z : α × ℝ => (xQ z) ^ 2) Q.Q := hxQ.integrable_sq
  have hxy_int : Integrable (fun z : α × ℝ => xQ z * yQ z) Q.Q :=
    hxQ.integrable_mul hyQ
  let hcross : α → ℝ := fun x => 2 * (u x) ^ 2 * (b x + c x)
  have hcross_sm : AEStronglyMeasurable hcross PX :=
    ((hu_sm.pow 2).const_mul 2).mul (hb_sm.add hc_sm)
  have hcross_prod : Integrable (fun z : α × ℝ => hcross z.1 * z.2) Q.Q := by
    convert hxy_int using 2
    simp only [xQ, yQ, xBase, hcross]
    ring
  have hcross_zero : (∫ z : α × ℝ, xQ z * yQ z ∂Q.Q) = 0 := by
    have hzero := integral_noise_mul_eq_zero_of_aestronglyMeasurable Q hcross_sm hcross_prod
    have hcong : (∫ z : α × ℝ, xQ z * yQ z ∂Q.Q) =
        ∫ z : α × ℝ, hcross z.1 * z.2 ∂Q.Q := by
      apply integral_congr_ae
      filter_upwards with z
      simp [xQ, yQ, xBase, hcross]
      ring
    exact hcong.trans hzero

  have hnoise_int_bound : (∫ z : α × ℝ, (u z.1) ^ 2 * z.2 ^ 2 ∂Q.Q) ≤ σ ^ 2 := by
    have h := hnoise_usq.2
    simpa [hw_sq_integral] using h
  have hyQ2_int : Integrable (fun z : α × ℝ => (yQ z) ^ 2) Q.Q := hy2_int
  have hyQ2_bound : (∫ z : α × ℝ, (yQ z) ^ 2 ∂Q.Q) ≤ 4 * σ ^ 2 := by
    have hEq : (fun z : α × ℝ => (yQ z) ^ 2) =
        fun z => 4 * ((u z.1) ^ 2 * z.2 ^ 2) := by
      funext z
      simp [yQ]
      ring
    rw [hEq, integral_const_mul]
    nlinarith

  have hzQ2_bound : (∫ z : α × ℝ,
      (zDiff f g (responseMap (fstar : α → ℝ) z)) ^ 2 ∂Q.Q) ≤
        2 * C.L * (1 + 2 / Ccoef) + 4 * σ ^ 2 := by
    have hEq : (fun z : α × ℝ => (zDiff f g (responseMap (fstar : α → ℝ) z)) ^ 2) =
        fun z => (xQ z + yQ z) ^ 2 := by
      funext z
      congr 1
      rw [zDiff_responseMap_eq fstar f g z hr]
      simp [xQ, yQ, xBase, u, a, b, c]
      field_simp [hanorm_pos.ne']
      ring
    rw [hEq]
    have hExp : (fun z : α × ℝ => (xQ z + yQ z) ^ 2) =
        fun z => (xQ z) ^ 2 + (2 * (xQ z * yQ z) + (yQ z) ^ 2) := by
      funext z; ring
    rw [hExp]
    have h2xy_int : Integrable (fun z : α × ℝ => 2 * (xQ z * yQ z)) Q.Q := hxy_int.const_mul 2
    have htail_int : Integrable (fun z : α × ℝ => 2 * (xQ z * yQ z) + (yQ z) ^ 2) Q.Q :=
      h2xy_int.add hyQ2_int
    rw [integral_add hxQ2_int htail_int, integral_add h2xy_int hyQ2_int,
      integral_const_mul, hcross_zero]
    have hxBound : (∫ z : α × ℝ, (xQ z) ^ 2 ∂Q.Q) ≤
        2 * C.L * (1 + 2 / Ccoef) := by
      have hpx := integral_comp_fst_of_map Q.first_marginal
        (u := fun x => (xBase x) ^ 2) hbase2_sm
      rw [show (∫ z : α × ℝ, (xQ z) ^ 2 ∂Q.Q) =
          ∫ x, (xBase x) ^ 2 ∂PX by simpa [xQ] using hpx]
      exact hbase2_bound
    linarith [hxBound, hyQ2_bound]

  have hP2_sm : AEStronglyMeasurable (fun z : α × ℝ => (zDiff f g z) ^ 2) P := hP_sm.pow 2
  have hzP2_int : Integrable (fun y : α × ℝ => (zDiff f g y) ^ 2) P := hz_mem.integrable_sq
  have hmap_integral := integral_map (μ := Q.Q) (responseMap_aemeasurable Q fstar)
    (f := fun y : α × ℝ => (zDiff f g y) ^ 2) hP2_sm
  have hzP2_bound : (∫ y : α × ℝ, (zDiff f g y) ^ 2 ∂P) ≤
      2 * C.L * (1 + 2 / Ccoef) + 4 * σ ^ 2 := by
    have hmap_eq : Q.Q.map (responseMap (fstar : α → ℝ)) = P := rfl
    rw [← hmap_eq] at *
    rw [hmap_integral]
    exact hzQ2_bound
  have hvar_le : ProbabilityTheory.variance (zDiff f g) P ≤
      ∫ y : α × ℝ, (zDiff f g y) ^ 2 ∂P := by
    rw [ProbabilityTheory.variance_eq_sub hz_mem]
    simp only [Pi.pow_apply]
    nlinarith [sq_nonneg (∫ y : α × ℝ, zDiff f g y ∂P)]
  refine ⟨hz_mem, ?_⟩
  exact hvar_le.trans hzP2_bound

/-- Product sample law for an i.i.d. sample. -/
def sampleLaw (Q : Measure (α × ℝ)) (n : ℕ) : Measure (Fin n → α × ℝ) :=
  Measure.pi (fun _ : Fin n => Q)

/-- Joint law of an uncontaminated sample and the sample after contamination. -/
structure ContaminatedJointLaw {α : Type*} [MeasurableSpace α] (n m : ℕ)
    (Qclean : Measure (α × ℝ)) where
  law : Measure ((Fin n → α × ℝ) × (Fin n → α × ℝ))
  prob : IsProbabilityMeasure law
  first_marginal : law.map Prod.fst = sampleLaw Qclean n
  admissible : ∀ᵐ p ∂law, ChangedAtMost n m p.1 p.2

/-- First half of a sample vector. -/
def firstHalf (n : ℕ) (x : Fin n → ℝ) : List ℝ :=
  (List.finRange (n / 2)).map (fun i => x (i.castLE (Nat.div_le_self n 2)))

/-- Second half of a sample vector (zero-padded for odd `n`). -/
def secondHalf (n : ℕ) (x : Fin n → ℝ) : List ℝ :=
  (List.finRange (n / 2)).map (fun i =>
    if h : n / 2 + i.val < n then x ⟨n / 2 + i.val, h⟩ else 0)

/-- The modified trimmed mean of Lemma 3.6. -/
def trimmedMean (n : ℕ) (ζ : ℝ) (x : Fin n → ℝ) : ℝ :=
  let m := n / 2
  let L := (firstHalf n x).mergeSort (· ≤ ·)
  let kα := Nat.ceil (ζ * (m : ℝ))
  let kβ := Nat.floor ((1 - ζ) * (m : ℝ))
  let αstar := L.getD (kα - 1) 0
  let βstar := L.getD (kβ - 1) 0
  let second := secondHalf n x
  ((2 / (n : ℝ)) * (second.map (fun y => min βstar (max αstar y))).sum)

/-- The pairwise comparison test (3.8). -/
def pairwiseTest {PX : Measure α} (f g : L2 PX) (n : ℕ) (ζ : ℝ)
    (sample : Fin n → α × ℝ) : Prop :=
  0 < trimmedMean n ζ (fun i => zDiff f g (sample i))

lemma nat_floor_one_sub_mul_eq (m : ℕ) (ζ : ℝ) (hm : 0 < m) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) :
    Nat.floor ((1 - ζ) * (m : ℝ)) = m - Nat.ceil (ζ * (m : ℝ)) := by
  let k := Nat.ceil (ζ * (m : ℝ))
  have hkpos : 0 < k := (Nat.ceil_pos).mpr (mul_pos hζ0 (Nat.cast_pos.mpr hm))
  have hkne : k ≠ 0 := Nat.ne_of_gt hkpos
  have hceil := (Nat.ceil_eq_iff hkne).mp rfl
  have hgz0 : 0 ≤ (1 - ζ) * (m : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hζ1) (Nat.cast_nonneg _)
  have hk_le_m : k ≤ m := by
    apply Nat.ceil_le.mpr
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hζ1 hm0]
  have hmz_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_m
  apply (Nat.floor_eq_iff hgz0).mpr
  constructor
  · rw [hmz_cast]
    have : (1 - ζ) * (m : ℝ) = (m : ℝ) - ζ * (m : ℝ) := by ring
    rw [this]
    exact sub_le_sub_left hceil.2 (m : ℝ)
  · rw [hmz_cast]
    have : (1 - ζ) * (m : ℝ) = (m : ℝ) - ζ * (m : ℝ) := by ring
    rw [this]
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hkpos), Nat.cast_one]
    linarith [hceil.1, hkm1]

lemma firstHalf_length (n : ℕ) (x : Fin n → ℝ) : (firstHalf n x).length = n / 2 := by
  simp [firstHalf]

lemma secondHalf_length (n : ℕ) (x : Fin n → ℝ) : (secondHalf n x).length = n / 2 := by
  simp [secondHalf]

/-- Clipping to the interval `[a,b]` used by the trimmed mean. -/
def clipTo (a b x : ℝ) : ℝ := min b (max a x)

lemma clipTo_mono {a a' b b' x : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    clipTo a b x ≤ clipTo a' b' x := by
  unfold clipTo
  exact min_le_min hb (max_le_max ha le_rfl)

lemma clipTo_neg {a b x : ℝ} (hab : a ≤ b) :
    clipTo (-b) (-a) (-x) = - clipTo a b x := by
  unfold clipTo
  rcases le_total x a with hxa | hax
  · have h1 : max a x = a := max_eq_left hxa
    have h2 : min b a = a := min_eq_right hab
    have h3 : max (-b) (-x) = -x := max_eq_right (by linarith)
    have h4 : min (-a) (-x) = -a := min_eq_left (by linarith)
    rw [h1, h2, h3, h4]
  · rcases le_total x b with hxb | hbx
    · have h1 : max a x = x := max_eq_right hax
      have h2 : min b x = x := min_eq_right hxb
      have h3 : max (-b) (-x) = -x := max_eq_right (by linarith)
      have h4 : min (-a) (-x) = -x := min_eq_right (by linarith [hax])
      rw [h1, h2, h3, h4]
    · have h1 : max a x = x := max_eq_right hax
      have h2 : min b x = b := min_eq_left hbx
      have h3 : max (-b) (-x) = -b := max_eq_left (by linarith)
      have h4 : min (-a) (-b) = -b := min_eq_right (by linarith)
      rw [h1, h2, h3, h4]

lemma mergeSort_neg (l : List ℝ) :
    (l.map (fun x : ℝ => -x)).mergeSort (· ≤ ·) =
      ((l.mergeSort (· ≤ ·)).reverse.map (fun x : ℝ => -x)) := by
  let z := l.mergeSort (· ≤ ·)
  have hz : z.SortedLE := List.sortedLE_mergeSort
  have hrev : (z.reverse.map (fun x : ℝ => -x)).SortedLE := by
    have hanti : StrictAnti (fun x : ℝ => -x) := by
      intro a b hab
      simpa using neg_lt_neg hab
    exact (hanti.sortedLE_listMap).mpr (by simpa using hz.reverse)
  have hperm : List.Perm ((l.map (fun x : ℝ => -x)).mergeSort (· ≤ ·))
      (z.reverse.map (fun x : ℝ => -x)) := by
    have h1 : List.Perm ((l.map (fun x : ℝ => -x)).mergeSort (· ≤ ·))
        (l.map (fun x : ℝ => -x)) := List.mergeSort_perm _ _
    have h2 : List.Perm (z.map (fun x : ℝ => -x)) (l.map (fun x : ℝ => -x)) := by
      simpa [z] using (List.mergeSort_perm l (· ≤ ·)).map (fun x : ℝ => -x)
    have h3 : List.Perm (z.map (fun x : ℝ => -x))
        (z.reverse.map (fun x : ℝ => -x)) := by
      have hr : List.Perm z z.reverse := List.perm_reverse.mpr (List.Perm.refl z)
      exact hr.map (fun x : ℝ => -x)
    exact h1.trans ((h2.symm.trans h3))
  exact List.Perm.eq_of_sortedLE List.sortedLE_mergeSort hrev hperm

lemma list_sum_map_neg (l : List ℝ) :
    (l.map (fun y : ℝ => -y)).sum = - l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_comm]

lemma list_getElem_congr_idx {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i = j) : l[i] = l[j] := by
  cases hij
  rfl

lemma trimmedMean_neg_le_of_eq (m : ℕ) (hm : 2 ≤ m) (x : Fin (2 * m) → ℝ)
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ : ζ < 1 / 4) :
    trimmedMean (2 * m) ζ (fun i => -x i) ≤ -trimmedMean (2 * m) ζ x := by
  let l := firstHalf (2 * m) x
  let z := l.mergeSort (· ≤ ·)
  let k := Nat.ceil (ζ * (m : ℝ))
  have hz_sorted : z.SortedLE := List.sortedLE_mergeSort
  have hz_len : z.length = m := by
    simp [z, l, firstHalf]
  have hmpos : 0 < m := by omega
  have hk_pos : 1 ≤ k := by
    exact Nat.succ_le_of_lt ((Nat.ceil_pos).mpr (mul_pos hζ0 (Nat.cast_pos.mpr hmpos)))
  have hk_le_half : k ≤ m / 2 := by
    apply Nat.ceil_le.mpr
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hq : 1 ≤ m / 2 := by omega
    have hqreal : (1 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hq
    have hm_le : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : m ≤ 2 * (m / 2) + 1)
    have hquarter : (m : ℝ) / 4 ≤ ((m / 2 : ℕ) : ℝ) := by
      nlinarith [hm_le, hqreal]
    have hzlt : ζ * (m : ℝ) < (m : ℝ) / 4 := by
      have : ζ * (m : ℝ) < (1 / 4 : ℝ) * (m : ℝ) := by
        exact mul_lt_mul_of_pos_right hζ (Nat.cast_pos.mpr hmpos)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
    exact le_of_lt (lt_of_lt_of_le hzlt hquarter)
  have hk_lt_m : k < m := by
    have : k ≤ m / 2 := hk_le_half
    omega
  have h2k_le : 2 * k ≤ m := by
    have := hk_le_half
    omega
  have hβ : Nat.floor ((1 - ζ) * (m : ℝ)) = m - k := by
    apply nat_floor_one_sub_mul_eq m ζ hmpos hζ0 (by linarith)
  have hk_le_m : k ≤ m := le_of_lt hk_lt_m
  have hidx_old_low : k - 1 < z.length := by omega
  have hidx_old_up : m - k - 1 < z.length := by omega
  have hidx_new_low : k < z.length := by omega
  have hidx_new_up : m - k < z.length := by omega
  have hidx_rev_old_low : k - 1 < z.reverse.length := by simpa [List.length_reverse]
  have hidx_rev_old_up : m - k - 1 < z.reverse.length := by simpa [List.length_reverse]
  have hlow_le : z[k - 1]'hidx_old_low ≤ z[k]'hidx_new_low := by
    exact hz_sorted.getElem_le_getElem_of_le (by omega)
  have hup_le : z[m - k - 1]'hidx_old_up ≤ z[m - k]'hidx_new_up := by
    exact hz_sorted.getElem_le_getElem_of_le (by omega)
  have hbig_order : z[k]'hidx_new_low ≤ z[m - k]'hidx_new_up := by
    exact hz_sorted.getElem_le_getElem_of_le (by omega)
  have hfirst_neg : firstHalf (2 * m) (fun i => -x i) =
      l.map (fun y : ℝ => -y) := by
    simp [firstHalf, l, List.map_map, Function.comp_def]
  have hsort_neg := mergeSort_neg l
  have hzneg : (firstHalf (2 * m) (fun i => -x i)).mergeSort (· ≤ ·) =
      z.reverse.map (fun y : ℝ => -y) := by
    simpa [hfirst_neg, z] using hsort_neg
  have hsecond_neg : secondHalf (2 * m) (fun i => -x i) =
      (secondHalf (2 * m) x).map (fun y : ℝ => -y) := by
    simp only [secondHalf, List.map_map, Function.comp_def]
    apply congrArg (List.map · (List.finRange (2 * m / 2)))
    funext a
    by_cases h : m + a.val < 2 * m <;> simp [h]
  have hpoint : ∀ y : ℝ,
      clipTo (((z.reverse.map (fun t : ℝ => -t)).getD (k - 1) 0))
        (((z.reverse.map (fun t : ℝ => -t)).getD (m - k - 1) 0)) (-y) ≤
      - clipTo (z.getD (k - 1) 0) (z.getD (m - k - 1) 0) y := by
    intro y
    have hnewlow : (z.reverse.map (fun t : ℝ => -t)).getD (k - 1) 0 =
        - z[m - k]'hidx_new_up := by
      have hidx_map : k - 1 < (z.reverse.map (fun t : ℝ => -t)).length := by
        simpa [List.length_map, List.length_reverse] using hidx_old_low
      rw [List.getD_eq_getElem _ _ hidx_map]
      rw [List.getElem_map]
      have hrev : z.reverse[k - 1]'hidx_rev_old_low =
          z[z.length - 1 - (k - 1)]'(by omega) :=
        List.getElem_reverse hidx_rev_old_low
      have hzrev : z.reverse[k - 1]'hidx_rev_old_low = z[m - k]'hidx_new_up := by
        rw [hrev]
        exact list_getElem_congr_idx z (by omega) hidx_new_up (by omega)
      exact congrArg Neg.neg hzrev
    have hnewup : (z.reverse.map (fun t : ℝ => -t)).getD (m - k - 1) 0 =
        - z[k]'hidx_new_low := by
      have hidx_map : m - k - 1 < (z.reverse.map (fun t : ℝ => -t)).length := by
        simpa [List.length_map, List.length_reverse] using hidx_old_up
      rw [List.getD_eq_getElem _ _ hidx_map]
      rw [List.getElem_map]
      have hrev : z.reverse[m - k - 1]'hidx_rev_old_up =
          z[z.length - 1 - (m - k - 1)]'(by omega) :=
        List.getElem_reverse hidx_rev_old_up
      have hzrev : z.reverse[m - k - 1]'hidx_rev_old_up = z[k]'hidx_new_low := by
        rw [hrev]
        exact list_getElem_congr_idx z (by omega) hidx_new_low (by omega)
      exact congrArg Neg.neg hzrev
    have holdlow : z.getD (k - 1) 0 = z[k - 1]'hidx_old_low :=
      List.getD_eq_getElem _ _ hidx_old_low
    have holdup : z.getD (m - k - 1) 0 = z[m - k - 1]'hidx_old_up :=
      List.getD_eq_getElem _ _ hidx_old_up
    rw [hnewlow, hnewup, holdlow, holdup]
    calc
      clipTo (-z[m - k]'hidx_new_up) (-z[k]'hidx_new_low) (-y) =
          - clipTo (z[k]'hidx_new_low) (z[m - k]'hidx_new_up) y :=
        clipTo_neg hbig_order
      _ ≤ - clipTo (z[k - 1]'hidx_old_low) (z[m - k - 1]'hidx_old_up) y := by
        gcongr
        exact clipTo_mono hlow_le hup_le
  have hsum_le :
      ((secondHalf (2 * m) x).map (fun y => clipTo
        (((z.reverse.map (fun t : ℝ => -t)).getD (k - 1) 0))
        (((z.reverse.map (fun t : ℝ => -t)).getD (m - k - 1) 0)) (-y))).sum ≤
      ((secondHalf (2 * m) x).map (fun y => - clipTo
        (z.getD (k - 1) 0) (z.getD (m - k - 1) 0) y)).sum := by
    exact List.sum_le_sum (fun y _ => hpoint y)
  have hsum_neg :
      ((secondHalf (2 * m) x).map (fun y => - clipTo
        (z.getD (k - 1) 0) (z.getD (m - k - 1) 0) y)).sum =
      - ((secondHalf (2 * m) x).map (fun y => clipTo
        (z.getD (k - 1) 0) (z.getD (m - k - 1) 0) y)).sum := by
    have := list_sum_map_neg ((secondHalf (2 * m) x).map (fun y => clipTo
      (z.getD (k - 1) 0) (z.getD (m - k - 1) 0) y))
    simpa [List.map_map, Function.comp_def] using this
  have hcoef : 0 ≤ 2 / ((2 * m : ℕ) : ℝ) := by positivity
  unfold trimmedMean
  simp only [Nat.mul_div_cancel_left m (by decide : 0 < 2)]
  rw [hfirst_neg]
  rw [show ((l.map (fun y : ℝ => -y)).mergeSort (· ≤ ·)) =
      z.reverse.map (fun y : ℝ => -y) by simpa [z] using hsort_neg]
  rw [show Nat.floor ((1 - ζ) * (m : ℝ)) = m - k by exact hβ]
  rw [hsecond_neg]
  rw [List.map_map]
  have hh : ((secondHalf (2 * m) x).map (fun y => clipTo
        (((z.reverse.map (fun t : ℝ => -t)).getD (k - 1) 0))
        (((z.reverse.map (fun t : ℝ => -t)).getD (m - k - 1) 0)) (-y))).sum ≤
      -((secondHalf (2 * m) x).map (fun y => clipTo
        (z.getD (k - 1) 0) (z.getD (m - k - 1) 0) y)).sum :=
    hsum_le.trans_eq hsum_neg
  have hmul := mul_le_mul_of_nonneg_left hh hcoef
  simpa [Function.comp_def, mul_neg] using hmul

lemma zDiff_swap {PX : Measure α} (f g : L2 PX) (z : α × ℝ)
    (hr : ‖f - g‖ ≠ 0) :
    zDiff g f z = - zDiff f g z := by
  unfold zDiff
  have hgf : ‖g - f‖ = ‖f - g‖ := norm_sub_rev g f
  rw [if_neg (by simpa [hgf] using hr), if_neg hr, hgf]
  ring

lemma pairwiseTest_antisymm {PX : Measure α} (f g : L2 PX) {n m : ℕ}
    (hn : n = 2 * m) (hm : 2 ≤ m) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ : ζ < 1 / 4)
    (sample : Fin n → α × ℝ) (hr : ‖f - g‖ ≠ 0) :
    pairwiseTest f g n ζ sample → ¬ pairwiseTest g f n ζ sample := by
  subst n
  intro hfg hgf
  unfold pairwiseTest at hfg hgf
  have hneg := trimmedMean_neg_le_of_eq m hm (fun i => zDiff f g (sample i)) hζ0 hζ
  have hfun : (fun i : Fin (2 * m) => zDiff g f (sample i)) =
      fun i => - zDiff f g (sample i) := by
    funext i
    exact zDiff_swap f g (sample i) hr
  have hneg' : trimmedMean (2 * m) ζ (fun i => zDiff g f (sample i)) ≤
      -trimmedMean (2 * m) ζ (fun i => zDiff f g (sample i)) := by
    simpa [hfun] using hneg
  linarith

/-! ### Finite-sample contamination and the trimmed-mean black box -/

/-- A strong contaminated sample of `n` copies of a law on `β`, with at most `m`
coordinates changed. -/
structure ContaminatedSampleLaw {β : Type*} [MeasurableSpace β]
    (P : Measure β) (n m : ℕ) where
  law : Measure ((Fin n → β) × (Fin n → β))
  prob : IsProbabilityMeasure law
  first_marginal : law.map Prod.fst = Measure.pi (fun _ : Fin n => P)
  admissible : ∀ᵐ p ∂law, ChangedAtMost n m p.2 p.1

def ContaminatedJointLaw.toSampleLaw {α : Type*} [MeasurableSpace α] {n m : ℕ}
    {Qclean : Measure (α × ℝ)} (D : ContaminatedJointLaw n m Qclean) :
    ContaminatedSampleLaw Qclean n m where
  law := D.law
  prob := D.prob
  first_marginal := D.first_marginal
  admissible := by
    filter_upwards [D.admissible] with p hp
    exact changedAtMost_symm hp

/-- The statement (3.6) of the Lugosi--Mendelson trimmed-mean lemma. This is the
one external concentration estimate used in the proof of Lemma 3.7; the paper cites
Lugosi and Mendelson [2021] for its proof. -/
axiom trimmed_mean_concentration
    {β : Type*} [MeasurableSpace β] (P : Measure β) [IsProbabilityMeasure P]
    (X : β → ℝ) (hX : AEMeasurable X P)
    (hX_int : Integrable X P)
    (hX_sq_int : Integrable (fun x => (X x) ^ 2) P)
    {n m : ℕ} (hn : n = 2 * m)
    (D : ContaminatedSampleLaw P n m)
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ : ζ < 1 / 4) :
    D.law {p | 10 * Real.sqrt ζ * Real.sqrt (ProbabilityTheory.variance X P) <
        |trimmedMean n ζ (fun i => X (p.2 i)) - ∫ x, X x ∂P|} ≤
      ENNReal.ofReal (4 * Real.exp (-(ζ * (n : ℝ) / 24)))

/-- The fixed universal constants used in Corollary 3.8. The paper allows any
`a ≤ 1/192` and any sufficiently small contamination constant; `1/100000` gives a
convenient explicit choice. -/
def paperA : ℝ := 1 / 100000
def paperB : ℝ := 1 / 100000

lemma lemma_3_7 {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    (C : FunctionClass PX) {fstar f g : L2 PX}
    (hfstar : fstar ∈ C.F) (hf : f ∈ C.F) (hg : g ∈ C.F)
    {Ccoef δ : ℝ} (hC : 3 ≤ Ccoef) (hδ : 0 < δ)
    (hr : ‖f - g‖ ≠ 0) (hgclose : ‖fstar - g‖ ≤ δ)
    (hfar : Ccoef * δ ≤ ‖f - g‖)
    {n m : ℕ} (hn : n = 2 * m) (hnpos : 0 < n)
    (D : ContaminatedJointLaw n m (responseLaw Q.Q (fstar : α → ℝ)))
    {ε ζ ρ : ℝ} (hε : 0 ≤ ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hζeq : ζ = 8 * ε + 24 * Real.log (4 / ρ) / (n : ℝ))
    (hζ0 : 0 < ζ) (hζ4 : ζ < 1 / 4) :
    D.law {p | 200 * Real.sqrt (C.L + σ ^ 2) *
          Real.sqrt (ε + Real.log (4 / ρ) / (n : ℝ)) <
        |trimmedMean n ζ (fun i => zDiff f g (p.2 i)) -
          ∫ z : α × ℝ, zDiff f g z ∂responseLaw Q.Q (fstar : α → ℝ)|} ≤
      ENNReal.ofReal ρ := by
  let P : Measure (α × ℝ) := responseLaw Q.Q (fstar : α → ℝ)
  let S : ℝ := C.L + σ ^ 2
  let xvar : α × ℝ → ℝ := zDiff f g
  have hPprob : IsProbabilityMeasure P := isProbabilityMeasure_responseLaw Q fstar
  letI : IsProbabilityMeasure P := hPprob
  have hz := zDiff_memLp_two_and_variance_le Q C hfstar hf hg hC hδ hr hgclose hfar
  have hz_mem : MemLp xvar 2 P := hz.1
  have hvar_le_B : ProbabilityTheory.variance xvar P ≤
      2 * C.L * (1 + 2 / Ccoef) + 4 * σ ^ 2 := hz.2
  have hCpos : 0 < Ccoef := by linarith
  have hfrac : 2 / Ccoef ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hCpos (by norm_num)]
    nlinarith
  have hB_le : 2 * C.L * (1 + 2 / Ccoef) + 4 * σ ^ 2 ≤ 8 * S := by
    have h1 : 2 * C.L * (1 + 2 / Ccoef) ≤ 2 * C.L * (1 + 2 / 3) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (by nlinarith [C.L_pos])
    have h2 : 2 * C.L * (1 + 2 / 3) = (10 / 3 : ℝ) * C.L := by ring
    have hLnonneg : 0 ≤ C.L := C.L_pos.le
    have hSn : 0 ≤ σ ^ 2 := sq_nonneg σ
    dsimp [S]
    nlinarith
  have hvar_8 : ProbabilityTheory.variance xvar P ≤ 8 * S := hvar_le_B.trans hB_le
  have hsqrt_var : Real.sqrt (ProbabilityTheory.variance xvar P) ≤ Real.sqrt (8 * S) :=
    Real.sqrt_le_sqrt hvar_8

  have hSpos : 0 < S := by dsimp [S]; nlinarith [C.L_pos, sq_nonneg σ]
  have hlog_nonneg : 0 ≤ Real.log (4 / ρ) / (n : ℝ) := by
    have hlogpos : 0 ≤ Real.log (4 / ρ) := by
      apply Real.log_nonneg
      rw [one_le_div hρ0]
      linarith
    exact div_nonneg hlogpos (Nat.cast_nonneg n)
  have hT_nonneg : 0 ≤ ε + Real.log (4 / ρ) / (n : ℝ) := add_nonneg hε hlog_nonneg
  have hζ_le : ζ ≤ 24 * (ε + Real.log (4 / ρ) / (n : ℝ)) := by
    rw [hζeq]
    ring_nf
    nlinarith [hε]
  have hsqrtζ_le : Real.sqrt ζ ≤ Real.sqrt 24 *
      Real.sqrt (ε + Real.log (4 / ρ) / (n : ℝ)) := by
    refine (Real.sqrt_le_sqrt hζ_le).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)]
  have hs24 : Real.sqrt 24 ≤ 5 := by
    have h := Real.sqrt_le_sqrt (show (24 : ℝ) ≤ 25 by norm_num)
    rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    exact h
  have hs8 : Real.sqrt 8 ≤ 3 := by
    have h := Real.sqrt_le_sqrt (show (8 : ℝ) ≤ 9 by norm_num)
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    exact h
  have hconst : 10 * Real.sqrt 24 * Real.sqrt 8 ≤ 200 := by
    nlinarith [Real.sqrt_nonneg 24, Real.sqrt_nonneg 8]
  let TV : ℝ := Real.sqrt (ε + Real.log (4 / ρ) / (n : ℝ))
  let SV : ℝ := Real.sqrt S
  have hTVnn : 0 ≤ TV := Real.sqrt_nonneg _
  have hSVnn : 0 ≤ SV := Real.sqrt_nonneg _
  have hthresh_le : 10 * Real.sqrt ζ * Real.sqrt (ProbabilityTheory.variance xvar P) ≤
      200 * SV * TV := by
    have hA : 10 * Real.sqrt ζ ≤ 10 * (Real.sqrt 24 * TV) := by
      exact mul_le_mul_of_nonneg_left hsqrtζ_le (by norm_num)
    have hB : Real.sqrt (ProbabilityTheory.variance xvar P) ≤ Real.sqrt 8 * SV := by
      refine hsqrt_var.trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have hmul := mul_le_mul hA hB (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg 24) hTVnn))
    calc
      10 * Real.sqrt ζ * Real.sqrt (ProbabilityTheory.variance xvar P)
          ≤ (10 * (Real.sqrt 24 * TV)) * (Real.sqrt 8 * SV) := hmul
      _ = (10 * Real.sqrt 24 * Real.sqrt 8) * (TV * SV) := by ring
      _ ≤ 200 * (TV * SV) := by
        exact mul_le_mul_of_nonneg_right hconst (mul_nonneg hTVnn hSVnn)
      _ = 200 * SV * TV := by ring

  have hXaem : AEMeasurable xvar P :=
    zDiff_aemeasurable (responseLaw_fst_marginal Q fstar) f g
  have hXint : Integrable xvar P := hz_mem.integrable (by norm_num)
  have hXsqint : Integrable (fun z => (xvar z) ^ 2) P := hz_mem.integrable_sq
  have hax := trimmed_mean_concentration P xvar hXaem hXint hXsqint hn
    D.toSampleLaw hζ0 hζ4
  have hsubset : {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) | 200 * Real.sqrt S *
        Real.sqrt (ε + Real.log (4 / ρ) / (n : ℝ)) <
      |trimmedMean n ζ (fun i => zDiff f g (p.2 i)) - ∫ z : α × ℝ, xvar z ∂P|} ⊆
      {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
        10 * Real.sqrt ζ * Real.sqrt (ProbabilityTheory.variance xvar P) <
      |trimmedMean n ζ (fun i => xvar (p.2 i)) - ∫ z : α × ℝ, xvar z ∂P|} := by
    intro p hp
    exact lt_of_le_of_lt hthresh_le hp
  have hlog_bound : 4 * Real.exp (-(ζ * (n : ℝ) / 24)) ≤ ρ := by
    have hζn : ζ * (n : ℝ) / 24 = ε * (n : ℝ) / 3 + Real.log (4 / ρ) := by
      rw [hζeq]
      field_simp [(Nat.cast_ne_zero.mpr hnpos.ne')]
      ring
    rw [hζn, neg_add, Real.exp_add]
    have hneglog : Real.exp (-Real.log (4 / ρ)) = ρ / 4 := by
      rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hρ0)]
      field_simp [hρ0.ne']
    rw [hneglog]
    have hexp_le : Real.exp (-(ε * (n : ℝ) / 3)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [mul_nonneg hε hn0]
    calc
      4 * (Real.exp (-(ε * (n : ℝ) / 3)) * (ρ / 4))
          = ρ * Real.exp (-(ε * (n : ℝ) / 3)) := by ring
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hexp_le hρ0.le
      _ = ρ := mul_one ρ
  calc
    D.law {p | 200 * Real.sqrt (C.L + σ ^ 2) *
          Real.sqrt (ε + Real.log (4 / ρ) / (n : ℝ)) <
        |trimmedMean n ζ (fun i => zDiff f g (p.2 i)) -
          ∫ z : α × ℝ, zDiff f g z ∂responseLaw Q.Q (fstar : α → ℝ)|}
        ≤ D.law {p | 10 * Real.sqrt ζ * Real.sqrt (ProbabilityTheory.variance xvar P) <
          |trimmedMean n ζ (fun i => xvar (p.2 i)) - ∫ z : α × ℝ, xvar z ∂P|} := by
          apply measure_mono
          simpa [S, P, xvar] using hsubset
    _ ≤ ENNReal.ofReal (4 * Real.exp (-(ζ * (n : ℝ) / 24))) := by
      simpa [ContaminatedJointLaw.toSampleLaw] using hax
    _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal hlog_bound

lemma corollary_3_8 {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    (C : FunctionClass PX) {fstar f g : L2 PX}
    (hfstar : fstar ∈ C.F) (hf : f ∈ C.F) (hg : g ∈ C.F)
    {Ccoef δ ε : ℝ} (hC : 3 ≤ Ccoef) (hδ : 0 < δ)
    (hr : ‖f - g‖ ≠ 0) (hgclose : ‖fstar - g‖ ≤ δ)
    (hfar : Ccoef * δ ≤ ‖f - g‖)
    {n m : ℕ} (hn : n = 2 * m) (hnpos : 0 < n)
    (D : ContaminatedJointLaw n m (responseLaw Q.Q (fstar : α → ℝ)))
    (hε0 : 0 ≤ ε) (hε64 : ε ≤ 1 / 64)
    (hεsmall : ε ≤ paperB * δ ^ 2 / (C.L + σ ^ 2)) :
    D.law {p | ¬ pairwiseTest f g n
        (8 * ε + 24 * paperA * δ ^ 2 / (C.L + σ ^ 2)) p.2} ≤
      ENNReal.ofReal (4 * Real.exp (-(paperA * (n : ℝ) * δ ^ 2 /
        (C.L + σ ^ 2)))) := by
  let S : ℝ := C.L + σ ^ 2
  have hSpos : 0 < S := by dsimp [S]; nlinarith [C.L_pos, sq_nonneg σ]
  have hδd : δ ≤ C.diam PX := by
    have hdiam : ‖f - g‖ ≤ C.diam PX := C.norm_le_diam hf hg
    have hC1 : 1 ≤ Ccoef := by linarith
    have h1 : δ ≤ Ccoef * δ := by nlinarith
    exact h1.trans (hfar.trans hdiam)
  have hδ2_le_S : δ ^ 2 ≤ S := by
    have hd2 : C.diam PX ^ 2 ≤ C.L := C.diam_sq_le_L
    have hdnn : 0 ≤ C.diam PX := C.diam_nonneg
    have hδnn : 0 ≤ δ := hδ.le
    have hsq : δ ^ 2 ≤ C.diam PX ^ 2 := sq_le_sq' (by linarith) hδd
    have hSnonneg : 0 ≤ S := hSpos.le
    have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
    dsimp [S]
    nlinarith
  let ζ : ℝ := 8 * ε + 24 * paperA * δ ^ 2 / S
  let ρ : ℝ := 4 * Real.exp (-(paperA * (n : ℝ) * δ ^ 2 / S))
  have hζ0 : 0 < ζ := by
    dsimp [ζ, paperA]
    positivity
  have hterm_le : 24 * paperA * δ ^ 2 / S ≤ 24 * paperA := by
    rw [div_le_iff₀ hSpos]
    have hpa : 0 ≤ paperA := by norm_num [paperA]
    nlinarith [hδ2_le_S, hpa]
  have hζ4 : ζ < 1 / 4 := by
    have hpa : paperA = 1 / 100000 := rfl
    have hterm24 : 24 * paperA ≤ 24 / 100000 := by rw [hpa]; norm_num
    have h8ε : 8 * ε ≤ 1 / 8 := by linarith
    dsimp [ζ]
    linarith
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  by_cases hρge : 1 ≤ ρ
  · haveI : IsProbabilityMeasure D.law := D.prob
    have hle1 : D.law {p | ¬ pairwiseTest f g n ζ p.2} ≤ 1 := by
      simpa using (measure_mono (μ := D.law) (Set.subset_univ _ :
        {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) | ¬ pairwiseTest f g n ζ p.2} ⊆ Set.univ))
    have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ρ := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hρge
    exact hle1.trans h1le
  · have hρlt : ρ < 1 := lt_of_not_ge hρge
    have hρle1 : ρ ≤ 1 := hρlt.le
    have hlog : Real.log (4 / ρ) = paperA * (n : ℝ) * δ ^ 2 / S := by
      have hratio : 4 / ρ = Real.exp (paperA * (n : ℝ) * δ ^ 2 / S) := by
        dsimp [ρ]
        rw [Real.exp_neg]
        field_simp [Real.exp_ne_zero, hρ0.ne']
      rw [hratio, Real.log_exp]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
    have hζeq : ζ = 8 * ε + 24 * Real.log (4 / ρ) / (n : ℝ) := by
      rw [hlog]
      dsimp [ζ]
      field_simp [hnR]
    have hlem := lemma_3_7 Q C hfstar hf hg hC hδ hr hgclose hfar hn hnpos
      D hε0 hρ0 hρle1 hζeq hζ0 hζ4
    let T : ℝ := ε + paperA * δ ^ 2 / S
    have hT_eq : T = ε + Real.log (4 / ρ) / (n : ℝ) := by
      dsimp [T]
      rw [hlog]
      field_simp [hnR]
    have hTnonneg : 0 ≤ T := by
      dsimp [T]
      have h1 : 0 ≤ ε := hε0
      have hpa : 0 ≤ paperA := by norm_num [paperA]
      have h2 : 0 ≤ paperA * δ ^ 2 / S := div_nonneg (mul_nonneg hpa (sq_nonneg δ)) hSpos.le
      linarith
    let Thresh : ℝ := 200 * Real.sqrt S * Real.sqrt T
    have hThresh_eq_lem : Thresh = 200 * Real.sqrt (C.L + σ ^ 2) *
        Real.sqrt (ε + Real.log (4 / ρ) / (n : ℝ)) := by
      change 200 * Real.sqrt S * Real.sqrt T =
        200 * Real.sqrt (C.L + σ ^ 2) * Real.sqrt (ε + Real.log (4 / ρ) / (n : ℝ))
      rw [hT_eq]
    have hEZ_ge : (Ccoef - 2) * δ ≤
        ∫ z : α × ℝ, zDiff f g z ∂responseLaw Q.Q (fstar : α → ℝ) :=
      zDiff_expectation_ge Q fstar f g hC hδ hr hgclose hfar
    have hδleEZ : δ ≤ ∫ z : α × ℝ, zDiff f g z ∂responseLaw Q.Q (fstar : α → ℝ) := by
      have hC2 : 1 ≤ Ccoef - 2 := by linarith
      nlinarith [hδ.le]
    have hT_le : T ≤ δ ^ 2 / (50000 * S) := by
      have hpa : paperA = 1 / 100000 := rfl
      have hpb : paperB = 1 / 100000 := rfl
      have hε' : ε ≤ δ ^ 2 / (100000 * S) := by
        calc
          ε ≤ paperB * δ ^ 2 / S := hεsmall
          _ = δ ^ 2 / (100000 * S) := by
            rw [hpb]
            field_simp [hSpos.ne']
      have hpaTerm : paperA * δ ^ 2 / S = δ ^ 2 / (100000 * S) := by
        rw [hpa]
        field_simp [hSpos.ne']
      dsimp [T]
      rw [hpaTerm]
      have hSpos' : 0 < 100000 * S := by positivity
      calc
        ε + δ ^ 2 / (100000 * S) ≤ δ ^ 2 / (100000 * S) + δ ^ 2 / (100000 * S) := by
          gcongr
        _ = δ ^ 2 / (50000 * S) := by
          field_simp [hSpos.ne']
          ring
    have hThresh_sq_le : Thresh ^ 2 ≤ 40000 * S * (δ ^ 2 / (50000 * S)) := by
      have hThresh_nonneg : 0 ≤ Thresh := by
        dsimp [Thresh]
        positivity
      have hsq : Thresh ^ 2 = 40000 * S * T := by
        dsimp [Thresh]
        rw [mul_pow, mul_pow, Real.sq_sqrt hSpos.le, Real.sq_sqrt hTnonneg]
        ring
      rw [hsq]
      have hm := mul_le_mul_of_nonneg_left hT_le (by positivity : 0 ≤ 40000 * S)
      simpa [mul_assoc] using hm
    have hThresh_sq_lt : Thresh ^ 2 < δ ^ 2 := by
      have hEq : 40000 * S * (δ ^ 2 / (50000 * S)) = (4 / 5 : ℝ) * δ ^ 2 := by
        field_simp [hSpos.ne']
        ring
      have hpos : 0 < δ ^ 2 := sq_pos_of_pos hδ
      nlinarith [hThresh_sq_le]
    have hThresh_nonneg : 0 ≤ Thresh := by dsimp [Thresh]; positivity
    have hThresh_lt : Thresh < δ := by
      have habs := (sq_lt_sq).mp hThresh_sq_lt
      rwa [abs_of_nonneg hThresh_nonneg, abs_of_nonneg hδ.le] at habs
    have hsubset : {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) | ¬ pairwiseTest f g n ζ p.2} ⊆
        {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
          Thresh < |trimmedMean n ζ (fun i => zDiff f g (p.2 i)) -
            ∫ z : α × ℝ, zDiff f g z ∂responseLaw Q.Q (fstar : α → ℝ)|} := by
      intro p hp
      unfold pairwiseTest at hp
      have hTmle : trimmedMean n ζ (fun i => zDiff f g (p.2 i)) ≤ 0 := not_lt.mp hp
      have hEZgt : Thresh <
          ∫ z : α × ℝ, zDiff f g z ∂responseLaw Q.Q (fstar : α → ℝ) :=
        lt_of_lt_of_le hThresh_lt hδleEZ
      have hneg : trimmedMean n ζ (fun i => zDiff f g (p.2 i)) -
          ∫ z : α × ℝ, zDiff f g z ∂responseLaw Q.Q (fstar : α → ℝ) < 0 := by
        linarith
      change Thresh < |trimmedMean n ζ (fun i => zDiff f g (p.2 i)) -
          ∫ z : α × ℝ, zDiff f g z ∂responseLaw Q.Q (fstar : α → ℝ)|
      rw [abs_of_neg hneg]
      linarith
    have hlem' : D.law {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
          Thresh < |trimmedMean n ζ (fun i => zDiff f g (p.2 i)) -
            ∫ z : α × ℝ, zDiff f g z ∂responseLaw Q.Q (fstar : α → ℝ)|} ≤
        ENNReal.ofReal ρ := by
      simpa [hThresh_eq_lem, S, ρ] using hlem
    calc
      D.law {p | ¬ pairwiseTest f g n ζ p.2}
          ≤ D.law {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
              Thresh < |trimmedMean n ζ (fun i => zDiff f g (p.2 i)) -
                ∫ z : α × ℝ, zDiff f g z ∂responseLaw Q.Q (fstar : α → ℝ)|} :=
            measure_mono hsubset
      _ ≤ ENNReal.ofReal ρ := hlem'
      _ = ENNReal.ofReal (4 * Real.exp (-(paperA * (n : ℝ) * δ ^ 2 /
            (C.L + σ ^ 2)))) := by rfl

/-! ### Local packing numbers and the pruned tree -/

/-- The local packing number `M_loc` from Definition 1.3. -/
def localPackingNumber {PX : Measure α} (C : FunctionClass PX) (η c : ℝ) : ℕ∞ :=
  ⨆ f : {f : L2 PX // f ∈ C.F},
    Metric.packingNumber (Real.toNNReal (η / c))
      (Metric.closedBall f.1 η ∩ C.F)

/-- The real packing cardinality when the local packing number is finite. -/
def localPackingNat {PX : Measure α} (C : FunctionClass PX) (η c : ℝ) : ℕ :=
  (localPackingNumber C η c).toNat

/-- Real logarithm of the local packing number, with the condition that it is finite
spelled out separately. -/
def localEntropy {PX : Measure α} (C : FunctionClass PX) (η c : ℝ) : ℝ :=
  Real.log (localPackingNat C η c : ℝ)

/-- Lemma 1.4 of the paper (Lemma 1.4 of Prasadan and Neykov [2026]): local packing
numbers are nonincreasing as the local radius increases. -/
axiom localPackingNumber_antitone
    {PX : Measure α} (C : FunctionClass PX) {η η' c : ℝ}
    (hη : 0 < η) (hη' : 0 < η') (hle : η ≤ η') :
    localPackingNumber C η' c ≤ localPackingNumber C η c

/-- A node label together with the finite levels and offspring sets of a truncated
pruned tree. Distinct nodes may carry the same `L²` label, as in Algorithm 1. -/
structure TreeData {PX : Measure α} (C : FunctionClass PX) (J : ℕ) where
  root : L2 PX
  level : ℕ → Finset (L2 PX)
  offspring : ℕ → L2 PX → Finset (L2 PX)

/-- The structural properties supplied by Algorithm 1 and Lemmas 3.3--3.5. The
finite-path bound is the truncation/extension form of Lemma 3.5 needed through level
`J` (see the note in the summary). -/
def Algorithm1Tree {PX : Measure α} (C : FunctionClass PX) (J : ℕ) (c : ℝ)
    (G : TreeData C J) : Prop :=
  let d := C.diam PX
  G.root ∈ C.F ∧
  G.level 1 = {G.root} ∧
  (∀ j, 1 ≤ j → j ≤ J → ∀ f ∈ G.level j, f ∈ C.F) ∧
  (∀ j, 1 ≤ j → j < J → ∀ f, G.offspring j f ⊆ G.level (j + 1)) ∧
  (∀ j, 2 ≤ j → j ≤ J → ∀ f ∈ G.level (j - 1),
      ∀ g ∈ C.F, ‖g - f‖ ≤ d / (2 : ℝ) ^ (j - 2) →
        ∃ h ∈ G.offspring (j - 1) f,
          ‖g - h‖ ≤ d / (((2 : ℝ) ^ (j - 2)) * c)) ∧
  (∀ j, 2 ≤ j → j ≤ J → ∀ f ∈ G.level (j - 1),
      ((G.offspring (j - 1) f).card : ℕ∞) ≤
        localPackingNumber C (d / (2 : ℝ) ^ (j - 2)) (2 * c)) ∧
  (∀ j, 2 ≤ j → j ≤ J → ∀ g ∈ C.F,
      (((G.level (j - 1)).filter
          (fun f => ‖f - g‖ ≤ d / (2 : ℝ) ^ (j - 2))).card : ℕ∞) ≤
        localPackingNumber C (d / (2 : ℝ) ^ (j - 2)) (2 * c)) ∧
  (∀ f : ℕ → L2 PX, f 1 = G.root →
      (∀ j, 1 ≤ j → j < J → f (j + 1) ∈ G.offspring j (f j)) →
      ∀ j₁ j₂, 1 ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ J →
        ‖f j₁ - f j₂‖ ≤ d * (2 + 4 * c) / (c * (2 : ℝ) ^ j₁))

/-- Finiteness of all local packing numbers needed to construct the truncated tree
through level `J`. This follows from the stopping condition and Lemma 1.4. -/
def TreeEntropyFinite {PX : Measure α} (C : FunctionClass PX) (J : ℕ) (c : ℝ) : Prop :=
  ∀ j, 2 ≤ j → j ≤ J →
    localPackingNumber C (C.diam PX / (2 : ℝ) ^ (j - 2)) (2 * c) ≠ ⊤

/-- Existence of the Algorithm 1 truncated tree when all required local packing
numbers are finite, citing Lemma 3.3 and Lemma 3.4 of Prasadan and Neykov [2026]
and the construction in Algorithm 1. -/
axiom exists_algorithm1_tree
    {PX : Measure α} (C : FunctionClass PX) (J : ℕ) (c : ℝ)
    (hfinite : TreeEntropyFinite C J c) :
    ∃ G : TreeData C J, Algorithm1Tree C J c G

/-- The scale `δ_j = d / (2^{j-1} (C + 1)) = d / (2^{j-2} c)` for `j ≥ 2`. -/
noncomputable def deltaAt {PX : Measure α} (C : FunctionClass PX) (c : ℝ) (j : ℕ) : ℝ :=
  C.diam PX / ((2 : ℝ) ^ (j - 1) * (c / 2))

lemma deltaAt_eq_cover {PX : Measure α} (C : FunctionClass PX) (c : ℝ)
    {j : ℕ} (hj : 2 ≤ j) :
    deltaAt C c j = C.diam PX / ((2 : ℝ) ^ (j - 2) * c) := by
  unfold deltaAt
  have hpow : (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ (j - 2) * 2 := by
    have hsub : j - 1 = (j - 2) + 1 := by omega
    rw [hsub, pow_succ]
  rw [hpow]
  ring_nf

lemma deltaAt_pos {PX : Measure α} (C : FunctionClass PX) {c : ℝ} (hc : 0 < c)
    (hd : 0 < C.diam PX) (j : ℕ) : 0 < deltaAt C c j := by
  unfold deltaAt
  have hpow : 0 < (2 : ℝ) ^ (j - 1) := by positivity
  have hhalf : 0 < c / 2 := by positivity
  positivity

lemma deltaAt_nonneg {PX : Measure α} (C : FunctionClass PX) {c : ℝ} (hc : 0 < c)
    (j : ℕ) : 0 ≤ deltaAt C c j := by
  unfold deltaAt
  have hpow : 0 < (2 : ℝ) ^ (j - 1) := by positivity
  have hhalf : 0 < c / 2 := by positivity
  exact div_nonneg C.diam_nonneg (mul_pos hpow hhalf).le

lemma deltaAt_succ_eq_half {PX : Measure α} (C : FunctionClass PX) {c : ℝ} (hc : 0 < c)
    {j : ℕ} (hj1 : 1 ≤ j) : deltaAt C c (j + 1) = deltaAt C c j / 2 := by
  unfold deltaAt
  have hpow : (2 : ℝ) ^ ((j + 1) - 1) = 2 * (2 : ℝ) ^ (j - 1) := by
    have hsub : (j + 1) - 1 = j := by omega
    have hjsub : j = (j - 1) + 1 := by omega
    calc
      (2 : ℝ) ^ ((j + 1) - 1) = (2 : ℝ) ^ j := congrArg (fun e => (2 : ℝ) ^ e) hsub
      _ = (2 : ℝ) ^ ((j - 1) + 1) := congrArg (fun e => (2 : ℝ) ^ e) hjsub
      _ = (2 : ℝ) ^ (j - 1) * 2 := by rw [pow_succ]
      _ = 2 * (2 : ℝ) ^ (j - 1) := by ring
  rw [hpow]
  have hden : (2 : ℝ) * (2 : ℝ) ^ (j - 1) * (c / 2) =
      2 * ((2 : ℝ) ^ (j - 1) * (c / 2)) := by ring
  rw [hden]
  have hpowpos : 0 < (2 : ℝ) ^ (j - 1) := by positivity
  have hcpos : 0 < c / 2 := by positivity
  have hdpos : 0 < (2 : ℝ) ^ (j - 1) * (c / 2) := mul_pos hpowpos hcpos
  field_simp [ne_of_gt hdpos]

/-- The noise-rate sequence `η_j = sqrt(a / (L + σ²)) δ_j`. -/
noncomputable def etaAt {PX : Measure α} (C : FunctionClass PX) (σ : ℝ) (c : ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (paperA / (C.L + σ ^ 2)) * deltaAt C c j

lemma etaAt_nonneg {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ)
    (hc : 0 < c) (j : ℕ) : 0 ≤ etaAt C σ c j := by
  unfold etaAt
  exact mul_nonneg (Real.sqrt_nonneg _) (deltaAt_nonneg C hc j)

lemma etaAt_sq {PX : Measure α} (C : FunctionClass PX) (σ : ℝ)
    {c : ℝ} (hc : 0 < c) (j : ℕ) :
    etaAt C σ c j ^ 2 =
      paperA / (C.L + σ ^ 2) * deltaAt C c j ^ 2 := by
  have hS : 0 < C.L + σ ^ 2 := by nlinarith [C.L_pos, sq_nonneg σ]
  have hpa : 0 < paperA := by norm_num [paperA]
  have hquot : 0 ≤ paperA / (C.L + σ ^ 2) := div_nonneg hpa.le hS.le
  unfold etaAt
  rw [mul_pow, Real.sq_sqrt hquot]

lemma etaAt_succ_eq_half {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ)
    (hc : 0 < c) {j : ℕ} (hj1 : 1 ≤ j) :
    etaAt C σ c (j + 1) = etaAt C σ c j / 2 := by
  unfold etaAt
  rw [deltaAt_succ_eq_half C hc hj1]
  ring

/-- The trimming parameter used at scale `δ_j`. -/
noncomputable def zetaAt {PX : Measure α} (C : FunctionClass PX) (σ ε c : ℝ) (j : ℕ) : ℝ :=
  8 * ε + 24 * paperA * (deltaAt C c j) ^ 2 / (C.L + σ ^ 2)

/-- The discrepancy (3.10) at scale `δ`. -/
noncomputable def discrepancy {PX : Measure α} (Ccoef : ℝ) (n : ℕ) (ζ δ : ℝ)
    (sample : Fin n → α × ℝ) (f : L2 PX) (S : Finset (L2 PX)) : ℝ := by
  classical
  let A := S.filter (fun g => pairwiseTest f g n ζ sample ∧ Ccoef * δ ≤ ‖f - g‖)
  exact if hA : A.Nonempty then
    (A.image (fun g => ‖f - g‖)).max' (hA.image _)
  else 0

/-- Choice of a minimizer with a fixed, deterministic tie-break supplied by classical
choice. -/
noncomputable def chooseMin {β : Type*} (S : Finset β) (hS : S.Nonempty)
    (cost : β → ℝ) : β :=
  (Finset.exists_min_image S cost hS).choose

lemma chooseMin_mem {β : Type*} (S : Finset β) (hS : S.Nonempty)
    (cost : β → ℝ) : chooseMin S hS cost ∈ S :=
  (Finset.exists_min_image S cost hS).choose_spec.1

lemma chooseMin_le {β : Type*} (S : Finset β) (hS : S.Nonempty)
    (cost : β → ℝ) {x : β} (hx : x ∈ S) :
    cost (chooseMin S hS cost) ≤ cost x :=
  (Finset.exists_min_image S cost hS).choose_spec.2 x hx

lemma discrepancy_nonneg {PX : Measure α} (Ccoef : ℝ) (n : ℕ) (ζ δ : ℝ)
    (sample : Fin n → α × ℝ) (f : L2 PX) (S : Finset (L2 PX)) :
    0 ≤ discrepancy Ccoef n ζ δ sample f S := by
  classical
  unfold discrepancy
  dsimp only
  split_ifs with hA
  · have hmem := Finset.max'_mem
      ((S.filter (fun g => pairwiseTest f g n ζ sample ∧ Ccoef * δ ≤ ‖f - g‖)).image
        (fun g => ‖f - g‖)) (hA.image (fun g => ‖f - g‖))
    rcases Finset.mem_image.mp hmem with ⟨g, hg, hgval⟩
    rw [← hgval]
    exact norm_nonneg (f - g)
  · exact le_rfl

lemma le_discrepancy_of_mem {PX : Measure α} (Ccoef : ℝ) (n : ℕ) (ζ δ : ℝ)
    (sample : Fin n → α × ℝ) (f : L2 PX) (S : Finset (L2 PX)) {g : L2 PX}
    (hgS : g ∈ S) (htest : pairwiseTest f g n ζ sample)
    (hfar : Ccoef * δ ≤ ‖f - g‖) :
    Ccoef * δ ≤ discrepancy Ccoef n ζ δ sample f S := by
  classical
  unfold discrepancy
  dsimp only
  split_ifs with hA
  · let Cset := S.filter (fun h => pairwiseTest f h n ζ sample ∧ Ccoef * δ ≤ ‖f - h‖)
    have hgC : g ∈ Cset := Finset.mem_filter.mpr ⟨hgS, htest, hfar⟩
    have hmem : ‖f - g‖ ∈ Cset.image (fun h => ‖f - h‖) :=
      Finset.mem_image.mpr ⟨g, hgC, rfl⟩
    have hle : ‖f - g‖ ≤ (Cset.image (fun h => ‖f - h‖)).max'
        (hA.image (fun h => ‖f - h‖)) := by
      simpa [Cset] using Finset.le_max' (Cset.image (fun h => ‖f - h‖)) ‖f - g‖ hmem
    simpa [Cset] using hfar.trans hle
  · exfalso
    exact hA ⟨g, Finset.mem_filter.mpr ⟨hgS, htest, hfar⟩⟩

lemma discrepancy_eq_zero_of_no_competitor {PX : Measure α} (Ccoef : ℝ) (n : ℕ)
    (ζ δ : ℝ) (sample : Fin n → α × ℝ) (f : L2 PX) (S : Finset (L2 PX))
    (h : ∀ g ∈ S, ¬ (pairwiseTest f g n ζ sample ∧ Ccoef * δ ≤ ‖f - g‖)) :
    discrepancy Ccoef n ζ δ sample f S = 0 := by
  classical
  unfold discrepancy
  dsimp only
  split_ifs with hA
  · rcases hA with ⟨g, hg⟩
    rw [Finset.mem_filter] at hg
    exact False.elim (h g hg.1 hg.2)
  · rfl

lemma zeta_pos_and_lt_quarter {PX : Measure α} {σ : ℝ} (C : FunctionClass PX)
    {Ccoef δ ε : ℝ} (hC : 3 ≤ Ccoef) (hδ : 0 < δ) (hε0 : 0 ≤ ε)
    (hε64 : ε ≤ 1 / 64) (hδ2_le_S : δ ^ 2 ≤ C.L + σ ^ 2) :
    0 < 8 * ε + 24 * paperA * δ ^ 2 / (C.L + σ ^ 2) ∧
      8 * ε + 24 * paperA * δ ^ 2 / (C.L + σ ^ 2) < 1 / 4 := by
  let S : ℝ := C.L + σ ^ 2
  have hSpos : 0 < S := by dsimp [S]; nlinarith [C.L_pos, sq_nonneg σ]
  have hpa : 0 < paperA := by norm_num [paperA]
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  constructor
  · dsimp [S]
    have h1 : 0 ≤ 8 * ε := by positivity
    have h2 : 0 < 24 * paperA * δ ^ 2 / (C.L + σ ^ 2) := by positivity
    linarith
  · have h8ε : 8 * ε ≤ 1 / 8 := by linarith
    have hterm : 24 * paperA * δ ^ 2 / S ≤ 24 * paperA := by
      rw [div_le_iff₀ hSpos]
      have hmul : 0 < 24 * paperA := by positivity
      nlinarith [hδ2_le_S, hmul]
    have hpa24 : 24 * paperA ≤ 24 / 100000 := by
      rw [show paperA = 1 / 100000 by rfl]
      norm_num
    have hterm_lt : 24 * paperA < 1 / 8 := by
      have h : (24 : ℝ) / 100000 < 1 / 8 := by norm_num
      linarith
    dsimp [S] at hterm
    linarith

lemma lemma_3_9 {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    (C : FunctionClass PX) {fstar : L2 PX} (hfstar : fstar ∈ C.F)
    {Ccoef δ ε : ℝ} (hC : 3 ≤ Ccoef) (hδ : 0 < δ)
    (S : Finset (L2 PX)) (hS : S.Nonempty) (hSF : ∀ f ∈ S, f ∈ C.F)
    (hclose : ∃ f0 ∈ S, ‖f0 - fstar‖ ≤ δ)
    {n m : ℕ} (hn : n = 2 * m) (hm : 2 ≤ m) (hnpos : 0 < n)
    (D : ContaminatedJointLaw n m (responseLaw Q.Q (fstar : α → ℝ)))
    (hε0 : 0 ≤ ε) (hε64 : ε ≤ 1 / 64)
    (hεsmall : ε ≤ paperB * δ ^ 2 / (C.L + σ ^ 2)) :
    let ζ := 8 * ε + 24 * paperA * δ ^ 2 / (C.L + σ ^ 2)
    D.law {p | (Ccoef + 1) * δ ≤
        ‖chooseMin S hS (fun f => discrepancy Ccoef n ζ δ p.2 f S) - fstar‖} ≤
      ENNReal.ofReal (4 * (S.card : ℝ) * Real.exp
        (-(paperA * (n : ℝ) * δ ^ 2 / (C.L + σ ^ 2)))) := by
  classical
  rcases hclose with ⟨f0, hf0S, hf0close⟩
  let Ssum : ℝ := C.L + σ ^ 2
  have hSsumpos : 0 < Ssum := by dsimp [Ssum]; nlinarith [C.L_pos, sq_nonneg σ]
  let ζ := 8 * ε + 24 * paperA * δ ^ 2 / Ssum
  let ρ : ℝ := 4 * Real.exp (-(paperA * (n : ℝ) * δ ^ 2 / Ssum))
  have hρnonneg : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hCδpos : 0 < Ccoef * δ := by positivity
  let B : L2 PX → Set ((Fin n → α × ℝ) × (Fin n → α × ℝ)) := fun g =>
    {p | Ccoef * δ ≤ ‖g - f0‖ ∧ ¬ pairwiseTest g f0 n ζ p.2}
  have hmeasure_each : ∀ g ∈ S, D.law (B g) ≤ ENNReal.ofReal ρ := by
    intro g hgS
    by_cases hfar : Ccoef * δ ≤ ‖g - f0‖
    · have hgF : g ∈ C.F := hSF g hgS
      have hf0F : f0 ∈ C.F := hSF f0 hf0S
      have hdistpos : ‖g - f0‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le hCδpos hfar)
      have hclose' : ‖fstar - f0‖ ≤ δ := by simpa [norm_sub_rev] using hf0close
      have hcor := corollary_3_8 Q C hfstar hgF hf0F hC hδ hdistpos hclose'
        hfar hn hnpos D hε0 hε64 (by simpa [Ssum] using hεsmall)
      have hsub : B g ⊆ {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
          ¬ pairwiseTest g f0 n ζ p.2} := by
        intro p hp
        exact hp.2
      calc
        D.law (B g) ≤ D.law {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
            ¬ pairwiseTest g f0 n ζ p.2} := measure_mono hsub
        _ ≤ ENNReal.ofReal ρ := by
          simpa [ζ, ρ, Ssum] using hcor
    · have hempty : B g = ∅ := by
        ext p
        simp [B, hfar]
      rw [hempty]
      simp only [MeasureTheory.measure_empty]
      exact bot_le
  have hunion_le : D.law {p | ∃ g ∈ S, Ccoef * δ ≤ ‖g - f0‖ ∧
        ¬ pairwiseTest g f0 n ζ p.2} ≤ ENNReal.ofReal ((S.card : ℝ) * ρ) := by
    have hset : {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
        ∃ g ∈ S, Ccoef * δ ≤ ‖g - f0‖ ∧ ¬ pairwiseTest g f0 n ζ p.2} =
        ⋃ g ∈ S, B g := by
      ext p
      constructor
      · rintro ⟨g, hgS, hfar, hnot⟩
        simp only [Set.mem_iUnion]
        exact ⟨g, hgS, hfar, hnot⟩
      · intro hp
        simp only [Set.mem_iUnion] at hp
        rcases hp with ⟨g, hgS, hfar, hnot⟩
        exact ⟨g, hgS, hfar, hnot⟩
    rw [hset]
    calc
      D.law (⋃ g ∈ S, B g) ≤ ∑ g ∈ S, D.law (B g) :=
        measure_biUnion_finset_le S B
      _ ≤ ∑ g ∈ S, ENNReal.ofReal ρ := Finset.sum_le_sum hmeasure_each
      _ = ENNReal.ofReal ((S.card : ℝ) * ρ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast (S.card), ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)]
  have hsubset : {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) | (Ccoef + 1) * δ ≤
        ‖chooseMin S hS (fun f => discrepancy Ccoef n ζ δ p.2 f S) - fstar‖} ⊆
      {p | ∃ g ∈ S, Ccoef * δ ≤ ‖g - f0‖ ∧ ¬ pairwiseTest g f0 n ζ p.2} := by
    intro p hp
    let fSel := chooseMin S hS (fun f => discrepancy Ccoef n ζ δ p.2 f S)
    have hfSelS : fSel ∈ S := chooseMin_mem S hS _
    have hfSelLe : discrepancy Ccoef n ζ δ p.2 fSel S ≤
        discrepancy Ccoef n ζ δ p.2 f0 S :=
      chooseMin_le S hS (fun f => discrepancy Ccoef n ζ δ p.2 f S) hf0S
    by_contra hnot
    have hdom : ∀ g ∈ S, Ccoef * δ ≤ ‖g - f0‖ →
        pairwiseTest g f0 n ζ p.2 := by
      intro g hgS hfarG
      by_contra hbad
      exact hnot ⟨g, hgS, hfarG, hbad⟩
    have htri : ‖fSel - fstar‖ ≤ ‖fSel - f0‖ + ‖f0 - fstar‖ := by
      have h := norm_add_le (fSel - f0) (f0 - fstar)
      have heq : (fSel - f0) + (f0 - fstar) = fSel - fstar := by abel
      simpa [heq] using h
    have hp' : (Ccoef + 1) * δ ≤ ‖fSel - fstar‖ := hp
    have hselFar : Ccoef * δ ≤ ‖fSel - f0‖ := by nlinarith
    have htestSel : pairwiseTest fSel f0 n ζ p.2 := hdom fSel hfSelS hselFar
    have hfarDiam : ‖fSel - f0‖ ≤ C.diam PX := C.norm_le_diam (hSF fSel hfSelS) (hSF f0 hf0S)
    have hδ_le_diam : δ ≤ C.diam PX := by
      have h1 : δ ≤ Ccoef * δ := by nlinarith
      exact h1.trans (hselFar.trans hfarDiam)
    have hδ2_le_S : δ ^ 2 ≤ Ssum := by
      have hd2 : C.diam PX ^ 2 ≤ C.L := C.diam_sq_le_L
      have hdnn : 0 ≤ C.diam PX := C.diam_nonneg
      have hδnn : 0 ≤ δ := hδ.le
      have hsq : δ ^ 2 ≤ C.diam PX ^ 2 := sq_le_sq' (by linarith) hδ_le_diam
      have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
      dsimp [Ssum]
      nlinarith
    have hζ := zeta_pos_and_lt_quarter C hC hδ hε0 hε64 hδ2_le_S
    have hdisc0 : discrepancy Ccoef n ζ δ p.2 f0 S = 0 := by
      apply discrepancy_eq_zero_of_no_competitor
      intro g hgS hcomp
      rcases hcomp with ⟨htestF0g, hfarF0g⟩
      have hfarG : Ccoef * δ ≤ ‖g - f0‖ := by simpa [norm_sub_rev] using hfarF0g
      have htestgF0 : pairwiseTest g f0 n ζ p.2 := hdom g hgS hfarG
      have hdistpos : ‖f0 - g‖ ≠ 0 := by
        have hpos : 0 < ‖f0 - g‖ := lt_of_lt_of_le hCδpos (by simpa [norm_sub_rev] using hfarF0g)
        exact ne_of_gt hpos
      exact (pairwiseTest_antisymm f0 g hn hm hζ.1 hζ.2 p.2 hdistpos htestF0g) htestgF0
    have hcostSel : Ccoef * δ ≤ discrepancy Ccoef n ζ δ p.2 fSel S :=
      le_discrepancy_of_mem Ccoef n ζ δ p.2 fSel S hf0S htestSel hselFar
    have hlezero : discrepancy Ccoef n ζ δ p.2 fSel S ≤ 0 := by
      simpa [hdisc0] using hfSelLe
    nlinarith
  have hρeq : (S.card : ℝ) * ρ = 4 * (S.card : ℝ) * Real.exp
      (-(paperA * (n : ℝ) * δ ^ 2 / (C.L + σ ^ 2))) := by
    dsimp [ρ, Ssum]
    ring
  calc
    D.law {p | (Ccoef + 1) * δ ≤
        ‖chooseMin S hS (fun f => discrepancy Ccoef n ζ δ p.2 f S) - fstar‖}
        ≤ D.law {p | ∃ g ∈ S, Ccoef * δ ≤ ‖g - f0‖ ∧
            ¬ pairwiseTest g f0 n ζ p.2} := measure_mono hsubset
    _ ≤ ENNReal.ofReal ((S.card : ℝ) * ρ) := hunion_le
    _ = ENNReal.ofReal (4 * (S.card : ℝ) * Real.exp
        (-(paperA * (n : ℝ) * δ ^ 2 / (C.L + σ ^ 2)))) := by rw [hρeq]

lemma offspring_nonempty_of_algorithm1
    {PX : Measure α} (C : FunctionClass PX) {J : ℕ} (c : ℝ) (hc : 0 < c)
    {G : TreeData C J} (hG : Algorithm1Tree C J c G)
    {j : ℕ} (hj2 : 2 ≤ j) (hj : j ≤ J) {f : L2 PX}
    (hf : f ∈ G.level (j - 1)) : (G.offspring (j - 1) f).Nonempty := by
  rcases hG with ⟨hroot, hlevel, hground, hchild, hcover, hcardO, hcardP, hpath⟩
  have hfF : f ∈ C.F := by
    have hj1 : 1 ≤ j - 1 := by omega
    have hle : j - 1 ≤ J := by omega
    exact hground (j - 1) hj1 hle f hf
  have hdist : ‖f - f‖ ≤ C.diam PX / (2 : ℝ) ^ (j - 2) := by
    have hpos : 0 ≤ C.diam PX / (2 : ℝ) ^ (j - 2) := by
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (j - 2) := by positivity
      exact div_nonneg C.diam_nonneg hpow.le
    simpa using hpos
  rcases hcover j hj2 hj f hf f hfF hdist with ⟨h, hh, _⟩
  exact ⟨h, hh⟩

/-- The deterministic child-selection step of Algorithm 2. -/
noncomputable def algorithm2Next
    {PX : Measure α} (C : FunctionClass PX) {J : ℕ} (c : ℝ) (hc : 0 < c)
    (G : TreeData C J) (hG : Algorithm1Tree C J c G) (n : ℕ) (ζ : ℝ)
    (sample : Fin n → α × ℝ) {j : ℕ} (hj2 : 2 ≤ j) (hj : j ≤ J)
    (f : L2 PX) (hf : f ∈ G.level (j - 1)) : L2 PX :=
  let S := G.offspring (j - 1) f
  have hS : S.Nonempty := offspring_nonempty_of_algorithm1 C c hc hG hj2 hj hf
  let δ := C.diam PX / (((2 : ℝ) ^ (j - 2)) * c)
  chooseMin S hS (discrepancy (c / 2 - 1) n ζ δ sample · S)

lemma algorithm2Next_mem_offspring
    {PX : Measure α} (C : FunctionClass PX) {J : ℕ} (c : ℝ) (hc : 0 < c)
    (G : TreeData C J) (hG : Algorithm1Tree C J c G) (n : ℕ) (ζ : ℝ)
    (sample : Fin n → α × ℝ) {j : ℕ} (hj2 : 2 ≤ j) (hj : j ≤ J)
    (f : L2 PX) (hf : f ∈ G.level (j - 1)) :
    algorithm2Next C c hc G hG n ζ sample hj2 hj f hf ∈ G.offspring (j - 1) f := by
  unfold algorithm2Next
  exact chooseMin_mem _ _ _

/-- The node selected by Algorithm 2 at level `j`, constructed recursively together with
its membership in the level of the truncated tree. -/
noncomputable def algorithm2Node
    {PX : Measure α} (C : FunctionClass PX) (σ ε c : ℝ) {J : ℕ} (hc : 0 < c)
    (G : TreeData C J) (hG : Algorithm1Tree C J c G) (n : ℕ)
    (sample : Fin n → α × ℝ) :
    (j : ℕ) → (hj1 : 1 ≤ j) → (hjJ : j ≤ J) → {f : L2 PX // f ∈ G.level j}
  | 1, _, _ => ⟨G.root, by
      rcases hG with ⟨_, hlevel, _⟩
      rw [hlevel]
      simp⟩
  | j + 2, _, hjJ => by
      let prev := algorithm2Node C σ ε c hc G hG n sample (j + 1) (by omega) (by omega)
      let next := algorithm2Next C c hc G hG n (zetaAt C σ ε c (j + 2)) sample
        (show 2 ≤ j + 2 by omega) hjJ prev.1 prev.2
      refine ⟨next, ?_⟩
      have hmemOff : next ∈ G.offspring (j + 1) prev.1 :=
        algorithm2Next_mem_offspring C c hc G hG n _ sample (by omega) hjJ prev.1 prev.2
      rcases hG with ⟨_, _, _, hchild, _⟩
      exact hchild (j + 1) (by omega) (by omega) prev.1 hmemOff
termination_by j => j
decreasing_by
  all_goals
    simp only [Nat.succ_eq_add_one]
    omega

noncomputable def algorithm2Path
    {PX : Measure α} (C : FunctionClass PX) (σ ε c : ℝ) {J : ℕ} (hc : 0 < c)
    (G : TreeData C J) (hG : Algorithm1Tree C J c G) (n : ℕ)
    (sample : Fin n → α × ℝ) (j : ℕ) : L2 PX :=
  if h : 1 ≤ j ∧ j ≤ J then
    (algorithm2Node C σ ε c hc G hG n sample j h.1 h.2).1
  else G.root

lemma algorithm2Path_root
    {PX : Measure α} (C : FunctionClass PX) (σ ε c : ℝ) {J : ℕ} (hc : 0 < c)
    (G : TreeData C J) (hG : Algorithm1Tree C J c G) (n : ℕ)
    (sample : Fin n → α × ℝ) (hJ : 1 ≤ J) :
    algorithm2Path C σ ε c hc G hG n sample 1 = G.root := by
  unfold algorithm2Path
  have h : 1 ≤ 1 ∧ 1 ≤ J := ⟨le_rfl, hJ⟩
  rw [dif_pos h]
  simp [algorithm2Node]

lemma algorithm2Path_mem_level
    {PX : Measure α} (C : FunctionClass PX) (σ ε c : ℝ) {J : ℕ} (hc : 0 < c)
    (G : TreeData C J) (hG : Algorithm1Tree C J c G) (n : ℕ)
    (sample : Fin n → α × ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjJ : j ≤ J) :
    algorithm2Path C σ ε c hc G hG n sample j ∈ G.level j := by
  unfold algorithm2Path
  rw [dif_pos ⟨hj1, hjJ⟩]
  exact (algorithm2Node C σ ε c hc G hG n sample j hj1 hjJ).2

lemma algorithm2Path_succ
    {PX : Measure α} (C : FunctionClass PX) (σ ε c : ℝ) {J : ℕ} (hc : 0 < c)
    (G : TreeData C J) (hG : Algorithm1Tree C J c G) (n : ℕ)
    (sample : Fin n → α × ℝ) {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J) :
    algorithm2Path C σ ε c hc G hG n sample j =
      algorithm2Next C c hc G hG n (zetaAt C σ ε c j) sample hj2 hjJ
        (algorithm2Path C σ ε c hc G hG n sample (j - 1))
        (by
          have hj1 : 1 ≤ j - 1 := by omega
          have hle : j - 1 ≤ J := by omega
          exact algorithm2Path_mem_level C σ ε c hc G hG n sample hj1 hle) := by
  obtain ⟨k, hk⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  subst hk
  have hkJ : k < J := by omega
  have hk1J : k + 1 ≤ J := by omega
  have hk2J : k + 2 ≤ J := by omega
  simp [algorithm2Path, algorithm2Node, hkJ, hk1J, hk2J]

lemma scale_mul_deltaAt {PX : Measure α} (C : FunctionClass PX) {c : ℝ} (hc : 0 < c)
    {j : ℕ} (hj : 2 ≤ j) :
    (c / 2) * deltaAt C c j = C.diam PX / (2 : ℝ) ^ (j - 1) := by
  rw [deltaAt_eq_cover C c hj]
  have hpow : (2 : ℝ) ^ (j - 1) = 2 * (2 : ℝ) ^ (j - 2) := by
    have hsub : j - 1 = (j - 2) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  rw [hpow]
  have hpowpos : 0 < (2 : ℝ) ^ (j - 2) := by positivity
  have hpowne : (2 : ℝ) ^ (j - 2) ≠ 0 := ne_of_gt hpowpos
  field_simp [hc.ne', hpowne]

/-- Corollary 3.10: the one-step failure bound along the Algorithm 2 path. -/
lemma corollary_3_10 {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    (C : FunctionClass PX) {fstar : L2 PX} (hfstar : fstar ∈ C.F)
    {ε c : ℝ} (hc8 : 8 ≤ c) {J : ℕ} (G : TreeData C J)
    (hG : Algorithm1Tree C J c G)
    {n m : ℕ} (hn : n = 2 * m) (hm : 2 ≤ m) (hnpos : 0 < n)
    (D : ContaminatedJointLaw n m (responseLaw Q.Q (fstar : α → ℝ)))
    (hε0 : 0 ≤ ε) (hε64 : ε ≤ 1 / 64)
    (j : ℕ) (hj2 : 2 ≤ j) (hjJ : j ≤ J)
    (hd : 0 < C.diam PX)
    (hMfinite : localPackingNumber C (C.diam PX / (2 : ℝ) ^ (j - 2)) (2 * c) ≠ ⊤)
    (hεsmall : ε ≤ paperB * (deltaAt C c j) ^ 2 / (C.L + σ ^ 2)) :
    let ζ := zetaAt C σ ε c j
    D.law {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
        ¬ (C.diam PX / (2 : ℝ) ^ (j - 2) <
            ‖algorithm2Path C σ ε c (by linarith : 0 < c) G hG n p.2 (j - 1) - fstar‖) ∧
          C.diam PX / (2 : ℝ) ^ (j - 1) <
            ‖algorithm2Path C σ ε c (by linarith : 0 < c) G hG n p.2 j - fstar‖} ≤
      ENNReal.ofReal (4 * ((localPackingNat C
          (C.diam PX / (2 : ℝ) ^ (j - 2)) (2 * c) : ℕ) : ℝ) ^ 2 *
        Real.exp (-(n : ℝ) * (etaAt C σ c j) ^ 2)) := by
  classical
  have hcpos : 0 < c := by linarith
  let d := C.diam PX
  let r := d / (2 : ℝ) ^ (j - 2)
  let M : ℕ := localPackingNat C r (2 * c)
  let Ccoef : ℝ := c / 2 - 1
  let δ : ℝ := deltaAt C c j
  let ζ : ℝ := zetaAt C σ ε c j
  have hC : 3 ≤ Ccoef := by dsimp [Ccoef]; linarith
  have hCp1 : Ccoef + 1 = c / 2 := by dsimp [Ccoef]; ring
  have hδeq : δ = d / ((2 : ℝ) ^ (j - 2) * c) := deltaAt_eq_cover C c hj2
  have hδpos : 0 < δ := deltaAt_pos C hcpos hd j
  have hSpos : 0 < C.L + σ ^ 2 := by nlinarith [C.L_pos, sq_pos_of_pos Q.sigma_pos]
  have hMne : localPackingNumber C r (2 * c) ≠ ⊤ := by simpa [r, d] using hMfinite
  let ζ0 : ℝ := 8 * ε + 24 * paperA * δ ^ 2 / (C.L + σ ^ 2)
  have hζeq : ζ = ζ0 := by simp [ζ, ζ0, δ, zetaAt]
  let expTerm : ℝ := Real.exp (-(n : ℝ) * (etaAt C σ c j) ^ 2)
  have hexpNonneg : 0 ≤ expTerm := Real.exp_nonneg _
  let Cand : Finset (L2 PX) := (G.level (j - 1)).filter (fun f => ‖f - fstar‖ ≤ r)
  let Efun : L2 PX → Set ((Fin n → α × ℝ) × (Fin n → α × ℝ)) := fun f =>
    if hf : f ∈ G.level (j - 1) then
      {p | (Ccoef + 1) * δ ≤
        ‖algorithm2Next C c hcpos G hG n ζ p.2 hj2 hjJ f hf - fstar‖}
    else ∅
  have hmeasure_each : ∀ f ∈ Cand, D.law (Efun f) ≤
      ENNReal.ofReal (4 * (M : ℝ) * expTerm) := by
    intro f hfCand
    rw [Finset.mem_filter] at hfCand
    rcases hfCand with ⟨hfLevel, hfclose⟩
    let S : Finset (L2 PX) := G.offspring (j - 1) f
    have hSF : ∀ g ∈ S, g ∈ C.F := by
      intro g hgS
      rcases hG with ⟨_, _, hground, hchild, _⟩
      have hlt : j - 1 < J := by omega
      have hj1 : 1 ≤ j - 1 := by omega
      have hgLevel : g ∈ G.level ((j - 1) + 1) :=
        hchild (j - 1) hj1 hlt f hgS
      have hidx : (j - 1) + 1 = j := by omega
      exact hground j (by omega) hjJ g (by simpa [hidx] using hgLevel)
    have hdist : ‖fstar - f‖ ≤ r := by simpa [r, norm_sub_rev] using hfclose
    have hcoverData := by
      rcases hG with ⟨_, _, _, _, hcover, _⟩
      exact hcover j hj2 hjJ f hfLevel fstar hfstar hdist
    rcases hcoverData with ⟨h0, hh0S, hh0close⟩
    have hS : S.Nonempty := offspring_nonempty_of_algorithm1 C c hcpos hG hj2 hjJ hfLevel
    have hh0closeδ : ‖fstar - h0‖ ≤ δ := by
      simpa [δ, hδeq] using hh0close
    have hclose0 : ∃ g0 ∈ S, ‖g0 - fstar‖ ≤ δ := by
      refine ⟨h0, hh0S, ?_⟩
      simpa [norm_sub_rev] using hh0closeδ
    have hlem := lemma_3_9 Q C hfstar hC hδpos S hS hSF hclose0 hn hm hnpos D
      hε0 hε64 (by simpa [δ] using hεsmall)
    have hnext_eq : ∀ p : (Fin n → α × ℝ) × (Fin n → α × ℝ),
        algorithm2Next C c hcpos G hG n ζ p.2 hj2 hjJ f hfLevel =
          chooseMin S hS (fun h => discrepancy Ccoef n ζ0 δ p.2 h S) := by
      intro p
      have hδcover : deltaAt C c j =
          C.diam PX / ((2 : ℝ) ^ (j - 2) * c) := deltaAt_eq_cover C c hj2
      unfold algorithm2Next
      dsimp only [S, hS, d, Ccoef, ζ, ζ0, δ]
      unfold zetaAt
      simpa [hδcover]
    have hset_eq : Efun f = {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
        (Ccoef + 1) * δ ≤
          ‖chooseMin S hS (fun h => discrepancy Ccoef n ζ0 δ p.2 h S) - fstar‖} := by
      ext p
      simp only [Efun, hfLevel, dif_pos, Set.mem_setOf_eq]
      rw [hnext_eq p]
    have hbound_card : (S.card : ℝ) ≤ (M : ℝ) := by
      have hcardE : ((S.card : ℕ) : ℕ∞) ≤ localPackingNumber C r (2 * c) := by
        simpa [S, r, d] using (by
          rcases hG with ⟨_, _, _, _, _, hcardO, _⟩
          exact hcardO j hj2 hjJ f hfLevel)
      have hcardNat : S.card ≤ M := by
        have hto := ENat.toNat_le_toNat hcardE hMne
        simpa [M, localPackingNat] using hto
      exact_mod_cast hcardNat
    have hexp_eq : Real.exp (-(paperA * (n : ℝ) * δ ^ 2 / (C.L + σ ^ 2))) = expTerm := by
      dsimp [expTerm]
      rw [etaAt_sq C σ hcpos j]
      congr 1
      field_simp [ne_of_gt hSpos]
      ring
    calc
      D.law (Efun f) = D.law {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
          (Ccoef + 1) * δ ≤
            ‖chooseMin S hS (fun h => discrepancy Ccoef n ζ0 δ p.2 h S) - fstar‖} := by
            rw [hset_eq]
      _ ≤ ENNReal.ofReal (4 * (S.card : ℝ) *
            Real.exp (-(paperA * (n : ℝ) * δ ^ 2 / (C.L + σ ^ 2)))) := hlem
      _ ≤ ENNReal.ofReal (4 * (M : ℝ) * expTerm) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hexp_eq]
        gcongr
  have htarget_subset : {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
      ¬ (C.diam PX / (2 : ℝ) ^ (j - 2) <
          ‖algorithm2Path C σ ε c hcpos G hG n p.2 (j - 1) - fstar‖) ∧
        C.diam PX / (2 : ℝ) ^ (j - 1) <
          ‖algorithm2Path C σ ε c hcpos G hG n p.2 j - fstar‖} ⊆
      ⋃ f ∈ Cand, Efun f := by
    intro p hp
    rcases hp with ⟨hprevClose, hnowFar⟩
    let f := algorithm2Path C σ ε c hcpos G hG n p.2 (j - 1)
    have hfLevel : f ∈ G.level (j - 1) :=
      algorithm2Path_mem_level C σ ε c hcpos G hG n p.2 (by omega) (by omega)
    have hfclose : ‖f - fstar‖ ≤ r := by
      have hle := le_of_not_gt hprevClose
      simpa [f, r, d, norm_sub_rev] using hle
    have hfCand : f ∈ Cand := Finset.mem_filter.mpr ⟨hfLevel, hfclose⟩
    simp only [Set.mem_iUnion]
    refine ⟨f, hfCand, ?_⟩
    simp only [Efun, hfLevel, dif_pos, Set.mem_setOf_eq]
    have hscale : (Ccoef + 1) * δ = C.diam PX / (2 : ℝ) ^ (j - 1) := by
      rw [hCp1]
      simpa [d] using scale_mul_deltaAt C hcpos hj2
    have hpath := algorithm2Path_succ C σ ε c hcpos G hG n p.2 hj2 hjJ
    have hnowFar' : C.diam PX / (2 : ℝ) ^ (j - 1) <
        ‖algorithm2Next C c hcpos G hG n ζ p.2 hj2 hjJ f hfLevel - fstar‖ := by
      simpa [f, ζ, hpath] using hnowFar
    rw [hscale]
    exact le_of_lt hnowFar'
  have hcand_card : (Cand.card : ℝ) ≤ (M : ℝ) := by
    have hcandE : ((Cand.card : ℕ) : ℕ∞) ≤ localPackingNumber C r (2 * c) := by
      simpa [Cand, r, d] using (by
        rcases hG with ⟨_, _, _, _, _, _, hcardP, _⟩
        exact hcardP j hj2 hjJ fstar hfstar)
    have hcandNat : Cand.card ≤ M := by
      have hto := ENat.toNat_le_toNat hcandE hMne
      simpa [M, localPackingNat] using hto
    exact_mod_cast hcandNat
  calc
    D.law {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
        ¬ (C.diam PX / (2 : ℝ) ^ (j - 2) <
            ‖algorithm2Path C σ ε c hcpos G hG n p.2 (j - 1) - fstar‖) ∧
          C.diam PX / (2 : ℝ) ^ (j - 1) <
            ‖algorithm2Path C σ ε c hcpos G hG n p.2 j - fstar‖}
        ≤ D.law (⋃ f ∈ Cand, Efun f) := measure_mono htarget_subset
    _ ≤ ∑ f ∈ Cand, D.law (Efun f) := measure_biUnion_finset_le Cand Efun
    _ ≤ ∑ f ∈ Cand, ENNReal.ofReal (4 * (M : ℝ) * expTerm) :=
        Finset.sum_le_sum hmeasure_each
    _ = ENNReal.ofReal ((Cand.card : ℝ) * (4 * (M : ℝ) * expTerm)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast Cand.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg Cand.card)]
    _ ≤ ENNReal.ofReal ((M : ℝ) * (4 * (M : ℝ) * expTerm)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right hcand_card (by positivity)
    _ = ENNReal.ofReal (4 * (M : ℝ) ^ 2 * expTerm) := by
        congr 1
        ring

lemma deltaAt_sq_eq_cover {PX : Measure α} (C : FunctionClass PX) {c : ℝ} (hc : 0 < c)
    {j : ℕ} (hj : 2 ≤ j) :
    (deltaAt C c j) ^ 2 = C.diam PX ^ 2 / ((4 : ℝ) ^ (j - 2) * c ^ 2) := by
  rw [deltaAt_eq_cover C c hj]
  have hpow : ((2 : ℝ) ^ (j - 2)) ^ 2 = (4 : ℝ) ^ (j - 2) := by
    rw [← pow_mul]
    rw [show (j - 2) * 2 = 2 * (j - 2) by ring]
    rw [pow_mul]
    norm_num
  rw [div_pow, mul_pow, hpow]

noncomputable def localRadius {PX : Measure α} (C : FunctionClass PX) (j : ℕ) : ℝ :=
  C.diam PX / (2 : ℝ) ^ (j - 2)

lemma localRadius_pos {PX : Measure α} (C : FunctionClass PX) {j : ℕ}
    (hd : 0 < C.diam PX) : 0 < localRadius C j := by
  unfold localRadius
  positivity

lemma localRadius_le_of_level_le {PX : Measure α} (C : FunctionClass PX)
    {j k : ℕ} (hjk : j ≤ k) :
    localRadius C k ≤ localRadius C j := by
  unfold localRadius
  have hpow : (2 : ℝ) ^ (j - 2) ≤ (2 : ℝ) ^ (k - 2) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hpowpos : 0 < (2 : ℝ) ^ (j - 2) := by positivity
  exact div_le_div_of_nonneg_left C.diam_nonneg hpowpos hpow

lemma localPackingNumber_le_of_level_le {PX : Measure α} (C : FunctionClass PX)
    {j k : ℕ} (hd : 0 < C.diam PX) (hjk : j ≤ k) :
    localPackingNumber C (localRadius C j) (2 * c) ≤
      localPackingNumber C (localRadius C k) (2 * c) := by
  have hrk : 0 < localRadius C k := localRadius_pos C hd
  have hrj : 0 < localRadius C j := localRadius_pos C hd
  have hle : localRadius C k ≤ localRadius C j := localRadius_le_of_level_le C hjk
  exact localPackingNumber_antitone C hrk hrj hle

lemma deltaAt_antitone {PX : Measure α} (C : FunctionClass PX) {c : ℝ} (hc : 0 < c)
    {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    deltaAt C c k ≤ deltaAt C c j := by
  unfold deltaAt
  have hpow : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ (k - 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hhalf : 0 < c / 2 := by positivity
  have hdenpos : 0 < (2 : ℝ) ^ (j - 1) * (c / 2) := by positivity
  have hdenle : (2 : ℝ) ^ (j - 1) * (c / 2) ≤ (2 : ℝ) ^ (k - 1) * (c / 2) :=
    mul_le_mul_of_nonneg_right hpow hhalf.le
  exact div_le_div_of_nonneg_left C.diam_nonneg hdenpos hdenle

lemma etaAt_antitone {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ)
    (hc : 0 < c) {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    etaAt C σ c k ≤ etaAt C σ c j := by
  unfold etaAt
  exact mul_le_mul_of_nonneg_left (deltaAt_antitone C hc hj1 hjk) (Real.sqrt_nonneg _)

lemma localEntropy_le_of_le {PX : Measure α} (C : FunctionClass PX) {η η' c : ℝ}
    (hM : localPackingNumber C η' c ≤ localPackingNumber C η c)
    (hfin : localPackingNumber C η c ≠ ⊤) :
    localEntropy C η' c ≤ localEntropy C η c := by
  let m := (localPackingNumber C η' c).toNat
  let N := (localPackingNumber C η c).toNat
  have hmN : m ≤ N := by
    exact ENat.toNat_le_toNat hM hfin
  unfold localEntropy
  change Real.log (m : ℝ) ≤ Real.log (N : ℝ)
  by_cases hm0 : m = 0
  · by_cases hN0 : N = 0
    · simp [hm0, hN0]
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
        have : 1 ≤ N := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hN0)
        exact_mod_cast this
      rw [hm0]
      simpa using Real.log_nonneg hN1
  · have hmpos : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hm0
    have hmNreal : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
    exact Real.log_le_log hmpos hmNreal

/-- The stopping predicate (3.12), with finiteness of the relevant local packing
number made explicit. -/
def stopCondition {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ) (n : ℕ) (j : ℕ) : Prop :=
  2 ≤ j ∧
    localPackingNumber C (localRadius C j) (2 * c) ≠ ⊤ ∧
    max (4 * localEntropy C (localRadius C j) (2 * c)) (Real.log 2) <
      (n : ℝ) * (etaAt C σ c j) ^ 2

noncomputable instance stopCondition_decidable {PX : Measure α}
    (C : FunctionClass PX) (σ c : ℝ) (n : ℕ) :
    DecidablePred (fun j => stopCondition C σ c n j) :=
  fun _ => Classical.propDecidable _

lemma stopCondition_of_le {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ)
    {n j k : ℕ} (hd : 0 < C.diam PX) (hc : 0 < c)
    (hj2 : 2 ≤ j) (hjk : j ≤ k) (hk : stopCondition C σ c n k) :
    stopCondition C σ c n j := by
  rcases hk with ⟨hk2, hkfin, hkineq⟩
  have hMle : localPackingNumber C (localRadius C j) (2 * c) ≤
      localPackingNumber C (localRadius C k) (2 * c) :=
    localPackingNumber_le_of_level_le C hd hjk
  have hjfin : localPackingNumber C (localRadius C j) (2 * c) ≠ ⊤ :=
    ne_top_of_le_ne_top hkfin hMle
  have hent : localEntropy C (localRadius C j) (2 * c) ≤
      localEntropy C (localRadius C k) (2 * c) := by
    exact localEntropy_le_of_le C hMle hkfin
  have hmaxle : max (4 * localEntropy C (localRadius C j) (2 * c)) (Real.log 2) ≤
      max (4 * localEntropy C (localRadius C k) (2 * c)) (Real.log 2) := by
    exact max_le_max (mul_le_mul_of_nonneg_left hent (by norm_num)) le_rfl
  have heta : etaAt C σ c k ≤ etaAt C σ c j :=
    etaAt_antitone C σ c hc (by omega) hjk
  have heta_sq : (etaAt C σ c k) ^ 2 ≤ (etaAt C σ c j) ^ 2 := by
    have hknonneg : 0 ≤ etaAt C σ c k := etaAt_nonneg C σ c hc k
    exact sq_le_sq' (by linarith [etaAt_nonneg C σ c hc j]) heta
  have hexp : (n : ℝ) * (etaAt C σ c k) ^ 2 ≤
      (n : ℝ) * (etaAt C σ c j) ^ 2 :=
    mul_le_mul_of_nonneg_left heta_sq (Nat.cast_nonneg n)
  exact ⟨hj2, hjfin, lt_of_le_of_lt hmaxle (hkineq.trans_le hexp)⟩

lemma exists_eventually_not_stopCondition {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) (n : ℕ) (hc : 0 < c) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ¬ stopCondition C σ c n j := by
  let S : ℝ := C.L + σ ^ 2
  let num : ℝ := (n : ℝ) * paperA * (C.diam PX) ^ 2
  let B : ℝ := num / (S * c ^ 2 * Real.log 2)
  have hSpos : 0 < S := by dsimp [S]; nlinarith [C.L_pos, sq_nonneg σ]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_gt B
  have hKpow : (K : ℝ) < (4 : ℝ) ^ K := by
    have hnat : K < 2 ^ K := Nat.lt_two_pow_self
    have hle : 2 ^ K ≤ 4 ^ K := Nat.pow_le_pow_left (by norm_num) K
    exact_mod_cast (lt_of_lt_of_le hnat hle)
  have hBltK : B < (4 : ℝ) ^ K := lt_trans hK hKpow
  refine ⟨K + 2, ?_⟩
  intro j hj hstop
  have hj2 : 2 ≤ j := hstop.1
  have hKle : K ≤ j - 2 := by omega
  have hpowle : (4 : ℝ) ^ K ≤ (4 : ℝ) ^ (j - 2) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hKle
  have hBlt : B < (4 : ℝ) ^ (j - 2) := lt_of_lt_of_le hBltK hpowle
  have hdenB : 0 < S * c ^ 2 * Real.log 2 := by positivity
  have hnumlt0 := (div_lt_iff₀ hdenB).mp hBlt
  have hden2pos : 0 < S * c ^ 2 * (4 : ℝ) ^ (j - 2) := by positivity
  have hnumlt : num < Real.log 2 * (S * c ^ 2 * (4 : ℝ) ^ (j - 2)) := by
    calc
      num < (4 : ℝ) ^ (j - 2) * (S * c ^ 2 * Real.log 2) := hnumlt0
      _ = Real.log 2 * (S * c ^ 2 * (4 : ℝ) ^ (j - 2)) := by ring
  have hquotlt : num / (S * c ^ 2 * (4 : ℝ) ^ (j - 2)) < Real.log 2 :=
    (div_lt_iff₀ hden2pos).mpr hnumlt
  have heta : (n : ℝ) * (etaAt C σ c j) ^ 2 =
      num / (S * c ^ 2 * (4 : ℝ) ^ (j - 2)) := by
    rw [etaAt_sq C σ hc j, deltaAt_sq_eq_cover C hc hj2]
    dsimp [num, S]
    have hSne : C.L + σ ^ 2 ≠ 0 := by positivity
    have hpowne : (4 : ℝ) ^ (j - 2) ≠ 0 := by positivity
    field_simp [hc.ne', hSne, hpowne]
  have hmax_lt := hstop.2.2
  have hlog_lt : Real.log 2 < (n : ℝ) * (etaAt C σ c j) ^ 2 :=
    lt_of_le_of_lt (le_max_right _ _) hmax_lt
  have hlt : (n : ℝ) * (etaAt C σ c j) ^ 2 < Real.log 2 := by
    rw [heta]
    exact hquotlt
  linarith

noncomputable def stoppingBound {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) (n : ℕ) (hc : 0 < c) : ℕ :=
  (exists_eventually_not_stopCondition C σ c n hc).choose

lemma stoppingBound_spec {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) (n : ℕ) (hc : 0 < c) :
    ∀ j : ℕ, stoppingBound C σ c n hc ≤ j → ¬ stopCondition C σ c n j :=
  (exists_eventually_not_stopCondition C σ c n hc).choose_spec

noncomputable def stoppingIndex {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) (n : ℕ) (hc : 0 < c) : ℕ :=
  max 1 (Nat.findGreatest (fun j => stopCondition C σ c n j)
    (stoppingBound C σ c n hc))

lemma stoppingIndex_pos {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) (n : ℕ) (hc : 0 < c) :
    1 ≤ stoppingIndex C σ c n hc := by
  unfold stoppingIndex
  exact le_max_left _ _

lemma stopCondition_le_stoppingIndex {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) (n : ℕ) (hc : 0 < c) {j : ℕ}
    (hj : stopCondition C σ c n j) :
    j ≤ stoppingIndex C σ c n hc := by
  have hj2 : 2 ≤ j := hj.1
  have hjle : j ≤ stoppingBound C σ c n hc := by
    by_contra hnot
    have hle : stoppingBound C σ c n hc ≤ j := by omega
    exact (stoppingBound_spec C σ c n hc j hle) hj
  have hfg : j ≤ Nat.findGreatest (fun k => stopCondition C σ c n k)
      (stoppingBound C σ c n hc) := Nat.le_findGreatest hjle hj
  exact hfg.trans (le_max_right _ _)

lemma stoppingIndex_stop {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) (n : ℕ) (hc : 0 < c)
    (hJ : 2 ≤ stoppingIndex C σ c n hc) :
    stopCondition C σ c n (stoppingIndex C σ c n hc) := by
  let g := Nat.findGreatest (fun j => stopCondition C σ c n j)
    (stoppingBound C σ c n hc)
  have hJeq : stoppingIndex C σ c n hc = max 1 g := rfl
  have hg2 : 2 ≤ g := by
    by_cases hg : g ≤ 1
    · have : max 1 g = 1 := max_eq_left hg
      omega
    · omega
  have hgP : stopCondition C σ c n g := by
    have hspec := (Nat.findGreatest_eq_iff (P := fun j => stopCondition C σ c n j)
      (k := stoppingBound C σ c n hc) (m := g)).mp rfl
    exact hspec.2.1 (by omega)
  simpa [g, hJeq, max_eq_right (by omega : 1 ≤ g)] using hgP

lemma stoppingIndex_treeEntropyFinite {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) (n : ℕ) (hc : 0 < c) (hd : 0 < C.diam PX) :
    TreeEntropyFinite C (stoppingIndex C σ c n hc) c := by
  intro j hj2 hjJ
  have hJ2 : 2 ≤ stoppingIndex C σ c n hc := by omega
  have hJstop := stoppingIndex_stop C σ c n hc hJ2
  have hjstop := stopCondition_of_le C σ c hd hc hj2 hjJ hJstop
  simpa [localRadius] using hjstop.2.1

lemma localPackingNumber_pos {PX : Measure α} (C : FunctionClass PX) {η c : ℝ}
    (hη : 0 ≤ η) (hc : 0 < c) :
    0 < localPackingNumber C η c := by
  rcases C.nonempty with ⟨f, hf⟩
  have hball : f ∈ Metric.closedBall f η ∩ C.F := by
    refine ⟨?_, hf⟩
    rw [Metric.mem_closedBall]
    simpa using hη
  have hpackpos : 0 < Metric.packingNumber (Real.toNNReal (η / c))
      (Metric.closedBall f η ∩ C.F) :=
    Metric.packingNumber_pos_iff.mpr ⟨f, hball⟩
  have hle : Metric.packingNumber (Real.toNNReal (η / c))
      (Metric.closedBall f η ∩ C.F) ≤ localPackingNumber C η c := by
    unfold localPackingNumber
    exact le_iSup (fun g : {g : L2 PX // g ∈ C.F} =>
      Metric.packingNumber (Real.toNNReal (η / c))
        (Metric.closedBall g.1 η ∩ C.F)) ⟨f, hf⟩
  exact lt_of_lt_of_le hpackpos hle

lemma localPackingNat_pos {PX : Measure α} (C : FunctionClass PX) {η c : ℝ}
    (hη : 0 ≤ η) (hc : 0 < c) (hfin : localPackingNumber C η c ≠ ⊤) :
    0 < localPackingNat C η c := by
  unfold localPackingNat
  have hpos := localPackingNumber_pos C hη hc
  apply Nat.pos_of_ne_zero
  intro hzero
  have hz : (localPackingNumber C η c).toNat = 0 := hzero
  rw [ENat.toNat_eq_zero] at hz
  rcases hz with h0 | htop
  · exact (ne_of_gt hpos) h0
  · exact hfin htop

lemma localPackingNat_le_of_level_le {PX : Measure α} (C : FunctionClass PX)
    {j k : ℕ} (hd : 0 < C.diam PX) (hjk : j ≤ k)
    {c : ℝ} (hc : 0 < c) (hfin : localPackingNumber C (localRadius C k) (2 * c) ≠ ⊤) :
    localPackingNat C (localRadius C j) (2 * c) ≤
      localPackingNat C (localRadius C k) (2 * c) := by
  have hle := localPackingNumber_le_of_level_le C hd hjk (c := c)
  have hfinj : localPackingNumber C (localRadius C j) (2 * c) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hle
  exact ENat.toNat_le_toNat hle hfin

/-- The failure threshold at level `k`: `d / 2^{k-1}`. -/
noncomputable def farRadius {PX : Measure α} (C : FunctionClass PX) (k : ℕ) : ℝ :=
  C.diam PX / (2 : ℝ) ^ (k - 1)

lemma farRadius_eq_localRadius {PX : Measure α} (C : FunctionClass PX) (k : ℕ) :
    farRadius C (k - 1) = localRadius C k := by
  unfold farRadius localRadius
  congr 2

lemma telescoping_finite {Ω : Type*} (A : ℕ → Set Ω) {J : ℕ} (hJ : 1 ≤ J) :
    A J ⊆ A 1 ∪ ⋃ j ∈ Finset.Icc 2 J, (A j \ A (j - 1)) := by
  induction J, hJ using Nat.le_induction with
  | base =>
      simp
  | succ J hJ ih =>
      intro x hx
      by_cases hxJ : x ∈ A J
      · rw [Set.mem_union]
        rcases ih hxJ with h1 | hunion
        · exact Or.inl h1
        · right
          rw [Set.mem_iUnion₂] at hunion ⊢
          rcases hunion with ⟨j, hjIcc, hxj⟩
          refine ⟨j, ?_, hxj⟩
          rw [Finset.mem_Icc] at hjIcc ⊢
          exact ⟨hjIcc.1, by omega⟩
      · rw [Set.mem_union]
        right
        rw [Set.mem_iUnion₂]
        refine ⟨J + 1, ?_, ?_⟩
        · rw [Finset.mem_Icc]
          omega
        · rw [Set.mem_diff]
          exact ⟨hx, by simpa using hxJ⟩

noncomputable def expTerm {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ)
    (n j : ℕ) : ℝ :=
  Real.exp (-((n : ℝ) * (etaAt C σ c j) ^ 2))

lemma expTerm_pos {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ)
    (n j : ℕ) : 0 < expTerm C σ c n j :=
  Real.exp_pos _

lemma etaAt_pred_eq_two_mul {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ)
    {j : ℕ} (hc : 0 < c) (hj : 2 ≤ j) :
    etaAt C σ c (j - 1) = 2 * etaAt C σ c j := by
  have h1 : 1 ≤ j - 1 := by omega
  have hs := etaAt_succ_eq_half C σ c hc h1
  have hj' : j - 1 + 1 = j := by omega
  rw [hj'] at hs
  linarith

lemma expTerm_pred_eq_pow_four {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ)
    {n j : ℕ} (hc : 0 < c) (hj : 2 ≤ j) :
    expTerm C σ c n (j - 1) = (expTerm C σ c n j) ^ 4 := by
  unfold expTerm
  rw [etaAt_pred_eq_two_mul C σ c hc hj]
  have harg : -((n : ℝ) * (2 * etaAt C σ c j) ^ 2) =
      (4 : ℕ) * (-((n : ℝ) * (etaAt C σ c j) ^ 2)) := by
    norm_cast
    ring
  rw [harg, Real.exp_nat_mul]

lemma expTerm_lt_half_of_log_lt {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ)
    {n j : ℕ} (hlog : Real.log 2 < (n : ℝ) * (etaAt C σ c j) ^ 2) :
    expTerm C σ c n j < 1 / 2 := by
  unfold expTerm
  calc
    Real.exp (-((n : ℝ) * (etaAt C σ c j) ^ 2))
        < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num

lemma expTerm_sum_le_two {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ)
    (hc : 0 < c) (n : ℕ) {J : ℕ} (hJ : 2 ≤ J)
    (hlog : ∀ j, 2 ≤ j → j ≤ J → Real.log 2 < (n : ℝ) * (etaAt C σ c j) ^ 2) :
    (∑ j ∈ Finset.Icc 2 J, expTerm C σ c n j) ≤ 2 * expTerm C σ c n J := by
  induction J, hJ using Nat.le_induction with
  | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hpos : 0 ≤ expTerm C σ c n 2 := (expTerm_pos C σ c n 2).le
      linarith
  | succ J hJ ih =>
      have hih : (∑ j ∈ Finset.Icc 2 J, expTerm C σ c n j) ≤ 2 * expTerm C σ c n J :=
        ih (fun j hj2 hjJ => hlog j hj2 (by omega))
      have hIcc : Finset.Icc 2 (J + 1) = insert (J + 1) (Finset.Icc 2 J) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hltHalf : expTerm C σ c n (J + 1) < 1 / 2 :=
        expTerm_lt_half_of_log_lt C σ c (hlog (J + 1) (by omega) (by omega))
      have hpow : expTerm C σ c n J = (expTerm C σ c n (J + 1)) ^ 4 := by
        have h := expTerm_pred_eq_pow_four C σ c (n := n) hc (j := J + 1) (by omega)
        simpa using h
      have hJpow_le : expTerm C σ c n J ≤ expTerm C σ c n (J + 1) / 2 := by
        rw [hpow]
        have hnn : 0 ≤ expTerm C σ c n (J + 1) := (expTerm_pos C σ c n (J + 1)).le
        let t := expTerm C σ c n (J + 1)
        have ht_le : t ≤ 1 / 2 := le_of_lt hltHalf
        have ht3 : t ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
          pow_le_pow_left₀ hnn ht_le 3
        have hmul : t * t ^ 3 ≤ t * (1 / 2 : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left ht3 hnn
        calc
          t ^ 4 = t * t ^ 3 := by ring
          _ ≤ t * (1 / 2 : ℝ) ^ 3 := hmul
          _ = t / 8 := by ring
          _ ≤ t / 2 := by linarith
      rw [add_comm]
      calc
        (∑ j ∈ Finset.Icc 2 J, expTerm C σ c n j) + expTerm C σ c n (J + 1)
            ≤ 2 * expTerm C σ c n J + expTerm C σ c n (J + 1) := by linarith
        _ ≤ 2 * (expTerm C σ c n (J + 1) / 2) + expTerm C σ c n (J + 1) := by
            nlinarith
        _ = 2 * expTerm C σ c n (J + 1) := by ring

lemma path_tail_bound {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    (C : FunctionClass PX) {fstar : L2 PX} (hfstar : fstar ∈ C.F)
    {ε c : ℝ} (hc8 : 8 ≤ c) {K J n m : ℕ}
    (G : TreeData C K) (hG : Algorithm1Tree C K c G)
    (hn : n = 2 * m) (hm : 2 ≤ m) (hnpos : 0 < n)
    (D : ContaminatedJointLaw n m (responseLaw Q.Q (fstar : α → ℝ)))
    (hε0 : 0 ≤ ε) (hε64 : ε ≤ 1 / 64) (hd : 0 < C.diam PX)
    (hJ2 : 2 ≤ J) (hJK : J ≤ K) (hstopJ : stopCondition C σ c n J)
    (hεsmallJ : ε ≤ paperB * (deltaAt C c J) ^ 2 / (C.L + σ ^ 2)) :
    D.law {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
        farRadius C J <
          ‖algorithm2Path C σ ε c (by linarith : 0 < c) G hG n p.2 J - fstar‖} ≤
      ENNReal.ofReal (8 * Real.exp (-((n : ℝ) * (etaAt C σ c J) ^ 2 / 2))) := by
  classical
  have hcpos : 0 < c := by linarith
  let S : ℝ := C.L + σ ^ 2
  have hSpos : 0 < S := by dsimp [S]; nlinarith [C.L_pos, sq_nonneg σ]
  let path : (Fin n → α × ℝ) → ℕ → L2 PX := fun sample j =>
    algorithm2Path C σ ε c hcpos G hG n sample j
  let A : ℕ → Set ((Fin n → α × ℝ) × (Fin n → α × ℝ)) := fun j =>
    {p | farRadius C j < ‖path p.2 j - fstar‖}
  let step : ℕ → Set ((Fin n → α × ℝ) × (Fin n → α × ℝ)) := fun j =>
    A j \ A (j - 1)
  let M : ℕ → ℕ := fun j => localPackingNat C (localRadius C j) (2 * c)
  let x : ℝ := (n : ℝ) * (etaAt C σ c J) ^ 2
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    exact mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  have hJ1 : 1 ≤ J := by omega
  have hA1_null : D.law (A 1) = 0 := by
    have hsub : A 1 ⊆ (∅ : Set ((Fin n → α × ℝ) × (Fin n → α × ℝ))) := by
      intro p hp
      dsimp [A, path] at hp
      have hroot := algorithm2Path_root C σ ε c hcpos G hG n p.2 (by omega : 1 ≤ K)
      rw [hroot] at hp
      have hdiam : ‖G.root - fstar‖ ≤ C.diam PX := by
        rcases hG with ⟨hrootF, _⟩
        exact C.norm_le_diam hrootF hfstar
      have hfar1 : farRadius C 1 = C.diam PX := by
        unfold farRadius
        norm_num
      rw [hfar1] at hp
      exact (not_lt_of_ge hdiam) hp
    exact measure_mono_null hsub (by simp)
  have hper_j : ∀ j ∈ Finset.Icc 2 J,
      D.law (step j) ≤
        ENNReal.ofReal (4 * ((M j : ℕ) : ℝ) ^ 2 * expTerm C σ c n j) := by
    intro j hjIcc
    rw [Finset.mem_Icc] at hjIcc
    rcases hjIcc with ⟨hj2, hjJ⟩
    have hjK : j ≤ K := hjJ.trans hJK
    have hjstop : stopCondition C σ c n j :=
      stopCondition_of_le C σ c hd hcpos hj2 hjJ hstopJ
    have hMfinite : localPackingNumber C
        (C.diam PX / (2 : ℝ) ^ (j - 2)) (2 * c) ≠ ⊤ := by
      simpa [localRadius] using hjstop.2.1
    have hδle : deltaAt C c J ≤ deltaAt C c j :=
      deltaAt_antitone C hcpos (by omega) hjJ
    have hδsq : (deltaAt C c J) ^ 2 ≤ (deltaAt C c j) ^ 2 :=
      sq_le_sq' (by linarith [deltaAt_nonneg C hcpos J]) hδle
    have hεsmall : ε ≤ paperB * (deltaAt C c j) ^ 2 / (C.L + σ ^ 2) := by
      calc
        ε ≤ paperB * (deltaAt C c J) ^ 2 / (C.L + σ ^ 2) := hεsmallJ
        _ ≤ paperB * (deltaAt C c j) ^ 2 / (C.L + σ ^ 2) := by
          apply div_le_div_of_nonneg_right ?_ hSpos.le
          exact mul_le_mul_of_nonneg_left hδsq (by norm_num [paperB])
    have hcor := corollary_3_10 Q C hfstar hc8 G hG hn hm hnpos D hε0 hε64
      j hj2 hjK hd hMfinite hεsmall
    have hset : step j = {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
        ¬ (C.diam PX / (2 : ℝ) ^ (j - 2) <
            ‖path p.2 (j - 1) - fstar‖) ∧
          C.diam PX / (2 : ℝ) ^ (j - 1) <
            ‖path p.2 j - fstar‖} := by
      ext p
      simp only [step, A, Set.mem_diff, Set.mem_setOf_eq, path]
      have hprev : farRadius C (j - 1) = C.diam PX / (2 : ℝ) ^ (j - 2) := by
        rw [farRadius_eq_localRadius]
        rfl
      have hnow : farRadius C j = C.diam PX / (2 : ℝ) ^ (j - 1) := rfl
      rw [hprev, hnow]
      tauto
    rw [hset]
    have hcor' := hcor
    simp only [zetaAt] at hcor'
    simpa [M, expTerm, localRadius] using hcor'
  have hM_le_J : ∀ j ∈ Finset.Icc 2 J, M j ≤ M J := by
    intro j hjIcc
    rw [Finset.mem_Icc] at hjIcc
    have hfinJ : localPackingNumber C (localRadius C J) (2 * c) ≠ ⊤ :=
      hstopJ.2.1
    exact localPackingNat_le_of_level_le C hd hjIcc.2 hcpos hfinJ
  have hsum_real : (∑ j ∈ Finset.Icc 2 J, 4 * ((M j : ℕ) : ℝ) ^ 2 *
        expTerm C σ c n j) ≤ 8 * Real.exp (-(x / 2)) := by
    have hM_cast_le : ∀ j ∈ Finset.Icc 2 J,
        ((M j : ℕ) : ℝ) ≤ ((M J : ℕ) : ℝ) := by
      intro j hjIcc
      exact_mod_cast hM_le_J j hjIcc
    have hsum_M : (∑ j ∈ Finset.Icc 2 J, 4 * ((M j : ℕ) : ℝ) ^ 2 *
          expTerm C σ c n j) ≤
        4 * ((M J : ℕ) : ℝ) ^ 2 * (∑ j ∈ Finset.Icc 2 J, expTerm C σ c n j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hjIcc
      have hle : ((M j : ℕ) : ℝ) ≤ ((M J : ℕ) : ℝ) := hM_cast_le j hjIcc
      have hsq : ((M j : ℕ) : ℝ) ^ 2 ≤ ((M J : ℕ) : ℝ) ^ 2 := by
        have hnn : (0 : ℝ) ≤ ((M j : ℕ) : ℝ) := Nat.cast_nonneg _
        simpa [sq] using mul_self_le_mul_self hnn hle
      have h1 : 4 * ((M j : ℕ) : ℝ) ^ 2 ≤ 4 * ((M J : ℕ) : ℝ) ^ 2 := by
        nlinarith
      exact mul_le_mul_of_nonneg_right h1 (expTerm_pos C σ c n j).le
    have hlog_at : ∀ j, 2 ≤ j → j ≤ J →
        Real.log 2 < (n : ℝ) * (etaAt C σ c j) ^ 2 := by
      intro j hj2 hjJ
      have hjstop := stopCondition_of_le C σ c hd hcpos hj2 hjJ hstopJ
      exact lt_of_le_of_lt (le_max_right _ _) hjstop.2.2
    have hexpsum : (∑ j ∈ Finset.Icc 2 J, expTerm C σ c n j) ≤
        2 * expTerm C σ c n J :=
      expTerm_sum_le_two C σ c hcpos n hJ2 hlog_at
    have hM_sq_exp : (((M J : ℕ) : ℝ) ^ 2) ≤ Real.exp (x / 2) := by
      have hlog4 : 4 * localEntropy C (localRadius C J) (2 * c) < x :=
        lt_of_le_of_lt (le_max_left _ _) hstopJ.2.2
      have hlogM : Real.log (((M J : ℕ) : ℝ)) < x / 4 := by
        have hfinJ : localPackingNumber C (localRadius C J) (2 * c) ≠ ⊤ := hstopJ.2.1
        have hMpos_nat : 0 < M J :=
          localPackingNat_pos C (localRadius_pos C hd).le (by positivity : 0 < 2 * c) hfinJ
        have hMpos : 0 < ((M J : ℕ) : ℝ) := by exact_mod_cast hMpos_nat
        have hlogunfold : localEntropy C (localRadius C J) (2 * c) =
            Real.log (((M J : ℕ) : ℝ)) := rfl
        rw [hlogunfold] at hlog4
        linarith
      have hM_le_exp : (((M J : ℕ) : ℝ)) ≤ Real.exp (x / 4) := by
        have hfinJ : localPackingNumber C (localRadius C J) (2 * c) ≠ ⊤ := hstopJ.2.1
        have hMpos_nat : 0 < M J :=
          localPackingNat_pos C (localRadius_pos C hd).le (by positivity : 0 < 2 * c) hfinJ
        have hMpos : 0 < ((M J : ℕ) : ℝ) := by exact_mod_cast hMpos_nat
        rw [← Real.exp_log hMpos]
        exact Real.exp_le_exp.mpr hlogM.le
      have hsq : (((M J : ℕ) : ℝ)) ^ 2 ≤ (Real.exp (x / 4)) ^ 2 := by
        have hnn : (0 : ℝ) ≤ ((M J : ℕ) : ℝ) := Nat.cast_nonneg _
        simpa [sq] using mul_self_le_mul_self hnn hM_le_exp
      have hexp2 : (Real.exp (x / 4)) ^ 2 = Real.exp (x / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
        ring
      simpa [hexp2] using hsq
    have hprod : (((M J : ℕ) : ℝ) ^ 2) * expTerm C σ c n J ≤
        Real.exp (-(x / 2)) := by
      have hprod1 : (((M J : ℕ) : ℝ) ^ 2) * expTerm C σ c n J ≤
          Real.exp (x / 2) * Real.exp (-x) := by
        have heq : expTerm C σ c n J = Real.exp (-x) := rfl
        rw [heq]
        exact mul_le_mul_of_nonneg_right hM_sq_exp (Real.exp_pos _).le
      have hexpadd : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-(x / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      simpa [hexpadd] using hprod1
    calc
      (∑ j ∈ Finset.Icc 2 J, 4 * ((M j : ℕ) : ℝ) ^ 2 * expTerm C σ c n j)
          ≤ 4 * ((M J : ℕ) : ℝ) ^ 2 * (∑ j ∈ Finset.Icc 2 J, expTerm C σ c n j) := hsum_M
      _ ≤ 4 * ((M J : ℕ) : ℝ) ^ 2 * (2 * expTerm C σ c n J) := by
          have hnonneg : 0 ≤ 4 * ((M J : ℕ) : ℝ) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hexpsum hnonneg
      _ = 8 * ((((M J : ℕ) : ℝ) ^ 2) * expTerm C σ c n J) := by ring
      _ ≤ 8 * Real.exp (-(x / 2)) := by
          exact mul_le_mul_of_nonneg_left hprod (by norm_num)
  have hstep_sum : D.law (⋃ j ∈ Finset.Icc 2 J, step j) ≤
      ∑ j ∈ Finset.Icc 2 J, D.law (step j) :=
    measure_biUnion_finset_le (Finset.Icc 2 J) step
  calc
    D.law (A J)
        ≤ D.law (A 1 ∪ ⋃ j ∈ Finset.Icc 2 J, step j) :=
          measure_mono (telescoping_finite A hJ1)
    _ ≤ D.law (A 1) + D.law (⋃ j ∈ Finset.Icc 2 J, step j) := measure_union_le _ _
    _ = D.law (⋃ j ∈ Finset.Icc 2 J, step j) := by rw [hA1_null, zero_add]
    _ ≤ ∑ j ∈ Finset.Icc 2 J, D.law (step j) := hstep_sum
    _ ≤ ∑ j ∈ Finset.Icc 2 J,
          ENNReal.ofReal (4 * ((M j : ℕ) : ℝ) ^ 2 * expTerm C σ c n j) :=
        Finset.sum_le_sum hper_j
    _ = ENNReal.ofReal (∑ j ∈ Finset.Icc 2 J,
          4 * ((M j : ℕ) : ℝ) ^ 2 * expTerm C σ c n j) := by
        rw [← ENNReal.ofReal_sum_of_nonneg]
        intro j _
        exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (expTerm_pos C σ c n j).le
    _ ≤ ENNReal.ofReal (8 * Real.exp (-(x / 2))) :=
        ENNReal.ofReal_le_ofReal hsum_real
    _ = ENNReal.ofReal (8 * Real.exp (-((n : ℝ) * (etaAt C σ c J) ^ 2 / 2))) := rfl

noncomputable def pathKappa {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ) : ℝ :=
  (1 + 3 * c) / 2 * Real.sqrt ((C.L + σ ^ 2) / paperA)

lemma pathKappa_nonneg {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ) (hc : 0 < c) :
    0 ≤ pathKappa C σ c := by
  unfold pathKappa
  have hS : 0 < C.L + σ ^ 2 := by nlinarith [C.L_pos, sq_nonneg σ]
  have hA : 0 < paperA := by norm_num [paperA]
  positivity

lemma pathKappa_mul_etaAt {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ)
    {j : ℕ} (hj1 : 1 ≤ j) (hc : 0 < c) :
    pathKappa C σ c * etaAt C σ c j =
      C.diam PX * (1 + 3 * c) / ((2 : ℝ) ^ (j - 1) * c) := by
  have hS : 0 < C.L + σ ^ 2 := by nlinarith [C.L_pos, sq_nonneg σ]
  have hA : 0 < paperA := by norm_num [paperA]
  have hsqrt : Real.sqrt ((C.L + σ ^ 2) / paperA) *
      Real.sqrt (paperA / (C.L + σ ^ 2)) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hS.le hA.le)]
    have hprod : ((C.L + σ ^ 2) / paperA) * (paperA / (C.L + σ ^ 2)) = 1 := by
      field_simp [hS.ne', hA.ne']
    rw [hprod, Real.sqrt_one]
  unfold pathKappa etaAt deltaAt
  have hre : (1 + 3 * c) / 2 * Real.sqrt ((C.L + σ ^ 2) / paperA) *
      (Real.sqrt (paperA / (C.L + σ ^ 2)) *
        (C.diam PX / ((2 : ℝ) ^ (j - 1) * (c / 2)))) =
      (1 + 3 * c) / 2 *
        (Real.sqrt ((C.L + σ ^ 2) / paperA) *
          Real.sqrt (paperA / (C.L + σ ^ 2))) *
        (C.diam PX / ((2 : ℝ) ^ (j - 1) * (c / 2))) := by ring
  rw [hre, hsqrt, mul_one]
  have hpow : (2 : ℝ) ^ (j - 1) ≠ 0 := by positivity
  field_simp [hc.ne', hpow]

lemma diam_lt_pathKappa_mul_etaAt_one {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) (hc : 0 < c) (hd : 0 < C.diam PX) :
    C.diam PX < pathKappa C σ c * etaAt C σ c 1 := by
  rw [pathKappa_mul_etaAt C σ c (j := 1) (by omega) hc]
  norm_num
  rw [lt_div_iff₀ hc]
  have hpos : 0 < C.diam PX * (1 + 2 * c) := by positivity
  nlinarith

lemma algorithm2Path_cauchy {PX : Measure α} (C : FunctionClass PX) (σ ε c : ℝ)
    {K : ℕ} (hc : 0 < c) (G : TreeData C K) (hG : Algorithm1Tree C K c G)
    (n : ℕ) (sample : Fin n → α × ℝ) {j₁ j₂ : ℕ}
    (hj1 : 1 ≤ j₁) (hj12 : j₁ ≤ j₂) (hj2 : j₂ ≤ K) :
    ‖algorithm2Path C σ ε c hc G hG n sample j₁ -
        algorithm2Path C σ ε c hc G hG n sample j₂‖ ≤
      C.diam PX * (2 + 4 * c) / (c * (2 : ℝ) ^ j₁) := by
  let f : ℕ → L2 PX := algorithm2Path C σ ε c hc G hG n sample
  have hroot : f 1 = G.root := algorithm2Path_root C σ ε c hc G hG n sample (by omega)
  have hstep : ∀ j, 1 ≤ j → j < K → f (j + 1) ∈ G.offspring j (f j) := by
    intro j hj1 hjK
    have hj2 : 2 ≤ j + 1 := by omega
    have hjK1 : j + 1 ≤ K := by omega
    have hsucc := algorithm2Path_succ C σ ε c hc G hG n sample (j := j + 1) hj2 hjK1
    have hprev : j + 1 - 1 = j := by omega
    have hmemlevel : f j ∈ G.level j :=
      algorithm2Path_mem_level C σ ε c hc G hG n sample hj1 (by omega)
    have hmem : algorithm2Next C c hc G hG n (zetaAt C σ ε c (j + 1)) sample
        hj2 hjK1 (f j) (by simpa [hprev] using hmemlevel) ∈ G.offspring j (f j) :=
      algorithm2Next_mem_offspring C c hc G hG n _ sample hj2 hjK1 (f j)
        (by simpa [hprev] using hmemlevel)
    simpa [f, hsucc, hprev] using hmem
  rcases hG with ⟨_, _, _, _, _, _, _, hcauchy⟩
  exact hcauchy f hroot hstep j₁ j₂ hj1 hj12 hj2

lemma cauchy_add_farRadius_eq_kappa_eta {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hc : 0 < c) :
    farRadius C j + C.diam PX * (2 + 4 * c) / (c * (2 : ℝ) ^ j) =
      pathKappa C σ c * etaAt C σ c j := by
  rw [pathKappa_mul_etaAt C σ c hj1 hc]
  unfold farRadius
  have hpow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
    have hsub : j = (j - 1) + 1 := by omega
    calc
      (2 : ℝ) ^ j = (2 : ℝ) ^ ((j - 1) + 1) := congrArg (fun e => (2 : ℝ) ^ e) hsub
      _ = 2 * (2 : ℝ) ^ (j - 1) := by rw [pow_succ]; ring
      _ = 2 * (2 : ℝ) ^ (j - 1) := rfl
  rw [hpow]
  have hpowpos : (2 : ℝ) ^ (j - 1) ≠ 0 := by positivity
  field_simp [hc.ne', hpowpos]
  ring

lemma uniform_path_tail_bound {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    (C : FunctionClass PX) {fstar : L2 PX} (hfstar : fstar ∈ C.F)
    {ε c : ℝ} (hc8 : 8 ≤ c) {K Jcontrol Jfinal n m : ℕ}
    (G : TreeData C K) (hG : Algorithm1Tree C K c G)
    (hn : n = 2 * m) (hm : 2 ≤ m) (hnpos : 0 < n)
    (D : ContaminatedJointLaw n m (responseLaw Q.Q (fstar : α → ℝ)))
    (hε0 : 0 ≤ ε) (hε64 : ε ≤ 1 / 64) (hd : 0 < C.diam PX)
    (hJcontrol1 : 1 ≤ Jcontrol) (hJcontrol_final : Jcontrol ≤ Jfinal)
    (hJfinalK : Jfinal ≤ K)
    (hstopControl : 2 ≤ Jcontrol → stopCondition C σ c n Jcontrol)
    (hεsmallControl : ε ≤ paperB * (deltaAt C c Jcontrol) ^ 2 / (C.L + σ ^ 2))
    {x : ℝ} (hxge : etaAt C σ c Jcontrol ≤ x) :
    D.law {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
        pathKappa C σ c * x <
          ‖algorithm2Path C σ ε c (by linarith : 0 < c) G hG n p.2 Jfinal - fstar‖} ≤
      ENNReal.ofReal (8 * Real.exp (-((n : ℝ) * x ^ 2 / 8))) := by
  classical
  have hcpos : 0 < c := by linarith
  let path : (Fin n → α × ℝ) → ℕ → L2 PX := fun sample j =>
    algorithm2Path C σ ε c hcpos G hG n sample j
  let E : Set ((Fin n → α × ℝ) × (Fin n → α × ℝ)) :=
    {p | pathKappa C σ c * x < ‖path p.2 Jfinal - fstar‖}
  have hE_null_of_large : etaAt C σ c 1 ≤ x → D.law E = 0 := by
    intro hxlarge
    have hsub : E ⊆ (∅ : Set ((Fin n → α × ℝ) × (Fin n → α × ℝ))) := by
      intro p hp
      have hJfinal1 : 1 ≤ Jfinal := hJcontrol1.trans hJcontrol_final
      have hkap_ge : pathKappa C σ c * etaAt C σ c 1 ≤ pathKappa C σ c * x := by
        exact mul_le_mul_of_nonneg_left hxlarge (pathKappa_nonneg C σ c hcpos)
      have hk1_gt : C.diam PX < pathKappa C σ c * etaAt C σ c 1 :=
        diam_lt_pathKappa_mul_etaAt_one C σ c hcpos hd
      have hdist : ‖path p.2 Jfinal - fstar‖ ≤ C.diam PX := by
        have hmem : path p.2 Jfinal ∈ C.F := by
          have hlev := algorithm2Path_mem_level C σ ε c hcpos G hG n p.2 hJfinal1 hJfinalK
          rcases hG with ⟨_, _, hlevels, _⟩
          exact hlevels Jfinal hJfinal1 hJfinalK _ hlev
        exact C.norm_le_diam hmem hfstar
      have : pathKappa C σ c * x < C.diam PX := by
        calc
          pathKappa C σ c * x < ‖path p.2 Jfinal - fstar‖ := hp
          _ ≤ C.diam PX := hdist
      exact (not_lt_of_ge (lt_of_lt_of_le hk1_gt hkap_ge).le) this
    exact measure_mono_null hsub (by simp)
  by_cases hxlarge : etaAt C σ c 1 ≤ x
  · rw [hE_null_of_large hxlarge]
    exact bot_le
  · have hxle1 : x ≤ etaAt C σ c 1 := le_of_lt (lt_of_not_ge hxlarge)
    let S : Finset ℕ := (Finset.Icc 1 Jcontrol).filter (fun j => etaAt C σ c j ≤ x)
    have hSne : S.Nonempty := by
      refine ⟨Jcontrol, ?_⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hJcontrol1, le_rfl⟩, hxge⟩
    let J : ℕ := S.min' hSne
    have hJmem : J ∈ S := Finset.min'_mem S hSne
    rw [Finset.mem_filter, Finset.mem_Icc] at hJmem
    rcases hJmem with ⟨⟨hJ1, hJleControl⟩, hJeta_le_x⟩
    have hx_le_two : x ≤ 2 * etaAt C σ c J := by
      by_cases hJeq : J = 1
      · rw [hJeq] at hJeta_le_x
        have heq : x = etaAt C σ c 1 := le_antisymm hxle1 hJeta_le_x
        rw [heq]
        linarith [etaAt_nonneg C σ c hcpos 1]
      · have hJ2 : 2 ≤ J := by omega
        have hJpred_not : J - 1 ∉ S := by
          intro hmem
          have hle : J ≤ J - 1 := Finset.min'_le S (J - 1) hmem
          omega
        have hpred_in_Icc : J - 1 ∈ Finset.Icc 1 Jcontrol := by
          rw [Finset.mem_Icc]
          omega
        have hnoteta : ¬ etaAt C σ c (J - 1) ≤ x := by
          intro hle
          exact hJpred_not (Finset.mem_filter.mpr ⟨hpred_in_Icc, hle⟩)
        have hxlt : x < etaAt C σ c (J - 1) := lt_of_not_ge hnoteta
        have hpred_eq := etaAt_pred_eq_two_mul C σ c hcpos hJ2
        rw [hpred_eq] at hxlt
        linarith
    by_cases hJeq1 : J = 1
    · rw [hJeq1] at hJeta_le_x
      rw [hE_null_of_large hJeta_le_x]
      exact bot_le
    · have hJ2 : 2 ≤ J := by omega
      have hstopControl' : stopCondition C σ c n Jcontrol := hstopControl (by omega)
      have hJstop : stopCondition C σ c n J :=
        stopCondition_of_le C σ c hd hcpos hJ2 hJleControl hstopControl'
      have hδle : deltaAt C c Jcontrol ≤ deltaAt C c J :=
        deltaAt_antitone C hcpos (j := J) (k := Jcontrol) hJ1 hJleControl
      have hδsq : (deltaAt C c Jcontrol) ^ 2 ≤ (deltaAt C c J) ^ 2 :=
        sq_le_sq' (by linarith [deltaAt_nonneg C hcpos Jcontrol]) hδle
      have hSpos : 0 < C.L + σ ^ 2 := by nlinarith [C.L_pos, sq_nonneg σ]
      have hεsmallJ : ε ≤ paperB * (deltaAt C c J) ^ 2 / (C.L + σ ^ 2) := by
        calc
          ε ≤ paperB * (deltaAt C c Jcontrol) ^ 2 / (C.L + σ ^ 2) := hεsmallControl
          _ ≤ paperB * (deltaAt C c J) ^ 2 / (C.L + σ ^ 2) := by
            apply div_le_div_of_nonneg_right ?_ hSpos.le
            exact mul_le_mul_of_nonneg_left hδsq (by norm_num [paperB])
      have htail := path_tail_bound Q C hfstar hc8 G hG hn hm hnpos D hε0 hε64 hd
        hJ2 ((hJleControl.trans hJcontrol_final).trans hJfinalK) hJstop hεsmallJ
      let Far : Set ((Fin n → α × ℝ) × (Fin n → α × ℝ)) :=
        {p | farRadius C J < ‖path p.2 J - fstar‖}
      have hE_sub_Far : E ⊆ Far := by
        intro p hp
        by_contra hnotFar
        have hdistJ : ‖path p.2 J - fstar‖ ≤ farRadius C J := le_of_not_gt hnotFar
        have hcauchy : ‖path p.2 Jfinal - path p.2 J‖ ≤
            C.diam PX * (2 + 4 * c) / (c * (2 : ℝ) ^ J) := by
          have h := algorithm2Path_cauchy C σ ε c hcpos G hG n p.2 hJ1
            (hJleControl.trans hJcontrol_final) hJfinalK
          simpa [path, norm_sub_rev] using h
        have htri : ‖path p.2 Jfinal - fstar‖ ≤
            ‖path p.2 Jfinal - path p.2 J‖ + ‖path p.2 J - fstar‖ := by
          have h := norm_add_le (path p.2 Jfinal - path p.2 J) (path p.2 J - fstar)
          have heq : (path p.2 Jfinal - path p.2 J) + (path p.2 J - fstar) =
              path p.2 Jfinal - fstar := by abel
          simpa [heq] using h
        have hbound : ‖path p.2 Jfinal - fstar‖ ≤
            farRadius C J + C.diam PX * (2 + 4 * c) / (c * (2 : ℝ) ^ J) := by
          calc
            ‖path p.2 Jfinal - fstar‖ ≤
                ‖path p.2 Jfinal - path p.2 J‖ + ‖path p.2 J - fstar‖ := htri
            _ ≤ C.diam PX * (2 + 4 * c) / (c * (2 : ℝ) ^ J) + farRadius C J :=
              add_le_add hcauchy hdistJ
            _ = farRadius C J + C.diam PX * (2 + 4 * c) / (c * (2 : ℝ) ^ J) := by ring
        have hsum := cauchy_add_farRadius_eq_kappa_eta C σ c hJ1 hcpos
        have hdist_le_kappa := hbound.trans_eq hsum
        have hkappa_le : pathKappa C σ c * etaAt C σ c J ≤ pathKappa C σ c * x :=
          mul_le_mul_of_nonneg_left hJeta_le_x (pathKappa_nonneg C σ c hcpos)
        have : pathKappa C σ c * x < ‖path p.2 Jfinal - fstar‖ := by
          simpa [E, path] using hp
        exact (not_lt_of_ge (hdist_le_kappa.trans hkappa_le)) this
      calc
        D.law E ≤ D.law Far := measure_mono hE_sub_Far
        _ ≤ ENNReal.ofReal (8 * Real.exp (-((n : ℝ) * (etaAt C σ c J) ^ 2 / 2))) := htail
        _ ≤ ENNReal.ofReal (8 * Real.exp (-((n : ℝ) * x ^ 2 / 8))) := by
          apply ENNReal.ofReal_le_ofReal
          have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          have hx2 : x ^ 2 ≤ (2 * etaAt C σ c J) ^ 2 := by
            exact sq_le_sq' (by linarith [etaAt_nonneg C σ c hcpos J]) hx_le_two
          have hexp_le : Real.exp (-((n : ℝ) * (etaAt C σ c J) ^ 2 / 2)) ≤
              Real.exp (-((n : ℝ) * x ^ 2 / 8)) := by
            apply Real.exp_le_exp.mpr
            have hx2' : x ^ 2 ≤ 4 * (etaAt C σ c J) ^ 2 := by
              nlinarith
            nlinarith
          exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)

lemma integral_Ioi_mul_exp_neg_mul_sq {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) :
    ∫ x in Set.Ioi η, x * Real.exp (-a * x ^ 2) =
      Real.exp (-a * η ^ 2) / (2 * a) := by
  let G : ℝ → ℝ := fun x => (-(1 / (2 * a))) * Real.exp (-a * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt G (x * Real.exp (-a * x ^ 2)) x := by
    intro x
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 (x := x))
    have h1 : HasDerivAt (fun y : ℝ => (-a) * y ^ 2) ((-a) * (2 * x)) x :=
      hsq.const_mul (-a)
    have h2 := (Real.hasDerivAt_exp ((-a) * x ^ 2)).comp x h1
    have h3 := h2.const_mul (-(1 / (2 * a)))
    have h3G : HasDerivAt G
        (-(1 / (2 * a)) * (Real.exp (-a * x ^ 2) * ((-a) * (2 * x)))) x := by
      simpa [G, Function.comp_def] using h3
    have hdeq : (-(1 / (2 * a)) * (Real.exp (-a * x ^ 2) * ((-a) * (2 * x)))) =
        x * Real.exp (-a * x ^ 2) := by
      field_simp [ha.ne']
      try ring
    exact h3G.congr_deriv hdeq
  have hnonneg : ∀ x ∈ Set.Ioi η, 0 ≤ x * Real.exp (-a * x ^ 2) := by
    intro x hx
    have hxpos : 0 < x := lt_of_le_of_lt hη (Set.mem_Ioi.mp hx)
    exact mul_nonneg hxpos.le (Real.exp_pos _).le
  have hlim : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have hquad : Filter.Tendsto (fun x : ℝ => (-a) * x ^ 2) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_const_mul_pow_atTop (n := 2) (by norm_num) (by linarith)
    have hexp : Filter.Tendsto (fun x : ℝ => Real.exp ((-a) * x ^ 2)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hquad
    have hmul : Filter.Tendsto (fun x : ℝ => (-(1 / (2 * a))) * Real.exp ((-a) * x ^ 2))
        Filter.atTop (nhds 0) := by
      simpa using hexp.const_mul (-(1 / (2 * a)))
    simpa [G] using hmul
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := η) (g := G) (g' := fun x => x * Real.exp (-a * x ^ 2))
    (fun x _ => hderiv x) hnonneg hlim
  rw [hint]
  dsimp [G]
  field_simp [ha.ne']
  ring

lemma pathKappa_pos {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ) (hc : 0 < c) :
    0 < pathKappa C σ c := by
  unfold pathKappa
  have hS : 0 < C.L + σ ^ 2 := by nlinarith [C.L_pos, sq_nonneg σ]
  have hA : 0 < paperA := by norm_num [paperA]
  have hcoef : 0 < (1 + 3 * c) / 2 := by linarith
  have hsqrt : 0 < Real.sqrt ((C.L + σ ^ 2) / paperA) :=
    Real.sqrt_pos.mpr (div_pos hS hA)
  positivity

lemma etaAt_pos {PX : Measure α} (C : FunctionClass PX) {σ c : ℝ}
    (hc : 0 < c) (hd : 0 < C.diam PX) (j : ℕ) :
    0 < etaAt C σ c j := by
  unfold etaAt
  have hS : 0 < C.L + σ ^ 2 := by nlinarith [C.L_pos, sq_nonneg σ]
  have hA : 0 < paperA := by norm_num [paperA]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hA hS)) (deltaAt_pos C hc hd j)

variable {Ω : Type*} [MeasurableSpace Ω]

lemma exp_neg_le_four_div_sq {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 4 / y ^ 2 := by
  have hhalf := Real.add_one_le_exp (y / 2)
  have hhalf_nonneg : 0 ≤ y / 2 + 1 := by positivity
  have hsq : (y / 2 + 1) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 := by
    exact pow_le_pow_left₀ hhalf_nonneg hhalf 2
  have hexp : (Real.exp (y / 2)) ^ 2 = Real.exp y := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at hsq
  have hy2 : y ^ 2 ≤ 4 * Real.exp y := by nlinarith
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos y) (sq_pos_of_pos hy)]
  nlinarith [Real.exp_pos y]

lemma dyadic_step_bound (η x : ℝ) (J : ℕ) (hη : 0 < η) (hx0 : η ≤ x)
    (hxJ : x ≤ η * (2 : ℝ) ^ J) :
    x ^ 2 ≤ η ^ 2 + ∑ j ∈ Finset.range J,
      ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
        (if η * (2 : ℝ) ^ j < x then (1 : ℝ) else 0) := by
  induction J generalizing x with
  | zero =>
      have hxeq : x = η := le_antisymm (by simpa using hxJ) hx0
      simp [hxeq]
  | succ J ih =>
      let tJ : ℝ := η * (2 : ℝ) ^ J
      have htJpos : 0 < tJ := by dsimp [tJ]; positivity
      have hxJ' : x ≤ η * (2 : ℝ) ^ (J + 1) := by simpa [pow_succ] using hxJ
      rw [Finset.sum_range_succ]
      by_cases hle : x ≤ tJ
      · have hrec := ih x hx0 hle
        have hterm_nonneg : 0 ≤
            ((η * (2 : ℝ) ^ (J + 1)) ^ 2 - (η * (2 : ℝ) ^ J) ^ 2) *
              (if η * (2 : ℝ) ^ J < x then (1 : ℝ) else 0) := by
          have hsquare : (tJ) ^ 2 ≤ (η * (2 : ℝ) ^ (J + 1)) ^ 2 := by
            have hnext : η * (2 : ℝ) ^ (J + 1) = 2 * tJ := by
              dsimp [tJ]
              rw [pow_succ]
              ring
            rw [hnext]
            nlinarith [sq_pos_of_pos htJpos]
          have hcoeff : 0 ≤ ((η * (2 : ℝ) ^ (J + 1)) ^ 2 - (η * (2 : ℝ) ^ J) ^ 2) :=
            sub_nonneg.mpr (by simpa [tJ] using hsquare)
          have hind : 0 ≤ (if η * (2 : ℝ) ^ J < x then (1 : ℝ) else 0) := by
            by_cases hc : η * (2 : ℝ) ^ J < x <;> simp [hc]
          have hmul := mul_nonneg hcoeff hind
          simpa [tJ] using hmul
        linarith
      · have htJltx : tJ < x := lt_of_not_ge hle
        have hall : ∀ j ∈ Finset.range J,
            (if η * (2 : ℝ) ^ j < x then (1 : ℝ) else 0) = 1 := by
          intro j hj
          rw [Finset.mem_range] at hj
          have hpowlt : (2 : ℝ) ^ j < (2 : ℝ) ^ J :=
            pow_lt_pow_right₀ (by norm_num) hj
          have htj : η * (2 : ℝ) ^ j < tJ := by
            exact mul_lt_mul_of_pos_left hpowlt hη
          have hlt : η * (2 : ℝ) ^ j < x := htj.trans htJltx
          simp [hlt]
        have hsum_old : (∑ j ∈ Finset.range J,
            ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
              (if η * (2 : ℝ) ^ j < x then (1 : ℝ) else 0)) = tJ ^ 2 - η ^ 2 := by
          have hsum_eq : (∑ j ∈ Finset.range J,
              ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
                (if η * (2 : ℝ) ^ j < x then (1 : ℝ) else 0)) =
              ∑ j ∈ Finset.range J,
                ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) := by
            exact Finset.sum_congr rfl (fun j hj => by rw [hall j hj, mul_one])
          rw [hsum_eq]
          have htel := Finset.sum_range_sub (fun j => (η * (2 : ℝ) ^ j) ^ 2) J
          simpa [tJ] using htel
        have hnewcond : η * (2 : ℝ) ^ J < x := by simpa [tJ] using htJltx
        rw [hsum_old]
        rw [if_pos hnewcond]
        have hx_sq : x ^ 2 ≤ (η * (2 : ℝ) ^ (J + 1)) ^ 2 := by
          have hxnn : 0 ≤ x := hη.le.trans hx0
          have hxJ'' : x ≤ η * (2 : ℝ) ^ (J + 1) := hxJ'
          exact sq_le_sq' (by linarith [mul_nonneg hη.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (J + 1))]) hxJ''
        nlinarith [hx_sq]

lemma geom_quarter_sum_le (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j) ≤ 4 / 3 := by
  have hexact : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ N) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [hexact N]
  have hpow_nonneg : 0 ≤ (1 / 4 : ℝ) ^ N := by positivity
  nlinarith

lemma dyadic_tail_sum_bound (η α : ℝ) (N : ℕ) (hη : 0 < η) (hα : 0 < α)
    (hlog : Real.log 2 < 8 * α * η ^ 2) :
    (∑ j ∈ Finset.range N,
      ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
        (8 * Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2)))) ≤
      (128 / (Real.log 2 / 8) ^ 2) * η ^ 2 := by
  let u0 : ℝ := Real.log 2 / 8
  have hu0pos : 0 < u0 := by dsimp [u0]; positivity
  have hu_ge : u0 ≤ α * η ^ 2 := by
    dsimp [u0]
    nlinarith
  have hterm : ∀ j ∈ Finset.range N,
      ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
        (8 * Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2))) ≤
      24 * η ^ 2 * (4 / (u0 ^ 2 * (4 : ℝ) ^ j)) := by
    intro j hj
    let q : ℝ := (4 : ℝ) ^ j
    have hqpos : 0 < q := by dsimp [q]; positivity
    have hpow4 : ((2 : ℝ) ^ j) ^ 2 = q := by
      dsimp [q]
      calc
        ((2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (j * 2) := by rw [pow_mul]
        _ = (2 : ℝ) ^ (2 * j) := by congr 1; ring
        _ = ((2 : ℝ) ^ 2) ^ j := by rw [pow_mul]
        _ = (4 : ℝ) ^ j := by norm_num
    have hdelta : (η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2 =
        3 * η ^ 2 * q := by
      have hpow2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
      rw [hpow2, mul_pow, mul_pow, mul_pow, hpow4]
      norm_num
      ring
    have hdecay : Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2)) ≤
        Real.exp (-(u0 * q)) := by
      apply Real.exp_le_exp.mpr
      rw [show α * (η * (2 : ℝ) ^ j) ^ 2 = (α * η ^ 2) * q by
        rw [mul_pow, hpow4]; ring]
      have hqnonneg : 0 ≤ q := hqpos.le
      nlinarith
    have hqexp : q * Real.exp (-(u0 * q)) ≤ 4 / (u0 ^ 2 * q) := by
      have hy : 0 < u0 * q := mul_pos hu0pos hqpos
      have h := exp_neg_le_four_div_sq hy
      have hqmul := mul_le_mul_of_nonneg_left h hqpos.le
      have heq : q * (4 / (u0 * q) ^ 2) = 4 / (u0 ^ 2 * q) := by
        field_simp [hu0pos.ne', hqpos.ne']
      simpa [heq] using hqmul
    have hqexp2 : q * Real.exp (-(u0 * q)) ≤ 4 / (u0 ^ 2 * q) := hqexp
    have hdelta_exp : 3 * η ^ 2 * q *
        Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2)) ≤
        3 * η ^ 2 * (4 / (u0 ^ 2 * q)) := by
      have h1 : Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2)) ≤
          Real.exp (-(u0 * q)) := hdecay
      have h2 : (3 * η ^ 2 * q) *
          Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2)) ≤
          (3 * η ^ 2 * q) * Real.exp (-(u0 * q)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (3 * η ^ 2 * q) * Real.exp (-(u0 * q)) ≤
          3 * η ^ 2 * (4 / (u0 ^ 2 * q)) := by
        calc
          (3 * η ^ 2 * q) * Real.exp (-(u0 * q)) =
              (3 * η ^ 2) * (q * Real.exp (-(u0 * q))) := by ring
          _ ≤ (3 * η ^ 2) * (4 / (u0 ^ 2 * q)) :=
            mul_le_mul_of_nonneg_left hqexp (by positivity)
          _ = 3 * η ^ 2 * (4 / (u0 ^ 2 * q)) := by ring
      exact h2.trans h3
    calc
      ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
          (8 * Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2)))
          = 24 * η ^ 2 * (q * Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2))) := by
              rw [hdelta]
              ring
      _ ≤ 24 * η ^ 2 * (Real.exp (-(u0 * q)) * q) := by
              have h1 := mul_le_mul_of_nonneg_left hdecay (by positivity : 0 ≤ 24 * η ^ 2 * q)
              simpa [mul_comm, mul_left_comm, mul_assoc] using h1
      _ ≤ 24 * η ^ 2 * (4 / (u0 ^ 2 * q)) := by
              exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hqexp) (by positivity)
      _ = 24 * η ^ 2 * (4 / (u0 ^ 2 * (4 : ℝ) ^ j)) := by rfl
  calc
    (∑ j ∈ Finset.range N,
      ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
        (8 * Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2))))
        ≤ ∑ j ∈ Finset.range N, 24 * η ^ 2 * (4 / (u0 ^ 2 * (4 : ℝ) ^ j)) :=
          Finset.sum_le_sum hterm
    _ = 96 * η ^ 2 / u0 ^ 2 * (∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          have hqpos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
          have hqinv : (1 / 4 : ℝ) ^ j = 1 / (4 : ℝ) ^ j := by
            rw [one_div, inv_pow, one_div]
          rw [hqinv]
          field_simp [hu0pos.ne', hqpos.ne']
          try ring
    _ ≤ 96 * η ^ 2 / u0 ^ 2 * (4 / 3) := by
          have hconst : 0 ≤ 96 * η ^ 2 / u0 ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left (geom_quarter_sum_le N) hconst
    _ = (128 / u0 ^ 2) * η ^ 2 := by
          field_simp [hu0pos.ne']
          ring

lemma lintegral_sq_le_of_dyadic_tail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {η M α : ℝ}
    (hZnonneg : ∀ ω, 0 ≤ Z ω) (hZle : ∀ ω, Z ω ≤ M)
    (hηpos : 0 < η) (hMge : η ≤ M) (hα : 0 < α)
    (htail : ∀ t, η ≤ t →
      μ {ω | t < Z ω} ≤ ENNReal.ofReal (8 * Real.exp (-(α * t ^ 2))))
    (hlog : Real.log 2 < 8 * α * η ^ 2) :
    (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂μ) ≤
      ENNReal.ofReal ((1 + 128 / (Real.log 2 / 8) ^ 2) * η ^ 2) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (M / η)
  have hMN : M ≤ η * (2 : ℝ) ^ N := by
    have hMdiv : M / η < (N : ℝ) := hN
    have hNlt : (N : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast (Nat.lt_two_pow_self (n := N))
    have hMlt : M / η < (2 : ℝ) ^ N := lt_trans hMdiv hNlt
    have hMle := ((div_lt_iff₀ hηpos).mp hMlt).le
    simpa [mul_comm] using hMle
  let t : ℕ → ℝ := fun j => η * (2 : ℝ) ^ j
  let A : ℕ → Set Ω := fun j => {ω | t j < Z ω}
  let B : ℕ → Set Ω := fun j => toMeasurable μ (A j)
  have hBmeas : ∀ j, MeasurableSet (B j) := fun j => measurableSet_toMeasurable μ (A j)
  have hAsub : ∀ j, A j ⊆ B j := fun j => subset_toMeasurable μ (A j)
  have hBμ : ∀ j, μ (B j) = μ (A j) := fun j => measure_toMeasurable (A j)
  let Δ : ℕ → ℝ := fun j => (t (j + 1)) ^ 2 - (t j) ^ 2
  have hΔeq : ∀ j, Δ j = 3 * η ^ 2 * (4 : ℝ) ^ j := by
    intro j
    dsimp [Δ, t]
    have hpoweq : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
      calc
        ((2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (j * 2) := by rw [pow_mul]
        _ = (2 : ℝ) ^ (2 * j) := by congr 1; ring
        _ = ((2 : ℝ) ^ 2) ^ j := by rw [pow_mul]
        _ = (4 : ℝ) ^ j := by norm_num
    have hpow2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
    rw [hpow2, mul_pow, mul_pow, mul_pow, hpoweq]
    ring
  have hΔnonneg : ∀ j, 0 ≤ Δ j := by
    intro j
    rw [hΔeq j]
    positivity
  have hpoint : ∀ ω,
      ENNReal.ofReal (Z ω ^ 2) ≤
        ENNReal.ofReal (η ^ 2) +
          ∑ j ∈ Finset.range N, (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω := by
    intro ω
    by_cases hx0 : η ≤ Z ω
    · have hxJ : Z ω ≤ η * (2 : ℝ) ^ N := (hZle ω).trans hMN
      have hstep := dyadic_step_bound η (Z ω) N hηpos hx0 hxJ
      have hind : ∀ j ∈ Finset.range N,
          (if t j < Z ω then (1 : ℝ) else 0) ≤ (B j).indicator (fun _ => (1 : ℝ)) ω := by
        intro j _
        by_cases hlt : t j < Z ω
        · have hmem : ω ∈ A j := hlt
          have hmemB : ω ∈ B j := hAsub j hmem
          rw [if_pos hlt, Set.indicator_of_mem hmemB]
        · rw [if_neg hlt]
          by_cases hB : ω ∈ B j <;> simp [hB]
      have hsumle : (∑ j ∈ Finset.range N,
          Δ j * (if t j < Z ω then (1 : ℝ) else 0)) ≤
          ∑ j ∈ Finset.range N, Δ j * (B j).indicator (fun _ => (1 : ℝ)) ω := by
        exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hind j hj) (hΔnonneg j)
      have hreal : Z ω ^ 2 ≤ η ^ 2 +
          ∑ j ∈ Finset.range N, Δ j * (B j).indicator (fun _ => (1 : ℝ)) ω := by
        linarith
      have hnonneg_terms : ∀ j ∈ Finset.range N,
          0 ≤ Δ j * (B j).indicator (fun _ => (1 : ℝ)) ω := by
        intro j _
        by_cases hB : ω ∈ B j
        · rw [Set.indicator_of_mem hB]
          simpa using hΔnonneg j
        · rw [Set.indicator_of_notMem hB]
          simp
      calc
        ENNReal.ofReal (Z ω ^ 2)
            ≤ ENNReal.ofReal (η ^ 2 +
                ∑ j ∈ Finset.range N, Δ j * (B j).indicator (fun _ => (1 : ℝ)) ω) :=
              ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (η ^ 2) + ENNReal.ofReal
              (∑ j ∈ Finset.range N, Δ j * (B j).indicator (fun _ => (1 : ℝ)) ω) := by
              rw [ENNReal.ofReal_add (sq_nonneg η) (Finset.sum_nonneg hnonneg_terms)]
        _ = ENNReal.ofReal (η ^ 2) +
              ∑ j ∈ Finset.range N,
                (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω := by
              congr 1
              rw [ENNReal.ofReal_sum_of_nonneg hnonneg_terms]
              apply Finset.sum_congr rfl
              intro j hj
              by_cases hB : ω ∈ B j
              · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
                ring
              · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB]
                simp
    · have hlt : Z ω < η := lt_of_not_ge hx0
      have hsq : Z ω ^ 2 ≤ η ^ 2 := by
        have hznn := hZnonneg ω
        exact sq_le_sq' (by linarith) hlt.le
      have hnonneg_terms : 0 ≤ ∑ j ∈ Finset.range N,
          Δ j * (B j).indicator (fun _ => (1 : ℝ)) ω := by
        apply Finset.sum_nonneg
        intro j hj
        by_cases hB : ω ∈ B j
        · rw [Set.indicator_of_mem hB]
          simpa using hΔnonneg j
        · rw [Set.indicator_of_notMem hB]
          simp
      calc
        ENNReal.ofReal (Z ω ^ 2)
            ≤ ENNReal.ofReal (η ^ 2) := ENNReal.ofReal_le_ofReal hsq
        _ ≤ ENNReal.ofReal (η ^ 2) +
              ∑ j ∈ Finset.range N, (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω := by
              exact le_add_right le_rfl
  have hRHSmeas : Measurable (fun ω => ENNReal.ofReal (η ^ 2) +
      ∑ j ∈ Finset.range N, (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω) := by
    refine measurable_const.add ?_
    exact Finset.measurable_sum (Finset.range N) (fun j hj => measurable_const.indicator (hBmeas j))
  have hmono : (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂μ) ≤
      ∫⁻ ω, (ENNReal.ofReal (η ^ 2) +
        ∑ j ∈ Finset.range N, (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω) ∂μ :=
    lintegral_mono hpoint
  have hlin : (∫⁻ ω, (ENNReal.ofReal (η ^ 2) +
        ∑ j ∈ Finset.range N, (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω) ∂μ) =
      ENNReal.ofReal (η ^ 2) +
        ∑ j ∈ Finset.range N, ENNReal.ofReal (Δ j) * μ (B j) := by
    rw [lintegral_add_left measurable_const]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [lintegral_finset_sum]
    · congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [lintegral_indicator_const (hBmeas j)]
    · intro j hj
      exact measurable_const.indicator (hBmeas j)
  have htail_j : ∀ j ∈ Finset.range N,
      μ (B j) ≤ ENNReal.ofReal
        (8 * Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2))) := by
    intro j hj
    rw [hBμ j]
    apply htail (t j)
    dsimp [t]
    have hpowge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    simpa using mul_le_mul_of_nonneg_left hpowge hηpos.le
  have hsum_ENN : (∑ j ∈ Finset.range N, ENNReal.ofReal (Δ j) * μ (B j)) ≤
      ENNReal.ofReal (∑ j ∈ Finset.range N,
        Δ j * (8 * Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2)))) := by
    calc
      (∑ j ∈ Finset.range N, ENNReal.ofReal (Δ j) * μ (B j))
          ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (Δ j) *
              ENNReal.ofReal (8 * Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2))) := by
            exact Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_left (htail_j j hj) (by positivity)
      _ = ∑ j ∈ Finset.range N, ENNReal.ofReal
            (Δ j * (8 * Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2)))) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [ENNReal.ofReal_mul (hΔnonneg j)]
      _ = ENNReal.ofReal (∑ j ∈ Finset.range N,
            Δ j * (8 * Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2)))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            exact mul_nonneg (hΔnonneg j) (by positivity)
  have hsum_real := dyadic_tail_sum_bound η α N hηpos hα hlog
  have hsum_real' : (∑ j ∈ Finset.range N,
      Δ j * (8 * Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2)))) ≤
      (128 / (Real.log 2 / 8) ^ 2) * η ^ 2 := by
    simpa [Δ, t] using hsum_real
  have hcoef_nonneg : 0 ≤ 128 / (Real.log 2 / 8) ^ 2 := by positivity
  calc
    (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂μ)
        ≤ ∫⁻ ω, ENNReal.ofReal (η ^ 2) +
            ∑ j ∈ Finset.range N, (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω ∂μ :=
              hmono
    _ = ENNReal.ofReal (η ^ 2) +
            ∑ j ∈ Finset.range N, ENNReal.ofReal (Δ j) * μ (B j) := hlin
    _ ≤ ENNReal.ofReal (η ^ 2) + ENNReal.ofReal
          (∑ j ∈ Finset.range N,
            Δ j * (8 * Real.exp (-(α * (η * (2 : ℝ) ^ j) ^ 2)))) := by
            gcongr
    _ ≤ ENNReal.ofReal (η ^ 2) + ENNReal.ofReal
          ((128 / (Real.log 2 / 8) ^ 2) * η ^ 2) := by
            exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hsum_real')
    _ = ENNReal.ofReal ((1 + 128 / (Real.log 2 / 8) ^ 2) * η ^ 2) := by
            rw [← ENNReal.ofReal_add (sq_nonneg η) (by positivity)]
            congr 1
            ring

lemma lintegral_sq_le_of_dyadic_tail_noM {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {η M α : ℝ}
    (hZnonneg : ∀ ω, 0 ≤ Z ω) (hZle : ∀ ω, Z ω ≤ M)
    (hηpos : 0 < η) (hα : 0 < α)
    (htail : ∀ t, η ≤ t →
      μ {ω | t < Z ω} ≤ ENNReal.ofReal (8 * Real.exp (-(α * t ^ 2))))
    (hlog : Real.log 2 < 8 * α * η ^ 2) :
    (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂μ) ≤
      ENNReal.ofReal ((1 + 128 / (Real.log 2 / 8) ^ 2) * η ^ 2) := by
  by_cases hMge : η ≤ M
  · exact lintegral_sq_le_of_dyadic_tail hZnonneg hZle hηpos hMge hα htail hlog
  · have hMlt : M < η := lt_of_not_ge hMge
    have hZsq : ∀ ω, Z ω ^ 2 ≤ η ^ 2 := by
      intro ω
      have hznn : 0 ≤ Z ω := hZnonneg ω
      have hle : Z ω ≤ η := (hZle ω).trans hMlt.le
      exact sq_le_sq' (by linarith) hle
    have hcoef_nonneg : 0 ≤ 128 / (Real.log 2 / 8) ^ 2 := by positivity
    calc
      (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂μ)
          ≤ ∫⁻ _, ENNReal.ofReal (η ^ 2) ∂μ := by
              exact lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (hZsq ω))
      _ = ENNReal.ofReal (η ^ 2) := by simp
      _ ≤ ENNReal.ofReal ((1 + 128 / (Real.log 2 / 8) ^ 2) * η ^ 2) := by
              apply ENNReal.ofReal_le_ofReal
              nlinarith [sq_nonneg η]

lemma uniform_path_risk_bound {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    (C : FunctionClass PX) {fstar : L2 PX} (hfstar : fstar ∈ C.F)
    {ε c : ℝ} (hc8 : 8 ≤ c) {K Jcontrol Jfinal n m : ℕ}
    (G : TreeData C K) (hG : Algorithm1Tree C K c G)
    (hn : n = 2 * m) (hm : 2 ≤ m) (hnpos : 0 < n)
    (D : ContaminatedJointLaw n m (responseLaw Q.Q (fstar : α → ℝ)))
    (hε0 : 0 ≤ ε) (hε64 : ε ≤ 1 / 64) (hd : 0 < C.diam PX)
    (hJcontrol2 : 2 ≤ Jcontrol) (hJcontrol_final : Jcontrol ≤ Jfinal)
    (hJfinalK : Jfinal ≤ K)
    (hstopControl : stopCondition C σ c n Jcontrol)
    (hεsmallControl : ε ≤ paperB * (deltaAt C c Jcontrol) ^ 2 / (C.L + σ ^ 2)) :
    (∫⁻ p : (Fin n → α × ℝ) × (Fin n → α × ℝ),
        ENNReal.ofReal
          (‖algorithm2Path C σ ε c (by linarith : 0 < c) G hG n p.2 Jfinal - fstar‖ ^ 2)
        ∂D.law) ≤
      ENNReal.ofReal
        ((pathKappa C σ c) ^ 2 * (1 + 128 / (Real.log 2 / 8) ^ 2) *
          (etaAt C σ c Jcontrol) ^ 2) := by
  classical
  have hcpos : 0 < c := by linarith
  let path : (Fin n → α × ℝ) → ℕ → L2 PX := fun sample j =>
    algorithm2Path C σ ε c hcpos G hG n sample j
  let κ : ℝ := pathKappa C σ c
  let Z : (Fin n → α × ℝ) × (Fin n → α × ℝ) → ℝ := fun p =>
    ‖path p.2 Jfinal - fstar‖
  have hκpos : 0 < κ := pathKappa_pos C σ c hcpos
  have hηpos : 0 < etaAt C σ c Jcontrol := etaAt_pos C hcpos hd Jcontrol
  have hJcontrol1 : 1 ≤ Jcontrol := by omega
  have hJfinal1 : 1 ≤ Jfinal := by omega
  have hZnonneg : ∀ p, 0 ≤ Z p := fun p => norm_nonneg _
  have hZle : ∀ p, Z p ≤ C.diam PX := by
    intro p
    have hmem : path p.2 Jfinal ∈ C.F := by
      have hlev := algorithm2Path_mem_level C σ ε c hcpos G hG n p.2 hJfinal1 hJfinalK
      rcases hG with ⟨_, _, hlevels, _⟩
      exact hlevels Jfinal hJfinal1 hJfinalK _ hlev
    exact C.norm_le_diam hmem hfstar
  let η0 : ℝ := κ * etaAt C σ c Jcontrol
  have hη0pos : 0 < η0 := mul_pos hκpos hηpos
  let a : ℝ := ((n : ℝ) / (8 * κ ^ 2))
  have hκ2pos : 0 < κ ^ 2 := sq_pos_of_pos hκpos
  have hapos : 0 < a := by dsimp [a]; positivity
  haveI : IsProbabilityMeasure D.law := D.prob
  have htail : ∀ t, η0 ≤ t →
      D.law {p | t < Z p} ≤ ENNReal.ofReal (8 * Real.exp (-(a * t ^ 2))) := by
    intro t ht
    have hxge : etaAt C σ c Jcontrol ≤ t / κ := by
      rw [le_div_iff₀ hκpos]
      simpa [η0, mul_comm] using ht
    have htail0 := uniform_path_tail_bound Q C hfstar hc8 G hG hn hm hnpos D hε0 hε64 hd
      hJcontrol1 hJcontrol_final hJfinalK (fun _ => hstopControl) hεsmallControl hxge
    have hdiv : κ * (t / κ) = t := by field_simp [hκpos.ne']
    have hdivK : pathKappa C σ c * (t / κ) = t := by
      change κ * (t / κ) = t
      exact hdiv
    have hset : {p | t < Z p} =
        {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
          pathKappa C σ c * (t / κ) <
            ‖algorithm2Path C σ ε c (by linarith : 0 < c) G hG n p.2 Jfinal - fstar‖} := by
      ext p
      simp [Z, path, hdivK]
    calc
      D.law {p | t < Z p}
          = D.law {p : (Fin n → α × ℝ) × (Fin n → α × ℝ) |
              pathKappa C σ c * (t / κ) <
                ‖algorithm2Path C σ ε c (by linarith : 0 < c) G hG n p.2 Jfinal - fstar‖} := by
              rw [hset]
      _ ≤ ENNReal.ofReal (8 * Real.exp (-((n : ℝ) * (t / κ) ^ 2 / 8))) := htail0
      _ = ENNReal.ofReal (8 * Real.exp (-(a * t ^ 2))) := by
              congr 2
              dsimp [a]
              field_simp [hκpos.ne']
              try ring
  have hlog : Real.log 2 < 8 * a * η0 ^ 2 := by
    have hlog0 : Real.log 2 < (n : ℝ) * (etaAt C σ c Jcontrol) ^ 2 :=
      lt_of_le_of_lt (le_max_right _ _) hstopControl.2.2
    convert hlog0 using 1
    dsimp [a, η0]
    field_simp [hκpos.ne']
    try ring
  have hboundZ := lintegral_sq_le_of_dyadic_tail_noM (μ := D.law)
    hZnonneg hZle hη0pos hapos htail hlog
  have heta0sq : η0 ^ 2 = κ ^ 2 * (etaAt C σ c Jcontrol) ^ 2 := by
    dsimp [η0]
    ring
  calc
    (∫⁻ p : (Fin n → α × ℝ) × (Fin n → α × ℝ),
        ENNReal.ofReal
          (‖algorithm2Path C σ ε c (by linarith : 0 < c) G hG n p.2 Jfinal - fstar‖ ^ 2)
        ∂D.law)
        = ∫⁻ p, ENNReal.ofReal (Z p ^ 2) ∂D.law := by rfl
    _ ≤ ENNReal.ofReal ((1 + 128 / (Real.log 2 / 8) ^ 2) * η0 ^ 2) := hboundZ
    _ = ENNReal.ofReal
          ((pathKappa C σ c) ^ 2 * (1 + 128 / (Real.log 2 / 8) ^ 2) *
            (etaAt C σ c Jcontrol) ^ 2) := by
            rw [heta0sq]
            congr 1
            ring

noncomputable def epsIndex {PX : Measure α} (C : FunctionClass PX)
    (σ ε c : ℝ) (Jstar : ℕ) : ℕ :=
  max 1 (Nat.findGreatest
    (fun j => j ≤ Jstar ∧ ε ≤ (etaAt C σ c j) ^ 2) Jstar)

lemma epsIndex_pos {PX : Measure α} (C : FunctionClass PX) (σ ε c : ℝ) (Jstar : ℕ) :
    1 ≤ epsIndex C σ ε c Jstar := by
  unfold epsIndex
  exact le_max_left _ _

lemma epsIndex_le {PX : Measure α} (C : FunctionClass PX) (σ ε c : ℝ)
    {Jstar : ℕ} (hJstar : 1 ≤ Jstar) :
    epsIndex C σ ε c Jstar ≤ Jstar := by
  unfold epsIndex
  exact max_le hJstar (Nat.findGreatest_le Jstar)

lemma epsIndex_prop {PX : Measure α} (C : FunctionClass PX) (σ ε c : ℝ) {Jstar : ℕ}
    (h2 : 2 ≤ epsIndex C σ ε c Jstar) :
    ε ≤ (etaAt C σ c (epsIndex C σ ε c Jstar)) ^ 2 ∧
      epsIndex C σ ε c Jstar ≤ Jstar := by
  classical
  let P : ℕ → Prop := fun j => j ≤ Jstar ∧ ε ≤ (etaAt C σ c j) ^ 2
  let g : ℕ := Nat.findGreatest P Jstar
  let e : ℕ := max 1 g
  have h2e : 2 ≤ e := by simpa [epsIndex, e] using h2
  have hg2 : 2 ≤ g := by
    by_contra hnot
    have hgle : g ≤ 1 := by omega
    have hmax : e = 1 := max_eq_left hgle
    have : 2 ≤ 1 := by simpa [hmax] using h2e
    omega
  have hmax : max 1 g = g := max_eq_right (by omega)
  have heps : epsIndex C σ ε c Jstar = g := by
    unfold epsIndex
    change max 1 (Nat.findGreatest P Jstar) = g
    exact hmax
  have hspec := (Nat.findGreatest_eq_iff (P := P) (k := Jstar) (m := g)).mp rfl
  rw [heps]
  exact ⟨(hspec.2.1 (by omega)).2, hspec.1⟩

lemma epsIndex_eta_sq_le_four {PX : Measure α} (C : FunctionClass PX)
    (σ ε c : ℝ) {Jstar : ℕ} (hc : 0 < c) (hJstar : 1 ≤ Jstar) :
    (etaAt C σ c (epsIndex C σ ε c Jstar)) ^ 2 ≤
      4 * max ((etaAt C σ c Jstar) ^ 2) ε := by
  classical
  let P : ℕ → Prop := fun j => j ≤ Jstar ∧ ε ≤ (etaAt C σ c j) ^ 2
  let g : ℕ := Nat.findGreatest P Jstar
  let e : ℕ := max 1 g
  have he_le : e ≤ Jstar := max_le hJstar (Nat.findGreatest_le Jstar)
  have hfour_nonneg : (0 : ℝ) ≤ 4 * max ((etaAt C σ c Jstar) ^ 2) ε := by
    have h1 : 0 ≤ max ((etaAt C σ c Jstar) ^ 2) ε :=
      (sq_nonneg _).trans (le_max_left _ _)
    positivity
  by_cases hEq : e = Jstar
  · have heta : etaAt C σ c e = etaAt C σ c Jstar := by rw [hEq]
    have hsq : (etaAt C σ c e) ^ 2 ≤ max ((etaAt C σ c Jstar) ^ 2) ε := by
      rw [hEq]
      exact le_max_left _ _
    calc
      (etaAt C σ c (epsIndex C σ ε c Jstar)) ^ 2 = (etaAt C σ c e) ^ 2 := rfl
      _ ≤ max ((etaAt C σ c Jstar) ^ 2) ε := hsq
      _ ≤ 4 * max ((etaAt C σ c Jstar) ^ 2) ε := by nlinarith
  · have hlt : e < Jstar := lt_of_le_of_ne he_le hEq
    have hnotP : ¬ P (e + 1) := by
      intro hp
      have hle : e + 1 ≤ g := Nat.le_findGreatest hp.1 hp
      dsimp [e] at hle
      omega
    have hnotE : ¬ ε ≤ (etaAt C σ c (e + 1)) ^ 2 := fun hε => hnotP ⟨by omega, hε⟩
    have hltE : (etaAt C σ c (e + 1)) ^ 2 < ε := lt_of_not_ge hnotE
    have he1 : 1 ≤ e := by dsimp [e]; exact le_max_left _ _
    have hsucc := etaAt_succ_eq_half C σ c hc (j := e) he1
    have hsquare : (etaAt C σ c e) ^ 2 = 4 * (etaAt C σ c (e + 1)) ^ 2 := by
      rw [hsucc]
      ring
    calc
      (etaAt C σ c (epsIndex C σ ε c Jstar)) ^ 2 = (etaAt C σ c e) ^ 2 := rfl
      _ = 4 * (etaAt C σ c (e + 1)) ^ 2 := hsquare
      _ ≤ 4 * ε := by nlinarith
      _ ≤ 4 * max ((etaAt C σ c Jstar) ^ 2) ε := by
            exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

lemma etaAt_sq_le_paperA {PX : Measure α} (C : FunctionClass PX) {σ c : ℝ}
    (hc8 : 8 ≤ c) {j : ℕ} (hj2 : 2 ≤ j) :
    (etaAt C σ c j) ^ 2 ≤ paperA := by
  have hcpos : 0 < c := by linarith
  let S : ℝ := C.L + σ ^ 2
  have hSpos : 0 < S := by dsimp [S]; nlinarith [C.L_pos, sq_nonneg σ]
  have hSgeL : C.L ≤ S := by dsimp [S]; nlinarith [sq_nonneg σ]
  have hpapos : 0 < paperA := by norm_num [paperA]
  have hdeltaeq := deltaAt_eq_cover C c hj2
  have hpowge : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 2) := one_le_pow₀ (by norm_num)
  have hdenge : c ≤ (2 : ℝ) ^ (j - 2) * c := by nlinarith [hcpos]
  have hdlene : deltaAt C c j ≤ C.diam PX / c := by
    rw [hdeltaeq]
    exact div_le_div_of_nonneg_left C.diam_nonneg hcpos hdenge
  have hdlenonneg : 0 ≤ deltaAt C c j := deltaAt_nonneg C hcpos j
  have hdle_sq : (deltaAt C c j) ^ 2 ≤ (C.diam PX / c) ^ 2 := by
    simpa [sq] using mul_self_le_mul_self hdlenonneg hdlene
  have hratio_sq : (C.diam PX / c) ^ 2 ≤ C.L := by
    rw [div_pow]
    have hc2ge1 : (1 : ℝ) ≤ c ^ 2 := by nlinarith [hc8, sq_nonneg c]
    have hdivle : C.diam PX ^ 2 / c ^ 2 ≤ C.diam PX ^ 2 :=
      div_le_self (sq_nonneg (C.diam PX)) hc2ge1
    exact hdivle.trans C.diam_sq_le_L
  have hdeltasq_leL : (deltaAt C c j) ^ 2 ≤ C.L := hdle_sq.trans hratio_sq
  rw [etaAt_sq C σ hcpos j]
  have hstep1 : paperA / S * (deltaAt C c j) ^ 2 ≤ paperA / S * C.L :=
    mul_le_mul_of_nonneg_left hdeltasq_leL (div_nonneg hpapos.le hSpos.le)
  have hstep2 : paperA / S * C.L ≤ paperA := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hSpos]
    nlinarith [C.L_pos, sq_nonneg σ, hpapos]
  exact hstep1.trans hstep2

noncomputable def theorem311Constant {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) : ℝ :=
  max 1 (4 * (pathKappa C σ c) ^ 2 * (1 + 128 / (Real.log 2 / 8) ^ 2))

lemma one_le_theorem311Constant {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ) :
    1 ≤ theorem311Constant C σ c := by
  unfold theorem311Constant
  exact le_max_left _ _

lemma theorem311Constant_nonneg {PX : Measure α} (C : FunctionClass PX) (σ c : ℝ) :
    0 ≤ theorem311Constant C σ c :=
  (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_theorem311Constant C σ c)

lemma pathKappa_factor_le_theorem311Constant {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) :
    (pathKappa C σ c) ^ 2 * (1 + 128 / (Real.log 2 / 8) ^ 2) ≤
      theorem311Constant C σ c := by
  unfold theorem311Constant
  have hcoef : 0 ≤ 1 + 128 / (Real.log 2 / 8) ^ 2 := by positivity
  have hk2 : 0 ≤ (pathKappa C σ c) ^ 2 := sq_nonneg _
  have hprod : 0 ≤ (pathKappa C σ c) ^ 2 * (1 + 128 / (Real.log 2 / 8) ^ 2) :=
    mul_nonneg hk2 hcoef
  have hle : (pathKappa C σ c) ^ 2 * (1 + 128 / (Real.log 2 / 8) ^ 2) ≤
      4 * (pathKappa C σ c) ^ 2 * (1 + 128 / (Real.log 2 / 8) ^ 2) := by nlinarith
  exact hle.trans (le_max_right _ _)

lemma pathKappa_sq_le_theorem311Constant {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) :
    (pathKappa C σ c) ^ 2 ≤ theorem311Constant C σ c := by
  have hcoef0 : 0 ≤ 128 / (Real.log 2 / 8) ^ 2 := by positivity
  have hcoef : 1 ≤ 1 + 128 / (Real.log 2 / 8) ^ 2 := by linarith
  have hk2 : 0 ≤ (pathKappa C σ c) ^ 2 := sq_nonneg _
  calc
    (pathKappa C σ c) ^ 2 ≤ (pathKappa C σ c) ^ 2 * (1 + 128 / (Real.log 2 / 8) ^ 2) := by
      nlinarith
    _ ≤ theorem311Constant C σ c := pathKappa_factor_le_theorem311Constant C σ c

lemma theorem_3_11_even_posdiam {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    (C : FunctionClass PX) {fstar : L2 PX} (hfstar : fstar ∈ C.F)
    {ε c : ℝ} (hc8 : 8 ≤ c)
    (hε0 : 0 ≤ ε) (hε64 : ε ≤ 1 / 64) (hd : 0 < C.diam PX)
    {n m : ℕ} (hn : n = 2 * m)
    (D : ContaminatedJointLaw n m (responseLaw Q.Q (fstar : α → ℝ))) :
    ∃ G : TreeData C (stoppingIndex C σ c n (by linarith : 0 < c)),
      ∃ hG : Algorithm1Tree C (stoppingIndex C σ c n (by linarith : 0 < c)) c G,
        (∫⁻ p : (Fin n → α × ℝ) × (Fin n → α × ℝ),
            ENNReal.ofReal
              (‖algorithm2Path C σ ε c (by linarith : 0 < c) G hG n p.2
                  (stoppingIndex C σ c n (by linarith : 0 < c)) - fstar‖ ^ 2) ∂D.law) ≤
          ENNReal.ofReal
            (theorem311Constant C σ c *
              min (max ((etaAt C σ c (stoppingIndex C σ c n (by linarith : 0 < c))) ^ 2) ε)
                ((C.diam PX) ^ 2)) := by
  classical
  have hcpos : 0 < c := by linarith
  let Jstar : ℕ := stoppingIndex C σ c n hcpos
  let H : ℝ := max ((etaAt C σ c Jstar) ^ 2) ε
  have hHnonneg : 0 ≤ H := (sq_nonneg _).trans (le_max_left _ _)
  have hJstar1 : 1 ≤ Jstar := stoppingIndex_pos C σ c n hcpos
  have hfinite : TreeEntropyFinite C Jstar c :=
    stoppingIndex_treeEntropyFinite C σ c n hcpos hd
  obtain ⟨G, hG⟩ := exists_algorithm1_tree C Jstar c hfinite
  refine ⟨G, hG, ?_⟩
  haveI : IsProbabilityMeasure D.law := D.prob
  let path : (Fin n → α × ℝ) → ℕ → L2 PX := fun sample j =>
    algorithm2Path C σ ε c hcpos G hG n sample j
  let Efun : (Fin n → α × ℝ) × (Fin n → α × ℝ) → ℝ := fun p =>
    ‖path p.2 Jstar - fstar‖
  have hEfun_eq : Efun = fun p =>
      ‖algorithm2Path C σ ε c hcpos G hG n p.2 Jstar - fstar‖ := rfl
  have hJstarK : Jstar ≤ Jstar := le_rfl
  have hpathMem : ∀ p : (Fin n → α × ℝ) × (Fin n → α × ℝ),
      path p.2 Jstar ∈ C.F := by
    intro p
    have hlev := algorithm2Path_mem_level C σ ε c hcpos G hG n p.2 hJstar1 hJstarK
    rcases hG with ⟨_, _, hlevels, _⟩
    exact hlevels Jstar hJstar1 hJstarK _ hlev
  have hIntDiam : (∫⁻ p, ENNReal.ofReal (Efun p ^ 2) ∂D.law) ≤
      ENNReal.ofReal ((C.diam PX) ^ 2) := by
    have hpoint : ∀ p, ENNReal.ofReal (Efun p ^ 2) ≤ ENNReal.ofReal ((C.diam PX) ^ 2) := by
      intro p
      apply ENNReal.ofReal_le_ofReal
      have hdist : Efun p ≤ C.diam PX := C.norm_le_diam (hpathMem p) hfstar
      exact sq_le_sq' (by linarith [norm_nonneg (path p.2 Jstar - fstar)]) hdist
    calc
      (∫⁻ p, ENNReal.ofReal (Efun p ^ 2) ∂D.law)
          ≤ ∫⁻ _, ENNReal.ofReal ((C.diam PX) ^ 2) ∂D.law := lintegral_mono hpoint
      _ = ENNReal.ofReal ((C.diam PX) ^ 2) := by simp
  have hIntConst : (∫⁻ p, ENNReal.ofReal (Efun p ^ 2) ∂D.law) ≤
      ENNReal.ofReal (theorem311Constant C σ c * H) := by
    by_cases hJone : Jstar = 1
    · have hetaH : (etaAt C σ c Jstar) ^ 2 ≤ H := le_max_left _ _
      have hdiamlt : C.diam PX < pathKappa C σ c * etaAt C σ c Jstar := by
        simpa [Jstar, hJone] using diam_lt_pathKappa_mul_etaAt_one C σ c hcpos hd
      have hκetapos : 0 < pathKappa C σ c * etaAt C σ c Jstar := by
        exact mul_pos (pathKappa_pos C σ c hcpos) (etaAt_pos C hcpos hd Jstar)
      have hdiam_sq : (C.diam PX) ^ 2 ≤ (pathKappa C σ c * etaAt C σ c Jstar) ^ 2 := by
        exact sq_le_sq' (by linarith [C.diam_nonneg]) hdiamlt.le
      have hpoint : ∀ p, ENNReal.ofReal (Efun p ^ 2) ≤
          ENNReal.ofReal (theorem311Constant C σ c * H) := by
        intro p
        apply ENNReal.ofReal_le_ofReal
        have hdist : Efun p ≤ C.diam PX := C.norm_le_diam (hpathMem p) hfstar
        have hsqle : Efun p ^ 2 ≤ (C.diam PX) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (path p.2 Jstar - fstar)]) hdist
        have h1 : (C.diam PX) ^ 2 ≤ (pathKappa C σ c) ^ 2 * H := by
          calc
            (C.diam PX) ^ 2 ≤ (pathKappa C σ c * etaAt C σ c Jstar) ^ 2 := hdiam_sq
            _ = (pathKappa C σ c) ^ 2 * (etaAt C σ c Jstar) ^ 2 := by ring
            _ ≤ (pathKappa C σ c) ^ 2 * H :=
              mul_le_mul_of_nonneg_left hetaH (sq_nonneg _)
        have h2 : (pathKappa C σ c) ^ 2 * H ≤ theorem311Constant C σ c * H :=
          mul_le_mul_of_nonneg_right (pathKappa_sq_le_theorem311Constant C σ c) hHnonneg
        exact hsqle.trans (h1.trans h2)
      calc
        (∫⁻ p, ENNReal.ofReal (Efun p ^ 2) ∂D.law)
            ≤ ∫⁻ _, ENNReal.ofReal (theorem311Constant C σ c * H) ∂D.law :=
              lintegral_mono hpoint
        _ = ENNReal.ofReal (theorem311Constant C σ c * H) := by simp
    · have hJ2 : 2 ≤ Jstar := by omega
      have hm2 : 2 ≤ m := by
        by_contra hnot
        have hmle1 : m ≤ 1 := by omega
        have hnle2 : n ≤ 2 := by omega
        have hstop := stoppingIndex_stop C σ c n hcpos (by simpa [Jstar] using hJ2)
        have hlog0 : Real.log 2 < (n : ℝ) * (etaAt C σ c Jstar) ^ 2 := by
          have htmp := lt_of_le_of_lt (le_max_right _ _) hstop.2.2
          simpa [Jstar] using htmp
        have heta_le : (etaAt C σ c Jstar) ^ 2 ≤ paperA :=
          etaAt_sq_le_paperA C hc8 hJ2
        have hnleR : (n : ℝ) ≤ 2 := by exact_mod_cast hnle2
        have hnR0 : (0 : ℝ) ≤ n := by positivity
        have hprod_le : (n : ℝ) * (etaAt C σ c Jstar) ^ 2 ≤ 2 * paperA := by
          nlinarith [hnR0, hnleR, heta_le, sq_nonneg (etaAt C σ c Jstar)]
        have hpap : paperA = 1 / 100000 := rfl
        have hloggt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith
      have hnpos : 0 < n := by omega
      have hstopStar : stopCondition C σ c n Jstar :=
        stoppingIndex_stop C σ c n hcpos (by simpa [Jstar] using hJ2)
      let jε : ℕ := epsIndex C σ ε c Jstar
      have hjε1 : 1 ≤ jε := epsIndex_pos C σ ε c Jstar
      have hjεle : jε ≤ Jstar := epsIndex_le C σ ε c hJstar1
      have hjεsq4 := epsIndex_eta_sq_le_four C σ ε c hcpos hJstar1
      by_cases hjε_one : jε = 1
      · have hetaH : (etaAt C σ c Jstar) ^ 2 ≤ H := le_max_left _ _
        have hjεsqH : (etaAt C σ c 1) ^ 2 ≤ 4 * H := by
          have htmp := hjεsq4
          simpa [jε, hjε_one] using htmp
        have hdiamlt : C.diam PX < pathKappa C σ c * etaAt C σ c 1 :=
          diam_lt_pathKappa_mul_etaAt_one C σ c hcpos hd
        have hdiam_sq : (C.diam PX) ^ 2 ≤ (pathKappa C σ c * etaAt C σ c 1) ^ 2 := by
          exact sq_le_sq' (by linarith [C.diam_nonneg]) hdiamlt.le
        have hbound : (C.diam PX) ^ 2 ≤ theorem311Constant C σ c * H := by
          have h1 : (C.diam PX) ^ 2 ≤ (pathKappa C σ c) ^ 2 * (4 * H) := by
            calc
              (C.diam PX) ^ 2 ≤ (pathKappa C σ c * etaAt C σ c 1) ^ 2 := hdiam_sq
              _ = (pathKappa C σ c) ^ 2 * (etaAt C σ c 1) ^ 2 := by ring
              _ ≤ (pathKappa C σ c) ^ 2 * (4 * H) :=
                mul_le_mul_of_nonneg_left hjεsqH (sq_nonneg _)
          have hconst : 4 * (pathKappa C σ c) ^ 2 ≤ theorem311Constant C σ c := by
            unfold theorem311Constant
            have hcoef0 : 0 ≤ 128 / (Real.log 2 / 8) ^ 2 := by positivity
            have hcoef : 1 ≤ 1 + 128 / (Real.log 2 / 8) ^ 2 := by linarith
            have hk2 : 0 ≤ (pathKappa C σ c) ^ 2 := sq_nonneg _
            have hle : 4 * (pathKappa C σ c) ^ 2 ≤
                4 * (pathKappa C σ c) ^ 2 * (1 + 128 / (Real.log 2 / 8) ^ 2) := by
              nlinarith [mul_nonneg hk2 (sub_nonneg.mpr hcoef)]
            exact hle.trans (le_max_right _ _)
          have h2 : (pathKappa C σ c) ^ 2 * (4 * H) ≤ theorem311Constant C σ c * H := by
            calc
              (pathKappa C σ c) ^ 2 * (4 * H) = (4 * (pathKappa C σ c) ^ 2) * H := by ring
              _ ≤ theorem311Constant C σ c * H :=
                    mul_le_mul_of_nonneg_right hconst hHnonneg
          exact h1.trans h2
        exact hIntDiam.trans (ENNReal.ofReal_le_ofReal hbound)
      · have hjε2 : 2 ≤ jε := by omega
        have hstopJε : stopCondition C σ c n jε :=
          stopCondition_of_le C σ c hd hcpos hjε2 hjεle (by simpa [Jstar] using hstopStar)
        have hprop := epsIndex_prop C σ ε c (Jstar := Jstar) (by simpa [jε] using hjε2)
        have hεsmallJε : ε ≤ paperB * (deltaAt C c jε) ^ 2 / (C.L + σ ^ 2) := by
          have heq : paperB * (deltaAt C c jε) ^ 2 / (C.L + σ ^ 2) =
              (etaAt C σ c jε) ^ 2 := by
            rw [etaAt_sq C σ hcpos jε]
            unfold paperA paperB
            ring
          rw [heq]
          simpa [jε] using hprop.1
        have hrisk := uniform_path_risk_bound Q C hfstar hc8 G hG hn hm2 hnpos D hε0 hε64 hd
          hjε2 hjεle le_rfl hstopJε hεsmallJε
        have hconst_bound : (pathKappa C σ c) ^ 2 *
              (1 + 128 / (Real.log 2 / 8) ^ 2) * (etaAt C σ c jε) ^ 2 ≤
            theorem311Constant C σ c * H := by
          have hfac := pathKappa_factor_le_theorem311Constant C σ c
          have hfac_nonneg : 0 ≤ (pathKappa C σ c) ^ 2 *
              (1 + 128 / (Real.log 2 / 8) ^ 2) := by positivity
          have h1 : (pathKappa C σ c) ^ 2 *
                (1 + 128 / (Real.log 2 / 8) ^ 2) * (etaAt C σ c jε) ^ 2 ≤
              (pathKappa C σ c) ^ 2 * (1 + 128 / (Real.log 2 / 8) ^ 2) * (4 * H) :=
            mul_le_mul_of_nonneg_left (by simpa [jε, H] using hjεsq4) hfac_nonneg
          have h2 : (pathKappa C σ c) ^ 2 *
                (1 + 128 / (Real.log 2 / 8) ^ 2) * (4 * H) ≤
              theorem311Constant C σ c * H := by
            have h4C : 4 * ((pathKappa C σ c) ^ 2 *
                (1 + 128 / (Real.log 2 / 8) ^ 2)) ≤ theorem311Constant C σ c := by
              unfold theorem311Constant
              have heq : 4 * ((pathKappa C σ c) ^ 2 *
                  (1 + 128 / (Real.log 2 / 8) ^ 2)) =
                  4 * (pathKappa C σ c) ^ 2 * (1 + 128 / (Real.log 2 / 8) ^ 2) := by ring
              rw [heq]
              exact le_max_right _ _
            calc
              (pathKappa C σ c) ^ 2 * (1 + 128 / (Real.log 2 / 8) ^ 2) * (4 * H)
                  = (4 * ((pathKappa C σ c) ^ 2 *
                      (1 + 128 / (Real.log 2 / 8) ^ 2))) * H := by ring
              _ ≤ theorem311Constant C σ c * H :=
                    mul_le_mul_of_nonneg_right h4C hHnonneg
          exact h1.trans h2
        exact hrisk.trans (ENNReal.ofReal_le_ofReal hconst_bound)
  change (∫⁻ p, ENNReal.ofReal (Efun p ^ 2) ∂D.law) ≤
    ENNReal.ofReal (theorem311Constant C σ c * min H ((C.diam PX) ^ 2))
  by_cases hHle : H ≤ (C.diam PX) ^ 2
  · have hmin : min H ((C.diam PX) ^ 2) = H := min_eq_left hHle
    rw [show min (max ((etaAt C σ c Jstar) ^ 2) ε) ((C.diam PX) ^ 2) = H from hmin]
    exact hIntConst
  · have hdiamle : (C.diam PX) ^ 2 ≤ H := by linarith
    have hmin : min H ((C.diam PX) ^ 2) = (C.diam PX) ^ 2 := min_eq_right hdiamle
    rw [show min (max ((etaAt C σ c Jstar) ^ 2) ε) ((C.diam PX) ^ 2) = (C.diam PX) ^ 2 from hmin]
    refine hIntDiam.trans (ENNReal.ofReal_le_ofReal ?_)
    have hC1 : 1 ≤ theorem311Constant C σ c := one_le_theorem311Constant C σ c
    nlinarith [sq_nonneg (C.diam PX)]

lemma stopCondition_false_of_diam_zero {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) (n : ℕ) (hd0 : C.diam PX = 0) (j : ℕ) :
    ¬ stopCondition C σ c n j := by
  intro hstop
  have heta : etaAt C σ c j = 0 := by
    unfold etaAt deltaAt
    simp [hd0]
  have hineq := hstop.2.2
  rw [heta] at hineq
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmaxge : Real.log 2 ≤ max (4 * localEntropy C (localRadius C j) (2 * c)) (Real.log 2) :=
    le_max_right _ _
  simp at hineq
  nlinarith

lemma stoppingIndex_eq_one_of_diam_zero {PX : Measure α} (C : FunctionClass PX)
    (σ c : ℝ) (n : ℕ) (hc : 0 < c) (hd0 : C.diam PX = 0) :
    stoppingIndex C σ c n hc = 1 := by
  classical
  unfold stoppingIndex
  have hfg : Nat.findGreatest (fun j => stopCondition C σ c n j)
      (stoppingBound C σ c n hc) = 0 := by
    rw [Nat.findGreatest_eq_zero_iff]
    intro j hj _
    exact stopCondition_false_of_diam_zero C σ c n hd0 j
  simp [hfg]

theorem theorem_3_11 {PX : Measure α} {σ : ℝ} (Q : NoiseLaw PX σ)
    (C : FunctionClass PX) {fstar : L2 PX} (hfstar : fstar ∈ C.F)
    {ε c : ℝ} (hc8 : 8 ≤ c)
    (hε0 : 0 ≤ ε) (hε64 : ε ≤ 1 / 64)
    {n m : ℕ} (hn : n = 2 * m)
    (D : ContaminatedJointLaw n m (responseLaw Q.Q (fstar : α → ℝ))) :
    ∃ G : TreeData C (stoppingIndex C σ c n (by linarith : 0 < c)),
      ∃ hG : Algorithm1Tree C (stoppingIndex C σ c n (by linarith : 0 < c)) c G,
        (∫⁻ p : (Fin n → α × ℝ) × (Fin n → α × ℝ),
            ENNReal.ofReal
              (‖algorithm2Path C σ ε c (by linarith : 0 < c) G hG n p.2
                  (stoppingIndex C σ c n (by linarith : 0 < c)) - fstar‖ ^ 2) ∂D.law) ≤
          ENNReal.ofReal
            (theorem311Constant C σ c *
              min (max ((etaAt C σ c (stoppingIndex C σ c n (by linarith : 0 < c))) ^ 2) ε)
                ((C.diam PX) ^ 2)) := by
  classical
  have hcpos : 0 < c := by linarith
  by_cases hd : 0 < C.diam PX
  · exact theorem_3_11_even_posdiam Q C hfstar hc8 hε0 hε64 hd hn D
  · have hd0 : C.diam PX = 0 := le_antisymm (le_of_not_gt hd) C.diam_nonneg
    have hJ1 : stoppingIndex C σ c n (by linarith : 0 < c) = 1 := by
      simpa using stoppingIndex_eq_one_of_diam_zero C σ c n hcpos hd0
    rw [hJ1]
    have hfinite : TreeEntropyFinite C 1 c := by
      intro j hj2 hjJ
      omega
    obtain ⟨G, hG⟩ := exists_algorithm1_tree C 1 c hfinite
    refine ⟨G, hG, ?_⟩
    have hdist0 : ∀ p : (Fin n → α × ℝ) × (Fin n → α × ℝ),
        ‖algorithm2Path C σ ε c (by linarith : 0 < c) G hG n p.2 1 - fstar‖ = 0 := by
      intro p
      have hroot := algorithm2Path_root C σ ε c (by linarith : 0 < c) G hG n p.2
        (le_rfl : 1 ≤ 1)
      rw [hroot]
      have hle : ‖G.root - fstar‖ ≤ C.diam PX := C.norm_le_diam hG.1 hfstar
      have hle0 : ‖G.root - fstar‖ ≤ 0 := by simpa [hd0] using hle
      exact le_antisymm hle0 (norm_nonneg _)
    have hint0 : (∫⁻ p : (Fin n → α × ℝ) × (Fin n → α × ℝ),
        ENNReal.ofReal
          (‖algorithm2Path C σ ε c (by linarith : 0 < c) G hG n p.2 1 - fstar‖ ^ 2) ∂D.law) = 0 := by
      apply le_antisymm
      · calc
          (∫⁻ p : (Fin n → α × ℝ) × (Fin n → α × ℝ),
              ENNReal.ofReal
                (‖algorithm2Path C σ ε c (by linarith : 0 < c) G hG n p.2 1 - fstar‖ ^ 2) ∂D.law)
              ≤ ∫⁻ _, ENNReal.ofReal (0 : ℝ) ∂D.law := by
                  exact lintegral_mono (fun p => by simp [hdist0 p])
          _ = 0 := by simp
      · exact zero_le _
    have hHnonneg : 0 ≤ max ((etaAt C σ c 1) ^ 2) ε :=
      (sq_nonneg _).trans (le_max_left _ _)
    have hmin0 : min (max ((etaAt C σ c 1) ^ 2) ε) ((C.diam PX) ^ 2) = 0 := by
      rw [hd0]
      simpa using min_eq_right hHnonneg
    have hRHS0 : ENNReal.ofReal
        (theorem311Constant C σ c *
          min (max ((etaAt C σ c 1) ^ 2) ε) ((C.diam PX) ^ 2)) = 0 := by
      rw [hmin0]
      simp
    rw [hint0, hRHS0]

end RobustNonparamMinimax

#print axioms RobustNonparamMinimax.theorem_3_11
