import Mathlib

open MeasureTheory Filter Set Matrix BigOperators
open scoped ENNReal NNReal Topology Matrix

noncomputable section
namespace HK

abbrev Vec (p : ℕ) := Fin p → ℝ
abbrev Sample (n d : ℕ) := Fin n → Vec d
abbrev Mat (p : ℕ) := Matrix (Fin p) (Fin p) ℝ

def iid {d : ℕ} (n : ℕ) (μ : Measure (Vec d)) : Measure (Sample n d) :=
  Measure.pi (fun _ => μ)

instance {n d : ℕ} (μ : Measure (Vec d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iid n μ) := by unfold iid; infer_instance

def gram {α ι κ : Type*} [MeasurableSpace α] [Fintype κ]
    (μ : Measure α) (u : ι → κ → α → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∑ k, ∫ x, u i k x * u j k x ∂μ

def project {α ι κ : Type*} [Fintype ι]
    (a : ι → ℝ) (u : ι → κ → α → ℝ) (k : κ) (x : α) : ℝ :=
  ∑ i, a i * u i k x

def pair {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (μ : Measure α) (u v : κ → α → ℝ) :=
  ∑ k, ∫ x, u k x * v k x ∂μ

def quad {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (a : ι → ℝ) := a ⬝ᵥ (A *ᵥ a)

lemma project_memLp {α ι κ : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {u : ι → κ → α → ℝ}
    (hu : ∀ i k, MemLp (u i k) 2 μ) (a : ι → ℝ) (k : κ) :
    MemLp (project a u k) 2 μ := by
  exact memLp_finset_sum _ fun i _ => (hu i k).const_mul (a i)

lemma gram_quad {α ι κ : Type*} [MeasurableSpace α] [Fintype ι] [Fintype κ]
    {μ : Measure α} {u : ι → κ → α → ℝ}
    (hu : ∀ i k, MemLp (u i k) 2 μ) (a : ι → ℝ) :
    quad (gram μ u) a = pair μ (project a u) (project a u) := by
  classical
  simp only [quad, gram, pair, project, dotProduct, mulVec]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  have hi (i j : ι) (k : κ) :
      Integrable (fun x => (a i * u i k x) * (a j * u j k x)) μ :=
    ((hu i k).const_mul _).integrable_mul ((hu j k).const_mul _)
  have hsum (k : κ) : (∫ x, ∑ i : ι, ∑ j : ι, (a i * u i k x) * (a j * u j k x) ∂μ) =
      ∑ i : ι, ∑ j : ι, ∫ x, (a i * u i k x) * (a j * u j k x) ∂μ := by
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j k))]
    exact Finset.sum_congr rfl fun i _ => integral_finset_sum _ (fun j _ => hi i j k)
  conv_rhs =>
    arg 2
    ext k
    arg 2
    ext x
    rw [Finset.sum_comm]
  simp_rw [hsum]
  simp_rw [show ∀ (i j : ι) (k : κ) (x : α),
      a i * u i k x * (a j * u j k x) = (a i * a j) * (u i k x * u j k x) by
      intros; ring, integral_const_mul]
  conv_lhs =>
    arg 2
    ext i
    arg 2
    ext j
    rw [Finset.mul_sum]
  calc
    _ = ∑ i : ι, ∑ k : κ, ∑ j : ι, a i * ((∫ x, u i k x * u j k x ∂μ) * a j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

lemma pair_nonneg {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (μ : Measure α) (u : κ → α → ℝ) : 0 ≤ pair μ u u := by
  apply Finset.sum_nonneg
  intro k _
  apply integral_nonneg
  intro x
  exact mul_self_nonneg _

lemma gram_psd {α ι κ : Type*} [MeasurableSpace α] [Fintype ι] [Fintype κ]
    {μ : Measure α} {u : ι → κ → α → ℝ} (hu : ∀ i k, MemLp (u i k) 2 μ) :
    (gram μ u).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [gram, mul_comm]
  · intro a
    change 0 ≤ quad (gram μ u) a
    rw [gram_quad hu]
    exact pair_nonneg _ _

lemma quad_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (a : ι → ℝ) :
    quad (A + B) a = quad A a + quad B a := by
  simp [quad, Matrix.add_mulVec, dotProduct_add]

lemma quad_sub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (a : ι → ℝ) :
    quad (A - B) a = quad A a - quad B a := by
  simp [quad, Matrix.sub_mulVec, dotProduct_sub]

lemma quad_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ) (a : ι → ℝ) :
    quad (c • A) a = c * quad A a := by
  simp [quad, Matrix.smul_mulVec, dotProduct_smul]

lemma pair_comm {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (μ : Measure α) (u v : κ → α → ℝ) : pair μ u v = pair μ v u := by
  simp [pair, mul_comm]

/-- Weighted Cauchy–Schwarz, including the zero weights at the endpoints. -/
lemma weighted_cs {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {μ : Measure α} (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (u v : κ → α → ℝ) (hu : ∀ k, MemLp (u k) 2 μ) (hv : ∀ k, MemLp (v k) 2 μ) :
    (∑ k, w k * ∫ x, u k x * v k x ∂μ)^2 ≤
      (∑ k, w k * ∫ x, u k x * u k x ∂μ) *
      (∑ k, w k * ∫ x, v k x * v k x ∂μ) := by
  let A := ∑ k, w k * ∫ x, u k x * u k x ∂μ
  let B := ∑ k, w k * ∫ x, u k x * v k x ∂μ
  let C := ∑ k, w k * ∫ x, v k x * v k x ∂μ
  change B^2 ≤ A * C
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ =>
    mul_nonneg (hw k) (integral_nonneg fun x => mul_self_nonneg _)
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ =>
    mul_nonneg (hw k) (integral_nonneg fun x => mul_self_nonneg _)
  have hpoly (r : ℝ) : 0 ≤ A - 2*r*B + r^2*C := by
    have hh (k : κ) :
        0 ≤ (∫ x, u k x * u k x ∂μ) - 2*r*(∫ x, u k x * v k x ∂μ) +
          r^2*(∫ x, v k x * v k x ∂μ) := by
      have h1 : Integrable (fun x => u k x * u k x) μ := (hu k).integrable_mul (hu k)
      have h2 : Integrable (fun x => (2*r)*(u k x * v k x)) μ :=
        ((hu k).integrable_mul (hv k)).const_mul _
      have h3 : Integrable (fun x => r^2*(v k x * v k x)) μ :=
        ((hv k).integrable_mul (hv k)).const_mul _
      rw [← integral_const_mul, ← integral_sub h1 h2,
        ← integral_const_mul]
      have hh3 := integral_add (h1.sub h2) h3
      simp only [Pi.sub_apply] at hh3
      rw [← hh3]
      apply integral_nonneg
      intro x
      change 0 ≤ u k x * u k x - 2*r*(u k x*v k x) + r^2*(v k x*v k x)
      nlinarith [sq_nonneg (u k x - r*v k x)]
    dsimp [A, B, C]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun k _ => by
      have := mul_nonneg (hw k) (hh k)
      linarith
  by_cases h : C = 0
  · have h' := hpoly ((A+1) / (2*B))
    by_cases hB : B = 0
    · simp [hB, h]
    · have he : 2*((A+1)/(2*B))*B = A+1 := by field_simp
      rw [he, h, mul_zero, add_zero] at h'
      linarith
  · have hc : 0 < C := lt_of_le_of_ne hC (Ne.symm h)
    have h' := mul_nonneg (le_of_lt hc) (hpoly (B/C))
    have he : C * (A - 2*(B/C)*B + (B/C)^2*C) = A*C - B^2 := by
      field_simp; ring
    rw [he] at h'
    linarith

/-- Loewner order, expressed through quadratic forms for real symmetric matrices. -/
def Loewner {p : ℕ} (A B : Mat p) : Prop := (B - A).PosSemidef

lemma loewner_iff {p : ℕ} {A B : Mat p} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Loewner A B ↔ ∀ a, quad A a ≤ quad B a := by
  rw [Loewner, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h a
    have h' := h.2 a
    change 0 ≤ quad (B-A) a at h'
    rw [quad_sub] at h'
    linarith
  · intro h
    refine ⟨hB.sub hA, fun a => ?_⟩
    change 0 ≤ quad (B-A) a
    rw [quad_sub]
    exact sub_nonneg.mpr (h a)

/-- The final optimization over b = I⁻¹a in the proof of Theorem 3.13. -/
lemma matrix_cramer_rao {p n : ℕ} (hn : 0 < n) {I M : Mat p}
    (hI : I.PosSemidef) (hInv : IsUnit I) (hM : M.IsHermitian)
    (h : ∀ a b, (a ⬝ᵥ b)^2 ≤ quad M a * (n : ℝ) * quad I b) :
    Loewner ((n : ℝ)⁻¹ • I⁻¹) M := by
  have hp : I.PosDef := hI.posDef_iff_isUnit.mpr hInv
  have hIinv : I⁻¹.IsHermitian := hI.1.inv
  have hs : ((n : ℝ)⁻¹ • I⁻¹).IsHermitian := by
    have hh : I⁻¹ᵀ = I⁻¹ := by simpa [Matrix.IsHermitian] using hIinv
    simp [Matrix.IsHermitian, hh]
  rw [loewner_iff hs hM]
  intro a
  rw [quad_smul]
  by_cases ha : a = 0
  · simp [ha, quad]
  let b := I⁻¹ *ᵥ a
  have hb : I *ᵥ b = a := by
    dsimp [b]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv I ((Matrix.isUnit_iff_isUnit_det I).mp hInv),
      Matrix.one_mulVec]
  have hbn : b ≠ 0 := by
    intro hz
    rw [hz, Matrix.mulVec_zero] at hb
    exact ha hb.symm
  have hpos := hp.dotProduct_mulVec_pos hbn
  change 0 < quad I b at hpos
  have he : quad I b = quad I⁻¹ a := by
    simp only [quad, hb, dotProduct_comm]
    rfl
  have hi := h a b
  change (quad I⁻¹ a)^2 ≤ _ at hi
  rw [he] at hi hpos
  have hnn : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hnn).2
  apply le_of_mul_le_mul_right _ hpos
  simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using hi

/-- Both variance/sensitivity implications follow by the weighted decomposition. -/
lemma tradeoffs {p : ℕ} {l c : ℝ} (hl : 0 < l) (hl' : l < 1)
    {V S R Q J : Mat p}
    (hV : V.IsHermitian) (hS : S.IsHermitian) (hR : R.IsHermitian)
    (hQ : Q.IsHermitian) (hJ : J.IsHermitian)
    (he : l • V + (1-l) • S = J)
    (h : Loewner (c • J) (l • R + (1-l) • Q)) :
    (Loewner R (c • V) → Loewner (c • S) Q) ∧
      (Loewner Q (c • S) → Loewner (c • V) R) := by
  have hsm (r : ℝ) {A : Mat p} (hA : A.IsHermitian) : (r • A).IsHermitian :=
    by
      have hh : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA
      simp [Matrix.IsHermitian, hh]
  have h' := (loewner_iff (hsm _ hJ) ((hsm _ hR).add (hsm _ hQ))).mp h
  have hq (a : Vec p) : c * (l * quad V a + (1-l) * quad S a) ≤
      l * quad R a + (1-l) * quad Q a := by
    have hh := h' a
    rw [← he, quad_smul, quad_add, quad_add, quad_smul, quad_smul, quad_smul, quad_smul] at hh
    exact hh
  constructor
  · intro hv
    rw [loewner_iff (hsm _ hS) hQ]
    intro a
    have hv' := (loewner_iff hR (hsm _ hV)).mp hv a
    rw [quad_smul] at hv' ⊢
    have h1 := mul_le_mul_of_nonneg_left hv' hl.le
    have h2 := hq a
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hl')
    nlinarith
  · intro hs
    rw [loewner_iff (hsm _ hV) hR]
    intro a
    have hs' := (loewner_iff hQ (hsm _ hS)).mp hs a
    rw [quad_smul] at hs' ⊢
    have h1 := mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr hl'.le)
    have h2 := hq a
    apply le_of_mul_le_mul_left _ hl
    nlinarith

section Iid

variable {n d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]

lemma iid_memLp_eval {f : Vec d → ℝ} (hf : MemLp f 2 μ) (i : Fin n) :
    MemLp (fun x : Sample n d => f (x i)) 2 (iid n μ) :=
  hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i)

lemma iid_integral_eval {f : Vec d → ℝ} (hf : AEStronglyMeasurable f μ) (i : Fin n) :
    (∫ x : Sample n d, f (x i) ∂iid n μ) = ∫ y, f y ∂μ :=
  integral_comp_eval hf

lemma iid_integral_cross {f g : Vec d → ℝ} (_hf : MemLp f 2 μ) (_hg : MemLp g 2 μ)
    {i j : Fin n} (hij : i ≠ j) :
    (∫ x : Sample n d, f (x i) * g (x j) ∂iid n μ) =
      (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  classical
  let h : Fin n → Vec d → ℝ := fun k x =>
    (if k = i then f x else 1) * (if k = j then g x else 1)
  have hprod (x : Sample n d) : ∏ k, h k (x k) = f (x i) * g (x j) := by
    simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp_rw [← hprod, iid, integral_fintype_prod_eq_prod]
  have hh (k : Fin n) : (∫ x, h k x ∂μ) =
      (if k = i then ∫ x, f x ∂μ else 1) * (if k = j then ∫ x, g x ∂μ else 1) := by
    by_cases hi : k = i
    · subst k
      simp [h, hij]
    · by_cases hj : k = j
      · subst k
        simp [h, hi]
      · simp [h, hi, hj]
  simp_rw [hh, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- The source component of the product score has n times the single-sample energy. -/
lemma iid_centered_energy {f : Vec d → ℝ} (hf : MemLp f 2 μ)
    (hc : ∫ x, f x ∂μ = 0) :
    (∫ x : Sample n d, (∑ i, f (x i)) * (∑ i, f (x i)) ∂iid n μ) =
      (n : ℝ) * ∫ x, f x * f x ∂μ := by
  classical
  have hi (i j : Fin n) : Integrable (fun x : Sample n d => f (x i) * f (x j)) (iid n μ) :=
    (iid_memLp_eval hf i).integrable_mul (iid_memLp_eval hf j)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hi _ j)]
  have he (i j : Fin n) : (∫ x : Sample n d, f (x i) * f (x j) ∂iid n μ) =
      if i = j then ∫ x, f x * f x ∂μ else 0 := by
    by_cases hij : i = j
    · subst j
      simpa using iid_integral_eval (n := n) ((hf.integrable_mul hf).aestronglyMeasurable) i
    · rw [iid_integral_cross hf hf hij, hc, mul_zero, if_neg hij]
  simp_rw [he, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma iid_centered_mean {f : Vec d → ℝ} (hf : MemLp f 2 μ) (hc : ∫ x, f x ∂μ = 0) :
    (∫ x : Sample n d, ∑ i, f (x i) ∂iid n μ) = 0 := by
  rw [integral_finset_sum _ (fun i _ => (iid_memLp_eval hf i).integrable (by norm_num))]
  simp_rw [iid_integral_eval hf.aestronglyMeasurable, hc, Finset.sum_const_zero]

end Iid

open ProbabilityTheory
open scoped ProbabilityTheory

lemma measurable_iid {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (P : α → Measure (Vec d)) [∀ t, IsProbabilityMeasure (P t)] (hP : Measurable P) :
    Measurable (fun t => iid n (P t)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  simp_rw [iid, Measure.pi_pi]
  apply Finset.measurable_prod
  intro i _
  have hsi := hs i (mem_univ i)
  change MeasurableSet (s i) at hsi
  exact (Measure.measurable_coe hsi).comp hP

lemma iid_ac {d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
    (h : μ ≪ volume) (n : ℕ) : iid n μ ≪ volume := by
  induction n with
  | zero =>
    rw [iid, volume_pi, Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Vec d) 0
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm.map_eq
    have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure (Vec d))) 0).symm.map_eq
    rw [iid, volume_pi, ← h1, ← h2]
    have hp := h.prod ih
    exact hp.map e.symm.measurable

/-- The product kernel associated to a measurable probability curve. -/
def iidKernel {d : ℕ} (K : Kernel ℝ (Vec d)) [IsMarkovKernel K] (n : ℕ) :
    Kernel ℝ (Sample n d) where
  toFun t := iid n (K t)
  measurable' := measurable_iid K K.measurable

instance {d : ℕ} (K : Kernel ℝ (Vec d)) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (iidKernel K n) := ⟨fun t => by change IsProbabilityMeasure (iid n (K t)); infer_instance⟩

/-- Space-time measure on an interval; its disintegration is the probability curve. -/
def timeMeasure (s t : ℝ) : Measure ℝ := volume.restrict (Ioc s t)

instance (s t : ℝ) : IsFiniteMeasure (timeMeasure s t) := by unfold timeMeasure; infer_instance

def spacetime {E : Type*} [MeasurableSpace E] (K : Kernel ℝ E) (s t : ℝ) :
    Measure (ℝ × E) := (timeMeasure s t).compProd K

instance {E : Type*} [MeasurableSpace E] (K : Kernel ℝ E) [IsMarkovKernel K] (s t : ℝ) :
    IsFiniteMeasure (spacetime K s t) := by
  unfold spacetime timeMeasure
  infer_instance

end HK

namespace HK
open ProbabilityTheory
open scoped ProbabilityTheory

def grad {d : ℕ} (f : Vec d → ℝ) (j : Fin d) (x : Vec d) :=
  fderiv ℝ f x (Pi.single j 1)

def sampleGrad {n d : ℕ} (f : Sample n d → ℝ) (j : Fin n × Fin d) (x : Sample n d) :=
  fderiv ℝ f x (Pi.single j.1 (Pi.single j.2 1))

def jet {E ι : Type*} (e : ι → E) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) : Option ι → E → ℝ
  | none => f
  | some j => fun x => fderiv ℝ f x (e j)

def singleBasis {d : ℕ} (j : Fin d) : Vec d := Pi.single j 1
def sampleBasis {n d : ℕ} (j : Fin n × Fin d) : Sample n d :=
  Pi.single j.1 (Pi.single j.2 1)

def weakIdentity {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    (μ₀ μ₁ : Measure E) (γ : Measure (ℝ × E)) (W : Option ι → (ℝ × E) → ℝ)
    (F : Option ι → E → ℝ) : Prop :=
  (∫ x, F none x ∂μ₁) - (∫ x, F none x ∂μ₀) =
    ∑ k, ∫ z, F k z.2 * W k z ∂γ

/-- Transfer a pointwise a.e. spatial property to the space-time measure. -/
lemma spacetime_ae {E : Type*} [MeasurableSpace E] {K : Kernel ℝ E} [IsMarkovKernel K]
    {s t : ℝ} {P : E → Prop} (hm : MeasurableSet {x | P x})
    (h : ∀ u ∈ Ioc s t, ∀ᵐ x ∂K u, P x) : ∀ᵐ z ∂spacetime K s t, P z.2 := by
  apply (Measure.ae_compProd_iff (measurable_snd hm)).2
  rw [timeMeasure, ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall h

/-- Integrability on space-time from measurable sectional square moments and a common bound. -/
lemma spacetime_memLp {E : Type*} [MeasurableSpace E] {K : Kernel ℝ E}
    [IsMarkovKernel K] {s t : ℝ} {f : ℝ × E → ℝ} (hf : Measurable f)
    (h : ∀ᵐ u ∂timeMeasure s t, MemLp (fun x => f (u,x)) 2 (K u))
    (C : ℝ) (hC : ∀ᵐ u ∂timeMeasure s t, (∫ x, f (u,x)^2 ∂K u) ≤ C) :
    MemLp f 2 (spacetime K s t) := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  apply (Measure.integrable_compProd_iff ((hf.pow_const 2).aestronglyMeasurable)).2
  constructor
  · filter_upwards [h] with u hu
    exact (memLp_two_iff_integrable_sq (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).1 hu
  · apply Integrable.mono (integrable_const C)
    · exact (StronglyMeasurable.integral_kernel_prod_right' (κ := K) (hf.pow_const 2).norm.stronglyMeasurable).aestronglyMeasurable
    · filter_upwards [hC] with u hu
      have hh : (∫ x, ‖f (u,x)^2‖ ∂K u) = ∫ x, f (u,x)^2 ∂K u := by
        congr 1; funext x; exact Real.norm_of_nonneg (sq_nonneg _)
      rw [hh, Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
      exact hu.trans (le_abs_self _)

/-- Fubini for a bounded kernel, multiplied by integrable factors on the two spaces. -/
lemma fubini_weighted {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {h : Y → ℝ} {w : X → ℝ} (hh : Integrable h ν) (hw : Integrable w μ)
    (A : Y → X → ℝ) (hA : Measurable (Function.uncurry A))
    (C : ℝ) (hC : ∀ y x, ‖A y x‖ ≤ C) :
    (∫ y, h y * (∫ x, A y x * w x ∂μ) ∂ν) =
      ∫ x, (∫ y, h y * A y x ∂ν) * w x ∂μ := by
  have hi : Integrable (fun z : Y × X => h z.1 * A z.1 z.2 * w z.2) (ν.prod μ) := by
    apply Integrable.mono ((hh.mul_prod hw).const_mul C)
    · exact ((hh.aestronglyMeasurable.comp_fst.mul hA.aestronglyMeasurable).mul
        hw.aestronglyMeasurable.comp_snd)
    · apply Eventually.of_forall
      intro z
      simp only [norm_mul]
      calc
        ‖h z.1‖ * ‖A z.1 z.2‖ * ‖w z.2‖ ≤ ‖h z.1‖ * C * ‖w z.2‖ := by gcongr; exact hC _ _
        _ ≤ ‖C‖ * (‖h z.1‖ * ‖w z.2‖) := by
          rw [mul_comm _ C, mul_assoc]
          gcongr; exact le_abs_self C
  have hs := integral_integral_swap (f := fun y x => h y * A y x * w x) hi
  calc
    _ = ∫ y, ∫ x, h y * A y x * w x ∂μ ∂ν := by
      simp_rw [mul_assoc, integral_const_mul]
    _ = ∫ x, ∫ y, h y * A y x * w x ∂ν ∂μ := hs
    _ = _ := by simp_rw [integral_mul_const]

lemma weighted_kernel_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {h : Y → ℝ} (hh : Integrable h ν)
    (w : X → ℝ) (hw : Integrable w μ) (B : Y → X → ℝ)
      (hB : Measurable (Function.uncurry B)) (D : ℝ) (hD : ∀ y x, ‖B y x‖ ≤ D) :
      Integrable (fun y => h y * ∫ x, B y x * w x ∂μ) ν := by
  have hi : Integrable (fun z : Y × X => h z.1 * B z.1 z.2 * w z.2) (ν.prod μ) := by
    apply Integrable.mono ((hh.mul_prod hw).const_mul D)
    · exact (hh.aestronglyMeasurable.comp_fst.mul hB.aestronglyMeasurable).mul hw.aestronglyMeasurable.comp_snd
    · apply Eventually.of_forall
      intro z
      simp only [norm_mul]
      calc
        ‖h z.1‖ * ‖B z.1 z.2‖ * ‖w z.2‖ ≤ ‖h z.1‖ * D * ‖w z.2‖ := by gcongr; exact hD _ _
        _ ≤ ‖D‖ * (‖h z.1‖ * ‖w z.2‖) := by rw [mul_comm _ D, mul_assoc]; gcongr; exact le_abs_self D
  have := hi.integral_prod_left
  simpa only [mul_assoc, integral_const_mul] using this

/-- Closure of the integrated weak identity under convolution with bounded test kernels.
    The proof uses only linearity and Fubini. -/
lemma weakIdentity_integrate {E Y ι : Type*} [MeasurableSpace E] [MeasurableSpace Y] [Fintype ι]
    {μ₀ μ₁ : Measure E} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {γ : Measure (ℝ × E)} [IsFiniteMeasure γ] {ν : Measure Y} [SFinite ν]
    {W : Option ι → (ℝ × E) → ℝ} (hW : ∀ k, Integrable (W k) γ)
    {h : Y → ℝ} (hh : Integrable h ν)
    {A : Y → Option ι → E → ℝ}
    (hA : ∀ k, Measurable (fun z : Y × E => A z.1 k z.2))
    (C : Option ι → ℝ) (hC : ∀ k y x, ‖A y k x‖ ≤ C k)
    (hI : ∀ y, weakIdentity μ₀ μ₁ γ W (A y)) :
    weakIdentity μ₀ μ₁ γ W (fun k x => ∫ y, h y * A y k x ∂ν) := by
  unfold weakIdentity at *
  have hf (μ : Measure E) [IsFiniteMeasure μ] :
      (∫ y, h y * (∫ x, A y none x ∂μ) ∂ν) =
        ∫ x, (∫ y, h y * A y none x ∂ν) ∂μ := by
    simpa using fubini_weighted hh (integrable_const (1 : ℝ) : Integrable (fun _ : E => (1 : ℝ)) μ)
      (fun y x => A y none x) (hA none) (C none) (hC none)
  have hg (k : Option ι) :
      (∫ y, h y * (∫ z, A y k z.2 * W k z ∂γ) ∂ν) =
        ∫ z, (∫ y, h y * A y k z.2 ∂ν) * W k z ∂γ :=
    fubini_weighted hh (hW k) (fun y z => A y k z.2)
      ((hA k).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) (C k)
      (fun y z => hC k y z.2)
  have h₀ : Integrable (fun y => h y * ∫ x, A y none x ∂μ₀) ν := by
    simpa using weighted_kernel_integrable (μ := μ₀) hh (fun _ => 1) (integrable_const _) (fun y x => A y none x)
      (hA none) (C none) (hC none)
  have h₁ : Integrable (fun y => h y * ∫ x, A y none x ∂μ₁) ν := by
    simpa using weighted_kernel_integrable (μ := μ₁) hh (fun _ => 1) (integrable_const _) (fun y x => A y none x)
      (hA none) (C none) (hC none)
  have h₂ (k : Option ι) : Integrable (fun y => h y * ∫ z, A y k z.2 * W k z ∂γ) ν :=
    weighted_kernel_integrable hh (W k) (hW k) (fun y z => A y k z.2) ((hA k).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      (C k) (fun y z => hC k y z.2)
  rw [← hf μ₁, ← hf μ₀, ← integral_sub h₁ h₀]
  simp_rw [← hg, ← integral_finset_sum _ (fun k _ => h₂ k), ← Finset.mul_sum]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change h y * (∫ x, A y none x ∂μ₁) - h y * (∫ x, A y none x ∂μ₀) =
      h y * ∑ k, ∫ z, A y k z.2 * W k z ∂γ
    rw [← mul_sub, hI y]

end HK

namespace HK
open ProbabilityTheory Filter

/-- Dominated convergence for the integrated weak transport-source equation.
    This is the limit argument in both steps of Theorem 2.8. -/
lemma weakIdentity_limit {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    {μ₀ μ₁ : Measure E} {γ : Measure (ℝ × E)}
    {W : Option ι → (ℝ × E) → ℝ} (hW : ∀ k, Measurable (W k))
    {F : ℕ → Option ι → E → ℝ} {G : Option ι → E → ℝ}
    (hF : ∀ m k, Measurable (F m k))
    (B : Option ι → E → ℝ)
    (hB₀ : Integrable (B none) μ₀) (hB₁ : Integrable (B none) μ₁)
    (hBγ : ∀ k, Integrable (fun z => B k z.2 * ‖W k z‖) γ)
    (hbound₀ : ∀ m, ∀ᵐ x ∂μ₀, ‖F m none x‖ ≤ B none x)
    (hbound₁ : ∀ m, ∀ᵐ x ∂μ₁, ‖F m none x‖ ≤ B none x)
    (hboundγ : ∀ m k, ∀ᵐ z ∂γ, ‖F m k z.2‖ ≤ B k z.2)
    (hlim₀ : ∀ᵐ x ∂μ₀, Tendsto (fun m => F m none x) atTop (𝓝 (G none x)))
    (hlim₁ : ∀ᵐ x ∂μ₁, Tendsto (fun m => F m none x) atTop (𝓝 (G none x)))
    (hlimγ : ∀ k, ∀ᵐ z ∂γ, Tendsto (fun m => F m k z.2) atTop (𝓝 (G k z.2)))
    (hI : ∀ m, weakIdentity μ₀ μ₁ γ W (F m)) :
    weakIdentity μ₀ μ₁ γ W G := by
  have h₀ := tendsto_integral_of_dominated_convergence (B none)
      (fun m => (hF m none).aestronglyMeasurable) hB₀ hbound₀ hlim₀
  have h₁ := tendsto_integral_of_dominated_convergence (B none)
      (fun m => (hF m none).aestronglyMeasurable) hB₁ hbound₁ hlim₁
  have hγ (k : Option ι) : Tendsto (fun m => ∫ z, F m k z.2 * W k z ∂γ) atTop
      (𝓝 (∫ z, G k z.2 * W k z ∂γ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => B k z.2 * ‖W k z‖)
    · intro m
      exact ((hF m k).comp measurable_snd |>.mul (hW k)).aestronglyMeasurable
    · exact hBγ k
    · intro m
      filter_upwards [hboundγ m k] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    · filter_upwards [hlimγ k] with z hz
      exact hz.mul tendsto_const_nhds
  have hsum := tendsto_finset_sum Finset.univ (fun k _ => hγ k)
  have hd := h₁.sub h₀
  unfold weakIdentity at *
  have hEq : (fun m => (∫ x, F m none x ∂μ₁) - (∫ x, F m none x ∂μ₀)) =
      (fun m => ∑ k, ∫ z, F m k z.2 * W k z ∂γ) := funext hI
  rw [hEq] at hd
  exact tendsto_nhds_unique hd hsum

/-- A scalar weak transport-source solution as in (6). We use its integrated form,
    together with the equivalent time derivative statement for smooth tests. -/
def weakRhs {E ι : Type*} [MeasurableSpace E] [Fintype ι] (K : Kernel ℝ E)
    (W : Option ι → (ℝ × E) → ℝ) (F : Option ι → E → ℝ) (t : ℝ) :=
  ∑ k, ∫ x, F k x * W k (t,x) ∂K t

def WeakSolution {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [Fintype ι] (K : Kernel ℝ E)
    (W : Option ι → (ℝ × E) → ℝ) (e : ι → E) : Prop :=
  ∀ f : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f →
    AbsolutelyContinuousOnInterval (fun t => ∫ x, f x ∂K t) 0 1 ∧
    ∀ᵐ t ∂timeMeasure 0 1, HasDerivAt (fun t => ∫ x, f x ∂K t)
      (weakRhs K W (jet e f) t) t

/-- Fundamental theorem for absolutely continuous real functions.
    External: [Leo17], A First Course in Sobolev Spaces (2nd ed.),
    characterization of absolutely continuous functions by indefinite integrals. -/
axiom leoni_ac_ftc {f g : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : AbsolutelyContinuousOnInterval f s t)
    (hg : Integrable g (timeMeasure s t))
    (hd : ∀ᵐ u ∂timeMeasure s t, HasDerivAt f (g u) u) :
    f t - f s = ∫ u, g u ∂timeMeasure s t

lemma timeMeasure_mono {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) :
    timeMeasure s t ≤ timeMeasure 0 1 :=
  Measure.restrict_mono (show Ioc s t ⊆ Ioc 0 1 from fun _ hx =>
    ⟨lt_of_le_of_lt hs hx.1, hx.2.trans ht⟩) le_rfl

lemma spacetime_mono {E : Type*} [MeasurableSpace E] (K : Kernel ℝ E) [IsMarkovKernel K]
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) :
    spacetime K s t ≤ spacetime K 0 1 := by
  apply Measure.le_iff.mpr
  intro A hA
  simp only [spacetime, Measure.compProd_apply hA]
  exact lintegral_mono' (timeMeasure_mono hs ht) le_rfl

lemma weakRhs_integrable {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    {K : Kernel ℝ E} [IsMarkovKernel K] {W : Option ι → (ℝ × E) → ℝ}
    {F : Option ι → E → ℝ} {s t : ℝ}
    (h : ∀ k, Integrable (fun z => F k z.2 * W k z) (spacetime K s t)) :
    Integrable (weakRhs K W F) (timeMeasure s t) := by
  exact integrable_finset_sum _ (fun k _ => (h k).integral_compProd)

lemma weakRhs_integral {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    {K : Kernel ℝ E} [IsMarkovKernel K] {W : Option ι → (ℝ × E) → ℝ}
    {F : Option ι → E → ℝ} {s t : ℝ}
    (h : ∀ k, Integrable (fun z => F k z.2 * W k z) (spacetime K s t)) :
    (∫ u, weakRhs K W F u ∂timeMeasure s t) =
      ∑ k, ∫ z, F k z.2 * W k z ∂spacetime K s t := by
  unfold weakRhs
  have hi (k : Option ι) : Integrable (fun u => ∫ x, F k x * W k (u,x) ∂K u) (timeMeasure s t) :=
    (h k).integral_compProd
  rw [integral_finset_sum _ (fun k _ => hi k)]
  exact Finset.sum_congr rfl fun k _ => (Measure.integral_compProd (h k)).symm

end HK

namespace HK
open ProbabilityTheory

/-- The transport-source fields on the sample space, obtained by tensorization. -/
def liftField {n d : ℕ} (W : Option (Fin d) → (ℝ × Vec d) → ℝ) :
    Option (Fin n × Fin d) → (ℝ × Sample n d) → ℝ
  | none => fun z => ∑ i, W none (z.1,z.2 i)
  | some (i,j) => fun z => W (some j) (z.1,z.2 i)

lemma liftField_measurable {n d : ℕ} {W : Option (Fin d) → (ℝ × Vec d) → ℝ}
    (hW : ∀ k, Measurable (W k)) (k : Option (Fin n × Fin d)) :
    Measurable (liftField W k) := by
  cases k with
  | none =>
    exact Finset.measurable_sum _ fun i _ => (hW none).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  | some ij =>
    exact (hW (some ij.2)).comp
      (measurable_fst.prodMk ((measurable_pi_apply ij.1).comp measurable_snd))

lemma liftField_memLp {n d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
    {W : Option (Fin d) → (ℝ × Vec d) → ℝ} {t : ℝ}
    (hW : ∀ k, MemLp (fun x => W k (t,x)) 2 μ) (k : Option (Fin n × Fin d)) :
    MemLp (fun x : Sample n d => liftField W k (t,x)) 2 (iid n μ) := by
  cases k with
  | none => exact memLp_finset_sum _ fun i _ => iid_memLp_eval (hW none) i
  | some ij => exact iid_memLp_eval (hW (some ij.2)) ij.1

/-- Integrating a separable test with one factor replaced. -/
lemma integral_tensor_replace {n d : ℕ} {μ : Measure (Vec d)} [IsProbabilityMeasure μ]
    (f : Fin n → Vec d → ℝ) (g : Vec d → ℝ) (i : Fin n) :
    (∫ x : Sample n d, (∏ j ∈ Finset.univ.erase i, f j (x j)) * g (x i) ∂iid n μ) =
      (∏ j ∈ Finset.univ.erase i, ∫ x, f j x ∂μ) * (∫ x, g x ∂μ) := by
  classical
  let F (j : Fin n) (x : Vec d) := if j = i then g x else f j x
  have h (x : Sample n d) : (∏ j, F j (x j)) =
      (∏ j ∈ Finset.univ.erase i, f j (x j)) * g (x i) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · exact Finset.prod_congr rfl (fun j hj => by simp [F, (Finset.mem_erase.mp hj).1])
    · simp [F]
  simp_rw [← h, iid, integral_fintype_prod_eq_prod]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · exact Finset.prod_congr rfl fun j hj => by simp [F, (Finset.mem_erase.mp hj).1]
  · simp [F]

def tensorJet {n d : ℕ} (f : Fin n → Vec d → ℝ) :
    Option (Fin n × Fin d) → Sample n d → ℝ
  | none => fun x => ∏ i, f i (x i)
  | some (i,j) => fun x => (∏ r ∈ Finset.univ.erase i, f r (x r)) * grad (f i) j (x i)

/-- The jet of an elementary tensor really is its ordinary coordinate derivative. -/
lemma tensorJet_eq_jet {n d : ℕ} {f : Fin n → Vec d → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) :
    tensorJet f = jet sampleBasis (fun x : Sample n d => ∏ i, f i (x i)) := by
  classical
  funext k x
  cases k with
  | none => rfl
  | some ij =>
    let D (i : Fin n) : Sample n d →L[ℝ] ℝ :=
      (fderiv ℝ (f i) (x i)).comp (ContinuousLinearMap.proj i)
    have hd (i : Fin n) : HasFDerivAt (fun z : Sample n d => f i (z i)) (D i) x :=
      ((hf i (x i)).hasFDerivAt.comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Vec d) i).hasFDerivAt)
    have hh := HasFDerivAt.finset_prod (u := Finset.univ) (fun i _ => hd i)
    change (∏ r ∈ Finset.univ.erase ij.1, f r (x r)) * grad (f ij.1) ij.2 (x ij.1) =
      fderiv ℝ (fun z : Sample n d => ∏ i, f i (z i)) x (sampleBasis ij)
    rw [hh.fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single ij.1]
    · simp [sampleBasis, grad]
    · intro i _ hi
      simp [sampleBasis, Pi.single_eq_of_ne hi]
    · simp

lemma smoothJet_bound {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) (e : ι → E)
    (k : Option ι) : ∃ C : ℝ, ∀ x, ‖jet e f k x‖ ≤ C := by
  cases k with
  | none => exact hc.exists_bound_of_continuous hf.continuous
  | some j =>
    exact (hc.fderiv_apply ℝ (e j)).exists_bound_of_continuous
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)

lemma tensorJet_continuous {n d : ℕ} {f : Fin n → Vec d → ℝ}
    (hf : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i)) (k : Option (Fin n × Fin d)) :
    Continuous (tensorJet f k) := by
  cases k with
  | none =>
    exact continuous_finset_prod _ fun i _ => (hf i).continuous.comp (continuous_apply i)
  | some ij =>
    exact (continuous_finset_prod _ fun i _ => (hf i).continuous.comp (continuous_apply i)).mul
      (((hf ij.1).continuous_fderiv (by simp)).clm_apply continuous_const |>.comp
        (continuous_apply ij.1))

lemma tensorJet_bound {n d : ℕ} {f : Fin n → Vec d → ℝ}
    (hf : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i)) (hc : ∀ i, HasCompactSupport (f i))
    (k : Option (Fin n × Fin d)) : ∃ C : ℝ, ∀ x, ‖tensorJet f k x‖ ≤ C := by
  classical
  choose B hB using fun i k => smoothJet_bound (hf i) (hc i) singleBasis k
  have hBpos (i : Fin n) (k : Option (Fin d)) : 0 ≤ B i k := (norm_nonneg _).trans (hB i k 0)
  cases k with
  | none =>
    refine ⟨∏ i, B i none, fun x => ?_⟩
    rw [tensorJet, norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hB i none (x i))
  | some ij =>
    refine ⟨(∏ i ∈ Finset.univ.erase ij.1, B i none) * B ij.1 (some ij.2), fun x => ?_⟩
    rw [tensorJet, norm_mul, norm_prod]
    exact mul_le_mul (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hB i none (x i)))
      (hB ij.1 (some ij.2) (x ij.1)) (norm_nonneg _) (Finset.prod_nonneg fun i _ => hBpos i none)

lemma tensor_rhs {n d : ℕ} {K : Kernel ℝ (Vec d)} [IsMarkovKernel K]
    {W : Option (Fin d) → (ℝ × Vec d) → ℝ} {t : ℝ}
    (hW : ∀ k, MemLp (fun x => W k (t,x)) 2 (K t))
    (f : Fin n → Vec d → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i))
    (hc : ∀ i, HasCompactSupport (f i)) :
    weakRhs (iidKernel K n) (liftField W) (tensorJet f) t =
      ∑ i, (∏ r ∈ Finset.univ.erase i, ∫ x, f r x ∂K t) *
        weakRhs K W (jet singleBasis (f i)) t := by
  classical
  have h₀ (i : Fin n) : Integrable (fun x : Sample n d =>
      (∏ j, f j (x j)) * W none (t,x i)) (iid n (K t)) := by
    obtain ⟨C,hC⟩ := tensorJet_bound hf hc none
    exact ((iid_memLp_eval (hW none) i).integrable (by norm_num)).bdd_mul
      (tensorJet_continuous hf none).aestronglyMeasurable (Eventually.of_forall hC)
  unfold weakRhs
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [tensorJet, liftField, iidKernel, Kernel.coe_mk, jet]
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => h₀ i)]
  have hsource (i : Fin n) :
      (∫ x : Sample n d, (∏ j, f j (x j)) * W none (t,x i) ∂iid n (K t)) =
        (∏ j ∈ Finset.univ.erase i, ∫ x, f j x ∂K t) * ∫ x, f i x * W none (t,x) ∂K t := by
    rw [← integral_tensor_replace f (fun x => f i x * W none (t,x)) i]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (∏ j, f j (x j)) * W none (t,x i) = (∏ j ∈ Finset.univ.erase i, f j (x j)) * (f i (x i) * W none (t,x i))
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
  have hgrad (i : Fin n) (j : Fin d) :
      (∫ x : Sample n d, (∏ r ∈ Finset.univ.erase i, f r (x r)) * grad (f i) j (x i) *
          W (some j) (t,x i) ∂iid n (K t)) =
        (∏ r ∈ Finset.univ.erase i, ∫ x, f r x ∂K t) *
          ∫ x, grad (f i) j x * W (some j) (t,x) ∂K t := by
    simp_rw [mul_assoc]
    exact integral_tensor_replace f (fun x => grad (f i) j x * W (some j) (t,x)) i
  simp_rw [hsource, hgrad]
  simp only [Fintype.sum_option, grad, singleBasis, Finset.sum_add_distrib]

lemma ac_finset_prod {ι : Type*} [DecidableEq ι] {f : ι → ℝ → ℝ} {s t : ℝ}
    (S : Finset ι) (hf : ∀ i ∈ S, AbsolutelyContinuousOnInterval (f i) s t) :
    AbsolutelyContinuousOnInterval (fun u => ∏ i ∈ S, f i u) s t := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Tensorization of the weak equation on separable smooth compactly supported tests. -/
lemma tensor_weakIdentity {n d : ℕ} {K : Kernel ℝ (Vec d)} [IsMarkovKernel K]
    {W : Option (Fin d) → (ℝ × Vec d) → ℝ}
    (_hW : ∀ k, Measurable (W k))
    (hWs : ∀ᵐ t ∂timeMeasure 0 1, ∀ k, MemLp (fun x => W k (t,x)) 2 (K t))
    (hWγ : ∀ k, Integrable (liftField (n := n) W k) (spacetime (iidKernel K n) 0 1))
    (hWeak : WeakSolution K W singleBasis)
    (f : Fin n → Vec d → ℝ) (hf : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i))
    (hc : ∀ i, HasCompactSupport (f i))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    weakIdentity (iid n (K s)) (iid n (K t)) (spacetime (iidKernel K n) s t)
      (liftField W) (tensorJet f) := by
  classical
  let H (i : Fin n) (u : ℝ) := ∫ x, f i x ∂K u
  let F := tensorJet f
  have hF (u : ℝ) : (∫ x, F none x ∂iid n (K u)) = ∏ i, H i u :=
    integral_fintype_prod_eq_prod f
  have ha := ac_finset_prod Finset.univ (fun i _ => (hWeak (f i) (hf i) (hc i)).1)
  have ha' := ha.mono (show uIcc s t ⊆ uIcc 0 1 from by
    rw [uIcc_of_le hst, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hs ht)
  have hInt (k : Option (Fin n × Fin d)) :
      Integrable (fun z => F k z.2 * liftField W k z) (spacetime (iidKernel K n) s t) := by
    obtain ⟨C,hC⟩ := tensorJet_bound hf hc k
    exact ((hWγ k).mono_measure (spacetime_mono _ hs ht)).bdd_mul
      ((tensorJet_continuous hf k).measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hC z.2)
  have hd : ∀ᵐ u ∂timeMeasure s t,
      HasDerivAt (fun u => ∏ i, H i u) (weakRhs (iidKernel K n) (liftField W) F u) u := by
    have hev : ∀ᵐ u ∂timeMeasure s t, ∀ i, HasDerivAt (H i)
        (weakRhs K W (jet singleBasis (f i)) u) u :=
      ae_all_iff.2 fun i => ae_mono (timeMeasure_mono hs ht) (hWeak (f i) (hf i) (hc i)).2
    have hmem : ∀ᵐ u ∂timeMeasure s t, u ∈ Ioc s t := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hev, ae_mono (timeMeasure_mono hs ht) hWs] with u hu hWu
    have hh := HasDerivAt.fun_finset_prod (u := Finset.univ) (fun i _ => hu i)
    simp only [smul_eq_mul] at hh
    rw [tensor_rhs hWu f hf hc]
    exact hh
  have he := leoni_ac_ftc hst ha' (weakRhs_integrable hInt) hd
  rw [weakRhs_integral hInt] at he
  unfold weakIdentity
  rw [hF, hF]
  exact he

end HK

namespace HK
open ProbabilityTheory

/-- Rademacher's theorem for locally Lipschitz functions follows from its local version
    on a countable family of closed balls. -/
lemma locallyLipschitz_ae_diff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ f x := by
  have hball (m : ℕ) : ∀ᵐ x ∂(volume : Measure E), x ∈ Metric.ball 0 (m : ℝ) →
      DifferentiableAt ℝ f x := by
    obtain ⟨C,hC⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (s := Metric.closedBall 0 (m : ℝ)) (isCompact_closedBall _ _)
    filter_upwards [hC.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx hmem
    exact (hx (Metric.ball_subset_closedBall hmem)).differentiableAt
      (Metric.closedBall_mem_nhds_of_mem hmem)
  filter_upwards [ae_all_iff.2 hball] with x hx
  obtain ⟨m,hm⟩ := exists_nat_gt ‖x‖
  exact hx m (by simpa [Metric.mem_ball, dist_zero_right] using hm)

/-- Compactly supported locally Lipschitz functions and their partial derivatives are bounded. -/
lemma compact_jet_bound {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : LocallyLipschitz f)
    (hc : HasCompactSupport f) (e : ι → E) (k : Option ι) :
    ∃ C : ℝ, ∀ x, ‖jet e f k x‖ ≤ C := by
  cases k with
  | none => exact hc.exists_bound_of_continuous hf.continuous
  | some j =>
    obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : E)
    obtain ⟨L,hL⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (s := Metric.closedBall 0 (R+1)) (isCompact_closedBall _ _)
    refine ⟨(L : ℝ) * ‖e j‖, fun x => ?_⟩
    by_cases hx : x ∈ tsupport f
    · have hmem : x ∈ Metric.ball 0 (R+1) := by
        have hh := hR hx
        simp only [Metric.mem_closedBall, dist_zero_right] at hh
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      have hh := norm_fderiv_le_of_lipschitzOn ℝ (Metric.closedBall_mem_nhds_of_mem hmem) hL
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    · simp only [jet, fderiv_of_notMem_tsupport ℝ hx, ContinuousLinearMap.zero_apply, norm_zero]
      positivity

lemma measurable_jet {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) (e : ι → E) (k : Option ι) :
    Measurable (jet e f k) := by
  cases k with
  | none => exact hf.measurable
  | some j => exact measurable_fderiv_apply_const ℝ f (e j)

/-- A separable mollifier kernel. Its use permits tensorization to be proved on
    elementary products, followed by convolution on the full sample space. -/
def mollifierJet {n d : ℕ} (η : Vec d → Vec d → ℝ) (y : Sample n d) :=
  tensorJet (fun i : Fin n => η (y i))

/-- Shrinking smooth bump functions with a fixed ratio of outer to inner radius. -/
def mollifierBump (d m : ℕ) : ContDiffBump (0 : Vec d) where
  rIn := ((m : ℝ) + 1)⁻¹
  rOut := 2 * ((m : ℝ) + 1)⁻¹
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
    linarith

def mollifierFamily (d m : ℕ) (y x : Vec d) : ℝ :=
  (mollifierBump d m).normed volume (x-y)

lemma mollifierFamily_smooth (d m : ℕ) (y : Vec d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollifierFamily d m y) :=
  ((mollifierBump d m).contDiff_normed (n := ⊤) (μ := volume)).comp (contDiff_id.sub contDiff_const)

lemma mollifierFamily_compact (d m : ℕ) (y : Vec d) :
    HasCompactSupport (mollifierFamily d m y) :=
  (mollifierBump d m).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subRight y)

lemma mollifierFamily_jet (d m : ℕ) (k : Option (Fin d)) (y x : Vec d) :
    jet singleBasis (mollifierFamily d m y) k x =
      jet singleBasis ((mollifierBump d m).normed volume) k (x-y) := by
  cases k with
  | none => rfl
  | some j =>
    let η := (mollifierBump d m).normed volume
    have he : DifferentiableAt ℝ η (x-y) :=
      ((mollifierBump d m).contDiff_normed (n := 1)).differentiable (by norm_num) _
    have hh := he.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    change fderiv ℝ (mollifierFamily d m y) x (singleBasis j) =
      fderiv ℝ η (x-y) (singleBasis j)
    rw [show fderiv ℝ (mollifierFamily d m y) x = _ from hh.fderiv]
    simp

lemma mollifierFamily_continuous (d m : ℕ) (k : Option (Fin d)) :
    Continuous (fun z : Vec d × Vec d => jet singleBasis (mollifierFamily d m z.1) k z.2) := by
  simp_rw [mollifierFamily_jet]
  have hc : Continuous (jet singleBasis ((mollifierBump d m).normed volume) k) := by
    cases k with
    | none => exact (mollifierBump d m).continuous_normed
    | some j =>
      exact ((mollifierBump d m).contDiff_normed (n := 1)).continuous_fderiv (by norm_num)
        |>.clm_apply continuous_const
  exact hc.comp (continuous_snd.sub continuous_fst)

lemma mollifierFamily_bound (d m : ℕ) (k : Option (Fin d)) :
    ∃ C : ℝ, ∀ y x, ‖jet singleBasis (mollifierFamily d m y) k x‖ ≤ C := by
  obtain ⟨C,hC⟩ := smoothJet_bound ((mollifierBump d m).contDiff_normed (n := ⊤) (μ := volume))
    (mollifierBump d m).hasCompactSupport_normed singleBasis k
  exact ⟨C, fun y x => by rw [mollifierFamily_jet]; exact hC _⟩

lemma mollifierFamily_mass (d m : ℕ) (x : Vec d) :
    (∫ y, mollifierFamily d m y x) = 1 := by
  unfold mollifierFamily
  rw [integral_sub_left_eq_self]
  exact (mollifierBump d m).integral_normed

/-- Approximate identity at Lebesgue points, [Leo17, Theorem C.16(ii)].
    Here the standard kernel is the product of the normalized shrinking bumps,
    a fixed product shape under Euclidean dilation. -/
axiom leoni_approximate_identity {n d : ℕ} (g : Sample n d → ℝ) (hg : Measurable g)
    (hbound : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) :
    ∀ᵐ x ∂(volume : Measure (Sample n d)),
      Tendsto (fun m => ∫ y, g y * mollifierJet (mollifierFamily d m) y none x) atTop (𝓝 (g x))

/-- Weak differentiation commutes with convolution [Leo17, proof of Lemma 11.25].
    The actual convolution derivative in the spatial coordinate (i,j) is written by
    differentiating the corresponding factor of the product kernel. -/
axiom leoni_weak_deriv_convolution {n d : ℕ} (f : Sample n d → ℝ)
    (hf : LocallyLipschitz f) (hc : HasCompactSupport f) (m : ℕ)
    (j : Fin n × Fin d) (x : Sample n d) :
    (∫ y, f y * jet sampleBasis (fun z : Sample n d => ∏ i, mollifierFamily d m (y i) (z i)) (some j) x) =
      ∫ y, jet sampleBasis f (some j) y * mollifierJet (mollifierFamily d m) y none x

/-- Mollifier ingredients, with the elementary properties of the kernels proved
    using mathlib, and the two ordinary convolution theorems cited above. -/
theorem leoni_mollification (n d : ℕ) :
    ∃ η : ℕ → Vec d → Vec d → ℝ,
      (∀ m y, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η m y) ∧ HasCompactSupport (η m y)) ∧
      (∀ m k, Continuous (fun z : Vec d × Vec d => jet singleBasis (η m z.1) k z.2)) ∧
      (∀ m k, ∃ C : ℝ, ∀ y x, ‖jet singleBasis (η m y) k x‖ ≤ C) ∧
      (∀ m y x, 0 ≤ η m y x) ∧
      (∀ m x, (∫ y, η m y x) = 1) ∧
      (∀ g : Sample n d → ℝ, Measurable g → (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) →
        ∀ᵐ x ∂(volume : Measure (Sample n d)),
          Tendsto (fun m => ∫ y, g y * mollifierJet (η m) y none x) atTop (𝓝 (g x))) ∧
      (∀ f : Sample n d → ℝ, LocallyLipschitz f → HasCompactSupport f →
        ∀ m (j : Fin n × Fin d) x,
          (∫ y, f y * mollifierJet (η m) y (some j) x) =
            ∫ y, jet sampleBasis f (some j) y * mollifierJet (η m) y none x) := by
  refine ⟨mollifierFamily d, fun m y => ⟨mollifierFamily_smooth d m y,mollifierFamily_compact d m y⟩,
    mollifierFamily_continuous d, mollifierFamily_bound d, fun m y x => ?_,
    mollifierFamily_mass d, leoni_approximate_identity, ?_⟩
  · exact (mollifierBump d m).nonneg_normed (x-y)
  · intro f hf hc m j x
    simp_rw [mollifierJet, tensorJet_eq_jet (fun i =>
      (mollifierFamily_smooth d m _).differentiable (by norm_num))]
    exact leoni_weak_deriv_convolution f hf hc m j x

lemma mollifierJet_continuous {n d : ℕ} {η : Vec d → Vec d → ℝ}
    (hη : ∀ k, Continuous (fun z : Vec d × Vec d => jet singleBasis (η z.1) k z.2))
    (k : Option (Fin n × Fin d)) :
    Continuous (fun z : Sample n d × Sample n d => mollifierJet η z.1 k z.2) := by
  have hc (i : Fin n) (k : Option (Fin d)) :
      Continuous (fun z : Sample n d × Sample n d => jet singleBasis (η (z.1 i)) k (z.2 i)) :=
    by
      have h : Continuous (fun z : Sample n d × Sample n d => (z.1 i, z.2 i)) := by fun_prop
      exact (hη k).comp h
  cases k with
  | none =>
    change Continuous (fun z : Sample n d × Sample n d => ∏ i : Fin n, jet singleBasis (η (z.1 i)) none (z.2 i))
    exact continuous_finset_prod Finset.univ fun i _ => hc i none
  | some ij =>
    exact (continuous_finset_prod _ fun i _ => hc i none).mul (hc ij.1 (some ij.2))

lemma mollifierJet_bound {n d : ℕ} {η : Vec d → Vec d → ℝ}
    (hη : ∀ k, ∃ C : ℝ, ∀ y x, ‖jet singleBasis (η y) k x‖ ≤ C)
    (k : Option (Fin n × Fin d)) :
    ∃ C : ℝ, ∀ y x : Sample n d, ‖mollifierJet η y k x‖ ≤ C := by
  choose C hC using hη
  have hc (k : Option (Fin d)) : 0 ≤ C k := (norm_nonneg _).trans (hC k 0 0)
  cases k with
  | none =>
    refine ⟨(C none)^n, fun y x => ?_⟩
    simp only [mollifierJet, tensorJet, norm_prod]
    simpa using (Finset.prod_le_prod (fun i _ => norm_nonneg (η (y i) (x i)))
      (fun i _ => hC none (y i) (x i)) : (∏ i, ‖η (y i) (x i)‖) ≤ ∏ i : Fin n, C none)
  | some ij =>
    refine ⟨(∏ i ∈ Finset.univ.erase ij.1, C none) * C (some ij.2), fun y x => ?_⟩
    simp only [mollifierJet, tensorJet, norm_mul, norm_prod]
    exact mul_le_mul (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hC none (y i) (x i)))
      (hC (some ij.2) (y ij.1) (x ij.1)) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => hc none)

lemma mollifier_convolution_bound {n d : ℕ} {η : Vec d → Vec d → ℝ}
    (hn : ∀ y x, 0 ≤ η y x) (hm : ∀ x, (∫ y, η y x) = 1)
    (_hc : Continuous (fun z : Vec d × Vec d => η z.1 z.2))
    (g : Sample n d → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C)
    (x : Sample n d) :
    ‖∫ y, g y * mollifierJet η y none x‖ ≤ C := by
  let K (y : Sample n d) := mollifierJet η y none x
  have hK (y : Sample n d) : 0 ≤ K y := by
    change 0 ≤ ∏ i, η (y i) (x i)
    exact Finset.prod_nonneg fun i _ => hn _ _
  have hKi : ∫ y, K y = 1 := by
    change (∫ y : Sample n d, ∏ i, η (y i) (x i)) = 1
    calc
      _ = ∏ i : Fin n, ∫ y, η y (x i) := integral_fintype_prod_volume_eq_prod (fun i y => η y (x i))
      _ = 1 := by simp [hm]
  have hKint : Integrable K := by
    by_contra h
    rw [integral_undef h] at hKi
    norm_num at hKi
  have hI : Integrable (fun y => g y * K y) :=
    hKint.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hC)
  calc
    _ ≤ ∫ y, ‖g y * K y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * K y := by
      apply integral_mono hI.norm (hKint.const_mul _)
      intro y
      change ‖g y * K y‖ ≤ C * K y
      rw [norm_mul, Real.norm_of_nonneg (hK y)]
      exact mul_le_mul_of_nonneg_right (hC y) (hK y)
    _ = C := by rw [integral_const_mul, hKi, mul_one]

/-- Step 1 of Theorem 2.8 on the product probability path. -/
lemma compact_test_extension {n d : ℕ} {K : Kernel ℝ (Vec d)} [IsMarkovKernel K]
    {W : Option (Fin d) → (ℝ × Vec d) → ℝ}
    (hW : ∀ k, Measurable (W k))
    (hWs : ∀ᵐ t ∂timeMeasure 0 1, ∀ k, MemLp (fun x => W k (t,x)) 2 (K t))
    (hWγ : ∀ k, Integrable (liftField (n := n) W k) (spacetime (iidKernel K n) 0 1))
    (hAC : ∀ u ∈ Icc 0 1, K u ≪ volume)
    (hWeak : WeakSolution K W singleBasis)
    {f : Sample n d → ℝ} (hf : LocallyLipschitz f) (hc : HasCompactSupport f)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    weakIdentity (iid n (K s)) (iid n (K t)) (spacetime (iidKernel K n) s t)
      (liftField W) (jet sampleBasis f) := by
  obtain ⟨η,hη,hmcont,hmb,hmnonneg,hmmass,hmconv,hmdiff⟩ := leoni_mollification n d
  let F (m : ℕ) (k : Option (Fin n × Fin d)) (x : Sample n d) :=
    ∫ y, f y * mollifierJet (η m) y k x
  have hI (m : ℕ) : weakIdentity (iid n (K s)) (iid n (K t)) (spacetime (iidKernel K n) s t)
      (liftField W) (F m) := by
    have hγ (k : Option (Fin n × Fin d)) := (hWγ k).mono_measure (spacetime_mono _ hs ht)
    choose C hC using mollifierJet_bound (n := n) (hmb m)
    apply weakIdentity_integrate hγ (hf.continuous.integrable_of_hasCompactSupport hc)
      (fun k => (mollifierJet_continuous (hmcont m) k).measurable) C hC
    intro y
    exact tensor_weakIdentity hW hWs hWγ hWeak (fun i => η m (y i))
      (fun i => (hη m (y i)).1) (fun i => (hη m (y i)).2) hs hst ht
  have hForm (m : ℕ) (k : Option (Fin n × Fin d)) (x : Sample n d) :
      F m k x = ∫ y, jet sampleBasis f k y * mollifierJet (η m) y none x := by
    cases k with
    | none => rfl
    | some j => exact hmdiff f hf hc m j x
  have hFm (m : ℕ) (k : Option (Fin n × Fin d)) : Measurable (F m k) := by
    have hmeas : StronglyMeasurable (fun z : Sample n d × Sample n d =>
        f z.2 * mollifierJet (η m) z.2 k z.1) :=
      (hf.continuous.measurable.comp measurable_snd |>.mul
        ((mollifierJet_continuous (hmcont m) k).measurable.comp measurable_swap)).stronglyMeasurable
    exact hmeas.integral_prod_right'.measurable
  choose C hC using compact_jet_bound hf hc (sampleBasis (n := n) (d := d))
  have hb (m : ℕ) (k : Option (Fin n × Fin d)) (x : Sample n d) : ‖F m k x‖ ≤ C k := by
    rw [hForm]
    exact mollifier_convolution_bound (hmnonneg m) (hmmass m) (hmcont m none)
      (jet sampleBasis f k) (measurable_jet hf.continuous sampleBasis k) (C k) (hC k) x
  have hlim (k : Option (Fin n × Fin d)) :
      ∀ᵐ x ∂(volume : Measure (Sample n d)),
        Tendsto (fun m => F m k x) atTop (𝓝 (jet sampleBasis f k x)) := by
    simp_rw [hForm]
    exact hmconv _ (measurable_jet hf.continuous sampleBasis k) ⟨C k,hC k⟩
  have hlim_μ (u : ℝ) (hu : u ∈ Icc 0 1) (k : Option (Fin n × Fin d)) :
      ∀ᵐ x ∂iid n (K u), Tendsto (fun m => F m k x) atTop (𝓝 (jet sampleBasis f k x)) :=
    (iid_ac (hAC u hu) n).ae_le (hlim k)
  apply weakIdentity_limit (liftField_measurable hW) hFm (fun k _ => C k)
    (integrable_const _) (integrable_const _)
  · intro k
    exact ((hWγ k).mono_measure (spacetime_mono _ hs ht)).norm.const_mul _
  · intro m; exact Eventually.of_forall (hb m none)
  · intro m; exact Eventually.of_forall (hb m none)
  · intro m k; exact Eventually.of_forall fun z => hb m k z.2
  · exact hlim_μ s ⟨hs,hst.trans ht⟩ none
  · exact hlim_μ t ⟨hs.trans hst,ht⟩ none
  · intro k
    apply spacetime_ae (measurableSet_tendsto_fun (fun m => hFm m k)
      (measurable_jet hf.continuous sampleBasis k))
    intro u hu
    exact hlim_μ u ⟨hs.trans hu.1.le,hu.2.trans ht⟩ k
  · exact hI

end HK

namespace HK
open ProbabilityTheory

def radiusInv (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹

lemma radiusInv_pos (m : ℕ) : 0 < radiusInv m := by unfold radiusInv; positivity
lemma radiusInv_le_one (m : ℕ) : radiusInv m ≤ 1 := by
  unfold radiusInv
  apply inv_le_one_of_one_le₀
  linarith [Nat.cast_nonneg (α := ℝ) m]

def cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    (m : ℕ) (x : E) : ℝ :=
  (default : ContDiffBump (0 : E)) (radiusInv m • x)

lemma cutoff_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    (m : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutoff (E := E) m) :=
  (default : ContDiffBump (0 : E)).contDiff.comp (contDiff_id.const_smul _)

lemma cutoff_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    [FiniteDimensional ℝ E] (m : ℕ) : HasCompactSupport (cutoff (E := E) m) :=
  (default : ContDiffBump (0 : E)).hasCompactSupport.comp_smul (radiusInv_pos m).ne'

lemma cutoff_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    (m : ℕ) (x : E) : ‖cutoff m x‖ ≤ 1 :=
  (Real.norm_of_nonneg (default : ContDiffBump (0 : E)).nonneg).trans_le
    (default : ContDiffBump (0 : E)).le_one

lemma cutoff_deriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    [FiniteDimensional ℝ E] (v : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m x, ‖fderiv ℝ (cutoff m) x v‖ ≤ C := by
  let b : ContDiffBump (0 : E) := default
  obtain ⟨C,hC⟩ := (b.hasCompactSupport.fderiv_apply ℝ v).exists_bound_of_continuous
    (((b.contDiff (n := 1)).continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hpos := (norm_nonneg _).trans (hC (0 : E))
  refine ⟨C,hpos,fun m x => ?_⟩
  have hb : DifferentiableAt ℝ b (radiusInv m • x) := (b.contDiff (n := 1)).differentiable (by norm_num) _
  have hh := hb.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (radiusInv m))
  have hde : fderiv ℝ (cutoff m) x v = radiusInv m * fderiv ℝ b (radiusInv m • x) v := by
    rw [show fderiv ℝ (cutoff m) x = _ from hh.fderiv]
    simp
  rw [hde, norm_mul, Real.norm_of_nonneg (radiusInv_pos m).le]
  exact (mul_le_mul_of_nonneg_left (hC _) (radiusInv_pos m).le).trans
    (by simpa using mul_le_mul_of_nonneg_right (radiusInv_le_one m) hpos)

lemma cutoff_eventually_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    (x : E) : ∀ᶠ m : ℕ in atTop, cutoff m =ᶠ[𝓝 x] (fun _ => 1) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  apply eventually_atTop.2
  refine ⟨N, fun m hm => ?_⟩
  let b : ContDiffBump (0 : E) := default
  have hr : radiusInv m * ‖x‖ < 1 := by
    rw [radiusInv, inv_mul_eq_div, div_lt_one (by positivity)]
    have hh : (N : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmem : radiusInv m • x ∈ Metric.ball 0 b.rIn := by
    change dist (radiusInv m • x) 0 < 1
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (radiusInv_pos m).le]
    exact hr
  have he := b.eventuallyEq_one_of_mem_ball hmem
  have hl : Tendsto (fun y : E => radiusInv m • y) (𝓝 x) (𝓝 (radiusInv m • x)) :=
    (continuous_id.const_smul _).continuousAt
  exact hl.eventually he

/-- Step 2 of Theorem 2.8: use smooth expanding cutoffs, and dominated convergence.
    The finite sample probability curve is already handled by the tensorization
    and compactly supported version above. -/
lemma test_extension {n d : ℕ} {K : Kernel ℝ (Vec d)} [IsMarkovKernel K]
    {W : Option (Fin d) → (ℝ × Vec d) → ℝ}
    (hW : ∀ k, Measurable (W k))
    (hWs : ∀ᵐ t ∂timeMeasure 0 1, ∀ k, MemLp (fun x => W k (t,x)) 2 (K t))
    (hWγ : ∀ k, MemLp (liftField (n := n) W k) 2 (spacetime (iidKernel K n) 0 1))
    (hAC : ∀ u ∈ Icc 0 1, K u ≪ volume)
    (hWeak : WeakSolution K W singleBasis)
    {f : Sample n d → ℝ} (hf : LocallyLipschitz f)
    (hf₁ : ∀ u ∈ Icc 0 1, Integrable f (iid n (K u)))
    (hfγ : ∀ k, MemLp (fun z => jet sampleBasis f k z.2) 2 (spacetime (iidKernel K n) 0 1))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    weakIdentity (iid n (K s)) (iid n (K t)) (spacetime (iidKernel K n) s t)
      (liftField W) (jet sampleBasis f) := by
  let fR (m : ℕ) (x : Sample n d) := f x * cutoff m x
  have hLoc (m : ℕ) : LocallyLipschitz (fR m) := by
    have hχ : ContDiff ℝ 1 (cutoff (E := Sample n d) m) := (cutoff_smooth m).of_le (by norm_num)
    have hmul : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) := by fun_prop
    exact hmul.locallyLipschitz.comp (hf.prodMk hχ.locallyLipschitz)
  have hComp (m : ℕ) : HasCompactSupport (fR m) := (cutoff_compact m).mul_left
  have hR (m : ℕ) := compact_test_extension hW hWs (fun k => (hWγ k).integrable (by norm_num))
    hAC hWeak (hLoc m) (hComp m) hs hst ht
  choose C hCpos hC using fun j : Fin n × Fin d => cutoff_deriv_bound (sampleBasis j)
  let B (k : Option (Fin n × Fin d)) (x : Sample n d) :=
    match k with
    | none => ‖f x‖
    | some j => ‖jet sampleBasis f (some j) x‖ + C j * ‖f x‖
  have hB (k : Option (Fin n × Fin d)) : MemLp (fun z : ℝ × Sample n d => B k z.2) 2
      (spacetime (iidKernel K n) 0 1) := by
    cases k with
    | none => exact (hfγ none).norm
    | some j => exact (hfγ (some j)).norm.add ((hfγ none).norm.const_mul (C j))
  have hBound (m : ℕ) (k : Option (Fin n × Fin d)) (x : Sample n d)
      (hd : DifferentiableAt ℝ f x) : ‖jet sampleBasis (fR m) k x‖ ≤ B k x := by
    cases k with
    | none =>
      change ‖f x * cutoff m x‖ ≤ ‖f x‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (cutoff_bound m x)
    | some j =>
      have hχ : DifferentiableAt ℝ (cutoff m) x := (cutoff_smooth m).differentiable (by norm_num) x
      change ‖fderiv ℝ (fR m) x (sampleBasis j)‖ ≤ _
      have hprod := (hd.hasFDerivAt.mul hχ.hasFDerivAt).fderiv
      rw [show fderiv ℝ (fR m) x = _ from hprod]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, B, jet]
      calc
        _ ≤ ‖f x * fderiv ℝ (cutoff m) x (sampleBasis j)‖ +
            ‖cutoff m x * fderiv ℝ f x (sampleBasis j)‖ := norm_add_le _ _
        _ ≤ C j * ‖f x‖ + ‖fderiv ℝ f x (sampleBasis j)‖ := by
          rw [norm_mul, norm_mul, mul_comm (C j)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hC j m x) (norm_nonneg _))
            (mul_le_of_le_one_left (norm_nonneg _) (cutoff_bound m x))
        _ = _ := add_comm _ _
  have hLimit (k : Option (Fin n × Fin d)) (x : Sample n d) :
      Tendsto (fun m => jet sampleBasis (fR m) k x) atTop (𝓝 (jet sampleBasis f k x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventually_one x] with m hm
    have he : fR m =ᶠ[𝓝 x] f := by
      filter_upwards [hm] with y hy
      simp [fR, hy]
    cases k with
    | none => exact he.eq_of_nhds.symm
    | some j => exact congrArg (fun L : Sample n d →L[ℝ] ℝ => L (sampleBasis j)) he.fderiv_eq.symm
  have hdvol := locallyLipschitz_ae_diff hf
  have hdγ : ∀ᵐ z ∂spacetime (iidKernel K n) s t, DifferentiableAt ℝ f z.2 := by
    apply spacetime_ae (measurableSet_of_differentiableAt ℝ f)
    intro u hu
    exact (iid_ac (hAC u ⟨hs.trans hu.1.le,hu.2.trans ht⟩) n).ae_le hdvol
  apply weakIdentity_limit (liftField_measurable hW)
    (fun m k => measurable_jet (hLoc m).continuous sampleBasis k) B
    (hf₁ s ⟨hs,hst.trans ht⟩).norm (hf₁ t ⟨hs.trans hst,ht⟩).norm
  · intro k
    exact ((hB k).integrable_mul (hWγ k).norm).mono_measure (spacetime_mono _ hs ht)
  · intro m
    filter_upwards [(iid_ac (hAC s ⟨hs,hst.trans ht⟩) n).ae_le hdvol] with x hx
    exact hBound m none x hx
  · intro m
    filter_upwards [(iid_ac (hAC t ⟨hs.trans hst,ht⟩) n).ae_le hdvol] with x hx
    exact hBound m none x hx
  · intro m k
    filter_upwards [hdγ] with z hz using hBound m k z.2 hz
  · exact Eventually.of_forall (hLimit none)
  · exact Eventually.of_forall (hLimit none)
  · intro k; exact Eventually.of_forall fun z => hLimit k z.2
  · exact hR

end HK

namespace HK
open ProbabilityTheory

/-- A continuous function on the parameter line has a bounded range on [0,1]. -/
lemma bounded_on_unit_interval {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 1, f t ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨C, fun t ht => (le_abs_self (f t)).trans (hC t ht)⟩

/-- A continuous inequality holding almost everywhere along a line also holds at
    its left endpoint. This is the limit t ↓ 0 in the proof of Theorem 3.13. -/
lemma continuous_ae_le_at_zero {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ᵐ t ∂timeMeasure 0 1, f t ≤ g t) : f 0 ≤ g 0 := by
  by_contra hneg
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hbad : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, g t < f t :=
    (hg 0 h0).eventually_lt (hf 0 h0) (lt_of_not_ge hneg)
  rw [eventually_nhdsWithin_iff] at hbad
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hbad
  let e := min r 1
  have he : 0 < e := lt_min hr zero_lt_one
  have hmem (u : ℝ) (hu : u ∈ Ioo 0 e) : u ∈ Ioc 0 1 :=
    ⟨hu.1,hu.2.le.trans (min_le_right _ _)⟩
  have hbad' : ∀ u ∈ Ioo 0 e, ¬ f u ≤ g u := by
    intro u hu
    apply not_le.mpr
    apply hball
    · simpa [dist_zero_right, abs_of_pos hu.1] using hu.2.trans_le (min_le_left _ _)
    · exact ⟨hu.1.le,(hmem u hu).2⟩
  have hnull : volume (Ioo (0 : ℝ) e) = 0 := by
    have hh := (ae_restrict_iff' measurableSet_Ioc).1 h
    have H : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ Ioo 0 e := by
      filter_upwards [hh] with u hu hm
      exact hbad' u hm (hu (hmem u hm))
    exact (measure_eq_zero_iff_ae_notMem).2 H
  rw [Real.volume_Ioo] at hnull
  exact (ENNReal.ofReal_pos.mpr (by simpa using he)).ne' hnull

/-- An integrated transport-source identity with finite action yields the
    absolutely continuous expectation and its almost everywhere derivative.
    This is the conclusion of Theorem 2.8 on the product probability path. -/
lemma weak_identity_to_ac_rhs {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    {K : Kernel ℝ E} [IsMarkovKernel K] {W : Option ι → (ℝ × E) → ℝ}
    {F : Option ι → E → ℝ}
    (hi : ∀ k, Integrable (fun z => F k z.2 * W k z) (spacetime K 0 1))
    (hI : ∀ t ∈ Icc 0 1, weakIdentity (K 0) (K t) (spacetime K 0 t) W F) :
    AbsolutelyContinuousOnInterval (fun t => ∫ x, F none x ∂K t) 0 1 ∧
      ∀ᵐ t ∂timeMeasure 0 1, HasDerivAt (fun t => ∫ x, F none x ∂K t) (weakRhs K W F t) t := by
  let H (t : ℝ) := ∫ x, F none x ∂K t
  let g := weakRhs K W F
  have hg : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (weakRhs_integrable hi)
  have he (t : ℝ) (ht : t ∈ Icc 0 1) : H t = H 0 + ∫ u in (0 : ℝ)..t, g u := by
    have hh := hI t ht
    unfold weakIdentity at hh
    rw [← weakRhs_integral (fun k => (hi k).mono_measure (spacetime_mono K le_rfl ht.2))] at hh
    rw [intervalIntegral.integral_of_le ht.1]
    change H t - H 0 = ∫ u, g u ∂timeMeasure 0 t at hh
    change H t = H 0 + ∫ u, g u ∂timeMeasure 0 t
    linarith
  constructor
  · have hA := hg.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
    have hAc : AbsolutelyContinuousOnInterval (fun t => H 0 + ∫ u in (0 : ℝ)..t, g u) 0 1 :=
      (LipschitzWith.const (H 0)).lipschitzOnWith.absolutelyContinuousOnInterval.add hA
    rw [absolutelyContinuousOnInterval_iff] at hAc ⊢
    intro ε hε
    obtain ⟨δ,hδ,hδ'⟩ := hAc ε hε
    refine ⟨δ,hδ,fun E hE hlen => ?_⟩
    have hh := hδ' E hE hlen
    convert hh using 1
    apply Finset.sum_congr rfl
    intro i hi
    have hm := hE.1 i hi
    rw [uIcc_of_le zero_le_one] at hm
    change dist (H (E.2 i).1) (H (E.2 i).2) = _
    rw [he _ hm.1, he _ hm.2]
  · have hd := hg.ae_hasDerivAt_integral
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by rw [ae_iff]; simp
    rw [timeMeasure, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hd,hne] with t ht htn hmem
    have hI' : t ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1,lt_of_le_of_ne hmem.2 htn⟩
    have ht' := ht (by rw [uIcc_of_le zero_le_one]; exact ⟨hmem.1.le,hmem.2⟩)
      0 (by simp)
    have hh : H =ᶠ[𝓝 t] (fun t => H 0 + ∫ u in (0 : ℝ)..t, g u) := by
      filter_upwards [Ioo_mem_nhds hI'.1 hI'.2] with u hu
      exact he u ⟨hu.1.le,hu.2.le⟩
    exact (ht'.const_add (H 0)).congr_of_eventuallyEq hh

lemma weak_identity_to_affine_rhs {E ι : Type*} [MeasurableSpace E] [Fintype ι]
    {K : Kernel ℝ E} [IsMarkovKernel K] {W : Option ι → (ℝ × E) → ℝ}
    {F : Option ι → E → ℝ} {b c : ℝ}
    (hi : ∀ k, Integrable (fun z => F k z.2 * W k z) (spacetime K 0 1))
    (hI : ∀ t ∈ Icc 0 1, weakIdentity (K 0) (K t) (spacetime K 0 t) W F)
    (hAff : ∀ t ∈ Icc 0 1, (∫ x, F none x ∂K t) = b + t*c) :
    ∀ᵐ t ∂timeMeasure 0 1, weakRhs K W F t = c := by
  have hd := (weak_identity_to_ac_rhs hi hI).2
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := by rw [ae_iff]; simp
  rw [timeMeasure, ae_restrict_iff' measurableSet_Ioc] at hd ⊢
  filter_upwards [hd,hne] with t ht htn hmem
  have ht' := ht hmem
  have he : (fun t => ∫ x, F none x ∂K t) =ᶠ[𝓝 t] (fun t => b+t*c) := by
    filter_upwards [Ioo_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 htn)] with u hu
    exact hAff u ⟨hu.1.le,hu.2.le⟩
  exact (ht'.congr_of_eventuallyEq he.symm).unique
    (by simpa using ((hasDerivAt_id t).mul_const c).const_add b)

/-- Gram matrices of source features, score Jacobians, variance and sensitivity.
    Coordinates are the ordinary Euclidean coordinates, so the sums use the
    Euclidean inner products even though Lean's Pi topology uses the sup norm. -/
def sourceFeatures {p d : ℕ} (score : Vec d → Vec p) : Fin p → Unit → Vec d → ℝ :=
  fun i _ x => score x i

def transportFeatures {p d : ℕ} (score : Vec d → Vec p) : Fin p → Fin d → Vec d → ℝ :=
  fun i j => grad (fun x => score x i) j

def varianceFeatures {p n d : ℕ} (T : Sample n d → Vec p) (θ : Vec p) :
    Fin p → Unit → Sample n d → ℝ :=
  fun i _ x => T x i - θ i

def sensitivityFeatures {p n d : ℕ} (T : Sample n d → Vec p) :
    Fin p → (Fin n × Fin d) → Sample n d → ℝ :=
  fun i j => sampleGrad (fun x => T x i) j

def sourceMatrix {p d : ℕ} (P : Measure (Vec d)) (score : Vec d → Vec p) : Mat p :=
  gram P (sourceFeatures score)

def transportMatrix {p d : ℕ} (P : Measure (Vec d)) (score : Vec d → Vec p) : Mat p :=
  gram P (transportFeatures score)

def information {p d : ℕ} (l : ℝ) (P : Measure (Vec d)) (score : Vec d → Vec p) : Mat p :=
  l • sourceMatrix P score + (1-l) • transportMatrix P score

def variance {p n d : ℕ} (P : Measure (Vec d)) (T : Sample n d → Vec p) (θ : Vec p) : Mat p :=
  gram (iid n P) (varianceFeatures T θ)

def sensitivity {p n d : ℕ} (P : Measure (Vec d)) (T : Sample n d → Vec p) : Mat p :=
  gram (iid n P) (sensitivityFeatures T)

def Vbound {p d : ℕ} (l : ℝ) (P : Measure (Vec d)) (score : Vec d → Vec p) : Mat p :=
  (information l P score)⁻¹ * sourceMatrix P score * (information l P score)⁻¹

def Sbound {p d : ℕ} (l : ℝ) (P : Measure (Vec d)) (score : Vec d → Vec p) : Mat p :=
  (information l P score)⁻¹ * transportMatrix P score * (information l P score)⁻¹

def dirScore {p d : ℕ} (score : Vec d → Vec p) (b : Vec p) :
    Option (Fin d) → Vec d → ℝ
  | none => project b (sourceFeatures score) ()
  | some j => project b (transportFeatures score) j

def dirEstimator {p n d : ℕ} (T : Sample n d → Vec p) (θ a : Vec p) :
    Option (Fin n × Fin d) → Sample n d → ℝ
  | none => project a (varianceFeatures T θ) ()
  | some j => project a (sensitivityFeatures T) j

def weight {ι : Type*} (l : ℝ) : Option ι → ℝ
  | none => l
  | some _ => 1-l

def productScore {p n d : ℕ} (score : Vec d → Vec p) (b : Vec p) :
    Option (Fin n × Fin d) → Sample n d → ℝ
  | none => fun x => ∑ i, dirScore score b none (x i)
  | some (i,j) => fun x => dirScore score b (some j) (x i)

lemma dirScore_memLp {p d : ℕ} {P : Measure (Vec d)} {score : Vec d → Vec p}
    (hS : ∀ i k, MemLp (sourceFeatures score i k) 2 P)
    (hD : ∀ i k, MemLp (transportFeatures score i k) 2 P)
    (b : Vec p) (k : Option (Fin d)) : MemLp (dirScore score b k) 2 P := by
  cases k with
  | none => exact project_memLp hS b ()
  | some j => exact project_memLp hD b j

lemma dirEstimator_memLp {p n d : ℕ} {P : Measure (Vec d)} {T : Sample n d → Vec p}
    {θ : Vec p} (hV : ∀ i k, MemLp (varianceFeatures T θ i k) 2 (iid n P))
    (hS : ∀ i k, MemLp (sensitivityFeatures T i k) 2 (iid n P))
    (a : Vec p) (k : Option (Fin n × Fin d)) : MemLp (dirEstimator T θ a k) 2 (iid n P) := by
  cases k with
  | none => exact project_memLp hV a ()
  | some j => exact project_memLp hS a j

lemma productScore_memLp {p n d : ℕ} {P : Measure (Vec d)} [IsProbabilityMeasure P]
    {score : Vec d → Vec p} (hS : ∀ i k, MemLp (sourceFeatures score i k) 2 P)
    (hD : ∀ i k, MemLp (transportFeatures score i k) 2 P)
    (b : Vec p) (k : Option (Fin n × Fin d)) :
    MemLp (productScore score b k) 2 (iid n P) := by
  cases k with
  | none => exact memLp_finset_sum _ fun i _ => iid_memLp_eval (dirScore_memLp hS hD b none) i
  | some ij => exact iid_memLp_eval (dirScore_memLp hS hD b (some ij.2)) ij.1

lemma estimator_energy {p n d : ℕ} (l : ℝ) {P : Measure (Vec d)} {T : Sample n d → Vec p}
    {θ : Vec p} (hV : ∀ i k, MemLp (varianceFeatures T θ i k) 2 (iid n P))
    (hS : ∀ i k, MemLp (sensitivityFeatures T i k) 2 (iid n P)) (a : Vec p) :
    (∑ k, weight l k * ∫ x, dirEstimator T θ a k x * dirEstimator T θ a k x ∂iid n P) =
      quad (l • variance P T θ + (1-l) • sensitivity P T) a := by
  rw [quad_add, quad_smul, quad_smul, variance, sensitivity, gram_quad hV, gram_quad hS]
  simp [Fintype.sum_option, weight, dirEstimator, pair, Finset.mul_sum]

lemma score_energy {p n d : ℕ} (l : ℝ) {P : Measure (Vec d)} [IsProbabilityMeasure P]
    {score : Vec d → Vec p} (hS : ∀ i k, MemLp (sourceFeatures score i k) 2 P)
    (hD : ∀ i k, MemLp (transportFeatures score i k) 2 P) (b : Vec p)
    (hcenter : l = 0 ∨ (∫ x, dirScore score b none x ∂P) = 0) :
    (∑ k, weight l k * ∫ x, productScore (n := n) score b k x * productScore score b k x ∂iid n P) =
      (n : ℝ) * quad (information l P score) b := by
  rw [information, quad_add, quad_smul, quad_smul, sourceMatrix, transportMatrix, gram_quad hS, gram_quad hD]
  have he (i : Fin n) (j : Fin d) :
      (∫ x, productScore (n := n) score b (some (i,j)) x *
          productScore score b (some (i,j)) x ∂iid n P) =
        ∫ x, dirScore score b (some j) x * dirScore score b (some j) x ∂P :=
    iid_integral_eval ((dirScore_memLp hS hD b (some j)).integrable_mul
      (dirScore_memLp hS hD b (some j))).aestronglyMeasurable i
  have he₀ : l * (∫ x, productScore (n := n) score b none x * productScore score b none x ∂iid n P) =
      l * ((n : ℝ) * ∫ x, dirScore score b none x * dirScore score b none x ∂P) := by
    rcases hcenter with h | h
    · simp [h]
    · rw [show (∫ x, productScore (n := n) score b none x * productScore score b none x ∂iid n P) =
        (n : ℝ) * ∫ x, dirScore score b none x * dirScore score b none x ∂P from
        iid_centered_energy (dirScore_memLp hS hD b none) h]
  rw [Fintype.sum_option]
  simp only [weight, he₀, Fintype.sum_prod_type, he, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, pair, Fintype.sum_unique, dirScore]
  rw [← Finset.mul_sum]
  ring

end HK

namespace HK
open ProbabilityTheory

lemma continuous_quad {p : ℕ} (a : Vec p) : Continuous (fun A : Mat p => quad A a) := by
  unfold quad dotProduct mulVec
  fun_prop

lemma quad_smul_vec {p : ℕ} (A : Mat p) (a : Vec p) (c : ℝ) :
    quad A (c • a) = c^2 * quad A a := by
  rw [quad, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp [quad]
  ring

lemma score_component_energy {p d : ℕ} {P : Measure (Vec d)} {score : Vec d → Vec p}
    (hS : ∀ i k, MemLp (sourceFeatures score i k) 2 P)
    (hD : ∀ i k, MemLp (transportFeatures score i k) 2 P) (b : Vec p) :
    (∑ k, ∫ x, (dirScore score b k x)^2 ∂P) =
      quad (sourceMatrix P score + transportMatrix P score) b := by
  rw [quad_add, sourceMatrix, transportMatrix, gram_quad hS, gram_quad hD]
  simp [Fintype.sum_option, dirScore, pair, pow_two]

lemma component_le_energy {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (v : ι → α → ℝ) (k : ι) :
    (∫ x, v k x ^ 2 ∂μ) ≤ ∑ j, ∫ x, v j x ^ 2 ∂μ := by
  classical
  exact Finset.single_le_sum (f := fun j => ∫ x, v j x ^ 2 ∂μ)
    (fun i _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ k)

lemma uncentered_product_energy_le {p n d : ℕ} {P : Measure (Vec d)} [IsProbabilityMeasure P]
    {score : Vec d → Vec p} (hS : ∀ i k, MemLp (sourceFeatures score i k) 2 P)
    (hD : ∀ i k, MemLp (transportFeatures score i k) 2 P) (b : Vec p)
    (C : ℝ) (hC : 0 ≤ C) (hE : quad (sourceMatrix P score + transportMatrix P score) b ≤ C)
    (k : Option (Fin n × Fin d)) :
    (∫ x, (productScore (n := n) score b k x)^2 ∂iid n P) ≤ ((n : ℝ)^2 + 1)*C := by
  have hcomp (j : Option (Fin d)) : (∫ x, (dirScore score b j x)^2 ∂P) ≤ C :=
    (component_le_energy P (dirScore score b) j).trans ((score_component_energy hS hD b).le.trans hE)
  cases k with
  | none =>
    have hj := dirScore_memLp hS hD b none
    have hi₁ : Integrable (fun x => (productScore (n := n) score b none x)^2) (iid n P) :=
      (memLp_two_iff_integrable_sq (productScore_memLp (n := n) hS hD b none).aestronglyMeasurable).1
        (productScore_memLp hS hD b none)
    have hi₂ (i : Fin n) : Integrable (fun x : Sample n d => (dirScore score b none (x i))^2) (iid n P) :=
      (memLp_two_iff_integrable_sq (iid_memLp_eval hj i).aestronglyMeasurable).1 (iid_memLp_eval hj i)
    calc
      _ ≤ ∫ x : Sample n d, (n : ℝ) * ∑ i, (dirScore score b none (x i))^2 ∂iid n P := by
        apply integral_mono hi₁ ((integrable_finset_sum _ fun i _ => hi₂ i).const_mul _)
        intro x
        change (∑ i : Fin n, dirScore score b none (x i))^2 ≤
          (n : ℝ) * ∑ i, (dirScore score b none (x i))^2
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i : Fin n => dirScore score b none (x i))
      _ = (n : ℝ)^2 * ∫ x, dirScore score b none x ^ 2 ∂P := by
        rw [integral_const_mul, integral_finset_sum _ (fun i _ => hi₂ i)]
        simp_rw [iid_integral_eval ((memLp_two_iff_integrable_sq hj.aestronglyMeasurable).1 hj).aestronglyMeasurable,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (hcomp none) (sq_nonneg (n : ℝ))
        nlinarith
  | some ij =>
    have hj := dirScore_memLp hS hD b (some ij.2)
    change (∫ x : Sample n d, dirScore score b (some ij.2) (x ij.1)^2 ∂iid n P) ≤ _
    rw [iid_integral_eval ((memLp_two_iff_integrable_sq hj.aestronglyMeasurable).1 hj).aestronglyMeasurable]
    exact (hcomp _).trans (by nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) hC])

lemma liftField_congr {n d p : ℕ} {P : Measure (Vec d)} [IsProbabilityMeasure P]
    {W : Option (Fin d) → (ℝ × Vec d) → ℝ} {t l : ℝ}
    {score : Vec d → Vec p} {b : Vec p}
    (h : ∀ k, (fun x => W k (t,x)) =ᵐ[P] fun x => weight l k * dirScore score b k x)
    (k : Option (Fin n × Fin d)) :
    (fun x : Sample n d => liftField W k (t,x)) =ᵐ[iid n P]
      fun x => weight l k * productScore score b k x := by
  have he (i : Fin n) (k : Option (Fin d)) :
      (fun x : Sample n d => W k (t,x i)) =ᵐ[iid n P]
        fun x => weight l k * dirScore score b k (x i) :=
    (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae_eq_comp (h k)
  cases k with
  | none =>
    filter_upwards [ae_all_iff.2 (fun i => he i none)] with x hx
    change (∑ i, W none (t,x i)) = l * ∑ i, dirScore score b none (x i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hx i
  | some ij => exact he ij.1 (some ij.2)

lemma weighted_product_energy_le {n d p : ℕ} {P : Measure (Vec d)} [IsProbabilityMeasure P]
    {W : Option (Fin d) → (ℝ × Vec d) → ℝ} {t l : ℝ}
    {score : Vec d → Vec p} {b : Vec p}
    (hl : 0 ≤ l) (hl' : l ≤ 1)
    (h : ∀ k, (fun x => W k (t,x)) =ᵐ[P] fun x => weight l k * dirScore score b k x)
    (hS : ∀ i k, MemLp (sourceFeatures score i k) 2 P)
    (hD : ∀ i k, MemLp (transportFeatures score i k) 2 P)
    (C : ℝ) (hC : 0 ≤ C) (hE : quad (sourceMatrix P score + transportMatrix P score) b ≤ C)
    (k : Option (Fin n × Fin d)) :
    (∫ x, (liftField (n := n) W k (t,x))^2 ∂iid n P) ≤ ((n : ℝ)^2 + 1)*C := by
  have hprod := liftField_congr (n := n) h k
  rw [integral_congr_ae (hprod.mono fun x hx => congrArg (fun z : ℝ => z^2) hx)]
  have hi := productScore_memLp (n := n) hS hD b k
  have hi' := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).1 hi
  have hwt : 0 ≤ weight l k ∧ weight l k ≤ 1 := by
    cases k with
    | none => exact ⟨hl,hl'⟩
    | some j => exact ⟨sub_nonneg.mpr hl', by change 1-l ≤ 1; linarith⟩
  calc
    _ ≤ ∫ x, (productScore (n := n) score b k x)^2 ∂iid n P := by
      apply integral_mono ((memLp_two_iff_integrable_sq (hi.const_mul (weight l k)).aestronglyMeasurable).1
        (hi.const_mul (weight l k))) hi'
      intro x
      change (weight l k * productScore score b k x)^2 ≤ _
      rw [mul_pow]
      apply mul_le_of_le_one_left (sq_nonneg _)
      nlinarith [mul_nonneg hwt.1 (sub_nonneg.mpr hwt.2)]
    _ ≤ _ := uncentered_product_energy_le hS hD b C hC hE k

/-- Scalar projection of a vector estimator (or score). -/
def linearProjection {p : ℕ} (a : Vec p) : Vec p →L[ℝ] ℝ :=
  ∑ i : Fin p, a i • ContinuousLinearMap.proj i

lemma linearProjection_apply {p : ℕ} (a x : Vec p) :
    linearProjection a x = ∑ i, a i * x i := by
  simp [linearProjection, ContinuousLinearMap.sum_apply]

def scalarEstimator {p n d : ℕ} (T : Sample n d → Vec p) (a : Vec p) : Sample n d → ℝ :=
  fun x => linearProjection a (T x)

lemma scalarEstimator_lip {p n d : ℕ} {T : Sample n d → Vec p} (hT : LocallyLipschitz T) (a : Vec p) :
    LocallyLipschitz (scalarEstimator T a) :=
  (linearProjection a).lipschitz.locallyLipschitz.comp hT

lemma scalarEstimator_source {p n d : ℕ} (T : Sample n d → Vec p) (θ a : Vec p) (x : Sample n d) :
    scalarEstimator T a x = dirEstimator T θ a none x + linearProjection a θ := by
  simp [scalarEstimator, dirEstimator, project, varianceFeatures, linearProjection_apply, mul_sub,
    Finset.sum_sub_distrib]

lemma scalarEstimator_grad {p n d : ℕ} {T : Sample n d → Vec p} {x : Sample n d}
    (hT : DifferentiableAt ℝ T x) (a : Vec p) (j : Fin n × Fin d) :
    jet sampleBasis (scalarEstimator T a) (some j) x = dirEstimator T 0 a (some j) x := by
  have hde := ((linearProjection a).hasFDerivAt.comp x hT.hasFDerivAt).fderiv
  change fderiv ℝ (scalarEstimator T a) x (sampleBasis j) = _
  rw [show fderiv ℝ (scalarEstimator T a) x = _ from hde]
  simp only [ContinuousLinearMap.comp_apply, linearProjection_apply, dirEstimator, project,
    sensitivityFeatures, sampleGrad, sampleBasis]
  apply Finset.sum_congr rfl
  intro i _
  have hdi := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i).hasFDerivAt.comp x
    hT.hasFDerivAt).fderiv
  rw [show fderiv ℝ (fun x => T x i) x = _ from hdi]
  rfl

lemma scalarEstimator_memLp {p n d : ℕ} {P : Measure (Vec d)} [IsProbabilityMeasure P]
    {T : Sample n d → Vec p} {θ : Vec p} (hT : LocallyLipschitz T) (hAC : P ≪ volume)
    (hV : ∀ i k, MemLp (varianceFeatures T θ i k) 2 (iid n P))
    (hS : ∀ i k, MemLp (sensitivityFeatures T i k) 2 (iid n P))
    (a : Vec p) (k : Option (Fin n × Fin d)) :
    MemLp (jet sampleBasis (scalarEstimator T a) k) 2 (iid n P) := by
  cases k with
  | none =>
    exact MemLp.ae_eq (Eventually.of_forall fun x => (scalarEstimator_source T θ a x).symm)
      ((dirEstimator_memLp hV hS a none).add (memLp_const (linearProjection a θ)))
  | some j =>
    apply MemLp.ae_eq _ (dirEstimator_memLp hV hS a (some j))
    filter_upwards [(iid_ac hAC n).ae_le (locallyLipschitz_ae_diff hT)] with x hx
    exact (scalarEstimator_grad hx a j).symm

lemma scalarEstimator_energy_bound {p n d : ℕ} {P : Measure (Vec d)} [IsProbabilityMeasure P]
    {T : Sample n d → Vec p} {θ : Vec p} (hT : LocallyLipschitz T) (hAC : P ≪ volume)
    (hV : ∀ i k, MemLp (varianceFeatures T θ i k) 2 (iid n P))
    (hS : ∀ i k, MemLp (sensitivityFeatures T i k) 2 (iid n P))
    (a : Vec p) (k : Option (Fin n × Fin d)) :
    (∫ x, (jet sampleBasis (scalarEstimator T a) k x)^2 ∂iid n P) ≤
      2 * quad (variance P T θ + sensitivity P T) a + 2 * (linearProjection a θ)^2 := by
  have he (k : Option (Fin n × Fin d)) : (∫ x, (dirEstimator T θ a k x)^2 ∂iid n P) ≤
      quad (variance P T θ + sensitivity P T) a := by
    rw [quad_add, variance, sensitivity, gram_quad hV, gram_quad hS]
    have hh := component_le_energy (iid n P) (dirEstimator T θ a) k
    simpa [Fintype.sum_option, dirEstimator, pair, pow_two] using hh
  have hpos : 0 ≤ quad (variance P T θ + sensitivity P T) a :=
    (integral_nonneg fun x => sq_nonneg (dirEstimator T θ a none x)).trans (he none)
  cases k with
  | none =>
    have hi := dirEstimator_memLp hV hS a none
    have hi' := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).1 hi
    have hJ := scalarEstimator_memLp hT hAC hV hS a none
    calc
      _ ≤ ∫ x, 2*(dirEstimator T θ a none x)^2 + 2*(linearProjection a θ)^2 ∂iid n P := by
        apply integral_mono ((memLp_two_iff_integrable_sq hJ.aestronglyMeasurable).1 hJ)
          ((hi'.const_mul _).add (integrable_const _))
        intro x
        change (scalarEstimator T a x)^2 ≤ _
        rw [scalarEstimator_source T θ a x]
        change (dirEstimator T θ a none x + linearProjection a θ)^2 ≤
          2*(dirEstimator T θ a none x)^2 + 2*(linearProjection a θ)^2
        nlinarith [sq_nonneg (dirEstimator T θ a none x - linearProjection a θ)]
      _ = 2*(∫ x, (dirEstimator T θ a none x)^2 ∂iid n P) + 2*(linearProjection a θ)^2 := by
        rw [integral_add (hi'.const_mul _) (integrable_const _), integral_const_mul]
        simp
      _ ≤ _ := by linarith [he none]
  | some j =>
    have hh : (fun x => jet sampleBasis (scalarEstimator T a) (some j) x) =ᵐ[iid n P]
        fun x => dirEstimator T θ a (some j) x := by
      filter_upwards [(iid_ac hAC n).ae_le (locallyLipschitz_ae_diff hT)] with x hx
      exact scalarEstimator_grad hx a j
    rw [integral_congr_ae (hh.mono fun x hx => congrArg (fun z : ℝ => z^2) hx)]
    nlinarith [he (some j), sq_nonneg (linearProjection a θ)]

end HK

namespace HK
open ProbabilityTheory

abbrev Model (p d : ℕ) := Vec p → ProbabilityMeasure (Vec d)

def parameterLine {p : ℕ} (θ b : Vec p) (t : ℝ) := θ + t • b

/-- A weak-sense solution on a parameter segment, with the potential prescribed in
    Definition 3.1(iii). Fields are weighted by l and 1-l as in (6).
    Equality of the fields is modulo the indicated space-time null sets. -/
structure HKLine {p d : ℕ} (l : ℝ) (P : Model p d)
    (score : Vec p → Vec d → Vec p) (θ b : Vec p) where
  K : Kernel ℝ (Vec d)
  markov : IsMarkovKernel K
  W : Option (Fin d) → ℝ × Vec d → ℝ
  measure_eq : ∀ t ∈ Icc 0 1, K t = (P (parameterLine θ b t) : Measure (Vec d))
  measurable_field : ∀ k, Measurable (W k)
  weak : WeakSolution K W singleBasis
  score_eq : ∀ᵐ t ∂timeMeasure 0 1, ∀ k,
    (fun x => W k (t,x)) =ᵐ[K t] fun x => weight l k * dirScore (score (parameterLine θ b t)) b k x
  unique : ∀ (ψ : ℝ → Vec d → ℝ) (Z : Option (Fin d) → ℝ × Vec d → ℝ),
    (∀ k, Measurable (Z k)) →
    (∀ᵐ t ∂timeMeasure 0 1, LocallyLipschitz (ψ t) ∧ ∀ k,
      MemLp (fun x => weight l k * jet singleBasis (ψ t) k x) 2 (K t) ∧
      (fun x => Z k (t,x)) =ᵐ[K t] fun x => weight l k * jet singleBasis (ψ t) k x) →
    WeakSolution K Z singleBasis →
    ∀ᵐ t ∂timeMeasure 0 1, ∀ k, (fun x => W k (t,x)) =ᵐ[K t] fun x => Z k (t,x)

/-- Definition 3.1, using globally defined locally Lipschitz representatives of
    the score potentials on the support. The uniqueness clause in HKLine is
    equality in the weighted H¹ seminorm. -/
structure HKRegular {p d : ℕ} (l : ℝ) (Θ : Set (Vec p)) (P : Model p d)
    (score : Vec p → Vec d → Vec p) : Prop where
  absolutelyContinuous : ∀ θ ∈ Θ, (P θ : Measure (Vec d)) ≪ volume
  secondMoment : ∀ θ ∈ Θ, MemLp (id : Vec d → Vec d) 2 (P θ : Measure (Vec d))
  scoreLocal : ∀ θ ∈ Θ, ∀ i, LocallyLipschitz (fun x => score θ x i)
  activeL2 : ∀ θ ∈ Θ, ∀ i k,
    MemLp (fun x => weight l k * jet singleBasis (fun x => score θ x i) k x)
      2 (P θ : Measure (Vec d))
  localEnergy : ∀ θ b, (∀ t ∈ Icc 0 1, parameterLine θ b t ∈ Θ) →
    ∀ i, LocallyIntegrableOn
      (fun t => ∑ k, weight l k * ∫ x, (jet singleBasis (fun x => score (parameterLine θ b t) x i) k x)^2
        ∂(P (parameterLine θ b t) : Measure (Vec d))) (Icc 0 1)
  line : ∀ θ b, (∀ t ∈ Icc 0 1, parameterLine θ b t ∈ Θ) → Nonempty (HKLine l P score θ b)
  centerAtZeroWeight : l = 0 → ∀ θ ∈ Θ, ∀ i, (∫ x, score θ x i ∂(P θ : Measure (Vec d))) = 0

/-- The two continuous, finite score second-moment matrices of Theorem 3.13. -/
structure ScoreMoments {p d : ℕ} (Θ : Set (Vec p)) (P : Model p d)
    (score : Vec p → Vec d → Vec p) : Prop where
  sourceLp : ∀ θ ∈ Θ, ∀ i k, MemLp (sourceFeatures (score θ) i k) 2 (P θ : Measure (Vec d))
  transportLp : ∀ θ ∈ Θ, ∀ i k, MemLp (transportFeatures (score θ) i k) 2 (P θ : Measure (Vec d))
  sourceContinuous : ContinuousOn (fun θ => sourceMatrix (P θ) (score θ)) Θ
  transportContinuous : ContinuousOn (fun θ => transportMatrix (P θ) (score θ)) Θ

/-- Definition 3.12, the locally Lipschitz, unbiased estimator class T_n. -/
structure EstimatorClass {p n d : ℕ} (Θ : Set (Vec p)) (P : Model p d)
    (T : Sample n d → Vec p) : Prop where
  localLip : LocallyLipschitz T
  unbiased : ∀ θ ∈ Θ, ∀ i, (∫ x, T x i ∂iid n (P θ : Measure (Vec d))) = θ i
  varianceLp : ∀ θ ∈ Θ, ∀ i k, MemLp (varianceFeatures T θ i k) 2 (iid n (P θ : Measure (Vec d)))
  sensitivityLp : ∀ θ ∈ Θ, ∀ i k, MemLp (sensitivityFeatures T i k) 2 (iid n (P θ : Measure (Vec d)))
  varianceContinuous : ContinuousOn (fun θ => variance (P θ) T θ) Θ
  sensitivityContinuous : ContinuousOn (fun θ => sensitivity (P θ) T) Θ

lemma scalarEstimator_unbiased {p n d : ℕ} {Θ : Set (Vec p)} {P : Model p d}
    {T : Sample n d → Vec p} (hT : EstimatorClass Θ P T) {θ : Vec p} (hθ : θ ∈ Θ) (a : Vec p) :
    (∫ x, scalarEstimator T a x ∂iid n (P θ : Measure (Vec d))) = linearProjection a θ := by
  have hI (i : Fin p) : Integrable (fun x => T x i) (iid n (P θ : Measure (Vec d))) := by
    have hi := (hT.varianceLp θ hθ i ()).integrable (by norm_num)
    have hh := hi.add (integrable_const (θ i))
    convert hh using 1
    ext x; simp [varianceFeatures]
  simp only [scalarEstimator, linearProjection_apply]
  rw [integral_finset_sum _ (fun i _ => (hI i).const_mul _)]
  simp_rw [integral_const_mul, hT.unbiased θ hθ]

lemma parameterLine_continuous {p : ℕ} (θ b : Vec p) : Continuous (parameterLine θ b) := by
  unfold parameterLine
  fun_prop

lemma weighted_identity_centered {p n d : ℕ} {P : Measure (Vec d)} [IsProbabilityMeasure P]
    {score : Vec d → Vec p} {T : Sample n d → Vec p} {θ a b : Vec p} {l t : ℝ}
    {W : Option (Fin d) → ℝ × Vec d → ℝ}
    (hT : LocallyLipschitz T) (hAC : P ≪ volume)
    (hV : ∀ i k, MemLp (varianceFeatures T θ i k) 2 (iid n P))
    (hSen : ∀ i k, MemLp (sensitivityFeatures T i k) 2 (iid n P))
    (hS : ∀ i k, MemLp (sourceFeatures score i k) 2 P)
    (hD : ∀ i k, MemLp (transportFeatures score i k) 2 P)
    (hW : ∀ k, (fun x => W k (t,x)) =ᵐ[P] fun x => weight l k * dirScore score b k x)
    (hzero : (∫ x : Sample n d, liftField W none (t,x) ∂iid n P) = 0) :
    (∑ k, ∫ x, jet sampleBasis (scalarEstimator T a) k x * liftField W k (t,x) ∂iid n P) =
      ∑ k, weight l k * ∫ x, dirEstimator T θ a k x * productScore score b k x ∂iid n P := by
  have hWL (k : Option (Fin n × Fin d)) :
      MemLp (fun x => liftField W k (t,x)) 2 (iid n P) :=
    MemLp.ae_eq (liftField_congr hW k).symm ((productScore_memLp hS hD b k).const_mul _)
  apply Finset.sum_congr rfl
  intro k _
  have hcenter :
      (∫ x, jet sampleBasis (scalarEstimator T a) k x * liftField W k (t,x) ∂iid n P) =
      ∫ x, dirEstimator T θ a k x * liftField W k (t,x) ∂iid n P := by
    cases k with
    | none =>
      have he (x : Sample n d) : jet sampleBasis (scalarEstimator T a) none x *
          liftField W none (t,x) = dirEstimator T θ a none x * liftField W none (t,x) +
            linearProjection a θ * liftField W none (t,x) := by
        change scalarEstimator T a x * _ = _
        rw [scalarEstimator_source T θ a x, add_mul]
      simp_rw [he]
      have h1 : Integrable (fun x => dirEstimator T θ a none x * liftField W none (t,x)) (iid n P) :=
        (dirEstimator_memLp hV hSen a none).integrable_mul (hWL none)
      have h2 : Integrable (fun x => linearProjection a θ * liftField W none (t,x)) (iid n P) :=
        ((hWL none).integrable (by norm_num)).const_mul _
      rw [integral_add h1 h2, integral_const_mul, hzero, mul_zero, add_zero]
    | some j =>
      apply integral_congr_ae
      filter_upwards [(iid_ac hAC n).ae_le (locallyLipschitz_ae_diff hT)] with x hx
      exact congrArg (fun z : ℝ => z * liftField W (some j) (t,x)) (scalarEstimator_grad hx a j)
  rw [hcenter, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [liftField_congr (n := n) hW k] with x hx
  change dirEstimator T θ a k x * liftField W k (t,x) =
    weight l k * (dirEstimator T θ a k x * productScore score b k x)
  rw [show liftField W k (t,x) = _ from hx]
  ring

lemma center_direction_score {p n d : ℕ} (hn : 0 < n) {P : Measure (Vec d)} [IsProbabilityMeasure P]
    {score : Vec d → Vec p} {b : Vec p} {l t : ℝ} {W : Option (Fin d) → ℝ × Vec d → ℝ}
    (hS : ∀ i k, MemLp (sourceFeatures score i k) 2 P)
    (hD : ∀ i k, MemLp (transportFeatures score i k) 2 P)
    (hW : ∀ k, (fun x => W k (t,x)) =ᵐ[P] fun x => weight l k * dirScore score b k x)
    (hzero : (∫ x : Sample n d, liftField W none (t,x) ∂iid n P) = 0) :
    l = 0 ∨ (∫ x, dirScore score b none x ∂P) = 0 := by
  by_cases hl : l = 0
  · exact Or.inl hl
  right
  have he := liftField_congr (n := n) hW none
  rw [integral_congr_ae he] at hzero
  change (∫ x : Sample n d, l * ∑ i, dirScore score b none (x i) ∂iid n P) = 0 at hzero
  have hh := dirScore_memLp hS hD b none
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => (iid_memLp_eval hh i).integrable (by norm_num))] at hzero
  simp_rw [iid_integral_eval hh.aestronglyMeasurable, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hzero
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hl)).resolve_left (by exact_mod_cast hn.ne')
end HK

namespace HK
open ProbabilityTheory

/-- Scalar inequality in the proof of Theorem 3.13, along a parameter segment. -/
lemma segment_cramer_rao {p n d : ℕ} (hn : 0 < n) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    {Θ : Set (Vec p)} {P : Model p d} {score : Vec p → Vec d → Vec p}
    {T : Sample n d → Vec p} (hReg : HKRegular l Θ P score) (hMom : ScoreMoments Θ P score)
    (hT : EstimatorClass Θ P T) (θ b a : Vec p)
    (hpath : ∀ t ∈ Icc 0 1, parameterLine θ b t ∈ Θ) :
    (a ⬝ᵥ b)^2 ≤ quad (l • variance (P θ) T θ + (1-l) • sensitivity (P θ) T) a *
      (n : ℝ) * quad (information l (P θ) (score θ)) b := by
  let q := parameterLine θ b
  have hq : Continuous q := parameterLine_continuous θ b
  obtain ⟨L⟩ := hReg.line θ b hpath
  let K := L.K
  let W := L.W
  letI : IsMarkovKernel K := L.markov
  have hK (t : ℝ) (ht : t ∈ Icc 0 1) : K t = (P (q t) : Measure (Vec d)) := L.measure_eq t ht
  have hAC (t : ℝ) (ht : t ∈ Icc 0 1) : K t ≪ volume := by
    rw [hK t ht]
    exact hReg.absolutelyContinuous (q t) (hpath t ht)
  have hmeas : ∀ k, Measurable (W k) := L.measurable_field
  have hmem : ∀ᵐ t ∂timeMeasure 0 1, t ∈ Ioc 0 1 := ae_restrict_mem measurableSet_Ioc
  have hS (t : ℝ) (ht : t ∈ Icc 0 1) (i : Fin p) (k : Unit) :
      MemLp (sourceFeatures (score (q t)) i k) 2 (K t) := by
    rw [hK t ht]; exact hMom.sourceLp (q t) (hpath t ht) i k
  have hD (t : ℝ) (ht : t ∈ Icc 0 1) (i : Fin p) (k : Fin d) :
      MemLp (transportFeatures (score (q t)) i k) 2 (K t) := by
    rw [hK t ht]; exact hMom.transportLp (q t) (hpath t ht) i k
  have hV (t : ℝ) (ht : t ∈ Icc 0 1) (i : Fin p) (k : Unit) :
      MemLp (varianceFeatures T (q t) i k) 2 (iid n (K t)) := by
    rw [hK t ht]; exact hT.varianceLp (q t) (hpath t ht) i k
  have hSen (t : ℝ) (ht : t ∈ Icc 0 1) (i : Fin p) (k : Fin n × Fin d) :
      MemLp (sensitivityFeatures T i k) 2 (iid n (K t)) := by
    rw [hK t ht]; exact hT.sensitivityLp (q t) (hpath t ht) i k
  have hWs : ∀ᵐ t ∂timeMeasure 0 1, ∀ k, MemLp (fun x => W k (t,x)) 2 (K t) := by
    filter_upwards [L.score_eq,hmem] with t ht hm
    intro k
    have ht' : t ∈ Icc 0 1 := ⟨hm.1.le,hm.2⟩
    exact MemLp.ae_eq (ht k).symm ((dirScore_memLp (hS t ht') (hD t ht') b k).const_mul _)
  have hContS := hMom.sourceContinuous.comp hq.continuousOn hpath
  have hContD := hMom.transportContinuous.comp hq.continuousOn hpath
  have hContV := hT.varianceContinuous.comp hq.continuousOn hpath
  have hContSen := hT.sensitivityContinuous.comp hq.continuousOn hpath
  have hScoreBoundCont : ContinuousOn (fun t => quad (sourceMatrix (P (q t)) (score (q t)) +
      transportMatrix (P (q t)) (score (q t))) b) (Icc 0 1) :=
    (continuous_quad b).comp_continuousOn (hContS.add hContD)
  obtain ⟨C,hC⟩ := bounded_on_unit_interval hScoreBoundCont
  let C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hWγ (k : Option (Fin n × Fin d)) :
      MemLp (liftField W k) 2 (spacetime (iidKernel K n) 0 1) := by
    refine spacetime_memLp (liftField_measurable hmeas k) ?_ (((n : ℝ)^2+1)*C') ?_
    · filter_upwards [hWs] with t ht
      exact liftField_memLp ht k
    · filter_upwards [L.score_eq,hmem] with t ht hm
      have ht' : t ∈ Icc 0 1 := ⟨hm.1.le,hm.2⟩
      have hE : quad (sourceMatrix (K t) (score (q t)) + transportMatrix (K t) (score (q t))) b ≤ C' := by
        rw [hK t ht']; exact (hC t ht').trans (le_max_left _ _)
      exact weighted_product_energy_le hl hl' ht (hS t ht') (hD t ht') C' hC' hE k
  let f := scalarEstimator T a
  have hf : LocallyLipschitz f := scalarEstimator_lip hT.localLip a
  have hJ (t : ℝ) (ht : t ∈ Icc 0 1) (k : Option (Fin n × Fin d)) :
      MemLp (jet sampleBasis f k) 2 (iid n (K t)) :=
    scalarEstimator_memLp hT.localLip (hAC t ht) (hV t ht) (hSen t ht) a k
  have hECont : ContinuousOn (fun t =>
      2 * quad (variance (P (q t)) T (q t) + sensitivity (P (q t)) T) a +
        2 * (linearProjection a (q t))^2) (Icc 0 1) := by
    exact (continuousOn_const.mul ((continuous_quad a).comp_continuousOn (hContV.add hContSen))).add
      (continuousOn_const.mul (((linearProjection a).continuous.comp hq).continuousOn.pow 2))
  obtain ⟨B,hB⟩ := bounded_on_unit_interval hECont
  have hfγ (k : Option (Fin n × Fin d)) :
      MemLp (fun z => jet sampleBasis f k z.2) 2 (spacetime (iidKernel K n) 0 1) := by
    refine spacetime_memLp ((measurable_jet hf.continuous sampleBasis k).comp measurable_snd) ?_ B ?_
    · filter_upwards [hmem] with t ht
      exact hJ t ⟨ht.1.le,ht.2⟩ k
    · filter_upwards [hmem] with t ht
      have ht' : t ∈ Icc 0 1 := ⟨ht.1.le,ht.2⟩
      have he := scalarEstimator_energy_bound hT.localLip (hAC t ht') (hV t ht') (hSen t ht') a k
      refine he.trans ?_
      rw [hK t ht']
      exact hB t ht'
  have hI (t : ℝ) (ht : t ∈ Icc 0 1) :
      weakIdentity ((iidKernel K n) 0) ((iidKernel K n) t) (spacetime (iidKernel K n) 0 t)
        (liftField W) (jet sampleBasis f) :=
    test_extension hmeas hWs hWγ hAC L.weak hf
      (fun u hu => (hJ u hu none).integrable (by norm_num)) hfγ le_rfl ht.1 ht.2
  have haff (t : ℝ) (ht : t ∈ Icc 0 1) :
      (∫ x, jet sampleBasis f none x ∂(iidKernel K n) t) =
        linearProjection a θ + t * linearProjection a b := by
    change (∫ x, scalarEstimator T a x ∂iid n (K t)) = _
    rw [hK t ht, scalarEstimator_unbiased hT (hpath t ht)]
    simp [parameterLine]
  have hderiv := weak_identity_to_affine_rhs (fun k => (hfγ k).integrable_mul (hWγ k)) hI haff
  -- Centering is obtained from the same weak equation tested with the constant 1.
  let oneTest : Sample n d → ℝ := fun _ => 1
  have honeJet (k : Option (Fin n × Fin d)) (x : Sample n d) :
      jet sampleBasis oneTest k x = if k = none then 1 else 0 := by
    cases k <;> simp [jet, oneTest]
  have honeγ (k : Option (Fin n × Fin d)) :
      MemLp (fun z => jet sampleBasis oneTest k z.2) 2 (spacetime (iidKernel K n) 0 1) := by
    simp_rw [honeJet]
    exact memLp_const _
  have honeI (t : ℝ) (ht : t ∈ Icc 0 1) :
      weakIdentity ((iidKernel K n) 0) ((iidKernel K n) t) (spacetime (iidKernel K n) 0 t)
        (liftField W) (jet sampleBasis oneTest) :=
    test_extension hmeas hWs hWγ hAC L.weak (LipschitzWith.const (1 : ℝ)).locallyLipschitz
      (fun _ _ => integrable_const _) honeγ le_rfl ht.1 ht.2
  have honeAff (t : ℝ) (_ht : t ∈ Icc 0 1) :
      (∫ x, jet sampleBasis oneTest none x ∂(iidKernel K n) t) = (1 : ℝ) + t*0 := by
    simp [honeJet]
  have hzeroAe := weak_identity_to_affine_rhs (fun k => (honeγ k).integrable_mul (hWγ k)) honeI honeAff
  have hzero : ∀ᵐ t ∂timeMeasure 0 1, (∫ x : Sample n d, liftField W none (t,x) ∂iid n (K t)) = 0 := by
    filter_upwards [hzeroAe] with t ht
    simpa [weakRhs, Fintype.sum_option, honeJet, iidKernel, Kernel.coe_mk] using ht
  have hAE : ∀ᵐ t ∂timeMeasure 0 1, (a ⬝ᵥ b)^2 ≤
      quad (l • variance (P (q t)) T (q t) + (1-l) • sensitivity (P (q t)) T) a *
        (n : ℝ) * quad (information l (P (q t)) (score (q t))) b := by
    filter_upwards [hderiv,hzero,L.score_eq,hmem] with t hd hz hw ht
    have ht' : t ∈ Icc 0 1 := ⟨ht.1.le,ht.2⟩
    have hcenter := center_direction_score hn (hS t ht') (hD t ht') hw hz
    have hid := weighted_identity_centered (a := a) hT.localLip (hAC t ht') (hV t ht') (hSen t ht')
      (hS t ht') (hD t ht') hw hz
    have hd' : (∑ k, weight l k * ∫ x, dirEstimator T (q t) a k x *
        productScore (score (q t)) b k x ∂iid n (K t)) = a ⬝ᵥ b := by
      rw [← hid]
      simpa [weakRhs, iidKernel, Kernel.coe_mk, f, linearProjection_apply, dotProduct] using hd
    have hwt (k : Option (Fin n × Fin d)) : 0 ≤ weight l k := by cases k <;> simp [weight] <;> linarith
    have hcs := weighted_cs (weight l) hwt (dirEstimator T (q t) a)
      (productScore (score (q t)) b)
      (dirEstimator_memLp (hV t ht') (hSen t ht') a)
      (productScore_memLp (hS t ht') (hD t ht') b)
    rw [hd', estimator_energy l (hV t ht') (hSen t ht') a,
      score_energy l (hS t ht') (hD t ht') b hcenter] at hcs
    rw [hK t ht'] at hcs
    simpa [mul_assoc] using hcs
  have hContI : ContinuousOn (fun t => information l (P (q t)) (score (q t))) (Icc 0 1) :=
    (continuousOn_const.smul hContS).add (continuousOn_const.smul hContD)
  have hContM : ContinuousOn (fun t => l • variance (P (q t)) T (q t) +
      (1-l) • sensitivity (P (q t)) T) (Icc 0 1) :=
    (continuousOn_const.smul hContV).add (continuousOn_const.smul hContSen)
  have hContRhs : ContinuousOn (fun t => quad (l • variance (P (q t)) T (q t) +
      (1-l) • sensitivity (P (q t)) T) a * (n : ℝ) * quad (information l (P (q t)) (score (q t))) b)
      (Icc 0 1) := (((continuous_quad a).comp_continuousOn hContM).mul continuousOn_const).mul
        ((continuous_quad b).comp_continuousOn hContI)
  have hh := continuous_ae_le_at_zero (continuousOn_const (c := (a ⬝ᵥ b)^2)) hContRhs hAE
  simpa [q, parameterLine] using hh

end HK

namespace HK

lemma hermitian_smul {p : ℕ} {A : Mat p} (hA : A.IsHermitian) (r : ℝ) :
    (r • A).IsHermitian := by
  have hh : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA
  simp [Matrix.IsHermitian, hh]

lemma psd_weighted {p : ℕ} {A B : Mat p} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) : (l • A + (1-l) • B).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((hermitian_smul hA.1 _).add (hermitian_smul hB.1 _))
  intro a
  change 0 ≤ quad (l • A + (1-l) • B) a
  rw [quad_add, quad_smul, quad_smul]
  exact add_nonneg (mul_nonneg hl (hA.dotProduct_mulVec_nonneg a))
    (mul_nonneg (sub_nonneg.mpr hl') (hB.dotProduct_mulVec_nonneg a))

lemma small_segment {p : ℕ} {Θ : Set (Vec p)} (hΘ : IsOpen Θ) {θ : Vec p} (hθ : θ ∈ Θ) (b : Vec p) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 1, parameterLine θ (c • b) t ∈ Θ := by
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp hΘ θ hθ
  let c := r / (‖b‖+1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : c * ‖b‖ < r := by
    dsimp [c]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < ‖b‖+1)]
    nlinarith
  refine ⟨c,hc,fun t ht => hrsub ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖θ + t • (c • b) - θ‖ < r
  rw [add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg hc.le]
  exact (mul_le_of_le_one_left (mul_nonneg hc.le (norm_nonneg _)) ht.2).trans_lt hb

/-- The limiting two-direction inequality at an arbitrary interior parameter. -/
lemma cramer_rao_directions {p n d : ℕ} (hn : 0 < n) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    {Θ : Set (Vec p)} (hΘ : IsOpen Θ) {P : Model p d} {score : Vec p → Vec d → Vec p}
    {T : Sample n d → Vec p} (hReg : HKRegular l Θ P score) (hMom : ScoreMoments Θ P score)
    (hT : EstimatorClass Θ P T) {θ : Vec p} (hθ : θ ∈ Θ) (a b : Vec p) :
    (a ⬝ᵥ b)^2 ≤ quad (l • variance (P θ) T θ + (1-l) • sensitivity (P θ) T) a *
      (n : ℝ) * quad (information l (P θ) (score θ)) b := by
  obtain ⟨c,hc,hseg⟩ := small_segment hΘ hθ b
  have hh := segment_cramer_rao hn hl hl' hReg hMom hT θ (c • b) a hseg
  rw [dotProduct_smul, quad_smul_vec] at hh
  simp only [smul_eq_mul, mul_pow] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  simpa [mul_assoc, mul_comm, mul_left_comm] using hh

lemma VS_decomposition {p d : ℕ} {l : ℝ} {P : Measure (Vec d)} {score : Vec d → Vec p}
    (hInv : IsUnit (information l P score)) :
    l • Vbound l P score + (1-l) • Sbound l P score = (information l P score)⁻¹ := by
  let I := information l P score
  have hi := Matrix.mul_nonsing_inv I ((Matrix.isUnit_iff_isUnit_det I).mp hInv)
  have he : l • sourceMatrix P score + (1-l) • transportMatrix P score = I := rfl
  unfold Vbound Sbound
  change l • (I⁻¹ * sourceMatrix P score * I⁻¹) +
    (1-l) • (I⁻¹ * transportMatrix P score * I⁻¹) = I⁻¹
  calc
    _ = I⁻¹ * (l • sourceMatrix P score + (1-l) • transportMatrix P score) * I⁻¹ := by
      simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc]
    _ = I⁻¹ := by rw [he, Matrix.mul_assoc, hi, Matrix.mul_one]

/-- Theorem 3.13 (Hellinger–Kantorovich Cramér–Rao lower bound), arXiv:2610.35858v1.
    The two implications are exactly the two claims following (20). -/
theorem theorem_3_13 {p n d : ℕ} (_hp : 1 ≤ p) (hn : 0 < n)
    {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    {Θ : Set (Vec p)} (hΘ : IsOpen Θ) {P : Model p d} {score : Vec p → Vec d → Vec p}
    (hReg : HKRegular l Θ P score) (hMom : ScoreMoments Θ P score)
    {T : Sample n d → Vec p} (hT : EstimatorClass Θ P T)
    {θ : Vec p} (hθ : θ ∈ Θ) (hInv : IsUnit (information l (P θ) (score θ))) :
    Loewner ((n : ℝ)⁻¹ • (information l (P θ) (score θ))⁻¹)
      (l • variance (P θ) T θ + (1-l) • sensitivity (P θ) T) ∧
    (0 < l → l < 1 →
      (Loewner (variance (P θ) T θ) ((n : ℝ)⁻¹ • Vbound l (P θ) (score θ)) →
        Loewner ((n : ℝ)⁻¹ • Sbound l (P θ) (score θ)) (sensitivity (P θ) T)) ∧
      (Loewner (sensitivity (P θ) T) ((n : ℝ)⁻¹ • Sbound l (P θ) (score θ)) →
        Loewner ((n : ℝ)⁻¹ • Vbound l (P θ) (score θ)) (variance (P θ) T θ))) := by
  have hS : (sourceMatrix (P θ) (score θ)).PosSemidef := gram_psd (hMom.sourceLp θ hθ)
  have hD : (transportMatrix (P θ) (score θ)).PosSemidef := gram_psd (hMom.transportLp θ hθ)
  have hR : (variance (P θ) T θ).PosSemidef := gram_psd (hT.varianceLp θ hθ)
  have hQ : (sensitivity (P θ) T).PosSemidef := gram_psd (hT.sensitivityLp θ hθ)
  have hI : (information l (P θ) (score θ)).PosSemidef := psd_weighted hS hD hl hl'
  have hM := psd_weighted hR hQ hl hl'
  have hCR := matrix_cramer_rao hn hI hInv hM.1
    (cramer_rao_directions hn hl hl' hΘ hReg hMom hT hθ)
  refine ⟨hCR, fun h0 h1 => ?_⟩
  have hJ : (information l (P θ) (score θ))⁻¹.IsHermitian := hI.1.inv
  have hVB : (Vbound l (P θ) (score θ)).IsHermitian := by
    unfold Vbound
    simpa only [hJ.eq] using Matrix.isHermitian_mul_mul_conjTranspose
      (B := (information l (P θ) (score θ))⁻¹) hS.1
  have hSB : (Sbound l (P θ) (score θ)).IsHermitian := by
    unfold Sbound
    simpa only [hJ.eq] using Matrix.isHermitian_mul_mul_conjTranspose
      (B := (information l (P θ) (score θ))⁻¹) hD.1
  exact tradeoffs h0 h1 hVB hSB hR.1 hQ.1 hJ (VS_decomposition hInv) hCR

end HK

#print axioms HK.theorem_3_13
