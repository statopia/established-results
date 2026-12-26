import Mathlib

open scoped BigOperators
local notation "⟪" x ", " y "⟫" => inner ℝ x y
open Finset

noncomputable section

namespace SisVive

abbrev Coeff (p : ℕ) := Fin p → ℝ
abbrev Obs (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Design (p n : ℕ) := Coeff p →ₗ[ℝ] Obs n

variable {p n : ℕ}

def support (x : Coeff p) : Finset (Fin p) := univ.filter (fun j => x j ≠ 0)

def Sparse (k : ℕ) (x : Coeff p) : Prop := (support x).card ≤ k

def l1 (x : Coeff p) : ℝ := ∑ j, |x j|

def sq (x : Coeff p) : ℝ := ∑ j, x j ^ 2

def l2 (x : Coeff p) : ℝ := Real.sqrt (sq x)

def linfty (x : Coeff p) : ℝ :=
  (insert 0 (univ.image fun j => |x j|)).sup' (by simp) id

def coord (j : Fin p) : Coeff p := Pi.single j 1

def transpose (M : Design p n) (v : Obs n) : Coeff p :=
  fun j => ⟪M (coord j), v⟫

def cut (S : Finset (Fin p)) (x : Coeff p) : Coeff p :=
  fun j => if j ∈ S then x j else 0

lemma mem_support {x : Coeff p} {j : Fin p} : j ∈ support x ↔ x j ≠ 0 := by
  simp [support]

lemma support_cut (S : Finset (Fin p)) (x : Coeff p) :
    support (cut S x) ⊆ S := by
  intro j hj
  by_contra hn
  exact mem_support.mp hj (by simp [cut, hn])

lemma sparse_cut (S : Finset (Fin p)) (x : Coeff p) :
    Sparse S.card (cut S x) := card_le_card (support_cut S x)

lemma split (S : Finset (Fin p)) (x : Coeff p) : cut S x + cut Sᶜ x = x := by
  ext j
  by_cases h : j ∈ S <;> simp [cut, h]

lemma cut_l1 (S : Finset (Fin p)) (x : Coeff p) :
    l1 (cut S x) = ∑ j ∈ S, |x j| := by
  classical
  simp [l1, cut, apply_ite abs]

lemma cut_l1_split (S : Finset (Fin p)) (x : Coeff p) :
    l1 (cut S x) + l1 (cut Sᶜ x) = l1 x := by
  rw [cut_l1, cut_l1, sum_add_sum_compl, l1]

lemma l1_nonneg (x : Coeff p) : 0 ≤ l1 x := sum_nonneg fun _ _ => abs_nonneg _

lemma sq_nonneg (x : Coeff p) : 0 ≤ sq x := sum_nonneg fun _ _ => _root_.sq_nonneg _

lemma l2_nonneg (x : Coeff p) : 0 ≤ l2 x := Real.sqrt_nonneg _

lemma l2_sq (x : Coeff p) : l2 x ^ 2 = sq x := Real.sq_sqrt (sq_nonneg x)

lemma l2_eq_zero {x : Coeff p} (h : l2 x = 0) : x = 0 := by
  have hz : sq x = 0 := by rw [← l2_sq, h, zero_pow (by decide)]
  ext j
  have hj : x j ^ 2 ≤ sq x := single_le_sum (fun i _ => _root_.sq_nonneg (x i)) (mem_univ j)
  simp only [Pi.zero_apply]
  nlinarith

lemma abs_coord_le_l2 (x : Coeff p) (j : Fin p) : |x j| ≤ l2 x := by
  have hj : x j ^ 2 ≤ sq x := single_le_sum (fun i _ => _root_.sq_nonneg (x i)) (mem_univ j)
  rw [← l2_sq, ← sq_abs] at hj
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (l2_nonneg x) hj

lemma abs_le_linfty (x : Coeff p) (j : Fin p) : |x j| ≤ linfty x := by
  apply le_sup' id
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))

lemma linfty_nonneg (x : Coeff p) : 0 ≤ linfty x :=
  le_sup' id (mem_insert_self 0 _)

lemma linfty_le {x : Coeff p} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ j, |x j| ≤ a) : linfty x ≤ a := by
  apply sup'_le
  intro b hb
  rcases mem_insert.mp hb with rfl | hb
  · exact ha
  · obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact h j

lemma l1_add_le (x y : Coeff p) : l1 (x + y) ≤ l1 x + l1 y := by
  rw [l1, l1, l1, ← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le (x i) (y i)

lemma l1_smul (a : ℝ) (x : Coeff p) : l1 (a • x) = |a| * l1 x := by
  simp [l1, Pi.smul_apply, smul_eq_mul, abs_mul, mul_sum]

lemma l1_coord (j : Fin p) : l1 (coord j) = 1 := by
  simp [l1, coord, Pi.single_apply, apply_ite abs]

lemma basis_expansion (x : Coeff p) : (∑ j, x j • coord j) = x := by
  ext i
  simp [coord, Finset.sum_apply, Pi.single_apply, mul_ite]

lemma inner_design_sum (M : Design p n) (x : Coeff p) (v : Obs n) :
    ⟪M x, v⟫ = ∑ j, x j * transpose M v j := by
  conv_lhs => rw [← basis_expansion x]
  simp [transpose, sum_inner, real_inner_smul_left]

lemma abs_inner_design_le (M : Design p n) (x : Coeff p) (v : Obs n) :
    |⟪M x, v⟫| ≤ linfty (transpose M v) * l1 x := by
  rw [inner_design_sum, l1, mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm |x j|]
  exact mul_le_mul_of_nonneg_right (abs_le_linfty _ j) (abs_nonneg _)

lemma sq_add_of_disjoint {x y : Coeff p} (h : Disjoint (support x) (support y)) :
    sq (x + y) = sq x + sq y := by
  rw [sq, sq, sq, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hx : x j = 0
  · simp [hx]
  · have hy : y j = 0 := by
      by_contra hne
      exact (Finset.disjoint_left.mp h) (mem_support.mpr hx) (mem_support.mpr hne)
    simp [hy]

lemma support_add_subset (x y : Coeff p) :
    support (x + y) ⊆ support x ∪ support y := by
  intro j hj
  by_contra hn
  simp only [mem_union, mem_support, not_or, not_not] at hn
  exact mem_support.mp hj (by simp [hn.1, hn.2])

lemma sparse_add {a b : ℕ} {x y : Coeff p}
    (hx : Sparse a x) (hy : Sparse b y) : Sparse (a + b) (x + y) :=
  (card_le_card (support_add_subset x y)).trans
    ((card_union_le _ _).trans (Nat.add_le_add hx hy))

lemma support_smul_subset (a : ℝ) (x : Coeff p) : support (a • x) ⊆ support x := by
  intro j hj
  by_contra hn
  exact mem_support.mp hj (by simp [Pi.smul_apply, not_ne_iff.mp (mt mem_support.mpr hn)])

lemma sparse_smul {k : ℕ} (a : ℝ) {x : Coeff p} (hx : Sparse k x) :
    Sparse k (a • x) := (card_le_card (support_smul_subset a x)).trans hx

lemma sq_smul (a : ℝ) (x : Coeff p) : sq (a • x) = a ^ 2 * sq x := by
  simp [sq, mul_sum, mul_pow]

lemma l1_cut_le_l2 (S : Finset (Fin p)) (x : Coeff p) :
    l1 (cut S x) ≤ Real.sqrt S.card * l2 (cut S x) := by
  have h := sum_mul_sq_le_sq_mul_sq S (fun j => |x j|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  have hs : sq (cut S x) = ∑ j ∈ S, x j ^ 2 := by
    simp [sq, cut, ite_pow]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg _))
  rw [cut_l1, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), l2_sq, hs, mul_comm]
  exact h

lemma sq_le_l1_mul_linfty (x : Coeff p) : sq x ≤ l1 x * linfty x := by
  rw [sq, l1, sum_mul]
  apply sum_le_sum
  intro j _
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_left (abs_le_linfty _ j) (abs_nonneg _)


/-- A set of largest-magnitude coordinates, allowing arbitrary choices at ties. -/
theorem exists_largest_cut (x : Coeff p) {s : ℕ} (hs : s ≤ p) :
    ∃ S : Finset (Fin p), S.card = s ∧
      (∀ T : Finset (Fin p), T.card = s → l1 (cut T x) ≤ l1 (cut S x)) ∧
      ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i| := by
  have hn : ((univ : Finset (Fin p)).powersetCard s).Nonempty := by
    apply powersetCard_nonempty.mpr
    simpa using hs
  obtain ⟨S, hS, hmax⟩ := exists_max_image _ (fun T => l1 (cut T x)) hn
  have hcard := (mem_powersetCard.mp hS).2
  refine ⟨S, hcard, fun T hT => hmax _ (mem_powersetCard.mpr ⟨subset_univ _, hT⟩), ?_⟩
  intro i hi j hj
  have hj' : j ∉ S.erase i := fun h => hj (erase_subset _ _ h)
  have he : (insert j (S.erase i)).card = s := by
    rw [card_insert_of_notMem hj', card_erase_of_mem hi, ← hcard]
    have := card_pos.mpr ⟨i, hi⟩
    omega
  have hmax' := hmax _ (mem_powersetCard.mpr ⟨subset_univ _, he⟩)
  rw [cut_l1, cut_l1, sum_insert hj', ← sum_erase_add _ _ hi] at hmax'
  linarith

lemma cut_disjoint (S : Finset (Fin p)) (x : Coeff p) :
    Disjoint (support (cut S x)) (support (cut Sᶜ x)) := by
  exact disjoint_compl_right.mono (support_cut _ _) (support_cut _ _)

lemma tail_cap {S : Finset (Fin p)} {x : Coeff p}
    (hne : S.Nonempty) (horder : ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i|) :
    linfty (cut Sᶜ x) ≤ l1 (cut S x) / S.card := by
  apply linfty_le (div_nonneg (l1_nonneg _) (Nat.cast_nonneg _))
  intro j
  by_cases hj : j ∈ S
  · simpa [cut, hj] using div_nonneg (l1_nonneg (cut S x)) (Nat.cast_nonneg S.card)
  have hc : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  rw [cut_l1, le_div_iff₀ hc]
  simp only [cut, mem_compl, hj, not_false_eq_true, if_true]
  simpa [mul_comm] using (sum_le_sum (s := S) fun i hi => horder i hi j hj)

/-- The two sides of Definition 2 can be used with any valid lower and upper bounds. -/
def RIP (M : Design p n) (k : ℕ) (lower upper : ℝ) : Prop :=
  ∀ x, Sparse k x → lower * sq x ≤ ‖M x‖ ^ 2 ∧ ‖M x‖ ^ 2 ≤ upper * sq x

def ripSamples (M : Design p n) (k : ℕ) : Set ℝ :=
  {a | ∃ x, Sparse k x ∧ sq x = 1 ∧ a = ‖M x‖ ^ 2}

/-- The sharp upper constant in Definition 2. -/
def ripUpper (M : Design p n) (k : ℕ) : ℝ := sSup (ripSamples M k)

/-- The sharp lower constant in Definition 2. -/
def ripLower (M : Design p n) (k : ℕ) : ℝ := sInf (ripSamples M k)

lemma norm_design_le (M : Design p n) (x : Coeff p) :
    ‖M x‖ ≤ (∑ j, ‖M (coord j)‖) * l2 x := by
  calc
    ‖M x‖ = ‖∑ j, x j • M (coord j)‖ := by
      simp only [← map_smul, ← map_sum, basis_expansion]
    _ ≤ ∑ j, ‖x j • M (coord j)‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_coord_le_l2 x j) (norm_nonneg _)

lemma rip_bddBelow (M : Design p n) (k : ℕ) : BddBelow (ripSamples M k) := by
  refine ⟨0, ?_⟩
  rintro a ⟨x, _, _, rfl⟩
  positivity

lemma rip_bddAbove (M : Design p n) (k : ℕ) : BddAbove (ripSamples M k) := by
  refine ⟨(∑ j, ‖M (coord j)‖) ^ 2, ?_⟩
  rintro a ⟨x, _, hx, rfl⟩
  have h := norm_design_le M x
  rw [l2, hx, Real.sqrt_one, mul_one] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma ripUpper_nonneg (M : Design p n) (k : ℕ) : 0 ≤ ripUpper M k := by
  by_cases h : (ripSamples M k).Nonempty
  · obtain ⟨a, ha⟩ := h
    exact (show 0 ≤ a by
      obtain ⟨x, _, _, rfl⟩ := ha
      positivity).trans (le_csSup (rip_bddAbove M k) ha)
  · rw [ripUpper, Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]

lemma rip_sharp (M : Design p n) (k : ℕ) : RIP M k (ripLower M k) (ripUpper M k) := by
  intro x hx
  by_cases hz : l2 x = 0
  · simp [l2_eq_zero hz, sq]
  have hp : 0 < l2 x := lt_of_le_of_ne (l2_nonneg _) (Ne.symm hz)
  have hs : 0 < sq x := by rw [← l2_sq]; positivity
  let y := (l2 x)⁻¹ • x
  have hy : sq y = 1 := by
    rw [show sq y = (l2 x)⁻¹ ^ 2 * sq x from sq_smul _ _, ← l2_sq]
    field_simp
  have hM : ‖M y‖ ^ 2 = ‖M x‖ ^ 2 / sq x := by
    simp only [y, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp]
    rw [mul_pow, ← l2_sq]
    field_simp
  have hm : ‖M y‖ ^ 2 ∈ ripSamples M k := ⟨y, sparse_smul _ hx, hy, rfl⟩
  exact ⟨(le_div_iff₀ hs).mp (hM ▸ csInf_le (rip_bddBelow M k) hm),
    (div_le_iff₀ hs).mp (hM ▸ le_csSup (rip_bddAbove M k) hm)⟩

lemma rip_extremal {M : Design p n} {k : ℕ} {a b : ℝ}
    (hn : (ripSamples M k).Nonempty) (h : RIP M k a b) :
    a ≤ ripLower M k ∧ ripUpper M k ≤ b := by
  constructor
  · apply le_csInf hn
    rintro _ ⟨x, hx, hsq, rfl⟩
    simpa [hsq] using (h x hx).1
  · apply csSup_le hn
    rintro _ ⟨x, hx, hsq, rfl⟩
    simpa [hsq] using (h x hx).2

lemma ripSamples_nonempty {M : Design p n} {k : ℕ} (j : Fin p) (hk : 0 < k) :
    (ripSamples M k).Nonempty := by
  refine ⟨_, coord j, ?_, ?_, rfl⟩
  · have hsub : support (coord j) ⊆ {j} := by
      intro i hi
      by_cases h : i = j
      · simpa
      · exact (mem_support.mp hi (by simp [coord, h])).elim
    exact (card_le_card hsub).trans (by simpa using hk)
  · simp [sq, coord, Pi.single_apply, ite_pow]


/-- A bound for the restricted orthogonality constant (Supplement Definition 3). -/
def ROCBound (M : Design p n) (s t : ℕ) (θ : ℝ) : Prop :=
  ∀ x y, Sparse s x → Sparse t y → Disjoint (support x) (support y) →
    |⟪M x, M y⟫| ≤ θ * l2 x * l2 y

/-- Supplement E.3, Lemma 1, by polarization on equally scaled disjoint vectors. -/
theorem rip_to_roc {M : Design p n} {s t : ℕ} {a b : ℝ}
    (hR : RIP M (s + t) a b) : ROCBound M s t ((b - a) / 2) := by
  intro x y hx hy hd
  by_cases h0x : l2 x = 0
  · rw [h0x, l2_eq_zero h0x]
    simp
  by_cases h0y : l2 y = 0
  · rw [h0y, l2_eq_zero h0y]
    simp
  have hpx := lt_of_le_of_ne (l2_nonneg x) (Ne.symm h0x)
  have hpy := lt_of_le_of_ne (l2_nonneg y) (Ne.symm h0y)
  let u := l2 y • x
  let v := l2 x • y
  have hsu : Sparse s u := sparse_smul _ hx
  have hsv : Sparse t v := sparse_smul _ hy
  have hdn : Disjoint (support u) (support ((-1 : ℝ) • v)) :=
    hd.mono (support_smul_subset _ _) ((support_smul_subset _ _).trans (support_smul_subset _ _))
  have hdp : Disjoint (support u) (support v) :=
    hd.mono (support_smul_subset _ _) (support_smul_subset _ _)
  have hp := hR (u + v) (sparse_add hsu hsv)
  have hm := hR (u + (-1 : ℝ) • v) (sparse_add hsu (sparse_smul _ hsv))
  rw [sq_add_of_disjoint hdp, map_add, norm_add_sq_real] at hp
  rw [sq_add_of_disjoint hdn, sq_smul (-1 : ℝ) v, neg_sq, one_pow, one_mul, neg_one_smul,
    ← sub_eq_add_neg, map_sub, norm_sub_sq_real] at hm
  have hu : sq u = (l2 x * l2 y) ^ 2 := by rw [sq_smul, ← l2_sq]; ring
  have hv : sq v = (l2 x * l2 y) ^ 2 := by rw [sq_smul, ← l2_sq]; ring
  rw [hu, hv] at hp hm
  have hpol : |⟪M u, M v⟫| ≤ (b - a) / 2 * (l2 x * l2 y) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hp.1, hp.2, hm.1, hm.2]
  simp only [u, v, map_smul, real_inner_smul_left, real_inner_smul_right, abs_mul,
    abs_of_pos hpx, abs_of_pos hpy] at hpol
  apply le_of_mul_le_mul_left _ (mul_pos hpx hpy)
  convert hpol using 1 <;> ring

/-- Cai and Zhang (2013), “Compressed Sensing and Affine Rank Minimization Under
Restricted Isometry,” Lemma 5.1, in the equal-sparsity case used in E.3. -/
axiom caiZhang2013_lemma5_1 {M : Design p n} {s : ℕ} {θ c : ℝ} {x y : Coeff p} :
    0 < s → ROCBound M s s θ → Sparse s x → Disjoint (support x) (support y) →
    linfty y ≤ c → l1 y ≤ (s : ℝ) * c →
    |⟪M x, M y⟫| ≤ θ * l2 x * (Real.sqrt s * c)

/-- Cai and Zhang (2014), “Sparse Representation of a Polytope and Recovery of Sparse
Signals and Low-rank Matrices,” Lemma 1.1, in the finite-dimensional form used in E.3. -/
axiom caiZhang2014_lemma1_1 {s : ℕ} {c : ℝ} {y : Coeff p} :
    0 < s → linfty y ≤ c → l1 y ≤ (s : ℝ) * c →
    ∃ (N : ℕ) (w : Fin N → ℝ) (v : Fin N → Coeff p),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i • v i) = y ∧
      ∀ i, Sparse s (v i) ∧ support (v i) ⊆ support y ∧
        linfty (v i) ≤ c ∧ l1 (v i) = l1 y

def lassoObjective (M : Design p n) (y : Obs n) (lam : ℝ) (x : Coeff p) : ℝ :=
  ‖y - M x‖ ^ 2 / 2 + lam * l1 x

def IsLassoMin (M : Design p n) (y : Obs n) (lam : ℝ) (est : Coeff p) : Prop :=
  ∀ x, lassoObjective M y lam est ≤ lassoObjective M y lam x

lemma l1_gain (a h : Coeff p) :
    l1 a - l1 (a + h) ≤ l1 (cut (support a) h) - l1 (cut (support a)ᶜ h) := by
  rw [cut_l1, cut_l1, l1, l1]
  rw [← sum_add_sum_compl (support a) (fun i => |a i|),
    ← sum_add_sum_compl (support a) (fun i => |(a + h) i|)]
  have hIn : (∑ i ∈ support a, |a i|) ≤
      (∑ i ∈ support a, |(a + h) i|) + ∑ i ∈ support a, |h i| := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simpa using (abs_sub_le (a i + h i) 0 (h i))
  have hOut : ∀ i ∈ (support a)ᶜ, a i = 0 := by
    intro i hi
    simpa [mem_compl, mem_support] using hi
  have h1 : (∑ i ∈ (support a)ᶜ, |a i|) = 0 :=
    sum_eq_zero fun i hi => by simp [hOut i hi]
  have h2 : (∑ i ∈ (support a)ᶜ, |(a + h) i|) = ∑ i ∈ (support a)ᶜ, |h i| :=
    sum_congr rfl fun i hi => by simp [hOut i hi]
  rw [h1, h2]
  linarith

/-- Basic Lasso inequality and the largest-coordinate cone, (23) and (21). -/
theorem lasso_cone {M : Design p n} {e : Obs n} {a est : Coeff p} {lam r : ℝ}
    {s : ℕ} {S : Finset (Fin p)}
    (hm : IsLassoMin M (M a + e) lam est) (hlam : 0 < lam) (hr : 1 < r)
    (htune : r * linfty (transpose M e) ≤ lam)
    (ha : Sparse s a) (hS : S.card = s)
    (hmax : ∀ T : Finset (Fin p), T.card = s →
      l1 (cut T (est - a)) ≤ l1 (cut S (est - a))) :
    l1 (cut Sᶜ (est - a)) ≤ (r + 1) / (r - 1) * l1 (cut S (est - a)) := by
  let h := est - a
  have heq : a + h = est := by simp [h]
  have hres : M a + e - M est = e - M h := by dsimp [h]; rw [map_sub]; abel
  have hres₀ : M a + e - M a = e := by abel
  have hbasic := hm a
  unfold lassoObjective at hbasic
  rw [hres, hres₀, norm_sub_sq_real, real_inner_comm (M h) e] at hbasic
  have hgain := l1_gain a h
  rw [heq] at hgain
  obtain ⟨T, hsub, _, hc⟩ := exists_subsuperset_card_eq (subset_univ (support a)) ha
    (hS ▸ card_le_card (subset_univ S))
  have hhead : l1 (cut (support a) h) ≤ l1 (cut S h) := by
    refine (show l1 (cut (support a) h) ≤ l1 (cut T h) by
      rw [cut_l1, cut_l1]
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans (hmax T hc)
  have hsplit := cut_l1_split S h
  have hsplit' := cut_l1_split (support a) h
  have hg : l1 a - l1 est ≤ l1 (cut S h) - l1 (cut Sᶜ h) := by linarith
  have hnoise := (le_abs_self _).trans (abs_inner_design_le M h e)
  have hlam' : linfty (transpose M e) ≤ lam / r := (le_div_iff₀ (by linarith)).mpr
    (by simpa [mul_comm] using htune)
  have hnoise' := hnoise.trans (mul_le_mul_of_nonneg_right hlam' (l1_nonneg h))
  have hb : -(lam / r * l1 h) ≤ lam * (l1 (cut S h) - l1 (cut Sᶜ h)) := by
    linarith [mul_le_mul_of_nonneg_left hg hlam.le, _root_.sq_nonneg ‖M h‖]
  have hb'' : -(l1 h / r) ≤ l1 (cut S h) - l1 (cut Sᶜ h) := by
    apply le_of_mul_le_mul_left _ hlam
    convert hb using 1; ring
  have hr' : 0 < r := by linarith
  have hmul := mul_le_mul_of_nonneg_right hb'' hr'.le
  have hcancel : -(l1 h / r) * r = -l1 h := by field_simp
  rw [hcancel] at hmul
  have hcone : l1 (cut Sᶜ h) * (r - 1) ≤ (r + 1) * l1 (cut S h) := by
    nlinarith only [hmul, hsplit]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by linarith)).mpr hcone

/-- A directional consequence of Lasso optimality, obtained by testing positive steps. -/
lemma lasso_direction {M : Design p n} {y : Obs n} {lam : ℝ} {est : Coeff p}
    (hm : IsLassoMin M y lam est) (hlam : 0 ≤ lam) (d : Coeff p) :
    ⟪y - M est, M d⟫ ≤ lam * l1 d := by
  by_contra! hbad
  let A := ⟪y - M est, M d⟫ - lam * l1 d
  let B := ‖M d‖ ^ 2 + 1
  have hA : 0 < A := sub_pos.mpr hbad
  have hB : 0 < B := by dsimp [B]; positivity
  let t := A / B
  have ht : 0 < t := div_pos hA hB
  have htB : t * B = A := div_mul_cancel₀ _ hB.ne'
  have hopt := hm (est + t • d)
  have hl := l1_add_le est (t • d)
  rw [l1_smul, abs_of_pos ht] at hl
  unfold lassoObjective at hopt
  rw [map_add, map_smul, ← sub_sub, norm_sub_sq_real (y - M est) (t • M d), real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, mul_pow] at hopt
  have hineq : 0 ≤ t * (t * ‖M d‖ ^ 2 - 2 * A) := by
    dsimp [A]
    linarith [mul_le_mul_of_nonneg_left hl hlam]
  have hcontra := nonneg_of_mul_nonneg_right hineq ht
  dsimp [B] at htB
  nlinarith

/-- Coordinatewise KKT bound for the Lasso residual, used in Supplement Lemma 2. -/
theorem lasso_kkt {M : Design p n} {y : Obs n} {lam : ℝ} {est : Coeff p}
    (hm : IsLassoMin M y lam est) (hlam : 0 ≤ lam) :
    linfty (transpose M (y - M est)) ≤ lam := by
  apply linfty_le hlam
  intro j
  have hp := lasso_direction hm hlam (coord j)
  have hn := lasso_direction hm hlam ((-1 : ℝ) • coord j)
  rw [l1_coord, mul_one, real_inner_comm] at hp
  rw [l1_smul, abs_neg, abs_one, l1_coord, one_mul, mul_one, map_smul,
    real_inner_smul_right, neg_one_mul, real_inner_comm] at hn
  unfold transpose
  exact abs_le.mpr ⟨by linarith [hn], hp⟩

lemma lasso_error_kkt {M : Design p n} {e : Obs n} {lam : ℝ} {a est : Coeff p}
    (hm : IsLassoMin M (M a + e) lam est) (hlam : 0 ≤ lam) :
    linfty (transpose M (M (est - a))) ≤ lam + linfty (transpose M e) := by
  apply linfty_le (add_nonneg hlam (linfty_nonneg _))
  intro j
  have hh : M (est - a) = e - (M a + e - M est) := by rw [map_sub]; abel
  simp only [hh, transpose, inner_sub_right]
  have h₁ := (abs_le_linfty (transpose M (M a + e - M est)) j).trans (lasso_kkt hm hlam)
  have h₂ := abs_le_linfty (transpose M e) j
  have htri := abs_sub_le ⟪M (coord j), e⟫ 0 ⟪M (coord j), M a + e - M est⟫
  simp only [sub_zero, zero_sub, abs_neg] at htri
  simpa only [inner_sub_right] using htri.trans (add_le_add h₂ h₁ |>.trans_eq (add_comm _ _))


lemma tail_polytope {S : Finset (Fin p)} {h : Coeff p} {s : ℕ} {q : ℝ}
    (hS : S.card = s) (hs : 0 < s) (hq : 1 ≤ q)
    (horder : ∀ i ∈ S, ∀ j ∉ S, |h j| ≤ |h i|)
    (hcone : l1 (cut Sᶜ h) ≤ q * l1 (cut S h)) :
    let cap := q * l2 (cut S h) / Real.sqrt s
    linfty (cut Sᶜ h) ≤ cap ∧ l1 (cut Sᶜ h) ≤ (s : ℝ) * cap ∧
      Real.sqrt s * cap = q * l2 (cut S h) := by
  let root := Real.sqrt (s : ℝ)
  have hr : 0 < root := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hs)
  have hrsq : root ^ 2 = (s : ℝ) := Real.sq_sqrt (Nat.cast_nonneg s)
  let cap := q * l2 (cut S h) / root
  have hc : root * cap = q * l2 (cut S h) := by
    dsimp [cap]
    field_simp
  have h1 := l1_cut_le_l2 S h
  rw [hS] at h1
  change l1 (cut S h) ≤ root * l2 (cut S h) at h1
  have h2 : (s : ℝ) * cap = q * (root * l2 (cut S h)) := by
    rw [← hrsq, pow_two, mul_assoc, hc]
    ring
  refine ⟨?_, hcone.trans ((mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq h2.symm), hc⟩
  have hn : S.Nonempty := card_pos.mp (hS ▸ hs)
  apply (tail_cap hn horder).trans
  rw [hS, div_le_iff₀ (Nat.cast_pos.mpr hs), mul_comm cap, h2]
  exact h1.trans (le_mul_of_one_le_left (mul_nonneg hr.le (l2_nonneg _)) hq)

/-- The head bound in Supplement Lemma 2, equation (22). -/
theorem lasso_head_bound {M : Design p n} {e : Obs n} {a est : Coeff p}
    {lam r lower upper : ℝ} {s : ℕ} {S : Finset (Fin p)}
    (hm : IsLassoMin M (M a + e) lam est) (hlam : 0 < lam) (hr : 1 < r)
    (htune : r * linfty (transpose M e) ≤ lam)
    (hR : RIP M (s + s) lower upper)
    (hgap : (r + 1) * upper < (3 * r - 1) * lower)
    (hs : 0 < s) (hS : S.card = s)
    (horder : ∀ i ∈ S, ∀ j ∉ S, |(est - a) j| ≤ |(est - a) i|)
    (hcone : l1 (cut Sᶜ (est - a)) ≤ (r + 1) / (r - 1) * l1 (cut S (est - a))) :
    l2 (cut S (est - a)) ≤
      2 * lam * Real.sqrt s * (r - 1) * (r + 1) / r /
        ((3 * r - 1) * lower - (r + 1) * upper) := by
  let h := est - a
  let u := cut S h
  let v := cut Sᶜ h
  let q := (r + 1) / (r - 1)
  let theta := (upper - lower) / 2
  let gap := (3 * r - 1) * lower - (r + 1) * upper
  have hgap' : 0 < gap := sub_pos.mpr hgap
  have hr₀ : 0 < r := by linarith
  have hr₁ : 0 < r - 1 := sub_pos.mpr hr
  have hq : 1 ≤ q := (le_div_iff₀ hr₁).mpr (by linarith)
  have hu : Sparse s u := hS ▸ sparse_cut S h
  obtain ⟨hInf, h₁, hcap⟩ := tail_polytope hS hs hq horder hcone
  have hcross := caiZhang2013_lemma5_1 hs (rip_to_roc hR) hu (cut_disjoint S h) hInf h₁
  change |⟪M u, M v⟫| ≤ theta * l2 u * _ at hcross
  rw [hcap] at hcross
  have hsplit : u + v = h := split S h
  have hinner : ⟪M u, M h⟫ = ‖M u‖ ^ 2 + ⟪M u, M v⟫ := by
    rw [← hsplit, map_add, inner_add_right, real_inner_self_eq_norm_sq]
  have hlo := (hR u (hu.trans (Nat.le_add_right s s))).1
  have hlow : (lower - theta * q) * l2 u ^ 2 ≤ ⟪M u, M h⟫ := by
    rw [← l2_sq] at hlo
    rw [hinner]
    nlinarith only [hlo, (abs_le.mp hcross).1]
  have hlin := lasso_error_kkt hm hlam.le
  have habs := (le_abs_self _).trans (abs_inner_design_le M u (M h))
  have hhead := l1_cut_le_l2 S h
  rw [hS] at hhead
  have hup : ⟪M u, M h⟫ ≤ (lam + linfty (transpose M e)) * (Real.sqrt s * l2 u) :=
    habs.trans ((mul_le_mul_of_nonneg_right hlin (l1_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hhead (add_nonneg hlam.le (linfty_nonneg _))))
  have halg : lower - theta * q = gap / (2 * (r - 1)) := by
    dsimp [theta, q, gap]
    field_simp
    ring
  have hnoise : lam + linfty (transpose M e) ≤ lam * (r + 1) / r := by
    apply (le_div_iff₀ hr₀).mpr
    nlinarith only [htune]
  have hmain := hlow.trans (hup.trans (mul_le_mul_of_nonneg_right hnoise
    (mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg _))))
  change l2 u ≤ 2 * lam * Real.sqrt s * (r - 1) * (r + 1) / r / gap
  by_cases hz : l2 u = 0
  · rw [hz]
    positivity
  have hpos := lt_of_le_of_ne (l2_nonneg u) (Ne.symm hz)
  have hc : (lower - theta * q) * l2 u ≤ lam * (r + 1) / r * Real.sqrt s := by
    apply le_of_mul_le_mul_right _ hpos
    convert hmain using 1 <;> ring
  rw [halg, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (r - 1))] at hc
  apply (le_div_iff₀ hgap').mpr
  convert hc using 1 <;> ring

/-- The use of the sparse-polytope representation in the last part of E.3. -/
theorem convex_sparse_image_bound {M : Design p n} {s : ℕ} {S : Finset (Fin p)}
    {h : Coeff p} {upper : ℝ}
    (hs : 0 < s) (hS : S.card = s) (hupper : 0 ≤ upper)
    (hR : ∀ x, Sparse (s + s) x → ‖M x‖ ^ 2 ≤ upper * sq x)
    (horder : ∀ i ∈ S, ∀ j ∉ S, |h j| ≤ |h i|)
    (hcone : l1 (cut Sᶜ h) ≤ 2 * l1 (cut S h)) :
    ‖M h‖ ≤ Real.sqrt (5 * upper) * l2 (cut S h) := by
  let u := cut S h
  let root := Real.sqrt (s : ℝ)
  let cap := 2 * l2 u / root
  have hrsq : root ^ 2 = (s : ℝ) := Real.sq_sqrt (Nat.cast_nonneg s)
  have hr : 0 < root := Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hs)
  obtain ⟨hInf, h₁, hcap⟩ := tail_polytope hS hs (by norm_num : (1 : ℝ) ≤ 2) horder hcone
  obtain ⟨N, w, v, hw, hwsum, htail, hv⟩ := caiZhang2014_lemma1_1 hs hInf h₁
  change root * cap = 2 * l2 u at hcap
  change l1 (cut Sᶜ h) ≤ (s : ℝ) * cap at h₁
  have hsparse : Sparse s u := hS ▸ sparse_cut S h
  have hnorm : ∀ i, ‖M (u + v i)‖ ≤ Real.sqrt (5 * upper) * l2 u := by
    intro i
    obtain ⟨hvi, hsub, hcap', hmass⟩ := hv i
    have hvi_sq : sq (v i) ≤ (2 * l2 u) ^ 2 := by
      have hm : l1 (v i) ≤ (s : ℝ) * cap := hmass ▸ h₁
      have hfirst := (sq_le_l1_mul_linfty (v i)).trans
        (mul_le_mul_of_nonneg_left hcap' (l1_nonneg _))
      calc
        sq (v i) ≤ l1 (v i) * cap := hfirst
        _ ≤ ((s : ℝ) * cap) * cap := mul_le_mul_of_nonneg_right hm (div_nonneg (mul_nonneg (by norm_num) (l2_nonneg u)) hr.le)
        _ = (2 * l2 u) ^ 2 := by rw [← hrsq, ← hcap]; ring
    have hd := (cut_disjoint S h).mono_right hsub
    have he := hR (u + v i) (sparse_add hsparse hvi)
    rw [sq_add_of_disjoint hd, ← l2_sq u] at he
    have he' : ‖M (u + v i)‖ ^ 2 ≤ 5 * upper * l2 u ^ 2 := by
      nlinarith only [he, mul_le_mul_of_nonneg_left hvi_sq hupper]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg u))
    simpa only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 5 * upper)] using he'
  have hcomb : (∑ i, w i • (u + v i)) = h := by
    simp only [smul_add, sum_add_distrib, ← sum_smul, hwsum, one_smul, htail]
    exact split S h
  calc
    ‖M h‖ = ‖∑ i, w i • M (u + v i)‖ := by
      rw [← hcomb, map_sum]
      simp only [map_smul]
    _ ≤ ∑ i, ‖w i • M (u + v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i * (Real.sqrt (5 * upper) * l2 u) := by
      apply sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hnorm i) (hw i)
    _ = _ := by rw [← sum_mul, hwsum, one_mul]


open Submodule

abbrev proj (W : Submodule ℝ (Obs n)) : Obs n →ₗ[ℝ] Obs n :=
  W.starProjection.toLinearMap

/-- The fitted exposure P_Z D. -/
def fitted (Z : Design p n) (D : Obs n) : Obs n := proj Z.range D

abbrev fittedSpan (Z : Design p n) (D : Obs n) : Submodule ℝ (Obs n) :=
  ℝ ∙ fitted Z D

def fittedDesign (Z : Design p n) (D : Obs n) : Design p n :=
  (proj (fittedSpan Z D)).comp Z

def residualDesign (Z : Design p n) (D : Obs n) : Design p n :=
  (proj (fittedSpan Z D)ᗮ).comp Z

def coefficient (d v : Obs n) : ℝ := ⟪d, v⟫ / ‖d‖ ^ 2

def objective (Z : Design p n) (D Y : Obs n) (lam : ℝ)
    (a : Coeff p) (b : ℝ) : ℝ :=
  ‖proj Z.range (Y - Z a - b • D)‖ ^ 2 / 2 + lam * l1 a

/-- Membership in the joint argmin of equation (10). -/
def IsSisViveMin (Z : Design p n) (D Y : Obs n) (lam : ℝ)
    (est : Coeff p) (beta : ℝ) : Prop :=
  ∀ a b, objective Z D Y lam est beta ≤ objective Z D Y lam a b

lemma fitted_mem (Z : Design p n) (D : Obs n) : fitted Z D ∈ Z.range :=
  starProjection_apply_mem _ _

lemma fittedSpan_le (Z : Design p n) (D : Obs n) : fittedSpan Z D ≤ Z.range :=
  (span_singleton_le_iff_mem _ _).mpr (fitted_mem Z D)

lemma proj_fittedSpan_range (Z : Design p n) (D v : Obs n) :
    proj (fittedSpan Z D) (proj Z.range v) = proj (fittedSpan Z D) v := by
  have h := DFunLike.congr_fun
    (starProjection_comp_starProjection_of_le (fittedSpan_le Z D)) v
  exact h

lemma fitted_inner_proj (Z : Design p n) (D v : Obs n) :
    ⟪fitted Z D, proj Z.range v⟫ = ⟪fitted Z D, v⟫ := by
  change ⟪fitted Z D, Z.range.starProjection v⟫ = _
  rw [← inner_starProjection_left_eq_right Z.range,
    starProjection_eq_self_iff.mpr (fitted_mem Z D)]

lemma proj_design (Z : Design p n) (a : Coeff p) : proj Z.range (Z a) = Z a :=
  starProjection_eq_self_iff.mpr ⟨a, rfl⟩

lemma residual_fitted (Z : Design p n) (D : Obs n) :
    proj (fittedSpan Z D)ᗮ (fitted Z D) = 0 :=
  starProjection_orthogonal_apply_eq_zero (mem_span_singleton_self _)

lemma proj_fitted_formula (Z : Design p n) (D v : Obs n) :
    proj (fittedSpan Z D) v = coefficient (fitted Z D) v • fitted Z D :=
  starProjection_singleton ℝ v

/-- Pythagorean decomposition of the sisVIVE objective from Supplement E.5. -/
theorem objective_split (Z : Design p n) (D Y : Obs n) (lam : ℝ)
    (a : Coeff p) (b : ℝ) :
    objective Z D Y lam a b =
      ‖(coefficient (fitted Z D) (Y - Z a) - b) • fitted Z D‖ ^ 2 / 2 +
      lassoObjective (residualDesign Z D) (proj (fittedSpan Z D)ᗮ (proj Z.range Y)) lam a := by
  let d := fitted Z D
  let W := fittedSpan Z D
  let v := proj Z.range (Y - Z a - b • D)
  have hp : proj W v = (coefficient d (Y - Z a) - b) • d := by
    change proj (fittedSpan Z D) (proj Z.range (Y - Z a - b • D)) = _
    rw [proj_fittedSpan_range, map_sub, map_smul, proj_fitted_formula Z D (Y - Z a),
      ← proj_fittedSpan_range Z D D]
    change _ - b • proj (fittedSpan Z D) (fitted Z D) = _
    rw [show proj (fittedSpan Z D) (fitted Z D) = fitted Z D from
        starProjection_eq_self_iff.mpr (mem_span_singleton_self _), sub_smul]
  have hr : proj Wᗮ v =
      proj Wᗮ (proj Z.range Y) - residualDesign Z D a := by
    change proj (fittedSpan Z D)ᗮ (proj Z.range (Y - Z a - b • D)) = _
    simp only [map_sub, map_smul, proj_design]
    change _ - b • proj (fittedSpan Z D)ᗮ (fitted Z D) = _
    rw [residual_fitted, smul_zero, sub_zero]
    rfl
  have hpy : ‖v‖ ^ 2 = ‖proj W v‖ ^ 2 + ‖proj Wᗮ v‖ ^ 2 :=
    norm_sq_eq_add_norm_sq_starProjection v W
  unfold objective lassoObjective
  change ‖v‖ ^ 2 / 2 + _ = _
  rw [hpy, hp, hr]
  ring

/-- The two-step characterization (Theorem 3), in both directions. -/
theorem two_step {Z : Design p n} {D Y : Obs n} {lam : ℝ} {est : Coeff p} {beta : ℝ}
    (hd : fitted Z D ≠ 0) :
    IsSisViveMin Z D Y lam est beta ↔
      IsLassoMin (residualDesign Z D) (proj (fittedSpan Z D)ᗮ (proj Z.range Y)) lam est ∧
      beta = coefficient (fitted Z D) (Y - Z est) := by
  constructor
  · intro hm
    have h := hm est (coefficient (fitted Z D) (Y - Z est))
    rw [objective_split, objective_split] at h
    simp only [sub_self, zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, zero_add] at h
    let w := (coefficient (fitted Z D) (Y - Z est) - beta) • fitted Z D
    have hsq : ‖w‖ ^ 2 ≤ (0 : ℝ) ^ 2 := by
      dsimp [w]
      linarith
    have hz : ‖w‖ = 0 :=
      le_antisymm (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num) hsq)
        (norm_nonneg w)
    dsimp [w] at hz
    have hbeta : beta = coefficient (fitted Z D) (Y - Z est) := by
      rw [norm_eq_zero, smul_eq_zero] at hz
      exact (sub_eq_zero.mp (hz.resolve_right hd)).symm
    refine ⟨fun a => ?_, hbeta⟩
    have ha := hm a (coefficient (fitted Z D) (Y - Z a))
    rw [objective_split, objective_split, hbeta] at ha
    simpa using ha
  · rintro ⟨hm, rfl⟩ a b
    rw [objective_split, objective_split]
    simpa using (hm a).trans (le_add_of_nonneg_left (by positivity :
      0 ≤ ‖(coefficient (fitted Z D) (Y - Z a) - b) • fitted Z D‖ ^ 2 / 2))

/-- Equation (24), the projected response model. -/
theorem projected_model {Z : Design p n} {D Y e : Obs n} {a : Coeff p} {beta : ℝ}
    (hmodel : Y = Z a + beta • D + e) :
    proj (fittedSpan Z D)ᗮ (proj Z.range Y) =
      residualDesign Z D a + proj (fittedSpan Z D)ᗮ (proj Z.range e) := by
  rw [hmodel]
  simp only [map_add, map_smul, proj_design]
  change _ + beta • proj (fittedSpan Z D)ᗮ (fitted Z D) + _ = _
  rw [residual_fitted, smul_zero, add_zero]
  rfl

lemma residual_in_range (Z : Design p n) (D : Obs n) (x : Coeff p) :
    residualDesign Z D x ∈ Z.range := by
  have h : proj (fittedSpan Z D)ᗮ (Z x) =
      Z x - proj (fittedSpan Z D) (Z x) := by
    have he := starProjection_add_starProjection_orthogonal (K := fittedSpan Z D) (Z x)
    change proj (fittedSpan Z D) (Z x) + proj (fittedSpan Z D)ᗮ (Z x) = Z x at he
    exact (eq_sub_iff_add_eq).mpr (by simpa only [add_comm] using he)
  change proj (fittedSpan Z D)ᗮ (Z x) ∈ Z.range
  rw [h]
  exact Z.range.sub_mem ⟨x, rfl⟩ (fittedSpan_le _ _ (starProjection_apply_mem _ _))

/-- The paper's score bound is exactly the projected Lasso score bound. -/
theorem projected_score (Z : Design p n) (D e : Obs n) :
    transpose (residualDesign Z D) (proj (fittedSpan Z D)ᗮ (proj Z.range e)) =
      transpose Z (proj (fittedSpan Z D)ᗮ e) := by
  ext j
  change ⟪(fittedSpan Z D)ᗮ.starProjection (Z (coord j)),
      (fittedSpan Z D)ᗮ.starProjection (Z.range.starProjection e)⟫ =
    ⟪Z (coord j), (fittedSpan Z D)ᗮ.starProjection e⟫
  rw [← inner_starProjection_left_eq_right (fittedSpan Z D)ᗮ,
    starProjection_eq_self_iff.mpr (starProjection_apply_mem _ _),
    ← inner_starProjection_left_eq_right Z.range,
    starProjection_eq_self_iff.mpr (show (fittedSpan Z D)ᗮ.starProjection
      (Z (coord j)) ∈ Z.range from residual_in_range Z D (coord j)),
    inner_starProjection_left_eq_right (fittedSpan Z D)ᗮ]

/-- Pythagorean RIP comparison behind (25) and (26). -/
theorem residual_rip (Z : Design p n) (D : Obs n) (k : ℕ) :
    RIP (residualDesign Z D) k
      (ripLower Z k - ripUpper (fittedDesign Z D) k) (ripUpper Z k) := by
  intro x hx
  have hz := rip_sharp Z k x hx
  have hd := (rip_sharp (fittedDesign Z D) k x hx).2
  have hpy : ‖Z x‖ ^ 2 = ‖fittedDesign Z D x‖ ^ 2 + ‖residualDesign Z D x‖ ^ 2 :=
    norm_sq_eq_add_norm_sq_starProjection (Z x) (fittedSpan Z D)
  constructor
  · nlinarith only [hpy, hz.1, hd]
  · linarith only [hpy, hz.2, _root_.sq_nonneg ‖fittedDesign Z D x‖]

/-- Equations (25) and (26) for the sharp constants. -/
theorem residual_rip_comparison {Z : Design p n} {D : Obs n} {k : ℕ}
    (j : Fin p) (hk : 0 < k) :
    ripLower Z k - ripUpper (fittedDesign Z D) k ≤ ripLower (residualDesign Z D) k ∧
    ripUpper (residualDesign Z D) k ≤ ripUpper Z k :=
  rip_extremal (ripSamples_nonempty j hk) (residual_rip Z D k)


/-- The second-step error identity and Cauchy–Schwarz bound (30). -/
theorem coefficient_error {Z : Design p n} {D Y e : Obs n} {a est : Coeff p} {beta : ℝ}
    (hd : fitted Z D ≠ 0) (hmodel : Y = Z a + beta • D + e) :
    |coefficient (fitted Z D) (Y - Z est) - beta| ≤
      |⟪fitted Z D, e⟫| / ‖fitted Z D‖ ^ 2 +
        ‖fittedDesign Z D (est - a)‖ / ‖fitted Z D‖ := by
  let d := fitted Z D
  let h := est - a
  have hp : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hInnerD : ⟪d, D⟫ = ‖d‖ ^ 2 := by
    rw [← fitted_inner_proj Z D D]
    exact real_inner_self_eq_norm_sq d
  have hres : Y - Z est = beta • D + e - Z h := by
    rw [hmodel]
    dsimp [h]
    rw [map_sub]
    abel
  have hId : coefficient d (Y - Z est) - beta =
      (⟪d, e⟫ - ⟪d, Z h⟫) / ‖d‖ ^ 2 := by
    rw [hres, coefficient, inner_sub_right, inner_add_right, real_inner_smul_right, hInnerD]
    field_simp
    ring
  have hIP : ⟪d, Z h⟫ = ⟪d, fittedDesign Z D h⟫ := by
    change ⟪d, Z h⟫ = ⟪d, (fittedSpan Z D).starProjection (Z h)⟫
    rw [← inner_starProjection_left_eq_right (fittedSpan Z D),
      starProjection_eq_self_iff.mpr (mem_span_singleton_self _)]
  have hCS : |⟪d, Z h⟫| / ‖d‖ ^ 2 ≤ ‖fittedDesign Z D h‖ / ‖d‖ := by
    have hbound := abs_real_inner_le_norm d (fittedDesign Z D h)
    rw [hIP]
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    rw [pow_two, ← mul_assoc ‖fittedDesign Z D h‖, mul_comm ‖fittedDesign Z D h‖ ‖d‖]
    exact mul_le_mul_of_nonneg_right hbound hp.le
  rw [hId, abs_div, abs_of_nonneg (by positivity : 0 ≤ ‖d‖ ^ 2)]
  have htri : |⟪d, e⟫ - ⟪d, Z h⟫| ≤ |⟪d, e⟫| + |⟪d, Z h⟫| := by
    simpa using abs_sub_le ⟪d, e⟫ 0 ⟪d, Z h⟫
  exact (div_le_div_of_nonneg_right htri (by positivity)).trans
    (by rw [add_div]; exact add_le_add_right hCS _)

/-- The positive denominator in equations (12)–(13). -/
def ripGap (Z : Design p n) (D : Obs n) (s : ℕ) : ℝ :=
  2 * ripLower Z (2 * s) - ripUpper Z (2 * s) - 2 * ripUpper (fittedDesign Z D) (2 * s)

lemma ripSamples_zero (M : Design p n) : ripSamples M 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro a ⟨x, hx, hsq, _⟩
  have hx' : support x = ∅ := card_eq_zero.mp (Nat.le_zero.mp hx)
  have hzero : x = 0 := by
    ext i
    by_contra h
    have hi := mem_support.mpr (show x i ≠ 0 from h)
    simp [hx'] at hi
  simp [hzero, sq] at hsq

/-- Theorem 2, equations (12)–(13), for every joint minimizer in (10).
Here the finite sample obeys the outcome identity in (3), and the number of invalid
instruments is the cardinality of the support of the true coefficient vector. -/
theorem theorem2 (Z : Design p n) (D Y e : Obs n)
    (a est : Coeff p) (beta betaHat lam : ℝ)
    (hmodel : Y = Z a + beta • D + e) (hd : fitted Z D ≠ 0) (hlam : 0 < lam)
    (hmin : IsSisViveMin Z D Y lam est betaHat)
    (htune : 3 * linfty (transpose Z (proj (fittedSpan Z D)ᗮ e)) ≤ lam)
    (hgap : 0 < ripGap Z D (support a).card) :
    let s := (support a).card
    |betaHat - beta| ≤ |⟪fitted Z D, e⟫| / ‖fitted Z D‖ ^ 2 +
      (1 / ‖fitted Z D‖) *
        ((4 / 3 * Real.sqrt 5) * lam * Real.sqrt (s * ripUpper (fittedDesign Z D) (2 * s)) /
          ripGap Z D s) := by
  let s := (support a).card
  let M := residualDesign Z D
  let B := fittedDesign Z D
  let e' := proj (fittedSpan Z D)ᗮ (proj Z.range e)
  let h := est - a
  have ha : Sparse s a := le_rfl
  have hsp : s ≤ p := by simpa [s] using card_le_card (subset_univ (support a))
  have hgap' : 0 < ripGap Z D s := hgap
  have hs : 0 < s := by
    by_contra! hz
    have hz' : s = 0 := Nat.le_zero.mp hz
    simp [hz', ripGap, ripLower, ripUpper, ripSamples_zero, Real.sSup_empty,
      Real.sInf_empty] at hgap'
  have hk : 0 < 2 * s := Nat.mul_pos (by decide) hs
  let j : Fin p := ⟨0, hs.trans_le hsp⟩
  have hcomp := residual_rip_comparison (Z := Z) (D := D) j hk
  let lo := ripLower M (2 * s)
  let hi := ripUpper M (2 * s)
  let xi := ripUpper B (2 * s)
  have hcomp' : ripGap Z D s ≤ 2 * lo - hi := by
    change ripLower Z (2 * s) - xi ≤ lo ∧ hi ≤ ripUpper Z (2 * s) at hcomp
    unfold ripGap
    change 2 * ripLower Z (2 * s) - ripUpper Z (2 * s) - 2 * xi ≤ 2 * lo - hi
    linarith only [hcomp.1, hcomp.2]
  have hproj : 0 < 2 * lo - hi := hgap'.trans_le hcomp'
  obtain ⟨hm, hb⟩ := (two_step hd).mp hmin
  rw [projected_model hmodel] at hm
  have ht : 3 * linfty (transpose M e') ≤ lam := by
    exact (projected_score Z D e).symm ▸ htune
  obtain ⟨S, hS, hmax, horder⟩ := exists_largest_cut h hsp
  have hcone := lasso_cone hm hlam (by norm_num : (1 : ℝ) < 3) ht ha hS hmax
  norm_num at hcone
  have hR : RIP M (s + s) lo hi := by
    rw [← two_mul]
    exact rip_sharp M (2 * s)
  have h22 := lasso_head_bound hm hlam (by norm_num : (1 : ℝ) < 3) ht hR
    (show (3 + 1 : ℝ) * hi < (3 * 3 - 1) * lo by linarith only [hproj])
    hs hS horder (show l1 (cut Sᶜ h) ≤ (3 + 1 : ℝ) / (3 - 1) * l1 (cut S h) by
      norm_num
      exact hcone)
  have h27 : l2 (cut S h) ≤ (4 / 3 : ℝ) * lam * Real.sqrt s / (2 * lo - hi) := by
    refine h22.trans_eq ?_
    have hden : (3 * 3 - 1 : ℝ) * lo - (3 + 1 : ℝ) * hi = 4 * (2 * lo - hi) := by ring
    rw [hden]
    field_simp
    ring
  have h29 : l2 (cut S h) ≤ (4 / 3 : ℝ) * lam * Real.sqrt s / ripGap Z D s :=
    h27.trans (div_le_div_of_nonneg_left (by positivity) hgap' hcomp')
  have hxi : 0 ≤ xi := ripUpper_nonneg B _
  have hB : ∀ x, Sparse (s + s) x → ‖B x‖ ^ 2 ≤ xi * sq x := by
    rw [← two_mul]
    exact fun x hx => (rip_sharp B _ x hx).2
  have hconv := convex_sparse_image_bound hs hS hxi hB horder hcone
  have hFinal : ‖B h‖ ≤
      (4 / 3 * Real.sqrt 5) * lam * Real.sqrt (s * xi) / ripGap Z D s := by
    refine hconv.trans ((mul_le_mul_of_nonneg_left h29 (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (5 : ℝ)),
      Real.sqrt_mul (Nat.cast_nonneg s)]
    ring
  rw [hb]
  refine (coefficient_error hd hmodel).trans (add_le_add_right ?_ _)
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hFinal (norm_nonneg _)

#print axioms theorem2


open MeasureTheory

/-- Equation (3) on a probability space. The conditional mean in row i is taken with
respect to the σ-algebra generated by the instrument vector in that row. -/
structure Model3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → Design p n) (D Y e : Ω → Obs n) (a : Coeff p) (beta : ℝ) : Prop where
  outcome : ∀ᵐ ω ∂μ, Y ω = Z ω a + beta • D ω + e ω
  instruments_measurable : ∀ i : Fin n,
    Measurable (fun (ω : Ω) (j : Fin p) => Z ω (coord j) i)
  noise_integrable : ∀ i : Fin n, Integrable (fun ω => e ω i) μ
  conditional_mean_zero : ∀ i : Fin n,
    condExp (MeasurableSpace.comap (fun (ω : Ω) (j : Fin p) => Z ω (coord j) i)
      inferInstance) μ (fun ω => e ω i) =ᵐ[μ] 0

/-- Theorem 2 under the full model (3). The finite-sample conditions are tested on
each realization, and the bound applies to all minimizing pairs in that realization. -/
theorem theorem2_under_model3 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Design p n) (D Y e : Ω → Obs n) (a : Coeff p) (beta : ℝ)
    (hmodel : Model3 μ Z D Y e a beta) :
    ∀ᵐ ω ∂μ, ∀ (est : Coeff p) (betaHat lam : ℝ),
      fitted (Z ω) (D ω) ≠ 0 →
      0 < lam →
      IsSisViveMin (Z ω) (D ω) (Y ω) lam est betaHat →
      3 * linfty (transpose (Z ω) (proj (fittedSpan (Z ω) (D ω))ᗮ (e ω))) ≤ lam →
      0 < ripGap (Z ω) (D ω) (support a).card →
      let s := (support a).card
      |betaHat - beta| ≤ |⟪fitted (Z ω) (D ω), e ω⟫| / ‖fitted (Z ω) (D ω)‖ ^ 2 +
        (1 / ‖fitted (Z ω) (D ω)‖) *
          ((4 / 3 * Real.sqrt 5) * lam *
            Real.sqrt (s * ripUpper (fittedDesign (Z ω) (D ω)) (2 * s)) /
            ripGap (Z ω) (D ω) s) := by
  filter_upwards [hmodel.outcome] with ω hout est betaHat lam hd hlam hm ht hg
  exact theorem2 (Z ω) (D ω) (Y ω) (e ω) a est beta betaHat lam hout hd hlam hm ht hg

#print axioms theorem2_under_model3

end SisVive
