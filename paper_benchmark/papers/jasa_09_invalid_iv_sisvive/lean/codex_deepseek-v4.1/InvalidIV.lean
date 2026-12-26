import Mathlib

open scoped BigOperators InnerProductSpace
open Matrix

noncomputable section

set_option maxHeartbeats 1000000

namespace InvalidIV

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ

def matCLM {n p : ℕ} (M : Mat n p) : Vec p →L[ℝ] Vec n :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

def l1 {p : ℕ} (x : Vec p) : ℝ := ∑ i, |x i|

def linf {p : ℕ} (x : Vec p) : ℝ :=
  if h : (Finset.univ : Finset (Fin p)).Nonempty then
    (Finset.univ : Finset (Fin p)).sup' h (fun i => |x i|)
  else 0

def support {p : ℕ} (x : Vec p) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter (fun i => x i ≠ 0)

def sparse {p : ℕ} (x : Vec p) (k : ℕ) : Prop := (support x).card ≤ k

def restrict {p : ℕ} (S : Finset (Fin p)) (x : Vec p) : Vec p :=
  WithLp.toLp 2 (fun i => if i ∈ S then x i else 0)

lemma restrict_apply {p : ℕ} (S : Finset (Fin p)) (x : Vec p) (i : Fin p) :
    restrict S x i = if i ∈ S then x i else 0 := rfl

lemma l1_nonneg {p : ℕ} (x : Vec p) : 0 ≤ l1 x := by
  simpa [l1] using Finset.sum_nonneg (fun i _ => abs_nonneg (x i))

lemma l1_eq_zero {p : ℕ} {x : Vec p} (h : l1 x = 0) : x = 0 := by
  ext i
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin p)), 0 ≤ |x j| := fun j _ => abs_nonneg _
  have hi : |x i| = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ _)
    exact this
  exact abs_eq_zero.mp hi

lemma l1_add {p : ℕ} (x y : Vec p) : l1 (x + y) ≤ l1 x + l1 y := by
  classical
  simp only [l1, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_add_le _ _)

lemma l1_sub_le {p : ℕ} (x y : Vec p) : l1 (x - y) ≤ l1 x + l1 y := by
  classical
  calc
    l1 (x - y) = l1 (x + (-y)) := by rw [sub_eq_add_neg]
    _ ≤ l1 x + l1 (-y) := l1_add x (-y)
    _ = l1 x + l1 y := by simp [l1, abs_neg]

lemma l1_smul {p : ℕ} (c : ℝ) (x : Vec p) : l1 (c • x) = |c| * l1 x := by
  classical
  simp [l1, Finset.mul_sum, abs_mul]

lemma l1_restrict_le {p : ℕ} (S : Finset (Fin p)) (x : Vec p) :
    l1 (restrict S x) ≤ l1 x := by
  classical
  unfold l1
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [restrict_apply]
  split_ifs <;> simp [abs_nonneg]

lemma support_subset_of_restrict {p : ℕ} (S : Finset (Fin p)) (x : Vec p) :
    support (restrict S x) ⊆ S := by
  classical
  intro i hi
  by_contra h
  simp [support, restrict_apply, h] at hi

lemma sparse_restrict {p : ℕ} (S : Finset (Fin p)) (x : Vec p) :
    sparse (restrict S x) S.card := by
  classical
  exact (Finset.card_le_card (support_subset_of_restrict S x))

lemma support_sub {p : ℕ} (x y : Vec p) :
    support (x - y) ⊆ support x ∪ support y := by
  classical
  intro i hi
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  by_contra h
  push_neg at h
  simp [h.1, h.2] at hi

lemma sparse_sub {p : ℕ} {x y : Vec p} {kx ky : ℕ}
    (hx : sparse x kx) (hy : sparse y ky) : sparse (x - y) (kx + ky) := by
  classical
  have h := Finset.card_le_card (support_sub x y)
  have hunion := Finset.card_union_le (support x) (support y)
  unfold sparse at *
  omega

def deltaPlus {n p : ℕ} (T : Vec p →L[ℝ] Vec n) (k : ℕ) : ℝ :=
  sInf {C : ℝ | ∀ x : Vec p, sparse x k → ‖T x‖ ^ 2 ≤ C * ‖x‖ ^ 2}

def deltaMinus {n p : ℕ} (T : Vec p →L[ℝ] Vec n) (k : ℕ) : ℝ :=
  sSup {c : ℝ | ∀ x : Vec p, sparse x k → c * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2}

def roc {n p : ℕ} (T : Vec p →L[ℝ] Vec n) (k₁ k₂ : ℕ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x y : Vec p,
    sparse x k₁ → sparse y k₂ → Disjoint (support x) (support y) →
      |⟪T x, T y⟫_ℝ| ≤ C * ‖x‖ * ‖y‖}

def colSpace {n p : ℕ} (Z : Mat n p) : Submodule ℝ (Vec n) :=
  LinearMap.range (matCLM Z : Vec p →ₗ[ℝ] Vec n)

def PZ {n p : ℕ} (Z : Mat n p) (v : Vec n) : Vec n := (colSpace Z).starProjection v

def PZCLM {n p : ℕ} (Z : Mat n p) : Vec n →L[ℝ] Vec n := (colSpace Z).starProjection

def Dhat {n p : ℕ} (Z : Mat n p) (D : Vec n) : Vec n := PZ Z D

def PD {n p : ℕ} (Z : Mat n p) (D : Vec n) : Vec n →L[ℝ] Vec n :=
  (Submodule.span ℝ {Dhat Z D}).starProjection

def PDperp {n p : ℕ} (Z : Mat n p) (D : Vec n) : Vec n →L[ℝ] Vec n :=
  1 - PD Z D

def PD_Z {n p : ℕ} (Z : Mat n p) (D : Vec n) : Vec p →L[ℝ] Vec n :=
  (PD Z D).comp (matCLM Z)

def PDperp_Z {n p : ℕ} (Z : Mat n p) (D : Vec n) : Vec p →L[ℝ] Vec n :=
  (PDperp Z D).comp (matCLM Z)

def adj {n p : ℕ} (Z : Mat n p) : Vec n →L[ℝ] Vec p :=
  (matCLM Z).adjoint

def sisViveObj {n p : ℕ} (Z : Mat n p) (D Y : Vec n) (lam : ℝ)
    (α : Vec p) (β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖PZ Z (Y - matCLM Z α - β • D)‖ ^ 2 + lam * l1 α

def IsSisViveMinimizer {n p : ℕ} (Z : Mat n p) (D Y : Vec n) (lam : ℝ)
    (α : Vec p) (β : ℝ) : Prop :=
  ∀ α' β', sisViveObj Z D Y lam α β ≤ sisViveObj Z D Y lam α' β'

def lassoObj {n p : ℕ} (T : Vec p →L[ℝ] Vec n) (y : Vec n) (lam : ℝ)
    (α : Vec p) : ℝ :=
  (1 / 2 : ℝ) * ‖y - T α‖ ^ 2 + lam * l1 α

def IsLassoMinimizer {n p : ℕ} (T : Vec p →L[ℝ] Vec n) (y : Vec n) (lam : ℝ)
    (α : Vec p) : Prop :=
  ∀ α', lassoObj T y lam α ≤ lassoObj T y lam α'

lemma inner_eq_sum {p : ℕ} (x y : Vec p) : ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

lemma norm_sq_eq_sum {p : ℕ} (x : Vec p) : ‖x‖ ^ 2 = ∑ i, |x i| ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

lemma linf_nonneg {p : ℕ} (x : Vec p) : 0 ≤ linf x := by
  classical
  unfold linf
  split_ifs with h
  · exact (abs_nonneg (x h.choose)).trans (Finset.le_sup' (fun i : Fin p => |x i|) (Finset.mem_univ h.choose))
  · simp

lemma abs_coord_le_linf {p : ℕ} (x : Vec p) (i : Fin p) : |x i| ≤ linf x := by
  classical
  unfold linf
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [dif_pos hne]
  exact Finset.le_sup' (fun j : Fin p => |x j|) (Finset.mem_univ i)

lemma linf_le_of_forall {p : ℕ} (hp : 0 < p) {x : Vec p} {C : ℝ}
    (h : ∀ i, |x i| ≤ C) : linf x ≤ C := by
  classical
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  unfold linf
  rw [dif_pos hne, Finset.sup'_le_iff]
  exact fun i _ => h i

lemma abs_inner_le_linf_mul_l1 {p : ℕ} (u x : Vec p) :
    |⟪u, x⟫_ℝ| ≤ linf u * l1 x := by
  classical
  rw [inner_eq_sum]
  calc
    |∑ i, u i * x i| ≤ ∑ i, |u i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |u i| * |x i| := by simp [abs_mul]
    _ ≤ ∑ i, linf u * |x i| := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact mul_le_mul_of_nonneg_right (abs_coord_le_linf u i) (abs_nonneg _)
    _ = linf u * l1 x := by simp [l1, Finset.mul_sum]

lemma l1_restrict_eq_sum {p : ℕ} (S : Finset (Fin p)) (x : Vec p) :
    l1 (restrict S x) = S.sum (fun i => |x i|) := by
  classical
  calc
    l1 (restrict S x) = ∑ i, (if i ∈ S then |x i| else (0 : ℝ)) := by
      simp only [l1, restrict_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : i ∈ S <;> simp [h]
    _ = S.sum (fun i => |x i|) := Finset.sum_ite_mem_eq S (fun i => |x i|)

lemma l1_eq_sum_support {p : ℕ} (x : Vec p) :
    l1 x = (support x).sum (fun i => |x i|) := by
  classical
  calc
    l1 x = ∑ i, (if i ∈ support x then |x i| else (0 : ℝ)) := by
      simp only [l1]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : x i = 0 <;> simp [support, h]
    _ = (support x).sum (fun i => |x i|) :=
      Finset.sum_ite_mem_eq (support x) (fun i => |x i|)

lemma l1_sq_le_card_mul_norm_sq {p : ℕ} (x : Vec p) (S : Finset (Fin p))
    (hsub : support x ⊆ S) :
    (l1 x) ^ 2 ≤ (S.card : ℝ) * ‖x‖ ^ 2 := by
  classical
  have hsum : l1 x = S.sum (fun i => |x i|) := by
    rw [l1_eq_sum_support]
    refine Finset.sum_subset hsub ?_
    intro i _ hi
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => |x i|) (fun _ => (1 : ℝ))
  have hcs' : (S.sum (fun i => |x i|)) ^ 2 ≤
      (S.sum (fun i => |x i| ^ 2)) * (S.card : ℝ) := by
    simpa using hcs
  have hsum_le : S.sum (fun i => |x i| ^ 2) ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => |x i| ^ 2)
      (Finset.subset_univ S) ?_
    intro i _ _
    positivity
  calc
    (l1 x) ^ 2 = (S.sum (fun i => |x i|)) ^ 2 := by rw [hsum]
    _ ≤ (S.sum (fun i => |x i| ^ 2)) * (S.card : ℝ) := hcs'
    _ ≤ ‖x‖ ^ 2 * (S.card : ℝ) := by gcongr
    _ = (S.card : ℝ) * ‖x‖ ^ 2 := by ring

lemma l1_le_sqrt_card_mul_norm {p : ℕ} (x : Vec p) :
    l1 x ≤ Real.sqrt (support x).card * ‖x‖ := by
  have h := l1_sq_le_card_mul_norm_sq x (support x) (by exact subset_rfl)
  have hleft : 0 ≤ l1 x := l1_nonneg x
  have hright : 0 ≤ Real.sqrt (support x).card * ‖x‖ := by positivity
  have hsq : (l1 x) ^ 2 ≤ (Real.sqrt (support x).card * ‖x‖) ^ 2 := by
    simpa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using h
  exact le_of_sq_le_sq hsq hright

lemma l1_le_sqrt_mul_norm {p : ℕ} {x : Vec p} {s : ℕ} (hx : sparse x s) :
    l1 x ≤ Real.sqrt s * ‖x‖ := by
  have h := l1_le_sqrt_card_mul_norm x
  have hcard : Real.sqrt (support x).card ≤ Real.sqrt s := Real.sqrt_le_sqrt (Nat.cast_le.mpr hx)
  exact h.trans (mul_le_mul_of_nonneg_right hcard (norm_nonneg x))

lemma l2_sq_le_l1_mul_linf {p : ℕ} (x : Vec p) :
    ‖x‖ ^ 2 ≤ l1 x * linf x := by
  classical
  rw [norm_sq_eq_sum]
  calc
    ∑ i, |x i| ^ 2 = ∑ i, |x i| * |x i| := by simp [sq]
    _ ≤ ∑ i, |x i| * linf x := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact mul_le_mul_of_nonneg_left (abs_coord_le_linf x i) (abs_nonneg _)
    _ = l1 x * linf x := by simp [l1, Finset.sum_mul]

def IsTopSupport {p : ℕ} (x : Vec p) (S : Finset (Fin p)) (s : ℕ) : Prop :=
  S.card = s ∧ ∀ T : Finset (Fin p), T.card = s → T.sum (fun i => |x i|) ≤ S.sum (fun i => |x i|)

lemma exists_topSupport {p : ℕ} (x : Vec p) {s : ℕ} (hs : s ≤ p) :
    ∃ S : Finset (Fin p), IsTopSupport x S s := by
  classical
  let P : Finset (Finset (Fin p)) := (Finset.univ : Finset (Fin p)).powersetCard s
  have hPne : P.Nonempty := by
    rw [show P = (Finset.univ : Finset (Fin p)).powersetCard s by rfl]
    rw [Finset.powersetCard_nonempty]
    simpa using hs
  obtain ⟨S, hSP, hmax⟩ := P.exists_max_image (fun T => T.sum (fun i => |x i|)) hPne
  refine ⟨S, ?_, ?_⟩
  · simpa [P] using (Finset.mem_powersetCard.mp hSP).2
  · intro T hT
    have hTP : T ∈ P := by
      simpa [P, Finset.mem_powersetCard] using hT
    exact hmax T hTP

lemma l1_restrict_le_topSupport {p : ℕ} {x : Vec p} {S T : Finset (Fin p)} {s : ℕ}
    (hS : IsTopSupport x S s) (hT : T.card ≤ s) :
    l1 (restrict T x) ≤ l1 (restrict S x) := by
  classical
  have hsumT : l1 (restrict T x) = T.sum (fun i => |x i|) := l1_restrict_eq_sum T x
  have hsumS : l1 (restrict S x) = S.sum (fun i => |x i|) := l1_restrict_eq_sum S x
  rw [hsumT, hsumS]
  let U : Finset (Fin p) := (Finset.univ \ T).filter (fun _ => True)
  have hcard_univT : (Finset.univ \ T).card = p - T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T)]
    simp
  have hs_le_p : s ≤ p := by
    rw [← hS.1]
    simpa using Finset.card_le_univ S
  have hneed : s - T.card ≤ (Finset.univ \ T).card := by
    omega
  obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq hneed
  have hVT : Disjoint T V := by
    refine Finset.disjoint_left.mpr ?_
    intro i hiT hiV
    have hiuniv : i ∈ Finset.univ \ T := hVsub hiV
    exact (Finset.mem_sdiff.mp hiuniv).2 hiT
  let T' := T ∪ V
  have hT'card : T'.card = s := by
    rw [Finset.card_union_of_disjoint hVT, hVcard]
    omega
  have hle := hS.2 T' hT'card
  have hsumT' : T'.sum (fun i => |x i|) = T.sum (fun i => |x i|) + V.sum (fun i => |x i|) :=
    Finset.sum_union hVT
  have hVnonneg : 0 ≤ V.sum (fun i => |x i|) := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  calc
    T.sum (fun i => |x i|) ≤ T'.sum (fun i => |x i|) := by linarith
    _ ≤ S.sum (fun i => |x i|) := hle

lemma topSupport_dominates {p : ℕ} {x : Vec p} {S : Finset (Fin p)} {s : ℕ}
    (hS : IsTopSupport x S s) {i : Fin p} (hi : i ∉ S) {j : Fin p} (hj : j ∈ S) :
    |x i| ≤ |x j| := by
  classical
  by_contra hle
  push_neg at hle
  have hcard : (insert i (S.erase j)).card = s := by
    calc
      (insert i (S.erase j)).card = (S.erase j).card + 1 := by
        rw [Finset.card_insert_of_notMem]
        intro himem
        exact hi (Finset.mem_of_mem_erase himem)
      _ = (S.card - 1) + 1 := by rw [Finset.card_erase_of_mem hj]
      _ = S.card := Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j, hj⟩)
      _ = s := hS.1
  have hle_sum := hS.2 (insert i (S.erase j)) hcard
  have hsum_swap : (insert i (S.erase j)).sum (fun k => |x k|) =
      (S.sum (fun k => |x k|)) - |x j| + |x i| := by
    rw [Finset.sum_insert]
    · rw [Finset.sum_erase_eq_sub hj]
      ring
    · intro himem
      exact hi (Finset.mem_of_mem_erase himem)
  linarith

lemma linf_restrict_compl_le {p : ℕ} {x : Vec p} {S : Finset (Fin p)} {s : ℕ}
    (hs : 0 < s) (hS : IsTopSupport x S s) :
    linf (x - restrict S x) ≤ l1 (restrict S x) / s := by
  classical
  have hcard : s = S.card := hS.1.symm
  have hbound : ∀ i : Fin p, |(x - restrict S x) i| ≤ l1 (restrict S x) / s := by
    intro i
    by_cases hi : i ∈ S
    · have : (x - restrict S x) i = 0 := by simp [restrict_apply, hi]
      simp [this, div_nonneg (l1_nonneg _) (Nat.cast_nonneg _)]
    · have hcoord : (x - restrict S x) i = x i := by simp [restrict_apply, hi]
      rw [hcoord]
      have hsum : l1 (restrict S x) = S.sum (fun j => |x j|) := l1_restrict_eq_sum S x
      have hsum_ge : (s : ℝ) * |x i| ≤ S.sum (fun j => |x j|) := by
        calc
          (s : ℝ) * |x i| = S.sum (fun _ => |x i|) := by simp [hcard, Finset.sum_const, nsmul_eq_mul]
          _ ≤ S.sum (fun j => |x j|) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            exact topSupport_dominates hS hi hj
      rw [hsum]
      exact (le_div_iff₀ (Nat.cast_pos.mpr hs)).mpr (by linarith)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j0, _⟩ := hSne
  have hjlt : j0.val < p := j0.isLt
  exact linf_le_of_forall (by omega : 0 < p) hbound

lemma sparse_zero {p : ℕ} (x : Vec p) (k : ℕ) : sparse (0 : Vec p) k := by
  classical
  unfold sparse support
  simp

lemma sparse_single {p : ℕ} (i : Fin p) (a : ℝ) {k : ℕ} (hk : 0 < k) :
    sparse (EuclideanSpace.single i a) k := by
  classical
  unfold sparse support
  have hsub : (Finset.univ.filter (fun j : Fin p => EuclideanSpace.single i a j ≠ 0)) ⊆ {i} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
    by_contra hji
    simp [EuclideanSpace.single_apply, hji] at hj
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hcard
  omega

lemma support_smul {p : ℕ} {c : ℝ} (hc : c ≠ 0) (x : Vec p) :
    support (c • x) = support x := by
  classical
  ext i
  simp [support, PiLp.smul_apply, hc]

lemma sparse_smul {p : ℕ} {c : ℝ} (hc : c ≠ 0) {x : Vec p} {k : ℕ}
    (hx : sparse x k) : sparse (c • x) k := by
  classical
  simpa [sparse, support_smul hc x] using hx

lemma support_add_subset {p : ℕ} (x y : Vec p) :
    support (x + y) ⊆ support x ∪ support y := by
  classical
  intro i hi
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  by_contra h
  push_neg at h
  simp [h.1, h.2] at hi

lemma sparse_add {p : ℕ} {x y : Vec p} {kx ky : ℕ}
    (hx : sparse x kx) (hy : sparse y ky) : sparse (x + y) (kx + ky) := by
  classical
  have h := Finset.card_le_card (support_add_subset x y)
  have hunion := Finset.card_union_le (support x) (support y)
  unfold sparse at *
  omega

lemma disjoint_support_inner_eq_zero {p : ℕ} {x y : Vec p}
    (hxy : Disjoint (support x) (support y)) : ⟪x, y⟫_ℝ = 0 := by
  classical
  rw [inner_eq_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_cases hx : x i = 0
  · simp [hx]
  · have hiy : y i = 0 := by
      by_contra hy
      have hxi' : i ∈ support x := by simp [support, hx]
      have hyi' : i ∈ support y := by simp [support, hy]
      exact Finset.disjoint_left.mp hxy hxi' hyi'
    simp [hiy]

lemma deltaPlus_spec {n p : ℕ} (T : Vec p →L[ℝ] Vec n) (k : ℕ) {x : Vec p}
    (hx : sparse x k) : ‖T x‖ ^ 2 ≤ deltaPlus T k * ‖x‖ ^ 2 := by
  classical
  by_cases hx0 : ‖x‖ = 0
  · have hxz : x = 0 := norm_eq_zero.mp hx0
    simp [hxz]
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    let A : Set ℝ := {C : ℝ | ∀ z : Vec p, sparse z k → ‖T z‖ ^ 2 ≤ C * ‖z‖ ^ 2}
    have hAne : A.Nonempty := by
      refine ⟨‖T‖ ^ 2, ?_⟩
      intro z _
      have hle : ‖T z‖ ≤ ‖T‖ * ‖z‖ := T.le_opNorm z
      calc
        ‖T z‖ ^ 2 = ‖T z‖ * ‖T z‖ := by ring
        _ ≤ (‖T‖ * ‖z‖) * (‖T‖ * ‖z‖) := by
          exact mul_le_mul hle hle (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖T‖ ^ 2 * ‖z‖ ^ 2 := by ring
    have hratio : ‖T x‖ ^ 2 / ‖x‖ ^ 2 ≤ deltaPlus T k := by
      refine le_csInf hAne (fun C hC => ?_)
      exact (div_le_iff₀ (pow_pos hpos 2)).mpr (hC x hx)
    have hmul := mul_le_mul_of_nonneg_right hratio (sq_nonneg ‖x‖)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hx0)] at hmul

lemma deltaMinus_spec {n p : ℕ} (T : Vec p →L[ℝ] Vec n) (k : ℕ) {x : Vec p}
    (hx : sparse x k) : deltaMinus T k * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
  classical
  by_cases hx0 : ‖x‖ = 0
  · have hxz : x = 0 := norm_eq_zero.mp hx0
    simp [hxz]
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    let B : Set ℝ := {c : ℝ | ∀ z : Vec p, sparse z k → c * ‖z‖ ^ 2 ≤ ‖T z‖ ^ 2}
    have hBne : B.Nonempty := by
      refine ⟨0, ?_⟩
      intro z _
      simp
    have hratio : deltaMinus T k ≤ ‖T x‖ ^ 2 / ‖x‖ ^ 2 := by
      refine csSup_le hBne (fun c hc => ?_)
      exact (le_div_iff₀ (pow_pos hpos 2)).mpr (hc x hx)
    have hmul := mul_le_mul_of_nonneg_right hratio (sq_nonneg ‖x‖)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hx0)] at hmul

lemma deltaMinus_le_deltaPlus {n p : ℕ} (T : Vec p →L[ℝ] Vec n) {k : ℕ}
    (hp : 0 < p) (hk : 0 < k) : deltaMinus T k ≤ deltaPlus T k := by
  let e : Vec p := EuclideanSpace.single ⟨0, hp⟩ 1
  have he_sparse : sparse e k := by
    simpa [e] using sparse_single ⟨0, hp⟩ (1 : ℝ) hk
  have he_norm : ‖e‖ = 1 := by simp [e]
  have h1 := deltaMinus_spec T k he_sparse
  have h2 := deltaPlus_spec T k he_sparse
  rw [he_norm] at h1 h2
  norm_num at h1 h2
  exact h1.trans h2

lemma roc_nonempty {n p : ℕ} (T : Vec p →L[ℝ] Vec n) (k₁ k₂ : ℕ) :
    {C : ℝ | 0 ≤ C ∧ ∀ x y : Vec p,
      sparse x k₁ → sparse y k₂ → Disjoint (support x) (support y) →
        |⟪T x, T y⟫_ℝ| ≤ C * ‖x‖ * ‖y‖}.Nonempty := by
  refine ⟨‖T‖ ^ 2, sq_nonneg _, ?_⟩
  intro x y _ _ _
  have h1 : |⟪T x, T y⟫_ℝ| ≤ ‖T x‖ * ‖T y‖ := abs_real_inner_le_norm _ _
  have h2 : ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
  have h3 : ‖T y‖ ≤ ‖T‖ * ‖y‖ := T.le_opNorm y
  have hmul : ‖T x‖ * ‖T y‖ ≤ (‖T‖ * ‖x‖) * (‖T‖ * ‖y‖) := by
    exact mul_le_mul h2 h3 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    |⟪T x, T y⟫_ℝ| ≤ ‖T x‖ * ‖T y‖ := h1
    _ ≤ (‖T‖ * ‖x‖) * (‖T‖ * ‖y‖) := hmul
    _ = ‖T‖ ^ 2 * ‖x‖ * ‖y‖ := by ring

lemma roc_spec {n p : ℕ} (T : Vec p →L[ℝ] Vec n) (k₁ k₂ : ℕ) {x y : Vec p}
    (hx : sparse x k₁) (hy : sparse y k₂) (hdis : Disjoint (support x) (support y)) :
    |⟪T x, T y⟫_ℝ| ≤ roc T k₁ k₂ * ‖x‖ * ‖y‖ := by
  classical
  let R : Set ℝ := {C : ℝ | 0 ≤ C ∧ ∀ x y : Vec p,
    sparse x k₁ → sparse y k₂ → Disjoint (support x) (support y) →
      |⟪T x, T y⟫_ℝ| ≤ C * ‖x‖ * ‖y‖}
  have hRne : R.Nonempty := roc_nonempty T k₁ k₂
  by_cases hprod : ‖x‖ * ‖y‖ = 0
  · have hzero : |⟪T x, T y⟫_ℝ| = 0 := by
      rcases mul_eq_zero.mp hprod with hx0 | hy0
      · have hxz : x = 0 := norm_eq_zero.mp hx0
        simp [hxz]
      · have hyz : y = 0 := norm_eq_zero.mp hy0
        simp [hyz]
    rw [hzero, mul_assoc, hprod, mul_zero]
  · have hprod_pos : 0 < ‖x‖ * ‖y‖ := lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hprod)
    have hratio : |⟪T x, T y⟫_ℝ| / (‖x‖ * ‖y‖) ≤ roc T k₁ k₂ := by
      refine le_csInf hRne (fun C hC => ?_)
      have hbound := hC.2 x y hx hy hdis
      rw [mul_assoc] at hbound
      exact (div_le_iff₀ hprod_pos).mpr hbound
    have hmul := mul_le_mul_of_nonneg_right hratio (le_of_lt hprod_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt hprod_pos), ← mul_assoc] at hmul
    exact hmul

lemma roc_riplemma {n p : ℕ} (T : Vec p →L[ℝ] Vec n) {k₁ k₂ : ℕ}
    (hp : 0 < p) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    roc T k₁ k₂ ≤ (deltaPlus T (k₁ + k₂) - deltaMinus T (k₁ + k₂)) / 2 := by
  classical
  let k := k₁ + k₂
  let dPlus := deltaPlus T k
  let dMinus := deltaMinus T k
  have hd : dMinus ≤ dPlus := deltaMinus_le_deltaPlus T hp (by omega)
  let C : ℝ := (dPlus - dMinus) / 2
  have hCnonneg : 0 ≤ C := by dsimp [C]; linarith
  have hmem : C ∈ {C : ℝ | 0 ≤ C ∧ ∀ x y : Vec p,
      sparse x k₁ → sparse y k₂ → Disjoint (support x) (support y) →
        |⟪T x, T y⟫_ℝ| ≤ C * ‖x‖ * ‖y‖} := by
    refine ⟨hCnonneg, ?_⟩
    intro x y hx hy hdis
    by_cases hx0 : ‖x‖ = 0
    · have hxz : x = 0 := norm_eq_zero.mp hx0
      simp [hxz]
    · by_cases hy0 : ‖y‖ = 0
      · have hyz : y = 0 := norm_eq_zero.mp hy0
        simp [hyz]
      · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
        have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
        let x' : Vec p := (‖x‖⁻¹) • x
        let y' : Vec p := (‖y‖⁻¹) • y
        have hx'inv : ‖x‖⁻¹ ≠ 0 := inv_ne_zero hx0
        have hy'inv : ‖y‖⁻¹ ≠ 0 := inv_ne_zero hy0
        have hx's : sparse x' k₁ := sparse_smul hx'inv hx
        have hy's : sparse y' k₂ := sparse_smul hy'inv hy
        have hx'norm : ‖x'‖ = 1 := by simp [x', norm_smul, inv_mul_cancel₀ hx0]
        have hy'norm : ‖y'‖ = 1 := by simp [y', norm_smul, inv_mul_cancel₀ hy0]
        have hdis' : Disjoint (support x') (support y') := by
          have hsx' : support x' = support x := support_smul hx'inv x
          have hsy' : support y' = support y := support_smul hy'inv y
          simpa [hsx', hsy'] using hdis
        have hxpy_s : sparse (x' + y') (k₁ + k₂) := sparse_add hx's hy's
        have hxmy_s : sparse (x' - y') (k₁ + k₂) := sparse_sub hx's hy's
        have hinner_xy' : ⟪x', y'⟫_ℝ = 0 := disjoint_support_inner_eq_zero hdis'
        have hnorm_add : ‖x' + y'‖ ^ 2 = 2 := by
          rw [norm_add_sq_real, hinner_xy']
          rw [hx'norm, hy'norm]
          norm_num
        have hnorm_sub : ‖x' - y'‖ ^ 2 = 2 := by
          rw [norm_sub_sq_real, hinner_xy']
          rw [hx'norm, hy'norm]
          norm_num
        have hsum_upper := deltaPlus_spec T k hxpy_s
        have hsum_lower := deltaMinus_spec T k hxpy_s
        have hdiff_upper := deltaPlus_spec T k hxmy_s
        have hdiff_lower := deltaMinus_spec T k hxmy_s
        rw [hnorm_add] at hsum_upper hsum_lower
        rw [hnorm_sub] at hdiff_upper hdiff_lower
        have h4 : 4 * ⟪T x', T y'⟫_ℝ = ‖T (x' + y')‖ ^ 2 - ‖T (x' - y')‖ ^ 2 := by
          have h1 := norm_add_sq_real (T x') (T y')
          have h2 := norm_sub_sq_real (T x') (T y')
          simp only [map_add, map_sub] at h1 h2 ⊢
          linarith
        have habs_diff : |‖T (x' + y')‖ ^ 2 - ‖T (x' - y')‖ ^ 2| ≤ 2 * (dPlus - dMinus) := by
          rw [abs_le]
          constructor <;> linarith
        have h4abs : 4 * |⟪T x', T y'⟫_ℝ| ≤ 2 * (dPlus - dMinus) := by
          have h_abs : |‖T (x' + y')‖ ^ 2 - ‖T (x' - y')‖ ^ 2| =
              4 * |⟪T x', T y'⟫_ℝ| := by
            rw [← h4, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
          linarith
        have hnormed : |⟪T x', T y'⟫_ℝ| ≤ C := by
          dsimp [C]
          linarith
        have hscale : T x' = (‖x‖⁻¹) • T x := by simp [x', map_smul]
        have hscale2 : T y' = (‖y‖⁻¹) • T y := by simp [y', map_smul]
        have hinner_scale : ⟪T x', T y'⟫_ℝ = (‖x‖⁻¹ * ‖y‖⁻¹) * ⟪T x, T y⟫_ℝ := by
          rw [hscale, hscale2, real_inner_smul_left, real_inner_smul_right]
          ring
        have habs_scale : |⟪T x', T y'⟫_ℝ| = (‖x‖⁻¹ * ‖y‖⁻¹) * |⟪T x, T y⟫_ℝ| := by
          rw [hinner_scale, abs_mul]
          have hxi : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg x)
          have hyi : 0 ≤ ‖y‖⁻¹ := inv_nonneg.mpr (norm_nonneg y)
          rw [abs_of_nonneg (mul_nonneg hxi hyi)]
        have hnormprod : 0 < ‖x‖⁻¹ * ‖y‖⁻¹ := mul_pos (inv_pos.mpr hxpos) (inv_pos.mpr hypos)
        have hmain : |⟪T x, T y⟫_ℝ| ≤ C * ‖x‖ * ‖y‖ := by
          have hprod_eq : |⟪T x, T y⟫_ℝ| * (‖x‖⁻¹ * ‖y‖⁻¹) = |⟪T x', T y'⟫_ℝ| := by
            rw [habs_scale, mul_comm]
          have hdivle : |⟪T x, T y⟫_ℝ| ≤ C / (‖x‖⁻¹ * ‖y‖⁻¹) :=
            (le_div_iff₀ hnormprod).mpr (by rw [hprod_eq]; exact hnormed)
          calc
            |⟪T x, T y⟫_ℝ| ≤ C / (‖x‖⁻¹ * ‖y‖⁻¹) := hdivle
            _ = C * ‖x‖ * ‖y‖ := by
              field_simp [ne_of_gt hnormprod]
        simpa [C] using hmain
  exact csInf_le (by
    refine ⟨0, ?_⟩
    intro C hC
    exact hC.1) hmem

lemma l1_add_single_eq {p : ℕ} (α : Vec p) (j : Fin p) (t : ℝ) :
    l1 (α + t • EuclideanSpace.single j 1) = l1 α - |α j| + |α j + t| := by
  classical
  let β : Vec p := α + t • (EuclideanSpace.single j (1 : ℝ) : Vec p)
  unfold l1
  change (∑ i, |β i|) = (∑ i, |α i|) - |α j| + |α j + t|
  have hterm : ∀ i : Fin p,
      |β i| - |α i| =
        if i = j then |α j + t| - |α j| else 0 := by
    intro i
    by_cases h : i = j
    · subst h
      simp [β, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
    · simp [β, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, h]
  have hsum : (∑ i, |β i|) - ∑ i, |α i| =
      |α j + t| - |α j| := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm]
    simp
  linarith

lemma adj_apply_eq_inner {n p : ℕ} (Z : Mat n p) (r : Vec n) (j : Fin p) :
    adj Z r j = ⟪matCLM Z (EuclideanSpace.single j 1), r⟫_ℝ := by
  have h1 : adj Z r j = ⟪EuclideanSpace.single j 1, adj Z r⟫_ℝ := by
    rw [inner_eq_sum]
    simp
  rw [h1]
  exact ContinuousLinearMap.adjoint_inner_right (matCLM Z) _ _

lemma one_mem_posTangentConeAt_Ici_zero : (1 : ℝ) ∈ posTangentConeAt (Set.Ici 0) 0 := by
  have h : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (0 : ℝ) + t • 1 ∈ Set.Ici 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using le_of_lt ht
  exact mem_posTangentConeAt_of_frequently_mem h.frequently

lemma hasDerivAt_norm_residual_sub {n : ℕ} (r z : Vec n) {c : ℝ}
    (hc : c = ⟪z, r⟫_ℝ) :
    HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ‖r - t • z‖ ^ 2) (-c) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
  have h0 : HasDerivAt (fun _ : ℝ => r) (0 : Vec n) 0 := hasDerivAt_const (0 : ℝ) r
  have hline : HasDerivAt (fun t : ℝ => r - t • z) (-z) 0 := by
    simpa using h0.sub h1
  have h2 := (hline.norm_sq).const_mul (1 / 2 : ℝ)
  convert h2 using 1
  rw [hc]
  simp [real_inner_comm]

lemma hasDerivAt_norm_residual_add {n : ℕ} (r z : Vec n) {c : ℝ}
    (hc : c = ⟪z, r⟫_ℝ) :
    HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ‖r + t • z‖ ^ 2) c 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
  have h0 : HasDerivAt (fun _ : ℝ => r) (0 : Vec n) 0 := hasDerivAt_const (0 : ℝ) r
  have hline : HasDerivAt (fun t : ℝ => r + t • z) z 0 := by
    simpa only [Pi.add_apply, zero_add] using h0.add h1
  have h2 := (hline.norm_sq).const_mul (1 / 2 : ℝ)
  convert h2 using 1
  rw [hc]
  simp [real_inner_comm]

lemma hasDerivAt_abs_add_pos {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t : ℝ => |a + t|) 1 0 := by
  have hshift : HasDerivAt (fun t : ℝ => a + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add a
  have hcomp_at : HasDerivAt (fun x : ℝ => |x|) 1 ((fun t : ℝ => a + t) 0) := by
    simpa using hasDerivAt_abs_pos ha
  have h := hcomp_at.comp 0 hshift
  simpa using h

lemma hasDerivAt_abs_add_neg {a : ℝ} (ha : a < 0) :
    HasDerivAt (fun t : ℝ => |a + t|) (-1) 0 := by
  have hshift : HasDerivAt (fun t : ℝ => a + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add a
  have hcomp_at : HasDerivAt (fun x : ℝ => |x|) (-1) ((fun t : ℝ => a + t) 0) := by
    simpa using hasDerivAt_abs_neg ha
  have h := hcomp_at.comp 0 hshift
  simpa using h

lemma lasso_kkt {n p : ℕ} (T : Vec p →L[ℝ] Vec n) (y : Vec n) {lam : ℝ}
    {α : Vec p} (hp : 0 < p) (hlam : 0 ≤ lam) (hmin : IsLassoMinimizer T y lam α) :
    linf (T.adjoint (y - T α)) ≤ lam := by
  classical
  let r : Vec n := y - T α
  have hbound : ∀ j : Fin p, |T.adjoint r j| ≤ lam := by
    intro j
    let e : Vec p := EuclideanSpace.single j 1
    let z : Vec n := T e
    let c : ℝ := ⟪z, r⟫_ℝ
    have hcoord : T.adjoint r j = c := by
      have h1 : T.adjoint r j = ⟪e, T.adjoint r⟫_ℝ := by
        rw [inner_eq_sum]
        simp [e]
      rw [h1]
      exact ContinuousLinearMap.adjoint_inner_right T e r
    have hlocal : IsLocalMin (fun t : ℝ => lassoObj T y lam (α + t • e)) 0 := by
      refine Filter.Eventually.of_forall ?_
      intro t
      simpa using hmin (α + t • e)
    have hvec_eq : ∀ t : ℝ, y - T (α + t • e) = r - t • z := by
      intro t
      simp [r, z, e, map_add, map_smul]
      abel
    have hnorm_deriv : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ‖r - t • z‖ ^ 2) (-c) 0 :=
      hasDerivAt_norm_residual_sub r z rfl
    have hnorm_add_deriv : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ‖r + t • z‖ ^ 2) c 0 :=
      hasDerivAt_norm_residual_add r z rfl
    let a : ℝ := α j
    have hfun_eq : ∀ t : ℝ,
        (1 / 2 : ℝ) * ‖r - t • z‖ ^ 2 + lam * l1 (α + t • e) =
          lassoObj T y lam (α + t • e) := by
      intro t
      unfold lassoObj
      rw [hvec_eq t]
    by_cases ha0 : a = 0
    · have h_l1_pos : ∀ t ∈ Set.Ici (0 : ℝ), l1 (α + t • e) = l1 α + t := by
        intro t ht
        have ht0 : 0 ≤ t := ht
        rw [l1_add_single_eq]
        simp [a, ha0, abs_of_nonneg ht0]
      have hlin : HasDerivAt (fun t : ℝ => l1 α + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (l1 α)
      have hgpos : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ‖r - t • z‖ ^ 2 +
          lam * (l1 α + t)) (-c + lam) 0 := by
        convert hnorm_deriv.add (hlin.const_mul lam) using 1
        ring
      have hdw_pos : HasDerivWithinAt (fun t : ℝ => lassoObj T y lam (α + t • e))
          (-c + lam) (Set.Ici 0) 0 := by
        refine hgpos.hasDerivWithinAt.congr ?_ ?_
        · intro t ht
          have h := hfun_eq t
          rw [← h, h_l1_pos t ht]
        · have h := hfun_eq 0
          rw [← h, h_l1_pos 0 (by simp)]
      have hlocal_on : IsLocalMinOn (fun t : ℝ => lassoObj T y lam (α + t • e))
          (Set.Ici 0) 0 := by
        refine Filter.Eventually.of_forall ?_
        intro t
        simpa using hmin (α + t • e)
      have hnn := hlocal_on.hasFDerivWithinAt_nonneg hdw_pos.hasFDerivWithinAt
        one_mem_posTangentConeAt_Ici_zero
      have hc_le : c ≤ lam := by
        simpa using hnn
      have h_l1_neg : ∀ s ∈ Set.Ici (0 : ℝ), l1 (α + (-s) • e) = l1 α + s := by
        intro s hs
        have hs0 : 0 ≤ s := hs
        rw [l1_add_single_eq]
        simp [a, ha0, abs_of_nonneg hs0]
      have hneg_vec : ∀ s : ℝ, y - T (α + (-s) • e) = r + s • z := by
        intro s
        simp [r, z, e, map_add, map_smul]
        abel
      have hlin_neg : HasDerivAt (fun s : ℝ => l1 α + s) 1 0 := hlin
      have hgneg : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * ‖r + s • z‖ ^ 2 +
          lam * (l1 α + s)) (c + lam) 0 := by
        convert hnorm_add_deriv.add (hlin_neg.const_mul lam) using 1
        ring
      have hdw_neg : HasDerivWithinAt (fun s : ℝ => lassoObj T y lam (α + (-s) • e))
          (c + lam) (Set.Ici 0) 0 := by
        refine hgneg.hasDerivWithinAt.congr ?_ ?_
        · intro s hs
          have hfun : lassoObj T y lam (α + (-s) • e) =
              (1 / 2 : ℝ) * ‖r + s • z‖ ^ 2 + lam * (l1 α + s) := by
            unfold lassoObj
            rw [hneg_vec s, h_l1_neg s hs]
          exact hfun
        · have hfun : lassoObj T y lam (α + (-(0 : ℝ)) • e) =
              (1 / 2 : ℝ) * ‖r + (0 : ℝ) • z‖ ^ 2 + lam * (l1 α + 0) := by
            unfold lassoObj
            rw [hneg_vec (0 : ℝ), h_l1_neg (0 : ℝ) (by simp)]
          exact hfun
      have hlocal_neg_on : IsLocalMinOn (fun s : ℝ => lassoObj T y lam (α + (-s) • e))
          (Set.Ici 0) 0 := by
        refine Filter.Eventually.of_forall ?_
        intro s
        simpa using hmin (α + (-s) • e)
      have hnn_neg := hlocal_neg_on.hasFDerivWithinAt_nonneg hdw_neg.hasFDerivWithinAt
        one_mem_posTangentConeAt_Ici_zero
      have hneg_le : -lam ≤ c := by
        have : 0 ≤ c + lam := by simpa using hnn_neg
        linarith
      rw [hcoord]
      exact abs_le.mpr ⟨by linarith, hc_le⟩
    · have hane : a ≠ 0 := ha0
      by_cases hapos : 0 < a
      · have h_abs : HasDerivAt (fun t : ℝ => |a + t|) 1 0 := hasDerivAt_abs_add_pos hapos
        have h_l1base : HasDerivAt (fun t : ℝ => (l1 α - |a|) + |a + t|) 1 0 := by
          have h0 : HasDerivAt (fun _ : ℝ => l1 α - |a|) 0 0 := hasDerivAt_const (0 : ℝ) _
          simpa only [Pi.add_apply, zero_add] using h0.add h_abs
        have h_l1 : HasDerivAt (fun t : ℝ => l1 (α + t • e)) 1 0 := by
          have hfun : (fun t : ℝ => l1 (α + t • e)) =
              (fun t : ℝ => (l1 α - |a|) + |a + t|) := by
            funext t
            exact l1_add_single_eq α j t
          rw [hfun]
          exact h_l1base
        have hobj_base : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ‖r - t • z‖ ^ 2 +
            lam * l1 (α + t • e)) (-c + lam) 0 := by
          convert hnorm_deriv.add (h_l1.const_mul lam) using 1
          ring
        have hobj : HasDerivAt (fun t : ℝ => lassoObj T y lam (α + t • e)) (-c + lam) 0 := by
          convert hobj_base using 1
          funext t
          exact (hfun_eq t).symm
        have hzero := hlocal.hasDerivAt_eq_zero hobj
        have hc_eq : c = lam := by linarith
        rw [hcoord, hc_eq, abs_of_nonneg hlam]
      · have haneg : a < 0 := lt_of_le_of_ne (le_of_not_gt hapos) ha0
        have h_abs : HasDerivAt (fun t : ℝ => |a + t|) (-1) 0 := hasDerivAt_abs_add_neg haneg
        have h_l1base : HasDerivAt (fun t : ℝ => (l1 α - |a|) + |a + t|) (-1) 0 := by
          have h0 : HasDerivAt (fun _ : ℝ => l1 α - |a|) 0 0 := hasDerivAt_const (0 : ℝ) _
          simpa only [Pi.add_apply, zero_add] using h0.add h_abs
        have h_l1 : HasDerivAt (fun t : ℝ => l1 (α + t • e)) (-1) 0 := by
          have hfun : (fun t : ℝ => l1 (α + t • e)) =
              (fun t : ℝ => (l1 α - |a|) + |a + t|) := by
            funext t
            exact l1_add_single_eq α j t
          rw [hfun]
          exact h_l1base
        have hobj_base : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ‖r - t • z‖ ^ 2 +
            lam * l1 (α + t • e)) (-c + -lam) 0 := by
          convert hnorm_deriv.add (h_l1.const_mul lam) using 1
          ring
        have hobj : HasDerivAt (fun t : ℝ => lassoObj T y lam (α + t • e)) (-c + -lam) 0 := by
          convert hobj_base using 1
          funext t
          exact (hfun_eq t).symm
        have hzero := hlocal.hasDerivAt_eq_zero hobj
        have hc_eq : c = -lam := by linarith
        rw [hcoord, hc_eq, abs_neg, abs_of_nonneg hlam]
  exact linf_le_of_forall hp hbound


lemma linf_add_le {p : ℕ} (x y : Vec p) : linf (x + y) ≤ linf x + linf y := by
  classical
  by_cases hp0 : p = 0
  · subst hp0
    simp [linf]
  · have hp : 0 < p := Nat.pos_of_ne_zero hp0
    refine linf_le_of_forall hp (fun i => ?_)
    calc
      |(x + y) i| = |x i + y i| := by simp
      _ ≤ |x i| + |y i| := abs_add_le _ _
      _ ≤ linf x + linf y := add_le_add (abs_coord_le_linf x i) (abs_coord_le_linf y i)

lemma linf_neg {p : ℕ} (x : Vec p) : linf (-x) = linf x := by
  classical
  by_cases hp0 : p = 0
  · subst hp0
    simp [linf]
  · have hp : 0 < p := Nat.pos_of_ne_zero hp0
    have h1 : linf (-x) ≤ linf x := by
      refine linf_le_of_forall hp (fun i => ?_)
      simpa using abs_coord_le_linf x i
    have h2 : linf x ≤ linf (-x) := by
      refine linf_le_of_forall hp (fun i => ?_)
      simpa using abs_coord_le_linf (-x) i
    exact le_antisymm h1 h2

lemma linf_sub_le {p : ℕ} (x y : Vec p) : linf (x - y) ≤ linf x + linf y := by
  calc
    linf (x - y) = linf (x + -y) := by rw [sub_eq_add_neg]
    _ ≤ linf x + linf (-y) := linf_add_le x (-y)
    _ = linf x + linf y := by rw [linf_neg]

lemma restrict_compl_eq_sub {p : ℕ} (S : Finset (Fin p)) (x : Vec p) :
    restrict Sᶜ x = x - restrict S x := by
  classical
  ext i
  by_cases hi : i ∈ S <;> simp [restrict_apply, hi]

lemma l1_restrict_add_compl {p : ℕ} (S : Finset (Fin p)) (x : Vec p) :
    l1 x = l1 (restrict S x) + l1 (restrict Sᶜ x) := by
  classical
  unfold l1
  have hpoint : (fun i : Fin p => |x i|) =
      (fun i : Fin p => |restrict S x i| + |restrict Sᶜ x i|) := by
    funext i
    by_cases hi : i ∈ S
    · have hi' : i ∉ Sᶜ := by simp [hi]
      simp [restrict_apply, hi, hi']
    · have hi' : i ∈ Sᶜ := by simp [hi]
      simp [restrict_apply, hi, hi']
  rw [hpoint, Finset.sum_add_distrib]

lemma l1_restrict_compl_eq_sub {p : ℕ} (S : Finset (Fin p)) (x : Vec p) :
    l1 (x - restrict S x) = l1 x - l1 (restrict S x) := by
  have h := l1_restrict_add_compl S x
  rw [restrict_compl_eq_sub] at h
  linarith

lemma restrict_eq_self_of_support_subset {p : ℕ} (S : Finset (Fin p)) (x : Vec p)
    (h : support x ⊆ S) : restrict S x = x := by
  classical
  ext i
  by_cases hi : i ∈ S
  · simp [restrict_apply, hi]
  · have hx : x i = 0 := by
      by_contra hne
      have his : i ∈ support x := by simp [support, hne]
      exact hi (h his)
    simp [restrict_apply, hi, hx]

lemma l1_restrict_eq_self_of_support_subset {p : ℕ} (S : Finset (Fin p)) (x : Vec p)
    (h : support x ⊆ S) : l1 (restrict S x) = l1 x := by
  rw [restrict_eq_self_of_support_subset S x h]

lemma l1_restrict_compl_top_ge {p : ℕ} {x : Vec p} {S A : Finset (Fin p)} {s : ℕ}
    (hS : IsTopSupport x S s) (hA : A.card ≤ s) :
    l1 (restrict Sᶜ x) ≤ l1 (restrict Aᶜ x) := by
  rw [restrict_compl_eq_sub, restrict_compl_eq_sub]
  rw [l1_restrict_compl_eq_sub, l1_restrict_compl_eq_sub]
  have h := l1_restrict_le_topSupport hS hA
  linarith

lemma PD_mem {n p : ℕ} (Z : Mat n p) (D : Vec n) (v : Vec n) :
    PD Z D v ∈ Submodule.span ℝ ({Dhat Z D} : Set (Vec n)) := by
  exact (Submodule.span ℝ ({Dhat Z D} : Set (Vec n))).starProjection_apply_mem v

lemma PD_of_mem {n p : ℕ} (Z : Mat n p) (D : Vec n) {v : Vec n}
    (hv : v ∈ Submodule.span ℝ ({Dhat Z D} : Set (Vec n))) : PD Z D v = v := by
  exact (Submodule.starProjection_eq_self_iff (K := Submodule.span ℝ ({Dhat Z D} : Set (Vec n)))).mpr hv

lemma Dhat_mem_span {n p : ℕ} (Z : Mat n p) (D : Vec n) :
    Dhat Z D ∈ Submodule.span ℝ ({Dhat Z D} : Set (Vec n)) :=
  Submodule.subset_span (Set.mem_singleton _)

lemma PD_Dhat {n p : ℕ} (Z : Mat n p) (D : Vec n) : PD Z D (Dhat Z D) = Dhat Z D :=
  PD_of_mem Z D (Dhat_mem_span Z D)

lemma PD_self {n p : ℕ} (Z : Mat n p) (D : Vec n) (v : Vec n) :
    PD Z D (PD Z D v) = PD Z D v := PD_of_mem Z D (PD_mem Z D v)

lemma PD_inner {n p : ℕ} (Z : Mat n p) (D : Vec n) (v w : Vec n) :
    ⟪PD Z D v, w⟫_ℝ = ⟪v, PD Z D w⟫_ℝ := by
  exact Submodule.inner_starProjection_left_eq_right (Submodule.span ℝ ({Dhat Z D} : Set (Vec n))) v w

lemma PDperp_apply {n p : ℕ} (Z : Mat n p) (D : Vec n) (v : Vec n) :
    PDperp Z D v = v - PD Z D v := by
  simp [PDperp]

lemma PDperp_inner {n p : ℕ} (Z : Mat n p) (D : Vec n) (v w : Vec n) :
    ⟪PDperp Z D v, w⟫_ℝ = ⟪v, PDperp Z D w⟫_ℝ := by
  rw [PDperp_apply, PDperp_apply, inner_sub_left, inner_sub_right, PD_inner]

lemma PDperp_self {n p : ℕ} (Z : Mat n p) (D : Vec n) (v : Vec n) :
    PDperp Z D (PDperp Z D v) = PDperp Z D v := by
  rw [PDperp_apply, PDperp_apply, map_sub, PD_self]
  abel

lemma PDperp_Dhat {n p : ℕ} (Z : Mat n p) (D : Vec n) :
    PDperp Z D (Dhat Z D) = 0 := by
  rw [PDperp_apply, PD_Dhat, sub_self]

lemma norm_sq_split_PD {n p : ℕ} (Z : Mat n p) (D : Vec n) (v : Vec n) :
    ‖v‖ ^ 2 = ‖PD Z D v‖ ^ 2 + ‖PDperp Z D v‖ ^ 2 := by
  let U : Submodule ℝ (Vec n) := Submodule.span ℝ ({Dhat Z D} : Set (Vec n))
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection v U
  have hperp : Uᗮ.starProjection = PDperp Z D := by
    ext w
    simp [U, PDperp, PD, Submodule.starProjection_orthogonal']
  simpa [U, PD, hperp] using h

lemma Dhat_mem_colSpace {n p : ℕ} (Z : Mat n p) (D : Vec n) :
    Dhat Z D ∈ colSpace Z := by
  simpa [Dhat, PZ] using (colSpace Z).starProjection_apply_mem D

lemma PD_subspace_le_colSpace {n p : ℕ} (Z : Mat n p) (D : Vec n) :
    Submodule.span ℝ ({Dhat Z D} : Set (Vec n)) ≤ colSpace Z := by
  refine Submodule.span_le.mpr ?_
  intro v hv
  rw [Set.mem_singleton_iff] at hv
  subst hv
  exact Dhat_mem_colSpace Z D

lemma PZ_add {n p : ℕ} (Z : Mat n p) (u v : Vec n) :
    PZ Z (u + v) = PZ Z u + PZ Z v := by
  change PZCLM Z (u + v) = PZCLM Z u + PZCLM Z v
  exact map_add _ _ _

lemma PZ_sub {n p : ℕ} (Z : Mat n p) (u v : Vec n) :
    PZ Z (u - v) = PZ Z u - PZ Z v := by
  change PZCLM Z (u - v) = PZCLM Z u - PZCLM Z v
  exact map_sub _ _ _

lemma PZ_smul {n p : ℕ} (Z : Mat n p) (c : ℝ) (v : Vec n) :
    PZ Z (c • v) = c • PZ Z v := by
  change PZCLM Z (c • v) = c • PZCLM Z v
  exact map_smul _ _ _

lemma PZ_of_mem {n p : ℕ} (Z : Mat n p) {v : Vec n} (hv : v ∈ colSpace Z) :
    PZ Z v = v := by
  exact (Submodule.starProjection_eq_self_iff (K := colSpace Z)).mpr hv

lemma PZ_inner {n p : ℕ} (Z : Mat n p) (v w : Vec n) :
    ⟪PZ Z v, w⟫_ℝ = ⟪v, PZ Z w⟫_ℝ := by
  exact Submodule.inner_starProjection_left_eq_right (colSpace Z) v w

lemma PZ_matCLM {n p : ℕ} (Z : Mat n p) (x : Vec p) : PZ Z (matCLM Z x) = matCLM Z x :=
  PZ_of_mem Z ⟨x, rfl⟩

lemma PZ_PD {n p : ℕ} (Z : Mat n p) (D : Vec n) (v : Vec n) :
    PZ Z (PD Z D v) = PD Z D v :=
  PZ_of_mem Z (PD_subspace_le_colSpace Z D (PD_mem Z D v))

lemma PD_PZ {n p : ℕ} (Z : Mat n p) (D : Vec n) (v : Vec n) :
    PD Z D (PZ Z v) = PD Z D v := by
  have hcomp := Submodule.starProjection_comp_starProjection_of_le
    (PD_subspace_le_colSpace Z D)
  have hv := congrArg (fun f : Vec n →L[ℝ] Vec n => f v) hcomp
  simpa [PD, PZ] using hv

lemma PDperp_PZ_sub {n p : ℕ} (Z : Mat n p) (D : Vec n) (v : Vec n) :
    PDperp Z D (PZ Z v) = PZ Z v - PD Z D v := by
  rw [PDperp_apply, PD_PZ]

lemma PZ_PDperp {n p : ℕ} (Z : Mat n p) (D : Vec n) (v : Vec n) :
    PZ Z (PDperp Z D v) = PZ Z v - PD Z D v := by
  rw [PDperp_apply, PZ_sub, PZ_PD]

lemma PDperp_mem_colSpace {n p : ℕ} (Z : Mat n p) (D : Vec n) {v : Vec n}
    (hv : v ∈ colSpace Z) : PDperp Z D v ∈ colSpace Z := by
  rw [PDperp_apply]
  exact Submodule.sub_mem _ hv (PD_subspace_le_colSpace Z D (PD_mem Z D v))

lemma PDperp_Z_mem {n p : ℕ} (Z : Mat n p) (D : Vec n) (x : Vec p) :
    PDperp_Z Z D x ∈ colSpace Z :=
  PDperp_mem_colSpace Z D ⟨x, rfl⟩

lemma PDperp_Z_norm_sq {n p : ℕ} (Z : Mat n p) (D : Vec n) (x : Vec p) :
    ‖PDperp_Z Z D x‖ ^ 2 = ‖matCLM Z x‖ ^ 2 - ‖PD_Z Z D x‖ ^ 2 := by
  have h := norm_sq_split_PD Z D (matCLM Z x)
  simp only [PDperp_Z, PD_Z, ContinuousLinearMap.comp_apply] at h ⊢
  linarith

lemma PDperp_Z_eq_PZ {n p : ℕ} (Z : Mat n p) (D : Vec n) (x : Vec p) :
    PZ Z (PDperp_Z Z D x) = PDperp_Z Z D x :=
  PZ_of_mem Z (PDperp_Z_mem Z D x)

lemma PZ_sisVive_residual {n p : ℕ} (Z : Mat n p) (D Y : Vec n) (α : Vec p) (β : ℝ) :
    PZ Z (Y - matCLM Z α - β • D) = PZ Z Y - matCLM Z α - β • Dhat Z D := by
  calc
    PZ Z (Y - matCLM Z α - β • D)
        = PZ Z (Y - matCLM Z α) - PZ Z (β • D) := by rw [PZ_sub]
    _ = (PZ Z Y - PZ Z (matCLM Z α)) - PZ Z (β • D) := by rw [PZ_sub]
    _ = (PZ Z Y - matCLM Z α) - β • PZ Z D := by rw [PZ_matCLM, PZ_smul]
    _ = PZ Z Y - matCLM Z α - β • Dhat Z D := rfl

lemma PDperp_Z_adjoint_apply_PZ {n p : ℕ} (Z : Mat n p) (D ε : Vec n) :
    (PDperp_Z Z D).adjoint (PDperp Z D (PZ Z ε)) =
      (matCLM Z).adjoint (PDperp Z D ε) := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  change ⟪PDperp Z D (PZ Z ε), PDperp Z D (matCLM Z x)⟫_ℝ =
    ⟪PDperp Z D ε, matCLM Z x⟫_ℝ
  have hmem : PDperp Z D (matCLM Z x) ∈ colSpace Z := PDperp_Z_mem Z D x
  calc
    ⟪PDperp Z D (PZ Z ε), PDperp Z D (matCLM Z x)⟫_ℝ
        = ⟪PZ Z ε, PDperp Z D (matCLM Z x)⟫_ℝ := by
          rw [PDperp_inner, PDperp_self]
    _ = ⟪ε, PDperp Z D (matCLM Z x)⟫_ℝ := by
          rw [PZ_inner, PZ_of_mem Z hmem]
    _ = ⟪PDperp Z D ε, matCLM Z x⟫_ℝ := by
          rw [PDperp_inner]

lemma deltaPlus_bddBelow {n p : ℕ} (T : Vec p →L[ℝ] Vec n) {k : ℕ}
    (hp : 0 < p) (hk : 0 < k) :
    BddBelow {C : ℝ | ∀ x : Vec p, sparse x k → ‖T x‖ ^ 2 ≤ C * ‖x‖ ^ 2} := by
  let e : Vec p := EuclideanSpace.single ⟨0, hp⟩ 1
  have he_sparse : sparse e k := by
    simpa [e] using sparse_single ⟨0, hp⟩ (1 : ℝ) hk
  have he_norm : ‖e‖ = 1 := by simp [e]
  refine ⟨0, ?_⟩
  intro C hC
  have hCe := hC e he_sparse
  rw [he_norm] at hCe
  norm_num at hCe
  exact (sq_nonneg ‖T e‖).trans hCe

lemma deltaMinus_bddAbove {n p : ℕ} (T : Vec p →L[ℝ] Vec n) {k : ℕ}
    (hp : 0 < p) (hk : 0 < k) :
    BddAbove {c : ℝ | ∀ x : Vec p, sparse x k → c * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2} := by
  let e : Vec p := EuclideanSpace.single ⟨0, hp⟩ 1
  have he_sparse : sparse e k := by
    simpa [e] using sparse_single ⟨0, hp⟩ (1 : ℝ) hk
  have he_norm : ‖e‖ = 1 := by simp [e]
  refine ⟨‖T‖ ^ 2, ?_⟩
  intro c hc
  have hce := hc e he_sparse
  rw [he_norm] at hce
  norm_num at hce
  have hle : ‖T e‖ ≤ ‖T‖ := by
    simpa [he_norm] using T.le_opNorm e
  have hsq : ‖T e‖ ^ 2 ≤ ‖T‖ ^ 2 := by
    nlinarith [norm_nonneg (T e), norm_nonneg T]
  exact hce.trans hsq

lemma deltaPlus_le_of_bound {n p : ℕ} (T : Vec p →L[ℝ] Vec n) {k : ℕ} {C : ℝ}
    (hp : 0 < p) (hk : 0 < k)
    (h : ∀ x : Vec p, sparse x k → ‖T x‖ ^ 2 ≤ C * ‖x‖ ^ 2) :
    deltaPlus T k ≤ C := by
  exact csInf_le (deltaPlus_bddBelow T hp hk) h

lemma deltaPlus_nonneg {n p : ℕ} (T : Vec p →L[ℝ] Vec n) {k : ℕ}
    (hp : 0 < p) (hk : 0 < k) : 0 ≤ deltaPlus T k := by
  classical
  let e : Vec p := EuclideanSpace.single ⟨0, hp⟩ 1
  have he_sparse : sparse e k := by
    simpa [e] using sparse_single ⟨0, hp⟩ (1 : ℝ) hk
  have he_norm : ‖e‖ = 1 := by simp [e]
  let A : Set ℝ := {C : ℝ | ∀ x : Vec p, sparse x k → ‖T x‖ ^ 2 ≤ C * ‖x‖ ^ 2}
  have hAne : A.Nonempty := by
    refine ⟨‖T‖ ^ 2, ?_⟩
    intro x _
    have hle : ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    calc
      ‖T x‖ ^ 2 = ‖T x‖ * ‖T x‖ := by ring
      _ ≤ (‖T‖ * ‖x‖) * (‖T‖ * ‖x‖) := by
        exact mul_le_mul hle hle (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖T‖ ^ 2 * ‖x‖ ^ 2 := by ring
  refine le_csInf hAne ?_
  intro C hC
  have hCe := hC e he_sparse
  rw [he_norm] at hCe
  norm_num at hCe
  exact (sq_nonneg ‖T e‖).trans hCe

lemma deltaMinus_lower_of_bound {n p : ℕ} (T : Vec p →L[ℝ] Vec n) {k : ℕ} {c : ℝ}
    (hp : 0 < p) (hk : 0 < k)
    (h : ∀ x : Vec p, sparse x k → c * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) :
    c ≤ deltaMinus T k := by
  exact le_csSup (deltaMinus_bddAbove T hp hk) h

lemma restrict_neg {p : ℕ} (S : Finset (Fin p)) (x : Vec p) :
    restrict S (-x) = -restrict S x := by
  classical
  ext i
  by_cases hi : i ∈ S <;> simp [restrict_apply, hi]

lemma restrict_sub {p : ℕ} (S : Finset (Fin p)) (x y : Vec p) :
    restrict S (x - y) = restrict S x - restrict S y := by
  classical
  ext i
  by_cases hi : i ∈ S <;> simp [restrict_apply, hi]

lemma l1_restrict_neg {p : ℕ} (S : Finset (Fin p)) (x : Vec p) :
    l1 (restrict S (-x)) = l1 (restrict S x) := by
  rw [restrict_neg]
  simp [l1, abs_neg]

lemma l1_le_l1_add_l1_sub {p : ℕ} (x y : Vec p) :
    l1 x ≤ l1 y + l1 (x - y) := by
  have h : x = y + (x - y) := by abel
  calc
    l1 x = l1 (y + (x - y)) := congrArg l1 h
    _ ≤ l1 y + l1 (x - y) := l1_add y (x - y)

lemma l1_restrict_le_add {p : ℕ} (S : Finset (Fin p)) (x y : Vec p) :
    l1 (restrict S x) ≤ l1 (restrict S y) + l1 (restrict S (x - y)) := by
  have h : restrict S x = restrict S y + restrict S (x - y) := by
    rw [restrict_sub]
    abel
  calc
    l1 (restrict S x) = l1 (restrict S y + restrict S (x - y)) := by rw [h]
    _ ≤ l1 (restrict S y) + l1 (restrict S (x - y)) := l1_add _ _

lemma lasso_truncation_le {p : ℕ} {αstar αhat : Vec p} {s : ℕ}
    (hs_le : s ≤ p) (hα : sparse αstar s) :
    ∃ S : Finset (Fin p), IsTopSupport (αhat - αstar) S s ∧
      l1 αstar - l1 αhat ≤
        l1 (restrict S (αhat - αstar)) - l1 (restrict Sᶜ (αhat - αstar)) := by
  classical
  let h : Vec p := αhat - αstar
  let A : Finset (Fin p) := support αstar
  have hA : A.card ≤ s := hα
  obtain ⟨S, hS⟩ := exists_topSupport h hs_le
  refine ⟨S, hS, ?_⟩
  change l1 αstar - l1 αhat ≤ l1 (restrict S h) - l1 (restrict Sᶜ h)
  have hAeq : restrict A αstar = αstar :=
    restrict_eq_self_of_support_subset A αstar (by intro i hi; simpa [A] using hi)
  have hcompl_zero : restrict Aᶜ αstar = 0 := by
    have hsum := l1_restrict_add_compl A αstar
    rw [hAeq] at hsum
    have : l1 (restrict Aᶜ αstar) = 0 := by linarith
    exact l1_eq_zero this
  have hhead_eq : l1 (restrict A (αstar - αhat)) = l1 (restrict A h) := by
    have hneg : αstar - αhat = -h := by simp [h]
    rw [hneg, l1_restrict_neg]
  have htail_eq : l1 (restrict Aᶜ αhat) = l1 (restrict Aᶜ h) := by
    have hsub : restrict Aᶜ h = restrict Aᶜ αhat - restrict Aᶜ αstar := by
      simp [h, restrict_sub]
    rw [hsub, hcompl_zero, sub_zero]
  have hsplit := l1_restrict_add_compl A αhat
  have htri := l1_restrict_le_add A αstar αhat
  rw [hhead_eq] at htri
  rw [hAeq] at htri
  have hhead_top : l1 (restrict A h) ≤ l1 (restrict S h) := l1_restrict_le_topSupport hS hA
  have htail_top : l1 (restrict Sᶜ h) ≤ l1 (restrict Aᶜ h) :=
    l1_restrict_compl_top_ge hS hA
  rw [htail_eq] at hsplit
  linarith

/-- Cai and Zhang (2014), Lemma 1.1, *Sparse Representation of a Polytope and
Recovery of Sparse Signals and Low-rank Matrices*, IEEE Trans. Inform. Theory 60, 122--132.
This external result is cited in the proof of Lemma 2 and Theorem 2 in the supplement. -/
axiom cai_zhang_2014_lemma_1_1 {p : ℕ} (w : Vec p) {s : ℕ} (hs : 0 < s) :
    ∃ (N : ℕ) (coeff : Fin N → ℝ) (v : Fin N → Vec p),
      (∀ i, 0 ≤ coeff i) ∧
      (∑ i, coeff i) = 1 ∧
      (∑ i, coeff i • v i) = w ∧
      (∀ i, sparse (v i) s) ∧
      (∀ i, support (v i) ⊆ support w) ∧
      (∀ i, l1 (v i) = l1 w) ∧
      (∀ i, linf (v i) ≤ max (linf w) (l1 w / (s : ℝ)))

lemma sparse_of_le {p : ℕ} {x : Vec p} {k l : ℕ} (hkl : k ≤ l) (hx : sparse x k) :
    sparse x l := by
  unfold sparse at *
  omega

lemma roc_nonneg {n p : ℕ} (T : Vec p →L[ℝ] Vec n) (k₁ k₂ : ℕ) :
    0 ≤ roc T k₁ k₂ := by
  refine le_csInf (roc_nonempty T k₁ k₂) ?_
  intro C hC
  exact hC.1

lemma cross_bound_cai_zhang {n p : ℕ} (T : Vec p →L[ℝ] Vec n)
    (h : Vec p) {S : Finset (Fin p)} {s : ℕ} {r : ℝ}
    (hs_pos : 0 < s) (hr : 1 < r)
    (hS : IsTopSupport h S s)
    (hgap : l1 (h - restrict S h) ≤
      (r + 1) / (r - 1) * l1 (restrict S h)) :
    |⟪T (restrict S h), T (h - restrict S h)⟫_ℝ| ≤
      roc T s s * ((r + 1) / (r - 1)) * ‖restrict S h‖ ^ 2 := by
  classical
  let R : ℝ := (r + 1) / (r - 1)
  let hmax : Vec p := restrict S h
  let w : Vec p := h - restrict S h
  have hrm1 : 0 < r - 1 := by linarith
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    exact div_nonneg (by linarith) (le_of_lt hrm1)
  have hR_ge_one : 1 ≤ R := by
    dsimp [R]
    rw [le_div_iff₀ hrm1]
    linarith
  have hmax_sparse : sparse hmax s := by
    simpa [hmax, hS.1] using sparse_restrict S h
  have hw_supp : support w ⊆ Sᶜ := by
    have hw_eq : w = restrict Sᶜ h := by
      rw [restrict_compl_eq_sub]
    rw [hw_eq]
    exact support_subset_of_restrict Sᶜ h
  obtain ⟨N, coeff, v, hcoeff_nonneg, hcoeff_sum, hdecomp, hv_sparse,
      hv_supp, hv_l1, hv_linf⟩ := cai_zhang_2014_lemma_1_1 w hs_pos
  have hv_norm : ∀ i : Fin N, ‖v i‖ ≤ R * ‖hmax‖ := by
    intro i
    have hl1_le : l1 (v i) ≤ R * l1 hmax := by
      rw [hv_l1 i]
      simpa [R, hmax, w] using hgap
    have hlinf_w : linf w ≤ l1 hmax / (s : ℝ) := by
      simpa [w, hmax] using linf_restrict_compl_le hs_pos hS
    have hl1w_div : l1 w / (s : ℝ) ≤ R * (l1 hmax / (s : ℝ)) := by
      have hdiv := div_le_div_of_nonneg_right hgap (Nat.cast_nonneg s)
      calc
        l1 w / (s : ℝ) ≤ (R * l1 hmax) / (s : ℝ) := by
          simpa [R, hmax, w, mul_div_assoc] using hdiv
        _ = R * (l1 hmax / (s : ℝ)) := by ring
    have hlinf_vi : linf (v i) ≤ R * (l1 hmax / (s : ℝ)) := by
      refine (hv_linf i).trans (max_le ?_ ?_)
      · have hmul : l1 hmax / (s : ℝ) ≤ R * (l1 hmax / (s : ℝ)) := by
          simpa using mul_le_mul_of_nonneg_right hR_ge_one
            (div_nonneg (l1_nonneg hmax) (Nat.cast_nonneg s))
        exact hlinf_w.trans hmul
      · exact hl1w_div
    have hsq_le : ‖v i‖ ^ 2 ≤ (R * ‖hmax‖) ^ 2 := by
      have h1 := l2_sq_le_l1_mul_linf (v i)
      have h2 : l1 (v i) * linf (v i) ≤
          (R * l1 hmax) * (R * (l1 hmax / (s : ℝ))) := by
        exact mul_le_mul hl1_le hlinf_vi (linf_nonneg _)
          (mul_nonneg hR_nonneg (l1_nonneg hmax))
      have hcard_sq := l1_sq_le_card_mul_norm_sq hmax S (support_subset_of_restrict S h)
      rw [hS.1] at hcard_sq
      have hdiv_sq : (l1 hmax) ^ 2 / (s : ℝ) ≤ ‖hmax‖ ^ 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hs_pos)]
        linarith
      have hprod : (R * l1 hmax) * (R * (l1 hmax / (s : ℝ))) =
          R ^ 2 * ((l1 hmax) ^ 2 / (s : ℝ)) := by
        field_simp [ne_of_gt (Nat.cast_pos.mpr hs_pos)]
      calc
        ‖v i‖ ^ 2 ≤ l1 (v i) * linf (v i) := h1
        _ ≤ (R * l1 hmax) * (R * (l1 hmax / (s : ℝ))) := h2
        _ = R ^ 2 * ((l1 hmax) ^ 2 / (s : ℝ)) := hprod
        _ ≤ R ^ 2 * ‖hmax‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv_sq (sq_nonneg R)
        _ = (R * ‖hmax‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_le (mul_nonneg hR_nonneg (norm_nonneg hmax))
  have hroc_each : ∀ i : Fin N,
      |⟪T hmax, T (v i)⟫_ℝ| ≤ roc T s s * R * ‖hmax‖ ^ 2 := by
    intro i
    have hdis : Disjoint (support hmax) (support (v i)) := by
      refine Finset.disjoint_left.mpr ?_
      intro j hjmax hjv
      have hjS : j ∈ S := support_subset_of_restrict S h hjmax
      have hjSc : j ∈ Sᶜ := hw_supp (hv_supp i hjv)
      exact (Finset.mem_compl.mp hjSc) hjS
    have hroc := roc_spec T s s hmax_sparse (hv_sparse i) hdis
    calc
      |⟪T hmax, T (v i)⟫_ℝ| ≤ roc T s s * ‖hmax‖ * ‖v i‖ := hroc
      _ ≤ roc T s s * ‖hmax‖ * (R * ‖hmax‖) := by
        refine mul_le_mul_of_nonneg_left (hv_norm i) ?_
        exact mul_nonneg (roc_nonneg T s s) (norm_nonneg hmax)
      _ = roc T s s * R * ‖hmax‖ ^ 2 := by ring
  have hTw : T w = ∑ i, coeff i • T (v i) := by
    rw [← hdecomp]
    simp [map_sum, map_smul]
  have hinner_eq : ⟪T hmax, T w⟫_ℝ =
      ∑ i, coeff i * ⟪T hmax, T (v i)⟫_ℝ := by
    rw [hTw, inner_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [real_inner_smul_right]
  calc
    |⟪T hmax, T w⟫_ℝ| = |∑ i, coeff i * ⟪T hmax, T (v i)⟫_ℝ| := by rw [hinner_eq]
    _ ≤ ∑ i, |coeff i * ⟪T hmax, T (v i)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, coeff i * |⟪T hmax, T (v i)⟫_ℝ| := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hcoeff_nonneg i)]
    _ ≤ ∑ i, coeff i * (roc T s s * R * ‖hmax‖ ^ 2) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact mul_le_mul_of_nonneg_left (hroc_each i) (hcoeff_nonneg i)
    _ = (∑ i, coeff i) * (roc T s s * R * ‖hmax‖ ^ 2) := by
      rw [← Finset.sum_mul]
    _ = roc T s s * R * ‖hmax‖ ^ 2 := by rw [hcoeff_sum, one_mul]

lemma lasso_residual_hat {n p : ℕ} (T : Vec p →L[ℝ] Vec n)
    (y ε : Vec n) (αstar αhat : Vec p)
    (hmodel : y = T αstar + ε) :
    y - T αhat = ε - T (αhat - αstar) := by
  rw [hmodel, map_sub]
  abel

lemma lasso_residual_star {n p : ℕ} (T : Vec p →L[ℝ] Vec n)
    (y ε : Vec n) (αstar : Vec p)
    (hmodel : y = T αstar + ε) :
    y - T αstar = ε := by
  rw [hmodel]
  abel

lemma lasso_minimizer_diff_le {n p : ℕ} (T : Vec p →L[ℝ] Vec n)
    (y ε : Vec n) (αstar αhat : Vec p) (lam : ℝ)
    (hmodel : y = T αstar + ε) (hmin : IsLassoMinimizer T y lam αhat) :
    (1 / 2 : ℝ) * (‖ε - T (αhat - αstar)‖ ^ 2 - ‖ε‖ ^ 2) ≤
      lam * (l1 αstar - l1 αhat) := by
  have h := hmin αstar
  unfold lassoObj at h
  rw [lasso_residual_hat T y ε αstar αhat hmodel,
    lasso_residual_star T y ε αstar hmodel] at h
  linarith

lemma lasso_duality_lower {n p : ℕ} (T : Vec p →L[ℝ] Vec n)
    (ε : Vec n) (h : Vec p) :
    -linf (T.adjoint ε) * l1 h ≤
      (1 / 2 : ℝ) * (‖ε - T h‖ ^ 2 - ‖ε‖ ^ 2) := by
  have hinner_eq : ⟪ε, T h⟫_ℝ = ⟪T.adjoint ε, h⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_left T h ε).symm
  have hinner : |⟪ε, T h⟫_ℝ| ≤ linf (T.adjoint ε) * l1 h := by
    rw [hinner_eq]
    exact abs_inner_le_linf_mul_l1 (T.adjoint ε) h
  have hnorm : (1 / 2 : ℝ) * (‖ε - T h‖ ^ 2 - ‖ε‖ ^ 2) =
      -⟪ε, T h⟫_ℝ + (1 / 2 : ℝ) * ‖T h‖ ^ 2 := by
    rw [norm_sub_sq_real]
    ring
  have hle_abs : ⟪ε, T h⟫_ℝ ≤ |⟪ε, T h⟫_ℝ| := le_abs_self _
  have hsq_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖T h‖ ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  rw [hnorm]
  linarith

lemma lasso_lemma2 {n p : ℕ} (T : Vec p →L[ℝ] Vec n)
    (y ε : Vec n) (αstar αhat : Vec p)
    {s : ℕ} {r lam : ℝ}
    (hp : 0 < p) (hs_pos : 0 < s) (hs_le : s ≤ p)
    (hα : sparse αstar s)
    (hmodel : y = T αstar + ε)
    (hmin : IsLassoMinimizer T y lam αhat)
    (hlam_pos : 0 < lam) (hr : 1 < r)
    (hconstraint : r * linf (T.adjoint ε) ≤ lam) :
    ∃ S : Finset (Fin p), IsTopSupport (αhat - αstar) S s ∧
      l1 ((αhat - αstar) - restrict S (αhat - αstar)) ≤
        (r + 1) / (r - 1) * l1 (restrict S (αhat - αstar)) ∧
      ((r + 1) * deltaPlus T (2 * s) < (3 * r - 1) * deltaMinus T (2 * s) →
        ‖restrict S (αhat - αstar)‖ ≤
          2 * lam * Real.sqrt (s : ℝ) * (r - 1) * (r + 1) / r /
            ((3 * r - 1) * deltaMinus T (2 * s) - (r + 1) * deltaPlus T (2 * s))) := by
  classical
  let h : Vec p := αhat - αstar
  let μ : ℝ := linf (T.adjoint ε)
  obtain ⟨S, hS0, hgap_trunc0⟩ :=
    lasso_truncation_le (αstar := αstar) (αhat := αhat) hs_le hα
  have hS : IsTopSupport h S s := by simpa [h] using hS0
  have hgap_trunc : l1 αstar - l1 αhat ≤
      l1 (restrict S h) - l1 (h - restrict S h) := by
    have hh := hgap_trunc0
    rw [restrict_compl_eq_sub] at hh
    simpa [h] using hh
  let hmax : Vec p := restrict S h
  let hminus : Vec p := h - restrict S h
  have hrm1 : 0 < r - 1 := by linarith
  have hsplit : l1 h = l1 hmax + l1 hminus := by
    have h0 := l1_restrict_add_compl S h
    rw [restrict_compl_eq_sub] at h0
    simpa [hmax, hminus] using h0
  have hobj := lasso_minimizer_diff_le T y ε αstar αhat lam hmodel hmin
  have hdual := lasso_duality_lower T ε h
  have hcomb : -μ * l1 h ≤ lam * (l1 αstar - l1 αhat) := by
    dsimp [μ]
    exact hdual.trans hobj
  have hcomb2 : -μ * (l1 hmax + l1 hminus) ≤
      lam * (l1 hmax - l1 hminus) := by
    have hleft : -μ * (l1 hmax + l1 hminus) = -μ * l1 h := by rw [hsplit]
    have hright : lam * (l1 αstar - l1 αhat) ≤ lam * (l1 hmax - l1 hminus) :=
      mul_le_mul_of_nonneg_left hgap_trunc (le_of_lt hlam_pos)
    linarith
  have hμle : μ ≤ lam / r := by
    rw [le_div_iff₀ (by linarith : 0 < r)]
    simpa [μ, mul_comm] using hconstraint
  have hratio_mul : (r - 1) * l1 hminus ≤ (r + 1) * l1 hmax := by
    have hAB_nonneg : 0 ≤ l1 hmax + l1 hminus :=
      add_nonneg (l1_nonneg hmax) (l1_nonneg hminus)
    have hneg : -(lam / r) ≤ -μ := by linarith
    have hstep1 : -(lam / r) * (l1 hmax + l1 hminus) ≤
        lam * (l1 hmax - l1 hminus) :=
      (mul_le_mul_of_nonneg_right hneg hAB_nonneg).trans hcomb2
    have hstep2 := div_le_div_of_nonneg_right hstep1 (le_of_lt hlam_pos)
    have hleft : (-(lam / r) * (l1 hmax + l1 hminus)) / lam =
        -(l1 hmax + l1 hminus) / r := by
      field_simp [ne_of_gt hlam_pos]
    have hright : (lam * (l1 hmax - l1 hminus)) / lam =
        l1 hmax - l1 hminus := by
      field_simp [ne_of_gt hlam_pos]
    rw [hleft, hright] at hstep2
    have hmul := mul_le_mul_of_nonneg_right hstep2 (le_of_lt (by linarith : (0 : ℝ) < r))
    have h1 : (-(l1 hmax + l1 hminus) / r) * r = -(l1 hmax + l1 hminus) := by
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < r)]
    have h2 : (l1 hmax - l1 hminus) * r = r * (l1 hmax - l1 hminus) := by ring
    linarith
  have hminus_l1_le : l1 hminus ≤ (r + 1) / (r - 1) * l1 hmax := by
    have h1 : l1 hminus ≤ ((r + 1) * l1 hmax) / (r - 1) := by
      rw [le_div_iff₀ hrm1]
      linarith
    calc
      l1 hminus ≤ ((r + 1) * l1 hmax) / (r - 1) := h1
      _ = (r + 1) / (r - 1) * l1 hmax := by ring
  have hcross := cross_bound_cai_zhang T h hs_pos hr hS hminus_l1_le
  have hkkt := lasso_kkt T y hp (le_of_lt hlam_pos) hmin
  have hkkt_h : linf (T.adjoint (T h)) ≤ lam + μ := by
    have hsplit_adj : T.adjoint (T h) = T.adjoint ε - T.adjoint (y - T αhat) := by
      have hres := lasso_residual_hat T y ε αstar αhat hmodel
      have hrhs : T.adjoint (y - T αhat) = T.adjoint ε - T.adjoint (T h) := by
        rw [hres, map_sub]
      calc
        T.adjoint (T h) = T.adjoint ε - (T.adjoint ε - T.adjoint (T h)) := by abel
        _ = T.adjoint ε - T.adjoint (y - T αhat) := by rw [hrhs]
    rw [hsplit_adj]
    calc
      linf (T.adjoint ε - T.adjoint (y - T αhat))
          ≤ linf (T.adjoint ε) + linf (T.adjoint (y - T αhat)) := linf_sub_le _ _
      _ ≤ μ + lam := add_le_add le_rfl hkkt
      _ = lam + μ := by ring
  have hmax_sparse : sparse hmax s := by
    simpa [hmax, hS.1] using sparse_restrict S h
  have hmax_sparse2 : sparse hmax (2 * s) := sparse_of_le (by omega) hmax_sparse
  have hroc := roc_riplemma T hp hs_pos hs_pos
  have hroc' : roc T s s ≤
      (deltaPlus T (2 * s) - deltaMinus T (2 * s)) / 2 := by
    simpa [two_mul] using hroc
  let dMinus : ℝ := deltaMinus T (2 * s)
  let dPlus : ℝ := deltaPlus T (2 * s)
  have hinner_eq : ⟪T.adjoint (T h), hmax⟫_ℝ = ⟪T h, T hmax⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left T hmax (T h)
  have hdecomp_h : h = hmax + hminus := by
    simp [hmax, hminus]
  have hinner_expand : ⟪T h, T hmax⟫_ℝ =
      ‖T hmax‖ ^ 2 + ⟪T hminus, T hmax⟫_ℝ := by
    rw [hdecomp_h, map_add, inner_add_left, real_inner_self_eq_norm_sq]
  have hnorm_lower : dMinus * ‖hmax‖ ^ 2 ≤ ‖T hmax‖ ^ 2 := by
    dsimp [dMinus]
    exact deltaMinus_spec T (2 * s) hmax_sparse2
  have hcross_swap : |⟪T hminus, T hmax⟫_ℝ| ≤ roc T s s * ((r + 1) / (r - 1)) * ‖hmax‖ ^ 2 := by
    have hcross' : |⟪T hmax, T hminus⟫_ℝ| ≤
        roc T s s * ((r + 1) / (r - 1)) * ‖hmax‖ ^ 2 := by
      simpa [hmax, hminus] using hcross
    have hcomm : ⟪T hminus, T hmax⟫_ℝ = ⟪T hmax, T hminus⟫_ℝ :=
      real_inner_comm (T hmax) (T hminus)
    rw [hcomm]
    exact hcross'
  have hinner_lower : dMinus * ‖hmax‖ ^ 2 -
      roc T s s * ((r + 1) / (r - 1)) * ‖hmax‖ ^ 2 ≤
      ⟪T.adjoint (T h), hmax⟫_ℝ := by
    have hneg_abs := neg_abs_le (⟪T hminus, T hmax⟫_ℝ)
    calc
      dMinus * ‖hmax‖ ^ 2 -
          roc T s s * ((r + 1) / (r - 1)) * ‖hmax‖ ^ 2
          ≤ dMinus * ‖hmax‖ ^ 2 - |⟪T hminus, T hmax⟫_ℝ| := by linarith
      _ ≤ dMinus * ‖hmax‖ ^ 2 + ⟪T hminus, T hmax⟫_ℝ := by linarith
      _ ≤ ‖T hmax‖ ^ 2 + ⟪T hminus, T hmax⟫_ℝ := by linarith
      _ = ⟪T h, T hmax⟫_ℝ := hinner_expand.symm
      _ = ⟪T.adjoint (T h), hmax⟫_ℝ := hinner_eq.symm
  have hR_nonneg : 0 ≤ (r + 1) / (r - 1) :=
    div_nonneg (by linarith) (le_of_lt hrm1)
  have hcross_roc : |⟪T hminus, T hmax⟫_ℝ| ≤
      ((dPlus - dMinus) / 2) * ((r + 1) / (r - 1)) * ‖hmax‖ ^ 2 := by
    have hinner_roc : |⟪T hminus, T hmax⟫_ℝ| ≤
        roc T s s * ((r + 1) / (r - 1)) * ‖hmax‖ ^ 2 := hcross_swap
    have hroc_factor : roc T s s ≤ (dPlus - dMinus) / 2 := by
      simpa [dPlus, dMinus] using hroc'
    calc
      |⟪T hminus, T hmax⟫_ℝ|
          ≤ roc T s s * ((r + 1) / (r - 1)) * ‖hmax‖ ^ 2 := hinner_roc
      _ ≤ ((dPlus - dMinus) / 2) * ((r + 1) / (r - 1)) * ‖hmax‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hroc_factor hR_nonneg) (sq_nonneg _)
  let den : ℝ := (3 * r - 1) * dMinus - (r + 1) * dPlus
  let D : ℝ := den / (2 * (r - 1))
  have hlower_D : D * ‖hmax‖ ^ 2 ≤ ⟪T.adjoint (T h), hmax⟫_ℝ := by
    have halgebra : D * ‖hmax‖ ^ 2 =
        dMinus * ‖hmax‖ ^ 2 -
          ((dPlus - dMinus) / 2) * ((r + 1) / (r - 1)) * ‖hmax‖ ^ 2 := by
      dsimp [D, den]
      field_simp [ne_of_gt hrm1]
      ring
    calc
      D * ‖hmax‖ ^ 2 =
          dMinus * ‖hmax‖ ^ 2 -
            ((dPlus - dMinus) / 2) * ((r + 1) / (r - 1)) * ‖hmax‖ ^ 2 := halgebra
      _ ≤ dMinus * ‖hmax‖ ^ 2 - |⟪T hminus, T hmax⟫_ℝ| :=
          sub_le_sub_left hcross_roc _
      _ ≤ dMinus * ‖hmax‖ ^ 2 + ⟪T hminus, T hmax⟫_ℝ := by
          linarith [neg_abs_le (⟪T hminus, T hmax⟫_ℝ)]
      _ ≤ ‖T hmax‖ ^ 2 + ⟪T hminus, T hmax⟫_ℝ := by linarith [hnorm_lower]
      _ = ⟪T h, T hmax⟫_ℝ := hinner_expand.symm
      _ = ⟪T.adjoint (T h), hmax⟫_ℝ := hinner_eq.symm
  have hupper : ⟪T.adjoint (T h), hmax⟫_ℝ ≤
      (lam + μ) * Real.sqrt (s : ℝ) * ‖hmax‖ := by
    have h1 : ⟪T.adjoint (T h), hmax⟫_ℝ ≤ |⟪T.adjoint (T h), hmax⟫_ℝ| :=
      le_abs_self _
    have h2 := abs_inner_le_linf_mul_l1 (T.adjoint (T h)) hmax
    have h3 : linf (T.adjoint (T h)) * l1 hmax ≤
        (lam + μ) * (Real.sqrt (s : ℝ) * ‖hmax‖) := by
      exact mul_le_mul hkkt_h (l1_le_sqrt_mul_norm hmax_sparse)
        (l1_nonneg hmax) (add_nonneg (le_of_lt hlam_pos) (linf_nonneg _))
    calc
      ⟪T.adjoint (T h), hmax⟫_ℝ ≤ |⟪T.adjoint (T h), hmax⟫_ℝ| := h1
      _ ≤ linf (T.adjoint (T h)) * l1 hmax := h2
      _ ≤ (lam + μ) * (Real.sqrt (s : ℝ) * ‖hmax‖) := h3
      _ = (lam + μ) * Real.sqrt (s : ℝ) * ‖hmax‖ := by ring
  refine ⟨S, hS0, by simpa [h, hminus, hmax] using hminus_l1_le, ?_⟩
  intro hrip
  have hriple : (r + 1) * dPlus < (3 * r - 1) * dMinus := by
    simpa [dPlus, dMinus] using hrip
  have hden_pos : 0 < den := by
    dsimp [den]
    linarith
  have hD_pos : 0 < D := by
    dsimp [D]
    exact div_pos hden_pos (by linarith)
  have hDX : D * ‖hmax‖ ^ 2 ≤
      (lam + μ) * Real.sqrt (s : ℝ) * ‖hmax‖ :=
    hlower_D.trans hupper
  by_cases hX0 : ‖hmax‖ = 0
  · rw [hX0]
    have hnum_nonneg : 0 ≤
        2 * lam * Real.sqrt (s : ℝ) * (r - 1) * (r + 1) / r := by positivity
    exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
  · have hXpos : 0 < ‖hmax‖ := lt_of_le_of_ne (norm_nonneg hmax) (Ne.symm hX0)
    have hDX' : (‖hmax‖) * (D * ‖hmax‖) ≤
        (‖hmax‖) * ((lam + μ) * Real.sqrt (s : ℝ)) := by
      calc
        ‖hmax‖ * (D * ‖hmax‖) = D * ‖hmax‖ ^ 2 := by ring
        _ ≤ (lam + μ) * Real.sqrt (s : ℝ) * ‖hmax‖ := hDX
        _ = ‖hmax‖ * ((lam + μ) * Real.sqrt (s : ℝ)) := by ring
    have hle : D * ‖hmax‖ ≤ (lam + μ) * Real.sqrt (s : ℝ) :=
      (mul_le_mul_iff_right₀ hXpos).mp hDX'
    have hXle : ‖hmax‖ ≤ ((lam + μ) * Real.sqrt (s : ℝ)) / D :=
      (le_div_iff₀ hD_pos).mpr (by simpa [mul_comm] using hle)
    have hμle2 : μ ≤ lam / r := hμle
    have hlam_mu : lam + μ ≤ lam * (r + 1) / r := by
      calc
        lam + μ ≤ lam + lam / r := by linarith
        _ = lam * (r + 1) / r := by
          field_simp [ne_of_gt (by linarith : (0 : ℝ) < r)]
    have hUle : (lam + μ) * Real.sqrt (s : ℝ) ≤
        (lam * (r + 1) / r) * Real.sqrt (s : ℝ) :=
      mul_le_mul_of_nonneg_right hlam_mu (Real.sqrt_nonneg _)
    have hfinal_alg : ((lam * (r + 1) / r) * Real.sqrt (s : ℝ)) / D =
        2 * lam * Real.sqrt (s : ℝ) * (r - 1) * (r + 1) / r / den := by
      dsimp [D]
      field_simp [ne_of_gt hden_pos, ne_of_gt (by linarith : (0 : ℝ) < r),
        ne_of_gt hrm1]
    calc
      ‖hmax‖ ≤ ((lam + μ) * Real.sqrt (s : ℝ)) / D := hXle
      _ ≤ ((lam * (r + 1) / r) * Real.sqrt (s : ℝ)) / D :=
        div_le_div_of_nonneg_right hUle (le_of_lt hD_pos)
      _ = 2 * lam * Real.sqrt (s : ℝ) * (r - 1) * (r + 1) / r / den := hfinal_alg
      _ = 2 * lam * Real.sqrt (s : ℝ) * (r - 1) * (r + 1) / r /
          ((3 * r - 1) * deltaMinus T (2 * s) - (r + 1) * deltaPlus T (2 * s)) := by
        dsimp [den, dMinus, dPlus]

lemma PD_apply_eq_smul_Dhat {n p : ℕ} (Z : Mat n p) (D : Vec n)
    (hDhat : Dhat Z D ≠ 0) (v : Vec n) :
    PD Z D v = (⟪Dhat Z D, v⟫_ℝ / ‖Dhat Z D‖ ^ 2) • Dhat Z D := by
  classical
  let w : Vec n := Dhat Z D
  let c : ℝ := ⟪w, v⟫_ℝ / ‖w‖ ^ 2
  have hwnorm_ne : ‖w‖ ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (by simpa [w] using hDhat))
  have hmem : c • w ∈ Submodule.span ℝ ({w} : Set (Vec n)) :=
    Submodule.smul_mem _ c (Submodule.subset_span (by simp))
  have horth : v - c • w ∈ (Submodule.span ℝ ({w} : Set (Vec n)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hcw : c * ‖w‖ ^ 2 = ⟪w, v⟫_ℝ := by
      dsimp [c]
      exact div_mul_cancel₀ _ hwnorm_ne
    calc
      a * ⟪w, v⟫_ℝ - c * (a * ‖w‖ ^ 2) =
          a * (⟪w, v⟫_ℝ - c * ‖w‖ ^ 2) := by ring
      _ = 0 := by rw [hcw, sub_self, mul_zero]
  have hproj := Submodule.eq_starProjection_of_mem_orthogonal
    (K := Submodule.span ℝ ({w} : Set (Vec n))) hmem horth
  simpa [PD, w, c] using hproj

lemma sisViveObj_eq_lasso_add {n p : ℕ} (Z : Mat n p) (D Y : Vec n) (lam : ℝ)
    (hDhat : Dhat Z D ≠ 0) (α : Vec p) (β : ℝ) :
    sisViveObj Z D Y lam α β =
      lassoObj (PDperp_Z Z D) (PDperp Z D (PZ Z Y)) lam α +
      (1 / 2 : ℝ) * ((⟪Dhat Z D, PZ Z Y - matCLM Z α⟫_ℝ / ‖Dhat Z D‖ ^ 2 - β) ^ 2 *
        ‖Dhat Z D‖ ^ 2) := by
  classical
  let w : Vec n := Dhat Z D
  let u : Vec n := PZ Z Y - matCLM Z α
  let c : ℝ := ⟪w, u⟫_ℝ / ‖w‖ ^ 2
  have hPZres : PZ Z (Y - matCLM Z α - β • D) = u - β • w := by
    rw [PZ_sisVive_residual Z D Y α β]
  have hPD : PD Z D (u - β • w) = (c - β) • w := by
    have hcu : PD Z D u = c • w := by
      dsimp [c, w, u]
      exact PD_apply_eq_smul_Dhat Z D hDhat (PZ Z Y - matCLM Z α)
    have hbw : PD Z D (β • w) = β • w := by
      rw [map_smul]
      simpa [w] using congrArg (fun x : Vec n => β • x) (PD_Dhat Z D)
    calc
      PD Z D (u - β • w) = PD Z D u - PD Z D (β • w) := by rw [map_sub]
      _ = c • w - β • w := by rw [hcu, hbw]
      _ = (c - β) • w := by rw [sub_smul]
  have hPDperp : PDperp Z D (u - β • w) =
      PDperp Z D (PZ Z Y) - PDperp_Z Z D α := by
    calc
      PDperp Z D (u - β • w) = PDperp Z D u - PDperp Z D (β • w) := by rw [map_sub]
      _ = PDperp Z D u := by
        have hzero : PDperp Z D (β • w) = 0 := by
          rw [map_smul]
          simpa [w] using congrArg (fun x : Vec n => β • x) (PDperp_Dhat Z D)
        rw [hzero, sub_zero]
      _ = PDperp Z D (PZ Z Y - matCLM Z α) := rfl
      _ = PDperp Z D (PZ Z Y) - PDperp_Z Z D α := by
        rw [map_sub]
        rfl
  have hnorm_smul : ‖(c - β) • w‖ ^ 2 = (c - β) ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsplit := norm_sq_split_PD Z D (u - β • w)
  unfold sisViveObj lassoObj
  rw [hPZres, hsplit, hPD, hPDperp, hnorm_smul]
  dsimp [c, w, u]
  ring

lemma sisVive_minimizer_is_lasso {n p : ℕ} (Z : Mat n p) (D Y : Vec n) (lam : ℝ)
    {αhat : Vec p} {βhat : ℝ} (hDhat : Dhat Z D ≠ 0)
    (hmin : IsSisViveMinimizer Z D Y lam αhat βhat) :
    IsLassoMinimizer (PDperp_Z Z D) (PDperp Z D (PZ Z Y)) lam αhat := by
  intro α
  let cα : ℝ := ⟪Dhat Z D, PZ Z Y - matCLM Z α⟫_ℝ / ‖Dhat Z D‖ ^ 2
  have hle := hmin α cα
  have hhat := sisViveObj_eq_lasso_add Z D Y lam hDhat αhat βhat
  have hα := sisViveObj_eq_lasso_add Z D Y lam hDhat α cα
  have hc_zero : (1 / 2 : ℝ) *
      ((⟪Dhat Z D, PZ Z Y - matCLM Z α⟫_ℝ / ‖Dhat Z D‖ ^ 2 - cα) ^ 2 *
        ‖Dhat Z D‖ ^ 2) = 0 := by
    dsimp [cα]
    ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) *
      ((⟪Dhat Z D, PZ Z Y - matCLM Z αhat⟫_ℝ / ‖Dhat Z D‖ ^ 2 - βhat) ^ 2 *
        ‖Dhat Z D‖ ^ 2) := by positivity
  rw [hα, hc_zero, add_zero] at hle
  rw [hhat] at hle
  linarith

lemma sisVive_beta_eq_step2 {n p : ℕ} (Z : Mat n p) (D Y : Vec n) (lam : ℝ)
    {αhat : Vec p} {βhat : ℝ} (hDhat : Dhat Z D ≠ 0)
    (hmin : IsSisViveMinimizer Z D Y lam αhat βhat) :
    βhat = ⟪Dhat Z D, PZ Z Y - matCLM Z αhat⟫_ℝ / ‖Dhat Z D‖ ^ 2 := by
  let c : ℝ := ⟪Dhat Z D, PZ Z Y - matCLM Z αhat⟫_ℝ / ‖Dhat Z D‖ ^ 2
  have hle := hmin αhat c
  have hhat := sisViveObj_eq_lasso_add Z D Y lam hDhat αhat βhat
  have hc := sisViveObj_eq_lasso_add Z D Y lam hDhat αhat c
  have hc_zero : (1 / 2 : ℝ) *
      ((⟪Dhat Z D, PZ Z Y - matCLM Z αhat⟫_ℝ / ‖Dhat Z D‖ ^ 2 - c) ^ 2 *
        ‖Dhat Z D‖ ^ 2) = 0 := by
    dsimp [c]
    ring
  rw [hc, hc_zero, add_zero] at hle
  rw [hhat] at hle
  have hnonneg : 0 ≤ (1 / 2 : ℝ) *
      ((⟪Dhat Z D, PZ Z Y - matCLM Z αhat⟫_ℝ / ‖Dhat Z D‖ ^ 2 - βhat) ^ 2 *
        ‖Dhat Z D‖ ^ 2) := by positivity
  have hzero : (1 / 2 : ℝ) *
      ((⟪Dhat Z D, PZ Z Y - matCLM Z αhat⟫_ℝ / ‖Dhat Z D‖ ^ 2 - βhat) ^ 2 *
        ‖Dhat Z D‖ ^ 2) = 0 := le_antisymm (by linarith) hnonneg
  have hprod : (⟪Dhat Z D, PZ Z Y - matCLM Z αhat⟫_ℝ / ‖Dhat Z D‖ ^ 2 - βhat) ^ 2 *
      ‖Dhat Z D‖ ^ 2 = 0 := by linarith
  have hDnorm : ‖Dhat Z D‖ ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hDhat)
  have hsq : (⟪Dhat Z D, PZ Z Y - matCLM Z αhat⟫_ℝ / ‖Dhat Z D‖ ^ 2 - βhat) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · exact (hDnorm h).elim
  have heq : ⟪Dhat Z D, PZ Z Y - matCLM Z αhat⟫_ℝ / ‖Dhat Z D‖ ^ 2 = βhat := by
    have := sq_eq_zero_iff.mp hsq
    linarith
  exact heq.symm

lemma sisVive_beta_eq_raw {n p : ℕ} (Z : Mat n p) (D Y : Vec n) (lam : ℝ)
    {αhat : Vec p} {βhat : ℝ} (hDhat : Dhat Z D ≠ 0)
    (hmin : IsSisViveMinimizer Z D Y lam αhat βhat) :
    βhat = ⟪Dhat Z D, Y - matCLM Z αhat⟫_ℝ / ‖Dhat Z D‖ ^ 2 := by
  have hstep := sisVive_beta_eq_step2 Z D Y lam hDhat hmin
  have hPZeq : ⟪Dhat Z D, PZ Z Y⟫_ℝ = ⟪Dhat Z D, Y⟫_ℝ := by
    have h1 := PZ_inner Z (Dhat Z D) Y
    rw [PZ_of_mem Z (Dhat_mem_colSpace Z D)] at h1
    exact h1.symm
  have hsub : ⟪Dhat Z D, PZ Z Y - matCLM Z αhat⟫_ℝ =
      ⟪Dhat Z D, Y - matCLM Z αhat⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right, hPZeq]
  rw [hstep, hsub]

lemma norm_le_sqrt_deltaPlus {n p : ℕ} (T : Vec p →L[ℝ] Vec n) {k : ℕ} {x : Vec p}
    (hp : 0 < p) (hk : 0 < k) (hx : sparse x k) :
    ‖T x‖ ≤ Real.sqrt (deltaPlus T k) * ‖x‖ := by
  have hspec := deltaPlus_spec T k hx
  have hδ := deltaPlus_nonneg T hp hk
  have hsq : ‖T x‖ ^ 2 ≤ (Real.sqrt (deltaPlus T k) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hδ]
    exact hspec
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

lemma deltaPlus_PDperp_Z_le {n p : ℕ} (Z : Mat n p) (D : Vec n) {k : ℕ}
    (hp : 0 < p) (hk : 0 < k) :
    deltaPlus (PDperp_Z Z D) k ≤ deltaPlus (matCLM Z) k := by
  refine deltaPlus_le_of_bound (PDperp_Z Z D) hp hk ?_
  intro x hx
  have hsplit := PDperp_Z_norm_sq Z D x
  have hnonneg : 0 ≤ ‖PD_Z Z D x‖ ^ 2 := sq_nonneg _
  calc
    ‖PDperp_Z Z D x‖ ^ 2 ≤ ‖matCLM Z x‖ ^ 2 := by linarith
    _ ≤ deltaPlus (matCLM Z) k * ‖x‖ ^ 2 := deltaPlus_spec (matCLM Z) k hx

lemma deltaMinus_PDperp_Z_ge {n p : ℕ} (Z : Mat n p) (D : Vec n) {k : ℕ}
    (hp : 0 < p) (hk : 0 < k) :
    deltaMinus (matCLM Z) k - deltaPlus (PD_Z Z D) k ≤
      deltaMinus (PDperp_Z Z D) k := by
  refine deltaMinus_lower_of_bound (PDperp_Z Z D) hp hk ?_
  intro x hx
  have hsplit := PDperp_Z_norm_sq Z D x
  have hlow := deltaMinus_spec (matCLM Z) k hx
  have hup := deltaPlus_spec (PD_Z Z D) k hx
  have hcalc : (deltaMinus (matCLM Z) k - deltaPlus (PD_Z Z D) k) * ‖x‖ ^ 2 =
      deltaMinus (matCLM Z) k * ‖x‖ ^ 2 - deltaPlus (PD_Z Z D) k * ‖x‖ ^ 2 := by ring
  rw [hcalc]
  linarith

lemma lasso_lemma2_r3 {n p : ℕ} (T : Vec p →L[ℝ] Vec n)
    (y ε : Vec n) (αstar αhat : Vec p) {s : ℕ} {lam : ℝ}
    (hp : 0 < p) (hs_pos : 0 < s) (hs_le : s ≤ p)
    (hα : sparse αstar s)
    (hmodel : y = T αstar + ε)
    (hmin : IsLassoMinimizer T y lam αhat)
    (hlam_pos : 0 < lam)
    (hconstraint : 3 * linf (T.adjoint ε) ≤ lam)
    (hRIP : deltaPlus T (2 * s) < 2 * deltaMinus T (2 * s)) :
    ∃ S : Finset (Fin p), IsTopSupport (αhat - αstar) S s ∧
      l1 ((αhat - αstar) - restrict S (αhat - αstar)) ≤
        2 * l1 (restrict S (αhat - αstar)) ∧
      ‖restrict S (αhat - αstar)‖ ≤
        (4 / 3 * lam * Real.sqrt (s : ℝ)) /
          (2 * deltaMinus T (2 * s) - deltaPlus T (2 * s)) := by
  obtain ⟨S, hS, hgap, hhead⟩ :=
    lasso_lemma2 T y ε αstar αhat hp hs_pos hs_le hα hmodel hmin hlam_pos
      (by norm_num : (1 : ℝ) < 3) hconstraint
  have hgap2 : l1 ((αhat - αstar) - restrict S (αhat - αstar)) ≤
      2 * l1 (restrict S (αhat - αstar)) := by
    norm_num at hgap ⊢
    exact hgap
  refine ⟨S, hS, hgap2, ?_⟩
  have hrip3 : (3 + 1 : ℝ) * deltaPlus T (2 * s) <
      (3 * 3 - 1 : ℝ) * deltaMinus T (2 * s) := by
    norm_num
    linarith
  have hbound := hhead hrip3
  have hdenpos : 0 < 2 * deltaMinus T (2 * s) - deltaPlus T (2 * s) := by linarith
  have hden1 : (3 * 3 - 1 : ℝ) * deltaMinus T (2 * s) - (3 + 1) * deltaPlus T (2 * s) =
      4 * (2 * deltaMinus T (2 * s) - deltaPlus T (2 * s)) := by ring
  have heq : 2 * lam * Real.sqrt (s : ℝ) * (3 - 1) * (3 + 1) / 3 /
      (4 * (2 * deltaMinus T (2 * s) - deltaPlus T (2 * s))) =
      (4 / 3 * lam * Real.sqrt (s : ℝ)) /
        (2 * deltaMinus T (2 * s) - deltaPlus T (2 * s)) := by
    field_simp [ne_of_gt hdenpos]
    ring
  rw [hden1] at hbound
  rwa [heq] at hbound

lemma projection_bound_of_gap2 {n p : ℕ} (Z : Mat n p) (D : Vec n) (h : Vec p)
    {S : Finset (Fin p)} {s : ℕ}
    (hp : 0 < p) (hs_pos : 0 < s) (hS : IsTopSupport h S s)
    (hgap : l1 (h - restrict S h) ≤ 2 * l1 (restrict S h)) :
    ‖PD_Z Z D h‖ ≤ Real.sqrt (5 * deltaPlus (PD_Z Z D) (2 * s)) * ‖restrict S h‖ := by
  classical
  let T : Vec p →L[ℝ] Vec n := PD_Z Z D
  let hmax : Vec p := restrict S h
  let w : Vec p := h - restrict S h
  have hmax_sparse : sparse hmax s := by
    simpa [hmax, hS.1] using sparse_restrict S h
  have hmax_sparse2 : sparse hmax (2 * s) := sparse_of_le (by omega) hmax_sparse
  have hw_supp : support w ⊆ Sᶜ := by
    have hw_eq : w = restrict Sᶜ h := by rw [restrict_compl_eq_sub]
    rw [hw_eq]
    exact support_subset_of_restrict Sᶜ h
  have hlinf_w : linf w ≤ l1 hmax / (s : ℝ) := by
    simpa [w, hmax] using linf_restrict_compl_le hs_pos hS
  have hl1w_le : l1 w ≤ 2 * l1 hmax := by
    simpa [w, hmax] using hgap
  have hdiv_nonneg : 0 ≤ l1 hmax / (s : ℝ) :=
    div_nonneg (l1_nonneg hmax) (Nat.cast_nonneg s)
  obtain ⟨N, coeff, v, hcoeff_nonneg, hcoeff_sum, hdecomp, hv_sparse,
      hv_supp, hv_l1, hv_linf⟩ := cai_zhang_2014_lemma_1_1 w hs_pos
  have hlinf_vi : ∀ i : Fin N, linf (v i) ≤ 2 * (l1 hmax / (s : ℝ)) := by
    intro i
    refine (hv_linf i).trans (max_le ?_ ?_)
    · have hmul : l1 hmax / (s : ℝ) ≤ 2 * (l1 hmax / (s : ℝ)) := by
        have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hdiv_nonneg
        simpa using this
      exact hlinf_w.trans hmul
    · have hdiv := div_le_div_of_nonneg_right hl1w_le (Nat.cast_nonneg s)
      calc
        l1 w / (s : ℝ) ≤ (2 * l1 hmax) / (s : ℝ) := hdiv
        _ = 2 * (l1 hmax / (s : ℝ)) := by ring
  have hcard_sq := l1_sq_le_card_mul_norm_sq hmax S (support_subset_of_restrict S h)
  rw [hS.1] at hcard_sq
  have hdiv_sq : (l1 hmax) ^ 2 / (s : ℝ) ≤ ‖hmax‖ ^ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hs_pos)]
    linarith
  have hnorm_vi_sq : ∀ i : Fin N, ‖v i‖ ^ 2 ≤ 4 * ‖hmax‖ ^ 2 := by
    intro i
    have h1 := l2_sq_le_l1_mul_linf (v i)
    have hl1vi : l1 (v i) ≤ 2 * l1 hmax := by
      rw [hv_l1 i]
      exact hl1w_le
    have h2 : l1 (v i) * linf (v i) ≤
        (2 * l1 hmax) * (2 * (l1 hmax / (s : ℝ))) := by
      exact mul_le_mul hl1vi (hlinf_vi i) (linf_nonneg _)
        (mul_nonneg (by norm_num) (l1_nonneg hmax))
    have hprod : (2 * l1 hmax) * (2 * (l1 hmax / (s : ℝ))) =
        4 * ((l1 hmax) ^ 2 / (s : ℝ)) := by
      field_simp [ne_of_gt (Nat.cast_pos.mpr hs_pos)]
      ring
    calc
      ‖v i‖ ^ 2 ≤ l1 (v i) * linf (v i) := h1
      _ ≤ (2 * l1 hmax) * (2 * (l1 hmax / (s : ℝ))) := h2
      _ = 4 * ((l1 hmax) ^ 2 / (s : ℝ)) := hprod
      _ ≤ 4 * ‖hmax‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv_sq (by norm_num)
  have hδ : 0 ≤ deltaPlus T (2 * s) := deltaPlus_nonneg T hp (by omega)
  have h5δ : 0 ≤ 5 * deltaPlus T (2 * s) := mul_nonneg (by norm_num) hδ
  have hPDi : ∀ i : Fin N, ‖T (hmax + v i)‖ ≤
      Real.sqrt (5 * deltaPlus T (2 * s)) * ‖hmax‖ := by
    intro i
    have hdis : Disjoint (support hmax) (support (v i)) := by
      refine Finset.disjoint_left.mpr ?_
      intro j hjmax hjv
      have hjS : j ∈ S := support_subset_of_restrict S h hjmax
      have hjSc : j ∈ Sᶜ := hw_supp (hv_supp i hjv)
      exact (Finset.mem_compl.mp hjSc) hjS
    have hnorm_add : ‖hmax + v i‖ ^ 2 = ‖hmax‖ ^ 2 + ‖v i‖ ^ 2 := by
      rw [norm_add_sq_real, disjoint_support_inner_eq_zero hdis]
      ring
    have hsum_sq : ‖hmax + v i‖ ^ 2 ≤ 5 * ‖hmax‖ ^ 2 := by
      linarith [hnorm_vi_sq i]
    have hsparse_sum : sparse (hmax + v i) (2 * s) := by
      simpa [two_mul] using sparse_add hmax_sparse (hv_sparse i)
    have hspec := deltaPlus_spec T (2 * s) hsparse_sum
    have hsq : ‖T (hmax + v i)‖ ^ 2 ≤
        (Real.sqrt (5 * deltaPlus T (2 * s)) * ‖hmax‖) ^ 2 := by
      calc
        ‖T (hmax + v i)‖ ^ 2 ≤ deltaPlus T (2 * s) * ‖hmax + v i‖ ^ 2 := hspec
        _ ≤ deltaPlus T (2 * s) * (5 * ‖hmax‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_sq hδ
        _ = (Real.sqrt (5 * deltaPlus T (2 * s)) * ‖hmax‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h5δ]
          ring
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg hmax))
  have hsum_eq : ∑ i, coeff i • (hmax + v i) = h := by
    calc
      ∑ i, coeff i • (hmax + v i) =
          ∑ i, (coeff i • hmax + coeff i • v i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [smul_add]
      _ = (∑ i, coeff i • hmax) + ∑ i, coeff i • v i := Finset.sum_add_distrib
      _ = (∑ i, coeff i) • hmax + w := by rw [← Finset.sum_smul, hdecomp]
      _ = hmax + w := by rw [hcoeff_sum, one_smul]
      _ = h := by simp [hmax, w]
  have hPD_sum : T h = ∑ i, coeff i • T (hmax + v i) := by
    rw [← hsum_eq]
    change T (∑ i, coeff i • (hmax + v i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact map_smul T (coeff i) (hmax + v i)
  calc
    ‖T h‖ = ‖∑ i, coeff i • T (hmax + v i)‖ := by rw [hPD_sum]
    _ ≤ ∑ i, ‖coeff i • T (hmax + v i)‖ := norm_sum_le _ _
    _ = ∑ i, |coeff i| * ‖T (hmax + v i)‖ := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
    _ = ∑ i, coeff i * ‖T (hmax + v i)‖ := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [abs_of_nonneg (hcoeff_nonneg i)]
    _ ≤ ∑ i, coeff i * (Real.sqrt (5 * deltaPlus T (2 * s)) * ‖hmax‖) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact mul_le_mul_of_nonneg_left (hPDi i) (hcoeff_nonneg i)
    _ = (∑ i, coeff i) * (Real.sqrt (5 * deltaPlus T (2 * s)) * ‖hmax‖) := by
      rw [← Finset.sum_mul]
    _ = Real.sqrt (5 * deltaPlus T (2 * s)) * ‖hmax‖ := by
      rw [hcoeff_sum, one_mul]


lemma PDperp_PZ_model_eq {n p : ℕ} (Z : Mat n p) (D Y : Vec n)
    (αstar : Vec p) (βstar : ℝ) (ε : Vec n)
    (hmodel : Y = matCLM Z αstar + βstar • D + ε) :
    PDperp Z D (PZ Z Y) =
      PDperp_Z Z D αstar + PDperp Z D (PZ Z ε) := by
  have hPZ : PZ Z Y = (matCLM Z αstar + βstar • Dhat Z D) + PZ Z ε := by
    rw [hmodel, PZ_add, PZ_add, PZ_matCLM, PZ_smul]
    rfl
  calc
    PDperp Z D (PZ Z Y)
        = PDperp Z D ((matCLM Z αstar + βstar • Dhat Z D) + PZ Z ε) := by
          rw [hPZ]
    _ = PDperp Z D (matCLM Z αstar + βstar • Dhat Z D) +
          PDperp Z D (PZ Z ε) := by rw [map_add]
    _ = (PDperp Z D (matCLM Z αstar) + PDperp Z D (βstar • Dhat Z D)) +
          PDperp Z D (PZ Z ε) := by rw [map_add]
    _ = (PDperp Z D (matCLM Z αstar) + 0) + PDperp Z D (PZ Z ε) := by
          rw [map_smul, PDperp_Dhat, smul_zero]
    _ = PDperp_Z Z D αstar + PDperp Z D (PZ Z ε) := by
          rw [add_zero]
          rfl

lemma RIP_gap_of_gap2 {n p : ℕ} (Z : Mat n p) (D : Vec n) {s : ℕ}
    (hp : 0 < p) (hs_pos : 0 < s)
    (hgap : deltaPlus (matCLM Z) (2 * s) +
      2 * deltaPlus (PD_Z Z D) (2 * s) < 2 * deltaMinus (matCLM Z) (2 * s)) :
    deltaPlus (PDperp_Z Z D) (2 * s) <
      2 * deltaMinus (PDperp_Z Z D) (2 * s) := by
  have hk : 0 < 2 * s := by omega
  have hplus := deltaPlus_PDperp_Z_le Z D (k := 2 * s) hp hk
  have hminus := deltaMinus_PDperp_Z_ge Z D (k := 2 * s) hp hk
  linarith

lemma PD_Z_bound_of_lasso_bound {n p : ℕ} (Z : Mat n p) (D : Vec n) (h : Vec p)
    {S : Finset (Fin p)} {s : ℕ} {lam : ℝ}
    (hp : 0 < p) (hs_pos : 0 < s) (hlam_pos : 0 < lam)
    (hS : IsTopSupport h S s)
    (hgapL1 : l1 (h - restrict S h) ≤ 2 * l1 (restrict S h))
    (hmainGap : deltaPlus (matCLM Z) (2 * s) +
      2 * deltaPlus (PD_Z Z D) (2 * s) < 2 * deltaMinus (matCLM Z) (2 * s))
    (hrestrict : ‖restrict S h‖ ≤
      (4 / 3 * lam * Real.sqrt (s : ℝ)) /
        (2 * deltaMinus (PDperp_Z Z D) (2 * s) -
          deltaPlus (PDperp_Z Z D) (2 * s))) :
    ‖PD_Z Z D h‖ ≤
      ((4 * Real.sqrt 5 / 3) * lam *
        Real.sqrt ((s : ℝ) * deltaPlus (PD_Z Z D) (2 * s))) /
      (2 * deltaMinus (matCLM Z) (2 * s) -
        deltaPlus (matCLM Z) (2 * s) -
        2 * deltaPlus (PD_Z Z D) (2 * s)) := by
  let δ : ℝ := deltaPlus (PD_Z Z D) (2 * s)
  let denT : ℝ :=
    2 * deltaMinus (PDperp_Z Z D) (2 * s) - deltaPlus (PDperp_Z Z D) (2 * s)
  let denZ : ℝ :=
    2 * deltaMinus (matCLM Z) (2 * s) - deltaPlus (matCLM Z) (2 * s) - 2 * δ
  have hδ_nonneg : 0 ≤ δ :=
    deltaPlus_nonneg (PD_Z Z D) hp (by omega : 0 < 2 * s)
  have hdenZ_pos : 0 < denZ := by
    dsimp [denZ, δ]
    linarith
  have hk : 0 < 2 * s := by omega
  have hplus := deltaPlus_PDperp_Z_le Z D (k := 2 * s) hp hk
  have hminus := deltaMinus_PDperp_Z_ge Z D (k := 2 * s) hp hk
  have hdenZ_le_denT : denZ ≤ denT := by
    dsimp [denZ, denT, δ]
    linarith
  have hdenT_pos : 0 < denT := lt_of_lt_of_le hdenZ_pos hdenZ_le_denT
  have hPD := projection_bound_of_gap2 Z D h hp hs_pos hS hgapL1
  have hstep : ‖PD_Z Z D h‖ ≤
      Real.sqrt (5 * δ) * ((4 / 3 * lam * Real.sqrt (s : ℝ)) / denT) := by
    calc
      ‖PD_Z Z D h‖ ≤ Real.sqrt (5 * δ) * ‖restrict S h‖ := by
        simpa [δ] using hPD
      _ ≤ Real.sqrt (5 * δ) * ((4 / 3 * lam * Real.sqrt (s : ℝ)) / denT) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        simpa [denT] using hrestrict
  have hsqrt5 : Real.sqrt (5 * δ) = Real.sqrt 5 * Real.sqrt δ :=
    Real.sqrt_mul (by norm_num) δ
  have hsqrt_sδ : Real.sqrt (s : ℝ) * Real.sqrt δ =
      Real.sqrt ((s : ℝ) * δ) :=
    (Real.sqrt_mul (Nat.cast_nonneg s) δ).symm
  have heq : Real.sqrt (5 * δ) *
        ((4 / 3 * lam * Real.sqrt (s : ℝ)) / denT) =
      ((4 * Real.sqrt 5 / 3) * lam * Real.sqrt ((s : ℝ) * δ)) / denT := by
    rw [hsqrt5]
    have hdenT_ne : denT ≠ 0 := ne_of_gt hdenT_pos
    field_simp [hdenT_ne]
    rw [← hsqrt_sδ]
    ring
  have hnum_nonneg : 0 ≤
      (4 * Real.sqrt 5 / 3) * lam * Real.sqrt ((s : ℝ) * δ) := by
    have hcoef : 0 ≤ 4 * Real.sqrt 5 / 3 := by positivity
    exact mul_nonneg (mul_nonneg hcoef (le_of_lt hlam_pos)) (Real.sqrt_nonneg _)
  calc
    ‖PD_Z Z D h‖ ≤
        Real.sqrt (5 * δ) * ((4 / 3 * lam * Real.sqrt (s : ℝ)) / denT) := hstep
    _ = ((4 * Real.sqrt 5 / 3) * lam * Real.sqrt ((s : ℝ) * δ)) / denT := heq
    _ ≤ ((4 * Real.sqrt 5 / 3) * lam * Real.sqrt ((s : ℝ) * δ)) / denZ :=
      div_le_div_of_nonneg_left hnum_nonneg hdenZ_pos hdenZ_le_denT
    _ = ((4 * Real.sqrt 5 / 3) * lam *
          Real.sqrt ((s : ℝ) * deltaPlus (PD_Z Z D) (2 * s))) /
        (2 * deltaMinus (matCLM Z) (2 * s) -
          deltaPlus (matCLM Z) (2 * s) -
          2 * deltaPlus (PD_Z Z D) (2 * s)) := by
      dsimp [denZ, δ]

lemma inner_Dhat_D {n p : ℕ} (Z : Mat n p) (D : Vec n) :
    ⟪Dhat Z D, D⟫_ℝ = ‖Dhat Z D‖ ^ 2 := by
  calc
    ⟪Dhat Z D, D⟫_ℝ = ⟪PZ Z (Dhat Z D), D⟫_ℝ := by
      rw [PZ_of_mem Z (Dhat_mem_colSpace Z D)]
    _ = ⟪Dhat Z D, PZ Z D⟫_ℝ := PZ_inner Z (Dhat Z D) D
    _ = ‖Dhat Z D‖ ^ 2 := by simp [Dhat]

lemma sisVive_beta_error_le_of_PD_bound {n p : ℕ}
    (Z : Mat n p) (D Y : Vec n) (ε : Vec n)
    (αstar αhat : Vec p) (βstar βhat : ℝ) (lam : ℝ) {B : ℝ}
    (hmodel : Y = matCLM Z αstar + βstar • D + ε)
    (hDhat : Dhat Z D ≠ 0)
    (hmin : IsSisViveMinimizer Z D Y lam αhat βhat)
    (hPD : ‖PD_Z Z D (αhat - αstar)‖ ≤ B) :
    |βhat - βstar| ≤
      |⟪Dhat Z D, ε⟫_ℝ| / ‖Dhat Z D‖ ^ 2 +
        (1 / ‖Dhat Z D‖) * B := by
  let w : Vec n := Dhat Z D
  let h : Vec p := αhat - αstar
  have hw_ne : w ≠ 0 := by simpa [w] using hDhat
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hwnorm2pos : 0 < ‖w‖ ^ 2 := pow_pos hwpos 2
  have hwnorm2ne : ‖w‖ ^ 2 ≠ 0 := ne_of_gt hwnorm2pos
  have hraw := sisVive_beta_eq_raw Z D Y lam hDhat hmin
  have hDhatD : ⟪w, D⟫_ℝ = ‖w‖ ^ 2 := by
    dsimp [w]
    exact inner_Dhat_D Z D
  have hY : Y - matCLM Z αhat = -matCLM Z h + βstar • D + ε := by
    rw [hmodel]
    dsimp [h]
    rw [map_sub]
    abel
  have hinner : ⟪w, Y - matCLM Z αhat⟫_ℝ =
      -⟪w, matCLM Z h⟫_ℝ + βstar * ‖w‖ ^ 2 + ⟪w, ε⟫_ℝ := by
    rw [hY, inner_add_right, inner_add_right, inner_neg_right,
      inner_smul_right, hDhatD]
  have hβsub : βhat - βstar =
      (-⟪w, matCLM Z h⟫_ℝ + ⟪w, ε⟫_ℝ) / ‖w‖ ^ 2 := by
    have hraw' : βhat = ⟪w, Y - matCLM Z αhat⟫_ℝ / ‖w‖ ^ 2 := by
      simpa [w] using hraw
    rw [hraw', hinner]
    field_simp [hwnorm2ne]
    ring
  have hPDrel : ⟪w, matCLM Z h⟫_ℝ = ⟪w, PD_Z Z D h⟫_ℝ := by
    dsimp [w, h, PD_Z]
    rw [← PD_inner Z D (Dhat Z D) (matCLM Z (αhat - αstar)), PD_Dhat]
  have hcauchy : |⟪w, PD_Z Z D h⟫_ℝ| ≤ ‖w‖ * ‖PD_Z Z D h‖ :=
    abs_real_inner_le_norm _ _
  have hhead : |⟪w, matCLM Z h⟫_ℝ| / ‖w‖ ^ 2 ≤ B / ‖w‖ := by
    rw [hPDrel]
    calc
      |⟪w, PD_Z Z D h⟫_ℝ| / ‖w‖ ^ 2 ≤
          (‖w‖ * ‖PD_Z Z D h‖) / ‖w‖ ^ 2 :=
        div_le_div_of_nonneg_right hcauchy (sq_nonneg _)
      _ = ‖PD_Z Z D h‖ / ‖w‖ := by
        field_simp [ne_of_gt hwpos]
      _ ≤ B / ‖w‖ := div_le_div_of_nonneg_right hPD (le_of_lt hwpos)
  calc
    |βhat - βstar|
        = |(-⟪w, matCLM Z h⟫_ℝ + ⟪w, ε⟫_ℝ) / ‖w‖ ^ 2| := by rw [hβsub]
    _ = |(-⟪w, matCLM Z h⟫_ℝ + ⟪w, ε⟫_ℝ)| / ‖w‖ ^ 2 := by
      rw [abs_div, abs_of_pos hwnorm2pos]
    _ ≤ (|⟪w, matCLM Z h⟫_ℝ| + |⟪w, ε⟫_ℝ|) / ‖w‖ ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      calc
        |(-⟪w, matCLM Z h⟫_ℝ + ⟪w, ε⟫_ℝ)| ≤
            |-⟪w, matCLM Z h⟫_ℝ| + |⟪w, ε⟫_ℝ| := abs_add_le _ _
        _ = |⟪w, matCLM Z h⟫_ℝ| + |⟪w, ε⟫_ℝ| := by rw [abs_neg]
    _ = |⟪w, matCLM Z h⟫_ℝ| / ‖w‖ ^ 2 + |⟪w, ε⟫_ℝ| / ‖w‖ ^ 2 := by
      rw [add_div]
    _ ≤ B / ‖w‖ + |⟪w, ε⟫_ℝ| / ‖w‖ ^ 2 := add_le_add_left hhead _
    _ = |⟪w, ε⟫_ℝ| / ‖w‖ ^ 2 + (1 / ‖w‖) * B := by ring

theorem theorem2_estimation_performance {n p : ℕ}
    (Z : Mat n p) (D Y : Vec n) (ε : Vec n)
    (αstar : Vec p) (βstar : ℝ) (αhat : Vec p) (βhat : ℝ)
    {s : ℕ} {lam : ℝ}
    (hs_pos : 0 < s) (hs_le : s ≤ p)
    (hα : sparse αstar s)
    (hmodel : Y = matCLM Z αstar + βstar • D + ε)
    (hmin : IsSisViveMinimizer Z D Y lam αhat βhat)
    (hDhat : Dhat Z D ≠ 0)
    (hlam_pos : 0 < lam)
    (hgap : deltaPlus (matCLM Z) (2 * s) +
      2 * deltaPlus (PD_Z Z D) (2 * s) < 2 * deltaMinus (matCLM Z) (2 * s))
    (hconstraint : 3 * linf ((matCLM Z).adjoint (PDperp Z D ε)) ≤ lam) :
    |βhat - βstar| ≤
      |⟪Dhat Z D, ε⟫_ℝ| / ‖Dhat Z D‖ ^ 2 +
        (1 / ‖Dhat Z D‖) *
          (((4 * Real.sqrt 5 / 3) * lam *
              Real.sqrt ((s : ℝ) * deltaPlus (PD_Z Z D) (2 * s))) /
            (2 * deltaMinus (matCLM Z) (2 * s) -
              deltaPlus (matCLM Z) (2 * s) -
              2 * deltaPlus (PD_Z Z D) (2 * s))) := by
  have hp : 0 < p := by omega
  let T : Vec p →L[ℝ] Vec n := PDperp_Z Z D
  let y : Vec n := PDperp Z D (PZ Z Y)
  let ε' : Vec n := PDperp Z D (PZ Z ε)
  have hmodel' : y = T αstar + ε' := by
    dsimp [y, T, ε']
    rw [PDperp_PZ_model_eq Z D Y αstar βstar ε hmodel]
  have hmin' : IsLassoMinimizer T y lam αhat := by
    dsimp [T, y]
    exact sisVive_minimizer_is_lasso Z D Y lam hDhat hmin
  have hRIP : deltaPlus T (2 * s) < 2 * deltaMinus T (2 * s) := by
    dsimp [T]
    exact RIP_gap_of_gap2 Z D hp hs_pos hgap
  have hconstr' : 3 * linf (T.adjoint ε') ≤ lam := by
    dsimp [T, ε']
    rwa [PDperp_Z_adjoint_apply_PZ]
  obtain ⟨S, hS, hgapL1, hhead⟩ :=
    lasso_lemma2_r3 T y ε' αstar αhat hp hs_pos hs_le hα hmodel' hmin'
      hlam_pos hconstr' hRIP
  have hrestrict : ‖restrict S (αhat - αstar)‖ ≤
      (4 / 3 * lam * Real.sqrt (s : ℝ)) /
        (2 * deltaMinus (PDperp_Z Z D) (2 * s) -
          deltaPlus (PDperp_Z Z D) (2 * s)) := by
    simpa [T] using hhead
  have hPDbound : ‖PD_Z Z D (αhat - αstar)‖ ≤
      ((4 * Real.sqrt 5 / 3) * lam *
        Real.sqrt ((s : ℝ) * deltaPlus (PD_Z Z D) (2 * s))) /
      (2 * deltaMinus (matCLM Z) (2 * s) -
        deltaPlus (matCLM Z) (2 * s) -
        2 * deltaPlus (PD_Z Z D) (2 * s)) :=
    PD_Z_bound_of_lasso_bound Z D (αhat - αstar) hp hs_pos hlam_pos hS
      hgapL1 hgap hrestrict
  exact sisVive_beta_error_le_of_PD_bound Z D Y ε αstar αhat βstar βhat lam
    hmodel hDhat hmin hPDbound

end InvalidIV

#print axioms InvalidIV.theorem2_estimation_performance
