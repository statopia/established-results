import Base
import MultiIndex

set_option maxHeartbeats 1000000
open BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

namespace LipschitzNN

/-- The scalar hat function used in the grid partition of unity. -/
noncomputable def tent (z : ℝ) : ℝ := max (1 - |z|) 0

lemma tent_nonneg (z : ℝ) : 0 ≤ tent z := by
  simp [tent]

lemma tent_le_one (z : ℝ) : tent z ≤ 1 := by
  unfold tent
  exact max_le (by linarith [abs_nonneg z]) (by norm_num)

lemma tent_pos_iff {z : ℝ} : 0 < tent z ↔ |z| < 1 := by
  unfold tent
  constructor
  · intro h
    by_contra hlt
    have : 1 - |z| ≤ 0 := by linarith [le_of_not_gt hlt]
    have : max (1 - |z|) 0 = 0 := max_eq_right this
    rw [this] at h
    exact lt_irrefl 0 h
  · intro h
    have : 0 < 1 - |z| := by linarith
    exact lt_max_of_lt_left this

lemma tent_eq_one_of_abs_lt_one {z : ℝ} (hz : |z| ≤ 1) :
    tent z = 1 - |z| := by
  unfold tent
  exact max_eq_left (by linarith [abs_nonneg z])

lemma tent_partition_range (K : ℕ) (hK : 0 < K) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ K) :
    ∑ m ∈ Finset.range (K + 1), tent (r - (m : ℝ)) = 1 := by
  classical
  rcases eq_or_lt_of_le hr1 with rfl | hrlt
  · have honly : ∀ m ∈ Finset.range (K + 1), tent ((K : ℝ) - (m : ℝ)) =
        (if m = K then 1 else 0) := by
      intro m hm
      have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      by_cases hmEq : m = K
      · subst hmEq
        simp [tent]
      · have hmlt : m < K := Nat.lt_of_le_of_ne hmK hmEq
        have hdiff : (1 : ℝ) ≤ (K : ℝ) - (m : ℝ) := by
          have : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmlt
          linarith
        have habs : |(K : ℝ) - (m : ℝ)| = (K : ℝ) - (m : ℝ) := abs_of_nonneg (by linarith)
        rw [tent, habs, if_neg hmEq]
        have hle : 1 - ((K : ℝ) - (m : ℝ)) ≤ 0 := by linarith
        rw [max_eq_right hle]
    rw [Finset.sum_congr rfl honly]
    simp
  · let q : ℤ := ⌊r⌋
    have hqle : (q : ℝ) ≤ r := Int.floor_le r
    have hqgt : r < (q : ℝ) + 1 := Int.lt_floor_add_one r
    have hq0 : 0 ≤ q := Int.floor_nonneg.mpr hr0
    have hqK : q < K := by
      have : (q : ℝ) < (K : ℝ) := lt_of_le_of_lt hqle (by exact_mod_cast hrlt)
      exact_mod_cast this
    let qn : ℕ := q.toNat
    have hqn : (qn : ℤ) = q := Int.toNat_of_nonneg hq0
    have hqcast : (qn : ℝ) = (q : ℝ) := by exact_mod_cast hqn
    have hqnK : qn < K := by omega
    let f : ℝ := r - (q : ℝ)
    have hf0 : 0 ≤ f := by dsimp [f]; linarith
    have hf1 : f < 1 := by dsimp [f]; linarith
    have hterm : ∀ m ∈ Finset.range (K + 1), tent (r - (m : ℝ)) =
        (if m = qn then 1 - f else if m = qn + 1 then f else 0) := by
      intro m hm
      have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      by_cases hmq : m = qn
      · rw [if_pos hmq]
        have hmcast : (m : ℝ) = (qn : ℝ) := by rw [hmq]
        have hz : r - (m : ℝ) = f := by
          dsimp [f]; rw [hmcast, hqcast]
        rw [hz, tent, abs_of_nonneg hf0]
        rw [max_eq_left]
        linarith
      · rw [if_neg hmq]
        by_cases hmq1 : m = qn + 1
        · rw [if_pos hmq1]
          have hmcast : (m : ℝ) = (qn : ℝ) + 1 := by rw [hmq1]; push_cast; ring
          have hz : r - (m : ℝ) = f - 1 := by
            dsimp [f]; rw [hmcast, hqcast]; ring
          rw [hz, tent]
          have hfsub : f - 1 ≤ 0 := by linarith
          have habs : |f - 1| = 1 - f := by
            rw [abs_of_nonpos hfsub]; ring
          rw [habs]
          have hmax : max (1 - (1 - f)) 0 = f := by
            have hval : 1 - (1 - f) = f := by ring
            rw [hval, max_eq_left hf0]
          exact hmax
        · rw [if_neg hmq1]
          have hor : m < qn ∨ qn + 1 < m := by omega
          rcases hor with hlt | hgt
          · have hdiff : (1 : ℝ) ≤ r - (m : ℝ) := by
              have hmle : (m : ℝ) ≤ (qn : ℝ) - 1 := by
                have : m + 1 ≤ qn := Nat.succ_le_of_lt hlt
                have hcast : (m : ℝ) + 1 ≤ (qn : ℝ) := by exact_mod_cast this
                linarith
              have hqr : (qn : ℝ) ≤ r := by rw [hqcast]; exact hqle
              linarith
            rw [tent, abs_of_nonneg (by linarith), max_eq_right]
            linarith
          · have hdiff : (1 : ℝ) ≤ (m : ℝ) - r := by
              have hmge : (qn : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : qn + 2 ≤ m)
              have hqr : r < (qn : ℝ) + 1 := by rw [hqcast]; exact hqgt
              linarith
            have hneg : r - (m : ℝ) ≤ 0 := by linarith
            have habs : |r - (m : ℝ)| = (m : ℝ) - r := by
              rw [abs_of_nonpos hneg]; ring
            rw [tent, habs, max_eq_right]
            linarith
    rw [Finset.sum_congr rfl hterm]
    have hsplit : ∀ m,
        (if m = qn then 1 - f else if m = qn + 1 then f else 0) =
          (if m = qn then 1 - f else 0) + (if m = qn + 1 then f else 0) := by
      intro m
      by_cases hm : m = qn
      · subst hm
        simp
      · by_cases hm1 : m = qn + 1
        · subst hm1
          rw [if_neg (Nat.succ_ne_self qn), if_pos rfl, if_neg (Nat.succ_ne_self qn)]
          simp
        · simp [hm, hm1]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have hmem0 : qn ∈ Finset.range (K + 1) := by simp; omega
    have hmem1 : qn + 1 ∈ Finset.range (K + 1) := by simp; omega
    rw [Finset.sum_ite_eq', if_pos hmem0, Finset.sum_ite_eq', if_pos hmem1]
    ring

lemma tent_partition_fin (K : ℕ) (hK : 0 < K) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ K) :
    ∑ m : Fin (K + 1), tent (r - (m : ℝ)) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => tent (r - (m : ℝ))) (K + 1)]
  exact tent_partition_range K hK hr0 hr1

/-- Grid vertices `{0,...,K}^d`. -/
abbrev GridNode (d K : ℕ) := Fin d → Fin (K + 1)

/-- Grid cells `{0,...,K-1}^d`. -/
abbrev GridCell (d K : ℕ) := Fin d → Fin K

noncomputable def gridPoint (d K : ℕ) (τ : GridNode d K) : E d :=
  WithLp.toLp 2 (fun i => (τ i : ℝ) / (K : ℝ))

lemma gridPoint_apply {d K : ℕ} (τ : GridNode d K) (i : Fin d) :
    (gridPoint d K τ).ofLp i = (τ i : ℝ) / (K : ℝ) := rfl

lemma gridPoint_mem_cube {d K : ℕ} (hK : 0 < K) (τ : GridNode d K) :
    gridPoint d K τ ∈ cube d := by
  intro i
  rw [gridPoint_apply]
  have hτ0 : 0 ≤ (τ i : ℝ) := by positivity
  have hτK : (τ i : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (τ i).2
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  exact ⟨div_nonneg hτ0 (le_of_lt hKpos), (div_le_one hKpos).2 hτK⟩

noncomputable def Psi (d K : ℕ) (τ : GridNode d K) (x : E d) : ℝ :=
  ∏ i : Fin d, tent ((K : ℝ) * x.ofLp i - (τ i : ℝ))

lemma Psi_nonneg {d K : ℕ} (τ : GridNode d K) (x : E d) : 0 ≤ Psi d K τ x := by
  unfold Psi
  exact Finset.prod_nonneg (fun i _ => tent_nonneg _)

lemma Psi_le_one {d K : ℕ} (τ : GridNode d K) (x : E d) : Psi d K τ x ≤ 1 := by
  unfold Psi
  calc
    (∏ i : Fin d, tent ((K : ℝ) * x.ofLp i - (τ i : ℝ)))
        ≤ ∏ _i : Fin d, (1 : ℝ) := by
          refine Finset.prod_le_prod (fun i _ => tent_nonneg _) ?_
          intro i _
          exact tent_le_one _
    _ = 1 := by simp

lemma Psi_pos_term {d K : ℕ} {τ : GridNode d K} {x : E d}
    (h : 0 < Psi d K τ x) (i : Fin d) :
    0 < tent ((K : ℝ) * x.ofLp i - (τ i : ℝ)) := by
  unfold Psi at h
  have hne : tent ((K : ℝ) * x.ofLp i - (τ i : ℝ)) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp (ne_of_gt h)) i (Finset.mem_univ _)
  exact lt_of_le_of_ne (tent_nonneg _) (Ne.symm hne)

lemma Psi_pos_abs_lt {d K : ℕ} {τ : GridNode d K} {x : E d}
    (h : 0 < Psi d K τ x) (i : Fin d) :
    |(K : ℝ) * x.ofLp i - (τ i : ℝ)| < 1 :=
  tent_pos_iff.mp (Psi_pos_term h i)

lemma sum_Psi {d K : ℕ} (hK : 0 < K) {x : E d} (hx : x ∈ cube d) :
    ∑ τ : GridNode d K, Psi d K τ x = 1 := by
  classical
  unfold Psi
  rw [show (∑ τ : GridNode d K, ∏ i : Fin d, tent ((K : ℝ) * x.ofLp i - (τ i : ℝ)))
      = ∏ i : Fin d, ∑ m : Fin (K + 1), tent ((K : ℝ) * x.ofLp i - (m : ℝ)) by
    simpa using (Fintype.prod_sum
      (fun (i : Fin d) (m : Fin (K + 1)) => tent ((K : ℝ) * x.ofLp i - (m : ℝ)))).symm]
  refine Finset.prod_eq_one ?_
  intro i _
  have hxi0 : 0 ≤ x.ofLp i := (hx i).1
  have hxi1 : x.ofLp i ≤ 1 := (hx i).2
  have hr0 : 0 ≤ (K : ℝ) * x.ofLp i := mul_nonneg (by positivity) hxi0
  have hr1 : (K : ℝ) * x.ofLp i ≤ (K : ℝ) := by
    have : (K : ℝ) * x.ofLp i ≤ (K : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hxi1 (by positivity)
    simpa using this
  exact tent_partition_fin K hK hr0 hr1

lemma Psi_local_coord_lt {d K : ℕ} (hK : 0 < K) {τ : GridNode d K} {x : E d}
    (h : 0 < Psi d K τ x) (i : Fin d) :
    |x.ofLp i - (gridPoint d K τ).ofLp i| < (K : ℝ)⁻¹ := by
  have hz := Psi_pos_abs_lt h i
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rw [gridPoint_apply]
  calc
    |x.ofLp i - (τ i : ℝ) / (K : ℝ)|
        = |((K : ℝ) * x.ofLp i - (τ i : ℝ)) / (K : ℝ)| := by
          congr 1
          field_simp [ne_of_gt hKpos]
    _ = |(K : ℝ) * x.ofLp i - (τ i : ℝ)| / (K : ℝ) := by
          rw [abs_div, abs_of_pos hKpos]
    _ < 1 / (K : ℝ) := (div_lt_div_of_pos_right hz hKpos)
    _ = (K : ℝ)⁻¹ := one_div _

/-- Multi-indices of coordinate-wise size at most `u`. -/
abbrev BoundedMultiIndex (d u : ℕ) := Fin d → Fin (u + 1)

noncomputable def boundedOrder {d u : ℕ} (α : BoundedMultiIndex d u) : ℕ :=
  ∑ i : Fin d, (α i : ℕ)

noncomputable def boundedVal {d u : ℕ} (α : BoundedMultiIndex d u) : MultiIndex d :=
  fun i => (α i : ℕ)

noncomputable def gridDeriv {d : ℕ} (α : MultiIndex d) (f : E d → ℝ) (y : E d) : ℝ :=
  partialDerivWithin (repeatIndex α) f y

noncomputable def taylorTerm {d : ℕ} (α : MultiIndex d) (f : E d → ℝ)
    (y x : E d) : ℝ :=
  gridDeriv α f y / (multiFactorial α : ℝ) *
    monoPow α (fun i => x.ofLp i - y.ofLp i)

noncomputable def taylorPoly (d r : ℕ) (f : E d → ℝ) (y x : E d) : ℝ :=
  ∑ α : BoundedMultiIndex d r,
    if boundedOrder α ≤ r then taylorTerm (boundedVal α) f y x else 0

noncomputable def taylorAlpha {d K : ℕ} (α : MultiIndex d) (f : E d → ℝ) (x : E d) : ℝ :=
  ∑ τ : GridNode d K, Psi d K τ x * taylorTerm α f (gridPoint d K τ) x

noncomputable def taylorOrder (d u K r : ℕ) (f : E d → ℝ) (x : E d) : ℝ :=
  ∑ α : BoundedMultiIndex d u,
    if boundedOrder α = r then
      ∑ τ : GridNode d K, Psi d K τ x * taylorTerm (boundedVal α) f (gridPoint d K τ) x
    else 0

noncomputable def quasiInterp (d u K : ℕ) (f : E d → ℝ) (x : E d) : ℝ :=
  ∑ τ : GridNode d K, Psi d K τ x * taylorPoly d u f (gridPoint d K τ) x

lemma taylorPoly_eq_sum (d r : ℕ) (f : E d → ℝ) (y x : E d) :
    taylorPoly d r f y x =
      ∑ α : BoundedMultiIndex d r,
        if boundedOrder α ≤ r then taylorTerm (boundedVal α) f y x else 0 := rfl

lemma quasiInterp_eq_sum_orders {d u K : ℕ} (f : E d → ℝ) (x : E d) :
    quasiInterp d u K f x = ∑ r ∈ Finset.range (u + 1), taylorOrder d u K r f x := by
  classical
  unfold quasiInterp taylorPoly taylorOrder
  calc
    (∑ τ : GridNode d K, Psi d K τ x *
        ∑ α : BoundedMultiIndex d u,
          if boundedOrder α ≤ u then taylorTerm (boundedVal α) f (gridPoint d K τ) x else 0)
        = ∑ τ : GridNode d K, ∑ α : BoundedMultiIndex d u,
            Psi d K τ x * (if boundedOrder α ≤ u then
              taylorTerm (boundedVal α) f (gridPoint d K τ) x else 0) := by
          refine Finset.sum_congr rfl ?_
          intro τ _
          rw [Finset.mul_sum]
    _ = ∑ α : BoundedMultiIndex d u, ∑ τ : GridNode d K,
            Psi d K τ x * (if boundedOrder α ≤ u then
              taylorTerm (boundedVal α) f (gridPoint d K τ) x else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ α : BoundedMultiIndex d u,
          if boundedOrder α ≤ u then
            ∑ τ : GridNode d K, Psi d K τ x * taylorTerm (boundedVal α) f (gridPoint d K τ) x
          else 0 := by
          refine Finset.sum_congr rfl ?_
          intro α _
          by_cases h : boundedOrder α ≤ u <;> simp [h]
    _ = ∑ α : BoundedMultiIndex d u,
          ∑ r ∈ Finset.range (u + 1),
            if boundedOrder α = r then
              ∑ τ : GridNode d K, Psi d K τ x *
                taylorTerm (boundedVal α) f (gridPoint d K τ) x
            else 0 := by
          refine Finset.sum_congr rfl ?_
          intro α _
          by_cases h : boundedOrder α ≤ u
          · rw [if_pos h]
            have hmem : boundedOrder α ∈ Finset.range (u + 1) := by simp [h]
            have hsum : (∑ r ∈ Finset.range (u + 1),
                if boundedOrder α = r then
                  ∑ τ : GridNode d K, Psi d K τ x *
                    taylorTerm (boundedVal α) f (gridPoint d K τ) x
                else 0) =
                (if boundedOrder α = boundedOrder α then
                  ∑ τ : GridNode d K, Psi d K τ x *
                    taylorTerm (boundedVal α) f (gridPoint d K τ) x
                else 0) := by
              refine Finset.sum_eq_single (boundedOrder α) ?_ ?_
              · intro r _ hne
                have hne' : boundedOrder α ≠ r := hne.symm
                simp [hne']
              · intro hnot
                exact False.elim (hnot hmem)
            rw [hsum]
            simp
          · rw [if_neg h]
            symm
            refine Finset.sum_eq_zero ?_
            intro r hr
            have hne : boundedOrder α ≠ r := by
              intro heq
              have hrle : r ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              have hle : boundedOrder α ≤ u := by omega
              exact h hle
            simp [hne]
    _ = ∑ r ∈ Finset.range (u + 1), ∑ α : BoundedMultiIndex d u,
          if boundedOrder α = r then
            ∑ τ : GridNode d K, Psi d K τ x *
              taylorTerm (boundedVal α) f (gridPoint d K τ) x
          else 0 := by
          rw [Finset.sum_comm]

lemma taylorOrder_eq_sum_alpha {d u K r : ℕ} (f : E d → ℝ) (x : E d) :
    taylorOrder d u K r f x =
      ∑ α : BoundedMultiIndex d u,
        if boundedOrder α = r then taylorAlpha (K := K) (boundedVal α) f x else 0 := by
  rfl

/-! The only external analytic input used in the paper is the classical Taylor remainder
bound for Hölder functions, Lemma A.8 of Petersen and Voigtlaender (2018). -/
axiom petersen_voigtlaender_taylor_remainder :
    ∀ (d : ℕ) (s B : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : E d → ℝ), InHolder d s B f → ∀ x ∈ cube d, ∀ y ∈ cube d,
        |f x - taylorPoly d (holderOrder s) f y x| ≤ C * B * ‖x - y‖ ^ s

noncomputable def taylorRemainderConst (d : ℕ) (s B : ℝ) : ℝ :=
  Classical.choose (petersen_voigtlaender_taylor_remainder d s B)

lemma taylorRemainderConst_nonneg (d : ℕ) (s B : ℝ) :
    0 ≤ taylorRemainderConst d s B :=
  (Classical.choose_spec (petersen_voigtlaender_taylor_remainder d s B)).1

lemma taylorRemainderConst_spec (d : ℕ) (s B : ℝ) {f : E d → ℝ}
    (hf : InHolder d s B f) {x y : E d} (hx : x ∈ cube d) (hy : y ∈ cube d) :
    |f x - taylorPoly d (holderOrder s) f y x| ≤
      taylorRemainderConst d s B * B * ‖x - y‖ ^ s :=
  (Classical.choose_spec (petersen_voigtlaender_taylor_remainder d s B)).2 f hf x hx y hy

lemma euclidean_norm_sq_ofLp {d : ℕ} (x : E d) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

lemma norm_sub_le_sqrt_div {d K : ℕ} (hK : 0 < K) {x y : E d}
    (hxy : ∀ i, |x.ofLp i - y.ofLp i| ≤ (K : ℝ)⁻¹) :
    ‖x - y‖ ≤ Real.sqrt (d : ℝ) / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsq : ‖x - y‖ ^ 2 ≤ (Real.sqrt (d : ℝ) / (K : ℝ)) ^ 2 := by
    rw [euclidean_norm_sq_ofLp]
    calc
      (∑ i : Fin d, ((x - y).ofLp i) ^ 2)
          ≤ ∑ _i : Fin d, ((K : ℝ)⁻¹) ^ 2 := by
            refine Finset.sum_le_sum ?_
            intro i _
            have hxyi : |x.ofLp i - y.ofLp i| ≤ (K : ℝ)⁻¹ := hxy i
            have hcoord : (x - y).ofLp i = x.ofLp i - y.ofLp i := rfl
            rw [hcoord]
            have hsqle : |x.ofLp i - y.ofLp i| ^ 2 ≤ ((K : ℝ)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hxyi 2
            simpa [sq_abs] using hsqle
      _ = (d : ℝ) * ((K : ℝ)⁻¹) ^ 2 := by simp
      _ = (Real.sqrt (d : ℝ) / (K : ℝ)) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity)]
            field_simp [ne_of_gt hKpos]
  have hleft : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hright : 0 ≤ Real.sqrt (d : ℝ) / (K : ℝ) := by positivity
  exact (sq_le_sq₀ hleft hright).mp hsq

lemma quasiInterp_error_power {d : ℕ} {s B : ℝ} (hs : 0 ≤ s)
    {f : E d → ℝ} (hf : InHolder d s B f) (K : ℕ) (hK : 0 < K)
    {x : E d} (hx : x ∈ cube d) :
    |f x - quasiInterp d (holderOrder s) K f x| ≤
      taylorRemainderConst d s B * B * (Real.sqrt (d : ℝ) / (K : ℝ)) ^ s := by
  classical
  let C := taylorRemainderConst d s B
  have hC0 : 0 ≤ C := taylorRemainderConst_nonneg d s B
  have hrem := (Classical.choose_spec
    (petersen_voigtlaender_taylor_remainder d s B)).2 f hf
  let M : ℝ := C * B * (Real.sqrt (d : ℝ) / (K : ℝ)) ^ s
  have hM0 : 0 ≤ M := by
    dsimp [M]
    have hsqrtK0 : 0 ≤ Real.sqrt (d : ℝ) / (K : ℝ) := by positivity
    have hpow0 : 0 ≤ (Real.sqrt (d : ℝ) / (K : ℝ)) ^ s := Real.rpow_nonneg hsqrtK0 s
    exact mul_nonneg (mul_nonneg hC0 hf.1) hpow0
  have hsum := sum_Psi (d := d) (K := K) hK hx
  have hdecomp : f x - quasiInterp d (holderOrder s) K f x =
      ∑ τ : GridNode d K, Psi d K τ x *
        (f x - taylorPoly d (holderOrder s) f (gridPoint d K τ) x) := by
    unfold quasiInterp
    calc
      f x - ∑ τ : GridNode d K, Psi d K τ x *
          taylorPoly d (holderOrder s) f (gridPoint d K τ) x
          = f x * (∑ τ : GridNode d K, Psi d K τ x) -
              ∑ τ : GridNode d K, Psi d K τ x *
                taylorPoly d (holderOrder s) f (gridPoint d K τ) x := by rw [hsum, mul_one]
      _ = ∑ τ : GridNode d K, Psi d K τ x * f x -
              ∑ τ : GridNode d K, Psi d K τ x *
                taylorPoly d (holderOrder s) f (gridPoint d K τ) x := by
            rw [Finset.mul_sum]
            simp_rw [mul_comm (f x)]
      _ = ∑ τ : GridNode d K,
            (Psi d K τ x * f x - Psi d K τ x *
              taylorPoly d (holderOrder s) f (gridPoint d K τ) x) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ τ : GridNode d K, Psi d K τ x *
            (f x - taylorPoly d (holderOrder s) f (gridPoint d K τ) x) := by
            refine Finset.sum_congr rfl ?_
            intro τ _
            ring
  rw [hdecomp]
  calc
    |∑ τ : GridNode d K, Psi d K τ x *
        (f x - taylorPoly d (holderOrder s) f (gridPoint d K τ) x)|
        ≤ ∑ τ : GridNode d K,
            |Psi d K τ x * (f x - taylorPoly d (holderOrder s) f (gridPoint d K τ) x)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ τ : GridNode d K, Psi d K τ x * M := by
          refine Finset.sum_le_sum ?_
          intro τ _
          by_cases hpos : 0 < Psi d K τ x
          · have hcoord : ∀ i, |x.ofLp i - (gridPoint d K τ).ofLp i| ≤ (K : ℝ)⁻¹ :=
              fun i => le_of_lt (Psi_local_coord_lt hK hpos i)
            have hnorm : ‖x - gridPoint d K τ‖ ≤ Real.sqrt (d : ℝ) / (K : ℝ) :=
              norm_sub_le_sqrt_div hK hcoord
            have hsqrtK0 : 0 ≤ Real.sqrt (d : ℝ) / (K : ℝ) := by positivity
            have hpow : ‖x - gridPoint d K τ‖ ^ s ≤
                (Real.sqrt (d : ℝ) / (K : ℝ)) ^ s :=
              Real.rpow_le_rpow (norm_nonneg _) hnorm hs
            have hτ := hrem x hx (gridPoint d K τ) (gridPoint_mem_cube hK τ)
            have hmul : |Psi d K τ x * (f x - taylorPoly d (holderOrder s) f
                (gridPoint d K τ) x)| ≤ Psi d K τ x * M := by
              rw [abs_mul, abs_of_nonneg (Psi_nonneg τ x)]
              dsimp [M]
              have h1 : |f x - taylorPoly d (holderOrder s) f (gridPoint d K τ) x| ≤
                  C * B * (Real.sqrt (d : ℝ) / (K : ℝ)) ^ s :=
                hτ.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hC0 hf.1))
              exact mul_le_mul_of_nonneg_left h1 (Psi_nonneg τ x)
            simpa [abs_mul, abs_of_nonneg (Psi_nonneg τ x)] using hmul
          · have hPsi0 : Psi d K τ x = 0 := le_antisymm (le_of_not_gt hpos) (Psi_nonneg τ x)
            simp [hPsi0]
    _ = (∑ τ : GridNode d K, Psi d K τ x) * M := by rw [Finset.sum_mul]
    _ = M := by rw [hsum, one_mul]
    _ = C * B * (Real.sqrt (d : ℝ) / (K : ℝ)) ^ s := rfl

end LipschitzNN
