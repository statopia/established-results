import GadgetsNorm
import Balanced

set_option maxHeartbeats 2000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

lemma sum_finSum {m n : ℕ} {α : Type} [AddCommMonoid α] (f : Fin (m + n) → α) :
    ∑ i, f i =
      ∑ i : Fin m, f (finSumFinEquiv (Sum.inl i)) +
        ∑ j : Fin n, f (finSumFinEquiv (Sum.inr j)) := by
  rw [← Fintype.sum_sum_type (fun s : Fin m ⊕ Fin n => f (finSumFinEquiv s))]
  exact (Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl)).symm

namespace Matrix

/-- Row-orthogonality bound on admissible row submatrices (all columns relative to `T`). -/
lemma boundOn_of_row_orth {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prevFam : Finset (Finset (Fin n))) {g : ℝ} (hg : 0 ≤ g)
    (horth : ∀ i j : Fin m, i ≠ j → ¬ OppositeRow A b i j →
      ∀ T ∈ prevFam, ∑ k ∈ T, A i k * A j k = 0)
    (hrow : ∀ i : Fin m, ∀ T ∈ prevFam, ∑ k ∈ T, (A i k) ^ 2 ≤ g ^ 2) :
    Layer.BoundOn A b prevFam g := by
  classical
  intro S T hS hT
  let B : Matrix {i // i ∈ S} {j // j ∈ T} ℝ := A.submatrix
    (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1)
  have hB : submatrixNorm A S T = ‖B‖ := rfl
  rw [hB]
  refine Matrix.norm_le_of_row_orth B hg ?_ ?_
  · intro i j hij
    have hval : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    have hnop : ¬ OppositeRow A b i.1 j.1 := hS i.1 i.2 j.1 j.2 hval
    have hsum := horth i.1 j.1 hval hnop T hT
    change (∑ k : {k // k ∈ T}, A i.1 k.1 * A j.1 k.1) = 0
    rw [Finset.sum_coe_sort T (fun k => A i.1 k * A j.1 k)]
    exact hsum
  · intro i
    have hsum := hrow i.1 T hT
    change (∑ k : {k // k ∈ T}, (A i.1 k.1) ^ 2) ≤ g ^ 2
    rw [Finset.sum_coe_sort T (fun k => (A i.1 k) ^ 2)]
    simpa [sq] using hsum

end Matrix

lemma maxMinVCore_dot_zero {i j : Fin 4} (hij : i ≠ j)
    (hno : ¬ (maxMinVCore i = -maxMinVCore j)) :
    ∑ k : Fin 2, maxMinVCore i k * maxMinVCore j k = 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, maxMinVCore, invSqrt2_sq]
  all_goals try exact absurd rfl hij
  all_goals exfalso; apply hno; funext k; fin_cases k <;> simp [maxMinVCore]

lemma maxMinVCore_row_sq (i : Fin 4) :
    ∑ k : Fin 2, (maxMinVCore i k) ^ 2 = 1 := by
  fin_cases i <;> simp [maxMinVCore, invSqrt2_sq]

lemma maxMinV_entry_left {m : ℕ} (k : Fin 4) (j : Fin 2) :
    maxMinV m (Fin.castAdd m k) (Fin.castAdd m j) = maxMinVCore k j :=
  blockDiagFin_apply_ll maxMinVCore (1 : Matrix (Fin m) (Fin m) ℝ) k j

lemma maxMinV_entry_right {m : ℕ} (j j' : Fin m) :
    maxMinV m (Fin.natAdd 4 j) (Fin.natAdd 2 j') =
      (1 : Matrix (Fin m) (Fin m) ℝ) j j' :=
  blockDiagFin_apply_rr maxMinVCore (1 : Matrix (Fin m) (Fin m) ℝ) j j'

lemma maxMinV_entry_lr {m : ℕ} (k : Fin 4) (j' : Fin m) :
    maxMinV m (Fin.castAdd m k) (Fin.natAdd 2 j') = 0 :=
  blockDiagFin_apply_lr maxMinVCore (1 : Matrix (Fin m) (Fin m) ℝ) k j'

lemma maxMinV_entry_rl {m : ℕ} (j : Fin m) (k' : Fin 2) :
    maxMinV m (Fin.natAdd 4 j) (Fin.castAdd m k') = 0 :=
  blockDiagFin_apply_rl maxMinVCore (1 : Matrix (Fin m) (Fin m) ℝ) j k'

lemma maxMinV_row_sq {m : ℕ} (i : Fin (4 + m)) :
    ∑ k : Fin (2 + m), (maxMinV m i k) ^ 2 = 1 := by
  rw [sum_finSum]
  cases hi : finSumFinEquiv.symm i with
  | inl k =>
      have hi' : i = finSumFinEquiv (Sum.inl k) := by rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      have h1 : ∀ j : Fin 2, maxMinV m (finSumFinEquiv (Sum.inl k)) (finSumFinEquiv (Sum.inl j)) =
          maxMinVCore k j := by intro j; simpa using maxMinV_entry_left k j
      have h2 : ∀ j : Fin m, maxMinV m (finSumFinEquiv (Sum.inl k)) (finSumFinEquiv (Sum.inr j)) = 0 := by
        intro j; simpa using maxMinV_entry_lr (m := m) k j
      simp only [h1, h2]
      simpa using maxMinVCore_row_sq k
  | inr j =>
      have hi' : i = finSumFinEquiv (Sum.inr j) := by rw [← hi, Equiv.apply_symm_apply]
      rw [hi']
      have h1 : ∀ k : Fin 2, maxMinV m (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inl k)) = 0 := by
        intro k; simpa using maxMinV_entry_rl j k
      have h2 : ∀ j' : Fin m, maxMinV m (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inr j')) =
          (1 : Matrix (Fin m) (Fin m) ℝ) j j' := by
        intro j'; simpa using maxMinV_entry_right j j'
      simp only [h1, h2, sq]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        simp [Matrix.one_apply_ne (Ne.symm hj')]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j))

lemma maxMinV_dot_zero {m : ℕ} {i j : Fin (4 + m)} (hij : i ≠ j)
    (hno : ¬ OppositeRow (maxMinV m) (0 : Fin (4 + m) → ℝ) i j) :
    ∑ k : Fin (2 + m), maxMinV m i k * maxMinV m j k = 0 := by
  rw [sum_finSum]
  cases hi : finSumFinEquiv.symm i with
  | inl ki =>
    have hi' : i = finSumFinEquiv (Sum.inl ki) := by rw [← hi, Equiv.apply_symm_apply]
    rw [hi']
    cases hj : finSumFinEquiv.symm j with
    | inl kj =>
      have hj' : j = finSumFinEquiv (Sum.inl kj) := by rw [← hj, Equiv.apply_symm_apply]
      rw [hj']
      have h1 : ∀ k : Fin 2, maxMinV m (finSumFinEquiv (Sum.inl ki)) (finSumFinEquiv (Sum.inl k)) =
          maxMinVCore ki k := by intro k; simpa using maxMinV_entry_left ki k
      have h2 : ∀ k : Fin 2, maxMinV m (finSumFinEquiv (Sum.inl kj)) (finSumFinEquiv (Sum.inl k)) =
          maxMinVCore kj k := by intro k; simpa using maxMinV_entry_left kj k
      have h3 : ∀ k : Fin m, maxMinV m (finSumFinEquiv (Sum.inl ki)) (finSumFinEquiv (Sum.inr k)) = 0 := by
        intro k; simpa using maxMinV_entry_lr (m := m) ki k
      have h4 : ∀ k : Fin m, maxMinV m (finSumFinEquiv (Sum.inl kj)) (finSumFinEquiv (Sum.inr k)) = 0 := by
        intro k; simpa using maxMinV_entry_lr (m := m) kj k
      have hijc : ki ≠ kj := by
        intro h; subst h; exact hij (by rw [hi', hj'])
      have hnop : ¬ (maxMinVCore ki = -maxMinVCore kj) := by
        intro hcore
        apply hno
        rw [hi', hj']
        have hop : OppositeRow maxMinVCore (0 : Fin 4 → ℝ) ki kj := ⟨hcore, by simp⟩
        have hrow := ((Layer.oppositeRow_blockDiagFin_inl_iff maxMinVCore (0 : Fin 4 → ℝ)
            (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Fin m → ℝ) ki kj).mpr hop).1
        constructor
        · simpa [maxMinV] using hrow
        · simp
      simp only [h1, h2, h3, h4, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
        one_mul, add_zero]
      exact maxMinVCore_dot_zero hijc hnop
    | inr kj =>
      have hj' : j = finSumFinEquiv (Sum.inr kj) := by rw [← hj, Equiv.apply_symm_apply]
      rw [hj']
      have h1 : ∀ k : Fin 2, maxMinV m (finSumFinEquiv (Sum.inl ki)) (finSumFinEquiv (Sum.inl k)) =
          maxMinVCore ki k := by intro k; simpa using maxMinV_entry_left ki k
      have h2 : ∀ k : Fin m, maxMinV m (finSumFinEquiv (Sum.inr kj)) (finSumFinEquiv (Sum.inr k)) =
          (1 : Matrix (Fin m) (Fin m) ℝ) kj k := by intro k; simpa using maxMinV_entry_right kj k
      have h3 : ∀ k : Fin m, maxMinV m (finSumFinEquiv (Sum.inl ki)) (finSumFinEquiv (Sum.inr k)) = 0 := by
        intro k; simpa using maxMinV_entry_lr (m := m) ki k
      have h4 : ∀ k : Fin 2, maxMinV m (finSumFinEquiv (Sum.inr kj)) (finSumFinEquiv (Sum.inl k)) = 0 := by
        intro k; simpa using maxMinV_entry_rl kj k
      simp only [h1, h2, h3, h4]
      simp
  | inr ki =>
    have hi' : i = finSumFinEquiv (Sum.inr ki) := by rw [← hi, Equiv.apply_symm_apply]
    rw [hi']
    cases hj : finSumFinEquiv.symm j with
    | inl kj =>
      have hj' : j = finSumFinEquiv (Sum.inl kj) := by rw [← hj, Equiv.apply_symm_apply]
      rw [hj']
      have h1 : ∀ k : Fin 2, maxMinV m (finSumFinEquiv (Sum.inr ki)) (finSumFinEquiv (Sum.inl k)) = 0 := by
        intro k; simpa using maxMinV_entry_rl ki k
      have h2 : ∀ k : Fin 2, maxMinV m (finSumFinEquiv (Sum.inl kj)) (finSumFinEquiv (Sum.inl k)) =
          maxMinVCore kj k := by intro k; simpa using maxMinV_entry_left kj k
      have h3 : ∀ k : Fin m, maxMinV m (finSumFinEquiv (Sum.inr ki)) (finSumFinEquiv (Sum.inr k)) =
          (1 : Matrix (Fin m) (Fin m) ℝ) ki k := by intro k; simpa using maxMinV_entry_right ki k
      have h4 : ∀ k : Fin m, maxMinV m (finSumFinEquiv (Sum.inl kj)) (finSumFinEquiv (Sum.inr k)) = 0 := by
        intro k; simpa using maxMinV_entry_lr (m := m) kj k
      simp only [h1, h2, h3, h4]
      simp
    | inr kj =>
      have hj' : j = finSumFinEquiv (Sum.inr kj) := by rw [← hj, Equiv.apply_symm_apply]
      rw [hj']
      have h1 : ∀ k : Fin 2, maxMinV m (finSumFinEquiv (Sum.inr ki)) (finSumFinEquiv (Sum.inl k)) = 0 := by
        intro k; simpa using maxMinV_entry_rl ki k
      have h2 : ∀ k : Fin 2, maxMinV m (finSumFinEquiv (Sum.inr kj)) (finSumFinEquiv (Sum.inl k)) = 0 := by
        intro k; simpa using maxMinV_entry_rl kj k
      have h3 : ∀ k : Fin m, maxMinV m (finSumFinEquiv (Sum.inr ki)) (finSumFinEquiv (Sum.inr k)) =
          (1 : Matrix (Fin m) (Fin m) ℝ) ki k := by intro k; simpa using maxMinV_entry_right ki k
      have h4 : ∀ k : Fin m, maxMinV m (finSumFinEquiv (Sum.inr kj)) (finSumFinEquiv (Sum.inr k)) =
          (1 : Matrix (Fin m) (Fin m) ℝ) kj k := by intro k; simpa using maxMinV_entry_right kj k
      have hne : ki ≠ kj := by
        intro h; subst h
        exact hij (by rw [hi', hj'])
      simp only [h1, h2, h3, h4]
      simp only [zero_mul, Finset.sum_const_zero, zero_add]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : ki = x
      · subst x
        simp [Matrix.one_apply, Ne.symm hne]
      · simp [Matrix.one_apply, hx]

lemma maxMinLayer1_boundOn (m : ℕ) :
    Layer.BoundOn (maxMinLayer1 m).W (maxMinLayer1 m).b
      ({Finset.univ} : Finset (Finset (Fin (2 + m)))) 1 := by
  refine Matrix.boundOn_of_row_orth (maxMinLayer1 m).W (maxMinLayer1 m).b _ (by norm_num) ?_ ?_
  · intro i j hij hno T hT
    have hT' : T = Finset.univ := by simpa using hT
    subst hT'
    exact maxMinV_dot_zero hij hno
  · intro i T hT
    have hT' : T = Finset.univ := by simpa using hT
    subst hT'
    simpa [maxMinLayer1] using le_of_eq (maxMinV_row_sq (m := m) i)

lemma maxMinW_entry_ll {m : ℕ} (rho : ℝ) (k : Fin 1) (j : Fin 4) :
    maxMinW rho m (Fin.castAdd m k) (Fin.castAdd m j) = maxMinWCore rho k j :=
  blockDiagFin_apply_ll (maxMinWCore rho) (1 : Matrix (Fin m) (Fin m) ℝ) k j

lemma maxMinW_entry_rr {m : ℕ} (rho : ℝ) (j j' : Fin m) :
    maxMinW rho m (Fin.natAdd 1 j) (Fin.natAdd 4 j') =
      (1 : Matrix (Fin m) (Fin m) ℝ) j j' :=
  blockDiagFin_apply_rr (maxMinWCore rho) (1 : Matrix (Fin m) (Fin m) ℝ) j j'

lemma maxMinW_entry_lr {m : ℕ} (rho : ℝ) (k : Fin 1) (j' : Fin m) :
    maxMinW rho m (Fin.castAdd m k) (Fin.natAdd 4 j') = 0 :=
  blockDiagFin_apply_lr (maxMinWCore rho) (1 : Matrix (Fin m) (Fin m) ℝ) k j'

lemma maxMinW_entry_rl {m : ℕ} (rho : ℝ) (j : Fin m) (k' : Fin 4) :
    maxMinW rho m (Fin.natAdd 1 j) (Fin.castAdd m k') = 0 :=
  blockDiagFin_apply_rl (maxMinWCore rho) (1 : Matrix (Fin m) (Fin m) ℝ) j k'

lemma maxMinVCore_opposite_01 : OppositeRow maxMinVCore (0 : Fin 4 → ℝ) 0 1 := by
  constructor
  · funext k
    fin_cases k <;> simp [maxMinVCore]
  · simp

lemma maxMinVCore_opposite_23 : OppositeRow maxMinVCore (0 : Fin 4 → ℝ) 2 3 := by
  constructor
  · funext k
    fin_cases k <;> simp [maxMinVCore]
  · simp

lemma maxMinV_opposite_01 (m : ℕ) :
    OppositeRow (maxMinV m) (0 : Fin (4 + m) → ℝ)
      (Fin.castAdd m (0 : Fin 4)) (Fin.castAdd m (1 : Fin 4)) := by
  constructor
  · have hrow := ((Layer.oppositeRow_blockDiagFin_inl_iff maxMinVCore
        (0 : Fin 4 → ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Fin m → ℝ)
        (0 : Fin 4) (1 : Fin 4)).mpr maxMinVCore_opposite_01).1
    simpa [maxMinV, finSumFinEquiv_apply_left] using hrow
  · simp

lemma maxMinV_opposite_23 (m : ℕ) :
    OppositeRow (maxMinV m) (0 : Fin (4 + m) → ℝ)
      (Fin.castAdd m (2 : Fin 4)) (Fin.castAdd m (3 : Fin 4)) := by
  constructor
  · have hrow := ((Layer.oppositeRow_blockDiagFin_inl_iff maxMinVCore
        (0 : Fin 4 → ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Fin m → ℝ)
        (2 : Fin 4) (3 : Fin 4)).mpr maxMinVCore_opposite_23).1
    simpa [maxMinV, finSumFinEquiv_apply_left] using hrow
  · simp

lemma card_le_two_of_not_both {U : Finset (Fin 4)}
    (h01 : ¬ ((0 : Fin 4) ∈ U ∧ (1 : Fin 4) ∈ U))
    (h23 : ¬ ((2 : Fin 4) ∈ U ∧ (3 : Fin 4) ∈ U)) : U.card ≤ 2 := by
  let P : Finset (Fin 4) := {0, 1}
  let Q : Finset (Fin 4) := {2, 3}
  have hU : U = (U ∩ P) ∪ (U ∩ Q) := by
    ext x
    fin_cases x <;> simp [P, Q]
  have hdisj : Disjoint (U ∩ P) (U ∩ Q) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hxP : x ∈ P := (Finset.mem_inter.mp hx).2
    have hxQ : x ∈ Q := (Finset.mem_inter.mp hx').2
    fin_cases x <;> simp [P, Q] at hxP hxQ
  have hP : (U ∩ P).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    have haU : a ∈ U := (Finset.mem_inter.mp ha).1
    have hbU : b ∈ U := (Finset.mem_inter.mp hb).1
    have haP : a ∈ P := (Finset.mem_inter.mp ha).2
    have hbP : b ∈ P := (Finset.mem_inter.mp hb).2
    rcases (by simpa [P] using haP : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by simpa [P] using hbP : b = 0 ∨ b = 1) with rfl | rfl <;>
      first
      | rfl
      | (exfalso; exact h01 ⟨haU, hbU⟩)
      | (exfalso; exact h01 ⟨hbU, haU⟩)
  have hQ : (U ∩ Q).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    have haU : a ∈ U := (Finset.mem_inter.mp ha).1
    have hbU : b ∈ U := (Finset.mem_inter.mp hb).1
    have haQ : a ∈ Q := (Finset.mem_inter.mp ha).2
    have hbQ : b ∈ Q := (Finset.mem_inter.mp hb).2
    rcases (by simpa [Q] using haQ : a = 2 ∨ a = 3) with rfl | rfl <;>
      rcases (by simpa [Q] using hbQ : b = 2 ∨ b = 3) with rfl | rfl <;>
      first
      | rfl
      | (exfalso; exact h23 ⟨haU, hbU⟩)
      | (exfalso; exact h23 ⟨hbU, haU⟩)
  rw [hU, Finset.card_union_of_disjoint hdisj]
  omega

lemma maxMinW_top_row_sq_le_one {m : ℕ} {rho : ℝ}
    (hrho : rho = 1 ∨ rho = -1) {T : Finset (Fin (4 + m))}
    (hT : T ∈ admissibleSets (maxMinV m) (0 : Fin (4 + m) → ℝ)) :
    ∑ k ∈ T, (maxMinW rho m (Fin.castAdd m (0 : Fin 1)) k) ^ 2 ≤ 1 := by
  classical
  let g : Fin 4 → Fin (4 + m) := fun k => Fin.castAdd m k
  let U : Finset (Fin 4) := Finset.univ.filter (fun k => g k ∈ T)
  have hsub : U.image g ⊆ T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    exact (Finset.mem_filter.mp hk).2
  have hzero : ∀ x ∈ T, x ∉ U.image g →
      (maxMinW rho m (Fin.castAdd m (0 : Fin 1)) x) ^ 2 = 0 := by
    intro x hxT hxnot
    cases hx : finSumFinEquiv.symm x with
    | inl k =>
      have hx' : x = finSumFinEquiv (Sum.inl k) := by
        rw [← hx, Equiv.apply_symm_apply]
      have hcast : g k = x := by
        rw [hx']
        simp [g, finSumFinEquiv_apply_left]
      have hkU : k ∈ U := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
        rw [hcast]
        exact hxT
      exact False.elim (hxnot (Finset.mem_image.mpr ⟨k, hkU, hcast⟩))
    | inr j =>
      have hx' : x = finSumFinEquiv (Sum.inr j) := by
        rw [← hx, Equiv.apply_symm_apply]
      have hz : maxMinW rho m (Fin.castAdd m (0 : Fin 1)) (Fin.natAdd 4 j) = 0 := by
        simpa using maxMinW_entry_lr (m := m) rho (0 : Fin 1) j
      rw [hx', finSumFinEquiv_apply_right, hz]
      simp
  have hinj : Set.InjOn g (U : Set (Fin 4)) := by
    intro a _ b _ h
    apply Fin.ext
    simpa [g] using congrArg Fin.val h
  have hsum : ∑ k ∈ T, (maxMinW rho m (Fin.castAdd m (0 : Fin 1)) k) ^ 2 =
      ∑ k ∈ U, (maxMinWCore rho 0 k) ^ 2 := by
    rw [← Finset.sum_subset hsub hzero]
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro k _
    have he := maxMinW_entry_ll (m := m) rho (0 : Fin 1) k
    simpa [g] using congrArg (fun x : ℝ => x ^ 2) he
  rw [hsum]
  have hadm : Admissible (maxMinV m) (0 : Fin (4 + m) → ℝ) T := by
    simpa [admissibleSets] using hT
  have hnot01 : ¬ ((0 : Fin 4) ∈ U ∧ (1 : Fin 4) ∈ U) := by
    rintro ⟨h0, h1⟩
    have h0T : g (0 : Fin 4) ∈ T := (Finset.mem_filter.mp h0).2
    have h1T : g (1 : Fin 4) ∈ T := (Finset.mem_filter.mp h1).2
    have hne : g (0 : Fin 4) ≠ g (1 : Fin 4) := by
      intro h
      have hv := congrArg Fin.val h
      simp [g] at hv
    exact hadm _ h0T _ h1T hne (by simpa [g] using maxMinV_opposite_01 m)
  have hnot23 : ¬ ((2 : Fin 4) ∈ U ∧ (3 : Fin 4) ∈ U) := by
    rintro ⟨h2, h3⟩
    have h2T : g (2 : Fin 4) ∈ T := (Finset.mem_filter.mp h2).2
    have h3T : g (3 : Fin 4) ∈ T := (Finset.mem_filter.mp h3).2
    have hne : g (2 : Fin 4) ≠ g (3 : Fin 4) := by
      intro h
      have hv := congrArg Fin.val h
      simp [g] at hv
    exact hadm _ h2T _ h3T hne (by simpa [g] using maxMinV_opposite_23 m)
  have hUcard : U.card ≤ 2 := card_le_two_of_not_both hnot01 hnot23
  have hcoef : ∀ k : Fin 4, (maxMinWCore rho 0 k) ^ 2 ≤ (1 / 2 : ℝ) := by
    intro k
    rcases hrho with rfl | rfl
    · fin_cases k <;> simp [maxMinWCore, invSqrt2_sq]
    · fin_cases k <;> simp [maxMinWCore, invSqrt2_sq]
  have hle : ∑ k ∈ U, (maxMinWCore rho 0 k) ^ 2 ≤ (U.card : ℝ) * (1 / 2) := by
    simpa using Finset.sum_le_card_nsmul U
      (fun k => (maxMinWCore rho 0 k) ^ 2) (1 / 2 : ℝ) (by
        intro k _
        exact hcoef k)
  have hcardcast : (U.card : ℝ) ≤ 2 := by exact_mod_cast hUcard
  nlinarith

lemma maxMinW_lower_row_sq_le_one {m : ℕ} (rho : ℝ) (j0 : Fin m)
    {T : Finset (Fin (4 + m))} :
    ∑ k ∈ T, (maxMinW rho m (Fin.natAdd 1 j0) k) ^ 2 ≤ 1 := by
  classical
  let g : Fin m → Fin (4 + m) := fun l => Fin.natAdd 4 l
  let V : Finset (Fin m) := Finset.univ.filter (fun l => g l ∈ T)
  have hsub : V.image g ⊆ T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
    exact (Finset.mem_filter.mp hl).2
  have hzero : ∀ x ∈ T, x ∉ V.image g →
      (maxMinW rho m (Fin.natAdd 1 j0) x) ^ 2 = 0 := by
    intro x hxT hxnot
    cases hx : finSumFinEquiv.symm x with
    | inl k =>
      have hx' : x = finSumFinEquiv (Sum.inl k) := by
        rw [← hx, Equiv.apply_symm_apply]
      have hz : maxMinW rho m (Fin.natAdd 1 j0) (Fin.castAdd m k) = 0 := by
        simpa using maxMinW_entry_rl (m := m) rho j0 k
      rw [hx', finSumFinEquiv_apply_left, hz]
      simp
    | inr l =>
      have hx' : x = finSumFinEquiv (Sum.inr l) := by
        rw [← hx, Equiv.apply_symm_apply]
      have hgl : g l = x := by
        rw [hx']
        simp [g, finSumFinEquiv_apply_right]
      have hlV : l ∈ V := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
        rw [hgl]
        exact hxT
      exact False.elim (hxnot (Finset.mem_image.mpr ⟨l, hlV, hgl⟩))
  have hinj : Set.InjOn g (V : Set (Fin m)) := by
    intro a _ b _ h
    apply Fin.ext
    simpa [g] using congrArg Fin.val h
  have hsum : ∑ k ∈ T, (maxMinW rho m (Fin.natAdd 1 j0) k) ^ 2 =
      ∑ l ∈ V, ((1 : Matrix (Fin m) (Fin m) ℝ) j0 l) ^ 2 := by
    rw [← Finset.sum_subset hsub hzero]
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro l _
    have he := maxMinW_entry_rr (m := m) rho j0 l
    simpa [g] using congrArg (fun x : ℝ => x ^ 2) he
  rw [hsum]
  by_cases hj : j0 ∈ V
  · have hsumid : ∑ l ∈ V, ((1 : Matrix (Fin m) (Fin m) ℝ) j0 l) ^ 2 = 1 := by
      rw [Finset.sum_eq_single j0]
      · simp
      · intro l _ hne
        simp [Matrix.one_apply, Ne.symm hne]
      · intro hnot
        exact False.elim (hnot hj)
    rw [hsumid]
  · have hsumid : ∑ l ∈ V, ((1 : Matrix (Fin m) (Fin m) ℝ) j0 l) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      have hne : j0 ≠ l := by
        intro h
        subst h
        exact hj hl
      simp [Matrix.one_apply, hne]
    rw [hsumid]
    norm_num

lemma basis_mul_zero {m : ℕ} {a b : Fin m} (hab : a ≠ b) (k : Fin m) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) a k) *
      ((1 : Matrix (Fin m) (Fin m) ℝ) b k) = 0 := by
  by_cases h : a = k
  · subst h
    simp [Matrix.one_apply, Ne.symm hab]
  · simp [Matrix.one_apply, h]

lemma maxMinW_dot_zero {m : ℕ} (rho : ℝ) {i j : Fin (1 + m)} (hij : i ≠ j)
    (k : Fin (4 + m)) :
    maxMinW rho m i k * maxMinW rho m j k = 0 := by
  cases hi : finSumFinEquiv.symm i with
  | inl ai =>
    have hi' : i = finSumFinEquiv (Sum.inl ai) := by
      rw [← hi, Equiv.apply_symm_apply]
    cases hj : finSumFinEquiv.symm j with
    | inl aj =>
      have hj' : j = finSumFinEquiv (Sum.inl aj) := by
        rw [← hj, Equiv.apply_symm_apply]
      have haij : ai = aj := Subsingleton.elim ai aj
      exact False.elim (hij (by rw [hi', hj', haij]))
    | inr aj =>
      have hj' : j = finSumFinEquiv (Sum.inr aj) := by
        rw [← hj, Equiv.apply_symm_apply]
      cases hk : finSumFinEquiv.symm k with
      | inl bk =>
        have hk' : k = finSumFinEquiv (Sum.inl bk) := by
          rw [← hk, Equiv.apply_symm_apply]
        rw [hi', hj', hk', finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          finSumFinEquiv_apply_left]
        have hz := maxMinW_entry_rl (m := m) rho aj bk
        simp [hz]
      | inr bk =>
        have hk' : k = finSumFinEquiv (Sum.inr bk) := by
          rw [← hk, Equiv.apply_symm_apply]
        rw [hi', hj', hk', finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          finSumFinEquiv_apply_right]
        have hz := maxMinW_entry_lr (m := m) rho ai bk
        simp [hz]
  | inr ai =>
    have hi' : i = finSumFinEquiv (Sum.inr ai) := by
      rw [← hi, Equiv.apply_symm_apply]
    cases hj : finSumFinEquiv.symm j with
    | inl aj =>
      have hj' : j = finSumFinEquiv (Sum.inl aj) := by
        rw [← hj, Equiv.apply_symm_apply]
      cases hk : finSumFinEquiv.symm k with
      | inl bk =>
        have hk' : k = finSumFinEquiv (Sum.inl bk) := by
          rw [← hk, Equiv.apply_symm_apply]
        rw [hi', hj', hk', finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_left]
        have hz := maxMinW_entry_rl (m := m) rho ai bk
        simp [hz]
      | inr bk =>
        have hk' : k = finSumFinEquiv (Sum.inr bk) := by
          rw [← hk, Equiv.apply_symm_apply]
        rw [hi', hj', hk', finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right]
        have hz := maxMinW_entry_lr (m := m) rho aj bk
        simp [hz]
    | inr aj =>
      have hj' : j = finSumFinEquiv (Sum.inr aj) := by
        rw [← hj, Equiv.apply_symm_apply]
      have haij : ai ≠ aj := by
        intro h
        apply hij
        rw [hi', hj', h]
      cases hk : finSumFinEquiv.symm k with
      | inl bk =>
        have hk' : k = finSumFinEquiv (Sum.inl bk) := by
          rw [← hk, Equiv.apply_symm_apply]
        rw [hi', hj', hk', finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
          finSumFinEquiv_apply_left]
        have h1 := maxMinW_entry_rl (m := m) rho ai bk
        have h2 := maxMinW_entry_rl (m := m) rho aj bk
        rw [h1, h2]; simp
      | inr bk =>
        have hk' : k = finSumFinEquiv (Sum.inr bk) := by
          rw [← hk, Equiv.apply_symm_apply]
        rw [hi', hj', hk', finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
          finSumFinEquiv_apply_right]
        have h1 := maxMinW_entry_rr (m := m) rho ai bk
        have h2 := maxMinW_entry_rr (m := m) rho aj bk
        rw [h1, h2]
        exact basis_mul_zero haij bk

lemma maxMinLayer2_boundOn {m : ℕ} {rho : ℝ} (hrho : rho = 1 ∨ rho = -1) :
    Layer.BoundOn (maxMinLayer2 rho m).W (maxMinLayer2 rho m).b
      (admissibleSets (maxMinLayer1 m).W (maxMinLayer1 m).b) 1 := by
  refine Matrix.boundOn_of_row_orth (maxMinLayer2 rho m).W (maxMinLayer2 rho m).b _
    (by norm_num) ?_ ?_
  · intro i j hij _ _ _
    apply Finset.sum_eq_zero
    intro k _
    exact maxMinW_dot_zero rho hij k
  · intro i T hT
    cases hi : finSumFinEquiv.symm i with
    | inl a =>
      have ha : a = 0 := Subsingleton.elim a 0
      have hi' : i = finSumFinEquiv (Sum.inl a) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi', ha, finSumFinEquiv_apply_left]
      have hT' : T ∈ admissibleSets (maxMinV m) (0 : Fin (4 + m) → ℝ) := by
        simpa [maxMinLayer1] using hT
      simpa [maxMinLayer2] using maxMinW_top_row_sq_le_one hrho hT'
    | inr a =>
      have hi' : i = finSumFinEquiv (Sum.inr a) := by
        rw [← hi, Equiv.apply_symm_apply]
      rw [hi', finSumFinEquiv_apply_right]
      simpa [maxMinLayer2] using maxMinW_lower_row_sq_le_one rho a

lemma maxMinNet_fineBound {m : ℕ} {rho : ℝ} (hrho : rho = 1 ∨ rho = -1) :
    Net.FineBound (maxMinNet rho m) {Finset.univ} 1 := by
  have hV := maxMinLayer1_boundOn m
  have hW := maxMinLayer2_boundOn (m := m) hrho
  have hf : Net.FineBound
      (Net.relu (maxMinLayer1 m) (Net.affine (maxMinLayer2 rho m)))
      {Finset.univ} (1 * 1) :=
    Net.FineBound.relu (maxMinLayer1 m) (Net.affine (maxMinLayer2 rho m))
      {Finset.univ} 1 1 hV
      (Net.FineBound.affine (maxMinLayer2 rho m)
        (admissibleSets (maxMinLayer1 m).W (maxMinLayer1 m).b) 1 hW)
  simpa [maxMinNet, ActNet.finish, ActNet.start] using hf

lemma maxMinNet_ssnppAux_le_one {m : ℕ} {rho : ℝ} (hrho : rho = 1 ∨ rho = -1)
    (hprev : ({Finset.univ} : Finset (Finset (Fin (2 + m)))).Nonempty) :
    Net.ssnppAux (maxMinNet rho m) {Finset.univ} hprev ≤ 1 :=
  Net.ssnppAux_le_of_fineBound (maxMinNet_fineBound (m := m) hrho) hprev


end LipschitzNN
