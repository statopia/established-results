import ParallelAct

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

lemma Layer.boundOn_univ_to_all {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {g : ℝ} (h : Layer.BoundOn A b {Finset.univ} g)
    (prev : Finset (Finset (Fin n))) : Layer.BoundOn A b prev g := by
  intro S T hS hT
  have hfull : submatrixNorm A S Finset.univ ≤ g := h S Finset.univ hS (by simp)
  unfold submatrixNorm at hfull ⊢
  let F : Matrix {i // i ∈ S} {j // j ∈ Finset.univ} ℝ :=
    A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ Finset.univ} => j.1)
  let B : Matrix {i // i ∈ S} (Fin n) ℝ :=
    A.submatrix (fun i : {i // i ∈ S} => i.1) _root_.id
  let e : {j // j ∈ Finset.univ} ≃ Fin n :=
    Equiv.subtypeUnivEquiv (fun _ : Fin n => Finset.mem_univ _)
  have hFB : B = F.reindex (Equiv.refl {i // i ∈ S}) e := by
    ext i j
    simp [F, B, e]
  have hnormB : ‖B‖ ≤ g := by
    have hEq : ‖B‖ = ‖F‖ := by
      rw [hFB, Matrix.norm_reindex_eq]
    rw [hEq]
    exact hfull
  have hle := Matrix.norm_colsub_le B T
  have hBeq : B.submatrix _root_.id (fun j : {j // j ∈ T} => j.1) =
      A.submatrix (fun i : {i // i ∈ S} => i.1)
        (fun j : {j // j ∈ T} => j.1) := by
    ext i j
    rfl
  rw [hBeq] at hle
  exact hle.trans hnormB

namespace ActNet

lemma fineBound_univ_to_all : {d m : ℕ} → (net : ActNet d m) →
    ∀ {g : ℝ} (prev : Finset (Finset (Fin d))),
    FineBound net {Finset.univ} g → FineBound net prev g
  | _, _, .id d, g, prev, h => by
      cases h
      exact FineBound.id d prev
  | _, _, .relu L rest, g, prev, h => by
      cases h with
      | relu _ _ _ g₁ g₂ hg₁ hg₂ hL hRest =>
          exact FineBound.relu L rest prev g₁ g₂ hg₁ hg₂
            (Layer.boundOn_univ_to_all hL prev)
            hRest

/-- Compose fine-bound activation networks while preserving the product certificate. -/
lemma comp_fineBound : {n m k : ℕ} → (a : ActNet n m) → (b : ActNet m k) →
    {prev : Finset (Finset (Fin n))} → {g₁ g₂ : ℝ} →
    FineBound a prev g₁ →
    FineBound b ({Finset.univ} : Finset (Finset (Fin m))) g₂ →
    FineBound (comp a b) prev (g₁ * g₂)
  | _, _, _, .id _, b, prev, g₁, g₂, ha, hb => by
      cases ha
      have hb' : FineBound b prev g₂ := fineBound_univ_to_all b prev hb
      simpa using hb'
  | _, _, _, .relu L rest, b, prev, g₁, g₂, ha, hb => by
      cases ha with
      | relu _ _ _ gL gR hgL hgR hL hRest =>
          have hcomp : FineBound (comp rest b)
              (admissibleSets L.W L.b) (gR * g₂) :=
            comp_fineBound rest b hRest hb
          have hres := FineBound.relu L (comp rest b) prev gL (gR * g₂)
            hgL (mul_nonneg hgR (fineBound_nonneg hb)) hL hcomp
          convert hres using 1
          ring

end ActNet

/-- Exact fine-bound factor of the binary product block. -/
noncomputable def binFactor (B : ℕ) : ℝ :=
  (Real.sqrt (3 / 2 : ℝ) * ∏ j ∈ Finset.range (B - 1), sqRefineFactor (j + 1)) *
    binOutFactor B

/-- The binary-product network with its affine readout promoted to an activation layer. -/
noncomputable def binActFull (B : ℕ) : ActNet 2 1 :=
  ActNet.append (binAct B) (binOutLayer B)

lemma depth_binActFull {B : ℕ} (hB : 1 ≤ B) : (binActFull B).depth = B + 1 := by
  simp [binActFull, ActNet.depth_append, depth_binAct hB]

lemma width_binActFull (B : ℕ) : (binActFull B).width ≤ 9 := by
  unfold binActFull
  rw [ActNet.width_append]
  apply max_le
  · cases B with
    | zero => simpa [binAct] using width_binActFrom 0
    | succ k => simpa [binAct] using width_binActFrom k
  · norm_num

lemma binActFull_eval {B : ℕ} (hB : 1 ≤ B) (x : Fin 2 → ℝ)
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) (hy0 : 0 ≤ x 1) (hy1 : x 1 ≤ 1) :
    ActNet.evalVec (binActFull B) x 0 = Net.evalVec (binaryNet B) x 0 := by
  have hfin : ActNet.evalVec (binActFull B) x =
      reluVec (Net.evalVec (binaryNet B) x) := by
    rw [binActFull, ActNet.evalVec_append]
    have hbin : Net.evalVec (binaryNet B) x =
        (binOutLayer B).apply (ActNet.evalVec (binAct B) x) := by
      simp [binaryNet, ActNet.evalVec_finish]
    rw [hbin]
  rw [hfin]
  have hnn := binaryNet_nonneg hB x hx0 hx1 hy0 hy1
  simp [reluVec, hnn]

lemma binActFull_fineBound {B : ℕ} (hB : 1 ≤ B) :
    ActNet.FineBound (binActFull B) {Finset.univ} (binFactor B) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
  have hF : ActNet.FineBound (binActFrom k) {Finset.univ}
      (Real.sqrt (3 / 2 : ℝ) * ∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) :=
    binActFrom_fineBound k
  have hBound : Layer.BoundOn (binOutLayer (k + 1)).W (binOutLayer (k + 1)).b
      (ActNet.tailPrev (binActFrom k) {Finset.univ}) (binOutFactor (k + 1)) :=
    binOutLayer_boundOn (k + 1) (prevFam := ActNet.tailPrev (binActFrom k) {Finset.univ})
      (fun T hT g => tailPrev_binActFrom_omit k hT g)
  have hApp := ActNet.fineBound_append (binActFrom k) (binOutLayer (k + 1)) hF
    (binOutFactor_nonneg (k + 1)) hBound
  simpa [binActFull, binAct, binFactor, Nat.add_sub_cancel] using hApp

lemma binFactor_nonneg (B : ℕ) : 0 ≤ binFactor B := by
  unfold binFactor
  exact mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg (by
      intro i hi; exact sqRefineFactor_nonneg _)))
    (binOutFactor_nonneg B)

lemma binFactor_le {B : ℕ} (hB : 1 ≤ B) :
    binFactor B ≤ 3 * Real.sqrt (2 * Real.exp 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
  unfold binFactor binOutFactor
  rw [show k + 1 - 1 = k by omega]
  have hrewrite : Real.sqrt (3 / 2 : ℝ) *
        (∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) *
        (2 * Real.sqrt 3 * sqOutFactor (k + 1)) =
      (Real.sqrt (3 / 2 : ℝ) * (2 * Real.sqrt 3)) *
        ((∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) * sqOutFactor (k + 1)) := by
    ring
  rw [hrewrite, sqrt_three_halves_mul]
  have hprod := sqRefine_prod_le (k + 1) (by omega)
  have hprod' : Real.sqrt 2 *
      ((∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) * sqOutFactor (k + 1)) ≤
      Real.sqrt (2 * Real.exp 1) := by
    simpa [mul_assoc] using hprod
  calc
    (3 * Real.sqrt 2) *
        ((∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) * sqOutFactor (k + 1))
        = 3 * (Real.sqrt 2 *
            ((∏ j ∈ Finset.range k, sqRefineFactor (j + 1)) * sqOutFactor (k + 1))) := by
          ring
    _ ≤ 3 * Real.sqrt (2 * Real.exp 1) :=
          mul_le_mul_of_nonneg_left hprod' (by norm_num)

/-- Affine padding by ones to a larger coordinate count. -/
noncomputable def padLayer (k P : ℕ) (h : k ≤ P) : Layer P k where
  W := Matrix.of fun i j => if i = Fin.castLE h j then (1 : ℝ) else 0
  b := fun i => if i.val < k then 0 else 1

lemma padLayer_apply {k P : ℕ} (h : k ≤ P) (x : Fin k → ℝ) (i : Fin P) :
    (padLayer k P h).apply x i =
      if hi : i.val < k then x ⟨i.val, hi⟩ else 1 := by
  rw [Layer.apply, padLayer]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
  by_cases hik : i.val < k
  · rw [if_pos hik]
    have hrow : (∑ j : Fin k, (if i = Fin.castLE h j then (1 : ℝ) else 0) * x j) =
        x ⟨i.val, hik⟩ := by
      rw [Finset.sum_eq_single (⟨i.val, hik⟩ : Fin k)]
      · have heq : i = Fin.castLE h ⟨i.val, hik⟩ := by
          apply Fin.ext
          rfl
        rw [if_pos heq, one_mul]
      · intro j _ hne
        have hneq : i ≠ Fin.castLE h j := by
          intro hEq
          apply hne
          apply Fin.ext
          have hv := congrArg Fin.val hEq
          simpa using hv.symm
        simp [hneq]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [hrow]
    simp [hik]
  · rw [if_neg hik]
    have hrow : (∑ j : Fin k, (if i = Fin.castLE h j then (1 : ℝ) else 0) * x j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hneq : i ≠ Fin.castLE h j := by
        intro hEq
        apply hik
        have hv := congrArg Fin.val hEq
        rw [hv]
        exact j.2
      simp [hneq]
    rw [hrow]
    simp [hik]

lemma padLayer_boundOn {k P : ℕ} (h : k ≤ P) (prev : Finset (Finset (Fin k))) :
    Layer.BoundOn (padLayer k P h).W (padLayer k P h).b prev 1 := by
  intro S T _ _
  unfold submatrixNorm
  let A : Matrix {i // i ∈ S} {j // j ∈ T} ℝ :=
    (padLayer k P h).W.submatrix (fun i : {i // i ∈ S} => i.1)
      (fun j : {j // j ∈ T} => j.1)
  change ‖A‖ ≤ 1
  refine Matrix.norm_le_of_row_orth A (by norm_num) ?_ ?_
  · intro i i' hii
    apply Finset.sum_eq_zero
    intro j _
    simp only [A, Matrix.submatrix_apply, padLayer, Matrix.of_apply]
    by_cases h1 : i.1 = Fin.castLE h j.1 <;> by_cases h2 : i'.1 = Fin.castLE h j.1
    · apply False.elim
      apply hii
      exact Subtype.ext (h1.trans h2.symm)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  · intro i
    by_cases hik : i.1.val < k
    · let j0 : Fin k := ⟨i.1.val, hik⟩
      have hi_eq : i.1 = Fin.castLE h j0 := by
        apply Fin.ext
        rfl
      by_cases hj0 : j0 ∈ T
      · have hsum : (∑ j : {j // j ∈ T}, (A i j) ^ 2) = 1 := by
          rw [Finset.sum_eq_single (⟨j0, hj0⟩ : {j // j ∈ T})]
          · simp [A, padLayer, hi_eq]
          · intro j _ hne
            have hneq : i.1 ≠ Fin.castLE h j.1 := by
              intro hEq
              apply hne
              apply Subtype.ext
              apply Fin.ext
              have hv := congrArg Fin.val hEq
              simpa [j0] using hv.symm
            simp [A, padLayer, hneq]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ _))
        rw [hsum]
        norm_num
      · have hsum : (∑ j : {j // j ∈ T}, (A i j) ^ 2) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          have hneq : i.1 ≠ Fin.castLE h j.1 := by
            intro hEq
            apply hj0
            have hv := congrArg Fin.val hEq
            have hjv : j.1.val = i.1.val := by simpa using hv.symm
            have hjeq : j.1 = j0 := by
              apply Fin.ext
              simpa [j0] using hjv
            simpa [hjeq] using j.2
          simp [A, padLayer, hneq]
        rw [hsum]
        norm_num
    · have hsum : (∑ j : {j // j ∈ T}, (A i j) ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hneq : i.1 ≠ Fin.castLE h j.1 := by
          intro hEq
          apply hik
          have hv := congrArg Fin.val hEq
          rw [hv]
          exact j.1.2
        simp [A, padLayer, hneq]
      rw [hsum]
      norm_num

end LipschitzNN

namespace LipschitzNN

lemma blockJoin_eta {n k : ℕ} (x : Fin (n * k) → ℝ) :
    blockJoin (fun g : Fin n => fun j : Fin k => x (finProdFinEquiv (g, j))) = x := by
  funext i
  have h := congrArg x (Equiv.apply_symm_apply finProdFinEquiv i)
  simpa [blockJoin] using h

/-- Project `n` parallel scalar blocks (each of size one) to one scalar per block. -/
noncomputable def projScalarLayer (n : ℕ) : Layer n (n * 1) where
  W := Matrix.of fun i j => if j = finProdFinEquiv (i, (0 : Fin 1)) then (1 : ℝ) else 0
  b := 0

lemma projScalarLayer_apply (n : ℕ) (x : Fin (n * 1) → ℝ) (i : Fin n) :
    (projScalarLayer n).apply x i = x (finProdFinEquiv (i, (0 : Fin 1))) := by
  rw [Layer.apply, projScalarLayer]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.zero_apply, add_zero]
  rw [Finset.sum_eq_single (finProdFinEquiv (i, (0 : Fin 1)))]
  · simp
  · intro j _ hj
    have hne : j ≠ finProdFinEquiv (i, (0 : Fin 1)) := hj
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

lemma projScalarLayer_boundOn (n : ℕ) (prev : Finset (Finset (Fin (n * 1)))) :
    Layer.BoundOn (projScalarLayer n).W (projScalarLayer n).b prev 1 := by
  intro S T _ _
  unfold submatrixNorm
  let A : Matrix {i // i ∈ S} {j // j ∈ T} ℝ :=
    (projScalarLayer n).W.submatrix (fun i : {i // i ∈ S} => i.1)
      (fun j : {j // j ∈ T} => j.1)
  change ‖A‖ ≤ 1
  refine Matrix.norm_le_of_row_orth A (by norm_num) ?_ ?_
  · intro i i' hii
    apply Finset.sum_eq_zero
    intro j _
    simp only [A, Matrix.submatrix_apply, projScalarLayer, Matrix.of_apply]
    by_cases h1 : j.1 = finProdFinEquiv (i.1, (0 : Fin 1)) <;>
      by_cases h2 : j.1 = finProdFinEquiv (i'.1, (0 : Fin 1))
    · apply False.elim
      apply hii
      have hEq := h1.symm.trans h2
      have hpair := finProdFinEquiv.injective hEq
      exact Subtype.ext (congrArg Prod.fst hpair)
    · have hne : finProdFinEquiv (i.1, (0 : Fin 1)) ≠
          finProdFinEquiv (i'.1, (0 : Fin 1)) := by
        intro hEq
        apply hii
        exact Subtype.ext (congrArg Prod.fst (finProdFinEquiv.injective hEq))
      simp [h1, h2, hne]
    · have hne : finProdFinEquiv (i'.1, (0 : Fin 1)) ≠
          finProdFinEquiv (i.1, (0 : Fin 1)) := by
        intro hEq
        apply hii
        exact (Subtype.ext (congrArg Prod.fst (finProdFinEquiv.injective hEq))).symm
      simp [h1, h2, hne]
    · simp [h1, h2]
  · intro i
    by_cases hmem : finProdFinEquiv (i.1, (0 : Fin 1)) ∈ T
    · have hsum : (∑ j : {j // j ∈ T}, (A i j) ^ 2) = 1 := by
        rw [Finset.sum_eq_single
          (⟨finProdFinEquiv (i.1, (0 : Fin 1)), hmem⟩ : {j // j ∈ T})]
        · simp [A, projScalarLayer]
        · intro j _ hne
          have hneq : j.1 ≠ finProdFinEquiv (i.1, (0 : Fin 1)) := by
            intro hEq
            apply hne
            exact Subtype.ext hEq
          simp [A, projScalarLayer, hneq]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      rw [hsum]
      norm_num
    · have hsum : (∑ j : {j // j ∈ T}, (A i j) ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hneq : j.1 ≠ finProdFinEquiv (i.1, (0 : Fin 1)) := by
          intro hEq
          apply hmem
          rw [← hEq]
          exact j.2
        simp [A, projScalarLayer, hneq]
      rw [hsum]
      norm_num

/-- One parallel product stage, flattened back to one scalar per pair. -/
noncomputable def productStage (n B : ℕ) : ActNet (n * 2) n :=
  ActNet.append (ActNet.par n (binActFull B)) (projScalarLayer n)

lemma evalVec_productStage (n B : ℕ) (x : Fin (n * 2) → ℝ) (i : Fin n) :
    ActNet.evalVec (productStage n B) x i =
      ActNet.evalVec (binActFull B)
        (fun k : Fin 2 => x (finProdFinEquiv (i, k))) 0 := by
  unfold productStage
  rw [ActNet.evalVec_append]
  have hpar : ActNet.evalVec (ActNet.par n (binActFull B)) x =
      blockJoin (fun g : Fin n =>
        ActNet.evalVec (binActFull B)
          (fun k : Fin 2 => x (finProdFinEquiv (g, k)))) := by
    have hx : x = blockJoin (fun g : Fin n => fun k : Fin 2 =>
        x (finProdFinEquiv (g, k))) := (blockJoin_eta x).symm
    conv_lhs => rw [hx]
    rw [ActNet.evalVec_par]
  rw [hpar]
  change reluVec ((projScalarLayer n).apply
    (blockJoin (fun g : Fin n =>
      ActNet.evalVec (binActFull B)
        (fun k : Fin 2 => x (finProdFinEquiv (g, k)))))) i = _
  rw [reluVec, projScalarLayer_apply]
  have hnonneg : 0 ≤ blockJoin (fun g : Fin n =>
      ActNet.evalVec (binActFull B)
        (fun k : Fin 2 => x (finProdFinEquiv (g, k))))
      (finProdFinEquiv (i, (0 : Fin 1))) := by
    rw [blockJoin_apply]
    rw [binActFull, ActNet.evalVec_append]
    change 0 ≤ reluVec _ 0
    simp only [reluVec]
    exact le_max_right _ 0
  rw [max_eq_left hnonneg]
  simp [blockJoin]

/-- Balanced product stages on `2^m` inputs. -/
noncomputable def prodCore (B : ℕ) : (m : ℕ) → ActNet (2 ^ m) 1
  | 0 => ActNet.id 1
  | m + 1 => ActNet.comp (productStage (2 ^ m) B) (prodCore B m)

lemma depth_productStage {n B : ℕ} (hB : 1 ≤ B) :
    (productStage n B).depth = B + 2 := by
  unfold productStage
  rw [ActNet.depth_append, ActNet.depth_par, depth_binActFull hB]

lemma width_productStage_le (n B : ℕ) : (productStage n B).width ≤ 10 * n := by
  unfold productStage
  rw [ActNet.width_append]
  have hpar := ActNet.width_par_le (n := n) (binActFull B)
  have hbin := width_binActFull B
  apply max_le
  · calc
      (ActNet.par n (binActFull B)).width ≤ n * (binActFull B).width := hpar
      _ ≤ n * 9 := Nat.mul_le_mul_left _ hbin
      _ ≤ 10 * n := by
        calc
          n * 9 ≤ n * 10 := Nat.mul_le_mul_left n (by norm_num)
          _ = 10 * n := Nat.mul_comm n 10
  · nlinarith

lemma width_productStage_le_nine (n B : ℕ) : (productStage n B).width ≤ 9 * n := by
  unfold productStage
  rw [ActNet.width_append]
  have hpar := ActNet.width_par_le (n := n) (binActFull B)
  have hbin := width_binActFull B
  apply max_le
  · calc
      (ActNet.par n (binActFull B)).width ≤ n * (binActFull B).width := hpar
      _ ≤ n * 9 := Nat.mul_le_mul_left _ hbin
      _ = 9 * n := Nat.mul_comm n 9
  · nlinarith

lemma fineBound_productStage {n B : ℕ} (hB : 1 ≤ B) :
    ActNet.FineBound (productStage n B) ({Finset.univ} : Finset (Finset (Fin (n * 2))))
      (binFactor B) := by
  unfold productStage
  have hpar : ActNet.FineBound (ActNet.par n (binActFull B))
      (parPrevFamily n ({Finset.univ} : Finset (Finset (Fin 2)))) (binFactor B) :=
    ActNet.fineBound_par n (binActFull B) (binActFull_fineBound hB) (by simp)
  rw [parPrevFamily_univ n 2] at hpar
  have hproj : Layer.BoundOn (projScalarLayer n).W (projScalarLayer n).b
      (ActNet.tailPrev (ActNet.par n (binActFull B)) {Finset.univ}) 1 :=
    projScalarLayer_boundOn n _
  have happ := ActNet.fineBound_append (ActNet.par n (binActFull B)) (projScalarLayer n)
    hpar (by norm_num) hproj
  simpa using happ

lemma depth_prodCore {B : ℕ} (hB : 1 ≤ B) (m : ℕ) :
    (prodCore B m).depth = m * (B + 2) := by
  induction m with
  | zero => simp [prodCore, ActNet.depth]
  | succ m ih =>
      simp only [prodCore, ActNet.depth_comp, depth_productStage hB, ih]
      ring

lemma width_prodCore_le (B m : ℕ) :
    (prodCore B m).width ≤ 10 * 2 ^ m := by
  induction m with
  | zero => simp [prodCore, ActNet.width]
  | succ m ih =>
      rw [prodCore]
      have hstage := width_productStage_le (2 ^ m) B
      have hpow : 10 * 2 ^ m ≤ 10 * 2 ^ (m + 1) := by
        calc
          10 * 2 ^ m ≤ (10 * 2 ^ m) * 2 := Nat.le_mul_of_pos_right _ (by norm_num)
          _ = 10 * 2 ^ (m + 1) := by
            rw [pow_succ]
            ring
      refine (ActNet.width_comp (productStage (2 ^ m) B) (prodCore B m)).trans ?_
      apply max_le
      · calc
          (productStage (2 ^ m) B).width ≤ 10 * 2 ^ m := hstage
          _ ≤ 10 * 2 ^ (m + 1) := hpow
      · exact ih.trans hpow

lemma width_prodCore_succ_le (B m : ℕ) :
    (prodCore B (m + 1)).width ≤ 10 * 2 ^ m := by
  induction m with
  | zero =>
      rw [prodCore]
      refine (ActNet.width_comp (productStage 1 B) (prodCore B 0)).trans ?_
      apply max_le
      · simpa using width_productStage_le 1 B
      · simp [prodCore, ActNet.width]
  | succ m ih =>
      rw [prodCore]
      refine (ActNet.width_comp (productStage (2 ^ (m + 1)) B) (prodCore B (m + 1))).trans ?_
      apply max_le
      · calc
          (productStage (2 ^ (m + 1)) B).width ≤ 10 * 2 ^ (m + 1) :=
            width_productStage_le _ _
          _ = 10 * 2 ^ (m + 1) := rfl
      · calc
          (prodCore B (m + 1)).width ≤ 10 * 2 ^ m := ih
          _ ≤ 10 * 2 ^ (m + 1) := by
            rw [pow_succ]
            nlinarith

lemma fineBound_prodCore {B : ℕ} (hB : 1 ≤ B) (m : ℕ) :
    ActNet.FineBound (prodCore B m) {Finset.univ} (binFactor B ^ m) := by
  induction m with
  | zero =>
      simpa [prodCore] using
        (ActNet.FineBound.id 1 ({Finset.univ} : Finset (Finset (Fin 1))))
  | succ m ih =>
      rw [prodCore]
      have hstage := fineBound_productStage (n := 2 ^ m) hB
      have hcomp := ActNet.comp_fineBound (productStage (2 ^ m) B) (prodCore B m) hstage ih
      have hpoweq : binFactor B * binFactor B ^ m = binFactor B ^ (m + 1) := by
        rw [pow_succ]
        ring
      rw [hpoweq] at hcomp
      exact hcomp

lemma evalVec_prodCore_succ (B m : ℕ) (x : Fin (2 ^ (m + 1)) → ℝ) :
    ActNet.evalVec (prodCore B (m + 1)) x 0 =
      ActNet.evalVec (prodCore B m)
        (fun j : Fin (2 ^ m) =>
          ActNet.evalVec (binActFull B)
            (fun i : Fin 2 => x (finProdFinEquiv (j, i))) 0) 0 := by
  rw [prodCore, ActNet.evalVec_comp]
  have hinner : ActNet.evalVec (productStage (2 ^ m) B) x =
      fun j : Fin (2 ^ m) => ActNet.evalVec (binActFull B)
        (fun i : Fin 2 => x (finProdFinEquiv (j, i))) 0 := by
    funext j
    exact evalVec_productStage (2 ^ m) B x j
  rw [hinner]

lemma binActFull_range {B : ℕ} (hB : 1 ≤ B) (x : Fin 2 → ℝ)
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) (hy0 : 0 ≤ x 1) (hy1 : x 1 ≤ 1) :
    0 ≤ ActNet.evalVec (binActFull B) x 0 ∧
      ActNet.evalVec (binActFull B) x 0 ≤ 1 := by
  have hev := binActFull_eval hB x hx0 hx1 hy0 hy1
  exact ⟨by rw [hev]; exact binaryNet_nonneg hB x hx0 hx1 hy0 hy1,
    by rw [hev]; exact binaryNet_le_one hB x hx0 hx1 hy0 hy1⟩

lemma prodCore_mem_unit {B : ℕ} (hB : 1 ≤ B) (m : ℕ) (x : Fin (2 ^ m) → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    0 ≤ ActNet.evalVec (prodCore B m) x 0 ∧
      ActNet.evalVec (prodCore B m) x 0 ≤ 1 := by
  induction m with
  | zero =>
      simpa [prodCore, ActNet.evalVec] using hx 0
  | succ m ih =>
      rw [evalVec_prodCore_succ]
      apply ih
      intro j
      exact binActFull_range hB (fun k : Fin 2 => x (finProdFinEquiv (j, k)))
        (hx (finProdFinEquiv (j, 0))).1 (hx (finProdFinEquiv (j, 0))).2
        (hx (finProdFinEquiv (j, 1))).1 (hx (finProdFinEquiv (j, 1))).2

lemma binaryNet_zero_of_left {D : ℕ} (hD : 1 ≤ D) {z : Fin 2 → ℝ}
    (hz0 : z 0 = 0) (hz1 : 0 ≤ z 1) (hz1' : z 1 ≤ 1) :
    Net.evalVec (binaryNet D) z 0 = 0 := by
  have hz : z = fun i : Fin 2 => if i.val = 0 then (0 : ℝ) else z 1 := by
    funext i
    fin_cases i <;> simp [hz0]
  rw [hz]
  exact binaryNet_zero_left hD hz1 hz1'

lemma binaryNet_zero_of_right {D : ℕ} (hD : 1 ≤ D) {z : Fin 2 → ℝ}
    (hz1 : z 1 = 0) (hz0 : 0 ≤ z 0) (hz0' : z 0 ≤ 1) :
    Net.evalVec (binaryNet D) z 0 = 0 := by
  have hz : z = fun i : Fin 2 => if i.val = 1 then (0 : ℝ) else z 0 := by
    funext i
    fin_cases i <;> simp [hz1]
  rw [hz]
  exact binaryNet_zero_right hD hz0 hz0'

lemma prodCore_zero {B : ℕ} (hB : 1 ≤ B) (m : ℕ) (x : Fin (2 ^ m) → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hzero : ∃ i : Fin (2 ^ m), x i = 0) :
    ActNet.evalVec (prodCore B m) x 0 = 0 := by
  induction m with
  | zero =>
      obtain ⟨i, hi⟩ := hzero
      fin_cases i
      simpa [prodCore] using hi
  | succ m ih =>
      rw [evalVec_prodCore_succ]
      obtain ⟨i, hi⟩ := hzero
      let p := finProdFinEquiv.symm i
      let j : Fin (2 ^ m) := p.1
      let r : Fin 2 := p.2
      have hip : finProdFinEquiv (j, r) = i := Equiv.apply_symm_apply _ _
      let z : Fin 2 → ℝ := fun k => x (finProdFinEquiv (j, k))
      have hzr : z r = 0 := by
        change x (finProdFinEquiv (j, r)) = 0
        exact (congrArg x hip).trans hi
      have hzrange : ∀ k : Fin 2, 0 ≤ z k ∧ z k ≤ 1 := by
        intro k
        exact hx (finProdFinEquiv (j, k))
      have hpairzero : ActNet.evalVec (binActFull B) z 0 = 0 := by
        rw [binActFull_eval hB z (hzrange 0).1 (hzrange 0).2 (hzrange 1).1 (hzrange 1).2]
        have hcases : r = 0 ∨ r = 1 := by
          by_cases h : r.val = 0
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext (by have := r.isLt; omega))
        rcases hcases with h0 | h1
        · rw [h0] at hzr
          exact binaryNet_zero_of_left hB hzr (hzrange 1).1 (hzrange 1).2
        · rw [h1] at hzr
          exact binaryNet_zero_of_right hB hzr (hzrange 0).1 (hzrange 0).2
      apply ih
      · intro j'
        exact binActFull_range hB (fun k : Fin 2 => x (finProdFinEquiv (j', k)))
          (hx (finProdFinEquiv (j', 0))).1 (hx (finProdFinEquiv (j', 0))).2
          (hx (finProdFinEquiv (j', 1))).1 (hx (finProdFinEquiv (j', 1))).2
      · exact ⟨j, hpairzero⟩

lemma abs_mul_sub_mul_le {a b c d : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    |a * b - c * d| ≤ |a - c| + |b - d| := by
  have hident : a * b - c * d = a * (b - d) + d * (a - c) := by ring
  have hA : |a| ≤ 1 := abs_le.mpr ⟨by linarith, ha1⟩
  have hD : |d| ≤ 1 := abs_le.mpr ⟨by linarith, hd1⟩
  calc
    |a * b - c * d| = |a * (b - d) + d * (a - c)| := by rw [hident]
    _ ≤ |a * (b - d)| + |d * (a - c)| := abs_add_le _ _
    _ = |a| * |b - d| + |d| * |a - c| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |b - d| + 1 * |a - c| := by
      gcongr
    _ = |a - c| + |b - d| := by ring

lemma abs_prod_sub_prod_le_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      have ha' : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 :=
        fun i hi => ha i (Finset.mem_insert_of_mem hi)
      have hb' : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1 :=
        fun i hi => hb i (Finset.mem_insert_of_mem hi)
      have hA0 : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg (fun i hi => (ha' i hi).1)
      have hA1 : (∏ i ∈ s, a i) ≤ 1 :=
        Finset.prod_le_one (fun i hi => (ha' i hi).1) (fun i hi => (ha' i hi).2)
      have hB0 : 0 ≤ ∏ i ∈ s, b i := Finset.prod_nonneg (fun i hi => (hb' i hi).1)
      have hB1 : (∏ i ∈ s, b i) ≤ 1 :=
        Finset.prod_le_one (fun i hi => (hb' i hi).1) (fun i hi => (hb' i hi).2)
      rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
      calc
        |a x * (∏ i ∈ s, a i) - b x * (∏ i ∈ s, b i)|
            ≤ |a x - b x| + |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| :=
              abs_mul_sub_mul_le (ha x (Finset.mem_insert_self x s)).1
                (ha x (Finset.mem_insert_self x s)).2 hB0 hB1
        _ ≤ |a x - b x| + ∑ i ∈ s, |a i - b i| := by
          gcongr
          exact ih ha' hb'

lemma abs_prod_sub_prod_le_sum {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    |(∏ i, a i) - (∏ i, b i)| ≤ ∑ i, |a i - b i| := by
  simpa using abs_prod_sub_prod_le_sum_finset Finset.univ a b
    (fun i _ => ha i) (fun i _ => hb i)

lemma prod_reindex_pairs {n : ℕ} (x : Fin (n * 2) → ℝ) :
    (∏ i : Fin (n * 2), x i) =
      ∏ j : Fin n,
        (x (finProdFinEquiv (j, (0 : Fin 2))) * x (finProdFinEquiv (j, (1 : Fin 2)))) := by
  calc
    (∏ i : Fin (n * 2), x i) = ∏ p : Fin n × Fin 2, x (finProdFinEquiv p) := by
      exact (Equiv.prod_comp finProdFinEquiv (fun i : Fin (n * 2) => x i)).symm
    _ = ∏ j : Fin n, ∏ k : Fin 2, x (finProdFinEquiv (j, k)) :=
      Fintype.prod_prod_type (fun p : Fin n × Fin 2 => x (finProdFinEquiv p))
    _ = ∏ j : Fin n,
        (x (finProdFinEquiv (j, (0 : Fin 2))) * x (finProdFinEquiv (j, (1 : Fin 2)))) := by
      refine Finset.prod_congr rfl ?_
      intro j _
      exact Fin.prod_univ_two (fun k : Fin 2 => x (finProdFinEquiv (j, k)))

lemma prodCore_error {B : ℕ} (hB : 1 ≤ B) (m : ℕ) (x : Fin (2 ^ m) → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    |ActNet.evalVec (prodCore B m) x 0 - ∏ i, x i| ≤
      6 * ((2 : ℝ) ^ m - 1) * (1 / 2 : ℝ) ^ (2 * B) := by
  induction m with
  | zero =>
      simp [prodCore, ActNet.evalVec]
  | succ m ih =>
      let y : Fin (2 ^ m) → ℝ := fun j =>
        ActNet.evalVec (binActFull B)
          (fun k : Fin 2 => x (finProdFinEquiv (j, k))) 0
      let a : Fin (2 ^ m) → ℝ := fun j => x (finProdFinEquiv (j, (0 : Fin 2)))
      let b : Fin (2 ^ m) → ℝ := fun j => x (finProdFinEquiv (j, (1 : Fin 2)))
      have hy : ∀ j, 0 ≤ y j ∧ y j ≤ 1 := by
        intro j
        exact binActFull_range hB (fun k : Fin 2 => x (finProdFinEquiv (j, k)))
          (hx (finProdFinEquiv (j, 0))).1 (hx (finProdFinEquiv (j, 0))).2
          (hx (finProdFinEquiv (j, 1))).1 (hx (finProdFinEquiv (j, 1))).2
      have ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1 := fun j => hx (finProdFinEquiv (j, 0))
      have hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1 := fun j => hx (finProdFinEquiv (j, 1))
      have hab : ∀ j, 0 ≤ a j * b j ∧ a j * b j ≤ 1 := by
        intro j
        constructor
        · exact mul_nonneg (ha j).1 (hb j).1
        · nlinarith [(ha j).1, (ha j).2, (hb j).1, (hb j).2]
      have hpair : ∀ j, |y j - a j * b j| ≤ 6 * (1 / 2 : ℝ) ^ (2 * B) := by
        intro j
        have hev := binActFull_eval hB (fun k : Fin 2 => x (finProdFinEquiv (j, k)))
          (ha j).1 (ha j).2 (hb j).1 (hb j).2
        have herr := binaryNet_error hB (fun k : Fin 2 => x (finProdFinEquiv (j, k)))
          (ha j).1 (ha j).2 (hb j).1 (hb j).2
        have hyj : y j = Net.evalVec (binaryNet B)
            (fun k : Fin 2 => x (finProdFinEquiv (j, k))) 0 := hev
        simp only [a, b]
        rw [hyj]
        simpa [mul_comm] using herr
      have hrec := ih y hy
      have hdiff := abs_prod_sub_prod_le_sum (fun j => a j * b j) y hab hy
      have hdiff' : |(∏ j, y j) - (∏ j, a j * b j)| ≤
          ∑ j : Fin (2 ^ m), |y j - a j * b j| := by
        rw [abs_sub_comm]
        refine hdiff.trans ?_
        exact Finset.sum_le_sum (fun j _ => by rw [abs_sub_comm])
      have hsum : (∑ j : Fin (2 ^ m), |y j - a j * b j|) ≤
          ∑ j : Fin (2 ^ m), (6 * (1 / 2 : ℝ) ^ (2 * B)) :=
        Finset.sum_le_sum (fun j _ => hpair j)
      have hsum' : (∑ j : Fin (2 ^ m), |y j - a j * b j|) ≤
          (2 : ℝ) ^ m * (6 * (1 / 2 : ℝ) ^ (2 * B)) := by
        refine hsum.trans ?_
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hprod : (∏ i : Fin (2 ^ (m + 1)), x i) =
          ∏ j : Fin (2 ^ m), a j * b j := by
        simpa [a, b] using prod_reindex_pairs (n := 2 ^ m) x
      rw [evalVec_prodCore_succ, hprod]
      calc
        |ActNet.evalVec (prodCore B m) y 0 - ∏ j, a j * b j|
            ≤ |ActNet.evalVec (prodCore B m) y 0 - ∏ j, y j| +
                |(∏ j, y j) - (∏ j, a j * b j)| := by
              simpa [sub_add_sub_cancel, add_comm, add_left_comm, add_assoc] using
                (abs_sub_le (ActNet.evalVec (prodCore B m) y 0) (∏ j, y j)
                  (∏ j, a j * b j))
        _ ≤ 6 * ((2 : ℝ) ^ m - 1) * (1 / 2 : ℝ) ^ (2 * B) +
              (2 : ℝ) ^ m * (6 * (1 / 2 : ℝ) ^ (2 * B)) := by
              exact add_le_add hrec (hdiff'.trans hsum')
        _ = 6 * ((2 : ℝ) ^ (m + 1) - 1) * (1 / 2 : ℝ) ^ (2 * B) := by
              rw [show (2 : ℝ) ^ (m + 1) = 2 ^ m * 2 by rw [pow_succ]]
              ring

lemma prodCore_ssnpp_le {B : ℕ} (hB : 1 ≤ B) (m : ℕ) :
    Net.ssnpp (prodCore B m).toNet ≤ binFactor B ^ m := by
  have hf := fineBound_prodCore hB m
  exact ActNet.ssnppAux_toNet_le_fineBound (prodCore B m)
    {Finset.univ} (singleton_univ_nonempty _) hf

lemma prodCore_bound_le {B : ℕ} (hB : 1 ≤ B) (m : ℕ) :
    Net.ssnpp (prodCore B m).toNet ≤
      (3 * Real.sqrt (2 * Real.exp 1)) ^ m := by
  have hpow := pow_le_pow_left₀ (binFactor_nonneg B) (binFactor_le hB) m
  exact (prodCore_ssnpp_le hB m).trans hpow

end LipschitzNN
