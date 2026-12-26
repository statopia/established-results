import Network

open scoped BigOperators Matrix NNReal
open WithLp

namespace LipschitzApproximation

def firstVec {p q : ℕ} (x : Vec (p + q)) : Vec p := fun i => x (Fin.castAdd q i)

def secondVec {p q : ℕ} (x : Vec (p + q)) : Vec q := fun i => x (Fin.natAdd p i)

def diagWeight {p p' q q' : ℕ}
    (A : Matrix (Fin q) (Fin p) ℝ) (B : Matrix (Fin q') (Fin p') ℝ) :
    Matrix (Fin (q + q')) (Fin (p + p')) ℝ :=
  Fin.append
    (fun i => Fin.append (A i) (fun _ => 0))
    (fun i => Fin.append (fun _ => 0) (B i))

theorem diagWeight_mulVec {p p' q q' : ℕ} (A : Matrix (Fin q) (Fin p) ℝ)
    (B : Matrix (Fin q') (Fin p') ℝ) (x : Vec (p + p')) :
    diagWeight A B *ᵥ x = Fin.append (A *ᵥ firstVec x) (B *ᵥ secondVec x) := by
  funext i
  refine Fin.addCases (m := q) (n := q') ?_ ?_ i
  · intro j
    simp [diagWeight, Matrix.mulVec, dotProduct, Fin.sum_univ_add, firstVec]
  · intro j
    simp [diagWeight, Matrix.mulVec, dotProduct, Fin.sum_univ_add, secondVec]

def firstSelection {p q : ℕ} (I : Finset (Fin (p + q))) : Finset (Fin p) :=
  Finset.univ.filter (fun i => Fin.castAdd q i ∈ I)

def secondSelection {p q : ℕ} (I : Finset (Fin (p + q))) : Finset (Fin q) :=
  Finset.univ.filter (fun i => Fin.natAdd p i ∈ I)

@[simp] theorem mem_firstSelection {p q : ℕ} {I : Finset (Fin (p + q))} {i : Fin p} :
    i ∈ firstSelection I ↔ Fin.castAdd q i ∈ I := by simp [firstSelection]

@[simp] theorem mem_secondSelection {p q : ℕ} {I : Finset (Fin (p + q))} {i : Fin q} :
    i ∈ secondSelection I ↔ Fin.natAdd p i ∈ I := by simp [secondSelection]

theorem masked_diagWeight {p p' q q' : ℕ} (A : Matrix (Fin q) (Fin p) ℝ)
    (B : Matrix (Fin q') (Fin p') ℝ)
    (I : Finset (Fin (q + q'))) (J : Finset (Fin (p + p'))) :
    masked (diagWeight A B) I J =
      diagWeight (masked A (firstSelection I) (firstSelection J))
        (masked B (secondSelection I) (secondSelection J)) := by
  funext i j
  refine Fin.addCases (m := q) (n := q') ?_ ?_ i <;> intro k <;>
    refine Fin.addCases (m := p) (n := p') ?_ ?_ j <;> intro l <;>
    simp [masked, diagWeight]

theorem spectral_diagWeight {p p' q q' : ℕ} (A : Matrix (Fin q) (Fin p) ℝ)
    (B : Matrix (Fin q') (Fin p') ℝ) :
    spectral (diagWeight A B) ≤ max (spectral A) (spectral B) := by
  let C := max (spectral A) (spectral B)
  change ‖matrixCLM (diagWeight A B)‖ ≤ (C : ℝ)
  apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
  intro v
  obtain ⟨x, rfl⟩ := toLp_surjective 2 v
  rw [matrixCLM_apply, diagWeight_mulVec]
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  have hA : ‖toLp 2 (A *ᵥ firstVec x)‖ ≤ (C : ℝ) * ‖toLp 2 (firstVec x)‖ := by
    rw [← matrixCLM_apply]
    exact (matrixCLM A).le_of_opNorm_le (show spectral A ≤ C from le_max_left _ _) _
  have hB : ‖toLp 2 (B *ᵥ secondVec x)‖ ≤ (C : ℝ) * ‖toLp 2 (secondVec x)‖ := by
    rw [← matrixCLM_apply]
    exact (matrixCLM B).le_of_opNorm_le (show spectral B ≤ C from le_max_right _ _) _
  have ha := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) hB 2
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, mul_pow] at *
  rw [mul_add]
  exact add_le_add ha hb

def Affine.diag {p p' q q' : ℕ} (A : Affine p q) (B : Affine p' q') :
    Affine (p + p') (q + q') :=
  ⟨diagWeight A.weight B.weight, Fin.append A.bias B.bias⟩

theorem Affine.eval_diag {p p' q q' : ℕ} (A : Affine p q) (B : Affine p' q')
    (x : Vec (p + p')) :
    (A.diag B).eval x = Fin.append (A.eval (firstVec x)) (B.eval (secondVec x)) := by
  unfold Affine.diag Affine.eval
  rw [diagWeight_mulVec]
  funext i
  refine Fin.addCases (m := q) (n := q') ?_ ?_ i <;> intro j <;> simp

theorem Affine.diag_admissible {p p' q q' : ℕ} (A : Affine p q) (B : Affine p' q')
    (I : Finset (Fin (q + q'))) (h : (A.diag B).admissible I) :
    A.admissible (firstSelection I) ∧ B.admissible (secondSelection I) := by
  constructor
  · intro i hi j hj hne hOpp
    apply h _ (mem_firstSelection.mp hi) _ (mem_firstSelection.mp hj)
    · exact fun he => hne ((Fin.castAddEmb q').injective he)
    · refine ⟨?_, ?_⟩
      · intro k
        refine Fin.addCases (m := p) (n := p') ?_ ?_ k <;> intro l <;>
          simp [Affine.diag, diagWeight, hOpp.1]
      · simpa [Affine.diag] using hOpp.2
  · intro i hi j hj hne hOpp
    apply h _ (mem_secondSelection.mp hi) _ (mem_secondSelection.mp hj)
    · exact fun he => hne ((Fin.natAddEmb q).injective he)
    · refine ⟨?_, ?_⟩
      · intro k
        refine Fin.addCases (m := p) (n := p') ?_ ?_ k <;> intro l <;>
          simp [Affine.diag, diagWeight, hOpp.1]
      · simpa [Affine.diag] using hOpp.2

theorem splitFactor_diagWeight {p p' q q' : ℕ}
    (A : Matrix (Fin q) (Fin p) ℝ) (B : Matrix (Fin q') (Fin p') ℝ)
    (O : Finset (Finset (Fin (q + q')))) (P : Finset (Finset (Fin (p + p'))))
    (OA : Finset (Finset (Fin q))) (PA : Finset (Finset (Fin p)))
    (OB : Finset (Finset (Fin q'))) (PB : Finset (Finset (Fin p')))
    (hO : ∀ I ∈ O, firstSelection I ∈ OA ∧ secondSelection I ∈ OB)
    (hP : ∀ J ∈ P, firstSelection J ∈ PA ∧ secondSelection J ∈ PB) :
    splitFactor (diagWeight A B) O P ≤ max (splitFactor A OA PA) (splitFactor B OB PB) := by
  apply Finset.sup_le
  intro IJ hIJ
  obtain ⟨hI, hJ⟩ := Finset.mem_product.mp hIJ
  rw [masked_diagWeight]
  exact (spectral_diagWeight _ _).trans (max_le_max
    (spectral_masked_le_splitFactor (hO _ hI).1 (hP _ hJ).1)
    (spectral_masked_le_splitFactor (hO _ hI).2 (hP _ hJ).2))

theorem fullSelection_restrict (p q : ℕ) (I : Finset (Fin (p + q)))
    (hI : I ∈ fullSelection (p + q)) :
    firstSelection I ∈ fullSelection p ∧ secondSelection I ∈ fullSelection q := by
  obtain rfl : I = Finset.univ := by simpa [fullSelection] using hI
  simp [fullSelection, firstSelection, secondSelection]

theorem Affine.selections_diag_restrict {p p' q q' : ℕ}
    (A : Affine p q) (B : Affine p' q') (I : Finset (Fin (q + q')))
    (hI : I ∈ (A.diag B).selections) :
    firstSelection I ∈ A.selections ∧ secondSelection I ∈ B.selections := by
  simpa using A.diag_admissible B I (Affine.mem_selections.mp hI)

namespace Network

def parallel {p p' q q' : ℕ} (A : Network p q) (B : Network p' q')
    (h : A.depth = B.depth) : Network (p + p') (q + q') :=
  match A, B with
  | .output C, .output D => .output (C.diag D)
  | .output _, .hidden _ _ => False.elim (by simp [depth] at h)
  | .hidden _ _, .output _ => False.elim (by simp [depth] at h)
  | .hidden C As, .hidden D Bs => .hidden (C.diag D)
      (As.parallel Bs (Nat.succ.inj h))

theorem eval_parallel {p p' q q' : ℕ} (A : Network p q) (B : Network p' q')
    (h : A.depth = B.depth) (x : Vec (p + p')) :
    (A.parallel B h).eval x = Fin.append (A.eval (firstVec x)) (B.eval (secondVec x)) := by
  induction A generalizing p' with
  | output C =>
    cases B with
    | output D => exact C.eval_diag D x
    | hidden D Bs => simp [depth] at h
  | hidden C As ih =>
    cases B with
    | output D => simp [depth] at h
    | hidden D Bs =>
      simp only [parallel, eval, Affine.eval_diag, ih]
      apply congrArg₂ Fin.append
      · apply congrArg As.eval
        funext i
        exact congrArg relu (Fin.append_left _ _ i)
      · apply congrArg Bs.eval
        funext i
        exact congrArg relu (Fin.append_right _ _ i)

@[simp] theorem depth_parallel {p p' q q' : ℕ} (A : Network p q) (B : Network p' q')
    (h : A.depth = B.depth) : (A.parallel B h).depth = A.depth := by
  induction A generalizing p' with
  | output C =>
    cases B with
    | output D => rfl
    | hidden D Bs => simp [depth] at h
  | hidden C As ih =>
    cases B with
    | output D => simp [depth] at h
    | hidden D Bs => simp [parallel, depth, ih]

theorem width_parallel_le {p p' q q' : ℕ} (A : Network p q) (B : Network p' q')
    (h : A.depth = B.depth) : (A.parallel B h).width ≤ A.width + B.width := by
  induction A generalizing p' with
  | output C =>
    cases B with
    | output D => simp [parallel, width]; omega
    | hidden D Bs => simp [depth] at h
  | hidden C As ih =>
    cases B with
    | output D => simp [depth] at h
    | hidden D Bs =>
      have hh := ih Bs (Nat.succ.inj h)
      simp only [parallel, width]
      omega

noncomputable def factorsFrom {p q : ℕ} (A : Network p q)
    (inputs : Finset (Finset (Fin p))) : List ℝ≥0 :=
  match A with
  | .output B => [splitFactor B.weight (fullSelection q) inputs]
  | .hidden B tail => splitFactor B.weight B.selections inputs ::
      tail.factorsFrom B.selections

theorem prod_factorsFrom {p q : ℕ} (A : Network p q)
    (inputs : Finset (Finset (Fin p))) :
    (A.factorsFrom inputs).prod = A.splitProductFrom inputs := by
  induction A with
  | output B => simp [factorsFrom, splitProductFrom]
  | hidden B tail ih => simp [factorsFrom, splitProductFrom, ih]

theorem listFactor_le_refl (xs : List ℝ≥0) : List.Forall₂ (· ≤ ·) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons le_rfl ih

theorem listProd_mono {as bs : List ℝ≥0} (h : List.Forall₂ (· ≤ ·) as bs) :
    as.prod ≤ bs.prod := by
  induction h with
  | nil => exact le_rfl
  | cons ha _ ih => exact mul_le_mul' ha ih

theorem factorsFrom_mono {p q : ℕ} (A : Network p q)
    {inputs inputs' : Finset (Finset (Fin p))} (h : inputs ⊆ inputs') :
    List.Forall₂ (· ≤ ·) (A.factorsFrom inputs) (A.factorsFrom inputs') := by
  cases A with
  | output B =>
    exact .cons (splitFactor_mono B.weight (fun _ hi => hi) h) .nil
  | hidden B tail =>
    exact .cons (splitFactor_mono B.weight (fun _ hi => hi) h) (listFactor_le_refl _)

theorem factorsFrom_parallel {p p' q q' : ℕ} (A : Network p q) (B : Network p' q')
    (h : A.depth = B.depth)
    (inputs : Finset (Finset (Fin (p + p'))))
    (inputsA : Finset (Finset (Fin p))) (inputsB : Finset (Finset (Fin p')))
    (hI : ∀ I ∈ inputs, firstSelection I ∈ inputsA ∧ secondSelection I ∈ inputsB)
    (bounds : List ℝ≥0)
    (hA : List.Forall₂ (· ≤ ·) (A.factorsFrom inputsA) bounds)
    (hB : List.Forall₂ (· ≤ ·) (B.factorsFrom inputsB) bounds) :
    List.Forall₂ (· ≤ ·) ((A.parallel B h).factorsFrom inputs) bounds := by
  induction A generalizing p' bounds with
  | output C =>
    cases B with
    | output D =>
      cases hA with
      | cons hC hA' =>
        cases hA'
        cases hB with
        | cons hD _ =>
          exact .cons ((splitFactor_diagWeight _ _ _ _ _ _ _ _
            (fullSelection_restrict _ _) hI).trans (max_le hC hD)) .nil
    | hidden D Bs => simp [depth] at h
  | hidden C As ih =>
    cases B with
    | output D => simp [depth] at h
    | hidden D Bs =>
      cases hA with
      | cons hC hAs =>
        cases hB with
        | cons hD hBs =>
          apply List.Forall₂.cons
          · exact (splitFactor_diagWeight _ _ _ _ _ _ _ _ (C.selections_diag_restrict D) hI).trans
              (max_le hC hD)
          · exact ih Bs (Nat.succ.inj h) _ C.selections D.selections
              (C.selections_diag_restrict D) _ hAs hBs

theorem ssnp_parallel_le_of {p p' q q' : ℕ} (A : Network p q) (B : Network p' q')
    (h : A.depth = B.depth) (bounds : List ℝ≥0)
    (hA : List.Forall₂ (· ≤ ·) (A.factorsFrom (fullSelection p)) bounds)
    (hB : List.Forall₂ (· ≤ ·) (B.factorsFrom (fullSelection p')) bounds) :
    (A.parallel B h).ssnp ≤ bounds.prod := by
  rw [ssnp, ← prod_factorsFrom]
  exact listProd_mono (factorsFrom_parallel A B h _ _ _ (fullSelection_restrict _ _) _ hA hB)

theorem ssnp_parallel_self_le {p q : ℕ} (A : Network p q) :
    (A.parallel A rfl).ssnp ≤ A.ssnp := by
  calc
    _ ≤ (A.factorsFrom (fullSelection p)).prod :=
      A.ssnp_parallel_le_of A rfl _ (listFactor_le_refl _) (listFactor_le_refl _)
    _ = A.ssnp := prod_factorsFrom _ _

end Network
end LipschitzApproximation
