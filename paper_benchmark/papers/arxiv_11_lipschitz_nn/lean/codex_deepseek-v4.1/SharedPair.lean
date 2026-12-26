import SharedParallel

set_option maxHeartbeats 8000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Net

/-- Pair two vector networks that act on disjoint input blocks. -/
noncomputable def joinAux {n₁ n₂ m₁ m₂ : ℕ} : (r₁ : Net n₁ m₁) → (r₂ : Net n₂ m₂) →
    r₁.depth = r₂.depth → Net (n₁ + n₂) (m₁ + m₂)
  | @Net.affine n₁ m₁ L₁, @Net.affine n₂ m₂ L₂, _ =>
      Net.affine (Layer.blockDiagLayer L₁ L₂)
  | .relu L₁ rest₁, .relu L₂ rest₂, hd =>
      Net.relu (Layer.blockDiagLayer L₁ L₂)
        (joinAux rest₁ rest₂ (by simpa [Net.depth] using hd))
  | .relu _ _, .affine _, hd => by simp [Net.depth] at hd
  | .affine _, .relu _ _, hd => by simp [Net.depth] at hd

/-- Join two vector networks sharing the same input. -/
noncomputable def joinShared {d m₁ m₂ : ℕ} (n₁ : Net d m₁) (n₂ : Net d m₂)
    (hd : n₁.depth = n₂.depth) : Net d (m₁ + m₂) :=
  match n₁, n₂, hd with
  | .affine L₁, .affine L₂, _ => Net.affine (Layer.stackLayer L₁ L₂)
  | .relu L₁ rest₁, .relu L₂ rest₂, h =>
      Net.relu (Layer.stackLayer L₁ L₂)
        (joinAux rest₁ rest₂ (by simpa [Net.depth] using h))
  | .relu _ _, .affine _, h => by simp [Net.depth] at h
  | .affine _, .relu _ _, h => by simp [Net.depth] at h

lemma evalVec_joinAux {n₁ n₂ m₁ m₂ : ℕ} : (r₁ : Net n₁ m₁) → (r₂ : Net n₂ m₂) →
    (hd : r₁.depth = r₂.depth) → (x₁ : Fin n₁ → ℝ) → (x₂ : Fin n₂ → ℝ) →
    evalVec (joinAux r₁ r₂ hd) (Layer.finConcat x₁ x₂) =
      Layer.finConcat (evalVec r₁ x₁) (evalVec r₂ x₂)
  | .affine L₁, .affine L₂, _, x₁, x₂ => by
      simp only [joinAux, evalVec, Layer.blockDiagLayer_apply]
  | .relu L₁ rest₁, .affine L₂, hd, _, _ => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd, _, _ => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd, x₁, x₂ => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      simp only [joinAux, evalVec, Layer.blockDiagLayer_apply]
      rw [reluVec_finConcat']
      rw [evalVec_joinAux rest₁ rest₂ hd'
        (reluVec (L₁.apply x₁)) (reluVec (L₂.apply x₂))]

lemma evalVec_joinShared {d m₁ m₂ : ℕ} : (n₁ : Net d m₁) → (n₂ : Net d m₂) →
    (hd : n₁.depth = n₂.depth) → (x : Fin d → ℝ) →
    evalVec (joinShared n₁ n₂ hd) x =
      Layer.finConcat (evalVec n₁ x) (evalVec n₂ x)
  | .affine L₁, .affine L₂, _, x => by
      simp [joinShared, evalVec, Layer.stackLayer_apply]
  | .relu L₁ rest₁, .affine L₂, hd, _ => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd, _ => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd, x => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      simp only [joinShared, evalVec, Layer.stackLayer_apply]
      rw [reluVec_finConcat']
      rw [evalVec_joinAux rest₁ rest₂ hd'
        (reluVec (L₁.apply x)) (reluVec (L₂.apply x))]

lemma depth_joinAux {n₁ n₂ m₁ m₂ : ℕ} : (r₁ : Net n₁ m₁) → (r₂ : Net n₂ m₂) →
    (hd : r₁.depth = r₂.depth) → (joinAux r₁ r₂ hd).depth = r₁.depth
  | .affine L₁, .affine L₂, _ => rfl
  | .relu L₁ rest₁, .affine L₂, hd => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      simp only [joinAux, Net.depth]
      rw [depth_joinAux rest₁ rest₂ hd']

lemma depth_joinShared {d m₁ m₂ : ℕ} : (n₁ : Net d m₁) → (n₂ : Net d m₂) →
    (hd : n₁.depth = n₂.depth) → (joinShared n₁ n₂ hd).depth = n₁.depth
  | .affine L₁, .affine L₂, _ => rfl
  | .relu L₁ rest₁, .affine L₂, hd => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      simp only [joinShared, Net.depth]
      rw [depth_joinAux rest₁ rest₂ hd']

lemma width_joinAux_le {n₁ n₂ m₁ m₂ : ℕ} : (r₁ : Net n₁ m₁) → (r₂ : Net n₂ m₂) →
    (hd : r₁.depth = r₂.depth) → (joinAux r₁ r₂ hd).width ≤ r₁.width + r₂.width
  | .affine L₁, .affine L₂, _ => by
      simp only [joinAux, Net.width]
      have hsum : n₁ + n₂ ≤ max n₁ m₁ + max n₂ m₂ :=
        Nat.add_le_add (le_max_left _ _) (le_max_left _ _)
      have hm : m₁ + m₂ ≤ max n₁ m₁ + max n₂ m₂ :=
        Nat.add_le_add (le_max_right _ _) (le_max_right _ _)
      exact max_le hsum hm
  | .relu L₁ rest₁, .affine L₂, hd => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      have ihw := width_joinAux_le rest₁ rest₂ hd'
      simp only [joinAux, Net.width]
      refine max_le ?_ ?_
      · have h1 : n₁ ≤ max n₁ rest₁.width := le_max_left _ _
        have h2 : n₂ ≤ max n₂ rest₂.width := le_max_left _ _
        exact Nat.add_le_add h1 h2
      · calc
          (joinAux rest₁ rest₂ hd').width ≤ rest₁.width + rest₂.width := ihw
          _ ≤ max n₁ rest₁.width + max n₂ rest₂.width :=
            Nat.add_le_add (le_max_right _ _) (le_max_right _ _)

lemma width_joinShared_le {d m₁ m₂ : ℕ} : (n₁ : Net d m₁) → (n₂ : Net d m₂) →
    (hd : n₁.depth = n₂.depth) → (joinShared n₁ n₂ hd).width ≤ n₁.width + n₂.width
  | .affine L₁, .affine L₂, _ => by
      simp only [joinShared, Net.width]
      have hd_le : d ≤ max d m₁ + max d m₂ := by
        have h1 : d ≤ max d m₁ := le_max_left _ _
        have h2 : 0 ≤ max d m₂ := Nat.zero_le _
        omega
      have hm_le : m₁ + m₂ ≤ max d m₁ + max d m₂ :=
        Nat.add_le_add (le_max_right _ _) (le_max_right _ _)
      exact max_le hd_le hm_le
  | .relu L₁ rest₁, .affine L₂, hd => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      have ihw := width_joinAux_le rest₁ rest₂ hd'
      simp only [joinShared, Net.width]
      refine max_le ?_ ?_
      · have h1 : d ≤ max d rest₁.width := le_max_left _ _
        have h2 : d ≤ max d rest₂.width := le_max_left _ _
        calc
          d ≤ d + d := Nat.le_add_right d d
          _ ≤ max d rest₁.width + max d rest₂.width := Nat.add_le_add h1 h2
      · calc
          (joinAux rest₁ rest₂ hd').width ≤ rest₁.width + rest₂.width := ihw
          _ ≤ max d rest₁.width + max d rest₂.width :=
            Nat.add_le_add (le_max_right _ _) (le_max_right _ _)

lemma balancedTail_joinAux {n₁ n₂ m₁ m₂ : ℕ} : (r₁ : Net n₁ m₁) → (r₂ : Net n₂ m₂) →
    (prev₁ : Finset (Finset (Fin n₁))) → (prev₂ : Finset (Finset (Fin n₂))) →
    (last₁ last₂ : ℝ) → (hd : r₁.depth = r₂.depth) →
    BalancedTail r₁ prev₁ last₁ → BalancedTail r₂ prev₂ last₂ →
    BalancedTail (joinAux r₁ r₂ hd) (prodPrevFamily prev₁ prev₂) (max last₁ last₂)
  | .affine L₁, .affine L₂, prev₁, prev₂, last₁, last₂, _, hB₁, hB₂ => by
      cases hB₁ with
      | affine _ _ _ hL₁ =>
        cases hB₂ with
        | affine _ _ _ hL₂ =>
          exact BalancedTail.affine (Layer.blockDiagLayer L₁ L₂)
            (prodPrevFamily prev₁ prev₂) (max last₁ last₂)
            (Layer.boundOn_blockDiagLayer L₁ L₂ hL₁ hL₂ le_rfl)
  | .relu L₁ rest₁, .affine L₂, _, _, _, _, hd, _, _ => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, _, _, _, _, hd, _, _ => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, prev₁, prev₂, last₁, last₂, hd, hB₁, hB₂ => by
      cases hB₁ with
      | relu _ _ _ _ hL₁ hTail₁ =>
        cases hB₂ with
        | relu _ _ _ _ hL₂ hTail₂ =>
          have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
          have hblock : Layer.BoundOn (Layer.blockDiagLayer L₁ L₂).W
              (Layer.blockDiagLayer L₁ L₂).b (prodPrevFamily prev₁ prev₂) 1 := by
            apply Layer.boundOn_blockDiagLayer L₁ L₂ hL₁ hL₂
            norm_num
          have htail := balancedTail_joinAux rest₁ rest₂
            (admissibleSets L₁.W L₁.b) (admissibleSets L₂.W L₂.b)
            last₁ last₂ hd' hTail₁ hTail₂
          have hsub := admissibleSets_blockDiag_subset_prodPrevFamily L₁ L₂
          exact BalancedTail.relu (Layer.blockDiagLayer L₁ L₂)
            (joinAux rest₁ rest₂ hd') (prodPrevFamily prev₁ prev₂)
            (max last₁ last₂) hblock (balancedTail_mono hsub htail)

lemma balanced_joinShared {d m₁ m₂ : ℕ} (n₁ : Net d m₁) (n₂ : Net d m₂)
    (prev : Finset (Finset (Fin d)))
    (first₁ first₂ last₁ last₂ : ℝ) (hd : n₁.depth = n₂.depth)
    (hB₁ : Balanced n₁ prev first₁ last₁) (hB₂ : Balanced n₂ prev first₂ last₂) :
    Balanced (joinShared n₁ n₂ hd) prev
      (Real.sqrt (first₁ ^ 2 + first₂ ^ 2)) (max last₁ last₂) := by
  cases hB₁ with
  | relu L₁ rest₁ prev first₁ last₁ hL₁ hTail₁ =>
    cases hB₂ with
    | relu L₂ rest₂ _ first₂ last₂ hL₂ hTail₂ =>
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      have hstack : Layer.BoundOn (Layer.stackLayer L₁ L₂).W
          (Layer.stackLayer L₁ L₂).b prev (Real.sqrt (first₁ ^ 2 + first₂ ^ 2)) :=
        Layer.boundOn_stackLayer L₁ L₂ hL₁ hL₂ le_rfl
      have htail := balancedTail_joinAux rest₁ rest₂
        (admissibleSets L₁.W L₁.b) (admissibleSets L₂.W L₂.b)
        last₁ last₂ hd' hTail₁ hTail₂
      have hsub := admissibleSets_stack_subset_prodPrevFamily L₁ L₂
      simpa [joinShared] using Balanced.relu (Layer.stackLayer L₁ L₂)
        (joinAux rest₁ rest₂ hd') prev
        (Real.sqrt (first₁ ^ 2 + first₂ ^ 2)) (max last₁ last₂)
        hstack (balancedTail_mono hsub htail)

/-- Pair two scalar networks that act on disjoint input blocks. -/
noncomputable def pairOutputs {n₁ n₂ : ℕ} : (r₁ : Net n₁ 1) → (r₂ : Net n₂ 1) →
    r₁.depth = r₂.depth → Net (n₁ + n₂) 2
  | @Net.affine n₁ _ L₁, @Net.affine n₂ _ L₂, _ =>
      Net.affine (Layer.blockDiagLayer L₁ L₂)
  | .relu L₁ rest₁, .relu L₂ rest₂, hd =>
      Net.relu (Layer.blockDiagLayer L₁ L₂)
        (pairOutputs rest₁ rest₂ (by simpa [Net.depth] using hd))
  | .relu _ _, .affine _, hd => by simp [Net.depth] at hd
  | .affine _, .relu _ _, hd => by simp [Net.depth] at hd

/-- Pair two scalar networks sharing the same input. -/
noncomputable def pairShared {d : ℕ} (n₁ n₂ : Net d 1) (hd : n₁.depth = n₂.depth) :
    Net d 2 :=
  match n₁, n₂, hd with
  | .affine L₁, .affine L₂, _ => Net.affine (Layer.stackLayer L₁ L₂)
  | .relu L₁ rest₁, .relu L₂ rest₂, h =>
      Net.relu (Layer.stackLayer L₁ L₂)
        (pairOutputs rest₁ rest₂ (by simpa [Net.depth] using h))
  | .relu _ _, .affine _, h => by simp [Net.depth] at h
  | .affine _, .relu _ _, h => by simp [Net.depth] at h

lemma evalVec_pairOutputs {n₁ n₂ : ℕ} : (r₁ : Net n₁ 1) → (r₂ : Net n₂ 1) →
    (hd : r₁.depth = r₂.depth) → (x₁ : Fin n₁ → ℝ) → (x₂ : Fin n₂ → ℝ) →
    evalVec (pairOutputs r₁ r₂ hd) (Layer.finConcat x₁ x₂) =
      Layer.finConcat (evalVec r₁ x₁) (evalVec r₂ x₂)
  | .affine L₁, .affine L₂, _, x₁, x₂ => by
      simp only [pairOutputs, evalVec, Layer.blockDiagLayer_apply]
  | .relu L₁ rest₁, .affine L₂, hd, _, _ => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd, _, _ => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd, x₁, x₂ => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      simp only [pairOutputs, evalVec, Layer.blockDiagLayer_apply]
      rw [reluVec_finConcat']
      rw [evalVec_pairOutputs rest₁ rest₂ hd'
        (reluVec (L₁.apply x₁)) (reluVec (L₂.apply x₂))]

lemma evalVec_pairShared {d : ℕ} : (n₁ n₂ : Net d 1) →
    (hd : n₁.depth = n₂.depth) → (x : Fin d → ℝ) →
    evalVec (pairShared n₁ n₂ hd) x =
      Layer.finConcat (evalVec n₁ x) (evalVec n₂ x)
  | .affine L₁, .affine L₂, _, x => by
      simp [pairShared, evalVec, Layer.stackLayer_apply]
  | .relu L₁ rest₁, .affine L₂, hd, _ => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd, _ => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd, x => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      simp only [pairShared, evalVec, Layer.stackLayer_apply]
      rw [reluVec_finConcat']
      rw [evalVec_pairOutputs rest₁ rest₂ hd'
        (reluVec (L₁.apply x)) (reluVec (L₂.apply x))]

lemma depth_pairOutputs {n₁ n₂ : ℕ} : (r₁ : Net n₁ 1) → (r₂ : Net n₂ 1) →
    (hd : r₁.depth = r₂.depth) → (pairOutputs r₁ r₂ hd).depth = r₁.depth
  | .affine L₁, .affine L₂, _ => by simp [pairOutputs, Net.depth]
  | .relu L₁ rest₁, .affine L₂, hd => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      simp only [pairOutputs, Net.depth]
      rw [depth_pairOutputs rest₁ rest₂ hd']

lemma depth_pairShared {d : ℕ} : (n₁ n₂ : Net d 1) →
    (hd : n₁.depth = n₂.depth) → (pairShared n₁ n₂ hd).depth = n₁.depth
  | .affine L₁, .affine L₂, _ => rfl
  | .relu L₁ rest₁, .affine L₂, hd => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      simp only [pairShared, Net.depth]
      rw [depth_pairOutputs rest₁ rest₂ hd']

lemma width_pairOutputs_le {n₁ n₂ : ℕ} : (r₁ : Net n₁ 1) → (r₂ : Net n₂ 1) →
    (hd : r₁.depth = r₂.depth) → (pairOutputs r₁ r₂ hd).width ≤ r₁.width + r₂.width
  | .affine L₁, .affine L₂, _ => by
      simp only [pairOutputs, Net.width]
      have hsum : n₁ + n₂ ≤ max n₁ 1 + max n₂ 1 :=
        Nat.add_le_add (le_max_left _ _) (le_max_left _ _)
      have htwo : 2 ≤ max n₁ 1 + max n₂ 1 := by
        have ha : 1 ≤ max n₁ 1 := le_max_right _ _
        have hb : 1 ≤ max n₂ 1 := le_max_right _ _
        omega
      exact max_le hsum htwo
  | .relu L₁ rest₁, .affine L₂, hd => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      have ihw := width_pairOutputs_le rest₁ rest₂ hd'
      simp only [pairOutputs, Net.width]
      refine max_le ?_ ?_
      · have h1 : n₁ ≤ max n₁ rest₁.width := le_max_left _ _
        have h2 : n₂ ≤ max n₂ rest₂.width := le_max_left _ _
        exact Nat.add_le_add h1 h2
      · calc
          (pairOutputs rest₁ rest₂ hd').width ≤ rest₁.width + rest₂.width := ihw
          _ ≤ max n₁ rest₁.width + max n₂ rest₂.width :=
            Nat.add_le_add (le_max_right _ _) (le_max_right _ _)

lemma width_pairShared_le {d : ℕ} : (n₁ n₂ : Net d 1) →
    (hd : n₁.depth = n₂.depth) → (pairShared n₁ n₂ hd).width ≤ n₁.width + n₂.width
  | .affine L₁, .affine L₂, _ => by
      simp only [pairShared, Net.width]
      have hd2 : d ≤ max d 1 + max d 1 := by omega
      have h2 : 2 ≤ max d 1 + max d 1 := by omega
      exact max_le hd2 h2
  | .relu L₁ rest₁, .affine L₂, hd => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, hd => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, hd => by
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      have ihw := width_pairOutputs_le rest₁ rest₂ hd'
      simp only [pairShared, Net.width]
      refine max_le ?_ ?_
      · have h1 : d ≤ max d rest₁.width := le_max_left _ _
        have h2 : d ≤ max d rest₂.width := le_max_left _ _
        calc
          d ≤ d + d := Nat.le_add_right d d
          _ ≤ max d rest₁.width + max d rest₂.width := Nat.add_le_add h1 h2
      · calc
          (pairOutputs rest₁ rest₂ hd').width ≤ rest₁.width + rest₂.width := ihw
          _ ≤ max d rest₁.width + max d rest₂.width :=
            Nat.add_le_add (le_max_right _ _) (le_max_right _ _)

lemma balancedTail_pairOutputs {n₁ n₂ : ℕ} : (r₁ : Net n₁ 1) → (r₂ : Net n₂ 1) →
    (prev₁ : Finset (Finset (Fin n₁))) → (prev₂ : Finset (Finset (Fin n₂))) →
    (last₁ last₂ : ℝ) → (hd : r₁.depth = r₂.depth) →
    BalancedTail r₁ prev₁ last₁ → BalancedTail r₂ prev₂ last₂ →
    BalancedTail (pairOutputs r₁ r₂ hd) (prodPrevFamily prev₁ prev₂) (max last₁ last₂)
  | .affine L₁, .affine L₂, prev₁, prev₂, last₁, last₂, _, hB₁, hB₂ => by
      cases hB₁ with
      | affine _ _ _ hL₁ =>
        cases hB₂ with
        | affine _ _ _ hL₂ =>
          simpa [pairOutputs] using
            (BalancedTail.affine (Layer.blockDiagLayer L₁ L₂)
              (prodPrevFamily prev₁ prev₂) (max last₁ last₂)
              (Layer.boundOn_blockDiagLayer L₁ L₂ hL₁ hL₂ le_rfl))
  | .relu L₁ rest₁, .affine L₂, _, _, _, _, hd, _, _ => by simp [Net.depth] at hd
  | .affine L₁, .relu L₂ rest₂, _, _, _, _, hd, _, _ => by simp [Net.depth] at hd
  | .relu L₁ rest₁, .relu L₂ rest₂, prev₁, prev₂, last₁, last₂, hd, hB₁, hB₂ => by
      cases hB₁ with
      | relu _ _ _ _ hL₁ hTail₁ =>
        cases hB₂ with
        | relu _ _ _ _ hL₂ hTail₂ =>
          have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
          have hblock : Layer.BoundOn (Layer.blockDiagLayer L₁ L₂).W
              (Layer.blockDiagLayer L₁ L₂).b (prodPrevFamily prev₁ prev₂) 1 := by
            apply Layer.boundOn_blockDiagLayer L₁ L₂ hL₁ hL₂
            norm_num
          have htail := balancedTail_pairOutputs rest₁ rest₂
            (admissibleSets L₁.W L₁.b) (admissibleSets L₂.W L₂.b)
            last₁ last₂ hd' hTail₁ hTail₂
          have hsub := admissibleSets_blockDiag_subset_prodPrevFamily L₁ L₂
          simpa [pairOutputs] using
            (BalancedTail.relu (Layer.blockDiagLayer L₁ L₂)
              (pairOutputs rest₁ rest₂ hd') (prodPrevFamily prev₁ prev₂)
              (max last₁ last₂) hblock (balancedTail_mono hsub htail))

lemma balanced_pairShared {d : ℕ} (n₁ n₂ : Net d 1)
    (prev : Finset (Finset (Fin d)))
    (first₁ first₂ last₁ last₂ : ℝ) (hd : n₁.depth = n₂.depth)
    (hB₁ : Balanced n₁ prev first₁ last₁) (hB₂ : Balanced n₂ prev first₂ last₂) :
    Balanced (pairShared n₁ n₂ hd) prev
      (Real.sqrt (first₁ ^ 2 + first₂ ^ 2)) (max last₁ last₂) := by
  cases hB₁ with
  | relu L₁ rest₁ prev first₁ last₁ hL₁ hTail₁ =>
    cases hB₂ with
    | relu L₂ rest₂ _ first₂ last₂ hL₂ hTail₂ =>
      have hd' : rest₁.depth = rest₂.depth := by simpa [Net.depth] using hd
      have hstack : Layer.BoundOn (Layer.stackLayer L₁ L₂).W
          (Layer.stackLayer L₁ L₂).b prev (Real.sqrt (first₁ ^ 2 + first₂ ^ 2)) :=
        Layer.boundOn_stackLayer L₁ L₂ hL₁ hL₂ le_rfl
      have htail := balancedTail_pairOutputs rest₁ rest₂
        (admissibleSets L₁.W L₁.b) (admissibleSets L₂.W L₂.b)
        last₁ last₂ hd' hTail₁ hTail₂
      have hsub := admissibleSets_stack_subset_prodPrevFamily L₁ L₂
      simpa [pairShared] using Balanced.relu (Layer.stackLayer L₁ L₂)
        (pairOutputs rest₁ rest₂ hd') prev
        (Real.sqrt (first₁ ^ 2 + first₂ ^ 2)) (max last₁ last₂)
        hstack (balancedTail_mono hsub htail)

end Net

end LipschitzNN
