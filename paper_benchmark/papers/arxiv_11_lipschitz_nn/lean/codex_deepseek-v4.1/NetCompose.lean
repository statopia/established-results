import UBlock
import HighOrderSSNP
import ScannerScalar

set_option maxHeartbeats 4000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Layer

lemma boundOn_mono_g {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {prev : Finset (Finset (Fin n))} {g h : ℝ} (hg : BoundOn A b prev g)
    (hgh : g ≤ h) : BoundOn A b prev h := by
  intro S T hS hT
  exact (hg S T hS hT).trans hgh

lemma admissible_singleton {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (i : Fin m) : Admissible A b ({i} : Finset (Fin m)) := by
  intro i' hi' j' hj' hij hne
  simp only [Finset.mem_singleton] at hi' hj'
  subst hi'
  subst hj'
  exact hij rfl

lemma abs_entry_le_submatrixNorm_singleton {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (T : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ T) : |A i j| ≤ submatrixNorm A {i} T := by
  classical
  let I := {i' : Fin m // i' ∈ ({i} : Finset (Fin m))}
  let J := {j' : Fin n // j' ∈ T}
  let B : Matrix I J ℝ := A.submatrix (fun r => r.1) (fun c => c.1)
  have hB : ‖B‖ = submatrixNorm A {i} T := rfl
  let jJ : J := ⟨j, hj⟩
  let x : EuclideanSpace ℝ J := EuclideanSpace.single jJ (1 : ℝ)
  have hxnorm : ‖x‖ = 1 := by simp [x]
  have hmul := Matrix.l2_opNorm_mulVec B x
  have hBx : B *ᵥ x.ofLp = fun _ : I => A i j := by
    funext r
    have hr : r.1 = i := Finset.mem_singleton.mp r.2
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single jJ]
    · simp [B, x, jJ, hr]
    · intro c _ hc
      simp [x, EuclideanSpace.single_apply, hc]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  let iI : I := ⟨i, by simp⟩
  have hyvec : (EuclideanSpace.equiv I ℝ).symm (B *ᵥ x.ofLp) =
      EuclideanSpace.single iI (A i j) := by
    ext r
    have hr : r = iI := Subsingleton.elim r iI
    subst hr
    simp [hBx, iI]
  have hy : ‖(EuclideanSpace.equiv I ℝ).symm (B *ᵥ x.ofLp)‖ = |A i j| := by
    rw [hyvec]
    simpa [Real.norm_eq_abs] using EuclideanSpace.norm_single iI (A i j)
  calc
    |A i j| = ‖(EuclideanSpace.equiv I ℝ).symm (B *ᵥ x.ofLp)‖ := hy.symm
    _ ≤ ‖B‖ * ‖x‖ := hmul
    _ = submatrixNorm A {i} T := by rw [hxnorm, hB, mul_one]

lemma colNorm_submatrix_le_boundOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {prev : Finset (Finset (Fin n))} {g : ℝ}
    (h : BoundOn A b prev g) (hg : 0 ≤ g) {T : Finset (Fin n)} (hT : T ∈ prev) :
    ‖A.submatrix _root_.id (fun j : {j // j ∈ T} => j.1)‖ ≤
      g * (n : ℝ) * Real.sqrt (m : ℝ) := by
  classical
  have hentry : ∀ (i : Fin m) (j : {j // j ∈ T}),
      |(A.submatrix _root_.id (fun j : {j // j ∈ T} => j.1)) i j| ≤ g := by
    intro i j
    have hi := abs_entry_le_submatrixNorm_singleton A i T j.1 j.2
    have hrow := h {i} T (admissible_singleton A b i) hT
    exact hi.trans hrow
  have hbound := matrix_l2_opNorm_le_entry_bound
    (A.submatrix _root_.id (fun j : {j // j ∈ T} => j.1)) hg hentry
  have hcard : (Fintype.card {j : Fin n // j ∈ T} : ℝ) ≤ (n : ℝ) := by
    rw [Fintype.card_coe]
    have hc : T.card ≤ n := by simpa using Finset.card_le_univ T
    exact_mod_cast hc
  calc
    ‖A.submatrix _root_.id (fun j : {j // j ∈ T} => j.1)‖
        ≤ g * (Fintype.card {j : Fin n // j ∈ T} : ℝ) * Real.sqrt (m : ℝ) := by
          simpa using hbound
    _ ≤ g * (n : ℝ) * Real.sqrt (m : ℝ) := by
      gcongr

lemma boundOn_comp_of_univ {m n k : ℕ} (L₂ : Layer m k) (L₁ : Layer k n)
    (prev : Finset (Finset (Fin n))) {g₂ g₁ : ℝ}
    (_hg₂ : 0 ≤ g₂) (hg₁ : 0 ≤ g₁)
    (h₂ : BoundOn L₂.W L₂.b Finset.univ g₂)
    (h₁ : BoundOn L₁.W L₁.b prev g₁) :
    BoundOn (L₂.comp L₁).W (L₂.comp L₁).b prev
      (g₂ * (g₁ * (n : ℝ) * Real.sqrt (k : ℝ))) := by
  refine comp_boundOn_of_row_col L₂ L₁ prev h₂ ?_
  intro T hT
  exact colNorm_submatrix_le_boundOn L₁.W L₁.b h₁ hg₁ hT

end Layer

namespace Net

lemma depth_comp : {n m k : ℕ} → (net₁ : Net n m) → (net₂ : Net m k) →
    (comp net₁ net₂).depth = net₁.depth + net₂.depth
  | _, _, _, .affine L₁, net₂ => by
      cases net₂ <;> simp [comp, depth]
  | _, _, _, .relu L₁ rest₁, net₂ => by
      simp only [comp, depth, depth_comp rest₁ net₂]
      omega

lemma width_comp : {n m k : ℕ} → (net₁ : Net n m) → (net₂ : Net m k) →
    (comp net₁ net₂).width ≤ max net₁.width net₂.width
  | _, _, _, .affine L₁, net₂ => by
      cases net₂ with
      | affine L₂ => simp [comp, width]; omega
      | relu L₂ rest₂ => simp [comp, width]; omega
  | _, _, _, .relu L₁ rest₁, net₂ => by
      have h := width_comp rest₁ net₂
      have hrest : rest₁.width ≤ (.relu L₁ rest₁ : Net _ _).width := le_max_right _ _
      simp only [comp, width]
      omega

lemma fineBound_univ_to_all {n m : ℕ} :
    (net : Net n m) → ∀ {g : ℝ} (prev : Finset (Finset (Fin n))),
      FineBound net {Finset.univ} g → FineBound net prev g
  | .affine L, g, prev, h => by
      cases h with
      | affine _ _ _ hL =>
          exact FineBound.affine L prev g
            (Layer.boundOn_univ_to_all hL prev)
  | .relu L rest, g, prev, h => by
      cases h with
      | relu _ _ _ g₁ g₂ hL hRest =>
          exact FineBound.relu L rest prev g₁ g₂
            (Layer.boundOn_univ_to_all hL prev)
            hRest

private lemma comp_boundOn_affine {m n k : ℕ} (L₂ : Layer m k) (L₁ : Layer k n)
    (prev : Finset (Finset (Fin n))) {g₂ g₁ W : ℝ}
    (hg₂ : 0 ≤ g₂) (hg₁ : 0 ≤ g₁)
    (hW : (n : ℝ) ≤ W)
    (h₂ : Layer.BoundOn L₂.W L₂.b Finset.univ g₂)
    (h₁ : Layer.BoundOn L₁.W L₁.b prev g₁) :
    Layer.BoundOn (L₂.comp L₁).W (L₂.comp L₁).b prev
      (g₁ * g₂ * W * Real.sqrt (k : ℝ)) := by
  have hbase := Layer.boundOn_comp_of_univ L₂ L₁ prev hg₂ hg₁ h₂ h₁
  refine Layer.boundOn_mono_g hbase ?_
  have hsqrt : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  have hn : g₁ * (n : ℝ) * Real.sqrt (k : ℝ) ≤
      g₁ * W * Real.sqrt (k : ℝ) := by
    gcongr
  calc
    g₂ * (g₁ * (n : ℝ) * Real.sqrt (k : ℝ))
        ≤ g₂ * (g₁ * W * Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hn hg₂
    _ = g₁ * g₂ * W * Real.sqrt (k : ℝ) := by ring

lemma fineBound_comp_width {n m k : ℕ} (net₁ : Net n m) (net₂ : Net m k)
    (prev : Finset (Finset (Fin n))) {g₁ g₂ W : ℝ}
    (hprev : prev.Nonempty)
    (hW : (net₁.width : ℝ) ≤ W)
    (h₁ : FineBound net₁ prev g₁)
    (h₂ : FineBound net₂ ({Finset.univ} : Finset (Finset (Fin m))) g₂) :
    FineBound (comp net₁ net₂) prev
      (g₁ * g₂ * W * Real.sqrt (m : ℝ)) := by
  classical
  cases net₁ with
  | affine L₁ =>
      cases h₁ with
      | affine _ _ _ hL₁ =>
          have hg₁ : 0 ≤ g₁ := Layer.boundOn_nonneg L₁.W L₁.b prev hprev hL₁
          have hg₂ : 0 ≤ g₂ := fineBound_nonneg h₂ (singleton_univ_nonempty m)
          have hWn : (n : ℝ) ≤ W := by
            have hcast : (n : ℝ) ≤ ((Net.affine L₁ : Net n m).width : ℝ) := by
              exact_mod_cast input_le_width (Net.affine L₁ : Net n m)
            exact hcast.trans hW
          cases net₂ with
          | affine L₂ =>
              cases h₂ with
              | affine _ _ _ hL₂ =>
                  have hL₂all : Layer.BoundOn L₂.W L₂.b Finset.univ g₂ :=
                    Layer.boundOn_univ_to_all hL₂ Finset.univ
                  exact FineBound.affine (L₂.comp L₁) prev _
                    (comp_boundOn_affine L₂ L₁ prev hg₂ hg₁ hWn hL₂all hL₁)
          | relu L₂ rest₂ =>
              cases h₂ with
              | relu _ _ _ g₂a g₂b hL₂ hRest₂ =>
                  have hL₂all : Layer.BoundOn L₂.W L₂.b Finset.univ g₂a :=
                    Layer.boundOn_univ_to_all hL₂ Finset.univ
                  have hg₂a : 0 ≤ g₂a :=
                    Layer.boundOn_nonneg L₂.W L₂.b Finset.univ (by simp) hL₂all
                  have hcomp := comp_boundOn_affine L₂ L₁ prev hg₂a hg₁ hWn hL₂all hL₁
                  have hRest' : FineBound rest₂
                      (admissibleSets (L₂.comp L₁).W (L₂.comp L₁).b) g₂b :=
                    fineBound_mono (Layer.admissibleSets_comp_subset L₂ L₁) hRest₂
                  have hres := FineBound.relu (L₂.comp L₁) rest₂ prev
                    (g₁ * g₂a * W * Real.sqrt (m : ℝ)) g₂b hcomp hRest'
                  convert hres using 1 <;> ring
  | relu L₁ rest₁ =>
      cases h₁ with
      | relu _ _ _ g₁a g₁b hL₁ hRest₁ =>
          have hRestW : (rest₁.width : ℝ) ≤ W := by
            have hle : rest₁.width ≤ (Net.relu L₁ rest₁).width := le_max_right _ _
            have hcast : (rest₁.width : ℝ) ≤ ((Net.relu L₁ rest₁).width : ℝ) := by
              exact_mod_cast hle
            exact hcast.trans hW
          have hcomp := fineBound_comp_width rest₁ net₂
            (admissibleSets L₁.W L₁.b) (g₁ := g₁b) (g₂ := g₂) (W := W)
            (admissibleSets_nonempty L₁.W L₁.b) hRestW hRest₁ h₂
          have hres := FineBound.relu L₁ (comp rest₁ net₂) prev
            g₁a (g₁b * g₂ * W * Real.sqrt (m : ℝ)) hL₁ hcomp
          convert hres using 1 <;> ring

lemma fineBound_comp {n m k : ℕ} (net₁ : Net n m) (net₂ : Net m k)
    (prev : Finset (Finset (Fin n))) {g₁ g₂ : ℝ}
    (hprev : prev.Nonempty)
    (h₁ : FineBound net₁ prev g₁)
    (h₂ : FineBound net₂ ({Finset.univ} : Finset (Finset (Fin m))) g₂) :
    FineBound (comp net₁ net₂) prev
      (g₁ * g₂ * (net₁.width : ℝ) * Real.sqrt (m : ℝ)) :=
  fineBound_comp_width net₁ net₂ prev hprev le_rfl h₁ h₂

lemma appendLayer_eq_comp {n m p : ℕ} (net : Net n m) (A : Layer p m) :
    Net.appendLayer net A = comp net (Net.relu A (Net.affine (Layer.id p))) := by
  apply Net.rec
    (motive := fun n m net => ∀ (A : Layer p m), Net.appendLayer net A =
      comp net (Net.relu A (Net.affine (Layer.id p))))
  · intro n m L A
    simp [Net.appendLayer, comp]
  · intro n m k L rest ih A
    simp [Net.appendLayer, comp, ih A]

lemma fineBound_appendLayer {n m p : ℕ} (net : Net n m) (A : Layer p m)
    {prev : Finset (Finset (Fin n))} {g gA : ℝ}
    (hprev : prev.Nonempty)
    (hnet : FineBound net prev g)
    (hA : Layer.BoundOn A.W A.b Finset.univ gA) :
    FineBound (Net.appendLayer net A) prev
      (g * gA * (net.width : ℝ) * Real.sqrt (m : ℝ)) := by
  let one : Net m p := Net.relu A (Net.affine (Layer.id p))
  have hAs : Layer.BoundOn A.W A.b ({Finset.univ} : Finset (Finset (Fin m))) gA :=
    fun S T hS _ => hA S T hS (Finset.mem_univ T)
  have hId : FineBound (Net.affine (Layer.id p)) (admissibleSets A.W A.b) 1 :=
    FineBound.affine (Layer.id p) (admissibleSets A.W A.b) 1
      (Layer.boundOn_of_bound (Layer.fullBound_to_bound (Layer.fullBound_id p) _)
        (admissibleSets A.W A.b))
  have hOne : FineBound one ({Finset.univ} : Finset (Finset (Fin m))) gA := by
    have h := FineBound.relu A (Net.affine (Layer.id p)) {Finset.univ} gA 1 hAs hId
    simpa [one] using h
  have hcomp := fineBound_comp_width net one prev hprev le_rfl hnet hOne
  rw [appendLayer_eq_comp]
  exact hcomp

end Net

end LipschitzNN
