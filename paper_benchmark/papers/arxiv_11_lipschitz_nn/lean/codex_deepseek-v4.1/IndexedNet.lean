import Serial

set_option maxHeartbeats 2000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

universe u

structure SLayer (α β : Type u) where
  W : Matrix β α ℝ
  b : β → ℝ

namespace SLayer

def apply {α β : Type u} [Fintype α] (L : SLayer α β) (x : α → ℝ) : β → ℝ :=
  L.W.mulVec x + L.b

noncomputable def opNorm {α β : Type u} [Fintype α] [Fintype β] (L : SLayer α β) : ℝ := by
  classical
  exact ‖L.W‖

noncomputable def reindex {α β : Type u} {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : SLayer α β) : Layer m n where
  W := Matrix.of fun i j => L.W (eβ.symm i) (eα.symm j)
  b := fun i => L.b (eβ.symm i)

end SLayer

noncomputable def reindexVec {α : Type u} {n : ℕ} (e : α ≃ Fin n) (x : α → ℝ) :
    Fin n → ℝ := fun i => x (e.symm i)

noncomputable def unindexVec {α : Type u} {n : ℕ} (e : α ≃ Fin n) (x : Fin n → ℝ) :
    α → ℝ := fun a => x (e a)

@[simp] lemma unindexVec_reindex {α : Type u} {n : ℕ} (e : α ≃ Fin n) (x : α → ℝ) :
    unindexVec e (reindexVec e x) = x := by
  ext a
  simp [unindexVec, reindexVec]

@[simp] lemma reindexVec_unindex {α : Type u} {n : ℕ} (e : α ≃ Fin n) (x : Fin n → ℝ) :
    reindexVec e (unindexVec e x) = x := by
  ext i
  simp [unindexVec, reindexVec]

lemma reindexVec_relu {α : Type u} [Fintype α] {n : ℕ} (e : α ≃ Fin n) (x : α → ℝ) :
    reindexVec e (fun i => max (x i) 0) = reluVec (reindexVec e x) := by
  ext i
  simp [reindexVec, reluVec]

lemma SLayer.reindex_apply {α β : Type u} [Fintype α] {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : SLayer α β) (x : Fin n → ℝ) :
    (L.reindex eα eβ).apply x = reindexVec eβ (L.apply (unindexVec eα x)) := by
  ext i
  simp only [Layer.apply, SLayer.reindex, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Pi.add_apply, reindexVec, unindexVec, SLayer.apply]
  congr 1
  symm
  refine Fintype.sum_equiv eα
    (fun a : α => L.W (eβ.symm i) a * x (eα a))
    (fun j : Fin n => L.W (eβ.symm i) (eα.symm j) * x j) ?_
  intro a
  simp

lemma SLayer.reindex_opNorm_eq {α β : Type u} [Fintype α] [Fintype β] {m n : ℕ}
    (eα : α ≃ Fin n) (eβ : β ≃ Fin m) (L : SLayer α β) :
    ‖(L.reindex eα eβ).W‖ = L.opNorm := by
  classical
  unfold SLayer.opNorm
  exact Matrix.norm_reindex_eq eβ eα L.W


lemma Matrix.l2_opNorm_le_entry_bound {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix β α ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) :
    ‖A‖ ≤ M * (Fintype.card α : ℝ) * Real.sqrt (Fintype.card β : ℝ) := by
  classical
  let C : ℝ := M * (Fintype.card α : ℝ) * Real.sqrt (Fintype.card β : ℝ)
  have hcardα : 0 ≤ (Fintype.card α : ℝ) := by positivity
  have hcardβ : 0 ≤ (Fintype.card β : ℝ) := by positivity
  have hC : 0 ≤ C := by positivity
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC ?_
  intro x
  change ‖Matrix.toEuclideanLin A x‖ ≤ C * ‖x‖
  let y := Matrix.toEuclideanLin A x
  have hxnorm : 0 ≤ ‖x‖ := norm_nonneg x
  have hxcoord : ∀ j : α, |x.ofLp j| ≤ ‖x‖ := by
    intro j
    have h := PiLp.norm_apply_le (p := 2) x j
    exact h
  have hycoord : ∀ i : β, |y.ofLp i| ≤ M * (Fintype.card α : ℝ) * ‖x‖ := by
    intro i
    have hy : y.ofLp i = ∑ j : α, A i j * x.ofLp j := by
      simp [y, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    rw [hy]
    calc
      |∑ j : α, A i j * x.ofLp j| ≤ ∑ j : α, |A i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : α, |A i j| * |x.ofLp j| := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [abs_mul]
      _ ≤ ∑ j : α, M * ‖x‖ := by
          refine Finset.sum_le_sum ?_
          intro j _
          exact mul_le_mul (hA i j) (hxcoord j) (abs_nonneg _) hM
      _ = (Fintype.card α : ℝ) * (M * ‖x‖) := by simp
      _ = M * (Fintype.card α : ℝ) * ‖x‖ := by ring
  have hysq : ‖y‖ ^ 2 ≤ ((Fintype.card β : ℝ) * (M * (Fintype.card α : ℝ) * ‖x‖) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq y]
    calc
      (∑ i : β, ‖y.ofLp i‖ ^ 2) ≤ ∑ i : β, (M * (Fintype.card α : ℝ) * ‖x‖) ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro i _
        rw [Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (y.ofLp i), mul_nonneg hM (mul_nonneg hcardα hxnorm)]) (hycoord i)
      _ = (Fintype.card β : ℝ) * (M * (Fintype.card α : ℝ) * ‖x‖) ^ 2 := by simp
  have hsqrtβ : 0 ≤ Real.sqrt (Fintype.card β : ℝ) := Real.sqrt_nonneg _
  have hbound : ‖y‖ ≤ Real.sqrt (Fintype.card β : ℝ) * (M * (Fintype.card α : ℝ) * ‖x‖) := by
    have hright : 0 ≤ Real.sqrt (Fintype.card β : ℝ) * (M * (Fintype.card α : ℝ) * ‖x‖) := by positivity
    rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq hright]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, Real.sq_sqrt hcardβ]
    simpa [mul_assoc] using hysq
  calc
    ‖y‖ ≤ Real.sqrt (Fintype.card β : ℝ) * (M * (Fintype.card α : ℝ) * ‖x‖) := hbound
    _ = C * ‖x‖ := by dsimp [C]; ring

/-- Semantic finite-indexed network together with its compiled ordinary network and certificates. -/
structure INet (α β : Type u) [Fintype α] [Fintype β] where
  net : Net (Fintype.card α) (Fintype.card β)
  eval : (α → ℝ) → (β → ℝ)
  eval_toNet : ∀ x : α → ℝ,
    Net.evalVec net (reindexVec (Fintype.equivFin α) x) =
      reindexVec (Fintype.equivFin β) (eval x)
  bound : ℝ
  strongBound : Net.StrongBound net bound

namespace INet

noncomputable def layer {α β : Type u} [Fintype α] [Fintype β] (L : SLayer α β)
    (g : ℝ) (hg : L.opNorm ≤ g) : INet α β where
  net := Net.affine (L.reindex (Fintype.equivFin α) (Fintype.equivFin β))
  eval := L.apply
  eval_toNet := by
    intro x
    simp only [Net.evalVec]
    rw [SLayer.reindex_apply, unindexVec_reindex]
  bound := g
  strongBound := Net.StrongBound.affine _ g
    (Matrix.fullBound_of_norm_le (by
      rw [SLayer.reindex_opNorm_eq]
      exact hg))

noncomputable def relu {α β γ : Type u} [Fintype α] [Fintype β] [Fintype γ]
    (L : SLayer α γ) (rest : INet γ β) (g₁ g₂ : ℝ)
    (hg₁ : L.opNorm ≤ g₁) (hg₂ : rest.bound = g₂) : INet α β where
  net := Net.relu (L.reindex (Fintype.equivFin α) (Fintype.equivFin γ)) rest.net
  eval := fun x => rest.eval (fun j => max (L.apply x j) 0)
  eval_toNet := by
    intro x
    simp only [Net.evalVec]
    rw [SLayer.reindex_apply, unindexVec_reindex]
    rw [← reindexVec_relu]
    rw [rest.eval_toNet]
  bound := g₁ * g₂
  strongBound := by
    subst hg₂
    exact Net.StrongBound.relu _ rest.net g₁ rest.bound
      (Matrix.fullBound_of_norm_le (by
        rw [SLayer.reindex_opNorm_eq]
        exact hg₁)) rest.strongBound

noncomputable def comp {α β γ : Type u} [Fintype α] [Fintype β] [Fintype γ]
    (a : INet α β) (b : INet β γ) : INet α γ where
  net := Net.comp a.net b.net
  eval := fun x => b.eval (a.eval x)
  eval_toNet := by
    intro x
    rw [Net.evalVec_comp, a.eval_toNet, b.eval_toNet]
  bound := a.bound * b.bound
  strongBound := Net.comp_strongBound a.net b.net a.strongBound b.strongBound

@[simp] lemma eval_layer {α β : Type u} [Fintype α] [Fintype β]
    (L : SLayer α β) (g : ℝ) (hg : L.opNorm ≤ g) (x : α → ℝ) :
    (layer L g hg).eval x = L.apply x := rfl

@[simp] lemma eval_relu {α β γ : Type u} [Fintype α] [Fintype β] [Fintype γ]
    (L : SLayer α γ) (rest : INet γ β) (g₁ g₂ : ℝ)
    (hg₁ : L.opNorm ≤ g₁) (hg₂ : rest.bound = g₂) (x : α → ℝ) :
    (relu L rest g₁ g₂ hg₁ hg₂).eval x =
      rest.eval (fun j => max (L.apply x j) 0) := rfl

@[simp] lemma eval_comp {α β γ : Type u} [Fintype α] [Fintype β] [Fintype γ]
    (a : INet α β) (b : INet β γ) (x : α → ℝ) :
    (comp a b).eval x = b.eval (a.eval x) := rfl

end INet

end LipschitzNN
