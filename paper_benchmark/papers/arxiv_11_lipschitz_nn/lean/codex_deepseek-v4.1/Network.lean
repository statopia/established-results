import Base

open scoped Matrix.Norms.L2Operator
open Set BigOperators

namespace LipschitzNN

namespace Layer

/-- Composition of two affine layers. -/
def comp {m k n : ℕ} (L₂ : Layer m k) (L₁ : Layer k n) : Layer m n where
  W := L₂.W * L₁.W
  b := L₂.W.mulVec L₁.b + L₂.b

lemma apply_comp {m k n : ℕ} (L₂ : Layer m k) (L₁ : Layer k n) (x : Fin n → ℝ) :
    (L₂.comp L₁).apply x = L₂.apply (L₁.apply x) := by
  ext i
  simp only [apply, comp, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]
  abel

/-- Identity affine layer. -/
def id (n : ℕ) : Layer n n where
  W := 1
  b := 0

@[simp] lemma apply_id (n : ℕ) (x : Fin n → ℝ) : (Layer.id n).apply x = x := by
  ext i
  simp [Layer.apply, Layer.id]

/-- Affine layer from a function description. -/
def ofFun {m n : ℕ} (f : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : Layer m n where
  W := Matrix.of f
  b := b

end Layer

namespace Net

/-- Composition of networks. -/
def comp : {n m k : ℕ} → Net n m → Net m k → Net n k
  | _, _, _, .affine L₁, .affine L₂ => .affine (L₂.comp L₁)
  | _, _, _, .affine L₁, .relu L₂ rest => .relu (L₂.comp L₁) rest
  | _, _, _, .relu L₁ rest₁, net₂ => .relu L₁ (comp rest₁ net₂)

lemma evalVec_comp : {n m k : ℕ} → (net₁ : Net n m) → (net₂ : Net m k) →
    (x : Fin n → ℝ) → evalVec (comp net₁ net₂) x = evalVec net₂ (evalVec net₁ x)
  | _, _, _, .affine L₁, .affine L₂, x => by
      simp only [comp, evalVec, Layer.apply_comp]
  | _, _, _, .affine L₁, .relu L₂ rest, x => by
      simp only [comp, evalVec, Layer.apply_comp]
  | _, _, _, .relu L₁ rest₁, net₂, x => by
      simp only [comp, evalVec]
      exact evalVec_comp rest₁ net₂ (reluVec (L₁.apply x))

lemma eval_compVec {d : ℕ} (net₁ : Net d 1) (net₂ : Net 1 1) (x : E d) :
    eval (comp net₁ net₂) x = evalVec net₂ (fun _ : Fin 1 => eval net₁ x) 0 := by
  simp only [eval, evalVec_comp]
  have h : evalVec net₁ (fun i => x i) = fun _ : Fin 1 => eval net₁ x := by
    funext i
    fin_cases i
    rfl
  rw [h]

end Net

end LipschitzNN
