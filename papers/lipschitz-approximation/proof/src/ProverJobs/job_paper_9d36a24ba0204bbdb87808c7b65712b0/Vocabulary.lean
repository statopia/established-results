import Lean
import Mathlib

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

-- Shared append-only definitions for the root theorem and every Math node.
-- Node Formalize may add def/abbrev/structure/class/inductive declarations here.

namespace Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))

/-- `U_j(x) = K x_j - τ_j`, the rescaled coordinate used by the hat function `ψ`. -/
noncomputable def featureU {d : ℕ} (K : ℕ) (τ : Fin d → ℕ) (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  (K : ℝ) * x j - (τ j : ℝ)

/-- `H_j(x) = σ(1 - σ(U_j) - σ(-U_j)) = max (1 - |U_j(x)|) 0`, where `σ(t) = max t 0`. -/
noncomputable def featureH {d : ℕ} (K : ℕ) (τ : Fin d → ℕ) (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  max (1 - max (featureU K τ x j) 0 - max (-(featureU K τ x j)) 0) 0

/-- `V⁰_j(x) = σ(U_j) - σ(U_j - 1)`. -/
noncomputable def featureV0 {d : ℕ} (K : ℕ) (τ : Fin d → ℕ) (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  max (featureU K τ x j) 0 - max (featureU K τ x j - 1) 0

/-- `V¹_j(x) = σ(-U_j) - σ(-U_j - 1)`. -/
noncomputable def featureV1 {d : ℕ} (K : ℕ) (τ : Fin d → ℕ) (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  max (-(featureU K τ x j)) 0 - max (-(featureU K τ x j) - 1) 0

/-- Index type of the feature vector `z_{τ,ε}`: the `d` coordinates `H_j`, then `α_j` copies of
the branch coordinate `V^{ε_j}_j` for each `j`, then `u - ∑ j, α_j` copies of the constant `1`.
Its cardinality is `d + u` as soon as `∑ j, α_j ≤ u`. -/
abbrev FeatureIdx (d : ℕ) (α : Fin d → ℕ) (u : ℕ) : Type :=
  Fin d ⊕ ((Σ j : Fin d, Fin (α j)) ⊕ Fin (u - ∑ j, α j))

/-- The feature vector `z_{τ,ε}(x)` of the grid construction: the `d` hat weights `H_j(x)`,
followed, for each `j`, by `α_j` copies of the signed branch coordinate `V^{ε_j}_j(x)`, and
padded by `u - ∑ j, α_j` copies of the constant `1`. -/
noncomputable def featureVec {d : ℕ} (K : ℕ) (α τ : Fin d → ℕ) (u : ℕ)
    (ε : {j : Fin d // 1 ≤ α j} → Fin 2) (x : Fin d → ℝ) : FeatureIdx d α u → ℝ
  | Sum.inl j => featureH K τ x j
  | Sum.inr (Sum.inl ⟨j, _⟩) =>
      if h : 1 ≤ α j then
        (if ε ⟨j, h⟩ = 0 then featureV0 K τ x j else featureV1 K τ x j)
      else 0
  | Sum.inr (Sum.inr _) => 1

end Paper9d36

namespace Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))

/-! ### The dyadic interpolant of the square on `[0,1]` -/

/-- The dyadic weight sequence `a i = (1/2)^i`; note `a 1 = 1/2` and `a j / 2 = a (j+1)`. -/
noncomputable def dyadA (i : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ i

/-- The dyadic refinement sequence `Z t`, given by the tent-map recursion
`Z t 0 = t` and `Z t (j+1) = a j / 2 - |Z t j - a j / 2|`.

For `j ≥ 1` this is exactly the source recursion: `Z t 1 = a 1 - |t - a 1|` (because
`a 0 / 2 = a 1` and `Z t 0 = t`) and `Z t (j+1) = a j / 2 - |Z t j - a j / 2|`. -/
noncomputable def dyadZ (t : ℝ) (j : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) t
    (fun k zk => dyadA k / 2 - |zk - dyadA k / 2|) j

/-- The dyadic piecewise-linear interpolant `f D t = t - ∑_{j=1}^{D} Z t j / 2^j`. -/
noncomputable def dyadF (D : ℕ) (t : ℝ) : ℝ :=
  t - ∑ j ∈ Finset.Icc 1 D, dyadZ t j / (2 : ℝ) ^ j

end Paper9d36

namespace Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))

/-! ### Vector-valued ReLU networks with exactly two hidden layers -/

/-- A representation of a vector-valued ReLU network (affine maps with a componentwise ReLU
after each hidden layer) with input dimension `d`, output dimension `n` and exactly two hidden
layers: the layer widths are `p_0 = d`, `p_1 = m1`, `p_2 = m2`, `p_3 = n`, the affine maps of
the two hidden layers are `(W1, b1) : ℝ^d → ℝ^{m1}` and `(W2, b2) : ℝ^{m1} → ℝ^{m2}`, and the
output affine map is `(W3, b3) : ℝ^{m2} → ℝ^n`.  The representation-sensitive norm product `ρ`
is the product of the three layerwise `ssnp` operator-norm bounds (see `ssnpNorm`). -/
structure TwoHiddenNet (d n : ℕ) where
  m1 : ℕ
  m2 : ℕ
  W1 : Matrix (Fin m1) (Fin d) ℝ
  b1 : Fin m1 → ℝ
  W2 : Matrix (Fin m2) (Fin m1) ℝ
  b2 : Fin m2 → ℝ
  W3 : Matrix (Fin n) (Fin m2) ℝ
  b3 : Fin n → ℝ

/-- The vector-valued function `ℝ^d → ℝ^n` computed by a two-hidden-layer ReLU network:
`x ↦ W3 · σ(W2 · σ(W1 x + b1) + b2) + b3`. -/
noncomputable def TwoHiddenNet.eval {d n : ℕ} (N : TwoHiddenNet d n) :
    (Fin d → ℝ) → (Fin n → ℝ) :=
  fun x i =>
    (∑ j2 : Fin N.m2, N.W3 i j2 *
      max ((∑ j1 : Fin N.m1, N.W2 j2 j1 *
        max ((∑ l : Fin d, N.W1 j1 l * x l) + N.b1 j1) 0) + N.b2 j2) 0) + N.b3 i

/-- The width `max {p_0, p_1, p_2, p_3}` of a two-hidden-layer vector network. -/
noncomputable def TwoHiddenNet.width {d n : ℕ} (N : TwoHiddenNet d n) : ℕ :=
  max d (max N.m1 (max N.m2 n))

end Paper9d36

