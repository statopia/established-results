import Lean
import Mathlib

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

-- Shared append-only definitions for the root theorem and every Math node.
-- Node Formalize may add def/abbrev/structure/class/inductive declarations here.

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

/-- The dyadic mesh `h_ℓ = 2^{-ℓ}` at level `ℓ`. -/
noncomputable def hScale (l : ℕ) : ℝ := ((2 : ℝ) ^ l)⁻¹

/-- The dyadic midpoint `m_{ℓ,a} = (a + 1/2) h_ℓ`. -/
noncomputable def dyadicMid (l a : ℕ) : ℝ := ((a : ℝ) + 1 / 2) * hScale l

/-- The dyadic tent
`V_{ℓ,a}(t) = reluAct (t - x_{ℓ,a}) - 2 reluAct (t - m_{ℓ,a}) + reluAct (t - x_{ℓ,a+1})`,
where `x_{ℓ,a} = a h_ℓ`, `m_{ℓ,a} = (a + 1/2) h_ℓ`, `x_{ℓ,a+1} = (a + 1) h_ℓ` and
`reluAct r = max r 0`. -/
noncomputable def tentV (l a : ℕ) (t : ℝ) : ℝ :=
  max (t - (a : ℝ) * hScale l) 0 - 2 * max (t - dyadicMid l a) 0 +
    max (t - ((a : ℝ) + 1) * hScale l) 0

/-- The endpoint factors `ρ_0(t) = 1 - t` and `ρ_1(t) = t`, indexed by `ε ∈ {0,1}`. -/
noncomputable def rhoEndpoint (e : Fin 2) (t : ℝ) : ℝ := if (e : ℕ) = 0 then 1 - t else t

/-- The mixed-difference sign `ε_ν ∈ {-1, 0, 1}` attached to `ν ∈ {0,1,2}`
(`ν = 0 ↦ -1`, `ν = 1 ↦ 0`, `ν = 2 ↦ 1`). -/
noncomputable def shiftStep (v : Fin 3) : ℝ :=
  if (v : ℕ) = 0 then -1 else if (v : ℕ) = 1 then 0 else 1

/-- The mixed-difference weight `ω_ν`: `ω_0 = -1/2`, `ω_1 = 1`, `ω_2 = -1/2`. -/
noncomputable def weightStep (v : Fin 3) : ℝ := if (v : ℕ) = 1 then 1 else -1 / 2

/-- The one-dimensional interpolation operator `I^{(k)}_j` at dyadic level `j` applied in
coordinate `k`: `∑_{τ = 0}^{2^j} g(y with y_k = τ 2^{-j}) ψ(2^j y_k - τ)` with
`ψ(r) = max (1 - |r|) 0`. -/
noncomputable def interpCoord (d j : ℕ) (k : Fin d) (g : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) : ℝ :=
  ∑ τ : Fin ((2 : ℕ) ^ j + 1),
    g (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ j))) *
      max (1 - |((2 : ℝ) ^ j) * y k - (τ : ℝ)|) 0

/-- The one-dimensional detail operator `δ^{(k)}_ℓ = I^{(k)}_{ℓ+1} - I^{(k)}_ℓ`. -/
noncomputable def deltaCoord (d : ℕ) (k : Fin d) (l : ℕ) (g : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) : ℝ :=
  interpCoord d (l + 1) k g y - interpCoord d l k g y

/-- The multiscale component
`U_λ = (∏_{k ∈ A} δ^{(k)}_{ℓ_k}) (∏_{k ∉ A} I^{(k)}_0) f`. -/
noncomputable def ULambda (d : ℕ) (A : Finset (Fin d)) (lev : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ((List.finRange d).foldl
      (fun (g : (Fin d → ℝ) → ℝ) (k : Fin d) =>
        if k ∈ A then deltaCoord d k (lev k) g else interpCoord d 0 k g)
      f) x

/-- The active-coordinate factor `D_{λ,ε}(x_A) = [(∏_{k ∈ A} δ^{(k)}_{ℓ_k}) f](x_A, ε)`:
the active coordinates are read off `x`, the inactive ones are fixed to `eps`. -/
noncomputable def DLambda (d : ℕ) (A : Finset (Fin d)) (lev : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (eps x : Fin d → ℝ) : ℝ :=
  ((List.finRange d).foldl
      (fun (g : (Fin d → ℝ) → ℝ) (k : Fin d) =>
        if k ∈ A then deltaCoord d k (lev k) g else g)
      f) (fun k : Fin d => if k ∈ A then x k else eps k)

/-- The active levels, with the inactive coordinates assigned level `0` (so that they
contribute a single tent index). -/
def levEff (d : ℕ) (A : Finset (Fin d)) (lev : Fin d → ℕ) (k : Fin d) : ℕ :=
  if k ∈ A then lev k else 0

/-- The mixed centered difference of the single-coordinate slice `f_{A,ε}` at the midpoints
`m_{ℓ_k,a_k}` with half-steps `h_{ℓ_k}`, i.e. the tensor product of the one-dimensional
second differences `f_{A,ε}(…m…) − (f_{A,ε}(…x_a…) + f_{A,ε}(…x_{a+1}…))/2`.
Inactive coordinates are held at `eps`. -/
noncomputable def mixedCenterDiff (d : ℕ) (A : Finset (Fin d)) (lev : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (eps : Fin d → ℝ) (a : Fin d → ℕ) : ℝ :=
  ∑ ν : (k : Fin d) → Fin 3,
    (∏ k : Fin d, if k ∈ A then weightStep (ν k) else if ν k = 0 then (1 : ℝ) else 0) *
      f (fun k : Fin d =>
        if k ∈ A then dyadicMid (lev k) (a k) + shiftStep (ν k) * (hScale (lev k) / 2)
        else eps k)

/-- The tent expansion of the active-coordinate factor,
`∑_{a} (2^{|A|} d_{λ,ε,a} / ∏_{k ∈ A} h_{ℓ_k}) ∏_{k ∈ A} V^{(k)}_{ℓ_k,a_k}(x_k)`. -/
noncomputable def tentExpansion (d : ℕ) (A : Finset (Fin d)) (lev : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (eps : Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ a : (k : Fin d) → Fin (2 ^ levEff d A lev k),
    ((2 : ℝ) ^ A.card * mixedCenterDiff d A lev f eps (fun k : Fin d => (a k).val)) /
        (∏ k ∈ A, hScale (lev k)) *
      (∏ k ∈ A, tentV (lev k) (a k).val (x k))

/-- The real vector `(ε_k)_{k ∈ Fin d}` attached to a vertex `ε ∈ {0,1}^d`. -/
noncomputable def epsVal {d : ℕ} (eps : (k : Fin d) → Fin 2) : Fin d → ℝ :=
  fun k => ((eps k : ℕ) : ℝ)

end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

/-- The coefficient envelope `d_λ^*` of the multiscale component with active set `A` and
levels `lev`: the maximum of `|d_{λ,ε,a}|` over the boundary configurations `ε ∈ {0,1}^d`
(only the inactive coordinates enter `mixedCenterDiff`) and over the tent indices `a` of
the active coordinates. -/
noncomputable def dEnvelope (d : ℕ) (A : Finset (Fin d)) (lev : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (eps : (k : Fin d) → Fin 2)
      (a : (k : Fin d) → Fin (2 ^ levEff d A lev k)),
      r = |mixedCenterDiff d A lev f (epsVal eps) (fun k : Fin d => (a k).val)|}

/-- The outer scale `c_λ = ∏_{k ∈ A} h_{ℓ_k}^κ` attached to an active set `A` and levels
`lev`, for an outer-scale exponent `κ`. -/
noncomputable def cLambda (d : ℕ) (A : Finset (Fin d)) (lev : Fin d → ℕ) (kappa : ℝ) : ℝ :=
  ∏ k ∈ A, Real.rpow (hScale (lev k)) kappa

/-- The exponent `ζ = ½ min{½, (s − d/2 − 1)/d} > 0` of the mixed centered-difference
bound. -/
noncomputable def zetaExp (d : ℕ) (s : ℝ) : ℝ :=
  (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ))

end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

/-- The unit cube `[0,1]^m ⊆ ℝ^m`, as the product-order interval
`Set.Icc (0 : Fin m → ℝ) (1 : Fin m → ℝ)`. -/
def unitCube (m : ℕ) : Set (Fin m → ℝ) := Set.Icc (0 : Fin m → ℝ) (1 : Fin m → ℝ)

/-- The list of coordinate directions of the multi-index `v : Fin m → ℕ`: `v j` copies of
the index `j`, for every `j : Fin m`. -/
def multiIndexList {m : ℕ} (v : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap (fun j => List.replicate (v j) j)

/-- The mixed partial derivative of `F` at `x` with respect to the multi-index `v`,
i.e. the order `‖v‖₁` iterated derivative on the unit cube evaluated at the standard
multi-vector built from the coordinate directions listed by `multiIndexList v`. -/
noncomputable def mixedPartial (m : ℕ) (v : Fin m → ℕ) (F : (Fin m → ℝ) → ℝ)
    (x : Fin m → ℝ) : ℝ :=
  iteratedFDerivWithin ℝ (multiIndexList v).length F (unitCube m) x
    (fun i => Pi.single ((multiIndexList v).get i) (1 : ℝ))

end Statlib.Imported

namespace Statlib.Imported.ZeroAccumulator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))

/-- The ReLU activation `σ t = max {t, 0}`. -/
noncomputable def relu (t : ℝ) : ℝ := max t 0

/-- The operator norm of a real matrix, induced by the Euclidean (`ℓ²`) norms on the domain
and on the codomain (i.e. the spectral norm). -/
noncomputable def opNorm {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖

/-- `𝓘(W, b)`: the family of admissible index sets for the affine rows `(W_i, b_i)` — no two
distinct rows of an admissible set are exact opposites. -/
def Iota {m p : Type*} (W : Matrix m p ℝ) (b : m → ℝ) : Set (Finset m) :=
  {I | ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (W i, b i) ≠ -(W j, b j)}

/-- The split spectral-norm-product factor of `(W, b)` with respect to the admissible column
family `Jset`: `max_{I ∈ 𝓘(W,b), J ∈ Jset} ‖W_{I,J}‖_op`.  Submatrices without rows or
without columns have operator norm zero. -/
noncomputable def ssnp {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (W : Matrix m p ℝ) (b : m → ℝ) (Jset : Set (Finset p)) : ℝ :=
  sSup {r : ℝ | ∃ I ∈ Iota W b, ∃ J ∈ Jset,
    r = opNorm (W.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → p))}

/-- A ReLU feedforward network representation `Θ` with `D` hidden layers and layer widths `w`
(`p_0 = w 0 = d`, `p_{D+1} = w (D+1) = 1`); layer `k` (`0 ≤ k ≤ D`) carries the affine map
`φ_{k+1}(y) = W^(k+1) y + b^(k+1)` with `W^(k+1) ∈ ℝ^{p_{k+1} × p_k}` and
`b^(k+1) ∈ ℝ^{p_{k+1}}`. -/
structure ReluNet (d D : ℕ) (w : ℕ → ℕ) where
  W : (k : Fin (D + 1)) → Matrix (Fin (w ((k : ℕ) + 1))) (Fin (w (k : ℕ))) ℝ
  b : (k : Fin (D + 1)) → (Fin (w ((k : ℕ) + 1)) → ℝ)

namespace ReluNet
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))



/-- The hidden vectors of `Θ`: level `0` is the input and level `k+1` is
`σ ⊙ φ_{k+1}` applied to level `k` (junk value outside the range `k < D`). -/
noncomputable def hidVec {d D : ℕ} {w : ℕ → ℕ} (Θ : ReluNet d D w) : (k : ℕ) → (Fin (w 0) → ℝ) → (Fin (w k) → ℝ)
  | 0 => fun x => x
  | (k + 1) => fun x =>
      if h : k < D then
        fun i => relu ((∑ j : Fin (w k), Θ.W ⟨k, Nat.lt_succ_of_lt h⟩ i j * hidVec Θ k x j)
          + Θ.b ⟨k, Nat.lt_succ_of_lt h⟩ i)
      else fun _ => 0

/-- The linear output map of `Θ` (no activation on the last affine map). -/
noncomputable def output {d D : ℕ} {w : ℕ → ℕ} (Θ : ReluNet d D w) (x : Fin (w 0) → ℝ) : Fin (w (D + 1)) → ℝ :=
  fun i => (∑ j : Fin (w D), Θ.W ⟨D, Nat.lt_succ_self D⟩ i j * Θ.hidVec D x j)
    + Θ.b ⟨D, Nat.lt_succ_self D⟩ i

/-- The scalar output `f_Θ(x) = φ_{D+1} ∘ σ ⊙ φ_D ∘ ⋯ ∘ σ ⊙ φ_1 (x)`. -/
noncomputable def eval {d D : ℕ} {w : ℕ → ℕ} (Θ : ReluNet d D w) (hw : w (D + 1) = 1) (x : Fin (w 0) → ℝ) : ℝ :=
  Θ.output x ⟨0, by rw [hw]; exact Nat.one_pos⟩

/-- The index families `𝓘_ℓ`: `𝓘_0 = {{1,…,p_0}}`, `𝓘_ℓ = 𝓘(W^(ℓ), b^(ℓ))` for
`1 ≤ ℓ ≤ D`. -/
noncomputable def levelIdx {d D : ℕ} {w : ℕ → ℕ} (Θ : ReluNet d D w) (k : Fin (D + 1)) : Set (Finset (Fin (w k))) :=
  Fin.cases (n := D) (motive := fun k => Set (Finset (Fin (w k)))) {Finset.univ}
    (fun j : Fin D => Iota (Θ.W (Fin.castSucc j)) (Θ.b (Fin.castSucc j))) k

/-- The `ssnp` factor `‖W^(k+1)‖_{ssnp,Θ}` of layer `k`. -/
noncomputable def ssnpFactor {d D : ℕ} {w : ℕ → ℕ} (Θ : ReluNet d D w) (k : Fin (D + 1)) : ℝ :=
  ssnp (Θ.W k) (Θ.b k) (Θ.levelIdx k)

/-- The representation norm product `ρ(f_Θ) = ∏_{ℓ=1}^{D+1} ‖W^(ℓ)‖_{ssnp,Θ}`. -/
noncomputable def rho {d D : ℕ} {w : ℕ → ℕ} (Θ : ReluNet d D w) : ℝ := ∏ k : Fin (D + 1), Θ.ssnpFactor k

/-- `Θ` is balanced at level `Γ`: the first and final `ssnp` factors are at most `√Γ` and the
intermediate factors are at most one. -/
def Balanced {d D : ℕ} {w : ℕ → ℕ} (Θ : ReluNet d D w) (Γ : ℝ) : Prop :=
  Θ.ssnpFactor ⟨0, Nat.succ_pos D⟩ ≤ Real.sqrt Γ ∧
  Θ.ssnpFactor ⟨D, Nat.lt_succ_self D⟩ ≤ Real.sqrt Γ ∧
  ∀ k : Fin (D + 1), 1 ≤ (k : ℕ) → (k : ℕ) + 1 ≤ D → Θ.ssnpFactor k ≤ 1

/-- The first augmented block matrix `[[1, 0], [0, I_d], [0, √a W_{I,:}]]` acting on
`(S, x)`; the rows are the `S`-coordinate, the `x`-coordinates and the rows `I` of `W`. -/
noncomputable def block1 (p₁ d : ℕ) (W : Matrix (Fin p₁) (Fin d) ℝ) (a : ℝ)
    (I : Finset (Fin p₁)) :
    Matrix ((Fin 1 ⊕ Fin d) ⊕ ↥I) (Fin 1 ⊕ Fin d) ℝ :=
  fun r c =>
    match r, c with
    | Sum.inl (Sum.inl _), Sum.inl _ => 1
    | Sum.inl (Sum.inl _), Sum.inr _ => 0
    | Sum.inl (Sum.inr _), Sum.inl _ => 0
    | Sum.inl (Sum.inr i), Sum.inr j => if i = j then 1 else 0
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr i, Sum.inr j => Real.sqrt a * W (i : Fin p₁) j


/-- The final augmented block matrix `[[1, 0, √a (w_J)ᵀ], [0, I_d, 0]]` acting on `(S, x)`
together with the columns `J` of the last layer; `ww` are the weights of the scalar output row. -/
noncomputable def block2 (d p : ℕ) (ww : Fin p → ℝ) (a : ℝ) (J : Finset (Fin p)) :
    Matrix (Fin 1 ⊕ Fin d) ((Fin 1 ⊕ Fin d) ⊕ ↥J) ℝ :=
  fun r c =>
    match r, c with
    | Sum.inl _, Sum.inl (Sum.inl _) => 1
    | Sum.inl _, Sum.inl (Sum.inr _) => 0
    | Sum.inr _, Sum.inl (Sum.inl _) => 0
    | Sum.inr i, Sum.inl (Sum.inr j) => if i = j then 1 else 0
    | Sum.inl _, Sum.inr j => Real.sqrt a * ww j
    | Sum.inr _, Sum.inr _ => 0

/-- The update map `(S, x) ↦ (S + a φ(x), x)` on `ℝ^{d+1}`, the accumulator being
coordinate `0` and `x` the remaining coordinates. -/
noncomputable def updateFun {d D : ℕ} {w : ℕ → ℕ} (Θ : ReluNet d D w) (hw : w (D + 1) = 1) (a : ℝ)
    (v : Fin (w 0 + 1) → ℝ) : Fin (w 0 + 1) → ℝ :=
  fun i => Fin.cases (motive := fun _ => ℝ)
    (v ⟨0, Nat.succ_pos (w 0)⟩ + a * Θ.eval hw (fun j => v (Fin.succ j)))
    (fun j => v (Fin.succ j)) i

/-- The augmented network `Θa` (widths `wa`, input dim `w 0 + 1`, one extra hidden layer)
computes the update map `(S, x) ↦ (S + a φ(x), x)` with the accumulator in coordinate `0`
and an identity readout on the `x`-coordinates. -/
def ComputesUpdate {d D : ℕ} {w : ℕ → ℕ} (Θ : ReluNet d D w) (hw : w (D + 1) = 1) (a : ℝ) (wa : ℕ → ℕ)
    (hwa0 : wa 0 = w 0 + 1) (hwaout : wa (D + 2) = w 0 + 1)
    (Θa : ReluNet (w 0 + 1) (D + 1) wa) : Prop :=
  ∀ (v : Fin (w 0 + 1) → ℝ) (i : Fin (wa (D + 2))),
    Θa.output (fun j => v (hwa0 ▸ j)) i = updateFun Θ hw a v (hwaout ▸ i)

/-- The augmented network `Θa` computes the update map `(S, x) ↦ (S + a φ(x), x)` **on the
nonnegative orthant with `S + a φ(x) ≥ 0`**: the state-restricted companion of `ComputesUpdate`,
which is the reading of the source proof.  The construction realizes the identity channels of
`(S, x)` through `relu`, so the equalities `relu(S) = S`, `relu(x_j) = x_j` and
`relu(S + a φ(x)) = S + a φ(x)` — and hence the readout computation — are available exactly on
componentwise nonnegative states with `S + a φ(x) ≥ 0`, and are not claimed off that region. -/
def ComputesUpdateOnNonneg {d D : ℕ} {w : ℕ → ℕ} (Θ : ReluNet d D w) (hw : w (D + 1) = 1) (a : ℝ) (wa : ℕ → ℕ)
    (hwa0 : wa 0 = w 0 + 1) (hwaout : wa (D + 2) = w 0 + 1)
    (Θa : ReluNet (w 0 + 1) (D + 1) wa) : Prop :=
  ∀ (v : Fin (w 0 + 1) → ℝ), (∀ k, 0 ≤ v k) →
    0 ≤ v ⟨0, Nat.succ_pos (w 0)⟩ + a * Θ.eval hw (fun j => v (Fin.succ j)) →
    ∀ i : Fin (wa (D + 2)),
      Θa.output (fun j => v (hwa0 ▸ j)) i = updateFun Θ hw a v (hwaout ▸ i)


end ReluNet
end Statlib.Imported.ZeroAccumulator

namespace Statlib.Imported.ZeroUnivariate
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroUnivariate then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroUnivariate))

/-! ## ReLU activation, affine layers, feedforward ReLU networks -/

/-- The ReLU activation `σ(t) = max {t, 0}`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Componentwise ReLU activation `σ ⊙ v` applied to a vector `v`. -/
def reluVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun i => relu (v i)

/-- The affine map `φ(x) = W x + b` of an affine layer `(W, b) ∈ ℝ^{m×p} × ℝ^m`. -/
def affineMap {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    Fin m → ℝ :=
  W.mulVec x + b

/-- A feedforward ReLU network
`f_Θ(x) = φ_{D+1} ∘ σ ⊙ φ_D ∘ ⋯ ∘ σ ⊙ φ_1(x)`, `φ_ℓ(x) = W^{(ℓ)} x + b^{(ℓ)}`,
where `D` is the hidden depth (the number of hidden ReLU layers), the layer matrices are
`W^{(ℓ)} ∈ ℝ^{p_ℓ × p_{ℓ-1}}` for `ℓ = 1, …, D+1` (stored as `W ℓ` for `ℓ = 0, …, D`),
`p 0 = d` is the input dimension and `p (D+1)` the output dimension.  Hidden depth `D = 0`
corresponds to a single affine map (no hidden ReLU layer); the final affine map is not counted
as a hidden layer. -/
structure ReLUNet where
  D : ℕ
  p : ℕ → ℕ
  W : (ℓ : ℕ) → Matrix (Fin (p (ℓ + 1))) (Fin (p ℓ)) ℝ
  b : (ℓ : ℕ) → Fin (p (ℓ + 1)) → ℝ

/-- The width `𝓦 = max {p_0, p_1, …, p_{D+1}}` of a network. -/
def ReLUNet.width (N : ReLUNet) : ℕ := (Finset.range (N.D + 2)).sup N.p

/-! ## Admissible row-index families `I(W, b)` -/

/-- For an affine layer `(W, b) ∈ ℝ^{m×p} × ℝ^m`,
`I(W,b) = {I ⊆ {1,…,m} : (W_i, b_i) ≠ -(W_j, b_j) for all distinct i, j ∈ I}`:
the family of row-index sets in which no two selected affine rows are equal up to a
simultaneous sign flip.  The empty set is included. -/
noncomputable def admissibleSet {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Finset (Finset (Fin m)) := by
  classical
  exact (Finset.univ : Finset (Fin m)).powerset.filter
    (fun I => ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → (W i, b i) ≠ -(W i', b i'))

/-- The initial family `I_0 = {{1, …, p_0}}`. -/
def startSet (n : ℕ) : Finset (Finset (Fin n)) := {Finset.univ}

/-- The final family `I_{D+1} = {{1, …, p_{D+1}}}` for vector-valued affine outputs; for scalar
outputs it would be `{{1}}`. -/
def endSet (n : ℕ) : Finset (Finset (Fin n)) := {Finset.univ}

/-! ## Split spectral norms -/

/-- The Euclidean induced operator norm (spectral norm) of a matrix, expressed through the
Euclidean-space linear map it induces. -/
noncomputable def matOpNorm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) A)‖

/-- The split spectral norm of a layer,
`‖W‖_{ssnp,Θ} = max_{I ∈ I_ℓ, J ∈ I_{ℓ-1}} ‖W_{I,J}‖_{op}`,
where `‖·‖_{op}` is the Euclidean induced operator norm and the maximum over the empty family
(and hence the norm of an empty submatrix) is `0`. -/
noncomputable def splitNorm {m n : ℕ} (Is : Finset (Finset (Fin m)))
    (Js : Finset (Finset (Fin n))) (W : Matrix (Fin m) (Fin n) ℝ) : ℝ := by
  exact ((Is.product Js).image (fun p =>
    matOpNorm (W.submatrix (fun (i : {i // i ∈ p.1}) => (i : Fin m))
      (fun (j : {j // j ∈ p.2}) => (j : Fin n))))).max.getD 0

/-- The split spectral norm product `ρ(f_Θ) = ∏_{ℓ=1}^{D+1} ‖W^{(ℓ)}‖_{ssnp,Θ}`, given the
representation-dependent families `I_0, …, I_{D+1}` (`I_0 = startSet (dim 0)`,
`I_{D+1} = endSet (dim (D+1))` and `I_ℓ = I(W^{(ℓ)}, b^{(ℓ)})` for `1 ≤ ℓ ≤ D`). -/
noncomputable def splitRho {D : ℕ} {dim : Fin (D + 2) → ℕ}
    (Is : (ℓ : Fin (D + 2)) → Finset (Finset (Fin (dim ℓ))))
    (W : (ℓ : Fin (D + 1)) → Matrix (Fin (dim ℓ.succ)) (Fin (dim ℓ.castSucc)) ℝ) : ℝ :=
  ∏ ℓ : Fin (D + 1), splitNorm (Is ℓ.succ) (Is ℓ.castSucc) (W ℓ)

/-! ## The dyadic scan grid -/

/-- `K_j = 2^j`. -/
def Kj (j : ℕ) : ℕ := 2 ^ j

/-- `h_j = K_j^{-1} = 2^{-j}`. -/
noncomputable def hj (j : ℕ) : ℝ := ((Kj j : ℝ))⁻¹

/-- `x_{j,k} = k h_j`. -/
noncomputable def xjk (j k : ℕ) : ℝ := (k : ℝ) * hj j

/-- `m_{j,k} = (k + 1/2) h_j`. -/
noncomputable def mjk (j k : ℕ) : ℝ := ((k : ℝ) + 1 / 2) * hj j

/-- `τ_{j,k}(x) = h_j/2 - |x - m_{j,k}|`.  It is nonnegative on `[x_{j,k}, x_{j,k+1}]` and
nonpositive outside, but it is not replaced by its positive part. -/
noncomputable def taujk (j k : ℕ) (x : ℝ) : ℝ := hj j / 2 - |x - mjk j k|

/-- `ã⁺ = σ(ã)`. -/
def coeffPlus (a : ℝ) : ℝ := relu a

/-- `ã⁻ = σ(-ã)`. -/
def coeffMinus (a : ℝ) : ℝ := relu (-a)

/-- `q⁺_{j,k}(x) = ã⁺ τ_{j,k}(x)`.  This is *not* the positive part of `q`: since `τ_{j,k}` may be
negative, `q⁺_{j,k}` may be negative. -/
noncomputable def qplus (j k : ℕ) (a x : ℝ) : ℝ := coeffPlus a * taujk j k x

/-- `q⁻_{j,k}(x) = ã⁻ τ_{j,k}(x)`. -/
noncomputable def qminus (j k : ℕ) (a x : ℝ) : ℝ := coeffMinus a * taujk j k x

/-! ## The two-hidden-layer block -/

/-- The carried state `z = (Ī_j, P_{j,k-1}, N_{j,k-1}, x)ᵀ ∈ ℝ^4`. -/
def vec4 (Ibar P N x : ℝ) : Fin 4 → ℝ := ![Ibar, P, N, x]

/-- The initial carried state of the scan, where `P_{j,-1} = N_{j,-1} = 0`
(a base-case condition, kept separate from the induction-step block). -/
def initState (Ibar x : ℝ) : Fin 4 → ℝ := vec4 Ibar 0 0 x

/-- The map computed by the block: the first hidden ReLU layer `V¹` of width `5`, the affine
recombination `R¹` (fused with `V²`, not an additional hidden layer), the second hidden ReLU
layer `V²` of width `10`, and the final affine map `W²` (output dimension `4`).  The dimensions
are `4 → 5 → (6) → 10 → 4`, so the hidden widths are `5` and `10`. -/
def blockMap (V1 : Matrix (Fin 5) (Fin 4) ℝ) (b1 : Fin 5 → ℝ)
    (R1 : Matrix (Fin 6) (Fin 5) ℝ) (c1 : Fin 6 → ℝ)
    (V2 : Matrix (Fin 10) (Fin 6) ℝ) (b2 : Fin 10 → ℝ)
    (W2 : Matrix (Fin 4) (Fin 10) ℝ) (b3 : Fin 4 → ℝ)
    (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  W2.mulVec (reluVec (V2.mulVec (R1.mulVec (reluVec (V1.mulVec z + b1)) + c1) + b2)) + b3

/-- The split spectral norm product `ρ(f_Θ) = ∏_{ℓ=1}^{3} ‖W^{(ℓ)}‖_{ssnp,Θ}` of the block
network with layers `(V¹, b¹)`, `(V²R¹, V²c¹ + b²)` and `(W², b³)`, where the middle layer is the
fused second hidden layer and the admissible families are
`I_0 = {{1,2,3,4}}`, `I_1 = I(V¹,b¹)`, `I_2 = I(V²R¹, V²c¹+b²)`, `I_3 = {{1,2,3,4}}`. -/
noncomputable def blockRho (V1 : Matrix (Fin 5) (Fin 4) ℝ) (b1 : Fin 5 → ℝ)
    (R1 : Matrix (Fin 6) (Fin 5) ℝ) (c1 : Fin 6 → ℝ)
    (V2 : Matrix (Fin 10) (Fin 6) ℝ) (b2 : Fin 10 → ℝ)
    (W2 : Matrix (Fin 4) (Fin 10) ℝ) : ℝ :=
  splitNorm (admissibleSet V1 b1) (startSet 4) V1 *
    splitNorm (admissibleSet (V2 * R1) (V2.mulVec c1 + b2)) (admissibleSet V1 b1) (V2 * R1) *
      splitNorm (endSet 4) (admissibleSet (V2 * R1) (V2.mulVec c1 + b2)) W2


end Statlib.Imported.ZeroUnivariate


namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def dyadicResetMatrix (delta : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,delta,-delta,0; 0,0,0,0; 0,0,0,0; 0,0,0,1]

noncomputable def dyadicPositiveScan (j : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (dyadicPositiveScan j a x n) (ZeroUnivariate.qplus j n (a n) x)

noncomputable def dyadicLevelCost (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ) (j : ℕ) : ℝ :=
  |delta j| *(∑k∈Finset.range (ZeroUnivariate.Kj j),|a j k|)*(ZeroUnivariate.hj j/2)

noncomputable def dyadicLevelValue (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  delta j*(∑k∈Finset.range (ZeroUnivariate.Kj j),a j k*max (ZeroUnivariate.taujk j k x) 0)

noncomputable def dyadicChainShift (b slope : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ) (J : ℕ) : ℝ :=
  1+|b|+|slope|+∑j∈Finset.range J,dyadicLevelCost a delta j

noncomputable def dyadicChainValue (b slope B : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  b+B+slope*x+∑j∈Finset.range n,dyadicLevelValue a delta j x

noncomputable def dyadicDetailCoeff (f : (Fin 1→ℝ)→ℝ) (j k : ℕ) : ℝ :=
  2*(f ((fun _ : Fin 1 => (((2*k+1:ℕ):ℝ)/((2*2^j:ℕ):ℝ))))-
    (f ((fun _ : Fin 1 => (((k:ℕ):ℝ)/((2^j:ℕ):ℝ))))+f ((fun _ : Fin 1 => (((k+1:ℕ):ℝ)/((2^j:ℕ):ℝ)))))/2)*(2:ℝ)^j
end Statlib.Imported

