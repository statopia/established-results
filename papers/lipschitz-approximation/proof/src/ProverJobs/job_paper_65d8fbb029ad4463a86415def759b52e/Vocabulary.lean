import Lean
import Mathlib

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

-- Shared append-only definitions for the root theorem and every Math node.
-- Node Formalize may add def/abbrev/structure/class/inductive declarations here.

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

/-- The active coordinates `x_1, …, x_q` of a point `x`, padded with zeros outside. -/
def actPart {d : ℕ} (q : ℕ) (x : Fin d → ℝ) : Fin q → ℝ :=
  fun i => if h : (i : ℕ) < d then x ⟨(i : ℕ), h⟩ else 0

/-- The passive coordinates `x_{q+1}, …, x_d` of a point `x`, padded with zeros outside. -/
def pasPart {d : ℕ} (q : ℕ) (x : Fin d → ℝ) : Fin (d - q) → ℝ :=
  fun j => if h : q + (j : ℕ) < d then x ⟨q + (j : ℕ), h⟩ else 0

/-- The one-dimensional tent factor `V_{h,k}(x) = max {h/2 - |x - (k + 1/2) h|, 0}`
(the active-coordinate tent of the source's construction). -/
noncomputable def vTent (h : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  max (h / 2 - |x - ((k : ℝ) + 1 / 2) * h|) 0

/-- The point whose active coordinates are `h (k_i + ν_i)` and whose passive
coordinates are `z`. -/
def splitPt {d : ℕ} (q : ℕ) (h : ℝ) (k ν : Fin q → ℕ) (z : Fin (d - q) → ℝ) :
    Fin d → ℝ :=
  fun i => if hi : (i : ℕ) < q then
      h * ((k ⟨(i : ℕ), hi⟩ : ℝ) + (ν ⟨(i : ℕ), hi⟩ : ℝ))
    else z ⟨(i : ℕ) - q, by omega⟩

/-- The coefficient `a_{η,k}(z) = (-1)^{Σ_{i≤q} (α_i + η_i) k_i}
Σ_{ν ∈ {0,1}^q} (-1)^{Σ_{i≤q} η_i ν_i} g(h(k+ν), z)` of the exact expansion of
`T_{K,α} f` in the active coordinates. -/
def coefA {d : ℕ} (q : ℕ) (h : ℝ) (g : (Fin d → ℝ) → ℝ) (α η : Fin q → ℕ)
    (k : Fin q → ℕ) (z : Fin (d - q) → ℝ) : ℝ :=
  (-1 : ℝ) ^ (∑ i : Fin q, (α i + η i) * k i) *
    ∑ ν : Fin q → Fin 2,
      (-1 : ℝ) ^ (∑ i : Fin q, η i * (ν i : ℕ)) *
        g (splitPt q h k (fun i => (ν i : ℕ)) z)

/-- The index type of the interpolation-detail components `λ = (S, ℓ_S, ε)`
of the passive-coordinate decomposition: the detail support `S`, the level
assignment `ℓ_S` and the sign array `ε`. -/
def detailIndex (d : ℕ) : Type := Finset (Fin d) × (Fin d → ℕ) × (Fin d → Fin 2)

end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

/-- The one-dimensional passive tent factor of level `l` on the grid cell `b`:
the source's tent `V_{l,b}` with `K = 2^l` and `h = 2^{-l}`, used to decompose the
passive interpolation `I_J^Z` by interpolation details. -/
noncomputable def vTentLvl (l b : ℕ) (y : ℝ) : ℝ :=
  vTent ((2 : ℝ) ^ (-(l : ℤ))) b y

/-- The sign factor of the detail index `lam = (S, ℓ_S, ε)` in the passive coordinates:
`(-1)` raised to the number of passive coordinates whose detail sign `ε` equals `1`. -/
noncomputable def detSign {d : ℕ} (q : ℕ) (lam : detailIndex d) : ℝ :=
  ∏ j : Fin (d - q),
    (if (((lam.2.2 ⟨q + (j : ℕ), by omega⟩ : Fin 2)) : ℕ) = 0 then (1 : ℝ) else -1)

/-- The passive tensor-tent product of the detail index `lam = (S, ℓ_S, ε)`:
the tensor product over the passive coordinates of the one-dimensional tent factors
`V_{ℓ_j, b_j}` on the detail support `S` (factors outside `S` are `1`), multiplied by
the sign factor of the detail sign array `ε`. -/
noncomputable def detTentProd {d : ℕ} (q : ℕ) (lam : detailIndex d)
    (b : Fin (d - q) → ℕ) (z : Fin (d - q) → ℝ) : ℝ :=
  detSign q lam *
    ∏ j : Fin (d - q),
      if (⟨q + (j : ℕ), by omega⟩ : Fin d) ∈ lam.1 then
        vTentLvl (lam.2.1 ⟨q + (j : ℕ), by omega⟩) (b j) (z j)
      else 1

end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

/-- The `20 × 20` weight matrix of one hidden layer of the three-copy polar-square
construction, with layer parameter `A`: copy `m : Fin 3` owns the branch rows
`3m`, `3m+1` (reading the two branch columns `3m`, `3m+1` with coefficients `-1`
and `+1`) and the accumulator row `3m+2` (reading the branch columns with `2 * A`
and its own column `3m+2` with `1`); rows `9, …, 19` are zero. -/
def M : ℝ → Matrix (Fin 20) (Fin 20) ℝ := fun A => Matrix.of fun i j =>
  match (i : ℕ) with
  | 0 => (if (j : ℕ) = 0 ∨ (j : ℕ) = 1 then (-1 : ℝ) else 0)
  | 1 => (if (j : ℕ) = 0 ∨ (j : ℕ) = 1 then (1 : ℝ) else 0)
  | 2 => (if (j : ℕ) = 0 ∨ (j : ℕ) = 1 then 2 * A else if (j : ℕ) = 2 then 1 else 0)
  | 3 => (if (j : ℕ) = 3 ∨ (j : ℕ) = 4 then (-1 : ℝ) else 0)
  | 4 => (if (j : ℕ) = 3 ∨ (j : ℕ) = 4 then (1 : ℝ) else 0)
  | 5 => (if (j : ℕ) = 3 ∨ (j : ℕ) = 4 then 2 * A else if (j : ℕ) = 5 then 1 else 0)
  | 6 => (if (j : ℕ) = 6 ∨ (j : ℕ) = 7 then (-1 : ℝ) else 0)
  | 7 => (if (j : ℕ) = 6 ∨ (j : ℕ) = 7 then (1 : ℝ) else 0)
  | 8 => (if (j : ℕ) = 6 ∨ (j : ℕ) = 7 then 2 * A else if (j : ℕ) = 8 then 1 else 0)
  | _ => 0

/-- The bias vector of one hidden layer, with layer parameter `A`: copy `m : Fin 3`
has biases `A` on the branch row `3m`, `-A` on the opposite branch row `3m+1`
and `-(2 * A) * (2 * A)` on the accumulator row `3m+2`; indices `9, …, 19` are zero. -/
def bA : ℝ → (Fin 20 → ℝ) := fun A i =>
  match (i : ℕ) with
  | 0 => A | 1 => - A | 2 => - (2 * A) * (2 * A)
  | 3 => A | 4 => - A | 5 => - (2 * A) * (2 * A)
  | 6 => A | 7 => - A | 8 => - (2 * A) * (2 * A)
  | _ => 0

/-- The input (layer-`0`) weight matrix of the three-copy polar-square construction:
copy `0` maps the two inputs to `(x_0 + x_1)/2`, copy `1` to `x_0/2` and copy `2`
to `x_1/2`, each through a pair of opposite branch rows and an accumulator row;
rows `9, …, 19` are zero. -/
noncomputable def M0 : Matrix (Fin 20) (Fin 20) ℝ := Matrix.of fun i j =>
  match (i : ℕ) with
  | 0 => (if (j : ℕ) = 0 ∨ (j : ℕ) = 1 then (1 / 2 : ℝ) else 0)
  | 1 => - (if (j : ℕ) = 0 ∨ (j : ℕ) = 1 then (1 / 2 : ℝ) else 0)
  | 2 => (if (j : ℕ) = 0 ∨ (j : ℕ) = 1 then (1 / 2 : ℝ) else 0)
  | 3 => (if (j : ℕ) = 0 then (1 / 2 : ℝ) else 0)
  | 4 => - (if (j : ℕ) = 0 then (1 / 2 : ℝ) else 0)
  | 5 => (if (j : ℕ) = 0 then (1 / 2 : ℝ) else 0)
  | 6 => (if (j : ℕ) = 1 then (1 / 2 : ℝ) else 0)
  | 7 => - (if (j : ℕ) = 1 then (1 / 2 : ℝ) else 0)
  | 8 => (if (j : ℕ) = 1 then (1 / 2 : ℝ) else 0)
  | _ => 0

/-- The input (layer-`0`) bias vector of the three-copy polar-square construction:
`-1/2` on the branch row `3m`, `1/2` on the opposite branch row `3m+1` and `0` on
the accumulator rows; indices `9, …, 19` are zero. -/
noncomputable def b0 : Fin 20 → ℝ := fun i =>
  match (i : ℕ) with
  | 0 => - (1 / 2 : ℝ) | 1 => (1 / 2 : ℝ) | 2 => 0
  | 3 => - (1 / 2 : ℝ) | 4 => (1 / 2 : ℝ) | 5 => 0
  | 6 => - (1 / 2 : ℝ) | 7 => (1 / 2 : ℝ) | 8 => 0
  | _ => 0

/-- The input index set `I_0 = {{1, …, d}}` of the source, here for `d = 2`: the set
whose only element is the first two coordinates. -/
def startSet : Set (Finset (Fin 20)) := {Finset.univ.filter (fun i : Fin 20 => (i : ℕ) < 2)}

end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

/-- The output (final affine) layer weight matrix of the three-copy polar-square
construction, with layer parameter `δ`: row `0` reads the branch columns `0,1`
with coefficient `2 * δ`, the branch columns `3,4` and `6,7` with coefficient
`- (2 * δ)`, and the accumulator columns `2`, `5`, `8` with coefficients `2`, `-2`,
`-2` respectively; every other entry is zero. -/
def WBm (d : ℝ) : Matrix (Fin 20) (Fin 20) ℝ := Matrix.of fun i j =>
  if (i : ℕ) = 0 then
    (if (j : ℕ) = 0 ∨ (j : ℕ) = 1 then 2 * d
     else if (j : ℕ) = 3 ∨ (j : ℕ) = 4 then - (2 * d)
     else if (j : ℕ) = 6 ∨ (j : ℕ) = 7 then - (2 * d)
     else if (j : ℕ) = 2 then 2
     else if (j : ℕ) = 5 then -2
     else if (j : ℕ) = 8 then -2
     else 0)
  else 0

end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

/-- The two passive endpoint ("level-`0`") hats `ρ_ε`, `ε : Fin 2`, of the hierarchical
piecewise-linear detail-hat basis used for the passive coordinates, in the ReLU
vocabulary of the source: `ρ_0(y) = max (1 - y) 0 - max (-y) 0` and
`ρ_1(y) = max y 0 - max (y - 1) 0`. Both take values in `[0,1]`, satisfy
`ρ_0 + ρ_1 = 1` on all of `ℝ`, and equal the linear endpoint functions `1 - y`
resp. `y` on the unit interval `[0,1]`. -/
def rhoEnd (e : Fin 2) (y : ℝ) : ℝ :=
  if (e : ℕ) = 0 then max (1 - y) 0 - max (-y) 0 else max y 0 - max (y - 1) 0

/-- The index type of a passive detail-hat expansion of a function of the passive
coordinates `z : Fin m → ℝ`: the passive-coordinate set `B` carrying the detail hats,
the level assignment `ℓ`, the hat indices `b`, and the endpoint choices `ε`.
`ℓ`, `b` and `ε` are stored as total functions (an implementation convenience):
only the values `ℓ j`, `b j` for `j ∈ B` and `ε j` for `j ∉ B` are used by the
expansion sum. -/
abbrev hatIndex (m : ℕ) : Type :=
  Finset (Fin m) × (Fin m → ℕ) × (Fin m → ℕ) × (Fin m → Fin 2)

end Statlib.Imported

namespace Statlib.Imported.IntermediateMixed
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.IntermediateMixed then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.IntermediateMixed))
/-- The centered second-difference operator along the coordinate `k`,
`Δ_{k,h_k} g x = g x - (1/2) g (x - (h k / 2) e_k) - (1/2) g (x + (h k / 2) e_k)`,
where `e_k = Pi.single k 1`. -/
noncomputable def holderDelta {d : ℕ} (h : Fin d → ℝ) (k : Fin d)
    (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  fun x => g x - (1 / 2) * g (x - (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))
    - (1 / 2) * g (x + (h k / 2) • (Pi.single k (1 : ℝ) : Fin d → ℝ))

/-- The iterated product `∏_{j ∈ l} Δ_{j,h_j}` of centered second-difference operators,
with the empty list acting as the identity. -/
noncomputable def iterHolderDelta {d : ℕ} (h : Fin d → ℝ) (l : List (Fin d))
    (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  l.foldr (fun k u => holderDelta h k u) g

/-- The classical (two-sided, ambient) partial derivative of `g` along the coordinate `j`:
`∂_j g x = (fderiv ℝ g x) e_j`, with `e_j = Pi.single j 1`. -/
noncomputable def partialDeriv {d : ℕ} (g : (Fin d → ℝ) → ℝ) (j : Fin d) :
    (Fin d → ℝ) → ℝ :=
  fun x => fderiv ℝ g x (Pi.single j (1 : ℝ))

/-- The classical (two-sided, ambient) mixed partial derivative `∂^m g` attached to the
multi-index `m : ℕ₀^d`, obtained by folding `partialDeriv` along the coordinate list of `m`
(the coordinates in increasing order, each repeated according to its multiplicity). -/
noncomputable def mixedPartial {d : ℕ} (g : (Fin d → ℝ) → ℝ) (m : Fin d → ℕ) :
    (Fin d → ℝ) → ℝ :=
  ((List.finRange d).flatMap (fun k => List.replicate (m k) k)).foldr
    (fun j u => partialDeriv u j) g

/-- `u = ⌈s⌉ - 1`, the order of the highest derivatives appearing in the Hölder class. -/
noncomputable def smoothOrder (s : ℝ) : ℕ := (Int.ceil s).toNat - 1

/-- The unit cube `[0,1]^d`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) 1

/-- The Euclidean norm `‖v‖₂ = √(∑_i v_i²)` on `ℝ^d`. -/
noncomputable def l2Norm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, v i ^ 2)

/-- The list of coordinate directions attached to a multi-index `m : ℕ₀^d`. -/
def multiIndexList {d : ℕ} (m : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap (fun k => List.replicate (m k) k)

/-- The mixed partial derivative `∂^w f` associated with the multi-index `w`, taken **within** the
cube `[0,1]^d` (so only cube-internal increments of `f` are used). -/
noncomputable def mixedPartialWithin (d : ℕ) (w : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d) x
    (fun i => Pi.single ((multiIndexList w).get i) (1 : ℝ))

/-- The Hölder class `H^s([0,1]^d, B)`, with all derivatives taken within the cube: `f` is
`u = ⌈s⌉-1` times continuously differentiable on `[0,1]^d`, the derivatives of order at most `u`
are bounded by `B` in sup norm over the cube, and the derivatives of order exactly `u` are
`α = s - u ∈ (0,1]`-Hölder with constant `B` (measured in the Euclidean norm). -/
def MemHolderWithin (d : ℕ) (s B : ℝ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) f (unitCube d) ∧
    (∀ w : Fin d → ℕ, (∑ k : Fin d, w k) ≤ smoothOrder s →
      ∀ x ∈ unitCube d, |mixedPartialWithin d w f x| ≤ B) ∧
    (∀ w : Fin d → ℕ, (∑ k : Fin d, w k) = smoothOrder s →
      ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, x ≠ y →
        |mixedPartialWithin d w f x - mixedPartialWithin d w f y| ≤
          B * Real.rpow (l2Norm (x - y)) (s - (smoothOrder s : ℝ)))

/-- The difference weights, indexed so as to pair with `holderEps`:
index `0` (offset `-1`) has weight `-1/2`, index `1` (offset `0`) has weight `1`,
index `2` (offset `1`) has weight `-1/2`. -/
noncomputable def holderOmega : Fin 3 → ℝ := ![-(1 / 2), 1, -(1 / 2)]

/-- The node offsets `ε_- = -1`, `ε_0 = 0`, `ε_+ = 1`. -/
def holderEps : Fin 3 → ℝ := ![-1, 0, 1]

/-- The product weights `ω_ν = ∏_k ω_{ν_k}`. -/
noncomputable def holderWprod {d : ℕ} (ν : Fin d → Fin 3) : ℝ :=
  ∏ k : Fin d, holderOmega (ν k)

/-- The shifted node `x^0_{h,ν} = x^0 + ∑_k ε_{ν_k} h_k e_k / 2`, coordinatewise. -/
noncomputable def holderXshift {d : ℕ} (h x0 : Fin d → ℝ) (ν : Fin d → Fin 3) : Fin d → ℝ :=
  fun k => x0 k + holderEps (ν k) * h k / 2

/-- The mixed centered difference `D_h f(x^0) = ∑_ν ω_ν f(x^0_{h,ν})` (unnormalized). -/
noncomputable def mixedCenteredDiff {d : ℕ} (f : (Fin d → ℝ) → ℝ) (h x0 : Fin d → ℝ) : ℝ :=
  ∑ ν : Fin d → Fin 3, holderWprod ν * f (holderXshift h x0 ν)


end Statlib.Imported.IntermediateMixed

namespace Statlib.Imported.IntermediateSource
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.IntermediateSource then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.IntermediateSource))
noncomputable def sourceIterDirDeriv {d : ℕ} : List (Fin d) → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)
  | [],f=>f
  | j::l,f=>sourceIterDirDeriv l (fun x=>fderivWithin ℝ f (Set.Icc (0 : Fin d → ℝ) 1) x (fun i=>if i=j then 1 else 0))
noncomputable def sourcePartial {d : ℕ} (f : (Fin d → ℝ) → ℝ) (α : Fin d → ℕ) : (Fin d → ℝ) → ℝ :=
  sourceIterDirDeriv ((List.ofFn (fun j : Fin d=>j)).flatMap (fun j=>List.replicate (α j) j)) f
end Statlib.Imported.IntermediateSource
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def hierarchicalCoefficient (f : ℝ→ℝ) (l p : ℕ) : ℝ :=
  (2:ℝ)^(l+1)*(f ((p:ℝ)*((2:ℝ)^l)⁻¹+((2:ℝ)^l)⁻¹/2) -
    (f ((p:ℝ)*((2:ℝ)^l)⁻¹)+f (((p:ℝ)+1)*((2:ℝ)^l)⁻¹))/2)
end Statlib.Imported

namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
noncomputable def centeredWeight (b : Fin 3) : ℝ := if (b:ℕ)=0 then 1 else -1/2
end LipschitzIntermediateRepair

namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
noncomputable def centeredOffset (b : Fin 3) : ℝ := if (b:ℕ)=0 then 1/2 else if (b:ℕ)=1 then 0 else 1
end LipschitzIntermediateRepair

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
abbrev hierarchicalIndex (J : ℕ) := Fin 2 ⊕ (Σl:Fin J,Fin (2^(l:ℕ)))
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def centeredNumerator (v : Fin 3) : ℕ := if (v:ℕ)=0 then 1 else if (v:ℕ)=1 then 0 else 2
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def hierarchicalNodeNat (J : ℕ) (u : hierarchicalIndex J) (v : Fin 3) : ℕ :=
  match u with
  | Sum.inl e => (e:ℕ)*2^J
  | Sum.inr lp => (2*(lp.2:ℕ)+centeredNumerator v)*2^(J-((lp.1:ℕ)+1))
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def hierarchicalNode (J : ℕ) (u : hierarchicalIndex J) (v : Fin 3) : Fin (2^J+1) :=
  ⟨hierarchicalNodeNat J u v,by
    apply Nat.lt_succ_of_le
    cases u with
        | inl e =>
          have he : (e:ℕ)≤1 := by omega
          simpa [hierarchicalNodeNat] using Nat.mul_le_mul_right (2^J) he
        | inr lp =>
          have hv : centeredNumerator v≤2 := by fin_cases v <;> norm_num [centeredNumerator]
          have hl : (lp.1:ℕ)+1≤J := by have := lp.1.isLt;omega
          have hp : (lp.2:ℕ)<2^(lp.1:ℕ) := lp.2.isLt
          have hn : 2*(lp.2:ℕ)+centeredNumerator v≤2^((lp.1:ℕ)+1) := by rw [pow_succ];omega
          calc _ ≤ 2^((lp.1:ℕ)+1)*2^(J-((lp.1:ℕ)+1)) := Nat.mul_le_mul_right _ hn
            _ = 2^J := by rw [←pow_add,Nat.add_sub_of_le hl]⟩
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def hierarchicalWeight (J : ℕ) (u : hierarchicalIndex J) (v : Fin 3) : ℝ :=
  match u with
  | Sum.inl _ => if (v:ℕ)=0 then 1 else 0
  | Sum.inr _ => LipschitzIntermediateRepair.centeredWeight v
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def hierarchicalBasis (J : ℕ) (u : hierarchicalIndex J) (y : ℝ) : ℝ :=
  match u with
  | Sum.inl e => rhoEnd e y
  | Sum.inr lp => (2:ℝ)^((lp.1:ℕ)+1)*vTentLvl (lp.1:ℕ) (lp.2:ℕ) y
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
abbrev passiveLambda (m J : ℕ) := Fin m→(Fin 2 ⊕ Fin J)
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
def hierarchicalMode (J : ℕ) (u : hierarchicalIndex J) : Fin 2 ⊕ Fin J :=
  match u with
  | Sum.inl e=>Sum.inl e
  | Sum.inr lp=>Sum.inr lp.1
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def passiveTensorCoefficient (m J : ℕ) (a : (Fin m→ℝ)→ℝ)
    (u : Fin m→hierarchicalIndex J) : ℝ :=
  Finset.sum Finset.univ (fun v : Fin m→Fin 3 =>
    (Finset.prod Finset.univ (fun j=>hierarchicalWeight J (u j) (v j)))*
      a (fun j=>((hierarchicalNode J (u j) (v j):ℕ):ℝ)/((2:ℝ)^J)))
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def passiveLambdaComponent (m J : ℕ) (a : (Fin m→ℝ)→ℝ)
    (lam : passiveLambda m J) (z : Fin m→ℝ) : ℝ :=
  Finset.sum ((Finset.univ:Finset (Fin m→hierarchicalIndex J)).filter
    (fun u=>(fun j=>hierarchicalMode J (u j))=lam)) (fun u=>
    passiveTensorCoefficient m J a u*(Finset.prod Finset.univ (fun j=>hierarchicalBasis J (u j) (z j))))
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
abbrev hierarchicalCell (J : ℕ) (t : Fin 2 ⊕ Fin J) : Type :=
  Fin (match t with
    | Sum.inl _=>1
    | Sum.inr l=>2^(l:ℕ))
end Statlib.Imported



namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
def hierarchicalAssemble (J : ℕ) (t : Fin 2 ⊕ Fin J) (b : hierarchicalCell J t) : hierarchicalIndex J :=
  match t with
  | Sum.inl e=>Sum.inl e
  | Sum.inr l=>Sum.inr ⟨l,b⟩
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
abbrev passiveCells (m J : ℕ) (lam : passiveLambda m J) := (j:Fin m)→hierarchicalCell J (lam j)
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
def passiveAssemble (m J : ℕ) (lam : passiveLambda m J) (b : passiveCells m J lam) : Fin m→hierarchicalIndex J :=
  fun j=>hierarchicalAssemble J (lam j) (b j)
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def passiveCellCount (J : ℕ) (t : Fin 2 ⊕ Fin J) : ℕ :=
  match t with
  | Sum.inl _=>1
  | Sum.inr l=>2^(l:ℕ)
end Statlib.Imported


namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def intermediateTensorCoefficient (d q J : ℕ) (hqd : q≤d) (alpha : Fin d→ℕ)
    (f : (Fin d→ℝ)→ℝ) (eta : Fin q→ℕ) (lam : passiveLambda (d-q) J)
    (k : Fin q→Fin (2^J)) (b : passiveCells (d-q) J lam) : ℝ :=
  passiveTensorCoefficient (d-q) J
    (fun z=>coefA q (((2:ℝ)^J)⁻¹) (fun w:Fin d→ℝ=>IntermediateSource.sourcePartial f alpha w/((Finset.prod Finset.univ (fun i : Fin d=>Nat.factorial (alpha i))):ℝ))
      (fun i:Fin q=>alpha ⟨(i:ℕ),lt_of_lt_of_le i.isLt hqd⟩) eta (fun i=>(k i:ℕ)) z)
    (passiveAssemble (d-q) J lam b)
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def hierarchicalEndpointBasis (J : ℕ) (t : Fin 2 ⊕ Fin J) (y : ℝ) : ℝ :=
  match t with | Sum.inl e=>rhoEnd e y | Sum.inr _=>1
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def hierarchicalDetailBasis (J : ℕ) (t : Fin 2 ⊕ Fin J)
    (b : hierarchicalCell J t) (y : ℝ) : ℝ :=
  match t with
  | Sum.inl _=>1
  | Sum.inr l=>(2:ℝ)^((l:ℕ)+1)*vTentLvl (l:ℕ) (b:ℕ) y
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def passiveEndpointProduct (m J : ℕ) (lam : passiveLambda m J) (z : Fin m→ℝ) : ℝ :=
  Finset.prod Finset.univ (fun j=>hierarchicalEndpointBasis J (lam j) (z j))
end Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def passiveDetailProduct (m J : ℕ) (lam : passiveLambda m J)
    (b : passiveCells m J lam) (z : Fin m→ℝ) : ℝ :=
  Finset.prod Finset.univ (fun j=>hierarchicalDetailBasis J (lam j) (b j) (z j))
end Statlib.Imported

namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
noncomputable def extendCentered {I : Type*} [DecidableEq I] (S : Finset I) (nu : S→Fin 3) : I→Fin 3 :=
  fun j=>if hj:j∈S then nu ⟨j,hj⟩ else 0
end LipschitzIntermediateRepair

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable def passiveDetailSet (m J : ℕ) (lam : passiveLambda m J) : Finset (Fin m) :=
  Finset.univ.filter (fun j=>(lam j).isRight)
end Statlib.Imported


namespace Statlib.Imported.OneDimIntermediateManual
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.OneDimIntermediateManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.OneDimIntermediateManual))
def relu (t : ℝ) : ℝ := max t 0

def reluVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun i => relu (v i)

def affineMap {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    Fin m → ℝ :=
  W.mulVec x + b

noncomputable def admissibleSet {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Finset (Finset (Fin m)) := by
  classical
  exact (Finset.univ : Finset (Fin m)).powerset.filter
    (fun I => ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → (W i, b i) ≠ -(W i', b i'))

def startSet (n : ℕ) : Finset (Finset (Fin n)) := {Finset.univ}

def endSet (n : ℕ) : Finset (Finset (Fin n)) := {Finset.univ}

/-! ## Split spectral norms -/

noncomputable def matOpNorm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) A)‖

noncomputable def splitNorm {m n : ℕ} (Is : Finset (Finset (Fin m)))
    (Js : Finset (Finset (Fin n))) (W : Matrix (Fin m) (Fin n) ℝ) : ℝ := by
  exact ((Is.product Js).image (fun p =>
    matOpNorm (W.submatrix (fun (i : {i // i ∈ p.1}) => (i : Fin m))
      (fun (j : {j // j ∈ p.2}) => (j : Fin n))))).max.getD 0

def Kj (j : ℕ) : ℕ := 2 ^ j

noncomputable def hj (j : ℕ) : ℝ := ((Kj j : ℝ))⁻¹

noncomputable def mjk (j k : ℕ) : ℝ := ((k : ℝ) + 1 / 2) * hj j

noncomputable def taujk (j k : ℕ) (x : ℝ) : ℝ := hj j / 2 - |x - mjk j k|

def coeffPlus (a : ℝ) : ℝ := relu a

def coeffMinus (a : ℝ) : ℝ := relu (-a)

noncomputable def qplus (j k : ℕ) (a x : ℝ) : ℝ := coeffPlus a * taujk j k x

noncomputable def qminus (j k : ℕ) (a x : ℝ) : ℝ := coeffMinus a * taujk j k x

/-! ## The two-hidden-layer block -/

def vec4 (Ibar P N x : ℝ) : Fin 4 → ℝ := ![Ibar, P, N, x]

def blockMap (V1 : Matrix (Fin 5) (Fin 4) ℝ) (b1 : Fin 5 → ℝ)
    (R1 : Matrix (Fin 6) (Fin 5) ℝ) (c1 : Fin 6 → ℝ)
    (V2 : Matrix (Fin 10) (Fin 6) ℝ) (b2 : Fin 10 → ℝ)
    (W2 : Matrix (Fin 4) (Fin 10) ℝ) (b3 : Fin 4 → ℝ)
    (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  W2.mulVec (reluVec (V2.mulVec (R1.mulVec (reluVec (V1.mulVec z + b1)) + c1) + b2)) + b3

noncomputable def blockRho (V1 : Matrix (Fin 5) (Fin 4) ℝ) (b1 : Fin 5 → ℝ)
    (R1 : Matrix (Fin 6) (Fin 5) ℝ) (c1 : Fin 6 → ℝ)
    (V2 : Matrix (Fin 10) (Fin 6) ℝ) (b2 : Fin 10 → ℝ)
    (W2 : Matrix (Fin 4) (Fin 10) ℝ) : ℝ :=
  splitNorm (admissibleSet V1 b1) (startSet 4) V1 *
    splitNorm (admissibleSet (V2 * R1) (V2.mulVec c1 + b2)) (admissibleSet V1 b1) (V2 * R1) *
      splitNorm (endSet 4) (admissibleSet (V2 * R1) (V2.mulVec c1 + b2)) W2

noncomputable def dyadicPositiveScan (j : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (dyadicPositiveScan j a x n) (qplus j n (a n) x)
end Statlib.Imported.OneDimIntermediateManual

