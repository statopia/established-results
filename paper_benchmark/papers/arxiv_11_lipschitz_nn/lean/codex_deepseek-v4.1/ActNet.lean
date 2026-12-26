import Chain

set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Layer

lemma boundOn_of_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {g : ℝ}
    (h : Bound A b g) (prevFam : Finset (Finset (Fin n))) : BoundOn A b prevFam g := by
  intro S T hS _
  exact h.2 S T hS

lemma layerFactor_id_le_one (n : ℕ) (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    layerFactor (Layer.id n).W (Layer.id n).b prev hprev ≤ 1 :=
  layerFactor_le_of_boundOn _ _ prev prev hprev subset_rfl
    (boundOn_of_bound (fullBound_to_bound (fullBound_id n) _) prev)

end Layer

/-- A ReLU network whose final affine readout is the identity, i.e. an activation vector. -/
inductive ActNet : ℕ → ℕ → Type
  | id (n : ℕ) : ActNet n n
  | relu {n m p : ℕ} (L : Layer p n) (rest : ActNet p m) : ActNet n m

namespace ActNet

def toNet : {n m : ℕ} → ActNet n m → Net n m
  | _, _, .id n => .affine (Layer.id n)
  | _, _, .relu L rest => .relu L (toNet rest)

def evalVec : {n m : ℕ} → ActNet n m → (Fin n → ℝ) → (Fin m → ℝ)
  | _, _, .id _, x => x
  | _, _, .relu L rest, x => evalVec rest (reluVec (L.apply x))

@[simp] lemma evalVec_id (n : ℕ) (x : Fin n → ℝ) : evalVec (.id n) x = x := rfl

@[simp] lemma evalVec_relu {n m p : ℕ} (L : Layer p n) (rest : ActNet p m)
    (x : Fin n → ℝ) : evalVec (.relu L rest) x = evalVec rest (reluVec (L.apply x)) := rfl

lemma evalVec_toNet {n m : ℕ} (net : ActNet n m) (x : Fin n → ℝ) :
    Net.evalVec (toNet net) x = evalVec net x := by
  induction net with
  | id n => simp [toNet, Net.evalVec, Layer.apply_id, evalVec]
  | relu L rest ih => simp [toNet, Net.evalVec, evalVec, ih]

def depth : {n m : ℕ} → ActNet n m → ℕ
  | _, _, .id _ => 0
  | _, _, .relu _ rest => depth rest + 1

def width : {n m : ℕ} → ActNet n m → ℕ
  | n, _, .id _ => n
  | n, _, .relu _ rest => max n (width rest)

lemma depth_toNet {n m : ℕ} (net : ActNet n m) : (toNet net).depth = depth net := by
  induction net with
  | id n => rfl
  | relu L rest ih => simp [toNet, Net.depth, depth, ih]

lemma width_toNet {n m : ℕ} (net : ActNet n m) : (toNet net).width = width net := by
  induction net with
  | id n => simp [toNet, Net.width, width, Layer.id]
  | relu L rest ih => simp [toNet, Net.width, width, ih]

/-- Append one activation (affine plus ReLU) layer at the end. -/
def append : {n m : ℕ} → ActNet n m → {p : ℕ} → Layer p m → ActNet n p
  | _, _, .id _, p, A => .relu A (.id p)
  | _, _, .relu L rest, _, A => .relu L (append rest A)

/-- Start with a single hidden ReLU layer. -/
def start {n m : ℕ} (A : Layer m n) : ActNet n m := .relu A (.id m)

@[simp] lemma start_eq_append_id (A : Layer m n) : append (.id n) A = start A := rfl

def finish : {n m : ℕ} → ActNet n m → {p : ℕ} → Layer p m → Net n p
  | _, _, .id _, _, Lout => .affine Lout
  | _, _, .relu L rest, _, Lout => .relu L (finish rest Lout)

/-- Append all hidden layers of a second activation network after a first one. -/
def comp : {n m k : ℕ} → ActNet n m → ActNet m k → ActNet n k
  | _, _, _, .id _, b => b
  | _, _, _, .relu L rest, b => .relu L (comp rest b)

@[simp] lemma evalVec_comp : {n m k : ℕ} → (a : ActNet n m) → (b : ActNet m k) →
    (x : Fin n → ℝ) → evalVec (comp a b) x = evalVec b (evalVec a x)
  | _, _, _, .id _, b, x => by simp [comp, evalVec]
  | _, _, _, .relu L rest, b, x => by
      simp only [comp, evalVec_relu]
      rw [evalVec_comp rest b]

lemma depth_comp : {n m k : ℕ} → (a : ActNet n m) → (b : ActNet m k) →
    depth (comp a b) = depth a + depth b
  | _, _, _, .id _, b => by simp [comp, depth]
  | _, _, _, .relu L rest, b => by
      simp only [comp, depth, depth_comp rest b]
      omega

lemma width_comp : {n m k : ℕ} → (a : ActNet n m) → (b : ActNet m k) →
    width (comp a b) ≤ max (width a) (width b)
  | _, _, _, .id _, b => by simp [comp, width]
  | _, _, _, .relu L rest, b => by
      have h := width_comp rest b
      simp only [comp, width]
      omega

lemma evalVec_append {n m p : ℕ} (net : ActNet n m) (A : Layer p m) (x : Fin n → ℝ) :
    evalVec (append net A) x = reluVec (A.apply (evalVec net x)) := by
  induction net with
  | id n => rfl
  | relu L rest ih =>
      simp only [append, evalVec_relu]
      rw [ih]

lemma evalVec_finish {n m p : ℕ} (net : ActNet n m) (Lout : Layer p m) (x : Fin n → ℝ) :
    Net.evalVec (finish net Lout) x = Lout.apply (evalVec net x) := by
  induction net with
  | id n => simp [finish, Net.evalVec]
  | relu L rest ih =>
      simp only [finish, Net.evalVec, evalVec_relu]
      rw [ih]

lemma depth_append {n m p : ℕ} (net : ActNet n m) (A : Layer p m) :
    depth (append net A) = depth net + 1 := by
  induction net with
  | id n => rfl
  | relu L rest ih => simp [append, depth, ih]

lemma depth_finish {n m p : ℕ} (net : ActNet n m) (Lout : Layer p m) :
    (finish net Lout).depth = depth net := by
  induction net with
  | id n => rfl
  | relu L rest ih => simp [finish, Net.depth, depth, ih]

lemma width_append {n m p : ℕ} (net : ActNet n m) (A : Layer p m) :
    width (append net A) = max (width net) p := by
  induction net with
  | id n => simp [append, width]
  | relu L rest ih =>
      simp only [append, width, ih]
      omega

lemma width_finish {n m p : ℕ} (net : ActNet n m) (Lout : Layer p m) :
    (finish net Lout).width = max (width net) p := by
  induction net with
  | id n => simp [finish, Net.width, width]
  | relu L rest ih =>
      simp only [finish, Net.width, width, ih]
      omega

/-- Family of admissible input sets reaching the end (tail) of an activation network. -/
noncomputable def tailPrev : {n m : ℕ} → ActNet n m → Finset (Finset (Fin n)) → Finset (Finset (Fin m))
  | _, _, .id _, prev => prev
  | _, _, .relu L rest, prev => tailPrev rest (admissibleSets L.W L.b)

lemma tailPrev_nonempty : {n m : ℕ} → (net : ActNet n m) →
    (prev : Finset (Finset (Fin n))) → prev.Nonempty → (tailPrev net prev).Nonempty
  | _, _, .id _, prev, h => h
  | _, _, .relu L rest, prev, _ =>
      tailPrev_nonempty rest (admissibleSets L.W L.b) (admissibleSets_nonempty _ _)

lemma tailPrev_append : {n m : ℕ} → (net : ActNet n m) → {p : ℕ} → (A : Layer p m) →
    (prev : Finset (Finset (Fin n))) →
    tailPrev (append net A) prev = admissibleSets A.W A.b
  | _, _, .id _, _, A, _ => rfl
  | _, _, .relu L rest, _, A, prev => tailPrev_append rest A (admissibleSets L.W L.b)

lemma tailPrev_start {n m : ℕ} (A : Layer m n) (prev : Finset (Finset (Fin n))) :
    tailPrev (start A) prev = admissibleSets A.W A.b := rfl

/-- Product of hidden-layer SSNP factors, excluding the final identity readout. -/
noncomputable def hiddenProd : {n m : ℕ} → ActNet n m →
    (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) → ℝ
  | _, _, .id _, _, _ => 1
  | _, _, .relu L rest, prev, hprev =>
      layerFactor L.W L.b prev hprev *
        hiddenProd rest (admissibleSets L.W L.b) (admissibleSets_nonempty _ _)

lemma hiddenProd_nonneg : {n m : ℕ} → (net : ActNet n m) →
    (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    0 ≤ hiddenProd net prev hprev
  | _, _, .id _, _, _ => by simp [hiddenProd]
  | _, _, .relu L rest, prev, hprev => by
      have h1 := Layer.layerFactor_nonneg L.W L.b prev hprev
      have h2 := hiddenProd_nonneg rest (admissibleSets L.W L.b)
        (admissibleSets_nonempty _ _)
      exact mul_nonneg h1 h2

lemma hiddenProd_congr_prev : {n m : ℕ} → (net : ActNet n m) →
    (prev₁ prev₂ : Finset (Finset (Fin n))) →
    (hprev₁ : prev₁.Nonempty) → (hprev₂ : prev₂.Nonempty) → prev₁ = prev₂ →
    hiddenProd net prev₁ hprev₁ = hiddenProd net prev₂ hprev₂
  | _, _, _, _, _, _, _, h => by subst h; rfl

lemma hiddenProd_append : {n m : ℕ} → (net : ActNet n m) → {p : ℕ} → (A : Layer p m) →
    (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    hiddenProd (append net A) prev hprev =
      hiddenProd net prev hprev *
        layerFactor A.W A.b (tailPrev net prev) (tailPrev_nonempty net prev hprev)
  | _, _, .id _, p, A, prev, hprev => by
      simp [append, hiddenProd, tailPrev]
  | _, _, .relu L rest, p, A, prev, hprev => by
      simp only [append, hiddenProd, tailPrev]
      rw [hiddenProd_append rest A (admissibleSets L.W L.b) (admissibleSets_nonempty _ _)]
      ring

lemma ssnppAux_toNet_le_hiddenProd : {n m : ℕ} → (net : ActNet n m) →
    (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    Net.ssnppAux (toNet net) prev hprev ≤ hiddenProd net prev hprev
  | _, _, .id n, prev, hprev => by
      simp only [toNet, hiddenProd, Net.ssnppAux]
      exact Layer.layerFactor_id_le_one n prev hprev
  | _, _, .relu L rest, prev, hprev => by
      simp only [toNet, Net.ssnppAux, hiddenProd]
      have htail := ssnppAux_toNet_le_hiddenProd rest (admissibleSets L.W L.b)
        (admissibleSets_nonempty _ _)
      have h1nonneg := Layer.layerFactor_nonneg L.W L.b prev hprev
      have h2nonneg := hiddenProd_nonneg rest (admissibleSets L.W L.b)
        (admissibleSets_nonempty _ _)
      exact mul_le_mul_of_nonneg_left htail h1nonneg

lemma ssnppAux_finish_eq : {n m : ℕ} → (net : ActNet n m) →
    {p : ℕ} → (Lout : Layer p m) → (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    Net.ssnppAux (finish net Lout) prev hprev =
      hiddenProd net prev hprev *
        layerFactor Lout.W Lout.b (tailPrev net prev) (tailPrev_nonempty net prev hprev)
  | _, _, .id _, _, Lout, prev, hprev => by
      simp [finish, Net.ssnppAux, hiddenProd, tailPrev]
  | _, _, .relu L rest, _, Lout, prev, hprev => by
      simp only [finish, Net.ssnppAux, hiddenProd, tailPrev]
      rw [ssnppAux_finish_eq rest Lout (admissibleSets L.W L.b)
        (admissibleSets_nonempty _ _)]
      ring

end ActNet

end LipschitzNN
