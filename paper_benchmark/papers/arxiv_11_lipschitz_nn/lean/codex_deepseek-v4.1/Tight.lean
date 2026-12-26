import Serial
import GadgetsNorm

set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace ActNet

inductive Bound : {n m : ℕ} → ActNet n m → ℝ → Prop
  | id (n : ℕ) : Bound (.id n) 1
  | relu {n m p : ℕ} (L : Layer p n) (rest : ActNet p m) (g₁ g₂ : ℝ) :
      Layer.Bound L.W L.b g₁ → Bound rest g₂ →
      Bound (.relu L rest) (g₁ * g₂)

/-- Paper-exact admissible-set certificate.  At each layer, the row/column factor is
bounded only for column sets arising as admissible sets of the preceding layer. -/
inductive FineBound : {n m : ℕ} → ActNet n m → Finset (Finset (Fin n)) → ℝ → Prop
  | id (n : ℕ) (prev : Finset (Finset (Fin n))) : FineBound (.id n) prev 1
  | relu {n m p : ℕ} (L : Layer p n) (rest : ActNet p m)
      (prev : Finset (Finset (Fin n))) (g₁ g₂ : ℝ) :
      0 ≤ g₁ → 0 ≤ g₂ →
      Layer.BoundOn L.W L.b prev g₁ →
      FineBound rest (admissibleSets L.W L.b) g₂ →
      FineBound (.relu L rest) prev (g₁ * g₂)

lemma bound_nonneg : {n m : ℕ} → {net : ActNet n m} → {g : ℝ} →
    Bound net g → 0 ≤ g
  | _, _, _, _, .id _ => by norm_num
  | _, _, _, _, .relu _ _ g₁ g₂ h₁ h₂ =>
      mul_nonneg h₁.1 (bound_nonneg h₂)

lemma fineBound_nonneg : {n m : ℕ} → {net : ActNet n m} →
    {prev : Finset (Finset (Fin n))} → {g : ℝ} →
    FineBound net prev g → 0 ≤ g
  | _, _, _, _, _, .id _ _ => by norm_num
  | _, _, _, _, _, .relu _ _ _ _ _ h₁ h₂ hB hR =>
      mul_nonneg h₁ (fineBound_nonneg hR)

lemma hiddenProd_le_fineBound : {n m : ℕ} → (net : ActNet n m) →
    (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    {g : ℝ} → FineBound net prev g → hiddenProd net prev hprev ≤ g
  | _, _, .id _, prev, hprev, g, h => by
      cases h with
      | id _ _ => simp [hiddenProd]
  | _, _, .relu L rest, prev, hprev, g, h => by
      cases h with
      | relu _ _ _ g₁ g₂ hg₁ hg₂ hL hRest =>
          have h1 : layerFactor L.W L.b prev hprev ≤ g₁ :=
            Layer.layerFactor_le_of_boundOn L.W L.b prev prev hprev subset_rfl hL
          have h2 : hiddenProd rest (admissibleSets L.W L.b)
                (admissibleSets_nonempty L.W L.b) ≤ g₂ :=
            hiddenProd_le_fineBound rest (admissibleSets L.W L.b)
              (admissibleSets_nonempty L.W L.b) hRest
          have h2n : 0 ≤ hiddenProd rest (admissibleSets L.W L.b)
                (admissibleSets_nonempty L.W L.b) := hiddenProd_nonneg rest _ _
          exact mul_le_mul h1 h2 h2n hg₁

lemma hiddenProd_le_bound : {n m : ℕ} → (net : ActNet n m) →
    {g : ℝ} → Bound net g → (prev : Finset (Finset (Fin n))) →
    (hprev : prev.Nonempty) → hiddenProd net prev hprev ≤ g
  | _, _, .id _, g, h, prev, hprev => by
      cases h with
      | id _ => simp [hiddenProd]
  | _, _, .relu L rest, g, h, prev, hprev => by
      cases h with
      | relu _ _ g₁ g₂ hL hRest =>
          have h1 : layerFactor L.W L.b prev hprev ≤ g₁ :=
            Layer.layerFactor_le_of_bound hL prev hprev
          have h2 : hiddenProd rest (admissibleSets L.W L.b)
                (admissibleSets_nonempty L.W L.b) ≤ g₂ :=
            hiddenProd_le_bound rest hRest (admissibleSets L.W L.b)
              (admissibleSets_nonempty _ _)
          have h2n : 0 ≤ hiddenProd rest (admissibleSets L.W L.b)
                (admissibleSets_nonempty L.W L.b) := hiddenProd_nonneg rest _ _
          exact mul_le_mul h1 h2 h2n hL.1

lemma ssnppAux_toNet_le_bound : {n m : ℕ} → (net : ActNet n m) →
    {g : ℝ} → Bound net g → (prev : Finset (Finset (Fin n))) →
    (hprev : prev.Nonempty) → Net.ssnppAux (toNet net) prev hprev ≤ g
  | _, _, net, g, h, prev, hprev =>
      (ssnppAux_toNet_le_hiddenProd net prev hprev).trans
        (hiddenProd_le_bound net h prev hprev)

lemma ssnppAux_finish_le_bound : {n m : ℕ} → (net : ActNet n m) →
    {p : ℕ} → (Lout : Layer p m) → {g h : ℝ} → Bound net g →
    Layer.Bound Lout.W Lout.b h → (prev : Finset (Finset (Fin n))) →
    (hprev : prev.Nonempty) →
    Net.ssnppAux (finish net Lout) prev hprev ≤ g * h := by
  intro n m net p Lout g h hg hh prev hprev
  rw [ssnppAux_finish_eq]
  have hp := hiddenProd_le_bound net hg prev hprev
  have hf := Layer.layerFactor_le_of_bound hh
    (tailPrev net prev) (tailPrev_nonempty net prev hprev)
  have hpn : 0 ≤ hiddenProd net prev hprev := hiddenProd_nonneg net prev hprev
  have hfn : 0 ≤ layerFactor Lout.W Lout.b (tailPrev net prev) (tailPrev_nonempty net prev hprev) :=
    Layer.layerFactor_nonneg _ _ _ _
  exact mul_le_mul hp hf hfn (ActNet.bound_nonneg hg)

lemma ssnppAux_toNet_le_fineBound : {n m : ℕ} → (net : ActNet n m) →
    (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    {g : ℝ} → FineBound net prev g → Net.ssnppAux (toNet net) prev hprev ≤ g
  | _, _, net, prev, hprev, g, h =>
      (ssnppAux_toNet_le_hiddenProd net prev hprev).trans
        (hiddenProd_le_fineBound net prev hprev h)

lemma ssnppAux_finish_le_fineBound : {n m : ℕ} → (net : ActNet n m) →
    {p : ℕ} → (Lout : Layer p m) → (prev : Finset (Finset (Fin n))) →
    (hprev : prev.Nonempty) → {g h : ℝ} → FineBound net prev g →
    Layer.BoundOn Lout.W Lout.b (tailPrev net prev) h →
    Net.ssnppAux (finish net Lout) prev hprev ≤ g * h := by
  intro n m net p Lout prev hprev g h hg hh
  rw [ssnppAux_finish_eq]
  have hp := hiddenProd_le_fineBound net prev hprev hg
  have hf := Layer.layerFactor_le_of_boundOn Lout.W Lout.b
    (tailPrev net prev) (tailPrev net prev) (tailPrev_nonempty net prev hprev)
    subset_rfl hh
  have hpn : 0 ≤ hiddenProd net prev hprev := hiddenProd_nonneg net prev hprev
  have hfn : 0 ≤ layerFactor Lout.W Lout.b (tailPrev net prev)
      (tailPrev_nonempty net prev hprev) :=
    Layer.layerFactor_nonneg _ _ _ _
  exact mul_le_mul hp hf hfn (ActNet.fineBound_nonneg hg)

lemma bound_to_fineBound : {n m : ℕ} → (net : ActNet n m) →
    (prev : Finset (Finset (Fin n))) → {g : ℝ} → Bound net g →
    FineBound net prev g
  | _, _, .id _, prev, g, h => by
      cases h with
      | id _ => exact FineBound.id _ prev
  | _, _, .relu L rest, prev, g, h => by
      cases h with
      | relu _ _ g₁ g₂ hL hRest =>
          have hg1 : 0 ≤ g₁ := hL.1
          have hg2 : 0 ≤ g₂ := ActNet.bound_nonneg hRest
          exact FineBound.relu L rest prev g₁ g₂ hg1 hg2
            (Layer.boundOn_of_bound hL prev) (bound_to_fineBound rest _ hRest)

end ActNet

end LipschitzNN
