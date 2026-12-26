import Chain
import Balance

set_option maxHeartbeats 1000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Layer

/-- The layer factor itself is a valid bound-on certificate for the preceding family. -/
lemma boundOn_layerFactor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) :
    BoundOn A b prev (layerFactor A b prev hprev) := by
  classical
  intro S T hS hT
  unfold layerFactor
  have hmem : submatrixNorm A S T ∈
      ((admissibleSets A b).product prev).image (fun ST => submatrixNorm A ST.1 ST.2) := by
    refine Finset.mem_image.mpr ⟨(S, T), ?_, rfl⟩
    refine Finset.mem_product.mpr ⟨?_, hT⟩
    simp only [admissibleSets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hS
  let vals := ((admissibleSets A b).product prev).image (fun ST => submatrixNorm A ST.1 ST.2)
  have hne : vals.Nonempty := ⟨submatrixNorm A S T, hmem⟩
  exact Finset.le_sup' (s := vals) _root_.id hmem

lemma boundOn_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) {g : ℝ}
    (h : BoundOn A b prev g) : 0 ≤ g := by
  obtain ⟨T, hT⟩ := hprev
  have hadm : Admissible A b ∅ := empty_admissible A b
  have hle := h ∅ T hadm hT
  have h0 : submatrixNorm A ∅ T = 0 := by
    unfold submatrixNorm
    have hz : (A.submatrix (fun i : {i // i ∈ (∅ : Finset (Fin m))} => i.1)
        (fun j : {j // j ∈ T} => j.1)) = 0 := by
      ext i
      exact False.elim ((Finset.notMem_empty i.1) i.2)
    rw [hz]
    simp
  linarith

lemma boundOn_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {prev₁ prev₂ : Finset (Finset (Fin n))} (hsub : prev₂ ⊆ prev₁) {g : ℝ}
    (h : BoundOn A b prev₁ g) : BoundOn A b prev₂ g :=
  fun S T hS hT => h S T hS (hsub hT)

end Layer

namespace Net

/-- Fine-grained admissible-set certificate for a finished network. -/
inductive FineBound : {n m : ℕ} → Net n m → Finset (Finset (Fin n)) → ℝ → Prop
  | affine {n m : ℕ} (L : Layer m n) (prev : Finset (Finset (Fin n))) (g : ℝ) :
      Layer.BoundOn L.W L.b prev g → FineBound (.affine L) prev g
  | relu {n m k : ℕ} (L : Layer m n) (rest : Net m k)
      (prev : Finset (Finset (Fin n))) (g₁ g₂ : ℝ) :
      Layer.BoundOn L.W L.b prev g₁ →
      FineBound rest (admissibleSets L.W L.b) g₂ →
      FineBound (.relu L rest) prev (g₁ * g₂)

lemma fineBound_nonneg {n m : ℕ} {net : Net n m}
    {prev : Finset (Finset (Fin n))} {g : ℝ} (h : FineBound net prev g)
    (hprev : prev.Nonempty) : 0 ≤ g := by
  induction h with
  | affine L prev g hL =>
      exact Layer.boundOn_nonneg L.W L.b prev hprev hL
  | relu L rest prev g₁ g₂ hL hRest ih =>
      have h1 := Layer.boundOn_nonneg L.W L.b prev hprev hL
      have h2 := ih (admissibleSets_nonempty L.W L.b)
      exact mul_nonneg h1 h2

lemma fineBound_mono {n m : ℕ} {net : Net n m}
    {prev₁ prev₂ : Finset (Finset (Fin n))} (hsub : prev₂ ⊆ prev₁) {g : ℝ}
    (h : FineBound net prev₁ g) : FineBound net prev₂ g := by
  induction h with
  | affine L prev g hL =>
      exact FineBound.affine L prev₂ g (Layer.boundOn_mono L.W L.b hsub hL)
  | relu L rest prev g₁ g₂ hL hRest ih =>
      exact FineBound.relu L rest prev₂ g₁ g₂ (Layer.boundOn_mono L.W L.b hsub hL) (ih subset_rfl)

lemma ssnppAux_le_of_fineBound {n m : ℕ} {net : Net n m}
    {prev : Finset (Finset (Fin n))} {g : ℝ} (h : FineBound net prev g) :
    ∀ hprev : prev.Nonempty, ssnppAux net prev hprev ≤ g := by
  induction h with
  | affine L prev g hL =>
      intro hprev
      exact Layer.layerFactor_le_of_boundOn L.W L.b prev prev hprev subset_rfl hL
  | relu L rest prev g₁ g₂ hL hRest ih =>
      intro hprev
      have h1 : layerFactor L.W L.b prev hprev ≤ g₁ :=
        Layer.layerFactor_le_of_boundOn L.W L.b prev prev hprev subset_rfl hL
      have h2 : ssnppAux rest (admissibleSets L.W L.b)
          (admissibleSets_nonempty L.W L.b) ≤ g₂ :=
        ih (admissibleSets_nonempty L.W L.b)
      have h2n : 0 ≤ ssnppAux rest (admissibleSets L.W L.b)
          (admissibleSets_nonempty L.W L.b) :=
        ssnppAux_nonneg rest _ _
      have h1n : 0 ≤ g₁ := Layer.boundOn_nonneg L.W L.b prev hprev hL
      calc
        ssnppAux (.relu L rest) prev hprev =
            layerFactor L.W L.b prev hprev *
              ssnppAux rest (admissibleSets L.W L.b)
                (admissibleSets_nonempty L.W L.b) := rfl
        _ ≤ g₁ * g₂ := mul_le_mul h1 h2 h2n h1n

/-- Tail certificate of a balanced network: all hidden layers after the first have
factor at most one, and the final affine layer has factor at most `last`. -/
inductive BalancedTail : {n m : ℕ} → Net n m → Finset (Finset (Fin n)) → ℝ → Prop
  | affine {n m : ℕ} (L : Layer m n) (prev : Finset (Finset (Fin n))) (last : ℝ) :
      Layer.BoundOn L.W L.b prev last → BalancedTail (.affine L) prev last
  | relu {n m k : ℕ} (L : Layer m n) (rest : Net m k)
      (prev : Finset (Finset (Fin n))) (last : ℝ) :
      Layer.BoundOn L.W L.b prev 1 →
      BalancedTail rest (admissibleSets L.W L.b) last →
      BalancedTail (.relu L rest) prev last

lemma balancedTail_fineBound {n m : ℕ} {net : Net n m}
    {prev : Finset (Finset (Fin n))} {last : ℝ}
    (h : BalancedTail net prev last) : 0 ≤ last → FineBound net prev last := by
  induction h with
  | affine L prev last hL => intro _; exact FineBound.affine L prev last hL
  | relu L rest prev last hL hR ih =>
      intro hlast
      have hEq : (1 : ℝ) * last = last := one_mul last
      rw [← hEq]
      exact FineBound.relu L rest prev 1 last hL (ih hlast)

/-- Balanced certificate for a network with at least one hidden layer:
first layer factor `first`, intermediate hidden factors `1`, final factor `last`. -/
inductive Balanced : {n m : ℕ} → Net n m → Finset (Finset (Fin n)) → ℝ → ℝ → Prop
  | relu {n m k : ℕ} (L : Layer m n) (rest : Net m k)
      (prev : Finset (Finset (Fin n))) (first last : ℝ) :
      Layer.BoundOn L.W L.b prev first →
      BalancedTail rest (admissibleSets L.W L.b) last →
      Balanced (.relu L rest) prev first last

lemma balanced_fineBound {n m : ℕ} {net : Net n m}
    {prev : Finset (Finset (Fin n))} {first last : ℝ}
    (h : Balanced net prev first last) (hlast : 0 ≤ last) :
    FineBound net prev (first * last) := by
  cases h with
  | relu L rest prev first last hL hR =>
      exact FineBound.relu L rest prev first last hL (balancedTail_fineBound hR hlast)

end Net

namespace Net

lemma balanceAux_balancedTail {n m : ℕ} (net : Net n m) :
    ∀ (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) (last sPrev : ℝ),
    0 < last → 0 < sPrev → 0 < ssnppAux net prev hprev →
    BalancedTail (balanceAux net prev hprev 1 last sPrev) prev last := by
  induction net with
  | affine L =>
      intro prev hprev last sPrev hlast hs hpos
      have hfpos : 0 < layerFactor L.W L.b prev hprev := by
        simpa [ssnppAux] using hpos
      set c := last / layerFactor L.W L.b prev hprev with hcdef
      have hc : 0 < c := div_pos hlast hfpos
      have hso : 0 < sPrev * c := mul_pos hs hc
      have hfac : layerFactor (L.rescale c (sPrev * c)).W (L.rescale c (sPrev * c)).b prev hprev
          = last := by
        simp only [Layer.rescale_W, Layer.rescale_b]
        rw [Layer.layerFactor_rescale c (sPrev * c) hc hso]
        simp only [hcdef]
        field_simp [ne_of_gt hfpos]
      have hb : Layer.BoundOn (L.rescale c (sPrev * c)).W
          (L.rescale c (sPrev * c)).b prev last := by
        have hb0 := Layer.boundOn_layerFactor (L.rescale c (sPrev * c)).W
          (L.rescale c (sPrev * c)).b prev hprev
        rwa [hfac] at hb0
      simpa [balanceAux] using BalancedTail.affine (L.rescale c (sPrev * c)) prev last hb
  | relu L rest ih =>
      intro prev hprev last sPrev hlast hs hpos
      have hfacpos : 0 < layerFactor L.W L.b prev hprev :=
        layerFactor_pos_of_ssnppAux_pos (.relu L rest) prev hprev hpos
      have hrestpos : 0 < ssnppAux rest (admissibleSets L.W L.b)
          (admissibleSets_nonempty L.W L.b) :=
        tail_ssnppAux_pos_of_relu_pos L rest prev hprev hpos
      set c := (1 : ℝ) / layerFactor L.W L.b prev hprev with hcdef
      have hc : 0 < c := div_pos (by norm_num) hfacpos
      have hsn : 0 < sPrev * c := mul_pos hs hc
      have hfac : layerFactor (L.rescale c (sPrev * c)).W (L.rescale c (sPrev * c)).b prev hprev
          = 1 := by
        simp only [Layer.rescale_W, Layer.rescale_b]
        rw [Layer.layerFactor_rescale c (sPrev * c) hc hsn]
        simp only [hcdef]
        field_simp [ne_of_gt hfacpos]
      have hb : Layer.BoundOn (L.rescale c (sPrev * c)).W
          (L.rescale c (sPrev * c)).b prev 1 := by
        have hb0 := Layer.boundOn_layerFactor (L.rescale c (sPrev * c)).W
          (L.rescale c (sPrev * c)).b prev hprev
        rwa [hfac] at hb0
      have hset : admissibleSets (L.rescale c (sPrev * c)).W
          (L.rescale c (sPrev * c)).b = admissibleSets L.W L.b := by
        simp only [Layer.rescale_W, Layer.rescale_b]
        exact Layer.admissibleSets_rescale c (sPrev * c) hc hsn L.W L.b
      have htail : BalancedTail (balanceAux rest (admissibleSets L.W L.b)
          (admissibleSets_nonempty L.W L.b) 1 last (sPrev * c))
          (admissibleSets (L.rescale c (sPrev * c)).W
            (L.rescale c (sPrev * c)).b) last := by
        rw [hset]
        exact ih (admissibleSets L.W L.b) (admissibleSets_nonempty _ _) last (sPrev * c)
          hlast hsn hrestpos
      simpa [balanceAux, hcdef] using
        BalancedTail.relu (L.rescale c (sPrev * c))
          (balanceAux rest (admissibleSets L.W L.b) (admissibleSets_nonempty L.W L.b) 1 last
            (sPrev * c)) prev last hb htail

lemma balanceAux_relu_balanced {n m k : ℕ} (L : Layer m n) (rest : Net m k)
    (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) (first last sPrev : ℝ)
    (hfirst : 0 < first) (hlast : 0 < last) (hs : 0 < sPrev)
    (hpos : 0 < ssnppAux (.relu L rest) prev hprev) :
    Balanced (balanceAux (.relu L rest) prev hprev first last sPrev) prev first last := by
  have hfacpos : 0 < layerFactor L.W L.b prev hprev :=
    layerFactor_pos_of_ssnppAux_pos (.relu L rest) prev hprev hpos
  have hrestpos : 0 < ssnppAux rest (admissibleSets L.W L.b)
      (admissibleSets_nonempty L.W L.b) :=
    tail_ssnppAux_pos_of_relu_pos L rest prev hprev hpos
  set c := first / layerFactor L.W L.b prev hprev with hcdef
  have hc : 0 < c := div_pos hfirst hfacpos
  have hsn : 0 < sPrev * c := mul_pos hs hc
  have hfac : layerFactor (L.rescale c (sPrev * c)).W (L.rescale c (sPrev * c)).b prev hprev
      = first := by
    simp only [Layer.rescale_W, Layer.rescale_b]
    rw [Layer.layerFactor_rescale c (sPrev * c) hc hsn]
    simp only [hcdef]
    field_simp [ne_of_gt hfacpos]
  have hb : Layer.BoundOn (L.rescale c (sPrev * c)).W
      (L.rescale c (sPrev * c)).b prev first := by
    have hb0 := Layer.boundOn_layerFactor (L.rescale c (sPrev * c)).W
      (L.rescale c (sPrev * c)).b prev hprev
    rwa [hfac] at hb0
  have hset : admissibleSets (L.rescale c (sPrev * c)).W
      (L.rescale c (sPrev * c)).b = admissibleSets L.W L.b := by
    simp only [Layer.rescale_W, Layer.rescale_b]
    exact Layer.admissibleSets_rescale c (sPrev * c) hc hsn L.W L.b
  have htail : BalancedTail (balanceAux rest (admissibleSets L.W L.b)
      (admissibleSets_nonempty L.W L.b) 1 last (sPrev * c))
      (admissibleSets (L.rescale c (sPrev * c)).W
        (L.rescale c (sPrev * c)).b) last := by
    rw [hset]
    exact balanceAux_balancedTail rest (admissibleSets L.W L.b)
      (admissibleSets_nonempty _ _) last (sPrev * c) hlast hsn hrestpos
  simpa [balanceAux] using
    Balanced.relu (L.rescale c (sPrev * c))
      (balanceAux rest (admissibleSets L.W L.b) (admissibleSets_nonempty L.W L.b) 1 last
        (sPrev * c)) prev first last hb htail

lemma balance_relu_balanced {d m : ℕ} (L : Layer m d) (rest : Net m 1) (first : ℝ)
    (hfirst : 0 < first) (hpos : 0 < ssnpp (.relu L rest)) :
    Balanced (balance (.relu L rest) first) {Finset.univ} first
      (ssnpp (.relu L rest) / first) := by
  have hlast : 0 < ssnpp (.relu L rest) / first := div_pos hpos hfirst
  have hl : balance (.relu L rest) first =
      balanceAux (.relu L rest) {Finset.univ} (singleton_univ_nonempty d) first
        (ssnpp (.relu L rest) / first) 1 := rfl
  rw [hl]
  exact balanceAux_relu_balanced L rest {Finset.univ} (singleton_univ_nonempty d)
    first (ssnpp (.relu L rest) / first) 1 hfirst hlast (by norm_num) hpos

end Net

end LipschitzNN
