import SSNP

open scoped Matrix.Norms.L2Operator
open Set
open scoped BigOperators

namespace LipschitzNN

namespace Net

lemma reluVec_smul {n : ℕ} (c : ℝ) (hc : 0 ≤ c) (x : Fin n → ℝ) :
    reluVec (c • x) = c • reluVec x := by
  ext i
  by_cases hx : 0 ≤ x i
  · change max (c * x i) 0 = c * max (x i) 0
    rw [max_eq_left (mul_nonneg hc hx), max_eq_left hx]
  · have hx' : x i ≤ 0 := le_of_not_ge hx
    have hcx : c * x i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hx'
    change max (c * x i) 0 = c * max (x i) 0
    rw [max_eq_right hcx, max_eq_right hx']
    ring

lemma ssnppAux_nonneg : {n m : ℕ} → (net : Net n m) →
    (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    0 ≤ ssnppAux net prev hprev
  | _, _, .affine L, prev, hprev => Layer.layerFactor_nonneg L.W L.b prev hprev
  | _, _, .relu L rest, prev, hprev => by
      have h1 := Layer.layerFactor_nonneg L.W L.b prev hprev
      have h2 := ssnppAux_nonneg rest (admissibleSets L.W L.b)
        (admissibleSets_nonempty L.W L.b)
      unfold ssnppAux
      exact mul_nonneg h1 h2

lemma ssnppAux_congr_prev : {n m : ℕ} → (net : Net n m) →
    (prev₁ prev₂ : Finset (Finset (Fin n))) →
    (hprev₁ : prev₁.Nonempty) → (hprev₂ : prev₂.Nonempty) →
    prev₁ = prev₂ →
    ssnppAux net prev₁ hprev₁ = ssnppAux net prev₂ hprev₂
  | _, _, net, prev₁, _, hp₁, _, h => by
      subst h
      rfl

namespace Layer

lemma apply_rescale_smul {m n : ℕ} (L : Layer m n) (s cw db : ℝ)
    (hdb : db = s * cw) (x : Fin n → ℝ) :
    (L.rescale cw db).apply (s • x) = (s * cw) • L.apply x := by
  subst hdb
  ext i
  rw [Layer.apply_rescale, Layer.apply, Matrix.mulVec_smul, smul_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]
  ring

end Layer

lemma layerFactor_pos_of_ssnppAux_pos : {n m : ℕ} → (net : Net n m) →
    (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    0 < ssnppAux net prev hprev →
    (match net with
     | .affine L => 0 < layerFactor L.W L.b prev hprev
     | .relu L _ => 0 < layerFactor L.W L.b prev hprev)
  | _, _, .affine L, prev, hprev, h => by simpa [ssnppAux] using h
  | _, _, .relu L rest, prev, hprev, h => by
      simp only [ssnppAux] at h
      have h1 : 0 ≤ layerFactor L.W L.b prev hprev := Layer.layerFactor_nonneg _ _ _ _
      have h2 : 0 ≤ ssnppAux rest (admissibleSets L.W L.b)
          (admissibleSets_nonempty L.W L.b) :=
        ssnppAux_nonneg rest _ _
      nlinarith

lemma tail_ssnppAux_pos_of_relu_pos : {n m k : ℕ} → (L : Layer m n) → (rest : Net m k) →
    (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    0 < ssnppAux (.relu L rest) prev hprev →
    0 < ssnppAux rest (admissibleSets L.W L.b) (admissibleSets_nonempty L.W L.b)
  | _, _, _, L, rest, prev, hprev, h => by
      simp only [ssnppAux] at h
      have h1 : 0 ≤ layerFactor L.W L.b prev hprev := Layer.layerFactor_nonneg _ _ _ _
      have h2 : 0 ≤ ssnppAux rest (admissibleSets L.W L.b)
          (admissibleSets_nonempty L.W L.b) :=
        ssnppAux_nonneg rest _ _
      nlinarith

/-- Product of the prescribed endpoint layer factors of a balanced network. -/
noncomputable def balProd : {n m : ℕ} → Net n m → ℝ → ℝ → ℝ
  | _, _, .affine _, _, last => last
  | _, _, .relu _ _, cur, last => cur * last

lemma balProd_one_left {n m : ℕ} (net : Net n m) (last : ℝ) :
    balProd net 1 last = last := by
  cases net <;> simp [balProd]

/-- Rescale all layers of a network.  The first hidden layer gets factor `cur`, intermediate
hidden layers get factor `1`, and the final affine layer gets factor `last`.  `sPrev` tracks the
cumulative positive scaling of the current activation vector. -/
noncomputable def balanceAux : {n m : ℕ} → Net n m →
    (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    (cur last sPrev : ℝ) → Net n m
  | _, _, .affine L, prev, hprev, _, last, sPrev =>
      let c := last / layerFactor L.W L.b prev hprev
      let sOut := sPrev * c
      .affine (L.rescale c sOut)
  | _, _, .relu L rest, prev, hprev, cur, last, sPrev =>
      let c := cur / layerFactor L.W L.b prev hprev
      let sNext := sPrev * c
      .relu (L.rescale c sNext)
        (balanceAux rest (admissibleSets L.W L.b) (admissibleSets_nonempty L.W L.b)
          1 last sNext)

lemma evalVec_balanceAux : {n m : ℕ} → (net : Net n m) →
    (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    (cur last sPrev : ℝ) → 0 < cur → 0 < last → 0 < sPrev →
    0 < ssnppAux net prev hprev →
    (x : Fin n → ℝ) →
    evalVec (balanceAux net prev hprev cur last sPrev) (sPrev • x) =
      (sPrev * balProd net cur last / ssnppAux net prev hprev) • evalVec net x
  | _, _, .affine L, prev, hprev, cur, last, sPrev, hcur, hlast, hs, hpos, x => by
      have hfpos := layerFactor_pos_of_ssnppAux_pos (.affine L) prev hprev hpos
      have hc : 0 < last / layerFactor L.W L.b prev hprev := div_pos hlast hfpos
      simp only [balanceAux, balProd, evalVec, ssnppAux]
      rw [Layer.apply_rescale_smul L sPrev (last / layerFactor L.W L.b prev hprev)
        (sPrev * (last / layerFactor L.W L.b prev hprev)) rfl x]
      congr 1
      field_simp [ne_of_gt hfpos]
  | _, _, .relu L rest, prev, hprev, cur, last, sPrev, hcur, hlast, hs, hpos, x => by
      have hfpos := layerFactor_pos_of_ssnppAux_pos (.relu L rest) prev hprev hpos
      have hrestpos := tail_ssnppAux_pos_of_relu_pos L rest prev hprev hpos
      set c := cur / layerFactor L.W L.b prev hprev
      have hc : 0 < c := div_pos hcur hfpos
      set sNext := sPrev * c
      have hsn : 0 < sNext := mul_pos hs hc
      simp only [balanceAux, balProd, evalVec, ssnppAux]
      have happly : (L.rescale c sNext).apply (sPrev • x) = sNext • L.apply x := by
        exact Layer.apply_rescale_smul L sPrev c sNext rfl x
      rw [happly, reluVec_smul _ (le_of_lt hsn)]
      have ih := evalVec_balanceAux rest (admissibleSets L.W L.b)
        (admissibleSets_nonempty L.W L.b) 1 last sNext (by norm_num) hlast hsn hrestpos
        (reluVec (L.apply x))
      rw [ih]
      rw [balProd_one_left]
      congr 1
      dsimp [sNext, c]
      field_simp [ne_of_gt hfpos]

lemma ssnppAux_balanceAux : {n m : ℕ} → (net : Net n m) →
    (prev : Finset (Finset (Fin n))) → (hprev : prev.Nonempty) →
    (cur last sPrev : ℝ) → 0 < cur → 0 < last → 0 < sPrev →
    0 < ssnppAux net prev hprev →
    ssnppAux (balanceAux net prev hprev cur last sPrev) prev hprev =
      balProd net cur last
  | _, _, .affine L, prev, hprev, cur, last, sPrev, hcur, hlast, hs, hpos => by
      have hfpos := layerFactor_pos_of_ssnppAux_pos (.affine L) prev hprev hpos
      set c := last / layerFactor L.W L.b prev hprev
      have hc : 0 < c := div_pos hlast hfpos
      have hso : 0 < sPrev * c := mul_pos hs hc
      have hmain : ssnppAux (balanceAux (.affine L) prev hprev cur last sPrev) prev hprev = last := by
        change layerFactor (c • L.W) ((sPrev * c) • L.b) prev hprev = last
        rw [Layer.layerFactor_rescale c (sPrev * c) hc hso]
        change c * layerFactor L.W L.b prev hprev = last
        dsimp [c]
        field_simp [ne_of_gt hfpos]
      simpa [balProd] using hmain
  | _, _, .relu L rest, prev, hprev, cur, last, sPrev, hcur, hlast, hs, hpos => by
      have hfpos := layerFactor_pos_of_ssnppAux_pos (.relu L rest) prev hprev hpos
      have hrestpos := tail_ssnppAux_pos_of_relu_pos L rest prev hprev hpos
      set c := cur / layerFactor L.W L.b prev hprev
      have hc : 0 < c := div_pos hcur hfpos
      set sNext := sPrev * c
      have hsn : 0 < sNext := mul_pos hs hc
      have hset : admissibleSets (c • L.W) (sNext • L.b) = admissibleSets L.W L.b :=
        Layer.admissibleSets_rescale c sNext hc hsn L.W L.b
      have hir := ssnppAux_balanceAux rest (admissibleSets L.W L.b)
        (admissibleSets_nonempty L.W L.b) 1 last sNext
        (by norm_num) hlast hsn hrestpos
      have hmain : ssnppAux (balanceAux (.relu L rest) prev hprev cur last sPrev) prev hprev = cur * last := by
        simp only [balanceAux, ssnppAux, Layer.rescale_W, Layer.rescale_b]
        rw [Layer.layerFactor_rescale (cur / layerFactor L.W L.b prev hprev)
          (sPrev * (cur / layerFactor L.W L.b prev hprev)) hc hsn]
        rw [ssnppAux_congr_prev (balanceAux rest (admissibleSets L.W L.b)
          (admissibleSets_nonempty L.W L.b) 1 last (sPrev * (cur / layerFactor L.W L.b prev hprev)))
          (admissibleSets ((cur / layerFactor L.W L.b prev hprev) • L.W)
            ((sPrev * (cur / layerFactor L.W L.b prev hprev)) • L.b))
          (admissibleSets L.W L.b)
          (admissibleSets_nonempty _ _) (admissibleSets_nonempty L.W L.b) hset]
        rw [hir]
        rw [balProd_one_left]
        dsimp [c, sNext] at hc hsn ⊢
        field_simp [ne_of_gt hfpos]
      simpa [balProd] using hmain

/-- Endpoint-balanced scalar network: first layer factor `first`, intermediate factors `1`,
final factor `ssnpp net / first`.  Affine networks are left unchanged. -/
noncomputable def balance {d : ℕ} (net : Net d 1) (first : ℝ) : Net d 1 :=
  match net with
  | .affine _ => net
  | .relu _ _ =>
      balanceAux net {Finset.univ} (singleton_univ_nonempty d) first
        (ssnpp net / first) 1

lemma evalVec_balance {d : ℕ} (net : Net d 1) (first : ℝ) (hfirst : 0 < first)
    (hpos : 0 < ssnpp net) :
    evalVec (balance net first) = evalVec net := by
  funext x
  cases net with
  | affine L => rfl
  | relu L rest =>
      have h := evalVec_balanceAux (.relu L rest) {Finset.univ} (singleton_univ_nonempty d)
        first (ssnpp (.relu L rest) / first) 1 hfirst (div_pos hpos hfirst) (by norm_num) hpos x
      have hone : (1 : ℝ) • x = x := one_smul ℝ x
      rw [hone] at h
      have hprod : balProd (.relu L rest) first (ssnpp (.relu L rest) / first) =
          ssnpp (.relu L rest) := by
        simp only [balProd]
        field_simp [ne_of_gt hfirst]
      rw [hprod] at h
      simp only [ssnpp, one_mul] at h
      have hdiv : ssnppAux (.relu L rest) {Finset.univ} (singleton_univ_nonempty d) /
          ssnppAux (.relu L rest) {Finset.univ} (singleton_univ_nonempty d) = 1 :=
        div_self (ne_of_gt hpos)
      rw [hdiv] at h
      simpa [balance] using h

lemma ssnpp_balance {d : ℕ} (net : Net d 1) (first : ℝ) (hfirst : 0 < first)
    (hpos : 0 < ssnpp net) : ssnpp (balance net first) = ssnpp net := by
  cases net with
  | affine L => rfl
  | relu L rest =>
      have h := ssnppAux_balanceAux (.relu L rest) {Finset.univ} (singleton_univ_nonempty d)
        first (ssnpp (.relu L rest) / first) 1 hfirst (div_pos hpos hfirst) (by norm_num) hpos
      have hprod : balProd (.relu L rest) first (ssnpp (.relu L rest) / first) =
          ssnpp (.relu L rest) := by
        simp only [balProd]
        field_simp [ne_of_gt hfirst]
      rw [hprod] at h
      simpa [balance, ssnpp] using h

end Net

end LipschitzNN
