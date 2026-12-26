import Parallel

set_option maxHeartbeats 2000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace ActNet

lemma fineBound_toNet : {d m : ℕ} → (net : ActNet d m) →
    ∀ {prev : Finset (Finset (Fin d))} {g : ℝ},
    FineBound net prev g → Net.FineBound net.toNet prev g
  | _, _, .id d, prev, g, h => by
      cases h
      have hid : Layer.BoundOn (Layer.id d).W (Layer.id d).b prev 1 :=
        Layer.boundOn_of_bound (Layer.fullBound_to_bound (Layer.fullBound_id d) _) prev
      exact Net.FineBound.affine (Layer.id d) prev 1 hid
  | _, _, .relu L rest, prev, g, h => by
      cases h with
      | relu _ _ _ g₁ g₂ hg₁ hg₂ hL hRest =>
          exact Net.FineBound.relu L rest.toNet prev g₁ g₂ hL (fineBound_toNet rest hRest)

lemma fineBound_mono : {d m : ℕ} → {net : ActNet d m} →
    {prev₁ prev₂ : Finset (Finset (Fin d))} → prev₂ ⊆ prev₁ → {g : ℝ} →
    FineBound net prev₁ g → FineBound net prev₂ g
  | _, _, .id d, _, _, _, _, h => by
      cases h
      exact FineBound.id d _
  | _, _, .relu L rest, prev₁, prev₂, hsub, g, h => by
      cases h with
      | relu _ _ _ g₁ g₂ hg₁ hg₂ hL hRest =>
          exact FineBound.relu L rest prev₂ g₁ g₂ hg₁ hg₂
            (Layer.boundOn_mono L.W L.b hsub hL)
            (fineBound_mono (net := rest) subset_rfl hRest)

/-- `n` identical parallel copies of an activation network. -/
noncomputable def par (n : ℕ) : {d m : ℕ} → ActNet d m → ActNet (n * d) (n * m)
  | _, _, .id d => .id (n * d)
  | _, _, .relu L rest => .relu (parLayer n _ _ L) (par n rest)

lemma evalVec_par : {d m : ℕ} → (net : ActNet d m) → (f : Fin n → Fin d → ℝ) →
    evalVec (par n net) (blockJoin f) = blockJoin (fun g => evalVec net (f g))
  | _, _, .id _, f => by
      simp [par, evalVec, blockJoin]
  | _, _, .relu L rest, f => by
      simp only [par, evalVec_relu]
      rw [parLayer_apply_blockJoin]
      rw [reluVec_blockJoin]
      exact evalVec_par rest (fun g => reluVec (L.apply (f g)))

lemma depth_par {d m : ℕ} (net : ActNet d m) : (par n net).depth = net.depth := by
  induction net with
  | id d => rfl
  | relu L rest ih => simp [par, depth, ih]

lemma width_par_le {d m : ℕ} (net : ActNet d m) :
    (par n net).width ≤ n * net.width := by
  induction net with
  | id d => simp [par, width]
  | relu L rest ih =>
      simp only [par, width]
      apply max_le
      · exact Nat.mul_le_mul_left n (le_max_left _ _)
      · exact ih.trans (Nat.mul_le_mul_left n (le_max_right _ _))

lemma fineBound_par (n : ℕ) : {d m : ℕ} → (net : ActNet d m) →
    ∀ {prev : Finset (Finset (Fin d))} {g : ℝ},
    FineBound net prev g → prev.Nonempty →
    FineBound (par n net) (parPrevFamily n prev) g
  | _, _, .id d, prev, g, h, hprev => by
      cases h with
      | id _ _ => exact FineBound.id _ _
  | _, _, .relu L rest, prev, g, h, hprev => by
      cases h with
      | relu _ _ _ g₁ g₂ hg₁ hg₂ hL hRest =>
          have hg₁' : 0 ≤ g₁ := Layer.boundOn_nonneg L.W L.b prev hprev hL
          have hL' : Layer.BoundOn (parLayer n _ _ L).W (parLayer n _ _ L).b
              (parPrevFamily n prev) g₁ :=
            parLayer_boundOn L hg₁' hL
          have hprevRest : (admissibleSets L.W L.b).Nonempty :=
            admissibleSets_nonempty L.W L.b
          have hRest' : FineBound (par n rest)
              (parPrevFamily n (admissibleSets L.W L.b)) g₂ :=
            fineBound_par n rest hRest hprevRest
          have hsub := admissibleSets_parLayer_subset (n := n) L
          have hRest'' : FineBound (par n rest)
              (admissibleSets (parLayer n _ _ L).W (parLayer n _ _ L).b) g₂ :=
            fineBound_mono hsub hRest'
          exact FineBound.relu _ _ _ _ _ hg₁ hg₂ hL' hRest''

lemma ssnppAux_par_le {d m : ℕ} (net : ActNet d m) {g : ℝ}
    (h : FineBound net {Finset.univ} g) :
    Net.ssnppAux (par n net).toNet
      ({Finset.univ} : Finset (Finset (Fin (n * d)))) (singleton_univ_nonempty _) ≤ g := by
  have hp : FineBound (par n net)
      (parPrevFamily n ({Finset.univ} : Finset (Finset (Fin d)))) g :=
    fineBound_par n net h (singleton_univ_nonempty d)
  rw [parPrevFamily_univ n d] at hp
  exact (Net.ssnppAux_le_of_fineBound (fineBound_toNet (par n net) hp)) (singleton_univ_nonempty _)

end ActNet

end LipschitzNN
