import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3129725550_ec57136a_be590043

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_643474518_7de9136e : ∀ (d : ℕ) (hd : 0 < d) (K : ℕ) (hK : 2 ≤ K)
    (α : Fin d → ℕ) (hα : 1 ≤ miSum α)
    (u : ℕ) (hu : miSum α ≤ u)
    (τ : Fin d → ℕ) (hτ : τ ∈ vertIdx K d)
    (ε : {j : Fin d // 1 ≤ α j} → Fin 2),
    ∃ N : TwoHiddenNet d (d + u),
      N.width ≤ 10 * (d + u) ∧
        (∀ x : Fin d → ℝ,
          N.eval x = fun i : Fin (d + u) =>
            featureVec K α τ u ε x
              ((Fintype.equivFinOfCardEq (by
                have hcard : Fintype.card (FeatureIdx d α u) =
                    d + (miSum α + (u - miSum α)) := by
                  simp [Fintype.card_sum, Fintype.card_sigma, miSum]
                have hmain : miSum α + (u - miSum α) = u := by omega
                rw [hcard, hmain])).symm i)) ∧
          (∀ x : Fin d → ℝ, ∀ i : Fin (d + u), N.eval x i ∈ Set.Icc (0 : ℝ) 1) ∧
            ssnpNorm (admissibleIdx N.W1 N.b1) {(Finset.univ : Finset (Fin d))} N.W1 *
                ssnpNorm (admissibleIdx N.W2 N.b2) (admissibleIdx N.W1 N.b1) N.W2 *
                  ssnpNorm {(Finset.univ : Finset (Fin (d + u)))} (admissibleIdx N.W2 N.b2) N.W3 ≤
              4 * Real.sqrt ((d + u : ℕ) : ℝ) * (K : ℝ) := by
  /- @proof-region region.target-node.session.93d81ff61ba0beca begin -/
  intro d hd K hK α hr u hu τ hτ ε
  classical
  have hu' : (∑ j : Fin d, α j) ≤ u := hu
  have hr' : 1 ≤ ∑ j : Fin d, α j := hr
  have hu1 : 1 ≤ u := le_trans hr' hu'
  have hcard : Fintype.card (FeatureIdx d α u) = d + u := by
    show Fintype.card (Fin d ⊕ ((Σ j : Fin d, Fin (α j)) ⊕ Fin (u - ∑ j : Fin d, α j))) = d + u
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_sigma]
    simp only [Fintype.card_fin]
    show d + ((∑ j : Fin d, α j) + (u - ∑ j : Fin d, α j)) = d + u
    omega
  let E1 : ((Fin d × Fin 4) ⊕ Fin 1) ≃ Fin (d * 4 + 1) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv
  let E2 : ((Fin d × Fin 3) ⊕ Fin 1) ≃ Fin (d * 3 + 1) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv
  let sg : Fin 4 → ℝ := fun t => if (t : ℕ) < 2 then 1 else -1
  let ofs : Fin 4 → ℝ := fun t => if (t : ℕ) = 0 ∨ (t : ℕ) = 2 then 0 else -1
  let w1 : ((Fin d × Fin 4) ⊕ Fin 1) → Fin d → ℝ := fun i j' =>
    match i with
    | Sum.inl p => if j' = p.1 then sg p.2 * (K : ℝ) else 0
    | Sum.inr _ => 0
  let β1 : ((Fin d × Fin 4) ⊕ Fin 1) → ℝ := fun i =>
    match i with
    | Sum.inl p => -(sg p.2) * (τ p.1 : ℝ) + ofs p.2
    | Sum.inr _ => 1
  let W1 : Matrix (Fin (d * 4 + 1)) (Fin d) ℝ := Matrix.of fun i j => w1 (E1.symm i) j
  let b1 : Fin (d * 4 + 1) → ℝ := fun i => β1 (E1.symm i)
  let w2 : ((Fin d × Fin 3) ⊕ Fin 1) → ((Fin d × Fin 4) ⊕ Fin 1) → ℝ := fun i r =>
    match i with
    | Sum.inl p =>
        (if (p.2 : ℕ) = 0 then
          (if r = Sum.inl (p.1, 0) then -1 else if r = Sum.inl (p.1, 2) then -1 else 0)
         else if (p.2 : ℕ) = 1 then
          (if r = Sum.inl (p.1, 0) then 1 else if r = Sum.inl (p.1, 1) then -1 else 0)
         else (if r = Sum.inl (p.1, 2) then 1 else if r = Sum.inl (p.1, 3) then -1 else 0))
    | Sum.inr _ => if r = Sum.inr 0 then 1 else 0
  let β2 : ((Fin d × Fin 3) ⊕ Fin 1) → ℝ := fun i =>
    match i with
    | Sum.inl p => if (p.2 : ℕ) = 0 then 1 else 0
    | Sum.inr _ => 0
  let W2 : Matrix (Fin (d * 3 + 1)) (Fin (d * 4 + 1)) ℝ :=
    Matrix.of fun i l => w2 (E2.symm i) (E1.symm l)
  let b2 : Fin (d * 3 + 1) → ℝ := fun i => β2 (E2.symm i)
  let ppos : ∀ (j : Fin d), Fin (α j) → 1 ≤ α j := fun j h => by have := h.isLt; omega
  let sel : FeatureIdx d α u → Fin (d * 3 + 1) := fun i =>
    match i with
    | Sum.inl j => E2 (Sum.inl (j, 0))
    | Sum.inr (Sum.inl ⟨j, h⟩) =>
        (if ε ⟨j, ppos j h⟩ = 0 then E2 (Sum.inl (j, 1)) else E2 (Sum.inl (j, 2)))
    | Sum.inr (Sum.inr _) => E2 (Sum.inr 0)
  let e : FeatureIdx d α u ≃ Fin (d + u) := Fintype.equivFinOfCardEq hcard
  let W3 : Matrix (Fin (d + u)) (Fin (d * 3 + 1)) ℝ :=
    Matrix.of fun k r => if r = sel (e.symm k) then 1 else 0
  let b3 : Fin (d + u) → ℝ := fun _ => 0
  have hwidth : max d (max (d * 4 + 1) (max (d * 3 + 1) (d + u))) ≤ 10 * (d + u) := by
    apply max_le
    · omega
    · apply max_le
      · omega
      · apply max_le
        · omega
        · omega
  have heval : ∀ x : Fin d → ℝ,
      (⟨d * 4 + 1, d * 3 + 1, W1, b1, W2, b2, W3, b3⟩ : TwoHiddenNet d (d + u)).eval x
        = fun i : Fin (d + u) => featureVec K α τ u ε x (e.symm i) := by
    intro x
    funext k
    set z1 : Fin (d * 4 + 1) → ℝ := fun l => max ((W1.mulVec x) l + b1 l) 0 with hz1
    set z2 : Fin (d * 3 + 1) → ℝ := fun r => max ((W2.mulVec z1) r + b2 r) 0 with hz2
    have hcol : ∀ (j : Fin d) (c : ℝ),
        (∑ j' : Fin d, (if j' = j then c else 0) * x j') = c * x j := by
      intro j c
      have h := Finset.sum_eq_single (a := j)
        (f := fun b : Fin d => (if b = j then c else 0) * x b)
        (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ j) h)
      rw [h]; simp
    have hone : ∀ (a : ((Fin d × Fin 4) ⊕ Fin 1)) (c : ℝ)
        (f : ((Fin d × Fin 4) ⊕ Fin 1) → ℝ),
        (∑ r, (if r = a then c else 0) * f r) = c * f a := by
      intro a c f
      have h := Finset.sum_eq_single (a := a)
        (f := fun b => (if b = a then c else 0) * f b)
        (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ a) h)
      rw [h]; simp
    have htwo : ∀ (a b : ((Fin d × Fin 4) ⊕ Fin 1)) (ca cb : ℝ)
        (f : ((Fin d × Fin 4) ⊕ Fin 1) → ℝ), a ≠ b →
        (∑ r, (if r = a then ca else if r = b then cb else 0) * f r)
          = ca * f a + cb * f b := by
      intro a b ca cb f hab
      have hpt : ∀ r, (if r = a then ca else if r = b then cb else 0) * f r
          = (if r = a then ca * f r else 0) + (if r = b then cb * f r else 0) := by
        intro r
        by_cases h1 : r = a
        · subst h1; simp [hab]
        · by_cases h2 : r = b
          · subst h2; simp [h1]
          · simp [h1, h2]
      calc (∑ r, (if r = a then ca else if r = b then cb else 0) * f r)
          = ∑ r, ((if r = a then ca * f r else 0) + (if r = b then cb * f r else 0)) :=
            Finset.sum_congr rfl (fun r _ => hpt r)
        _ = (∑ r, if r = a then ca * f r else 0) + ∑ r, if r = b then cb * f r else 0 :=
            Finset.sum_add_distrib
        _ = ca * f a + cb * f b := by
            have e1 := Finset.sum_eq_single (a := a)
              (f := fun r => if r = a then ca * f r else 0)
              (fun r _ hr => by simp [hr]) (fun h => absurd (Finset.mem_univ a) h)
            have e2 := Finset.sum_eq_single (a := b)
              (f := fun r => if r = b then cb * f r else 0)
              (fun r _ hr => by simp [hr]) (fun h => absurd (Finset.mem_univ b) h)
            rw [e1, e2]; simp
    have hW1row : ∀ (u : ((Fin d × Fin 4) ⊕ Fin 1)) (y : Fin d → ℝ),
        (W1.mulVec y) (E1 u) = ∑ j' : Fin d, w1 u j' * y j' := by
      intro u y
      show (∑ j' : Fin d, W1 (E1 u) j' * y j')
        = ∑ j' : Fin d, w1 u j' * y j'
      simp only [W1, Matrix.of_apply, Equiv.symm_apply_apply]
    have hW2row : ∀ (u : ((Fin d × Fin 3) ⊕ Fin 1)) (y : Fin (d * 4 + 1) → ℝ),
        (W2.mulVec y) (E2 u) = ∑ r : ((Fin d × Fin 4) ⊕ Fin 1), w2 u r * y (E1 r) := by
      intro u y
      have h1 : (W2.mulVec y) (E2 u)
          = ∑ l : Fin (d * 4 + 1), w2 u (E1.symm l) * y l := by
        show (∑ l : Fin (d * 4 + 1), W2 (E2 u) l * y l)
          = ∑ l : Fin (d * 4 + 1), w2 u (E1.symm l) * y l
        simp only [W2, Matrix.of_apply, Equiv.symm_apply_apply]
      rw [h1]
      have h2 := (Equiv.sum_comp E1 (fun l => w2 u (E1.symm l) * y l)).symm
      simpa using h2
    have hW3row : ∀ (k : Fin (d + u)) (y : Fin (d * 3 + 1) → ℝ),
        (W3.mulVec y) k
          = ∑ r : Fin (d * 3 + 1), (if r = sel (e.symm k) then (1:ℝ) else 0) * y r := by
      intro k y
      show (∑ r : Fin (d * 3 + 1), W3 k r * y r)
        = ∑ r : Fin (d * 3 + 1), (if r = sel (e.symm k) then (1:ℝ) else 0) * y r
      simp only [W3, Matrix.of_apply]
    have hW3val : ∀ (k : Fin (d + u)) (y : Fin (d * 3 + 1) → ℝ),
        (W3.mulVec y) k = y (sel (e.symm k)) := by
      intro k y
      rw [hW3row k y]
      have h := Finset.sum_eq_single (a := sel (e.symm k))
        (f := fun r : Fin (d * 3 + 1) => (if r = sel (e.symm k) then (1:ℝ) else 0) * y r)
        (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)
      rw [h]; simp
    have hs0 : sg (0 : Fin 4) = 1 := by
      show (if ((0 : Fin 4) : ℕ) < 2 then (1:ℝ) else -1) = 1
      exact if_pos (by decide)
    have hs1 : sg (1 : Fin 4) = 1 := by
      show (if ((1 : Fin 4) : ℕ) < 2 then (1:ℝ) else -1) = 1
      exact if_pos (by decide)
    have hs2 : sg (2 : Fin 4) = -1 := by
      show (if ((2 : Fin 4) : ℕ) < 2 then (1:ℝ) else -1) = -1
      exact if_neg (by decide)
    have hs3 : sg (3 : Fin 4) = -1 := by
      show (if ((3 : Fin 4) : ℕ) < 2 then (1:ℝ) else -1) = -1
      exact if_neg (by decide)
    have ho0 : ofs (0 : Fin 4) = 0 := by
      show (if ((0 : Fin 4) : ℕ) = 0 ∨ ((0 : Fin 4) : ℕ) = 2 then (0:ℝ) else -1) = 0
      exact if_pos (by decide)
    have ho1 : ofs (1 : Fin 4) = -1 := by
      show (if ((1 : Fin 4) : ℕ) = 0 ∨ ((1 : Fin 4) : ℕ) = 2 then (0:ℝ) else -1) = -1
      exact if_neg (by decide)
    have ho2 : ofs (2 : Fin 4) = 0 := by
      show (if ((2 : Fin 4) : ℕ) = 0 ∨ ((2 : Fin 4) : ℕ) = 2 then (0:ℝ) else -1) = 0
      exact if_pos (by decide)
    have ho3 : ofs (3 : Fin 4) = -1 := by
      show (if ((3 : Fin 4) : ℕ) = 0 ∨ ((3 : Fin 4) : ℕ) = 2 then (0:ℝ) else -1) = -1
      exact if_neg (by decide)
    have hne : ∀ (a b : Fin 4) (j : Fin d), a ≠ b →
        (Sum.inl (j, a) : ((Fin d × Fin 4) ⊕ Fin 1)) ≠ Sum.inl (j, b) := by
      intro a b j hab h
      exact hab (by simpa using h)
    have hz1a : ∀ (j : Fin d) (t : Fin 4),
        z1 (E1 (Sum.inl (j, t))) = max (sg t * featureU K τ x j + ofs t) 0 := by
      intro j t
      have hmv : (W1.mulVec x) (E1 (Sum.inl (j, t))) = sg t * (K : ℝ) * x j := by
        rw [hW1row (Sum.inl (j, t)) x]
        have hw : (∑ j' : Fin d, w1 (Sum.inl (j, t)) j' * x j')
            = ∑ j' : Fin d, (if j' = j then sg t * (K : ℝ) else 0) * x j' := by
          simp only [w1]
        rw [hw, hcol j (sg t * (K : ℝ))]
      have hb : b1 (E1 (Sum.inl (j, t))) = -(sg t) * (τ j : ℝ) + ofs t := by
        simp only [b1, β1, Equiv.symm_apply_apply]
      show max ((W1.mulVec x) (E1 (Sum.inl (j, t))) + b1 (E1 (Sum.inl (j, t)))) 0
        = max (sg t * ((K : ℝ) * x j - (τ j : ℝ)) + ofs t) 0
      rw [hmv, hb]
      congr 1
      ring
    have hz1c : z1 (E1 (Sum.inr (0 : Fin 1))) = 1 := by
      have hmv : (W1.mulVec x) (E1 (Sum.inr (0 : Fin 1))) = 0 := by
        rw [hW1row (Sum.inr (0 : Fin 1)) x]
        have hw : (∑ j' : Fin d, w1 (Sum.inr (0 : Fin 1)) j' * x j')
            = ∑ j' : Fin d, (0:ℝ) * x j' := by
          simp only [w1]
        rw [hw]; simp
      have hb : b1 (E1 (Sum.inr (0 : Fin 1))) = 1 := by
        simp only [b1, β1, Equiv.symm_apply_apply]
      show max ((W1.mulVec x) (E1 (Sum.inr (0 : Fin 1)))
        + b1 (E1 (Sum.inr (0 : Fin 1)))) 0 = 1
      rw [hmv, hb]
      norm_num
    have hz2H : ∀ j : Fin d, z2 (E2 (Sum.inl (j, (0 : Fin 3))))
        = max (1 - max (featureU K τ x j) 0 - max (-(featureU K τ x j)) 0) 0 := by
      intro j
      have hmv : (W2.mulVec z1) (E2 (Sum.inl (j, (0 : Fin 3))))
          = -(z1 (E1 (Sum.inl (j, (0 : Fin 4)))))
            - z1 (E1 (Sum.inl (j, (2 : Fin 4)))) := by
        rw [hW2row (Sum.inl (j, (0 : Fin 3))) z1]
        have hwpt : ∀ r : ((Fin d × Fin 4) ⊕ Fin 1),
            w2 (Sum.inl (j, (0 : Fin 3))) r * z1 (E1 r)
              = (if r = Sum.inl (j, (0 : Fin 4)) then (-1:ℝ)
                  else if r = Sum.inl (j, (2 : Fin 4)) then -1 else 0) * z1 (E1 r) := by
          intro r
          simp only [w2]
          have hc : ((0 : Fin 3) : ℕ) = 0 := by decide
          rw [if_pos hc]
        rw [Finset.sum_congr rfl (fun r _ => hwpt r)]
        rw [htwo (Sum.inl (j, (0 : Fin 4))) (Sum.inl (j, (2 : Fin 4))) (-1) (-1)
          (fun r => z1 (E1 r)) (hne 0 2 j (by decide))]
        ring
      have hb : b2 (E2 (Sum.inl (j, (0 : Fin 3)))) = 1 := by
        simp only [b2, β2, Equiv.symm_apply_apply]
        have hc : ((0 : Fin 3) : ℕ) = 0 := by decide
        rw [if_pos hc]
      show max ((W2.mulVec z1) (E2 (Sum.inl (j, (0 : Fin 3))))
          + b2 (E2 (Sum.inl (j, (0 : Fin 3))))) 0
        = max (1 - max (featureU K τ x j) 0 - max (-(featureU K τ x j)) 0) 0
      rw [hmv, hb, hz1a j (0 : Fin 4), hz1a j (2 : Fin 4), hs0, ho0, hs2, ho2]
      simp only [one_mul, neg_one_mul, add_zero]
      congr 1
      ring
    have hz2V0 : ∀ j : Fin d, z2 (E2 (Sum.inl (j, (1 : Fin 3))))
        = max (featureU K τ x j) 0 - max (featureU K τ x j - 1) 0 := by
      intro j
      have hmv : (W2.mulVec z1) (E2 (Sum.inl (j, (1 : Fin 3))))
          = z1 (E1 (Sum.inl (j, (0 : Fin 4))))
            - z1 (E1 (Sum.inl (j, (1 : Fin 4)))) := by
        rw [hW2row (Sum.inl (j, (1 : Fin 3))) z1]
        have hwpt : ∀ r : ((Fin d × Fin 4) ⊕ Fin 1),
            w2 (Sum.inl (j, (1 : Fin 3))) r * z1 (E1 r)
              = (if r = Sum.inl (j, (0 : Fin 4)) then (1:ℝ)
                  else if r = Sum.inl (j, (1 : Fin 4)) then -1 else 0) * z1 (E1 r) := by
          intro r
          simp only [w2]
          rw [if_neg (by decide)]
          have hc : ((1 : Fin 3) : ℕ) = 1 := by decide
          rw [if_pos hc]
        rw [Finset.sum_congr rfl (fun r _ => hwpt r)]
        rw [htwo (Sum.inl (j, (0 : Fin 4))) (Sum.inl (j, (1 : Fin 4))) 1 (-1)
          (fun r => z1 (E1 r)) (hne 0 1 j (by decide))]
        ring
      have hb : b2 (E2 (Sum.inl (j, (1 : Fin 3)))) = 0 := by
        simp only [b2, β2, Equiv.symm_apply_apply]
        rw [if_neg (by decide)]
      show max ((W2.mulVec z1) (E2 (Sum.inl (j, (1 : Fin 3))))
          + b2 (E2 (Sum.inl (j, (1 : Fin 3))))) 0
        = max (featureU K τ x j) 0 - max (featureU K τ x j - 1) 0
      rw [hmv, hb, hz1a j (0 : Fin 4), hz1a j (1 : Fin 4), hs0, ho0, hs1, ho1]
      simp only [one_mul, neg_one_mul, add_zero]
      apply max_eq_left
      have h : max (featureU K τ x j + -1) 0 ≤ max (featureU K τ x j) 0 :=
        max_le_max (by linarith) le_rfl
      linarith
    have hz2V1 : ∀ j : Fin d, z2 (E2 (Sum.inl (j, (2 : Fin 3))))
        = max (-(featureU K τ x j)) 0 - max (-(featureU K τ x j) - 1) 0 := by
      intro j
      have hmv : (W2.mulVec z1) (E2 (Sum.inl (j, (2 : Fin 3))))
          = z1 (E1 (Sum.inl (j, (2 : Fin 4))))
            - z1 (E1 (Sum.inl (j, (3 : Fin 4)))) := by
        rw [hW2row (Sum.inl (j, (2 : Fin 3))) z1]
        have hwpt : ∀ r : ((Fin d × Fin 4) ⊕ Fin 1),
            w2 (Sum.inl (j, (2 : Fin 3))) r * z1 (E1 r)
              = (if r = Sum.inl (j, (2 : Fin 4)) then (1:ℝ)
                  else if r = Sum.inl (j, (3 : Fin 4)) then -1 else 0) * z1 (E1 r) := by
          intro r
          simp only [w2]
          rw [if_neg (by decide), if_neg (by decide)]
        rw [Finset.sum_congr rfl (fun r _ => hwpt r)]
        rw [htwo (Sum.inl (j, (2 : Fin 4))) (Sum.inl (j, (3 : Fin 4))) 1 (-1)
          (fun r => z1 (E1 r)) (hne 2 3 j (by decide))]
        ring
      have hb : b2 (E2 (Sum.inl (j, (2 : Fin 3)))) = 0 := by
        simp only [b2, β2, Equiv.symm_apply_apply]
        rw [if_neg (by decide)]
      show max ((W2.mulVec z1) (E2 (Sum.inl (j, (2 : Fin 3))))
          + b2 (E2 (Sum.inl (j, (2 : Fin 3))))) 0
        = max (-(featureU K τ x j)) 0 - max (-(featureU K τ x j) - 1) 0
      rw [hmv, hb, hz1a j (2 : Fin 4), hz1a j (3 : Fin 4), hs2, ho2, hs3, ho3]
      simp only [one_mul, neg_one_mul, add_zero]
      apply max_eq_left
      have h : max (-(featureU K τ x j) + -1) 0 ≤ max (-(featureU K τ x j)) 0 :=
        max_le_max (by linarith) le_rfl
      linarith
    have hz2c : z2 (E2 (Sum.inr (0 : Fin 1))) = 1 := by
      have hmv : (W2.mulVec z1) (E2 (Sum.inr (0 : Fin 1)))
          = z1 (E1 (Sum.inr (0 : Fin 1))) := by
        rw [hW2row (Sum.inr (0 : Fin 1)) z1]
        have hwpt : ∀ r : ((Fin d × Fin 4) ⊕ Fin 1),
            w2 (Sum.inr (0 : Fin 1)) r * z1 (E1 r)
              = (if r = Sum.inr (0 : Fin 1) then (1:ℝ) else 0) * z1 (E1 r) := by
          intro r
          simp only [w2]
        rw [Finset.sum_congr rfl (fun r _ => hwpt r)]
        rw [hone (Sum.inr (0 : Fin 1)) 1 (fun r => z1 (E1 r))]
        ring
      have hb : b2 (E2 (Sum.inr (0 : Fin 1))) = 0 := by
        simp only [b2, β2, Equiv.symm_apply_apply]
      show max ((W2.mulVec z1) (E2 (Sum.inr (0 : Fin 1)))
        + b2 (E2 (Sum.inr (0 : Fin 1)))) 0 = 1
      rw [hmv, hb, hz1c]
      norm_num
    have hfv : ∀ (j : Fin d) (hj : 1 ≤ α j) (hα : Fin (α j)),
        featureVec K α τ u ε x (Sum.inr (Sum.inl ⟨j, hα⟩))
          = (if ε ⟨j, hj⟩ = 0 then featureV0 K τ x j else featureV1 K τ x j) := by
      intro j hj hα
      simp only [featureVec]
      rw [dif_pos hj]
    obtain ⟨i, rfl⟩ : ∃ i : FeatureIdx d α u, k = e i := ⟨e.symm k, by simp⟩
    have hgoal : z2 (sel i) = featureVec K α τ u ε x i := by
      rcases i with j | (⟨j, h⟩ | w)
      · have h1 : sel (Sum.inl j) = E2 (Sum.inl (j, (0 : Fin 3))) := by simp only [sel]
        rw [h1, hz2H j]
        simp only [featureVec, featureH]
      · have h1 : sel (Sum.inr (Sum.inl ⟨j, h⟩))
            = (if ε ⟨j, ppos j h⟩ = 0 then E2 (Sum.inl (j, (1 : Fin 3)))
                else E2 (Sum.inl (j, (2 : Fin 3)))) := by simp only [sel]
        rw [h1, hfv j (ppos j h) h]
        by_cases hε : ε ⟨j, ppos j h⟩ = 0
        · simp only [if_pos hε, hz2V0 j, featureV0]
        · simp only [if_neg hε, hz2V1 j, featureV1]
      · have h1 : sel (Sum.inr (Sum.inr w)) = E2 (Sum.inr (0 : Fin 1)) := by simp only [sel]
        rw [h1, hz2c]
        simp only [featureVec]
    show (W3.mulVec z2) (e i) + b3 (e i) = featureVec K α τ u ε x (e.symm (e i))
    rw [hW3val (e i) z2]
    have hb3 : b3 (e i) = 0 := rfl
    rw [hb3, add_zero, Equiv.symm_apply_apply]
    exact hgoal
  have hrange : ∀ x : Fin d → ℝ, ∀ i : Fin (d + u),
      (⟨d * 4 + 1, d * 3 + 1, W1, b1, W2, b2, W3, b3⟩ : TwoHiddenNet d (d + u)).eval x i
        ∈ Set.Icc (0:ℝ) 1 := by
    intro x i
    rw [heval x]
    show featureVec K α τ u ε x (e.symm i) ∈ Set.Icc (0:ℝ) 1
    obtain ⟨t, rfl⟩ : ∃ t : FeatureIdx d α u, i = e t := ⟨e.symm i, by simp⟩
    rw [Equiv.symm_apply_apply]
    have hdep : ∀ t' : ℝ,
        (0 ≤ max t' 0 - max (t' - 1) 0 ∧ max t' 0 - max (t' - 1) 0 ≤ 1 ∧
          0 ≤ max (-t') 0 - max (-t' - 1) 0 ∧ max (-t') 0 - max (-t' - 1) 0 ≤ 1 ∧
          0 ≤ max (1 - max t' 0 - max (-t') 0) 0 ∧
          max (1 - max t' 0 - max (-t') 0) 0 ≤ 1) := by
      intro t'
      have h := statopia_math_node_3129725550_ec57136a t'
      dsimp only at h
      obtain ⟨⟨h1, h2, h3, h4, -, -, h7, h8⟩, -, -⟩ := h
      exact ⟨h1, h2, h3, h4, h7, h8⟩
    rcases t with j | (⟨j, h⟩ | w)
    · obtain ⟨-, -, -, -, h7, h8⟩ := hdep (featureU K τ x j)
      simp only [featureVec, featureH]
      exact ⟨h7, h8⟩
    · obtain ⟨h1, h2, h3, h4, -, -⟩ := hdep (featureU K τ x j)
      simp only [featureVec]
      rw [dif_pos (ppos j h)]
      by_cases hε : ε ⟨j, ppos j h⟩ = 0
      · rw [if_pos hε]; exact ⟨h1, h2⟩
      · rw [if_neg hε]; exact ⟨h3, h4⟩
    · simp only [featureVec]
      exact ⟨by norm_num, by norm_num⟩
  · have hK0 : (0:ℝ) ≤ (K:ℝ) := by positivity
    have hn0 : (0:ℝ) ≤ Real.sqrt (((d + u : ℕ) : ℝ)) := Real.sqrt_nonneg _
    have hb1 : 0 ≤ ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin d))} W1 := by
      refine Real.sSup_nonneg ?_
      rintro c ⟨I, -, J, -, rfl⟩
      refine Real.sSup_nonneg ?_
      rintro e ⟨x, -, rfl⟩
      exact Real.sqrt_nonneg _
    have hb2 : 0 ≤ ssnpNorm (admissibleIdx W2 b2) (admissibleIdx W1 b1) W2 := by
      refine Real.sSup_nonneg ?_
      rintro c ⟨I, -, J, -, rfl⟩
      refine Real.sSup_nonneg ?_
      rintro e ⟨x, -, rfl⟩
      exact Real.sqrt_nonneg _
    have hb3 : 0 ≤ ssnpNorm {(Finset.univ : Finset (Fin (d + u)))} (admissibleIdx W2 b2) W3 := by
      refine Real.sSup_nonneg ?_
      rintro c ⟨I, -, J, -, rfl⟩
      refine Real.sSup_nonneg ?_
      rintro e ⟨x, -, rfl⟩
      exact Real.sqrt_nonneg _
    have hcoe : ∀ (n : ℕ) (J : Finset (Fin n)) (F : Fin n → ℝ),
        (∑ j ∈ J, F j) = ∑ j : ↥J, F j := by
      intro n J F
      rw [← Finset.sum_attach]
      rw [Finset.univ_eq_attach]
    have hsum_sum : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α ⊕ β → ℝ),
        (∑ x, f x) = (∑ a, f (Sum.inl a)) + ∑ b, f (Sum.inr b) :=
      fun f => Fintype.sum_sum_type f
    have hsum_prod : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ),
        (∑ x, f x) = ∑ a, ∑ b, f (a, b) :=
      fun f => Fintype.sum_prod_type f
    have hsub_le : ∀ (n : ℕ) (I : Finset (Fin n)) (g : Fin n → ℝ),
        (∑ i : ↥I, (g (i : Fin n)) ^ 2) ≤ ∑ i : Fin n, (g i) ^ 2 := by
      intro n I g
      rw [← hcoe n I (fun i => (g i) ^ 2)]
      have h1 : (∑ i ∈ I, (g i) ^ 2) = ∑ i ∈ I, (if i ∈ I then (g i) ^ 2 else 0) :=
        Finset.sum_congr rfl (fun i hi => by rw [if_pos hi])
      have h2 : (∑ i ∈ I, (if i ∈ I then (g i) ^ 2 else 0))
          = ∑ i : Fin n, (if i ∈ I then (g i) ^ 2 else 0) :=
        Finset.sum_subset (fun i _ => Finset.mem_univ i) (fun i _ hi => by simp [hi])
      rw [h1, h2]
      refine Finset.sum_le_sum ?_
      intro i _
      by_cases h : i ∈ I
      · rw [if_pos h]
      · rw [if_neg h]
        exact sq_nonneg (g i)
    have hrstr : ∀ (n m : ℕ) (W : Matrix (Fin n) (Fin m) ℝ) (J : Finset (Fin m))
        (x : ↥J → ℝ),
        ∃ z : Fin m → ℝ,
          (∀ i : Fin n, (∑ l : Fin m, W i l * z l) = ∑ l : ↥J, W i (l : Fin m) * x l) ∧
          ((∑ l : Fin m, (z l) ^ 2) = ∑ l : ↥J, (x l) ^ 2) := by
      intro n m W J x
      classical
      refine ⟨fun l => if h : l ∈ J then x ⟨l, h⟩ else 0, ?_, ?_⟩
      · intro i
        show (∑ l : Fin m, W i l * (if h : l ∈ J then x ⟨l, h⟩ else 0))
          = ∑ l : ↥J, W i (l : Fin m) * x l
        have h1 : (∑ l ∈ J, W i l * (if h : l ∈ J then x ⟨l, h⟩ else 0))
            = ∑ l : Fin m, W i l * (if h : l ∈ J then x ⟨l, h⟩ else 0) :=
          Finset.sum_subset (fun l _ => Finset.mem_univ l) (fun l _ hl => by simp [hl])
        have h2 : (∑ l ∈ J, W i l * (if h : l ∈ J then x ⟨l, h⟩ else 0))
            = ∑ l : ↥J, W i (l : Fin m) * x l := by
          rw [hcoe m J (fun l => W i l * (if h : l ∈ J then x ⟨l, h⟩ else 0))]
          refine Finset.sum_congr rfl ?_
          intro l _
          show W i (l : Fin m) * (if h : (l : Fin m) ∈ J then x ⟨(l : Fin m), h⟩ else 0)
            = W i (l : Fin m) * x l
          rw [dif_pos l.2]
        rw [← h1, h2]
      · show (∑ l : Fin m, ((if h : l ∈ J then x ⟨l, h⟩ else 0) : ℝ) ^ 2)
          = ∑ l : ↥J, (x l) ^ 2
        have h1 : (∑ l ∈ J, (if h : l ∈ J then x ⟨l, h⟩ else 0) ^ 2)
            = ∑ l : Fin m, ((if h : l ∈ J then x ⟨l, h⟩ else 0) : ℝ) ^ 2 :=
          Finset.sum_subset (fun l _ => Finset.mem_univ l) (fun l _ hl => by simp [hl])
        have h2 : (∑ l ∈ J, (if h : l ∈ J then x ⟨l, h⟩ else 0) ^ 2)
            = ∑ l : ↥J, (x l) ^ 2 := by
          rw [hcoe m J (fun l => ((if h : l ∈ J then x ⟨l, h⟩ else 0) : ℝ) ^ 2)]
          refine Finset.sum_congr rfl ?_
          intro l _
          show ((if h : (l : Fin m) ∈ J then x ⟨(l : Fin m), h⟩ else 0) : ℝ) ^ 2 = (x l) ^ 2
          rw [dif_pos l.2]
        rw [← h1, h2]
    have hsgsq : ∀ t : Fin 4, (sg t) ^ 2 = 1 := by
      intro t
      show (if (t : ℕ) < 2 then (1:ℝ) else -1) ^ 2 = 1
      split_ifs <;> norm_num
    have hcolN : ∀ (j : Fin d) (c : ℝ) (y : Fin d → ℝ),
        (∑ j' : Fin d, (if j' = j then c else 0) * y j') = c * y j := by
      intro j c y
      have h := Finset.sum_eq_single (a := j)
        (f := fun b : Fin d => (if b = j then c else 0) * y b)
        (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ j) h)
      rw [h]; simp
    have h1 : ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin d))} W1 ≤ 2 * (K:ℝ) := by
      have h2K : (0:ℝ) ≤ 2 * (K:ℝ) := by linarith
      refine Real.sSup_le ?_ h2K
      rintro c ⟨I, hI, J, hJ, rfl⟩
      rw [Finset.mem_singleton] at hJ
      subst hJ
      refine Real.sSup_le ?_ h2K
      rintro c' ⟨x, hx, rfl⟩
      rw [← Real.sqrt_sq h2K]
      refine Real.sqrt_le_sqrt ?_
      have hW1r : ∀ (u : ((Fin d × Fin 4) ⊕ Fin 1)) (y : Fin d → ℝ),
          (W1.mulVec y) (E1 u) = ∑ j' : Fin d, w1 u j' * y j' := by
        intro u y
        show (∑ j' : Fin d, W1 (E1 u) j' * y j')
          = ∑ j' : Fin d, w1 u j' * y j'
        simp only [W1, Matrix.of_apply, Equiv.symm_apply_apply]
      have hrv : ∀ (j : Fin d) (t : Fin 4) (y : Fin d → ℝ),
          (W1.mulVec y) (E1 (Sum.inl (j, t))) = sg t * (K:ℝ) * y j := by
        intro j t y
        rw [hW1r (Sum.inl (j, t)) y]
        have hw : (∑ j' : Fin d, w1 (Sum.inl (j, t)) j' * y j')
            = ∑ j' : Fin d, (if j' = j then sg t * (K:ℝ) else 0) * y j' := by
          simp only [w1]
        rw [hw, hcolN j (sg t * (K:ℝ)) y]
      have hconst : ∀ y : Fin d → ℝ,
          (∑ b : Fin 1, ((W1.mulVec y) (E1 (Sum.inr b))) ^ 2) = 0 := by
        intro y
        refine Finset.sum_eq_zero ?_
        intro b _
        have hz : (W1.mulVec y) (E1 (Sum.inr b)) = 0 := by
          rw [hW1r (Sum.inr b) y]
          have hw : (∑ j' : Fin d, w1 (Sum.inr b) j' * y j')
              = ∑ j' : Fin d, (0:ℝ) * y j' := by
            simp only [w1]
          rw [hw]; simp
        rw [hz]; norm_num
      have hquad : ∀ y : Fin d → ℝ,
          (∑ i : Fin (d * 4 + 1), ((W1.mulVec y) i) ^ 2)
            = 4 * (K:ℝ) ^ 2 * (∑ j : Fin d, (y j) ^ 2) := by
        intro y
        calc (∑ i : Fin (d * 4 + 1), ((W1.mulVec y) i) ^ 2)
            = ∑ u : ((Fin d × Fin 4) ⊕ Fin 1), ((W1.mulVec y) (E1 u)) ^ 2 :=
              (Equiv.sum_comp E1 (fun i => ((W1.mulVec y) i) ^ 2)).symm
          _ = (∑ a : Fin d × Fin 4, ((W1.mulVec y) (E1 (Sum.inl a))) ^ 2)
              + (∑ b : Fin 1, ((W1.mulVec y) (E1 (Sum.inr b))) ^ 2) := hsum_sum _
          _ = ∑ a : Fin d × Fin 4, ((W1.mulVec y) (E1 (Sum.inl a))) ^ 2 := by
              rw [hconst y, add_zero]
          _ = ∑ j : Fin d, ∑ t : Fin 4, ((K:ℝ) * y j) ^ 2 := by
              rw [hsum_prod]
              refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun t _ => ?_))
              rw [hrv j t y]
              calc (sg t * (K:ℝ) * y j) ^ 2 = (sg t) ^ 2 * ((K:ℝ) * y j) ^ 2 := by ring
                _ = ((K:ℝ) * y j) ^ 2 := by rw [hsgsq t, one_mul]
          _ = 4 * (K:ℝ) ^ 2 * (∑ j : Fin d, (y j) ^ 2) := by
              have hpt : ∀ j : Fin d,
                  (∑ t : Fin 4, ((K:ℝ) * y j) ^ 2) = 4 * ((K:ℝ) ^ 2 * (y j) ^ 2) := by
                intro j
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                simp only [nsmul_eq_mul]
                ring
              rw [Finset.sum_congr rfl (fun j _ => hpt j)]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              ring
      obtain ⟨z, hz1, hz2⟩ := hrstr (d * 4 + 1) d W1 (Finset.univ : Finset (Fin d)) x
      have hrw : (∑ i : ↥I, (∑ j : ↥(Finset.univ : Finset (Fin d)),
            W1 (i : Fin (d * 4 + 1)) (j : Fin d) * x j) ^ 2)
          = ∑ i : ↥I, ((W1.mulVec z) (i : Fin (d * 4 + 1))) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro i _
        show (∑ j : ↥(Finset.univ : Finset (Fin d)),
            W1 (i : Fin (d * 4 + 1)) (j : Fin d) * x j) ^ 2
          = ((W1.mulVec z) (i : Fin (d * 4 + 1))) ^ 2
        rw [← hz1 (i : Fin (d * 4 + 1))]
        show (∑ l : Fin d, W1 (i : Fin (d * 4 + 1)) l * z l) ^ 2
          = ((W1.mulVec z) (i : Fin (d * 4 + 1))) ^ 2
        rfl
      show (∑ i : ↥I, (∑ j : ↥(Finset.univ : Finset (Fin d)),
            W1 (i : Fin (d * 4 + 1)) (j : Fin d) * x j) ^ 2) ≤ (2 * (K:ℝ)) ^ 2
      rw [hrw]
      calc (∑ i : ↥I, ((W1.mulVec z) (i : Fin (d * 4 + 1))) ^ 2)
          ≤ ∑ i : Fin (d * 4 + 1), ((W1.mulVec z) i) ^ 2 := hsub_le (d * 4 + 1) I (W1.mulVec z)
        _ = 4 * (K:ℝ) ^ 2 * (∑ j : Fin d, (z j) ^ 2) := hquad z
        _ = 4 * (K:ℝ) ^ 2 * 1 := by rw [hz2, hx]
        _ = (2 * (K:ℝ)) ^ 2 := by ring
    have h2 : ssnpNorm (admissibleIdx W2 b2) (admissibleIdx W1 b1) W2 ≤ 2 := by
      have h2n : (0:ℝ) ≤ 2 := by norm_num
      have htwo : ∀ (a b : ((Fin d × Fin 4) ⊕ Fin 1)) (ca cb : ℝ)
          (f : ((Fin d × Fin 4) ⊕ Fin 1) → ℝ), a ≠ b →
          (∑ r, (if r = a then ca else if r = b then cb else 0) * f r)
            = ca * f a + cb * f b := by
        intro a b ca cb f hab
        have hpt : ∀ r, (if r = a then ca else if r = b then cb else 0) * f r
            = (if r = a then ca * f r else 0) + (if r = b then cb * f r else 0) := by
          intro r
          by_cases h1 : r = a
          · subst h1; simp [hab]
          · by_cases hc2 : r = b
            · subst hc2; simp [h1]
            · simp [h1, hc2]
        calc (∑ r, (if r = a then ca else if r = b then cb else 0) * f r)
            = ∑ r, ((if r = a then ca * f r else 0) + (if r = b then cb * f r else 0)) :=
              Finset.sum_congr rfl (fun r _ => hpt r)
          _ = (∑ r, if r = a then ca * f r else 0) + ∑ r, if r = b then cb * f r else 0 :=
              Finset.sum_add_distrib
          _ = ca * f a + cb * f b := by
              have e1 := Finset.sum_eq_single (a := a)
                (f := fun r => if r = a then ca * f r else 0)
                (fun r _ hr => by simp [hr]) (fun h => absurd (Finset.mem_univ a) h)
              have e2 := Finset.sum_eq_single (a := b)
                (f := fun r => if r = b then cb * f r else 0)
                (fun r _ hr => by simp [hr]) (fun h => absurd (Finset.mem_univ b) h)
              rw [e1, e2]; simp
      have hone4 : ∀ (a : ((Fin d × Fin 4) ⊕ Fin 1)) (c : ℝ)
          (f : ((Fin d × Fin 4) ⊕ Fin 1) → ℝ),
          (∑ r, (if r = a then c else 0) * f r) = c * f a := by
        intro a c f
        have h := Finset.sum_eq_single (a := a)
          (f := fun b => (if b = a then c else 0) * f b)
          (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ a) h)
        rw [h]; simp
      have hW2r : ∀ (u : ((Fin d × Fin 3) ⊕ Fin 1)) (y : Fin (d * 4 + 1) → ℝ),
          (W2.mulVec y) (E2 u) = ∑ r : ((Fin d × Fin 4) ⊕ Fin 1), w2 u r * y (E1 r) := by
        intro u y
        have h1 : (W2.mulVec y) (E2 u)
            = ∑ l : Fin (d * 4 + 1), w2 u (E1.symm l) * y l := by
          show (∑ l : Fin (d * 4 + 1), W2 (E2 u) l * y l)
            = ∑ l : Fin (d * 4 + 1), w2 u (E1.symm l) * y l
          simp only [W2, Matrix.of_apply, Equiv.symm_apply_apply]
        rw [h1]
        have h2 := (Equiv.sum_comp E1 (fun l => w2 u (E1.symm l) * y l)).symm
        simpa using h2
      have hne4 : ∀ (a b : Fin 4) (j : Fin d), a ≠ b →
          (Sum.inl (j, a) : ((Fin d × Fin 4) ⊕ Fin 1)) ≠ Sum.inl (j, b) := by
        intro a b j hab h
        exact hab (by simpa using h)
      have hr0 : ∀ (j : Fin d) (y : Fin (d * 4 + 1) → ℝ),
          (W2.mulVec y) (E2 (Sum.inl (j, (0 : Fin 3))))
            = -y (E1 (Sum.inl (j, (0 : Fin 4)))) - y (E1 (Sum.inl (j, (2 : Fin 4)))) := by
        intro j y
        rw [hW2r (Sum.inl (j, (0 : Fin 3))) y]
        have hwpt : ∀ r : ((Fin d × Fin 4) ⊕ Fin 1),
            w2 (Sum.inl (j, (0 : Fin 3))) r * y (E1 r)
              = (if r = Sum.inl (j, (0 : Fin 4)) then (-1:ℝ)
                  else if r = Sum.inl (j, (2 : Fin 4)) then -1 else 0) * y (E1 r) := by
          intro r
          simp only [w2]
          rw [if_pos (show ((0 : Fin 3) : ℕ) = 0 by decide)]
        rw [Finset.sum_congr rfl (fun r _ => hwpt r)]
        rw [htwo (Sum.inl (j, (0 : Fin 4))) (Sum.inl (j, (2 : Fin 4))) (-1) (-1)
          (fun r => y (E1 r)) (hne4 0 2 j (by decide))]
        ring
      have hr1 : ∀ (j : Fin d) (y : Fin (d * 4 + 1) → ℝ),
          (W2.mulVec y) (E2 (Sum.inl (j, (1 : Fin 3))))
            = y (E1 (Sum.inl (j, (0 : Fin 4)))) - y (E1 (Sum.inl (j, (1 : Fin 4)))) := by
        intro j y
        rw [hW2r (Sum.inl (j, (1 : Fin 3))) y]
        have hwpt : ∀ r : ((Fin d × Fin 4) ⊕ Fin 1),
            w2 (Sum.inl (j, (1 : Fin 3))) r * y (E1 r)
              = (if r = Sum.inl (j, (0 : Fin 4)) then (1:ℝ)
                  else if r = Sum.inl (j, (1 : Fin 4)) then -1 else 0) * y (E1 r) := by
          intro r
          simp only [w2]
          rw [if_neg (by decide), if_pos (by decide)]
        rw [Finset.sum_congr rfl (fun r _ => hwpt r)]
        rw [htwo (Sum.inl (j, (0 : Fin 4))) (Sum.inl (j, (1 : Fin 4))) 1 (-1)
          (fun r => y (E1 r)) (hne4 0 1 j (by decide))]
        ring
      have hr2 : ∀ (j : Fin d) (y : Fin (d * 4 + 1) → ℝ),
          (W2.mulVec y) (E2 (Sum.inl (j, (2 : Fin 3))))
            = y (E1 (Sum.inl (j, (2 : Fin 4)))) - y (E1 (Sum.inl (j, (3 : Fin 4)))) := by
        intro j y
        rw [hW2r (Sum.inl (j, (2 : Fin 3))) y]
        have hwpt : ∀ r : ((Fin d × Fin 4) ⊕ Fin 1),
            w2 (Sum.inl (j, (2 : Fin 3))) r * y (E1 r)
              = (if r = Sum.inl (j, (2 : Fin 4)) then (1:ℝ)
                  else if r = Sum.inl (j, (3 : Fin 4)) then -1 else 0) * y (E1 r) := by
          intro r
          simp only [w2]
          rw [if_neg (by decide), if_neg (by decide)]
        rw [Finset.sum_congr rfl (fun r _ => hwpt r)]
        rw [htwo (Sum.inl (j, (2 : Fin 4))) (Sum.inl (j, (3 : Fin 4))) 1 (-1)
          (fun r => y (E1 r)) (hne4 2 3 j (by decide))]
        ring
      have hrc : ∀ (y : Fin (d * 4 + 1) → ℝ),
          (W2.mulVec y) (E2 (Sum.inr (0 : Fin 1))) = y (E1 (Sum.inr (0 : Fin 1))) := by
        intro y
        rw [hW2r (Sum.inr (0 : Fin 1)) y]
        have hwpt : ∀ r : ((Fin d × Fin 4) ⊕ Fin 1),
            w2 (Sum.inr (0 : Fin 1)) r * y (E1 r)
              = (if r = Sum.inr (0 : Fin 1) then (1:ℝ) else 0) * y (E1 r) := by
          intro r
          simp only [w2]
        rw [Finset.sum_congr rfl (fun r _ => hwpt r)]
        rw [hone4 (Sum.inr (0 : Fin 1)) 1 (fun r => y (E1 r))]
        ring
      have hexp3 : ∀ g : Fin 3 → ℝ, (∑ t : Fin 3, g t) = g 0 + g 1 + g 2 := by
        intro g
        rw [Fin.sum_univ_three]
      have hexp4 : ∀ g : Fin 4 → ℝ, (∑ t : Fin 4, g t) = g 0 + g 1 + g 2 + g 3 := by
        intro g
        rw [Fin.sum_univ_four]
      have hone1 : ∀ g : Fin 1 → ℝ, (∑ t : Fin 1, g t) = g 0 := by
        intro g
        have h := Finset.sum_eq_single (a := (0 : Fin 1)) (f := g)
          (fun b _ hb => absurd (Fin.ext (by have := b.isLt; omega)) hb)
          (fun h => absurd (Finset.mem_univ (0 : Fin 1)) h)
        simpa using h
      have hquad : ∀ y : Fin (d * 4 + 1) → ℝ,
          (∑ i : Fin (d * 3 + 1), ((W2.mulVec y) i) ^ 2)
            ≤ 4 * (∑ l : Fin (d * 4 + 1), (y l) ^ 2) := by
        intro y
        have hbnd : ∀ j : Fin d,
            (∑ t : Fin 3, ((W2.mulVec y) (E2 (Sum.inl (j, t)))) ^ 2)
              ≤ 4 * (∑ t : Fin 4, (y (E1 (Sum.inl (j, t)))) ^ 2) := by
          intro j
          rw [hexp3 (fun t => ((W2.mulVec y) (E2 (Sum.inl (j, t)))) ^ 2),
            hexp4 (fun t => (y (E1 (Sum.inl (j, t)))) ^ 2)]
          rw [hr0 j y, hr1 j y, hr2 j y]
          nlinarith [sq_nonneg (y (E1 (Sum.inl (j, (0 : Fin 4))))
              - y (E1 (Sum.inl (j, (2 : Fin 4))))),
            sq_nonneg (y (E1 (Sum.inl (j, (0 : Fin 4))))
              + y (E1 (Sum.inl (j, (1 : Fin 4))))),
            sq_nonneg (y (E1 (Sum.inl (j, (2 : Fin 4))))
              + y (E1 (Sum.inl (j, (3 : Fin 4))))),
            sq_nonneg (y (E1 (Sum.inl (j, (1 : Fin 4))))),
            sq_nonneg (y (E1 (Sum.inl (j, (3 : Fin 4)))))]
        have hcolsum : (∑ l : Fin (d * 4 + 1), (y l) ^ 2)
            = (∑ j : Fin d, ∑ t : Fin 4, (y (E1 (Sum.inl (j, t)))) ^ 2)
              + (y (E1 (Sum.inr (0 : Fin 1)))) ^ 2 := by
          rw [show (∑ l : Fin (d * 4 + 1), (y l) ^ 2)
              = ∑ u : ((Fin d × Fin 4) ⊕ Fin 1), (y (E1 u)) ^ 2 from
            (Equiv.sum_comp E1 (fun l => (y l) ^ 2)).symm]
          rw [hsum_sum]
          congr 1
          · rw [hsum_prod]
          · rw [hone1 (fun b => (y (E1 (Sum.inr b))) ^ 2)]
        have hrowsum : (∑ i : Fin (d * 3 + 1), ((W2.mulVec y) i) ^ 2)
            = (∑ j : Fin d, ∑ t : Fin 3, ((W2.mulVec y) (E2 (Sum.inl (j, t)))) ^ 2)
              + (y (E1 (Sum.inr (0 : Fin 1)))) ^ 2 := by
          rw [show (∑ i : Fin (d * 3 + 1), ((W2.mulVec y) i) ^ 2)
              = ∑ u : ((Fin d × Fin 3) ⊕ Fin 1), ((W2.mulVec y) (E2 u)) ^ 2 from
            (Equiv.sum_comp E2 (fun i => ((W2.mulVec y) i) ^ 2)).symm]
          rw [hsum_sum]
          congr 1
          · rw [hsum_prod]
          · rw [hone1 (fun b => ((W2.mulVec y) (E2 (Sum.inr b))) ^ 2), hrc y]
        rw [hrowsum, hcolsum]
        have hstep : (∑ j : Fin d, ∑ t : Fin 3, ((W2.mulVec y) (E2 (Sum.inl (j, t)))) ^ 2)
            ≤ 4 * (∑ j : Fin d, ∑ t : Fin 4, (y (E1 (Sum.inl (j, t)))) ^ 2) := by
          calc (∑ j : Fin d, ∑ t : Fin 3, ((W2.mulVec y) (E2 (Sum.inl (j, t)))) ^ 2)
              ≤ ∑ j : Fin d, 4 * (∑ t : Fin 4, (y (E1 (Sum.inl (j, t)))) ^ 2) :=
                Finset.sum_le_sum (fun j _ => hbnd j)
            _ = 4 * (∑ j : Fin d, ∑ t : Fin 4, (y (E1 (Sum.inl (j, t)))) ^ 2) := by
                rw [Finset.mul_sum]
        nlinarith [hstep, sq_nonneg (y (E1 (Sum.inr (0 : Fin 1))))]
      refine Real.sSup_le ?_ h2n
      rintro c ⟨I, hI, J, hJ, rfl⟩
      refine Real.sSup_le ?_ h2n
      rintro c' ⟨x, hx, rfl⟩
      rw [← Real.sqrt_sq h2n]
      refine Real.sqrt_le_sqrt ?_
      obtain ⟨z, hz1, hz2⟩ := hrstr (d * 3 + 1) (d * 4 + 1) W2 J x
      have hrw : (∑ i : ↥I, (∑ j : ↥J,
            W2 (i : Fin (d * 3 + 1)) (j : Fin (d * 4 + 1)) * x j) ^ 2)
          = ∑ i : ↥I, ((W2.mulVec z) (i : Fin (d * 3 + 1))) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro i _
        show (∑ j : ↥J, W2 (i : Fin (d * 3 + 1)) (j : Fin (d * 4 + 1)) * x j) ^ 2
          = ((W2.mulVec z) (i : Fin (d * 3 + 1))) ^ 2
        rw [← hz1 (i : Fin (d * 3 + 1))]
        show (∑ l : Fin (d * 4 + 1), W2 (i : Fin (d * 3 + 1)) l * z l) ^ 2
          = ((W2.mulVec z) (i : Fin (d * 3 + 1))) ^ 2
        rfl
      show (∑ i : ↥I, (∑ j : ↥J,
            W2 (i : Fin (d * 3 + 1)) (j : Fin (d * 4 + 1)) * x j) ^ 2) ≤ 2 ^ 2
      rw [hrw]
      calc (∑ i : ↥I, ((W2.mulVec z) (i : Fin (d * 3 + 1))) ^ 2)
          ≤ ∑ i : Fin (d * 3 + 1), ((W2.mulVec z) i) ^ 2 := hsub_le (d * 3 + 1) I (W2.mulVec z)
        _ ≤ 4 * (∑ l : Fin (d * 4 + 1), (z l) ^ 2) := hquad z
        _ = 4 * 1 := by rw [hz2, hx]
        _ = 2 ^ 2 := by norm_num
    have h3 : ssnpNorm {(Finset.univ : Finset (Fin (d + u)))} (admissibleIdx W2 b2) W3
        ≤ Real.sqrt (((d + u : ℕ) : ℝ)) := by
      refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
      rintro c ⟨I, hI, J, hJ, rfl⟩
      rw [Finset.mem_singleton] at hI
      subst hI
      refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
      rintro c' ⟨x, hx, rfl⟩
      refine Real.sqrt_le_sqrt ?_
      have hrow : ∀ (i : Fin (d + u)) (j : Fin (d * 3 + 1)),
          W3 i j = if j = sel (e.symm i) then (1:ℝ) else 0 := by
        intro i j
        simp only [W3, Matrix.of_apply]
      have hone : ∀ i : ↥(Finset.univ : Finset (Fin (d + u))),
          (∑ j : ↥J, (W3 (i : Fin (d + u)) (j : Fin (d * 3 + 1))) ^ 2) ≤ 1 := by
        intro i
        by_cases hmem : sel (e.symm (i : Fin (d + u))) ∈ J
        · have h := Finset.sum_eq_single
            (a := (⟨sel (e.symm (i : Fin (d + u))), hmem⟩ : ↥J))
            (f := fun j : ↥J => (W3 (i : Fin (d + u)) (j : Fin (d * 3 + 1))) ^ 2)
            (fun b _ hb => by
              have hne : (b : Fin (d * 3 + 1)) ≠ sel (e.symm (i : Fin (d + u))) :=
                fun hh => hb (Subtype.ext hh)
              show W3 (i : Fin (d + u)) (b : Fin (d * 3 + 1)) ^ 2 = 0
              rw [hrow]
              split_ifs with hc
              · exact absurd hc hne
              · norm_num)
            (fun hh => absurd (Finset.mem_univ _) hh)
          have h' : (∑ j : ↥J, (W3 (i : Fin (d + u)) (j : Fin (d * 3 + 1))) ^ 2)
              = W3 (i : Fin (d + u)) (sel (e.symm (i : Fin (d + u)))) ^ 2 := by
            simpa using h
          rw [h']
          rw [hrow]
          split_ifs <;> norm_num
        · have hz : (∑ j : ↥J, (W3 (i : Fin (d + u)) (j : Fin (d * 3 + 1))) ^ 2) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro j _
            have hne : (j : Fin (d * 3 + 1)) ≠ sel (e.symm (i : Fin (d + u))) :=
              fun hh => hmem (hh ▸ j.2)
            show W3 (i : Fin (d + u)) (j : Fin (d * 3 + 1)) ^ 2 = 0
            rw [hrow]
            simp [hne]
          rw [hz]
          norm_num
      calc (∑ i : ↥(Finset.univ : Finset (Fin (d + u))),
            (∑ j : ↥J, W3 (i : Fin (d + u)) (j : Fin (d * 3 + 1)) * x j) ^ 2)
          ≤ ∑ i : ↥(Finset.univ : Finset (Fin (d + u))), (1:ℝ) := by
            refine Finset.sum_le_sum ?_
            intro i _
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ↥J)
              (fun j : ↥J => W3 (i : Fin (d + u)) (j : Fin (d * 3 + 1))) (fun j : ↥J => x j)
            refine le_trans hcs ?_
            rw [hx, mul_one]
            exact hone i
        _ = ((d + u : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_univ,
              Fintype.card_fin]
            simp
    have h12 : ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin d))} W1 *
        ssnpNorm (admissibleIdx W2 b2) (admissibleIdx W1 b1) W2 ≤ (2 * (K:ℝ)) * 2 :=
      mul_le_mul h1 h2 hb2 (by linarith)
    refine ⟨⟨d * 4 + 1, d * 3 + 1, W1, b1, W2, b2, W3, b3⟩, hwidth, heval, hrange, ?_⟩
    calc ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin d))} W1 *
          ssnpNorm (admissibleIdx W2 b2) (admissibleIdx W1 b1) W2 *
          ssnpNorm {(Finset.univ : Finset (Fin (d + u)))} (admissibleIdx W2 b2) W3
        ≤ ((2 * (K:ℝ)) * 2) * Real.sqrt (((d + u : ℕ) : ℝ)) :=
          mul_le_mul h12 h3 hb3 (by linarith)
      _ = 4 * Real.sqrt (((d + u : ℕ) : ℝ)) * (K:ℝ) := by ring
  /- @proof-region region.target-node.session.93d81ff61ba0beca end -/

end Statlib.Imported

