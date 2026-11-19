import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2394067041_3efa24df : ∀ (k n S : ℕ) (hk : k ≤ S) (Theta0 : SSNN)
    (hdepth0 : Theta0.depth = 2) (hdim0_k : Theta0.dim 0 = k) (hdim3_k : Theta0.dim 3 = k)
    (hdim1_bound : Theta0.dim 1 ≤ k + n + 2) (hdim2_bound : Theta0.dim 2 ≤ k + 1),
    ∃ (Theta : SSNN) (depth_eq : Theta.depth = 2) (dim0_eq : Theta.dim 0 = S)
      (dim1_eq : Theta.dim 1 = Theta0.dim 1 + (S - k))
      (dim2_eq : Theta.dim 2 = Theta0.dim 2 + (S - k))
      (dim3_eq : Theta.dim 3 = S),
      (∀ j : ℕ, j ≤ 3 → Theta.dim j ≤ max S (S + n + 2)) ∧
        ∀ (a : Fin k → ℝ) (w : Fin (S - k) → ℝ), (∀ i : Fin (S - k), 0 ≤ w i) →
          (fun i : Fin S =>
              Theta.eval (fun j : Fin (Theta.dim 0) =>
                  Fin.append a w
                    (Fin.cast (by rw [dim0_eq]; exact (Nat.add_sub_of_le hk).symm) j))
                (Fin.cast (by rw [depth_eq]; exact dim3_eq.symm) i)) =
            (fun i : Fin S =>
              Fin.append (Theta0.eval (fun j : Fin (Theta0.dim 0) => a (Fin.cast hdim0_k j))) w
                (Fin.cast (by
                  have hout : Theta0.dim (Theta0.depth + 1) = k := by
                    rw [hdepth0]; exact hdim3_k
                  rw [hout]; exact (Nat.add_sub_of_le hk).symm) i)) := by
  /- @proof-region region.target-node.session.ddf19312e1601288 begin -/
  intro k n S hk Theta0 hdepth0 hdim0_k hdim3_k hdim1_bound hdim2_bound
  obtain ⟨d0, D, W, B⟩ := Theta0
  have hd0 : d0 = 2 := hdepth0
  subst hd0
  let dimFun : ℕ → ℕ := fun j =>
    match j with
    | 0 => D 0 + (S - k)
    | 1 => D 1 + (S - k)
    | 2 => D 2 + (S - k)
    | 3 => D 3 + (S - k)
    | _ => 0
  let mkLayer : ∀ (P Q M : ℕ), (Fin Q → Fin P → ℝ) → (Fin Q → ℝ) → (Fin (Q + M) → Fin (P + M) → ℝ) :=
    fun P Q M Wd Bd => fun i =>
      Fin.append
        (fun i' : Fin Q => Fin.append (fun q' : Fin P => Wd i' q') (fun _ : Fin M => (0 : ℝ)))
        (fun i'' : Fin M =>
          Fin.append (fun _ : Fin P => (0 : ℝ))
            (fun q'' : Fin M => if i'' = q'' then (1 : ℝ) else 0)) i
  let mkBias : ∀ (Q M : ℕ), (Fin Q → ℝ) → (Fin (Q + M) → ℝ) :=
    fun Q M Bd => Fin.append (fun i' : Fin Q => Bd i') (fun _ : Fin M => (0 : ℝ))
  let L0 : Fin (D 1 + (S - k)) → Fin (D 0 + (S - k)) → ℝ := mkLayer (D 0) (D 1) (S - k) (W 0) (B 0)
  let b0 : Fin (D 1 + (S - k)) → ℝ := mkBias (D 1) (S - k) (B 0)
  let L1 : Fin (D 2 + (S - k)) → Fin (D 1 + (S - k)) → ℝ := mkLayer (D 1) (D 2) (S - k) (W 1) (B 1)
  let b1 : Fin (D 2 + (S - k)) → ℝ := mkBias (D 2) (S - k) (B 1)
  let L2 : Fin (D 3 + (S - k)) → Fin (D 2 + (S - k)) → ℝ := mkLayer (D 2) (D 3) (S - k) (W 2) (B 2)
  let b2 : Fin (D 3 + (S - k)) → ℝ := mkBias (D 3) (S - k) (B 2)
  let Theta : SSNN :=
    { depth := 2
      dim := dimFun
      weight := fun j =>
        match j with
        | 0 => L0
        | 1 => L1
        | 2 => L2
        | _ => fun _ _ => (0 : ℝ)
      bias := fun j =>
        match j with
        | 0 => b0
        | 1 => b1
        | 2 => b2
        | _ => fun _ => (0 : ℝ) }
  refine ⟨Theta, rfl, ?_, rfl, rfl, ?_, ?_⟩
  · show D 0 + (S - k) = S
    have hD : D 0 = k := hdim0_k
    rw [hD]
    exact Nat.add_sub_of_le hk
  · show D 3 + (S - k) = S
    have hD : D 3 = k := hdim3_k
    rw [hD]
    exact Nat.add_sub_of_le hk
  · refine ⟨?_, ?_⟩
    · intro j hj
      interval_cases j
      · show D 0 + (S - k) ≤ max S (S + n + 2)
        have hD : D 0 = k := hdim0_k
        have h00 : D 0 + (S - k) = S := by rw [hD]; exact Nat.add_sub_of_le hk
        rw [h00]
        exact le_max_left S (S + n + 2)
      · show D 1 + (S - k) ≤ max S (S + n + 2)
        have hb : D 1 ≤ k + n + 2 := hdim1_bound
        refine le_trans ?_ (le_max_right S (S + n + 2))
        omega
      · show D 2 + (S - k) ≤ max S (S + n + 2)
        have hb : D 2 ≤ k + 1 := hdim2_bound
        refine le_trans ?_ (le_max_right S (S + n + 2))
        omega
      · show D 3 + (S - k) ≤ max S (S + n + 2)
        have hD : D 3 = k := hdim3_k
        have h33 : D 3 + (S - k) = S := by rw [hD]; exact Nat.add_sub_of_le hk
        rw [h33]
        exact le_max_left S (S + n + 2)
    · intro a w hw
      let T0 : SSNN := ⟨2, D, W, B⟩
      have castval : ∀ {p q : ℕ} (h : p = q) (x : Fin p), (Fin.cast h x).val = x.val := by
        intro p q h x
        cases h
        rfl
      have castAdd_val : ∀ {p q : ℕ} (i : Fin p), (Fin.castAdd q i).val = i.val := by
        intro p q i
        rfl
      have natAdd_val : ∀ {p q : ℕ} (j : Fin q), (Fin.natAdd p j).val = p + j.val := by
        intro p q j
        rfl
      have appL : ∀ {α : Type} {p q : ℕ} (F : Fin p → α) (G : Fin q → α) (i : Fin p),
          Fin.append F G (Fin.castAdd q i) = F i := by
        intro α p q F G i
        first
          | rfl
          | simp
          | simp [Fin.append]
      have appR : ∀ {α : Type} {p q : ℕ} (F : Fin p → α) (G : Fin q → α) (j : Fin q),
          Fin.append F G (Fin.natAdd p j) = G j := by
        intro α p q F G j
        first
          | rfl
          | simp
          | simp [Fin.append]
      have hL0 : L0 = mkLayer (D 0) (D 1) (S - k) (W 0) (B 0) := rfl
      have hL1 : L1 = mkLayer (D 1) (D 2) (S - k) (W 1) (B 1) := rfl
      have hL2 : L2 = mkLayer (D 2) (D 3) (S - k) (W 2) (B 2) := rfl
      have rowA : ∀ (P Q M : ℕ) (Wd : Fin Q → Fin P → ℝ) (Bd : Fin Q → ℝ) (i' : Fin Q) (q : Fin P),
          mkLayer P Q M Wd Bd (Fin.castAdd M i') (Fin.castAdd M q) = Wd i' q := by
        intro P Q M Wd Bd i' q
        simp only [mkLayer, appL]
      have rowAZ : ∀ (P Q M : ℕ) (Wd : Fin Q → Fin P → ℝ) (Bd : Fin Q → ℝ) (i' : Fin Q) (q : Fin M),
          mkLayer P Q M Wd Bd (Fin.castAdd M i') (Fin.natAdd P q) = 0 := by
        intro P Q M Wd Bd i' q
        simp only [mkLayer, appL, appR]
      have rowC : ∀ (P Q M : ℕ) (Wd : Fin Q → Fin P → ℝ) (Bd : Fin Q → ℝ) (i'' : Fin M) (q : Fin M),
          mkLayer P Q M Wd Bd (Fin.natAdd Q i'') (Fin.natAdd P q) = if i'' = q then (1 : ℝ) else 0 := by
        intro P Q M Wd Bd i'' q
        simp only [mkLayer, appR]
      have rowCZ : ∀ (P Q M : ℕ) (Wd : Fin Q → Fin P → ℝ) (Bd : Fin Q → ℝ) (i'' : Fin M) (q : Fin P),
          mkLayer P Q M Wd Bd (Fin.natAdd Q i'') (Fin.castAdd M q) = 0 := by
        intro P Q M Wd Bd i'' q
        simp only [mkLayer, appR, appL]
      have biasA : ∀ (Q M : ℕ) (Bd : Fin Q → ℝ) (i' : Fin Q), mkBias Q M Bd (Fin.castAdd M i') = Bd i' := by
        intro Q M Bd i'
        simp only [mkBias, appL]
      have biasC : ∀ (Q M : ℕ) (Bd : Fin Q → ℝ) (i'' : Fin M), mkBias Q M Bd (Fin.natAdd Q i'') = 0 := by
        intro Q M Bd i''
        simp only [mkBias, appR]
      have key : ∀ (e0 : Theta.dim 0 = k + (S - k)) (e1 : S = Theta.dim (Theta.depth + 1))
          (e2 : S = T0.dim (T0.depth + 1) + (S - k))
          (a : Fin k → ℝ) (w : Fin (S - k) → ℝ), (∀ i, 0 ≤ w i) →
          (fun i : Fin S => Theta.eval (fun j : Fin (Theta.dim 0) => Fin.append a w (Fin.cast e0 j)) (Fin.cast e1 i))
            = (fun i : Fin S => Fin.append (T0.eval (fun j : Fin (T0.dim 0) => a (Fin.cast hdim0_k j))) w (Fin.cast e2 i)) := by
        intro e0 e1 e2 a w hw
        funext i
        let x : Fin (Theta.dim 0) → ℝ := fun j => Fin.append a w (Fin.cast e0 j)
        let a' : Fin (T0.dim 0) → ℝ := fun j => a (Fin.cast hdim0_k j)
        change Theta.eval x (Fin.cast e1 i) = Fin.append (T0.eval a') w (Fin.cast e2 i)
        have xA : ∀ q : Fin (D 0), x (Fin.castAdd (S - k) q) = a' q := by
          intro q
          show Fin.append a w (Fin.cast e0 (Fin.castAdd (S - k) q)) = a (Fin.cast hdim0_k q)
          have hq : Fin.cast e0 (Fin.castAdd (S - k) q) = Fin.castAdd (S - k) (Fin.cast hdim0_k q) := by
            apply Fin.ext
            calc (Fin.cast e0 (Fin.castAdd (S - k) q)).val
                = (Fin.castAdd (S - k) q).val := castval e0 (Fin.castAdd (S - k) q)
              _ = q.val := castAdd_val q
              _ = (Fin.cast hdim0_k q).val := (castval hdim0_k q).symm
              _ = (Fin.castAdd (S - k) (Fin.cast hdim0_k q)).val := (castAdd_val (Fin.cast hdim0_k q)).symm
          rw [hq]
          exact appL a w (Fin.cast hdim0_k q)
        have xC : ∀ q : Fin (S - k), x (Fin.natAdd (D 0) q) = w q := by
          intro q
          show Fin.append a w (Fin.cast e0 (Fin.natAdd (D 0) q)) = w q
          have hq : Fin.cast e0 (Fin.natAdd (D 0) q) = Fin.natAdd k q := by
            apply Fin.ext
            have hD : D 0 = k := hdim0_k
            calc (Fin.cast e0 (Fin.natAdd (D 0) q)).val
                = (Fin.natAdd (D 0) q).val := castval e0 (Fin.natAdd (D 0) q)
              _ = D 0 + q.val := natAdd_val q
              _ = k + q.val := by rw [hD]
              _ = (Fin.natAdd k q).val := (natAdd_val q).symm
          rw [hq]
          exact appR a w q
        have h1A : ∀ i' : Fin (D 1), Theta.evalAux 1 x (Fin.castAdd (S - k) i') = T0.evalAux 1 a' i' := by
          intro i'
          show max ((∑ q : Fin (D 0 + (S - k)), L0 (Fin.castAdd (S - k) i') q * x q) + b0 (Fin.castAdd (S - k) i')) 0
              = max ((∑ q : Fin (D 0), W 0 i' q * a' q) + B 0 i') 0
          have hs : (∑ q : Fin (D 0 + (S - k)), L0 (Fin.castAdd (S - k) i') q * x q)
              = ∑ q : Fin (D 0), W 0 i' q * a' q := by
            rw [Fin.sum_univ_add (f := fun q => L0 (Fin.castAdd (S - k) i') q * x q)]
            have h1 : (∑ q : Fin (D 0), L0 (Fin.castAdd (S - k) i') (Fin.castAdd (S - k) q) * x (Fin.castAdd (S - k) q))
                = ∑ q : Fin (D 0), W 0 i' q * a' q := by
              refine Finset.sum_congr rfl (fun q _ => ?_)
              have hrow : L0 (Fin.castAdd (S - k) i') (Fin.castAdd (S - k) q) = W 0 i' q :=
                rowA (D 0) (D 1) (S - k) (W 0) (B 0) i' q
              rw [hrow, xA q]
            have h2 : (∑ q : Fin (S - k), L0 (Fin.castAdd (S - k) i') (Fin.natAdd (D 0) q) * x (Fin.natAdd (D 0) q)) = 0 := by
              refine Finset.sum_eq_zero (fun q _ => ?_)
              have hrow : L0 (Fin.castAdd (S - k) i') (Fin.natAdd (D 0) q) = 0 :=
                rowAZ (D 0) (D 1) (S - k) (W 0) (B 0) i' q
              rw [hrow, zero_mul]
            rw [h1, h2, add_zero]
          have hb : b0 (Fin.castAdd (S - k) i') = B 0 i' := biasA (D 1) (S - k) (B 0) i'
          rw [hs, hb]
        have h1C : ∀ i'' : Fin (S - k), Theta.evalAux 1 x (Fin.natAdd (D 1) i'') = w i'' := by
          intro i''
          show max ((∑ q : Fin (D 0 + (S - k)), L0 (Fin.natAdd (D 1) i'') q * x q) + b0 (Fin.natAdd (D 1) i'')) 0 = w i''
          have hs : (∑ q : Fin (D 0 + (S - k)), L0 (Fin.natAdd (D 1) i'') q * x q) = w i'' := by
            rw [Fin.sum_univ_add (f := fun q => L0 (Fin.natAdd (D 1) i'') q * x q)]
            have h1 : (∑ q : Fin (D 0), L0 (Fin.natAdd (D 1) i'') (Fin.castAdd (S - k) q) * x (Fin.castAdd (S - k) q)) = 0 := by
              refine Finset.sum_eq_zero (fun q _ => ?_)
              have hrow : L0 (Fin.natAdd (D 1) i'') (Fin.castAdd (S - k) q) = 0 :=
                rowCZ (D 0) (D 1) (S - k) (W 0) (B 0) i'' q
              rw [hrow, zero_mul]
            have h2 : (∑ q : Fin (S - k), L0 (Fin.natAdd (D 1) i'') (Fin.natAdd (D 0) q) * x (Fin.natAdd (D 0) q)) = w i'' := by
              have hstep : ∀ q : Fin (S - k), L0 (Fin.natAdd (D 1) i'') (Fin.natAdd (D 0) q) * x (Fin.natAdd (D 0) q)
                  = if i'' = q then w q else 0 := by
                intro q
                have hrow : L0 (Fin.natAdd (D 1) i'') (Fin.natAdd (D 0) q) = if i'' = q then (1 : ℝ) else 0 :=
                  rowC (D 0) (D 1) (S - k) (W 0) (B 0) i'' q
                rw [hrow, xC q]
                by_cases hq : i'' = q
                · rw [if_pos hq, if_pos hq, one_mul]
                · rw [if_neg hq, if_neg hq, zero_mul]
              rw [Finset.sum_congr rfl (fun q _ => hstep q), Finset.sum_ite_eq]
              simp
            rw [h1, h2, zero_add]
          have hb : b0 (Fin.natAdd (D 1) i'') = 0 := biasC (D 1) (S - k) (B 0) i''
          rw [hs, hb, add_zero]
          exact max_eq_left (hw i'')
        have h2A : ∀ i' : Fin (D 2), Theta.evalAux 2 x (Fin.castAdd (S - k) i') = T0.evalAux 2 a' i' := by
          intro i'
          show max ((∑ q : Fin (D 1 + (S - k)), L1 (Fin.castAdd (S - k) i') q * Theta.evalAux 1 x q) + b1 (Fin.castAdd (S - k) i')) 0
              = max ((∑ q : Fin (D 1), W 1 i' q * T0.evalAux 1 a' q) + B 1 i') 0
          have hs : (∑ q : Fin (D 1 + (S - k)), L1 (Fin.castAdd (S - k) i') q * Theta.evalAux 1 x q)
              = ∑ q : Fin (D 1), W 1 i' q * T0.evalAux 1 a' q := by
            rw [Fin.sum_univ_add (f := fun q => L1 (Fin.castAdd (S - k) i') q * Theta.evalAux 1 x q)]
            have h1 : (∑ q : Fin (D 1), L1 (Fin.castAdd (S - k) i') (Fin.castAdd (S - k) q) * Theta.evalAux 1 x (Fin.castAdd (S - k) q))
                = ∑ q : Fin (D 1), W 1 i' q * T0.evalAux 1 a' q := by
              refine Finset.sum_congr rfl (fun q _ => ?_)
              have hrow : L1 (Fin.castAdd (S - k) i') (Fin.castAdd (S - k) q) = W 1 i' q :=
                rowA (D 1) (D 2) (S - k) (W 1) (B 1) i' q
              rw [hrow, h1A q]
            have h2 : (∑ q : Fin (S - k), L1 (Fin.castAdd (S - k) i') (Fin.natAdd (D 1) q) * Theta.evalAux 1 x (Fin.natAdd (D 1) q)) = 0 := by
              refine Finset.sum_eq_zero (fun q _ => ?_)
              have hrow : L1 (Fin.castAdd (S - k) i') (Fin.natAdd (D 1) q) = 0 :=
                rowAZ (D 1) (D 2) (S - k) (W 1) (B 1) i' q
              rw [hrow, zero_mul]
            rw [h1, h2, add_zero]
          have hb : b1 (Fin.castAdd (S - k) i') = B 1 i' := biasA (D 2) (S - k) (B 1) i'
          rw [hs, hb]
        have h2C : ∀ i'' : Fin (S - k), Theta.evalAux 2 x (Fin.natAdd (D 2) i'') = w i'' := by
          intro i''
          show max ((∑ q : Fin (D 1 + (S - k)), L1 (Fin.natAdd (D 2) i'') q * Theta.evalAux 1 x q) + b1 (Fin.natAdd (D 2) i'')) 0 = w i''
          have hs : (∑ q : Fin (D 1 + (S - k)), L1 (Fin.natAdd (D 2) i'') q * Theta.evalAux 1 x q) = w i'' := by
            rw [Fin.sum_univ_add (f := fun q => L1 (Fin.natAdd (D 2) i'') q * Theta.evalAux 1 x q)]
            have h1 : (∑ q : Fin (D 1), L1 (Fin.natAdd (D 2) i'') (Fin.castAdd (S - k) q) * Theta.evalAux 1 x (Fin.castAdd (S - k) q)) = 0 := by
              refine Finset.sum_eq_zero (fun q _ => ?_)
              have hrow : L1 (Fin.natAdd (D 2) i'') (Fin.castAdd (S - k) q) = 0 :=
                rowCZ (D 1) (D 2) (S - k) (W 1) (B 1) i'' q
              rw [hrow, zero_mul]
            have h2 : (∑ q : Fin (S - k), L1 (Fin.natAdd (D 2) i'') (Fin.natAdd (D 1) q) * Theta.evalAux 1 x (Fin.natAdd (D 1) q)) = w i'' := by
              have hstep : ∀ q : Fin (S - k), L1 (Fin.natAdd (D 2) i'') (Fin.natAdd (D 1) q) * Theta.evalAux 1 x (Fin.natAdd (D 1) q)
                  = if i'' = q then w q else 0 := by
                intro q
                have hrow : L1 (Fin.natAdd (D 2) i'') (Fin.natAdd (D 1) q) = if i'' = q then (1 : ℝ) else 0 :=
                  rowC (D 1) (D 2) (S - k) (W 1) (B 1) i'' q
                rw [hrow, h1C q]
                by_cases hq : i'' = q
                · rw [if_pos hq, if_pos hq, one_mul]
                · rw [if_neg hq, if_neg hq, zero_mul]
              rw [Finset.sum_congr rfl (fun q _ => hstep q), Finset.sum_ite_eq]
              simp
            rw [h1, h2, zero_add]
          have hb : b1 (Fin.natAdd (D 2) i'') = 0 := biasC (D 2) (S - k) (B 1) i''
          rw [hs, hb, add_zero]
          exact max_eq_left (hw i'')
        have h3A : ∀ i' : Fin (D 3), Theta.evalAux 3 x (Fin.castAdd (S - k) i') = T0.evalAux 3 a' i' := by
          intro i'
          show (∑ q : Fin (D 2 + (S - k)), L2 (Fin.castAdd (S - k) i') q * Theta.evalAux 2 x q) + b2 (Fin.castAdd (S - k) i')
              = (∑ q : Fin (D 2), W 2 i' q * T0.evalAux 2 a' q) + B 2 i'
          have hs : (∑ q : Fin (D 2 + (S - k)), L2 (Fin.castAdd (S - k) i') q * Theta.evalAux 2 x q)
              = ∑ q : Fin (D 2), W 2 i' q * T0.evalAux 2 a' q := by
            rw [Fin.sum_univ_add (f := fun q => L2 (Fin.castAdd (S - k) i') q * Theta.evalAux 2 x q)]
            have h1 : (∑ q : Fin (D 2), L2 (Fin.castAdd (S - k) i') (Fin.castAdd (S - k) q) * Theta.evalAux 2 x (Fin.castAdd (S - k) q))
                = ∑ q : Fin (D 2), W 2 i' q * T0.evalAux 2 a' q := by
              refine Finset.sum_congr rfl (fun q _ => ?_)
              have hrow : L2 (Fin.castAdd (S - k) i') (Fin.castAdd (S - k) q) = W 2 i' q :=
                rowA (D 2) (D 3) (S - k) (W 2) (B 2) i' q
              rw [hrow, h2A q]
            have h2 : (∑ q : Fin (S - k), L2 (Fin.castAdd (S - k) i') (Fin.natAdd (D 2) q) * Theta.evalAux 2 x (Fin.natAdd (D 2) q)) = 0 := by
              refine Finset.sum_eq_zero (fun q _ => ?_)
              have hrow : L2 (Fin.castAdd (S - k) i') (Fin.natAdd (D 2) q) = 0 :=
                rowAZ (D 2) (D 3) (S - k) (W 2) (B 2) i' q
              rw [hrow, zero_mul]
            rw [h1, h2, add_zero]
          have hb : b2 (Fin.castAdd (S - k) i') = B 2 i' := biasA (D 3) (S - k) (B 2) i'
          rw [hs, hb]
        have h3C : ∀ i'' : Fin (S - k), Theta.evalAux 3 x (Fin.natAdd (D 3) i'') = w i'' := by
          intro i''
          show (∑ q : Fin (D 2 + (S - k)), L2 (Fin.natAdd (D 3) i'') q * Theta.evalAux 2 x q) + b2 (Fin.natAdd (D 3) i'') = w i''
          have hs : (∑ q : Fin (D 2 + (S - k)), L2 (Fin.natAdd (D 3) i'') q * Theta.evalAux 2 x q) = w i'' := by
            rw [Fin.sum_univ_add (f := fun q => L2 (Fin.natAdd (D 3) i'') q * Theta.evalAux 2 x q)]
            have h1 : (∑ q : Fin (D 2), L2 (Fin.natAdd (D 3) i'') (Fin.castAdd (S - k) q) * Theta.evalAux 2 x (Fin.castAdd (S - k) q)) = 0 := by
              refine Finset.sum_eq_zero (fun q _ => ?_)
              have hrow : L2 (Fin.natAdd (D 3) i'') (Fin.castAdd (S - k) q) = 0 :=
                rowCZ (D 2) (D 3) (S - k) (W 2) (B 2) i'' q
              rw [hrow, zero_mul]
            have h2 : (∑ q : Fin (S - k), L2 (Fin.natAdd (D 3) i'') (Fin.natAdd (D 2) q) * Theta.evalAux 2 x (Fin.natAdd (D 2) q)) = w i'' := by
              have hstep : ∀ q : Fin (S - k), L2 (Fin.natAdd (D 3) i'') (Fin.natAdd (D 2) q) * Theta.evalAux 2 x (Fin.natAdd (D 2) q)
                  = if i'' = q then w q else 0 := by
                intro q
                have hrow : L2 (Fin.natAdd (D 3) i'') (Fin.natAdd (D 2) q) = if i'' = q then (1 : ℝ) else 0 :=
                  rowC (D 2) (D 3) (S - k) (W 2) (B 2) i'' q
                rw [hrow, h2C q]
                by_cases hq : i'' = q
                · rw [if_pos hq, if_pos hq, one_mul]
                · rw [if_neg hq, if_neg hq, zero_mul]
              rw [Finset.sum_congr rfl (fun q _ => hstep q), Finset.sum_ite_eq]
              simp
            rw [h1, h2, zero_add]
          have hb : b2 (Fin.natAdd (D 3) i'') = 0 := biasC (D 3) (S - k) (B 2) i''
          rw [hs, hb, add_zero]
        have key2 : ∀ y : Fin (D 3 + (S - k)), Theta.evalAux 3 x y = Fin.append (T0.eval a') w y := by
          intro y
          refine Fin.addCases (m := D 3) (n := S - k) ?_ ?_ y
          · intro i'
            rw [h3A i']
            exact (appL (T0.eval a') w i').symm
          · intro i''
            rw [h3C i'']
            exact (appR (T0.eval a') w i'').symm
        have hgoal : Theta.eval x (Fin.cast e1 i) = Fin.append (T0.eval a') w (Fin.cast e1 i) := key2 (Fin.cast e1 i)
        rw [hgoal]
      exact key _ _ _ a w hw
  /- @proof-region region.target-node.session.ddf19312e1601288 end -/

end
end Statlib.Imported

