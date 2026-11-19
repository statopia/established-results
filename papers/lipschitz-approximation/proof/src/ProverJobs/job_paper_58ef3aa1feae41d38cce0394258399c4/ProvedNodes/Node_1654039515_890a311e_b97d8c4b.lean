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
theorem statopia_math_node_1654039515_890a311e : ∀ (W n m : ℕ) (Θs Ψ : SSNN) (D0 : ℕ)
    (hd : Θs.depth = D0) (h0 : Θs.dim 0 = n) (ho : Θs.dim (D0 + 1) = m)
    (hi : Ψ.dim 0 = m)
    (hws : ∀ j, j ≤ D0 + 1 → Θs.dim j ≤ W)
    (hwΨ : ∀ j, j ≤ Ψ.depth + 1 → Ψ.dim j ≤ W),
    ∃ (Θ : SSNN) (hdepth : Θ.depth = D0 + Ψ.depth) (hin : Θ.dim 0 = n)
      (hout : Θ.dim (Θ.depth + 1) = Ψ.dim (Ψ.depth + 1)),
      (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ W) ∧
        ∀ (x : Fin n → ℝ) (i : Fin (Ψ.dim (Ψ.depth + 1))),
          Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm i) =
            Ψ.eval (fun q : Fin (Ψ.dim 0) =>
              Θs.eval (fun j : Fin (Θs.dim 0) => x (Fin.cast h0 j))
                (Fin.cast (hi.trans (((congrArg (fun t => Θs.dim (t + 1)) hd).trans ho).symm)) q)) i := by
  /- @proof-region region.target-node.session.77057460ea1f7060 begin -/
  classical
  intro W n m Θs Ψ D0 hd h0 ho hi hws hwΨ
  set d : ℕ → ℕ := fun j => if j ≤ D0 then Θs.dim j else Ψ.dim (j - D0) with hddef
  have hdle : ∀ j, j ≤ D0 → d j = Θs.dim j := by
    intro j hj
    simp only [hddef]
    rw [if_pos hj]
  have hdgt : ∀ j, D0 < j → d j = Ψ.dim (j - D0) := by
    intro j hj
    simp only [hddef]
    rw [if_neg (by omega)]
  have hd1 : d (D0 + 1) = Ψ.dim 1 := by
    rw [hdgt (D0 + 1) (by omega)]
    congr 1
    omega
  have hda : ∀ j, j = D0 → d j = Θs.dim D0 := by
    intro j hj
    rw [hj]
    exact hdle D0 (le_refl D0)
  have hd1' : ∀ j, j = D0 → d (j + 1) = Ψ.dim 1 := by
    intro j hj
    rw [hj]
    exact hd1
  have hgt1 : ∀ j, D0 < j → d (j + 1) = Ψ.dim ((j - D0) + 1) := by
    intro j hj
    rw [hdgt (j + 1) (by omega)]
    congr 1
    omega
  set wlt : ∀ (j : ℕ), j < D0 → Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ :=
    (fun j hj i q => Θs.weight j (Fin.cast (hdle (j + 1) (by omega)) i) (Fin.cast (hdle j (by omega)) q)) with hwltdef
  set weq : ∀ (j : ℕ), j = D0 → Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ :=
    (fun j hj i q => ∑ p : Fin (Ψ.dim 0),
      Ψ.weight 0 (Fin.cast (hd1' j hj) i) p * Θs.weight D0 (Fin.cast (hi.trans ho.symm) p) (Fin.cast (hda j hj) q)) with hweqdef
  set wgt : ∀ (j : ℕ), D0 < j → Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ :=
    (fun j hj i q => Ψ.weight (j - D0) (Fin.cast (hgt1 j hj) i) (Fin.cast (hdgt j hj) q)) with hwgtdef
  set blt : ∀ (j : ℕ), j < D0 → Fin (d (j + 1)) → ℝ :=
    (fun j hj i => Θs.bias j (Fin.cast (hdle (j + 1) (by omega)) i)) with hbltdef
  set beq : ∀ (j : ℕ), j = D0 → Fin (d (j + 1)) → ℝ :=
    (fun j hj i => (∑ p : Fin (Ψ.dim 0),
      Ψ.weight 0 (Fin.cast (hd1' j hj) i) p * Θs.bias D0 (Fin.cast (hi.trans ho.symm) p)) + Ψ.bias 0 (Fin.cast (hd1' j hj) i)) with hbeqdef
  set bgt : ∀ (j : ℕ), D0 < j → Fin (d (j + 1)) → ℝ :=
    (fun j hj i => Ψ.bias (j - D0) (Fin.cast (hgt1 j hj) i)) with hbgtdef
  set wfun : (j : ℕ) → Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ :=
    (fun j => if h : j < D0 then wlt j h else if h2 : j = D0 then weq j h2 else wgt j (by omega)) with hwfdef
  set bfun : (j : ℕ) → Fin (d (j + 1)) → ℝ :=
    (fun j => if h : j < D0 then blt j h else if h2 : j = D0 then beq j h2 else bgt j (by omega)) with hbfdef
  let Θ : SSNN := ⟨D0 + Ψ.depth, d, wfun, bfun⟩
  have weight_lt : ∀ (j : ℕ) (hj : j < D0), Θ.weight j = wlt j hj := by
    intro j hj
    show wfun j = wlt j hj
    simp only [hwfdef]
    rw [dif_pos hj]
  have weight_eq : ∀ (j : ℕ) (hj : j = D0), Θ.weight j = weq j hj := by
    intro j hj
    show wfun j = weq j hj
    simp only [hwfdef]
    rw [dif_neg (by omega), dif_pos hj]
  have weight_gt : ∀ (j : ℕ) (hj : D0 < j), Θ.weight j = wgt j hj := by
    intro j hj
    show wfun j = wgt j hj
    simp only [hwfdef]
    rw [dif_neg (by omega), dif_neg (by omega)]
  have bias_lt : ∀ (j : ℕ) (hj : j < D0), Θ.bias j = blt j hj := by
    intro j hj
    show bfun j = blt j hj
    simp only [hbfdef]
    rw [dif_pos hj]
  have bias_eq : ∀ (j : ℕ) (hj : j = D0), Θ.bias j = beq j hj := by
    intro j hj
    show bfun j = beq j hj
    simp only [hbfdef]
    rw [dif_neg (by omega), dif_pos hj]
  have bias_gt : ∀ (j : ℕ) (hj : D0 < j), Θ.bias j = bgt j hj := by
    intro j hj
    show bfun j = bgt j hj
    simp only [hbfdef]
    rw [dif_neg (by omega), dif_neg (by omega)]
  have hin : Θ.dim 0 = n := (hdle 0 (by omega)).trans h0
  have hout : Θ.dim (Θ.depth + 1) = Ψ.dim (Ψ.depth + 1) := by
    show d (D0 + Ψ.depth + 1) = Ψ.dim (Ψ.depth + 1)
    rw [hdgt (D0 + Ψ.depth + 1) (by omega)]
    congr 1
    omega
  refine ⟨Θ, rfl, hin, hout, ?_, ?_⟩
  · intro j hj
    show d j ≤ W
    by_cases h : j ≤ D0
    · rw [hdle j h]
      exact hws j (by omega)
    · have h2 : D0 < j := by omega
      have hj' : j ≤ D0 + Ψ.depth + 1 := hj
      rw [hdgt j h2]
      exact hwΨ (j - D0) (by omega)
  · intro x i
    have ea : ∀ (N : SSNN) (j : ℕ) (y : Fin (N.dim 0) → ℝ),
        N.evalAux (j + 1) y = fun i =>
          (if j < N.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin (N.dim j), N.weight j i q * N.evalAux j y q) + N.bias j i) :=
      fun N j y => rfl
    have ea0 : ∀ (N : SSNN) (y : Fin (N.dim 0) → ℝ), N.evalAux 0 y = y := fun N y => rfl
    have sum_cast : ∀ {a b : ℕ} (h : a = b) (g : Fin a → ℝ),
        (∑ q : Fin a, g q) = ∑ q : Fin b, g (Fin.cast h.symm q) := by
      intro a b h g
      cases h
      simp
    set X : Fin (Θ.dim 0) → ℝ := fun j => x (Fin.cast hin j) with hXdef
    set Xs : Fin (Θs.dim 0) → ℝ := fun j => x (Fin.cast h0 j) with hXsdef
    have wlt_eq : ∀ (j : ℕ) (hj : j < D0) (r : Fin (d (j + 1))) (q : Fin (d j)),
        wlt j hj r q = Θs.weight j (Fin.cast (hdle (j + 1) (by omega)) r) (Fin.cast (hdle j (by omega)) q) := by
      intro j hj r q
      rw [hwltdef]
    have blt_eq : ∀ (j : ℕ) (hj : j < D0) (r : Fin (d (j + 1))),
        blt j hj r = Θs.bias j (Fin.cast (hdle (j + 1) (by omega)) r) := by
      intro j hj r
      rw [hbltdef]
    have L1 : ∀ (j : ℕ) (hj : j ≤ D0),
        Θ.evalAux j X = fun q => Θs.evalAux j Xs (Fin.cast (hdle j hj) q) := by
      intro j
      induction j with
      | zero =>
        intro hj
        funext q
        show x (Fin.cast hin q) = x (Fin.cast h0 (Fin.cast (hdle 0 hj) q))
        have hq : (Fin.cast hin q : Fin n) = Fin.cast h0 (Fin.cast (hdle 0 hj) q) := Fin.ext rfl
        rw [hq]
      | succ j ih =>
        intro hj
        have hlt : j < D0 := by omega
        have hj' : j ≤ D0 := by omega
        funext q
        show (if j < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q' : Fin (Θ.dim j), Θ.weight j q q' * Θ.evalAux j X q') + Θ.bias j q) =
            (if j < Θs.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q' : Fin (Θs.dim j),
                Θs.weight j (Fin.cast (hdle (j + 1) hj) q) q' * Θs.evalAux j Xs q') +
                Θs.bias j (Fin.cast (hdle (j + 1) hj) q))
        have h1 : j < Θ.depth := by show j < D0 + Ψ.depth; omega
        have h2 : j < Θs.depth := by rw [hd]; omega
        rw [if_pos h1, if_pos h2]
        have inner : (∑ q' : Fin (Θ.dim j), Θ.weight j q q' * Θ.evalAux j X q') + Θ.bias j q =
            (∑ q' : Fin (Θs.dim j),
              Θs.weight j (Fin.cast (hdle (j + 1) hj) q) q' * Θs.evalAux j Xs q') +
              Θs.bias j (Fin.cast (hdle (j + 1) hj) q) := by
          rw [weight_lt j hlt, bias_lt j hlt]
          have hsum : (∑ q' : Fin (d j), wlt j hlt q q' * Θ.evalAux j X q') =
              (∑ q' : Fin (Θs.dim j),
                Θs.weight j (Fin.cast (hdle (j + 1) hj) q) q' * Θs.evalAux j Xs q') := by
            rw [sum_cast (hdle j hj') (fun q' => wlt j hlt q q' * Θ.evalAux j X q')]
            apply Finset.sum_congr rfl
            intro q' _
            rw [wlt_eq j hlt q (Fin.cast (hdle j hj').symm q'), ih hj']
            simp only []
            rfl
          rw [hsum]
        rw [inner]
    have evalAux_congr : ∀ (N : SSNN) {a b : ℕ} (h : a = b) (y : Fin (N.dim 0) → ℝ),
        N.evalAux a y = fun i => N.evalAux b y (Fin.cast (congrArg N.dim h) i) := by
      intro N a b h y
      cases h
      funext i
      rfl
    have hPt : ∀ t, d (D0 + t + 1) = Ψ.dim (t + 1) := by
      intro t
      rw [hdgt (D0 + t + 1) (by omega)]
      congr 1
      omega
    set hΨi : Ψ.dim 0 = Θs.dim (Θs.depth + 1) :=
      hi.trans (((congrArg (fun t => Θs.dim (t + 1)) hd).trans ho).symm) with hΨidef
    set w : Fin (Ψ.dim 0) → ℝ := fun q => Θs.eval Xs (Fin.cast hΨi q) with hwdef
    have hnot : ¬ (D0 < Θs.depth) := by rw [hd]; omega
    have hΘsTop : Θs.eval Xs = fun i =>
        Θs.evalAux (D0 + 1) Xs (Fin.cast (congrArg Θs.dim (by rw [hd] : Θs.depth + 1 = D0 + 1)) i) :=
      evalAux_congr Θs (by rw [hd]) Xs
    have hΘsLayer : ∀ (i : Fin (Θs.dim (D0 + 1))),
        Θs.evalAux (D0 + 1) Xs i =
          (∑ q : Fin (Θs.dim D0), Θs.weight D0 i q * Θs.evalAux D0 Xs q) + Θs.bias D0 i := by
      intro i
      show (if D0 < Θs.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          ((∑ q : Fin (Θs.dim D0), Θs.weight D0 i q * Θs.evalAux D0 Xs q) + Θs.bias D0 i) = _
      rw [if_neg hnot]
    have hw_eval : ∀ (p : Fin (Ψ.dim 0)),
        w p = (∑ q : Fin (Θs.dim D0),
            Θs.weight D0 (Fin.cast (hi.trans ho.symm) p) q * Θs.evalAux D0 Xs q) +
            Θs.bias D0 (Fin.cast (hi.trans ho.symm) p) := by
      intro p
      rw [hwdef, hΘsTop]
      simp only []
      rw [hΘsLayer]
      rfl
    set F : Matrix (Fin (Ψ.dim 0)) (Fin (Θs.dim D0)) ℝ :=
      fun p q => Θs.weight D0 (Fin.cast (hi.trans ho.symm) p) q with hFdef
    set bF : Fin (Ψ.dim 0) → ℝ :=
      fun p => Θs.bias D0 (Fin.cast (hi.trans ho.symm) p) with hbFdef
    have fusion : ∀ (r : Fin (Ψ.dim (0 + 1))) (v : Fin (Θs.dim D0) → ℝ),
        (∑ q : Fin (Θs.dim D0), (∑ p : Fin (Ψ.dim 0), Ψ.weight 0 r p * F p q) * v q) +
          (∑ p : Fin (Ψ.dim 0), Ψ.weight 0 r p * bF p) =
          ∑ p : Fin (Ψ.dim 0), Ψ.weight 0 r p * ((F.mulVec v) p + bF p) := by
      intro r v
      show ((Ψ.weight 0 * F).mulVec v) r + ((Ψ.weight 0).mulVec bF) r =
        ((Ψ.weight 0).mulVec (F.mulVec v + bF)) r
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_add]
      simp only [Pi.add_apply]
    have weight_cast : ∀ {m m' : ℕ} (h : m = m') (i : Fin (Ψ.dim (m + 1))) (q : Fin (Ψ.dim m)),
        Ψ.weight m i q = Ψ.weight m' (Fin.cast (congrArg (fun s => Ψ.dim (s + 1)) h) i) (Fin.cast (congrArg Ψ.dim h) q) := by
      intro m m' h i q
      cases h
      rfl
    have bias_cast : ∀ {m m' : ℕ} (h : m = m') (i : Fin (Ψ.dim (m + 1))),
        Ψ.bias m i = Ψ.bias m' (Fin.cast (congrArg (fun s => Ψ.dim (s + 1)) h) i) := by
      intro m m' h i
      cases h
      rfl
    have weight_gt_param : ∀ (t : ℕ) (hj : D0 < D0 + t + 1),
        Θ.weight (D0 + t + 1) = fun (i : Fin (d (D0 + t + 1 + 1))) (q : Fin (d (D0 + t + 1))) =>
          Ψ.weight (t + 1) (Fin.cast (hPt (t + 1)) i) (Fin.cast (hPt t) q) := by
      intro t hj
      rw [weight_gt (D0 + t + 1) hj]
      simp only [hwgtdef]
      funext i q
      have hm : (D0 + t + 1) - D0 = t + 1 := by omega
      rw [weight_cast hm]
      have hi : (Fin.cast (congrArg (fun s => Ψ.dim (s + 1)) hm) (Fin.cast (hgt1 (D0 + t + 1) hj) i) : Fin (Ψ.dim ((t + 1) + 1)))
          = Fin.cast (hPt (t + 1)) i := Fin.ext rfl
      have hq : (Fin.cast (congrArg Ψ.dim hm) (Fin.cast (hdgt (D0 + t + 1) hj) q) : Fin (Ψ.dim (t + 1)))
          = Fin.cast (hPt t) q := Fin.ext rfl
      rw [hi, hq]
    have bias_gt_param : ∀ (t : ℕ) (hj : D0 < D0 + t + 1),
        Θ.bias (D0 + t + 1) = fun (i : Fin (d (D0 + t + 1 + 1))) =>
          Ψ.bias (t + 1) (Fin.cast (hPt (t + 1)) i) := by
      intro t hj
      rw [bias_gt (D0 + t + 1) hj]
      simp only [hbgtdef]
      funext i
      have hm : (D0 + t + 1) - D0 = t + 1 := by omega
      rw [bias_cast hm]
      have hi : (Fin.cast (congrArg (fun s => Ψ.dim (s + 1)) hm) (Fin.cast (hgt1 (D0 + t + 1) hj) i) : Fin (Ψ.dim ((t + 1) + 1)))
          = Fin.cast (hPt (t + 1)) i := Fin.ext rfl
      rw [hi]
    have hP0 : Θ.evalAux (D0 + 0 + 1) X = fun r => Ψ.evalAux (0 + 1) w (Fin.cast (hPt 0) r) := by
      funext r
      show (if D0 < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin (Θ.dim D0), Θ.weight D0 r q * Θ.evalAux D0 X q) + Θ.bias D0 r) =
          (if 0 < Ψ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ p : Fin (Ψ.dim 0), Ψ.weight 0 (Fin.cast (hPt 0) r) p * w p) + Ψ.bias 0 (Fin.cast (hPt 0) r))
      have hcastq : ∀ q' : Fin (Θs.dim D0),
          Fin.cast (hda D0 rfl) (Fin.cast (hdle D0 le_rfl).symm q') = q' := fun q' => Fin.ext rfl
      have hcastq2 : ∀ q' : Fin (Θs.dim D0),
          Fin.cast (hdle D0 le_rfl) (Fin.cast (hdle D0 le_rfl).symm q') = q' := fun q' => Fin.ext rfl
      have hrow : (Fin.cast (hPt 0) r : Fin (Ψ.dim (0 + 1))) = Fin.cast (hd1' D0 rfl) r := Fin.ext rfl
      have hinner : (∑ q : Fin (Θ.dim D0), Θ.weight D0 r q * Θ.evalAux D0 X q) + Θ.bias D0 r =
          (∑ p : Fin (Ψ.dim 0), Ψ.weight 0 (Fin.cast (hPt 0) r) p * w p) + Ψ.bias 0 (Fin.cast (hPt 0) r) := by
        rw [weight_eq D0 rfl, bias_eq D0 rfl, L1 D0 le_rfl]
        simp only [hweqdef, hbeqdef]
        rw [sum_cast (hdle D0 le_rfl) (fun q => (∑ p : Fin (Ψ.dim 0), Ψ.weight 0 (Fin.cast (hd1' D0 rfl) r) p * Θs.weight D0 (Fin.cast (hi.trans ho.symm) p) (Fin.cast (hda D0 rfl) q)) * Θs.evalAux D0 Xs (Fin.cast (hdle D0 le_rfl) q))]
        simp only [hcastq, hcastq2]
        rw [← add_assoc, fusion (Fin.cast (hd1' D0 rfl) r) (Θs.evalAux D0 Xs)]
        simp only [hw_eval, hrow]
        rfl
      have h1 : (D0 < Θ.depth) ↔ (0 < Ψ.depth) := by
        show (D0 < D0 + Ψ.depth) ↔ (0 < Ψ.depth)
        omega
      have hif : (if D0 < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
          = (if 0 < Ψ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u) := by
        by_cases hΨ : 0 < Ψ.depth
        · rw [if_pos (h1.mpr hΨ), if_pos hΨ]
        · rw [if_neg (fun hc => hΨ (h1.mp hc)), if_neg hΨ]
      rw [hif, hinner]
    have P : ∀ (t : ℕ), Θ.evalAux (D0 + t + 1) X = fun r => Ψ.evalAux (t + 1) w (Fin.cast (hPt t) r) := by
      intro t
      induction t with
      | zero => exact hP0
      | succ t ih =>
        funext r
        show (if D0 + t + 1 < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin (Θ.dim (D0 + t + 1)), Θ.weight (D0 + t + 1) r q * Θ.evalAux (D0 + t + 1) X q) + Θ.bias (D0 + t + 1) r) =
            (if (t + 1) < Ψ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ p : Fin (Ψ.dim (t + 1)), Ψ.weight (t + 1) (Fin.cast (hPt (t + 1)) r) p * Ψ.evalAux (t + 1) w p) + Ψ.bias (t + 1) (Fin.cast (hPt (t + 1)) r))
        have hcq : ∀ p : Fin (Ψ.dim (t + 1)), Fin.cast (hPt t) (Fin.cast (hPt t).symm p) = p :=
          fun p => Fin.ext rfl
        have hsum' : (∑ q : Fin (Θ.dim (D0 + t + 1)), Θ.weight (D0 + t + 1) r q * Θ.evalAux (D0 + t + 1) X q) + Θ.bias (D0 + t + 1) r =
            (∑ p : Fin (Ψ.dim (t + 1)), Ψ.weight (t + 1) (Fin.cast (hPt (t + 1)) r) p * Ψ.evalAux (t + 1) w p) + Ψ.bias (t + 1) (Fin.cast (hPt (t + 1)) r) := by
          rw [weight_gt_param t (by omega), bias_gt_param t (by omega), ih]
          simp only []
          rw [sum_cast (hPt t) (fun q => Ψ.weight (t + 1) (Fin.cast (hPt (t + 1)) r) (Fin.cast (hPt t) q) * Ψ.evalAux (t + 1) w (Fin.cast (hPt t) q))]
          simp only [hcq]
        have h1 : (D0 + t + 1 < Θ.depth) ↔ ((t + 1) < Ψ.depth) := by
          show (D0 + t + 1 < D0 + Ψ.depth) ↔ ((t + 1) < Ψ.depth)
          omega
        have hif : (if D0 + t + 1 < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            = (if (t + 1) < Ψ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u) := by
          by_cases hΨ : (t + 1) < Ψ.depth
          · rw [if_pos (h1.mpr hΨ), if_pos hΨ]
          · rw [if_neg (fun hc => hΨ (h1.mp hc)), if_neg hΨ]
        rw [hif, hsum']
    have hlast : (Fin.cast (hPt Ψ.depth) (Fin.cast hout.symm i) : Fin (Ψ.dim (Ψ.depth + 1))) = i := Fin.ext rfl
    show Θ.evalAux (D0 + Ψ.depth + 1) X (Fin.cast hout.symm i) = Ψ.evalAux (Ψ.depth + 1) w i
    rw [P Ψ.depth]
    simp only []
    rw [hlast]
  /- @proof-region region.target-node.session.77057460ea1f7060 end -/

end
end Statlib.Imported

