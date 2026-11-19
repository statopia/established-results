import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1957021541_ef30e247_597d1af4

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
theorem statopia_math_node_3894018995_d717a934 : ∀ (Theta1 Theta2 : SSNN)
    (hDepth2 : 1 ≤ Theta2.depth)
    (hDim : Theta2.dim 0 = Theta1.dim (Theta1.depth + 1)),
    ∃ (Theta : SSNN) (h0 : Theta.dim 0 = Theta1.dim 0)
      (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
      Theta.depth = Theta1.depth + Theta2.depth ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ Theta1.depth → Theta.dim j = Theta1.dim j) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ Theta2.depth + 1 →
        Theta.dim (Theta1.depth + j) = Theta2.dim j) ∧
      (∀ x : Fin (Theta1.dim 0) → ℝ, ∀ i : Fin (Theta.dim (Theta.depth + 1)),
        Theta.eval (fun k => x (Fin.cast h0 k)) i =
          Theta2.eval (fun k => Theta1.eval x (Fin.cast hDim k)) (Fin.cast hout i)) ∧
      SSNN.splitNormProduct Theta ≤
        SSNN.splitNormProduct Theta1 * SSNN.splitNormProduct Theta2 := by
  /- @proof-region region.target-node.session.33db636e2c10edc4 begin -/
  classical
  intro Theta1 Theta2 hDepth2 hDim
  let dimF : ℕ → ℕ := fun j =>
    if j ≤ Theta1.depth then Theta1.dim j else Theta2.dim (j - Theta1.depth)
  have hdimF : dimF = fun j =>
      if j ≤ Theta1.depth then Theta1.dim j else Theta2.dim (j - Theta1.depth) := rfl
  have hlow : ∀ j, j ≤ Theta1.depth → dimF j = Theta1.dim j := by
    intro j hj
    rw [hdimF]
    exact if_pos hj
  have hup : ∀ k, 1 ≤ k → dimF (Theta1.depth + k) = Theta2.dim k := by
    intro k hk
    have h1 : ¬ (Theta1.depth + k ≤ Theta1.depth) := by omega
    rw [hdimF]
    simp only [if_neg h1]
    congr 1
    omega
  have hge : ∀ j, Theta1.depth < j → dimF j = Theta2.dim (j - Theta1.depth) := by
    intro j hj
    rw [hdimF]
    exact if_neg (by omega)
  have hge' : ∀ j, Theta1.depth < j → dimF (j + 1) = Theta2.dim (j - Theta1.depth + 1) := by
    intro j hj
    rw [hge (j + 1) (by omega)]
    congr 1
    omega
  have hmid_row : dimF (Theta1.depth + 1) = Theta2.dim 1 := hup 1 le_rfl
  have hmid_col : dimF Theta1.depth = Theta1.dim Theta1.depth := hlow _ le_rfl
  let Bmat : Matrix (Fin (Theta2.dim 0)) (Fin (Theta1.dim Theta1.depth)) ℝ :=
    fun p q => Theta1.weight Theta1.depth (Fin.cast hDim p) q
  let weightF : (j : ℕ) → Matrix (Fin (dimF (j + 1))) (Fin (dimF j)) ℝ := fun j =>
    fun i q =>
      if hj : j < Theta1.depth then
        Theta1.weight j (Fin.cast (hlow (j + 1) (by omega)) i) (Fin.cast (hlow j (by omega)) q)
      else if hj2 : j = Theta1.depth then
        (Theta2.weight 0 * Bmat) (Fin.cast (by rw [hj2]; exact hmid_row) i)
          (Fin.cast (by rw [hj2]; exact hmid_col) q)
      else
        Theta2.weight (j - Theta1.depth) (Fin.cast (hge' j (by omega)) i)
          (Fin.cast (hge j (by omega)) q)
  let biasF : (j : ℕ) → Fin (dimF (j + 1)) → ℝ := fun j =>
    fun i =>
      if hj : j < Theta1.depth then
        Theta1.bias j (Fin.cast (hlow (j + 1) (by omega)) i)
      else if hj2 : j = Theta1.depth then
        (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (by rw [hj2]; exact hmid_row) i) p *
          Theta1.bias Theta1.depth (Fin.cast hDim p)) +
          Theta2.bias 0 (Fin.cast (by rw [hj2]; exact hmid_row) i)
      else
        Theta2.bias (j - Theta1.depth) (Fin.cast (hge' j (by omega)) i)
  let Theta : SSNN :=
    { depth := Theta1.depth + Theta2.depth
      dim := dimF
      weight := weightF
      bias := biasF }
  have h0 : Theta.dim 0 = Theta1.dim 0 := hlow 0 (Nat.zero_le _)
  have hdepth : Theta.depth = Theta1.depth + Theta2.depth := rfl
  have hlowdim : ∀ j : ℕ, 1 ≤ j → j ≤ Theta1.depth → Theta.dim j = Theta1.dim j :=
    fun j _ hj => hlow j hj
  have hupdim : ∀ j : ℕ, 1 ≤ j → j ≤ Theta2.depth + 1 →
      Theta.dim (Theta1.depth + j) = Theta2.dim j :=
    fun j hj _ => hup j hj
  have hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1) := by
    have h1 : Theta.dim (Theta.depth + 1) = dimF (Theta1.depth + (Theta2.depth + 1)) := by
      show dimF (Theta1.depth + Theta2.depth + 1) = dimF (Theta1.depth + (Theta2.depth + 1))
      rw [Nat.add_assoc]
    rw [h1, hup (Theta2.depth + 1) (by omega)]
  refine ⟨Theta, h0, hout, hdepth, hlowdim, hupdim, ?_, ?_⟩
  · intro x i
    let z' : Fin (Theta.dim 0) → ℝ := fun k => x (Fin.cast h0 k)
    have hcirr : ∀ {n m : ℕ} (h h' : n = m) (y : Fin n), Fin.cast h y = Fin.cast h' y := by
      intro n m h h' y
      cases h
      cases h'
      rfl
    have hsum_cast : ∀ {n m : ℕ} (h : n = m) (f : Fin n → ℝ),
        (∑ y : Fin n, f y) = ∑ y : Fin m, f (Fin.cast h.symm y) := by
      intro n m h f
      subst h
      simp
    have hunfold : ∀ (P : SSNN) (j : ℕ) (z : Fin (P.dim 0) → ℝ) (y : Fin (P.dim (j + 1))),
        P.evalAux (j + 1) z y =
          (if j < P.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin (P.dim j), P.weight j y q * P.evalAux j z q) + P.bias j y) := by
      intro P j z y
      rfl
    have hcast_cancel : ∀ {n m : ℕ} (h h' : n = m) (y : Fin m),
        Fin.cast h' (Fin.cast h.symm y) = y := by
      intro n m h h' y
      cases h
      cases h'
      simp
    have hW_low : ∀ (j : ℕ) (hj : j < Theta1.depth) (y : Fin (dimF (j + 1))) (q : Fin (dimF j))
        (e1 : dimF (j + 1) = Theta1.dim (j + 1)) (e2 : dimF j = Theta1.dim j),
        Theta.weight j y q = Theta1.weight j (Fin.cast e1 y) (Fin.cast e2 q) := by
      intro j hj y q e1 e2
      simp only [Theta, weightF, dif_pos hj]
    have hb_low : ∀ (j : ℕ) (hj : j < Theta1.depth) (y : Fin (dimF (j + 1)))
        (e1 : dimF (j + 1) = Theta1.dim (j + 1)),
        Theta.bias j y = Theta1.bias j (Fin.cast e1 y) := by
      intro j hj y e1
      simp only [Theta, biasF, dif_pos hj]
    have hLow : ∀ (j : ℕ) (hj : j ≤ Theta1.depth) (y : Fin (dimF j)),
        Theta.evalAux j z' y = Theta1.evalAux j x (Fin.cast (hlow j hj) y) := by
      intro j
      induction j with
      | zero =>
        intro hj y
        show x (Fin.cast h0 y) = x (Fin.cast (hlow 0 hj) y)
        rw [hcirr h0 (hlow 0 hj) y]
      | succ j ih =>
        intro hj y
        have hjr : j < Theta1.depth := by omega
        have hjle : j ≤ Theta1.depth := by omega
        have hjd : j < Theta.depth := by
          show j < Theta1.depth + Theta2.depth
          omega
        rw [hunfold Theta j z' y, hunfold Theta1 j x (Fin.cast (hlow (j + 1) hj) y)]
        rw [if_pos hjd, if_pos hjr]
        have hAB : (∑ q : Fin (Theta.dim j), Theta.weight j y q * Theta.evalAux j z' q)
              + Theta.bias j y
            = (∑ q' : Fin (Theta1.dim j), Theta1.weight j (Fin.cast (hlow (j + 1) hj) y) q' *
                Theta1.evalAux j x q') + Theta1.bias j (Fin.cast (hlow (j + 1) hj) y) := by
          rw [hsum_cast (hlow j hjle)]
          congr 1
          · refine Finset.sum_congr rfl ?_
            intro q' _
            rw [hW_low j hjr y (Fin.cast (hlow j hjle).symm q') (hlow (j + 1) hj) (hlow j hjle)]
            rw [ih hjle (Fin.cast (hlow j hjle).symm q')]
            rw [hcast_cancel (hlow j hjle) (hlow j hjle) q']
          · rw [hb_low j hjr y (hlow (j + 1) hj)]
        rw [hAB]
    let z1 : Fin (Theta2.dim 0) → ℝ := fun k => Theta1.eval x (Fin.cast hDim k)
    have hcast_id : ∀ {m n : ℕ} (h : m = n) (h' : n = m) (y : Fin m),
        Fin.cast h' (Fin.cast h y) = y := by
      intro m n h h' y
      cases h
      cases h'
      simp
    have hW_mid : ∀ (hh : Theta2.dim 1 = dimF (Theta1.depth + 1))
        (e2 : dimF Theta1.depth = Theta1.dim Theta1.depth) (i : Fin (Theta2.dim 1))
        (q : Fin (dimF Theta1.depth)),
        Theta.weight Theta1.depth (Fin.cast hh i) q = (Theta2.weight 0 * Bmat) i (Fin.cast e2 q) := by
      intro hh e2 i q
      simp only [Theta, weightF]
      split_ifs
      · exfalso; omega
      · rw [hcast_id hh _ i, hcirr _ e2 q]
    have hb_mid : ∀ (hh : Theta2.dim 1 = dimF (Theta1.depth + 1)) (i : Fin (Theta2.dim 1)),
        Theta.bias Theta1.depth (Fin.cast hh i)
          = (∑ p : Fin (Theta2.dim 0),
              Theta2.weight 0 i p * Theta1.bias Theta1.depth (Fin.cast hDim p)) + Theta2.bias 0 i := by
      intro hh i
      simp only [Theta, biasF]
      split_ifs
      · exfalso; omega
      · rw [hcast_id hh _ i]
    let E' : Fin (Theta1.dim Theta1.depth) → ℝ := fun q => Theta1.evalAux Theta1.depth x q
    have hz1 : ∀ p : Fin (Theta2.dim 0),
        z1 p = Matrix.mulVec Bmat E' p + Theta1.bias Theta1.depth (Fin.cast hDim p) := by
      intro p
      show Theta1.evalAux (Theta1.depth + 1) x (Fin.cast hDim p)
        = Matrix.mulVec Bmat E' p + Theta1.bias Theta1.depth (Fin.cast hDim p)
      rw [hunfold Theta1 Theta1.depth x (Fin.cast hDim p)]
      rw [if_neg (show ¬ (Theta1.depth < Theta1.depth) from by omega)]
      rfl
    have hHigh0 : ∀ (hh : Theta2.dim 1 = dimF (Theta1.depth + 1)) (i : Fin (Theta2.dim 1)),
        Theta.evalAux (Theta1.depth + 1) z' (Fin.cast hh i) = Theta2.evalAux 1 z1 i := by
      intro hh i
      have hD : Theta1.depth < Theta.depth := by
        show Theta1.depth < Theta1.depth + Theta2.depth
        omega
      rw [hunfold Theta Theta1.depth z' (Fin.cast hh i), hunfold Theta2 0 z1 i]
      rw [if_pos hD, if_pos (show (0:ℕ) < Theta2.depth from by omega)]
      congr 1
      have hA : (∑ q : Fin (Theta.dim Theta1.depth),
            Theta.weight Theta1.depth (Fin.cast hh i) q * Theta.evalAux Theta1.depth z' q)
          = ∑ p : Fin (Theta2.dim 0), Theta2.weight 0 i p * Matrix.mulVec Bmat E' p := by
        have step1 : (∑ q : Fin (Theta.dim Theta1.depth),
            Theta.weight Theta1.depth (Fin.cast hh i) q * Theta.evalAux Theta1.depth z' q)
            = ∑ q : Fin (dimF Theta1.depth),
              ((Theta2.weight 0 * Bmat) i (Fin.cast (hlow Theta1.depth le_rfl) q)) *
                (E' (Fin.cast (hlow Theta1.depth le_rfl) q)) := by
          refine Finset.sum_congr rfl ?_
          intro q _
          rw [hW_mid hh (hlow Theta1.depth le_rfl) i q, hLow Theta1.depth le_rfl q]
        rw [step1, hsum_cast (hlow Theta1.depth le_rfl)]
        have step2 : (∑ q' : Fin (Theta1.dim Theta1.depth),
              ((Theta2.weight 0 * Bmat) i
                  (Fin.cast (hlow Theta1.depth le_rfl) (Fin.cast (hlow Theta1.depth le_rfl).symm q'))) *
                (E' (Fin.cast (hlow Theta1.depth le_rfl) (Fin.cast (hlow Theta1.depth le_rfl).symm q'))))
            = ∑ q' : Fin (Theta1.dim Theta1.depth), ((Theta2.weight 0 * Bmat) i q') * E' q' := by
          refine Finset.sum_congr rfl ?_
          intro q' _
          rw [hcast_cancel (hlow Theta1.depth le_rfl) (hlow Theta1.depth le_rfl) q']
        rw [step2]
        show Matrix.mulVec (Theta2.weight 0 * Bmat) E' i
          = Matrix.mulVec (Theta2.weight 0) (Matrix.mulVec Bmat E') i
        rw [Matrix.mulVec_mulVec]
      have hB : (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 i p * z1 p)
          = (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 i p * Matrix.mulVec Bmat E' p)
            + ∑ p : Fin (Theta2.dim 0),
                Theta2.weight 0 i p * Theta1.bias Theta1.depth (Fin.cast hDim p) := by
        have hpt : ∀ p : Fin (Theta2.dim 0), Theta2.weight 0 i p * z1 p
            = Theta2.weight 0 i p * Matrix.mulVec Bmat E' p
              + Theta2.weight 0 i p * Theta1.bias Theta1.depth (Fin.cast hDim p) := by
          intro p
          rw [hz1 p, mul_add]
        rw [Finset.sum_congr rfl (fun p _ => hpt p), Finset.sum_add_distrib]
      have hz10 : (∑ q : Fin (Theta2.dim 0),
            Theta2.weight 0 i q * Theta2.evalAux 0 z1 q)
          = ∑ q : Fin (Theta2.dim 0), Theta2.weight 0 i q * z1 q :=
        Finset.sum_congr rfl (fun q _ => rfl)
      rw [hz10, hb_mid hh i, hA, hB]
      ring
    have hval_cast : ∀ {n m : ℕ} (h : n = m) (y : Fin n), (Fin.cast h y).val = y.val := by
      intro n m h y
      cases h
      rfl
    have hM_shift : ∀ (a b : ℕ) (hab : a = b)
        (v : Fin (Theta2.dim (a + 1))) (w : Fin (Theta2.dim a))
        (v' : Fin (Theta2.dim (b + 1))) (w' : Fin (Theta2.dim b)),
        v'.val = v.val → w'.val = w.val → Theta2.weight a v w = Theta2.weight b v' w' := by
      intro a b hab v w v' w' hv hw
      cases hab
      rw [Fin.ext hv, Fin.ext hw]
    have hb_shift : ∀ (a b : ℕ) (hab : a = b) (v : Fin (Theta2.dim (a + 1)))
        (v' : Fin (Theta2.dim (b + 1))),
        v'.val = v.val → Theta2.bias a v = Theta2.bias b v' := by
      intro a b hab v v' hv
      cases hab
      rw [Fin.ext hv]
    have hk : ∀ k : ℕ, dimF (Theta1.depth + 1 + k) = Theta2.dim (1 + k) := by
      intro k
      induction k with
      | zero => simpa using hmid_row
      | succ k ih =>
        have h1 := hge' (Theta1.depth + 1 + k) (by omega)
        have h2 : (Theta1.depth + 1 + k) - Theta1.depth + 1 = 1 + (k + 1) := by omega
        rw [h2] at h1
        exact h1
    have hW_high : ∀ (k : ℕ) (hh : Theta2.dim (1 + (k + 1)) = dimF (Theta1.depth + 1 + (k + 1)))
        (i : Fin (Theta2.dim (1 + (k + 1)))) (q : Fin (dimF (Theta1.depth + 1 + k))),
        Theta.weight (Theta1.depth + 1 + k) (Fin.cast hh i) q
          = Theta2.weight (1 + k) i (Fin.cast (hk k) q) := by
      intro k hh i q
      have hsub : (Theta1.depth + 1 + k) - Theta1.depth = 1 + k := by omega
      simp only [Theta, weightF]
      split_ifs with h1 h2
      · exfalso; omega
      · exfalso; omega
      · exact hM_shift _ _ hsub _ _ i (Fin.cast (hk k) q)
          (by rw [hval_cast, hval_cast]) (by rw [hval_cast, hval_cast])
    have hb_high : ∀ (k : ℕ) (hh : Theta2.dim (1 + (k + 1)) = dimF (Theta1.depth + 1 + (k + 1)))
        (i : Fin (Theta2.dim (1 + (k + 1)))),
        Theta.bias (Theta1.depth + 1 + k) (Fin.cast hh i) = Theta2.bias (1 + k) i := by
      intro k hh i
      have hsub : (Theta1.depth + 1 + k) - Theta1.depth = 1 + k := by omega
      simp only [Theta, biasF]
      split_ifs with h1 h2
      · exfalso; omega
      · exfalso; omega
      · exact hb_shift _ _ hsub _ i (by rw [hval_cast, hval_cast])
    have hHigh : ∀ (k : ℕ) (hh : Theta2.dim (1 + k) = dimF (Theta1.depth + 1 + k))
        (i : Fin (Theta2.dim (1 + k))),
        Theta.evalAux (Theta1.depth + 1 + k) z' (Fin.cast hh i) = Theta2.evalAux (1 + k) z1 i := by
      intro k
      induction k with
      | zero =>
        intro hh i
        exact hHigh0 hh i
      | succ k ih =>
        intro hh i
        show Theta.evalAux (Theta1.depth + 1 + k + 1) z' (Fin.cast hh i)
          = Theta2.evalAux (1 + k + 1) z1 i
        rw [hunfold Theta (Theta1.depth + 1 + k) z' (Fin.cast hh i),
          hunfold Theta2 (1 + k) z1 i]
        have hsumeq : (∑ q : Fin (Theta.dim (Theta1.depth + 1 + k)),
              Theta.weight (Theta1.depth + 1 + k) (Fin.cast hh i) q *
                Theta.evalAux (Theta1.depth + 1 + k) z' q)
              + Theta.bias (Theta1.depth + 1 + k) (Fin.cast hh i)
            = (∑ p : Fin (Theta2.dim (1 + k)),
                Theta2.weight (1 + k) i p * Theta2.evalAux (1 + k) z1 p)
              + Theta2.bias (1 + k) i := by
          have step1 : (∑ q : Fin (Theta.dim (Theta1.depth + 1 + k)),
              Theta.weight (Theta1.depth + 1 + k) (Fin.cast hh i) q *
                Theta.evalAux (Theta1.depth + 1 + k) z' q)
              = ∑ q : Fin (dimF (Theta1.depth + 1 + k)),
                  Theta2.weight (1 + k) i (Fin.cast (hk k) q) *
                    Theta2.evalAux (1 + k) z1 (Fin.cast (hk k) q) := by
            refine Finset.sum_congr rfl ?_
            intro q _
            have h1 : Theta.evalAux (Theta1.depth + 1 + k) z' q
                = Theta2.evalAux (1 + k) z1 (Fin.cast (hk k) q) := by
              have h2 := ih (hk k).symm (Fin.cast (hk k) q)
              rwa [hcast_id (hk k) (hk k).symm q] at h2
            rw [hW_high k hh i q, h1]
          rw [step1, hsum_cast (hk k), hb_high k hh i]
          congr 1
        by_cases hc : 1 + k < Theta2.depth
        · have hjd : Theta1.depth + 1 + k < Theta.depth := by
            show Theta1.depth + 1 + k < Theta1.depth + Theta2.depth
            omega
          rw [if_pos hjd, if_pos hc]
          congr 1
        · have hjd : ¬ (Theta1.depth + 1 + k < Theta.depth) := by
            show ¬ (Theta1.depth + 1 + k < Theta1.depth + Theta2.depth)
            omega
          rw [if_neg hjd, if_neg hc]
          congr 1
    have hcastAux : ∀ (P : SSNN) {n m : ℕ} (h : n = m) (z : Fin (P.dim 0) → ℝ)
        (y : Fin (P.dim n)) (e : P.dim n = P.dim m),
        P.evalAux n z y = P.evalAux m z (Fin.cast e y) := by
      intro P n m h z y e
      subst h
      rw [show Fin.cast e y = y from Fin.ext (by rw [hval_cast])]
    have h1 : Theta.depth + 1 = Theta1.depth + 1 + Theta2.depth := by
      show Theta1.depth + Theta2.depth + 1 = Theta1.depth + 1 + Theta2.depth
      omega
    have h1e : Theta.dim (Theta.depth + 1) = Theta.dim (Theta1.depth + 1 + Theta2.depth) := by
      rw [h1]
    have hgoal1 : Theta.evalAux (Theta1.depth + 1 + Theta2.depth) z' (Fin.cast h1e i)
        = Theta2.evalAux (1 + Theta2.depth) z1 (Fin.cast (hk Theta2.depth) (Fin.cast h1e i)) := by
      have hh2 := hHigh Theta2.depth (hk Theta2.depth).symm (Fin.cast (hk Theta2.depth) (Fin.cast h1e i))
      rwa [hcast_id (hk Theta2.depth) (hk Theta2.depth).symm (Fin.cast h1e i)] at hh2
    have hgoal2 : Theta2.evalAux (1 + Theta2.depth) z1 (Fin.cast (hk Theta2.depth) (Fin.cast h1e i))
        = Theta2.evalAux (Theta2.depth + 1) z1 (Fin.cast hout i) := by
      rw [hcastAux Theta2 (show 1 + Theta2.depth = Theta2.depth + 1 from by omega) z1
        (Fin.cast (hk Theta2.depth) (Fin.cast h1e i))
        (by rw [show 1 + Theta2.depth = Theta2.depth + 1 from by omega])]
      congr 1
    calc Theta.eval z' i
        = Theta.evalAux (Theta.depth + 1) z' i := rfl
      _ = Theta.evalAux (Theta1.depth + 1 + Theta2.depth) z' (Fin.cast h1e i) :=
          hcastAux Theta h1 z' i h1e
      _ = Theta2.evalAux (1 + Theta2.depth) z1 (Fin.cast (hk Theta2.depth) (Fin.cast h1e i)) := hgoal1
      _ = Theta2.evalAux (Theta2.depth + 1) z1 (Fin.cast hout i) := hgoal2
      _ = Theta2.eval z1 (Fin.cast hout i) := rfl


  · have hsubN : ∀ {p q r s : ℕ} (hPQ : p = q) (hRS : r = s)
        (W : Matrix (Fin q) (Fin s) ℝ) (W' : Matrix (Fin p) (Fin r) ℝ),
        (∀ (i : Fin p) (j : Fin r), W' i j = W (Fin.cast hPQ i) (Fin.cast hRS j)) →
        ∀ (I : Finset (Fin p)) (J : Finset (Fin r)),
        submatrixNorm W' I J =
          submatrixNorm W (I.image (Fin.cast hPQ)) (J.image (Fin.cast hRS)) := by
      intro p q r s hPQ hRS W W' hrel I J
      subst hPQ
      subst hRS
      have hW' : W' = W := by
        funext i j
        rw [hrel i j]
        simp
      rw [hW']
      simp
    have hsub_nonneg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
        (J : Finset (Fin q)), 0 ≤ submatrixNorm W I J := by
      intro p q W I J
      unfold submatrixNorm
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    have hadm_ne : ∀ (P : SSNN) (n : ℕ), (admSet P n).Nonempty := by
      intro P n
      cases n with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ n =>
        show (if n = P.depth then {I : Finset (Fin (P.dim (n + 1))) | I = Finset.univ}
          else {I : Finset (Fin (P.dim (n + 1))) | ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
            rowPair P n i ≠ -(rowPair P n j)}).Nonempty
        split_ifs with h
        · exact ⟨Finset.univ, rfl⟩
        · exact ⟨∅, by simp⟩
    have hbdd_gen : ∀ (P : SSNN) (j : ℕ), BddAbove {c : ℝ |
        ∃ (I : Finset (Fin (P.dim (j + 1)))) (J : Finset (Fin (P.dim j))),
          I ∈ admSet P (j + 1) ∧ J ∈ admSet P j ∧ c = submatrixNorm (P.weight j) I J} := by
      intro P j
      have hEq : {c : ℝ | ∃ (I : Finset (Fin (P.dim (j + 1)))) (J : Finset (Fin (P.dim j))),
          I ∈ admSet P (j + 1) ∧ J ∈ admSet P j ∧ c = submatrixNorm (P.weight j) I J}
          = Set.range (fun p : {I : Finset (Fin (P.dim (j + 1))) // I ∈ admSet P (j + 1)} ×
              {J : Finset (Fin (P.dim j)) // J ∈ admSet P j} =>
            submatrixNorm (P.weight j) p.1.1 p.2.1) := by
        ext c
        simp only [Set.mem_setOf_eq, Set.mem_range]
        constructor
        · rintro ⟨I, J, hI, hJ, rfl⟩
          exact ⟨(⟨I, hI⟩, ⟨J, hJ⟩), rfl⟩
        · rintro ⟨p, rfl⟩
          exact ⟨p.1.1, p.2.1, p.1.2, p.2.2, rfl⟩
      rw [hEq]
      exact Finite.bddAbove_range _
    have hssnp_nonneg : ∀ (P : SSNN) (j : ℕ), 0 ≤ ssnpFactor P j := by
      intro P j
      obtain ⟨I, hI⟩ := hadm_ne P (j + 1)
      obtain ⟨J, hJ⟩ := hadm_ne P j
      exact Real.sSup_nonneg' ⟨submatrixNorm (P.weight j) I J, ⟨I, J, hI, hJ, rfl⟩,
        hsub_nonneg (P.weight j) I J⟩
    have hW_low : ∀ (j : ℕ) (hj : j < Theta1.depth) (y : Fin (dimF (j + 1))) (q : Fin (dimF j))
        (e1 : dimF (j + 1) = Theta1.dim (j + 1)) (e2 : dimF j = Theta1.dim j),
        Theta.weight j y q = Theta1.weight j (Fin.cast e1 y) (Fin.cast e2 q) := by
      intro j hj y q e1 e2
      simp only [Theta, weightF, dif_pos hj]
    have hb_low : ∀ (j : ℕ) (hj : j < Theta1.depth) (y : Fin (dimF (j + 1)))
        (e1 : dimF (j + 1) = Theta1.dim (j + 1)),
        Theta.bias j y = Theta1.bias j (Fin.cast e1 y) := by
      intro j hj y e1
      simp only [Theta, biasF, dif_pos hj]
    have himg_univ : ∀ {n m : ℕ} (e : n = m),
        (Finset.univ : Finset (Fin n)).image (Fin.cast e) = Finset.univ := by
      intro n m e
      ext a
      constructor
      · intro _
        simp
      · intro _
        exact Finset.mem_image.mpr ⟨Fin.cast e.symm a, Finset.mem_univ _, Fin.ext rfl⟩
    have hnegL : ∀ (j : ℕ) (hj : j < Theta1.depth) (e1 : dimF (j + 1) = Theta1.dim (j + 1))
        (e2 : dimF j = Theta1.dim j) (i i' : Fin (dimF (j + 1))),
        rowPair Theta1 j (Fin.cast e1 i) = -(rowPair Theta1 j (Fin.cast e1 i')) →
        rowPair Theta j i = -(rowPair Theta j i') := by
      intro j hj e1 e2 i i' h
      have hfst : ∀ q' : Fin (Theta1.dim j),
          Theta1.weight j (Fin.cast e1 i) q' = -(Theta1.weight j (Fin.cast e1 i') q') := by
        intro q'
        exact congrArg (fun g => g q') (congrArg Prod.fst h)
      have hsnd : Theta1.bias j (Fin.cast e1 i) = -(Theta1.bias j (Fin.cast e1 i')) :=
        congrArg Prod.snd h
      refine Prod.ext ?_ ?_
      · funext q
        show Theta.weight j i q = -(Theta.weight j i' q)
        rw [hW_low j hj i q e1 e2, hW_low j hj i' q e1 e2]
        exact hfst (Fin.cast e2 q)
      · show Theta.bias j i = -(Theta.bias j i')
        rw [hb_low j hj i e1, hb_low j hj i' e1]
        exact hsnd
    have hAdmL0 : ∀ (e : dimF 0 = Theta1.dim 0) (I : Finset (Fin (dimF 0))),
        I ∈ admSet Theta 0 → I.image (Fin.cast e) ∈ admSet Theta1 0 := by
      intro e I hI
      rw [show I = Finset.univ from hI]
      exact himg_univ e
    have hAdmL_succ : ∀ (j : ℕ) (hj : j < Theta1.depth)
        (e1 : dimF (j + 1) = Theta1.dim (j + 1)) (I : Finset (Fin (dimF (j + 1)))),
        I ∈ admSet Theta (j + 1) → I.image (Fin.cast e1) ∈ admSet Theta1 (j + 1) := by
      intro j hj e1 I hI
      have hd1 : ¬ (j = Theta.depth) := by
        show ¬ (j = Theta1.depth + Theta2.depth)
        omega
      have hd2 : ¬ (j = Theta1.depth) := by omega
      have e2 : dimF j = Theta1.dim j := hlow j (by omega)
      simp only [admSet] at hI
      rw [if_neg hd1] at hI
      simp only [admSet]
      rw [if_neg hd2]
      intro a ha a' ha' hne hcontra
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp ha'
      exact hI i hi i' hi' (fun h => hne (by rw [h])) (hnegL j hj e1 e2 i i' hcontra)
    have hAdmL_j : ∀ (j : ℕ) (hj : j ≤ Theta1.depth) (e : dimF j = Theta1.dim j)
        (J : Finset (Fin (dimF j))),
        J ∈ admSet Theta j → J.image (Fin.cast e) ∈ admSet Theta1 j := by
      intro j hj e J hJ
      cases j with
      | zero =>
        rw [show J = Finset.univ from hJ]
        exact himg_univ e
      | succ m =>
        have hd1 : ¬ (m = Theta.depth) := by
          show ¬ (m = Theta1.depth + Theta2.depth)
          omega
        have hd2 : ¬ (m = Theta1.depth) := by omega
        have e2 : dimF m = Theta1.dim m := hlow m (by omega)
        simp only [admSet] at hJ
        rw [if_neg hd1] at hJ
        simp only [admSet]
        rw [if_neg hd2]
        intro a ha a' ha' hne hcontra
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp ha'
        exact hJ i hi i' hi' (fun h => hne (by rw [h]))
          (hnegL m (by omega) e e2 i i' hcontra)
    have hlow_factor : ∀ j : ℕ, j < Theta1.depth → ssnpFactor Theta j ≤ ssnpFactor Theta1 j := by
      intro j hj
      have hne : ({c : ℝ | ∃ (I : Finset (Fin (Theta.dim (j + 1))))
          (J : Finset (Fin (Theta.dim j))),
          I ∈ admSet Theta (j + 1) ∧ J ∈ admSet Theta j ∧
            c = submatrixNorm (Theta.weight j) I J}).Nonempty := by
        obtain ⟨I, hI⟩ := hadm_ne Theta (j + 1)
        obtain ⟨J, hJ⟩ := hadm_ne Theta j
        exact ⟨submatrixNorm (Theta.weight j) I J, I, J, hI, hJ, rfl⟩
      refine csSup_le hne ?_
      rintro c ⟨I, J, hI, hJ, rfl⟩
      have e1 : dimF (j + 1) = Theta1.dim (j + 1) := hlow (j + 1) (by omega)
      have e2 : dimF j = Theta1.dim j := hlow j (by omega)
      have hI' : I.image (Fin.cast e1) ∈ admSet Theta1 (j + 1) := hAdmL_succ j hj e1 I hI
      have hJ' : J.image (Fin.cast e2) ∈ admSet Theta1 j := hAdmL_j j (by omega) e2 J hJ
      have heq : submatrixNorm (Theta.weight j) I J =
          submatrixNorm (Theta1.weight j) (I.image (Fin.cast e1)) (J.image (Fin.cast e2)) :=
        hsubN e1 e2 (Theta1.weight j) (Theta.weight j)
          (fun i q => hW_low j hj i q e1 e2) I J
      rw [heq]
      exact le_csSup (hbdd_gen Theta1 j)
        ⟨I.image (Fin.cast e1), J.image (Fin.cast e2), hI', hJ', rfl⟩
    have hval_cast : ∀ {n m : ℕ} (h : n = m) (y : Fin n), (Fin.cast h y).val = y.val := by
      intro n m h y
      cases h
      rfl
    have hM_shift : ∀ (a b : ℕ) (hab : a = b)
        (v : Fin (Theta2.dim (a + 1))) (w : Fin (Theta2.dim a))
        (v' : Fin (Theta2.dim (b + 1))) (w' : Fin (Theta2.dim b)),
        v'.val = v.val → w'.val = w.val → Theta2.weight a v w = Theta2.weight b v' w' := by
      intro a b hab v w v' w' hv hw
      cases hab
      rw [Fin.ext hv, Fin.ext hw]
    have hb_shift : ∀ (a b : ℕ) (hab : a = b) (v : Fin (Theta2.dim (a + 1)))
        (v' : Fin (Theta2.dim (b + 1))),
        v'.val = v.val → Theta2.bias a v = Theta2.bias b v' := by
      intro a b hab v v' hv
      cases hab
      rw [Fin.ext hv]
    have hadm_succ_elim : ∀ (P : SSNN) (n : ℕ) (I : Finset (Fin (P.dim (n + 1)))),
        I ∈ admSet P (n + 1) →
        (n = P.depth ∧ I = Finset.univ) ∨
          (n ≠ P.depth ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
            rowPair P n i ≠ -(rowPair P n j)) := by
      intro P n I hI
      simp only [admSet] at hI
      by_cases h : n = P.depth
      · refine Or.inl ⟨h, ?_⟩
        rw [if_pos h] at hI
        exact hI
      · refine Or.inr ⟨h, ?_⟩
        rw [if_neg h] at hI
        exact hI
    have hadm_succ_of_univ : ∀ (P : SSNN) (n : ℕ) (I : Finset (Fin (P.dim (n + 1)))),
        n = P.depth → I = Finset.univ → I ∈ admSet P (n + 1) := by
      intro P n I h hI
      simp only [admSet]
      rw [if_pos h]
      exact hI
    have hadm_succ_of_pair : ∀ (P : SSNN) (n : ℕ) (I : Finset (Fin (P.dim (n + 1)))),
        n ≠ P.depth →
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → rowPair P n i ≠ -(rowPair P n j)) →
        I ∈ admSet P (n + 1) := by
      intro P n I h hI
      simp only [admSet]
      rw [if_neg h]
      exact hI
    have hkd : ∀ k : ℕ, 1 ≤ k → dimF (Theta1.depth + k) = Theta2.dim k := by
      intro k hk1
      rw [hge (Theta1.depth + k) (by omega)]
      congr 1
      omega
    have hkd' : ∀ k : ℕ, 1 ≤ k → dimF (Theta1.depth + k + 1) = Theta2.dim (k + 1) := by
      intro k hk1
      rw [hge' (Theta1.depth + k) (by omega)]
      congr 1
      omega
    have hW_hi : ∀ (k : ℕ) (hk1 : 1 ≤ k) (y : Fin (dimF (Theta1.depth + k + 1)))
        (q : Fin (dimF (Theta1.depth + k)))
        (e1 : dimF (Theta1.depth + k + 1) = Theta2.dim (k + 1))
        (e2 : dimF (Theta1.depth + k) = Theta2.dim k),
        Theta.weight (Theta1.depth + k) y q
          = Theta2.weight k (Fin.cast e1 y) (Fin.cast e2 q) := by
      intro k hk1 y q e1 e2
      have hsub : (Theta1.depth + k) - Theta1.depth = k := by omega
      simp only [Theta, weightF]
      split_ifs with h1 h2
      · exfalso; omega
      · exfalso; omega
      · exact hM_shift _ _ hsub _ _ (Fin.cast e1 y) (Fin.cast e2 q)
          (by rw [hval_cast, hval_cast]) (by rw [hval_cast, hval_cast])
    have hb_hi : ∀ (k : ℕ) (hk1 : 1 ≤ k) (y : Fin (dimF (Theta1.depth + k + 1)))
        (e1 : dimF (Theta1.depth + k + 1) = Theta2.dim (k + 1)),
        Theta.bias (Theta1.depth + k) y = Theta2.bias k (Fin.cast e1 y) := by
      intro k hk1 y e1
      have hsub : (Theta1.depth + k) - Theta1.depth = k := by omega
      simp only [Theta, biasF]
      split_ifs with h1 h2
      · exfalso; omega
      · exfalso; omega
      · exact hb_shift _ _ hsub _ (Fin.cast e1 y) (by rw [hval_cast, hval_cast])
    have hnegH : ∀ (k : ℕ) (hk1 : 1 ≤ k)
        (e1 : dimF (Theta1.depth + k + 1) = Theta2.dim (k + 1))
        (e2 : dimF (Theta1.depth + k) = Theta2.dim k)
        (y y' : Fin (dimF (Theta1.depth + k + 1))),
        rowPair Theta2 k (Fin.cast e1 y) = -(rowPair Theta2 k (Fin.cast e1 y')) →
        rowPair Theta (Theta1.depth + k) y = -(rowPair Theta (Theta1.depth + k) y') := by
      intro k hk1 e1 e2 y y' h
      have hfst : ∀ q' : Fin (Theta2.dim k),
          Theta2.weight k (Fin.cast e1 y) q' = -(Theta2.weight k (Fin.cast e1 y') q') := by
        intro q'
        exact congrArg (fun g => g q') (congrArg Prod.fst h)
      have hsnd : Theta2.bias k (Fin.cast e1 y) = -(Theta2.bias k (Fin.cast e1 y')) :=
        congrArg Prod.snd h
      refine Prod.ext ?_ ?_
      · funext q
        show Theta.weight (Theta1.depth + k) y q = -(Theta.weight (Theta1.depth + k) y' q)
        rw [hW_hi k hk1 y q e1 e2, hW_hi k hk1 y' q e1 e2]
        exact hfst (Fin.cast e2 q)
      · show Theta.bias (Theta1.depth + k) y = -(Theta.bias (Theta1.depth + k) y')
        rw [hb_hi k hk1 y e1, hb_hi k hk1 y' e1]
        exact hsnd
    have hcirr : ∀ {n m : ℕ} (h h' : n = m) (y : Fin n), Fin.cast h y = Fin.cast h' y := by
      intro n m h h' y
      cases h
      cases h'
      rfl
    have hW_mid : ∀ (hh : dimF (Theta1.depth + 1) = Theta2.dim 1)
        (y : Fin (dimF (Theta1.depth + 1)))
        (e2 : dimF Theta1.depth = Theta1.dim Theta1.depth) (q : Fin (dimF Theta1.depth)),
        Theta.weight Theta1.depth y q
          = (Theta2.weight 0 * Bmat) (Fin.cast hh y) (Fin.cast e2 q) := by
      intro hh y e2 q
      simp only [Theta, weightF]
      split_ifs
      · exfalso; omega
      · rw [hcirr _ hh y, hcirr _ e2 q]
    have hb_mid : ∀ (hh : dimF (Theta1.depth + 1) = Theta2.dim 1)
        (y : Fin (dimF (Theta1.depth + 1))),
        Theta.bias Theta1.depth y =
          (∑ p : Fin (Theta2.dim 0),
            Theta2.weight 0 (Fin.cast hh y) p * Theta1.bias Theta1.depth (Fin.cast hDim p))
          + Theta2.bias 0 (Fin.cast hh y) := by
      intro hh y
      simp only [Theta, biasF]
      split_ifs
      · exfalso; omega
      · rw [hcirr _ hh y]
    have hnegS : ∀ (e : dimF (Theta1.depth + 1) = Theta2.dim 1)
        (y y' : Fin (dimF (Theta1.depth + 1))),
        rowPair Theta2 0 (Fin.cast e y) = -(rowPair Theta2 0 (Fin.cast e y')) →
        rowPair Theta Theta1.depth y = -(rowPair Theta Theta1.depth y') := by
      intro e y y' h
      have hA : ∀ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast e y) p = -(Theta2.weight 0 (Fin.cast e y') p) := by
        intro p
        exact congrArg (fun g => g p) (congrArg Prod.fst h)
      have hbA : Theta2.bias 0 (Fin.cast e y) = -(Theta2.bias 0 (Fin.cast e y')) :=
        congrArg Prod.snd h
      have hcol : dimF Theta1.depth = Theta1.dim Theta1.depth := hlow Theta1.depth le_rfl
      refine Prod.ext ?_ ?_
      · funext q
        show Theta.weight Theta1.depth y q = -(Theta.weight Theta1.depth y' q)
        rw [hW_mid e y hcol q, hW_mid e y' hcol q]
        show (∑ p : Fin (Theta2.dim 0),
              Theta2.weight 0 (Fin.cast e y) p * Bmat p (Fin.cast hcol q))
            = -(∑ p : Fin (Theta2.dim 0),
              Theta2.weight 0 (Fin.cast e y') p * Bmat p (Fin.cast hcol q))
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun p _ => by rw [hA p]; ring)
      · show Theta.bias Theta1.depth y = -(Theta.bias Theta1.depth y')
        rw [hb_mid e y, hb_mid e y']
        have hsum : (∑ p : Fin (Theta2.dim 0),
              Theta2.weight 0 (Fin.cast e y) p * Theta1.bias Theta1.depth (Fin.cast hDim p))
            = -(∑ p : Fin (Theta2.dim 0),
              Theta2.weight 0 (Fin.cast e y') p * Theta1.bias Theta1.depth (Fin.cast hDim p)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun p _ => by rw [hA p]; ring)
        rw [hsum, hbA]
        ring
    have hneg_row : ∀ (m : ℕ) (e : dimF (Theta1.depth + (m + 1)) = Theta2.dim (m + 1))
        (y y' : Fin (dimF (Theta1.depth + (m + 1)))),
        rowPair Theta2 m (Fin.cast e y) = -(rowPair Theta2 m (Fin.cast e y')) →
        rowPair Theta (Theta1.depth + m) y = -(rowPair Theta (Theta1.depth + m) y') := by
      intro m e y y' h
      cases m with
      | zero => exact hnegS e y y' h
      | succ m' =>
        exact hnegH (m' + 1) (by omega) e (hkd (m' + 1) (by omega)) y y' h
    have hAdmH_row : ∀ (k : ℕ) (hk1 : 1 ≤ k)
        (e1 : dimF (Theta1.depth + k + 1) = Theta2.dim (k + 1))
        (I : Finset (Fin (dimF (Theta1.depth + k + 1)))),
        I ∈ admSet Theta (Theta1.depth + k + 1) →
          I.image (Fin.cast e1) ∈ admSet Theta2 (k + 1) := by
      intro k hk1 e1 I hI
      rcases hadm_succ_elim Theta (Theta1.depth + k) I hI with ⟨h, hu⟩ | ⟨h, hp⟩
      · have hk2 : k = Theta2.depth := by
          have h' : Theta1.depth + k = Theta1.depth + Theta2.depth := h
          omega
        exact hadm_succ_of_univ Theta2 k _ hk2 (by rw [hu, himg_univ e1])
      · have hk2 : k ≠ Theta2.depth := by
          intro hh
          exact h (by show Theta1.depth + k = Theta1.depth + Theta2.depth; omega)
        refine hadm_succ_of_pair Theta2 k _ hk2 ?_
        intro a ha a' ha' hne hcontra
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp ha'
        exact hp y hy y' hy' (fun hh => hne (by rw [hh]))
          (hnegH k hk1 e1 (hkd k hk1) y y' hcontra)
    have hAdmH_col : ∀ (k : ℕ) (hk1 : 1 ≤ k)
        (e : dimF (Theta1.depth + k) = Theta2.dim k)
        (J : Finset (Fin (dimF (Theta1.depth + k)))),
        J ∈ admSet Theta (Theta1.depth + k) → J.image (Fin.cast e) ∈ admSet Theta2 k := by
      intro k hk1 e J hJ
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hJ' : J ∈ admSet Theta ((Theta1.depth + m) + 1) := hJ
      rcases hadm_succ_elim Theta (Theta1.depth + m) J hJ' with ⟨h, hu⟩ | ⟨h, hp⟩
      · have hm2 : m = Theta2.depth := by
          have h' : Theta1.depth + m = Theta1.depth + Theta2.depth := h
          omega
        exact hadm_succ_of_univ Theta2 m _ hm2 (by rw [hu, himg_univ e])
      · have hm2 : m ≠ Theta2.depth := by
          intro hh
          exact h (by show Theta1.depth + m = Theta1.depth + Theta2.depth; omega)
        refine hadm_succ_of_pair Theta2 m _ hm2 ?_
        intro a ha a' ha' hne hcontra
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp ha'
        exact hp y hy y' hy' (fun hh => hne (by rw [hh])) (hneg_row m e y y' hcontra)
    have hhigh_factor : ∀ (k : ℕ), 1 ≤ k → k ≤ Theta2.depth →
        ssnpFactor Theta (Theta1.depth + k) ≤ ssnpFactor Theta2 k := by
      intro k hk1 hk2
      have hne : ({c : ℝ | ∃ (I : Finset (Fin (Theta.dim (Theta1.depth + k + 1))))
          (J : Finset (Fin (Theta.dim (Theta1.depth + k)))),
          I ∈ admSet Theta (Theta1.depth + k + 1) ∧ J ∈ admSet Theta (Theta1.depth + k) ∧
            c = submatrixNorm (Theta.weight (Theta1.depth + k)) I J}).Nonempty := by
        obtain ⟨I, hI⟩ := hadm_ne Theta (Theta1.depth + k + 1)
        obtain ⟨J, hJ⟩ := hadm_ne Theta (Theta1.depth + k)
        exact ⟨submatrixNorm (Theta.weight (Theta1.depth + k)) I J, I, J, hI, hJ, rfl⟩
      refine csSup_le hne ?_
      rintro c ⟨I, J, hI, hJ, rfl⟩
      have e1 : dimF (Theta1.depth + k + 1) = Theta2.dim (k + 1) := hkd' k hk1
      have e2 : dimF (Theta1.depth + k) = Theta2.dim k := hkd k hk1
      have hI' : I.image (Fin.cast e1) ∈ admSet Theta2 (k + 1) := hAdmH_row k hk1 e1 I hI
      have hJ' : J.image (Fin.cast e2) ∈ admSet Theta2 k := hAdmH_col k hk1 e2 J hJ
      have heq : submatrixNorm (Theta.weight (Theta1.depth + k)) I J =
          submatrixNorm (Theta2.weight k) (I.image (Fin.cast e1)) (J.image (Fin.cast e2)) :=
        hsubN e1 e2 (Theta2.weight k) (Theta.weight (Theta1.depth + k))
          (fun i q => hW_hi k hk1 i q e1 e2) I J
      rw [heq]
      exact le_csSup (hbdd_gen Theta2 k)
        ⟨I.image (Fin.cast e1), J.image (Fin.cast e2), hI', hJ', rfl⟩
    have himage_refl : ∀ {n : ℕ} (h : n = n) (s : Finset (Fin n)), s.image (Fin.cast h) = s := by
      intro n h s
      cases h
      simp
    have hsplice_factor : ssnpFactor Theta Theta1.depth ≤
        ssnpFactor Theta2 0 * ssnpFactor Theta1 Theta1.depth := by
      have hne : ({c : ℝ | ∃ (I : Finset (Fin (Theta.dim (Theta1.depth + 1))))
          (J : Finset (Fin (Theta.dim Theta1.depth))),
          I ∈ admSet Theta (Theta1.depth + 1) ∧ J ∈ admSet Theta Theta1.depth ∧
            c = submatrixNorm (Theta.weight Theta1.depth) I J}).Nonempty := by
        obtain ⟨I, hI⟩ := hadm_ne Theta (Theta1.depth + 1)
        obtain ⟨J, hJ⟩ := hadm_ne Theta Theta1.depth
        exact ⟨submatrixNorm (Theta.weight Theta1.depth) I J, I, J, hI, hJ, rfl⟩
      refine csSup_le hne ?_
      rintro c ⟨I, J, hI, hJ, rfl⟩
      have hI' : I.image (Fin.cast hmid_row) ∈ admSet Theta2 1 :=
        hAdmH_col 1 le_rfl hmid_row I hI
      have hJ' : J.image (Fin.cast hmid_col) ∈ admSet Theta1 Theta1.depth :=
        hAdmL_j Theta1.depth le_rfl hmid_col J hJ
      have heq : submatrixNorm (Theta.weight Theta1.depth) I J =
          submatrixNorm (Theta2.weight 0 * Bmat) (I.image (Fin.cast hmid_row))
            (J.image (Fin.cast hmid_col)) :=
        hsubN hmid_row hmid_col (Theta2.weight 0 * Bmat) (Theta.weight Theta1.depth)
          (fun i q => hW_mid hmid_row i hmid_col q) I J
      rw [heq]
      have hchild := statopia_math_node_1957021541_ef30e247 (Theta2.weight 0) Bmat
        (I.image (Fin.cast hmid_row)) (J.image (Fin.cast hmid_col))
      have hfac1 : submatrixNorm (Theta2.weight 0) (I.image (Fin.cast hmid_row))
            (Finset.univ : Finset (Fin (Theta2.dim 0))) ≤ ssnpFactor Theta2 0 :=
        le_csSup (hbdd_gen Theta2 0)
          ⟨I.image (Fin.cast hmid_row), Finset.univ, hI', rfl, rfl⟩
      have hfac2 : submatrixNorm Bmat (Finset.univ : Finset (Fin (Theta2.dim 0)))
            (J.image (Fin.cast hmid_col)) ≤ ssnpFactor Theta1 Theta1.depth := by
        have heqB : submatrixNorm Bmat (Finset.univ : Finset (Fin (Theta2.dim 0)))
            (J.image (Fin.cast hmid_col)) =
            submatrixNorm (Theta1.weight Theta1.depth)
              (Finset.univ.image (Fin.cast hDim))
              ((J.image (Fin.cast hmid_col)).image
                (Fin.cast (rfl : Theta1.dim Theta1.depth = Theta1.dim Theta1.depth))) :=
          hsubN hDim rfl (Theta1.weight Theta1.depth) Bmat (fun i j => rfl) Finset.univ
            (J.image (Fin.cast hmid_col))
        rw [heqB, himage_refl rfl (J.image (Fin.cast hmid_col))]
        have hrow : Finset.univ.image (Fin.cast hDim) ∈ admSet Theta1 (Theta1.depth + 1) := by
          rw [himg_univ hDim]
          exact hadm_succ_of_univ Theta1 Theta1.depth _ rfl rfl
        exact le_csSup (hbdd_gen Theta1 Theta1.depth)
          ⟨Finset.univ.image (Fin.cast hDim), J.image (Fin.cast hmid_col), hrow, hJ', rfl⟩
      exact le_trans hchild
        (mul_le_mul hfac1 hfac2 (hsub_nonneg Bmat Finset.univ _) (hssnp_nonneg Theta2 0))
    have hnnP : ∀ (P : SSNN) (s : Finset ℕ), 0 ≤ ∏ j ∈ s, ssnpFactor P j :=
      fun P s => Finset.prod_nonneg (fun j _ => hssnp_nonneg P j)
    have hA : (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta j)
        ≤ ∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j :=
      Finset.prod_le_prod (fun j _ => hssnp_nonneg Theta j)
        (fun j hj => hlow_factor j (Finset.mem_range.mp hj))
    have hC : (∏ j ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + (j + 1)))
        ≤ ∏ j ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (j + 1) :=
      Finset.prod_le_prod (fun k _ => hssnp_nonneg Theta (Theta1.depth + (k + 1)))
        (fun j hj => hhigh_factor (j + 1) (by omega)
          (by have := Finset.mem_range.mp hj; omega))
    have hnnC : 0 ≤ ∏ j ∈ Finset.range Theta2.depth,
        ssnpFactor Theta (Theta1.depth + (j + 1)) :=
      Finset.prod_nonneg (fun k _ => hssnp_nonneg Theta (Theta1.depth + (k + 1)))
    have hinner : (∏ j ∈ Finset.range Theta2.depth,
          ssnpFactor Theta (Theta1.depth + (j + 1))) * ssnpFactor Theta Theta1.depth
        ≤ (∏ j ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (j + 1)) *
          (ssnpFactor Theta2 0 * ssnpFactor Theta1 Theta1.depth) :=
      mul_le_mul_of_nonneg' hC hsplice_factor (hssnp_nonneg Theta Theta1.depth)
        (Finset.prod_nonneg (fun k _ => hssnp_nonneg Theta2 (k + 1)))
    have hLG : Theta.splitNormProduct
        = (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta j) *
          ((∏ j ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + (j + 1))) *
            ssnpFactor Theta Theta1.depth) := by
      show (∏ j ∈ Finset.range ((Theta1.depth + Theta2.depth) + 1), ssnpFactor Theta j) =
        (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta j) *
          ((∏ j ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + (j + 1))) *
            ssnpFactor Theta Theta1.depth)
      rw [show (Theta1.depth + Theta2.depth) + 1 = Theta1.depth + (Theta2.depth + 1) from by omega,
        Finset.prod_range_add (fun j => ssnpFactor Theta j) Theta1.depth (Theta2.depth + 1),
        Finset.prod_range_succ' (fun j => ssnpFactor Theta (Theta1.depth + j)) Theta2.depth]
      simp only [Nat.add_zero]
    have hR1 : Theta1.splitNormProduct
        = (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j) *
          ssnpFactor Theta1 Theta1.depth :=
      Finset.prod_range_succ (fun j => ssnpFactor Theta1 j) Theta1.depth
    have hR2 : Theta2.splitNormProduct
        = (∏ j ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (j + 1)) *
          ssnpFactor Theta2 0 :=
      Finset.prod_range_succ' (fun j => ssnpFactor Theta2 j) Theta2.depth
    rw [hLG, hR1, hR2]
    calc (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta j) *
          ((∏ j ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + (j + 1))) *
            ssnpFactor Theta Theta1.depth)
        ≤ (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j) *
          ((∏ j ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (j + 1)) *
            (ssnpFactor Theta2 0 * ssnpFactor Theta1 Theta1.depth)) :=
          mul_le_mul_of_nonneg' hA hinner
            (mul_nonneg hnnC (hssnp_nonneg Theta Theta1.depth))
            (hnnP Theta1 (Finset.range Theta1.depth))
      _ = (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j) *
              ssnpFactor Theta1 Theta1.depth *
            ((∏ j ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (j + 1)) *
              ssnpFactor Theta2 0) := by ring

  /- @proof-region region.target-node.session.33db636e2c10edc4 end -/

end
end Statlib.Imported

