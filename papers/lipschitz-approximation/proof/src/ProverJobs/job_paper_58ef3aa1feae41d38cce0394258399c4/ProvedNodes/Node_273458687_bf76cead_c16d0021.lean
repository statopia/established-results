import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3413276730_32ef3519_64c82976

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
set_option maxHeartbeats 1000000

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
theorem statopia_math_node_273458687_bf76cead : ∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
    (hB : 0 ≤ B) (hαβ : ∀ k, α k < β k),
    ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1)
      (h3 : Θ.dim 3 = n + 1) (hout : Θ.dim (Θ.depth + 1) = n + 1),
      (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 2) ∧
      (∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H →
        (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
        (fun i : Fin (n + 1) =>
          Θ.eval (fun j : Fin (Θ.dim 0) =>
              @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
            (Fin.cast hout.symm i)) =
          @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
            (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
      splitNormProduct Θ ≤ Real.sqrt (1 + ∑ k : Fin n, (B / (β k - α k)) ^ 2) := by
  /- @proof-region region.target-node.session.d54f5075b6fe66bd begin -/
  have cross_reset_nonzero_global : ∀ (n : ℕ) (B : ℝ) (α β : Fin n → ℝ)
      (hB : 0 ≤ B) (hαβ : ∀ k, α k < β k)
      (hR : (∑ k : Fin n, (B / (β k - α k)) ^ 2) ≠ 0),
      ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = n + 1)
        (h3 : Θ.dim 3 = n + 1) (hout : Θ.dim (Θ.depth + 1) = n + 1),
        (∀ j, j ≤ 3 → Θ.dim j ≤ 2 * n + 2) ∧
          (∀ (H : ℝ) (z : Fin n → ℝ), 0 ≤ H →
            (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
            (fun i : Fin (n + 1) =>
                Θ.eval (fun j : Fin (Θ.dim 0) =>
                  @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast h0 j))
                  (Fin.cast hout.symm i)) =
              @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
                (min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0)) z) ∧
            splitNormProduct Θ ≤ Real.sqrt (1 + ∑ k : Fin n, (B / (β k - α k)) ^ 2) := by
    intro n B α β hB hαβ hR
    classical
    have hn : 1 ≤ n := by
      rcases n with _ | m
      · simp at hR
      · exact Nat.succ_le_succ (Nat.zero_le m)
    let R : Fin n → ℝ := fun k => B / (β k - α k)
    let Rs : ℝ := Real.sqrt (∑ k : Fin n, R k ^ 2)
    let s : ℝ := Real.sqrt (1 / 2)
    let Hrow : Fin (n + 1) → ℝ := fun q => if q = 0 then (1 : ℝ) else 0
    let Zrow : Fin n → Fin (n + 1) → ℝ := fun k q => if q = Fin.succ k then (1 : ℝ) else 0
    let Crow : Fin n → Fin (n + 1) → ℝ := fun k q => if q = Fin.succ k then -Rs else 0
    let Cb : Fin n → ℝ := fun k => Rs * β k
    let W0 : Matrix (Fin (n + n + 1)) (Fin (n + 1)) ℝ :=
      Fin.cons Hrow (Fin.append Zrow Crow)
    let b0 : Fin (n + n + 1) → ℝ :=
      Fin.cons 0 (Fin.append (fun _ : Fin n => (0 : ℝ)) Cb)
    let mrow : ℝ → (Fin n → ℝ) → Fin (n + n + 1) → ℝ :=
      fun a c => Fin.cons a (Fin.append (fun _ : Fin n => (0 : ℝ)) c)
    let M1 : Fin (n + n + 1) → ℝ := mrow s (fun k => s * (R k / Rs))
    let M2 : Fin (n + n + 1) → ℝ := mrow s (fun k => -(s * (R k / Rs)))
    let M3 : Fin (n + n + 1) → ℝ := fun q => -(M2 q)
    let carry : Fin n → Fin (n + n + 1) → ℝ :=
      fun k q => if q = Fin.succ (Fin.castAdd n k) then (1 : ℝ) else 0
    let W1 : Matrix (Fin (3 + n)) (Fin (n + n + 1)) ℝ :=
      Fin.append (fun i : Fin 3 => if i = 0 then M1 else if i = 1 then M2 else M3) carry
    let b1 : Fin (3 + n) → ℝ := fun _ => 0
    let Orow : Fin (3 + n) → ℝ := fun q =>
      s * (if q = Fin.castAdd n 0 then (1 : ℝ) else 0)
        + (-s) * (if q = Fin.castAdd n 1 then (1 : ℝ) else 0)
        + (-s) * (if q = Fin.castAdd n 2 then (1 : ℝ) else 0)
    let W2 : Matrix (Fin (n + 1)) (Fin (3 + n)) ℝ :=
      Fin.cons Orow (fun k q => if q = Fin.natAdd 3 k then (1 : ℝ) else 0)
    let b2 : Fin (n + 1) → ℝ := fun _ => 0
    let dimF : ℕ → ℕ := fun j =>
      match j with
      | 0 => n + 1
      | 1 => n + n + 1
      | 2 => 3 + n
      | _ + 3 => n + 1
    let wF : (j : ℕ) → Matrix (Fin (dimF (j + 1))) (Fin (dimF j)) ℝ := fun j =>
      match j with
      | 0 => W0
      | 1 => W1
      | 2 => W2
      | _ + 3 => 0
    let bF : (j : ℕ) → Fin (dimF (j + 1)) → ℝ := fun j =>
      match j with
      | 0 => b0
      | 1 => b1
      | 2 => b2
      | _ + 3 => 0
    let Θ : SSNN := { depth := 2, dim := dimF, weight := wF, bias := bF }
    refine ⟨Θ, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro j hj
      interval_cases j
      · change n + 1 ≤ 2 * n + 2; omega
      · change n + n + 1 ≤ 2 * n + 2; omega
      · change 3 + n ≤ 2 * n + 2; omega
      · change n + 1 ≤ 2 * n + 2; omega
    · intro H z hH0 hz
      change (fun i : Fin (n + 1) => Θ.eval (Fin.cons H z) i) =
        @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
          (min H (∑ k : Fin n, R k * max (β k - z k) 0)) z
      have hmax : ∀ a : ℝ, 0 ≤ a → max a 0 = a := by
        intro a ha
        exact le_antisymm (max_le le_rfl ha) (le_max_left a 0)
      have hRs_nonneg : 0 ≤ Rs := Real.sqrt_nonneg _
      have hdelta : ∀ {m : ℕ} (f : Fin m → ℝ) (q0 : Fin m) (c : ℝ),
          (∑ q, (if q = q0 then c else 0) * f q) = c * f q0 := by
        intro m f q0 c
        simp
      have hL0 : Θ.evalAux 1 (Fin.cons H z) =
          Fin.cons H (Fin.append (fun k : Fin n => z k)
            (fun k : Fin n => Rs * max (β k - z k) 0)) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · change max ((∑ q : Fin (n + 1),
              W0 0 q * (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z q)) + b0 0) 0 =
            @Fin.cons (n + n) (fun _ : Fin (n + n + 1) => ℝ) H
              (Fin.append (fun k : Fin n => z k) (fun k : Fin n => Rs * max (β k - z k) 0)) 0
          have hW : ∀ q : Fin (n + 1), W0 0 q = (if q = 0 then (1 : ℝ) else 0) := by
            intro q
            dsimp only [W0, Hrow]
            simp only [Fin.cons_zero]
          have hb : b0 0 = (0 : ℝ) := by
            dsimp only [b0]
            simp only [Fin.cons_zero]
          rw [Fin.cons_zero]
          simp only [hW, hb, add_zero]
          rw [hdelta (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) 0 1, Fin.cons_zero, one_mul]
          exact hmax H hH0
        · intro j
          refine Fin.addCases ?_ ?_ j
          · intro k
            change max ((∑ q : Fin (n + 1),
                W0 (Fin.succ (Fin.castAdd n k)) q *
                  (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z q)) +
                b0 (Fin.succ (Fin.castAdd n k))) 0 =
              @Fin.cons (n + n) (fun _ : Fin (n + n + 1) => ℝ) H
                (Fin.append (fun k : Fin n => z k) (fun k : Fin n => Rs * max (β k - z k) 0))
                (Fin.succ (Fin.castAdd n k))
            have hW : ∀ q : Fin (n + 1), W0 (Fin.succ (Fin.castAdd n k)) q =
                (if q = Fin.succ k then (1 : ℝ) else 0) := by
              intro q
              dsimp only [W0, Zrow]
              simp only [Fin.cons_succ, Fin.append_left]
            have hb : b0 (Fin.succ (Fin.castAdd n k)) = (0 : ℝ) := by
              dsimp only [b0]
              simp only [Fin.cons_succ, Fin.append_left]
            simp only [hW, hb, Fin.cons_succ, Fin.append_left, add_zero]
            rw [hdelta (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) (Fin.succ k) 1,
              Fin.cons_succ, one_mul]
            exact hmax (z k) (hz k).1
          · intro k
            change max ((∑ q : Fin (n + 1),
                W0 (Fin.succ (Fin.natAdd n k)) q *
                  (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z q)) +
                b0 (Fin.succ (Fin.natAdd n k))) 0 =
              @Fin.cons (n + n) (fun _ : Fin (n + n + 1) => ℝ) H
                (Fin.append (fun k : Fin n => z k) (fun k : Fin n => Rs * max (β k - z k) 0))
                (Fin.succ (Fin.natAdd n k))
            have hW : ∀ q : Fin (n + 1), W0 (Fin.succ (Fin.natAdd n k)) q =
                (if q = Fin.succ k then -Rs else 0) := by
              intro q
              dsimp only [W0, Crow]
              simp only [Fin.cons_succ, Fin.append_right]
            have hb : b0 (Fin.succ (Fin.natAdd n k)) = Rs * β k := by
              dsimp only [b0, Cb]
              simp only [Fin.cons_succ, Fin.append_right]
            simp only [hW, hb, Fin.cons_succ, Fin.append_right, add_zero]
            rw [hdelta (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z) (Fin.succ k) (-Rs), Fin.cons_succ]
            have hkey : -Rs * z k + Rs * β k = Rs * (β k - z k) := by ring
            rw [hkey]
            by_cases ht : 0 ≤ β k - z k
            · simp only [hmax (β k - z k) ht, hmax (Rs * (β k - z k)) (mul_nonneg hRs_nonneg ht)]
            · push_neg at ht
              have h1 : Rs * (β k - z k) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hRs_nonneg (le_of_lt ht)
              have h0 : max (β k - z k) 0 = 0 :=
                le_antisymm (max_le (le_of_lt ht) le_rfl) (le_max_right _ _)
              have h0' : max (Rs * (β k - z k)) 0 = 0 :=
                le_antisymm (max_le h1 le_rfl) (le_max_right _ _)
              simp only [h0, h0', mul_zero]
      let zs : Fin n → ℝ := fun k => z k
      let Cs : Fin n → ℝ := fun k => Rs * max (β k - z k) 0
      let U : ℝ := ∑ k : Fin n, R k * max (β k - z k) 0
      have hRs_pos : 0 < Rs :=
        Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg (fun k _ => sq_nonneg (R k)))
          (Ne.symm hR))
      have hR_nonneg : ∀ k : Fin n, 0 ≤ R k := by
        intro k
        have h1 : 0 < β k - α k := by linarith [hαβ k]
        exact div_nonneg hB h1.le
      have hs_pos : 0 < s := Real.sqrt_pos.2 (by norm_num)
      have hUeq : U = ∑ k : Fin n, R k * max (β k - z k) 0 := rfl
      have hU_nonneg : 0 ≤ U := by
        rw [hUeq]
        exact Finset.sum_nonneg (fun k _ => mul_nonneg (hR_nonneg k) (le_max_right _ _))
      have hb1 : ∀ i : Fin (3 + n), b1 i = 0 := fun i => rfl
      have hb2 : ∀ i : Fin (n + 1), b2 i = 0 := fun i => rfl
      let y0v : Fin (n + n + 1) → ℝ := Fin.cons H (Fin.append zs Cs)
      have hY0 : Θ.evalAux 1 (Fin.cons H z) = y0v := hL0
      have hM1eq : M1 = mrow s (fun k => s * (R k / Rs)) := rfl
      have hM2eq : M2 = mrow s (fun k => -(s * (R k / Rs))) := rfl
      have hmrow : ∀ (a : ℝ) (c : Fin n → ℝ),
          (∑ q : Fin (n + n + 1), mrow a c q * y0v q)
            = a * H + ∑ k : Fin n, c k * Cs k := by
        intro a c
        dsimp only [y0v, mrow]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero, zero_add]
      have hcoef1 : ∀ k : Fin n, (s * (R k / Rs)) * Cs k = s * (R k * max (β k - z k) 0) := by
        intro k
        have h1 : Cs k = Rs * max (β k - z k) 0 := rfl
        rw [h1]
        field_simp
      have hcoef2 : ∀ k : Fin n,
          (-(s * (R k / Rs))) * Cs k = -(s * (R k * max (β k - z k) 0)) := by
        intro k
        have h1 : Cs k = Rs * max (β k - z k) 0 := rfl
        rw [h1]
        field_simp
      have hM1 : (∑ q : Fin (n + n + 1), M1 q * y0v q) = s * (H + U) := by
        rw [hM1eq, hmrow s (fun k => s * (R k / Rs))]
        simp only [hcoef1]
        rw [hUeq, ← Finset.mul_sum]
        ring
      have hM2 : (∑ q : Fin (n + n + 1), M2 q * y0v q) = s * (H - U) := by
        rw [hM2eq, hmrow s (fun k => -(s * (R k / Rs)))]
        simp only [hcoef2]
        rw [hUeq, Finset.sum_neg_distrib, ← Finset.mul_sum]
        ring
      have hM3eq : M3 = fun q => -(M2 q) := rfl
      have hM3 : (∑ q : Fin (n + n + 1), M3 q * y0v q) = s * (U - H) := by
        rw [hM3eq]
        simp only [neg_mul, Finset.sum_neg_distrib]
        rw [hM2]
        ring
      have hW1eq : W1 = Fin.append
          (fun i : Fin 3 => if i = 0 then M1 else if i = 1 then M2 else M3) carry := rfl
      have hold : Θ.evalAux 2 (Fin.cons H z) =
          Fin.append (fun i : Fin 3 => if i = 0 then s * (H + U)
              else if i = 1 then max (s * (H - U)) 0 else max (s * (U - H)) 0)
            (fun k : Fin n => z k) := by
        funext i
        refine Fin.addCases ?_ ?_ i
        · intro i0
          change max ((∑ q : Fin (n + n + 1),
              W1 (Fin.castAdd n i0) q * Θ.evalAux 1 (Fin.cons H z) q) + b1 (Fin.castAdd n i0)) 0 =
            Fin.append (fun i : Fin 3 => if i = 0 then s * (H + U)
              else if i = 1 then max (s * (H - U)) 0 else max (s * (U - H)) 0)
              (fun k : Fin n => z k) (Fin.castAdd n i0)
          rw [hW1eq, Fin.append_left]
          fin_cases i0
          · change max ((∑ q : Fin (n + n + 1), M1 q * Θ.evalAux 1 (Fin.cons H z) q) + 0) 0
              = s * (H + U)
            rw [hY0, hM1, add_zero]
            exact hmax _ (mul_nonneg hs_pos.le (by linarith))
          · change max ((∑ q : Fin (n + n + 1), M2 q * Θ.evalAux 1 (Fin.cons H z) q) + 0) 0
              = max (s * (H - U)) 0
            simp only [hY0, hM2, add_zero]
          · change max ((∑ q : Fin (n + n + 1), M3 q * Θ.evalAux 1 (Fin.cons H z) q) + 0) 0
              = max (s * (U - H)) 0
            simp only [hY0, hM3, add_zero]
        · intro k
          change max ((∑ q : Fin (n + n + 1),
              W1 (Fin.natAdd 3 k) q * Θ.evalAux 1 (Fin.cons H z) q) + b1 (Fin.natAdd 3 k)) 0 =
            Fin.append (fun i : Fin 3 => if i = 0 then s * (H + U)
              else if i = 1 then max (s * (H - U)) 0 else max (s * (U - H)) 0)
              (fun k : Fin n => z k) (Fin.natAdd 3 k)
          have hW1k : W1 (Fin.natAdd 3 k) = carry k := by
            rw [hW1eq]
            exact Fin.append_right _ _ k
          have hrhs : Fin.append (fun i : Fin 3 => if i = 0 then s * (H + U)
              else if i = 1 then max (s * (H - U)) 0 else max (s * (U - H)) 0)
              (fun k : Fin n => z k) (Fin.natAdd 3 k) = z k :=
            Fin.append_right _ _ k
          rw [hW1k, hrhs]
          have hc : ∀ q : Fin (n + n + 1),
              carry k q = (if q = Fin.succ (Fin.castAdd n k) then (1 : ℝ) else 0) := by
            intro q
            dsimp only [carry]
          have hy : y0v (Fin.succ (Fin.castAdd n k)) = z k := by
            dsimp only [y0v, zs]
            simp only [Fin.cons_succ, Fin.append_left]
          rw [hY0]
          simp only [hc, hb1, add_zero]
          rw [hdelta y0v (Fin.succ (Fin.castAdd n k)) 1, hy, one_mul]
          exact hmax (z k) (hz k).1
      have hL1 : Θ.evalAux 2 (Fin.cons H z) =
          Fin.append (fun i : Fin 3 => if i = 0 then s * (H + U)
              else if i = 1 then max (s * (H - U)) 0 else max (s * (U - H)) 0)
            (fun k : Fin n => z k) := hold
      have hs_sq : s * s = 1 / 2 := by
        rw [show s * s = s ^ 2 from by ring]
        exact Real.sq_sqrt (by norm_num)
      have hminL : ∀ a b : ℝ, a ≤ b → min a b = a := by
        intro a b hab
        exact le_antisymm (min_le_left a b) (le_min le_rfl hab)
      have hminR : ∀ a b : ℝ, b ≤ a → min a b = b := by
        intro a b hba
        exact le_antisymm (min_le_right a b) (le_min hba le_rfl)
      have hmax0 : ∀ a : ℝ, a ≤ 0 → max a 0 = 0 := by
        intro a ha
        exact le_antisymm (max_le ha le_rfl) (le_max_right _ _)
      have hOut0 : s * (s * (H + U)) + (-s) * max (s * (H - U)) 0
          + (-s) * max (s * (U - H)) 0 = min H U := by
        by_cases hle : H ≤ U
        · have hB2 : max (s * (H - U)) 0 = 0 :=
            hmax0 _ (mul_nonpos_of_nonneg_of_nonpos hs_pos.le (by linarith))
          have hB3 : max (s * (U - H)) 0 = s * (U - H) :=
            hmax _ (mul_nonneg hs_pos.le (by linarith))
          rw [hB2, hB3, hminL H U hle]
          have e1 : s * (s * (H + U)) = (1 / 2) * (H + U) := by
            rw [← hs_sq]; ring
          have e2 : (-s) * (s * (U - H)) = -(1 / 2) * (U - H) := by
            rw [← hs_sq]; ring
          rw [e1, e2]; ring
        · push_neg at hle
          have hB2 : max (s * (H - U)) 0 = s * (H - U) :=
            hmax _ (mul_nonneg hs_pos.le (by linarith))
          have hB3 : max (s * (U - H)) 0 = 0 :=
            hmax0 _ (mul_nonpos_of_nonneg_of_nonpos hs_pos.le (by linarith))
          rw [hB2, hB3, hminR H U hle.le]
          have e1 : s * (s * (H + U)) = (1 / 2) * (H + U) := by
            rw [← hs_sq]; ring
          have e2 : (-s) * (s * (H - U)) = -(1 / 2) * (H - U) := by
            rw [← hs_sq]; ring
          rw [e1, e2]; ring
      have hone : ∀ (g : Fin (3 + n) → ℝ) (p : Fin (3 + n)) (c : ℝ),
          (∑ q, c * ((if q = p then (1 : ℝ) else 0) * g q)) = c * g p := by
        intro g p c
        have e : ∀ q, c * ((if q = p then (1 : ℝ) else 0) * g q)
            = (if q = p then c else 0) * g q := by
          intro q
          by_cases h : q = p
          · simp [h]
          · simp [h]
        simp only [e]
        exact hdelta g p c
      have hOsum3 : ∀ (g : Fin (3 + n) → ℝ) (c0 c1 c2 : ℝ) (p0 p1 p2 : Fin (3 + n)),
          (∑ q, (c0 * (if q = p0 then (1 : ℝ) else 0) + c1 * (if q = p1 then (1 : ℝ) else 0)
              + c2 * (if q = p2 then (1 : ℝ) else 0)) * g q)
            = c0 * g p0 + c1 * g p1 + c2 * g p2 := by
        intro g c0 c1 c2 p0 p1 p2
        have hsplit : ∀ q, (c0 * (if q = p0 then (1 : ℝ) else 0)
              + c1 * (if q = p1 then (1 : ℝ) else 0)
              + c2 * (if q = p2 then (1 : ℝ) else 0)) * g q
            = c0 * ((if q = p0 then (1 : ℝ) else 0) * g q)
              + c1 * ((if q = p1 then (1 : ℝ) else 0) * g q)
              + c2 * ((if q = p2 then (1 : ℝ) else 0) * g q) := fun q => by ring
        rw [Finset.sum_congr rfl (fun q _ => hsplit q), Finset.sum_add_distrib,
          Finset.sum_add_distrib, hone g p0 c0, hone g p1 c1, hone g p2 c2]
      let y1v : Fin (3 + n) → ℝ := Fin.append
        (fun i : Fin 3 => if i = 0 then s * (H + U)
          else if i = 1 then max (s * (H - U)) 0 else max (s * (U - H)) 0)
        (fun k : Fin n => z k)
      have hY1 : Θ.evalAux 2 (Fin.cons H z) = y1v := hL1
      have hy1a : y1v (Fin.castAdd n 0) = s * (H + U) := by
        dsimp only [y1v]
        first | rfl | simp [Fin.append_left]
      have hy1b : y1v (Fin.castAdd n 1) = max (s * (H - U)) 0 := by
        dsimp only [y1v]
        first | rfl | simp [Fin.append_left]
      have hy1c : y1v (Fin.castAdd n 2) = max (s * (U - H)) 0 := by
        dsimp only [y1v]
        first | rfl | simp [Fin.append_left]
      have hy1k : ∀ k : Fin n, y1v (Fin.natAdd 3 k) = z k := by
        intro k
        dsimp only [y1v]
        exact Fin.append_right _ _ k
      have hL2 : Θ.evalAux 3 (Fin.cons H z) = Fin.cons (min H U) z := by
        funext i
        refine Fin.cases ?_ ?_ i
        · change (∑ q : Fin (3 + n), W2 0 q * Θ.evalAux 2 (Fin.cons H z) q) + b2 0 =
            @Fin.cons n (fun _ : Fin (n + 1) => ℝ) (min H U) z 0
          rw [Fin.cons_zero]
          have hW : ∀ q : Fin (3 + n), W2 0 q =
              (s * (if q = Fin.castAdd n 0 then (1 : ℝ) else 0)
                + (-s) * (if q = Fin.castAdd n 1 then (1 : ℝ) else 0)
                + (-s) * (if q = Fin.castAdd n 2 then (1 : ℝ) else 0)) := by
            intro q
            dsimp only [W2, Orow]
            simp only [Fin.cons_zero]
          simp only [hW, hY1, hb2, add_zero]
          rw [hOsum3 y1v s (-s) (-s) (Fin.castAdd n 0) (Fin.castAdd n 1) (Fin.castAdd n 2)]
          rw [hy1a, hy1b, hy1c]
          exact hOut0
        · intro j
          change (∑ q : Fin (3 + n), W2 (Fin.succ j) q * Θ.evalAux 2 (Fin.cons H z) q)
              + b2 (Fin.succ j) =
            @Fin.cons n (fun _ : Fin (n + 1) => ℝ) (min H U) z (Fin.succ j)
          rw [Fin.cons_succ]
          have hW : ∀ q : Fin (3 + n), W2 (Fin.succ j) q =
              (if q = Fin.natAdd 3 j then (1 : ℝ) else 0) := by
            intro q
            dsimp only [W2]
            simp only [Fin.cons_succ]
          simp only [hW, hY1, hb2, add_zero]
          rw [hdelta y1v (Fin.natAdd 3 j) 1, hy1k j, one_mul]
      have hfin : (fun i : Fin (n + 1) => Θ.evalAux 3 (Fin.cons H z) i) =
          @Fin.cons n (fun _ : Fin (n + 1) => ℝ)
            (min H (∑ k : Fin n, R k * max (β k - z k) 0)) z := by
        funext i
        exact congrFun hL2 i
      exact hfin
    · exact statopia_math_node_3413276730_32ef3519 n B α β hR
  intro n B α β hB hαβ
  classical
  by_cases hR : (∑ k : Fin n, (B / (β k - α k)) ^ 2) = 0
  · let Θ : SSNN :=
      { depth := 2, dim := (fun _ => n + 1),
        weight := (fun j => if j = 0 then 1 else if j = 1 then 1 else
          (fun (i q : Fin (n + 1)) => if i = q ∧ i ≠ 0 then 1 else 0)),
        bias := (fun _ _ => 0) }
    have hdepth : Θ.depth = 2 := rfl
    have hdim0 : Θ.dim 0 = n + 1 := rfl
    have hdim3 : Θ.dim 3 = n + 1 := rfl
    have hout : Θ.dim (Θ.depth + 1) = n + 1 := rfl
    refine ⟨Θ, hdepth, hdim0, hdim3, hout, ?_, ?_, ?_⟩
    · intro j hj
      have hdj : Θ.dim j = n + 1 := rfl
      omega
    · intro H z hH hz
      have hR0 : ∀ k : Fin n, B / (β k - α k) = 0 := by
        have hterm : ∀ k : Fin n, (B / (β k - α k)) ^ 2 = 0 := by
          intro k
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (B / (β i - α i)))).1
            hR k (Finset.mem_univ k)
        intro k
        have hk : (B / (β k - α k)) * (B / (β k - α k)) = 0 := by
          rw [← pow_two]; exact hterm k
        exact mul_self_eq_zero.1 hk
      have hU : (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0) = 0 := by
        simp [hR0]
      have hmin : min H (∑ k : Fin n, (B / (β k - α k)) * max (β k - z k) 0) = 0 := by
        rw [hU, min_eq_right hH]
      rw [hmin]
      set x : Fin (Θ.dim 0) → ℝ := fun j => @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z (Fin.cast hdim0 j) with hxdef
      have hx_cons : ∀ j : Fin (n + 1), x j = @Fin.cons n (fun _ : Fin (n + 1) => ℝ) H z j := fun j => rfl
      have hx : ∀ j : Fin (n + 1), 0 ≤ x j := by
        intro j
        rw [hx_cons j]
        refine Fin.cases ?_ (fun k => ?_) j
        · rw [Fin.cons_zero]; exact hH
        · rw [Fin.cons_succ]; exact (hz k).1
      have he1 : Θ.evalAux 1 x = x := by
        funext i
        show max ((∑ q : Fin (Θ.dim 0), Θ.weight 0 i q * x q) + Θ.bias 0 i) 0 = x i
        have hwi : (∑ q : Fin (Θ.dim 0), Θ.weight 0 i q * x q) = x i := by
          have hw : Θ.weight 0 = (1 : Matrix (Fin (Θ.dim 1)) (Fin (Θ.dim 0)) ℝ) := by simp [Θ]
          rw [hw]
          show (1 : Matrix (Fin (Θ.dim 1)) (Fin (Θ.dim 0)) ℝ).mulVec x i = x i
          rw [Matrix.one_mulVec]
        have hbi : Θ.bias 0 i = 0 := by simp [Θ]
        rw [hwi, hbi, add_zero]
        exact max_eq_left (hx i)
      have he2 : Θ.evalAux 2 x = x := by
        funext i
        show max ((∑ q : Fin (Θ.dim 1), Θ.weight 1 i q * Θ.evalAux 1 x q) + Θ.bias 1 i) 0 = x i
        rw [he1]
        have hwi : (∑ q : Fin (Θ.dim 1), Θ.weight 1 i q * x q) = x i := by
          have hw : Θ.weight 1 = (1 : Matrix (Fin (Θ.dim 2)) (Fin (Θ.dim 1)) ℝ) := by simp [Θ]
          rw [hw]
          show (1 : Matrix (Fin (Θ.dim 2)) (Fin (Θ.dim 1)) ℝ).mulVec x i = x i
          rw [Matrix.one_mulVec]
        have hbi : Θ.bias 1 i = 0 := by simp [Θ]
        rw [hwi, hbi, add_zero]
        exact max_eq_left (hx i)
      have he3 : Θ.evalAux 3 x = fun i => (if i ≠ 0 then x i else 0) := by
        funext i
        show ((∑ q : Fin (Θ.dim 2), Θ.weight 2 i q * Θ.evalAux 2 x q) + Θ.bias 2 i) = (if i ≠ 0 then x i else 0)
        rw [he2]
        have hbi : Θ.bias 2 i = 0 := by simp [Θ]
        rw [hbi, add_zero]
        have hw2 : Θ.weight 2 = (fun (i' q : Fin (n + 1)) => if i' = q ∧ i' ≠ 0 then (1 : ℝ) else 0) := rfl
        rw [hw2]
        rw [Finset.sum_eq_single i (fun b _ hb => by have hib : i ≠ b := fun h => hb h.symm; simp [hib]) (fun hi => absurd (Finset.mem_univ i) hi)]
        simp
      have heval : Θ.eval x = Θ.evalAux 3 x := rfl
      funext i
      rw [heval, he3]
      show (if i ≠ 0 then x i else 0) = @Fin.cons n (fun _ : Fin (n + 1) => ℝ) 0 z i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [Fin.cons_zero]
      · rw [if_pos (Fin.succ_ne_zero k), hx_cons (Fin.succ k)]
        simp only [Fin.cons_succ]
    · rw [hR]
      simp only [add_zero, Real.sqrt_one]
      have hnonneg : ∀ j ∈ Finset.range (Θ.depth + 1), 0 ≤ ssnpFactor Θ j := by
        intro j hj
        apply Real.sSup_nonneg
        rintro c ⟨I, J, hI, hJ, rfl⟩
        unfold submatrixNorm
        split
        · unfold matOpNorm; exact norm_nonneg _
        · exact le_refl 0
      have hdiag : ∀ (v : Fin (n + 1) → ℝ), (∀ i, |v i| ≤ 1) →
          ∀ (I J : Finset (Fin (n + 1))),
          submatrixNorm (Matrix.diagonal v) I J ≤ 1 := by
        intro v hv I J
        rw [submatrixNorm]
        split
        · set A : Matrix ↥I ↥J ℝ := (fun (i : ↥I) (j : ↥J) => Matrix.diagonal v i j) with hAdef
          unfold matOpNorm
          refine ContinuousLinearMap.opNorm_le_bound
            (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) (M := 1) (by norm_num) ?_
          intro x
          rw [one_mul]
          have hL : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x
              = (Matrix.toEuclideanLin A) x := rfl
          rw [hL]
          have hsq : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
            have hLnorm : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 = ∑ i : ↥I, (A.mulVec x.ofLp i) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanLin_apply]
              simp only [Real.norm_eq_abs, sq_abs]
            have hxnorm : ‖x‖ ^ 2 = ∑ j : ↥J, (x.ofLp j) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simp only [Real.norm_eq_abs, sq_abs]
            rw [hLnorm, hxnorm]
            set y : ↥J → ℝ := x.ofLp with hy
            have hper : ∀ i : ↥I, (A.mulVec y i) ^ 2 ≤ ∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0) := by
              intro i
              have hAij : ∀ j : ↥J, A i j = (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then v i else 0) :=
                fun j => by rw [hAdef]; simp [Matrix.diagonal]
              have hvi : (v i) ^ 2 ≤ 1 := by
                have h1 := hv (i : Fin (n + 1))
                have h2 := abs_le.1 h1
                nlinarith [h2.1, h2.2]
              have hmv : A.mulVec y i = ∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then v i * y j else 0) := by
                simp only [Matrix.mulVec, dotProduct]
                apply Finset.sum_congr rfl
                intro j _
                rw [hAij j]
                split_ifs <;> ring
              rw [hmv]
              by_cases hex : ∃ j : ↥J, (i : Fin (n + 1)) = (j : Fin (n + 1))
              · obtain ⟨j0, hj0⟩ := hex
                have huniq : ∀ j : ↥J, (i : Fin (n + 1)) = (j : Fin (n + 1)) → j = j0 := by
                  intro j hj; exact Subtype.ext (by rw [← hj, hj0])
                have hLsum : (∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then v i * y j else 0)) = v i * y j0 := by
                  rw [Finset.sum_eq_single j0 (fun j _ hjne => by rw [if_neg (fun h => hjne (huniq j h))]) (fun h => absurd (Finset.mem_univ j0) h), if_pos hj0]
                have hRsum : (∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0)) = (y j0) ^ 2 := by
                  rw [Finset.sum_eq_single j0 (fun j _ hjne => by rw [if_neg (fun h => hjne (huniq j h))]) (fun h => absurd (Finset.mem_univ j0) h), if_pos hj0]
                rw [hLsum, hRsum]
                nlinarith [hvi, sq_nonneg (y j0)]
              · have hz : ∀ j : ↥J, ¬ ((i : Fin (n + 1)) = (j : Fin (n + 1))) := fun j h => hex ⟨j, h⟩
                rw [Finset.sum_eq_zero (fun j _ => if_neg (hz j))]
                rw [Finset.sum_eq_zero (fun j _ => if_neg (hz j))]
                simp
            calc ∑ i : ↥I, (A.mulVec y i) ^ 2
                ≤ ∑ i : ↥I, ∑ j : ↥J, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0) :=
                  Finset.sum_le_sum (fun i _ => hper i)
              _ = ∑ j : ↥J, ∑ i : ↥I, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0) :=
                  Finset.sum_comm
              _ ≤ ∑ j : ↥J, (y j) ^ 2 := by
                  apply Finset.sum_le_sum
                  intro j _
                  have hcard : (Finset.univ.filter (fun i : ↥I => (i : Fin (n + 1)) = (j : Fin (n + 1)))).card ≤ 1 := by
                    rw [Finset.card_le_one]
                    intro a ha b hb
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                    exact Subtype.ext (by rw [ha, hb])
                  have hcount : (∑ i : ↥I, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (1 : ℝ) else 0)) ≤ 1 := by
                    rw [Finset.sum_boole]
                    exact_mod_cast hcard
                  calc (∑ i : ↥I, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (y j) ^ 2 else 0))
                      = (∑ i : ↥I, (if (i : Fin (n + 1)) = (j : Fin (n + 1)) then (1 : ℝ) else 0)) * (y j) ^ 2 := by
                        rw [Finset.sum_mul]
                        apply Finset.sum_congr rfl
                        intro i _
                        split_ifs <;> ring
                    _ ≤ 1 * (y j) ^ 2 := mul_le_mul_of_nonneg_right hcount (sq_nonneg (y j))
                    _ = (y j) ^ 2 := one_mul _
          nlinarith [norm_nonneg ((Matrix.toEuclideanLin A) x), norm_nonneg x]
        · exact zero_le_one
      have hfac : ∀ j ∈ Finset.range (Θ.depth + 1), ssnpFactor Θ j ≤ 1 := by
        intro j hj
        have hj2 : j ≤ Θ.depth := by simpa using Finset.mem_range.1 hj
        have hjn : j < 3 := by
          have hd : Θ.depth = 2 := rfl
          omega
        interval_cases j
        · refine Real.sSup_le ?_ (by norm_num)
          rintro c ⟨I, J, hI, hJ, rfl⟩
          have hw : Θ.weight 0 = Matrix.diagonal (fun _ : Fin (n + 1) => (1 : ℝ)) := by
            funext a b; simp [Θ, Matrix.diagonal, Matrix.one_apply]
          rw [hw]
          exact hdiag (fun _ => 1) (fun i => by simp) I J
        · refine Real.sSup_le ?_ (by norm_num)
          rintro c ⟨I, J, hI, hJ, rfl⟩
          have hw : Θ.weight 1 = Matrix.diagonal (fun _ : Fin (n + 1) => (1 : ℝ)) := by
            funext a b; simp [Θ, Matrix.diagonal, Matrix.one_apply]
          rw [hw]
          exact hdiag (fun _ => 1) (fun i => by simp) I J
        · refine Real.sSup_le ?_ (by norm_num)
          rintro c ⟨I, J, hI, hJ, rfl⟩
          have hw : Θ.weight 2 = Matrix.diagonal (fun i : Fin (n + 1) => if i = 0 then (0 : ℝ) else 1) := by
            funext a b; by_cases hab : a = b <;> by_cases ha0 : a = 0 <;> simp [Θ, Matrix.diagonal, hab, ha0]
          rw [hw]
          exact hdiag (fun i => if i = 0 then 0 else 1) (fun i => by by_cases hi : i = 0 <;> simp [hi]) I J
      exact Finset.prod_le_one hnonneg hfac
  · exact cross_reset_nonzero_global n B α β hB hαβ hR

  /- @proof-region region.target-node.session.d54f5075b6fe66bd end -/

end
end Statlib.Imported

