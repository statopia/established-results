import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1390780488_50dabf10_71dd5846
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1647996769_6b77acde_e7f7367e
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2274593907_eeab0c21_95011788
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2866869847_cb0104e5_a40d99bb

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207




run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroUnivariate then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroUnivariate))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroUnivariate
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_1724977653_0ba523d2 : ∀ (s : ℝ) (hs : 3 / 2 < s),
    ∃ G : ℝ, 1 ≤ G ∧
      ∀ (f : (Fin 1 → ℝ) → ℝ), LNN.holderClass 1 s 1 f →
        ∀ (J : ℕ), 1 ≤ J → ∀(L : ℕ), 2*2^J-2≤L →
          ∃ R : LNN.FNNRep 1 L,
            R.width ≤ W0 1 ∧ R.rho ≤ G ∧
              (∀ n : ℕ, n ≤ L + 1 → R.p n ≤ 10) ∧
              (∀ x ∈ unitCube 1, R.toFun x = interp0 1 (2 ^ J) f x) := by
  /- @proof-region region.target-node.session.f8bd1393d6ebda1f begin -/
    have interp0_dyadic_tents : ∀ (f : (Fin 1→ℝ)→ℝ) (J : ℕ)
      (x : Fin 1→ℝ) (hx : x∈unitCube 1),
  interp0 1 (2^J) f x=f (fun _=>0)+(f (fun _=>1)-f (fun _=>0))*x 0+
        ∑j∈Finset.range J,∑k∈Finset.range (Statlib.Imported.ZeroUnivariate.Kj j),dyadicDetailCoeff f j k*max (Statlib.Imported.ZeroUnivariate.taujk j k (x 0)) 0 := statopia_math_node_1390780488_50dabf10.2.2.2.1
    have univariate_holder_value_bound : ∀ (s : ℝ) (f : (Fin 1→ℝ)→ℝ)
      (hf : LNN.holderClass 1 s 1 f) (x : Fin 1→ℝ) (hx : x∈LNN.cube 1),
  |f x|≤1 := statopia_math_node_1390780488_50dabf10.2.2.2.2
    have dyadic_chain_FNN_ledger : ∀ (b slope : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ)
      (J : ℕ) (hJ : 1≤J) (L : ℕ) (hDL : 2*2^J-2≤L),
  ∃ R : LNN.FNNRep 1 L, R.width≤10 ∧
        R.rho≤Real.sqrt (1+slope^2)*Real.exp
          ((∑j∈Finset.range J,∑k∈Finset.range (Statlib.Imported.ZeroUnivariate.Kj j),(a j k)^2)/2+
            ∑j∈Finset.range J,(delta j)^2) ∧
        ∀x∈unitCube 1,R.toFun x=b+slope*x 0+∑j∈Finset.range J,dyadicLevelValue a delta j (x 0) := statopia_math_node_2866869847_cb0104e5
    intro s hs
    obtain ⟨Cd, hCdpos, hCd⟩ := statopia_math_node_2274593907_eeab0c21 s hs
    set Q : ℝ := Real.rpow (2 : ℝ) (1 - min s 2 + (min s 2 - 3 / 2) / 2) with hQ
    refine ⟨3 * Real.exp ((2 * Cd) ^ 2 * max 1 ((1 - 2 * (Q * Q))⁻¹ + (1 - (Q * Q))⁻¹)
        + max 1 ((1 - (Real.rpow (2 : ℝ) (1 - min s 2) / Q)
            * (Real.rpow (2 : ℝ) (1 - min s 2) / Q))⁻¹)), ?_, ?_⟩
    · apply one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ)≤3)
      refine Real.one_le_exp ?_
      have h1 : (0 : ℝ) < max 1 ((1 - 2 * (Q * Q))⁻¹ + (1 - (Q * Q))⁻¹) :=
        lt_of_lt_of_le one_pos (le_max_left _ _)
      have h2 : (0 : ℝ) < max 1 ((1 - (Real.rpow (2 : ℝ) (1 - min s 2) / Q)
          * (Real.rpow (2 : ℝ) (1 - min s 2) / Q))⁻¹) :=
        lt_of_lt_of_le one_pos (le_max_left _ _)
      have h3 : (0 : ℝ) ≤ (2 * Cd) ^ 2 * max 1 ((1 - 2 * (Q * Q))⁻¹ + (1 - (Q * Q))⁻¹) :=
        mul_nonneg (sq_nonneg (2 * Cd)) h1.le
      linarith
    intro f hf J hJ L hDL
    have h_geom_le : ∀ (r : ℝ), 0 ≤ r → r < 1 → ∀ (n : ℕ),
        ∑ j ∈ Finset.range n, r ^ j ≤ (1 - r)⁻¹ := by
      intro r hr0 hr1 n
      have hpos : 0 < 1 - r := by linarith
      have hkey : (1 - r) * ∑ j ∈ Finset.range n, r ^ j = 1 - r ^ n := by
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
          ring
      have h1 : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) ≤ 1 := by
        have h3 : 0 ≤ r ^ n := pow_nonneg hr0 n
        nlinarith [hkey, h3]
      calc ∑ j ∈ Finset.range n, r ^ j
          = (∑ j ∈ Finset.range n, r ^ j) * (1 - r) * (1 - r)⁻¹ := by field_simp
        _ ≤ 1 * (1 - r)⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos.le)
        _ = (1 - r)⁻¹ := one_mul _
    have h_geom_two : ∀ (r : ℝ), 0 ≤ r → r < 1 / 2 → ∀ (n : ℕ),
        ∑ j ∈ Finset.range n, ((2 : ℝ) ^ j + 1) * r ^ j
          ≤ (1 - 2 * r)⁻¹ + (1 - r)⁻¹ := by
      intro r hr0 hr2 n
      have h2r0 : 0 ≤ 2 * r := by linarith
      have h2r1 : 2 * r < 1 := by linarith
      have hsplit : ∀ j : ℕ, ((2 : ℝ) ^ j + 1) * r ^ j = (2 * r) ^ j + r ^ j := by
        intro j
        rw [add_mul, one_mul, mul_pow]
      calc ∑ j ∈ Finset.range n, ((2 : ℝ) ^ j + 1) * r ^ j
          = ∑ j ∈ Finset.range n, ((2 * r) ^ j + r ^ j) :=
            Finset.sum_congr rfl (fun j _ => hsplit j)
        _ = ∑ j ∈ Finset.range n, (2 * r) ^ j + ∑ j ∈ Finset.range n, r ^ j :=
            Finset.sum_add_distrib
        _ ≤ (1 - 2 * r)⁻¹ + (1 - r)⁻¹ :=
            add_le_add (h_geom_le (2 * r) h2r0 h2r1 n) (h_geom_le r hr0 (by linarith) n)
    have h_rpow_pow : ∀ (j : ℕ) (θ : ℝ),
        Real.rpow (((2 ^ j : ℕ)) : ℝ) (-θ) = Real.rpow (2 : ℝ) (-(θ * (j : ℝ))) := by
      intro j θ
      have hcast : (((2 ^ j : ℕ)) : ℝ) = (2 : ℝ) ^ j := by
        rw [Nat.cast_pow]
        norm_num
      have h3 : Real.rpow (2 : ℝ) (((j : ℕ) : ℝ) * -θ)
          = Real.rpow (Real.rpow (2 : ℝ) ((j : ℕ) : ℝ)) (-θ) :=
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) ((j : ℕ) : ℝ) (-θ)
      rw [show ((j : ℕ) : ℝ) * -θ = -(θ * ((j : ℕ) : ℝ)) from by ring] at h3
      rw [hcast, ← Real.rpow_natCast (2 : ℝ) j]
      exact h3.symm
    have h_ledger : ∀ (C r : ℝ), 0 ≤ C → 0 ≤ r → r * r < 1 / 2 → ∀ (J : ℕ) (bb : ℕ → ℕ → ℝ),
        (∀ j, j < J → ∀ k, k ≤ 2 ^ j → |bb j k| ≤ C * r ^ j) →
        (∑ j ∈ Finset.range J, ∑ k ∈ Finset.range (2 ^ j + 1), (bb j k) ^ 2)
          ≤ C ^ 2 * ((1 - 2 * (r * r))⁻¹ + (1 - (r * r))⁻¹) := by
      intro C r hC hr0 hrr2 J bb hb
      have hrr0 : 0 ≤ r * r := mul_nonneg hr0 hr0
      have hsq : ∀ j : ℕ, (C * r ^ j) ^ 2 = C ^ 2 * (r * r) ^ j := by
        intro j
        rw [mul_pow]
        congr 1
        rw [show (r ^ j) ^ 2 = r ^ (j + j) from by rw [pow_add, pow_two],
          show j + j = 2 * j from by omega, pow_mul, sq]
      have hinner : ∀ j, j < J →
          (∑ k ∈ Finset.range (2 ^ j + 1), (bb j k) ^ 2)
            ≤ ((2 : ℝ) ^ j + 1) * (C ^ 2 * (r * r) ^ j) := by
        intro j hj
        have hCj : 0 ≤ C * r ^ j := mul_nonneg hC (pow_nonneg hr0 j)
        have hterm : ∀ k ∈ Finset.range (2 ^ j + 1), (bb j k) ^ 2 ≤ (C * r ^ j) ^ 2 := by
          intro k hk
          have h1 : |bb j k| ≤ C * r ^ j := hb j hj k (by have hk' := Finset.mem_range.mp hk; omega)
          have habs : (bb j k) ^ 2 = |bb j k| ^ 2 := (sq_abs (bb j k)).symm
          have hnn : 0 ≤ |bb j k| := abs_nonneg _
          rw [habs, sq_le_sq, abs_of_nonneg hnn, abs_of_nonneg hCj]
          exact h1
        calc ∑ k ∈ Finset.range (2 ^ j + 1), (bb j k) ^ 2
            ≤ ∑ k ∈ Finset.range (2 ^ j + 1), (C * r ^ j) ^ 2 := Finset.sum_le_sum hterm
          _ = ((2 ^ j + 1 : ℕ) : ℝ) * (C * r ^ j) ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = ((2 : ℝ) ^ j + 1) * (C ^ 2 * (r * r) ^ j) := by
              rw [hsq j]
              push_cast
              ring
      calc ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range (2 ^ j + 1), (bb j k) ^ 2
          ≤ ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j + 1) * (C ^ 2 * (r * r) ^ j) :=
            Finset.sum_le_sum (fun j hj => hinner j (Finset.mem_range.mp hj))
        _ = C ^ 2 * ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j + 1) * (r * r) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
        _ ≤ C ^ 2 * ((1 - 2 * (r * r))⁻¹ + (1 - (r * r))⁻¹) :=
            mul_le_mul_of_nonneg_left (h_geom_two (r * r) hrr0 hrr2 J) (sq_nonneg C)
    have h_ledger_delta : ∀ (σ : ℝ), 0 ≤ σ → σ < 1 → ∀ (J : ℕ),
        ∑ j ∈ Finset.range J, (σ ^ j) ^ 2 ≤ (1 - σ * σ)⁻¹ := by
      intro σ hσ0 hσ1 J
      have hσ2 : σ * σ < 1 := by nlinarith
      have hsq : ∀ j : ℕ, (σ ^ j) ^ 2 = (σ * σ) ^ j := by
        intro j
        rw [show (σ ^ j) ^ 2 = σ ^ (j + j) from by rw [pow_add, pow_two],
          show j + j = 2 * j from by omega, pow_mul, sq]
      calc ∑ j ∈ Finset.range J, (σ ^ j) ^ 2
          = ∑ j ∈ Finset.range J, (σ * σ) ^ j := Finset.sum_congr rfl (fun j _ => hsq j)
        _ ≤ (1 - σ * σ)⁻¹ := h_geom_le (σ * σ) (mul_nonneg hσ0 hσ0) hσ2 J
    have h_min_gt : 3 / 2 < min s 2 := lt_min hs (by norm_num)
    have h_kappa_pos : 0 < (min s 2 - 3 / 2) / 2 := by linarith
    have h_two_rho0 : 2 * Real.rpow (2 : ℝ) (-(min s 2)) = Real.rpow (2 : ℝ) (1 - min s 2) := by
      have h' : Real.rpow (2 : ℝ) (1 - min s 2)
          = Real.rpow (2 : ℝ) (-(min s 2)) * 2 := by
        have h := Real.rpow_add_natCast (x := 2) (by norm_num : (2 : ℝ) ≠ 0) (-(min s 2)) 1
        have hpow : (2 : ℝ) ^ (1 : ℕ) = 2 := by norm_num
        rw [hpow] at h
        have e : (-(min s 2) + (((1 : ℕ)) : ℝ)) = 1 - min s 2 := by
          push_cast
          ring
        rw [e] at h
        exact h
      rw [h']
      ring
    have hQ_sq : Q * Q
        = Real.rpow (2 : ℝ) ((1 - min s 2 + (min s 2 - 3 / 2) / 2) * (((2 : ℕ)) : ℝ)) := by
      have h1 : Real.rpow (2 : ℝ) (1 - min s 2 + (min s 2 - 3 / 2) / 2)
          * Real.rpow (2 : ℝ) (1 - min s 2 + (min s 2 - 3 / 2) / 2)
          = (Real.rpow (2 : ℝ) (1 - min s 2 + (min s 2 - 3 / 2) / 2)) ^ (2 : ℕ) := by ring
      have h2 : (Real.rpow (2 : ℝ) (1 - min s 2 + (min s 2 - 3 / 2) / 2)) ^ (2 : ℕ)
          = Real.rpow (2 : ℝ) ((1 - min s 2 + (min s 2 - 3 / 2) / 2) * (((2 : ℕ)) : ℝ)) := by
        have h := Real.rpow_mul_natCast (x := 2) (by norm_num : (0 : ℝ) ≤ 2)
          (1 - min s 2 + (min s 2 - 3 / 2) / 2) 2
        exact h.symm
      rw [hQ, h1, h2]
    have h_ratio : 2 * (Q * Q) < 1 := by
      have hpow : (2 : ℝ) ^ (1 : ℕ) = 2 := by norm_num
      have hE : Real.rpow (2 : ℝ) ((1 - min s 2 + (min s 2 - 3 / 2) / 2) * (((2 : ℕ)) : ℝ)) * 2
          = Real.rpow (2 : ℝ)
              ((1 - min s 2 + (min s 2 - 3 / 2) / 2) * (((2 : ℕ)) : ℝ) + (((1 : ℕ)) : ℝ)) := by
        have h := Real.rpow_add_natCast (x := 2) (by norm_num : (2 : ℝ) ≠ 0)
          ((1 - min s 2 + (min s 2 - 3 / 2) / 2) * (((2 : ℕ)) : ℝ)) 1
        rw [hpow] at h
        exact h.symm
      have hlt : Real.rpow (2 : ℝ)
          ((1 - min s 2 + (min s 2 - 3 / 2) / 2) * (((2 : ℕ)) : ℝ) + (((1 : ℕ)) : ℝ)) < 1 := by
        refine (Real.rpow_lt_one_iff_of_pos (by norm_num : (0 : ℝ) < 2)).2
          (Or.inl ⟨by norm_num, ?_⟩)
        push_cast
        linarith [h_min_gt]
      calc 2 * (Q * Q)
          = 2 * Real.rpow (2 : ℝ) ((1 - min s 2 + (min s 2 - 3 / 2) / 2) * (((2 : ℕ)) : ℝ)) := by
            rw [hQ_sq]
        _ = Real.rpow (2 : ℝ) ((1 - min s 2 + (min s 2 - 3 / 2) / 2) * (((2 : ℕ)) : ℝ)) * 2 := by
            ring
        _ = Real.rpow (2 : ℝ)
              ((1 - min s 2 + (min s 2 - 3 / 2) / 2) * (((2 : ℕ)) : ℝ) + (((1 : ℕ)) : ℝ)) := hE
        _ < 1 := hlt
    have h_ratio_sq : Q * Q < 1 / 2 := by linarith
    have hQ_pos : 0 < Q := by
      rw [hQ]
      exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
    have hU_pos : 0 < Real.rpow (2 : ℝ) (1 - min s 2) :=
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
    have hsig_pos : 0 < Real.rpow (2 : ℝ) (1 - min s 2) / Q := div_pos hU_pos hQ_pos
    have hsig_lt_one : Real.rpow (2 : ℝ) (1 - min s 2) / Q < 1 := by
      rw [div_lt_one hQ_pos, hQ]
      refine (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 ?_
      linarith [h_kappa_pos]
    have hC1_pos : 0 < (1 - 2 * (Q * Q))⁻¹ + (1 - (Q * Q))⁻¹ := by
      have h1 : (0 : ℝ) < 1 - 2 * (Q * Q) := by linarith
      have h2 : (0 : ℝ) < 1 - Q * Q := by linarith
      have h3 : (0 : ℝ) < (1 - 2 * (Q * Q))⁻¹ := by positivity
      have h4 : (0 : ℝ) < (1 - Q * Q)⁻¹ := by positivity
      linarith
    have hC2_pos : 0 < (1 - (Real.rpow (2 : ℝ) (1 - min s 2) / Q)
        * (Real.rpow (2 : ℝ) (1 - min s 2) / Q))⁻¹ := by
      have h2 : (Real.rpow (2 : ℝ) (1 - min s 2) / Q)
          * (Real.rpow (2 : ℝ) (1 - min s 2) / Q) < 1 := by
        nlinarith [hsig_pos, hsig_lt_one]
      have h3 : (0 : ℝ) < 1 - (Real.rpow (2 : ℝ) (1 - min s 2) / Q)
          * (Real.rpow (2 : ℝ) (1 - min s 2) / Q) := by linarith
      positivity
    have hG_one :
        1 ≤ Real.exp (((2 * Cd) ^ 2 * ((1 - 2 * (Q * Q))⁻¹ + (1 - (Q * Q))⁻¹)) / 2
          + (1 - (Real.rpow (2 : ℝ) (1 - min s 2) / Q)
              * (Real.rpow (2 : ℝ) (1 - min s 2) / Q))⁻¹) := by
      refine Real.one_le_exp ?_
      have hp : (0 : ℝ) ≤ (2 * Cd) ^ 2 * ((1 - 2 * (Q * Q))⁻¹ + (1 - (Q * Q))⁻¹) :=
        mul_nonneg (sq_nonneg (2 * Cd)) hC1_pos.le
      linarith
    have h_depth : 2 * 2 ^ J - 2 = 2 * (2 ^ J - 1) := by
      have h1 : 1 ≤ 2 ^ J := by
        have h' : 0 < 2 ^ J := pow_pos (by norm_num) J
        omega
      omega
    have h_coeff2 : ∀ (j k : ℕ), k + 1 ≤ 2 ^ j →
        |f (gridVertex 1 (2 * 2 ^ j) (fun _ : Fin 1 => 2 * k + 1))
          - (f (gridVertex 1 (2 ^ j) (fun _ : Fin 1 => k))
              + f (gridVertex 1 (2 ^ j) (fun _ : Fin 1 => k + 1))) / 2|
          ≤ Cd * Real.rpow (2 : ℝ) (-(min s 2 * (j : ℝ))) := by
      intro j k hk
      have hj : 1 ≤ 2 ^ j := by
        have hpos : 0 < 2 ^ j := pow_pos (by norm_num) j
        omega
      have h := hCd f hf (2 ^ j) hj k hk
      rwa [h_rpow_pow j (min s 2)] at h
    have h_coeff_pow : ∀ (j k : ℕ), k + 1 ≤ 2 ^ j →
        |f (gridVertex 1 (2 * 2 ^ j) (fun _ : Fin 1 => 2 * k + 1))
          - (f (gridVertex 1 (2 ^ j) (fun _ : Fin 1 => k))
              + f (gridVertex 1 (2 ^ j) (fun _ : Fin 1 => k + 1))) / 2|
          ≤ Cd * (Real.rpow (2 : ℝ) (-(min s 2))) ^ j := by
      intro j k hk
      have h := h_coeff2 j k hk
      have he : Real.rpow (2 : ℝ) (-(min s 2 * (j : ℝ)))
          = (Real.rpow (2 : ℝ) (-(min s 2))) ^ j := by
        rw [show -(min s 2 * (j : ℝ)) = (-(min s 2)) * (j : ℝ) from by ring]
        exact Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-(min s 2)) j
      rwa [he] at h
    have hW0 : W0 1 = 24 := by
      simp only [W0]
      norm_num
    have h_width_le : ∀ (L : ℕ) (N : FNNRep 1 L),
        (∀ n : ℕ, n ≤ L + 1 → N.p n ≤ 10) → N.width ≤ W0 1 := by
      intro L N hN
      rw [hW0]
      have hsup : N.width ≤ 10 := by
        simp only [width]
        refine Finset.sup_le ?_
        intro l hl
        exact hN l (by have h := Finset.mem_range.mp hl; omega)
      omega
    have h_sum_pow : ∀ n : ℕ, ∑ j ∈ Finset.range n, (2 : ℕ) ^ j = 2 ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have h1 : 0 < 2 ^ k := by positivity
        omega
    have h_sig_nonneg : ∀ (h m t : ℝ), 0 ≤ max (h / 2 - |t - m|) 0 :=
      fun _ _ _ => le_max_right _ _
    have hprod1 : ∀ (g : Fin 1 → ℝ), (∏ j : Fin 1, g j) = g 0 := by
      intro g
      have h1 : ∀ j : Fin 1, g j = g 0 := by
        intro j
        congr 1
        exact Fin.ext (by have hj := j.isLt; have h0 := (0 : Fin 1).isLt; omega)
      calc (∏ j : Fin 1, g j) = ∏ _j : Fin 1, g 0 := Finset.prod_congr rfl (fun j _ => h1 j)
        _ = (g 0) ^ (Finset.univ : Finset (Fin 1)).card := Finset.prod_const _
        _ = g 0 := by simp
    have h_gw_one : ∀ (K : ℕ) (τ : Fin 1 → ℕ) (x : Fin 1 → ℝ),
        gridWeight 1 K τ x
          = max 0 (1 - |(K : ℝ) * x ⟨0, Nat.zero_lt_one⟩
              - ((τ ⟨0, Nat.zero_lt_one⟩ : ℕ) : ℝ)|) := by
      intro K τ x
      show (∏ j : Fin 1, max 0 (1 - |(K : ℝ) * x j - (τ j : ℝ)|)) = _
      exact hprod1 _
    have h_gw_at : ∀ (K c : ℕ) (x : Fin 1 → ℝ),
        gridWeight 1 K (fun _ : Fin 1 => c) x
          = max 0 (1 - |(K : ℝ) * x ⟨0, Nat.zero_lt_one⟩ - (c : ℝ)|) := by
      intro K c x
      rw [h_gw_one K (fun _ : Fin 1 => c) x]
    have h_gw_zero : ∀ (K c : ℕ) (x : Fin 1 → ℝ),
        1 ≤ |(K : ℝ) * x ⟨0, Nat.zero_lt_one⟩ - (c : ℝ)| →
        gridWeight 1 K (fun _ : Fin 1 => c) x = 0 := by
      intro K c x h
      rw [h_gw_at K c x]
      exact max_eq_left (sub_nonpos.mpr h)
    have h_scale : ∀ (j : ℕ) (d : ℝ),
        |d| ≤ Cd * (Real.rpow (2 : ℝ) (-(min s 2))) ^ j →
        |2 * d * (2 : ℝ) ^ j|
          ≤ 2 * Cd * (Real.rpow (2 : ℝ) (1 - min s 2)) ^ j := by
      intro j d hd
      have hu2 : Real.rpow (2 : ℝ) (-(min s 2)) * 2 = Real.rpow (2 : ℝ) (1 - min s 2) := by
        rw [mul_comm]
        exact h_two_rho0
      have hkey : (Real.rpow (2 : ℝ) (-(min s 2))) ^ j * (2 : ℝ) ^ j
          = (Real.rpow (2 : ℝ) (1 - min s 2)) ^ j := by
        rw [← mul_pow, ← hu2]
      have hcoef : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ j := by positivity
      have habs : |2 * d * (2 : ℝ) ^ j| = (2 * (2 : ℝ) ^ j) * |d| := by
        rw [show (2 : ℝ) * d * (2 : ℝ) ^ j = (2 * (2 : ℝ) ^ j) * d from by ring, abs_mul,
          abs_of_nonneg hcoef]
      rw [habs]
      calc (2 * (2 : ℝ) ^ j) * |d|
          ≤ (2 * (2 : ℝ) ^ j) * (Cd * (Real.rpow (2 : ℝ) (-(min s 2))) ^ j) :=
            mul_le_mul_of_nonneg_left hd hcoef
        _ = 2 * Cd * ((Real.rpow (2 : ℝ) (-(min s 2))) ^ j * (2 : ℝ) ^ j) := by ring
        _ = 2 * Cd * (Real.rpow (2 : ℝ) (1 - min s 2)) ^ j := by rw [hkey]
    have hu_sq : Real.rpow (2 : ℝ) (1 - min s 2) * Real.rpow (2 : ℝ) (1 - min s 2) < 1 / 2 := by
      have hsq : Real.rpow (2 : ℝ) (1 - min s 2) * Real.rpow (2 : ℝ) (1 - min s 2)
          = Real.rpow (2 : ℝ) ((1 - min s 2) * (((2 : ℕ)) : ℝ)) := by
        rw [show Real.rpow (2 : ℝ) (1 - min s 2) * Real.rpow (2 : ℝ) (1 - min s 2)
            = (Real.rpow (2 : ℝ) (1 - min s 2)) ^ (2 : ℕ) from by ring]
        exact (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (1 - min s 2) 2).symm
      have hstep : Real.rpow (2 : ℝ) ((1 - min s 2) * (((2 : ℕ)) : ℝ)) * 2
          = Real.rpow (2 : ℝ) ((1 - min s 2) * (((2 : ℕ)) : ℝ) + (((1 : ℕ)) : ℝ)) := by
        have h := Real.rpow_add_natCast (x := 2) (by norm_num : (2 : ℝ) ≠ 0)
          ((1 - min s 2) * (((2 : ℕ)) : ℝ)) 1
        have hp : (2 : ℝ) ^ (1 : ℕ) = 2 := by norm_num
        rw [hp] at h
        exact h.symm
      have hlt : Real.rpow (2 : ℝ) ((1 - min s 2) * (((2 : ℕ)) : ℝ) + (((1 : ℕ)) : ℝ)) < 1 := by
        refine (Real.rpow_lt_one_iff_of_pos (by norm_num : (0 : ℝ) < 2)).2
          (Or.inl ⟨by norm_num, ?_⟩)
        push_cast
        linarith [h_min_gt]
      have h2 : (2 : ℝ) * Real.rpow (2 : ℝ) ((1 - min s 2) * (((2 : ℕ)) : ℝ)) < 1 := by
        have hc : (2 : ℝ) * Real.rpow (2 : ℝ) ((1 - min s 2) * (((2 : ℕ)) : ℝ))
            = Real.rpow (2 : ℝ) ((1 - min s 2) * (((2 : ℕ)) : ℝ)) * 2 := by ring
        rw [hc, hstep]
        exact hlt
      nlinarith [hsq, h2]
    have h_sum_sq : ∀ (dd : ℕ → ℕ → ℝ),
        (∀ j k, k + 1 ≤ 2 ^ j →
          |dd j k| ≤ Cd * (Real.rpow (2 : ℝ) (-(min s 2))) ^ j) →
        (∑ j ∈ Finset.range J, ∑ k ∈ Finset.range (2 ^ j + 1),
            (if k < 2 ^ j then 2 * dd j k * (2 : ℝ) ^ j else 0) ^ 2)
          ≤ (2 * Cd) ^ 2 * ((1 - 2 * (Real.rpow (2 : ℝ) (1 - min s 2)
                * Real.rpow (2 : ℝ) (1 - min s 2)))⁻¹
              + (1 - Real.rpow (2 : ℝ) (1 - min s 2)
                  * Real.rpow (2 : ℝ) (1 - min s 2))⁻¹) := by
      intro dd hd
      refine h_ledger (2 * Cd) (Real.rpow (2 : ℝ) (1 - min s 2))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCdpos.le) hU_pos.le hu_sq J _ ?_
      intro j hj k hk
      by_cases hc : k < 2 ^ j
      · rw [if_pos hc]
        exact h_scale j (dd j k) (hd j k (by omega))
      · rw [if_neg hc, abs_zero]
        exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCdpos.le)
          (pow_nonneg hU_pos.le j)
    have h_subOpNorm_nonneg : ∀ (m p : ℕ) (W : Matrix (Fin m) (Fin p) ℝ)
        (I : Finset (Fin m)) (Js : Finset (Fin p)), 0 ≤ subOpNorm W I Js := by
      intro m p W I Js
      refine Real.sSup_nonneg ?_
      rintro y ⟨x, hx, rfl⟩
      exact Real.sqrt_nonneg _
    have h_ssnpLayer_nonneg : ∀ (L : ℕ) (N : FNNRep 1 L) (l : ℕ), 0 ≤ N.ssnpLayer l := by
      intro L N l
      refine Real.sSup_nonneg ?_
      rintro c ⟨I, hI, J, hJ, rfl⟩
      exact h_subOpNorm_nonneg _ _ _ _ _
    have h_ssnpLayer_le : ∀ (L : ℕ) (N : FNNRep 1 L) (l : ℕ) (K : ℝ), 0 ≤ K →
        (∀ I ∈ N.rowFamAbove l, ∀ J ∈ N.rowFam l, subOpNorm (N.W l) I J ≤ K) →
        N.ssnpLayer l ≤ K := by
      intro L N l K hK h
      refine Real.sSup_le ?_ hK
      rintro c ⟨I, hI, J, hJ, rfl⟩
      exact h I hI J hJ
    have h_sig_le : ∀ (h m t : ℝ), 0 ≤ h → max (h / 2 - |t - m|) 0 ≤ h / 2 := by
      intro h m t hh
      refine max_le ?_ (div_nonneg hh (by norm_num))
      have h' := add_le_add_left (neg_nonpos.mpr (abs_nonneg (t - m))) (h / 2)
      simpa using h'
    have h_prod_exp : ∀ (L : ℕ) (c : ℕ → ℝ),
        (∀ l ∈ Finset.range (L + 1), -1 ≤ c l) →
        (∏ l ∈ Finset.range (L + 1), (1 + c l))
          ≤ Real.exp (∑ l ∈ Finset.range (L + 1), c l) := by
      intro L c hc
      have h1 : ∀ l ∈ Finset.range (L + 1), (1 + c l) ≤ Real.exp (c l) := by
        intro l _
        have h := Real.add_one_le_exp (c l)
        linarith
      calc (∏ l ∈ Finset.range (L + 1), (1 + c l))
          ≤ ∏ l ∈ Finset.range (L + 1), Real.exp (c l) :=
            Finset.prod_le_prod (fun l hl => by have := hc l hl; linarith) h1
        _ = Real.exp (∑ l ∈ Finset.range (L + 1), c l) := by rw [Real.exp_sum]
    have h_rho_le_exp : ∀ (L : ℕ) (N : FNNRep 1 L) (c : ℕ → ℝ),
        (∀ l ∈ Finset.range (L + 1), N.ssnpLayer l ≤ 1 + c l) →
        (∀ l ∈ Finset.range (L + 1), -1 ≤ c l) →
        N.rho ≤ Real.exp (∑ l ∈ Finset.range (L + 1), c l) := by
      intro L N c hc hc1
      calc N.rho
          ≤ ∏ l ∈ Finset.range (L + 1), (1 + c l) :=
            Finset.prod_le_prod (fun l _ => h_ssnpLayer_nonneg L N l) hc
        _ ≤ Real.exp (∑ l ∈ Finset.range (L + 1), c l) := h_prod_exp L c hc1
    have h_rho_from_layers : ∀ (L : ℕ) (N : FNNRep 1 L) (S1 S2 : ℝ),
        (∃ c : ℕ → ℝ, (∀ l ∈ Finset.range (L + 1), N.ssnpLayer l ≤ 1 + c l) ∧
          (∀ l ∈ Finset.range (L + 1), -1 ≤ c l) ∧
          (∑ l ∈ Finset.range (L + 1), c l) ≤ S1 / 2 + S2) →
        N.rho ≤ Real.exp (S1 / 2 + S2) := by
      intro L N S1 S2 h
      obtain ⟨c, hc, hc1, hsum⟩ := h
      exact le_trans (h_rho_le_exp L N c hc hc1) (Real.exp_le_exp_of_le hsum)
    have h_width_final : ∀ (R : FNNRep 1 L),
        (∀ n : ℕ, n ≤ L + 1 → R.p n ≤ 10) → R.width ≤ W0 1 :=
      fun R hR => h_width_le L R hR
    have h_rho_final : ∀ (r S1 S2 : ℝ), r ≤ Real.exp (S1 / 2 + S2) →
        S1 ≤ (2 * Cd) ^ 2 * ((1 - 2 * (Q * Q))⁻¹ + (1 - (Q * Q))⁻¹) →
        S2 ≤ (1 - (Real.rpow (2 : ℝ) (1 - min s 2) / Q)
            * (Real.rpow (2 : ℝ) (1 - min s 2) / Q))⁻¹ →
        r ≤ Real.exp ((2 * Cd) ^ 2 * max 1 ((1 - 2 * (Q * Q))⁻¹ + (1 - (Q * Q))⁻¹)
          + max 1 ((1 - (Real.rpow (2 : ℝ) (1 - min s 2) / Q)
              * (Real.rpow (2 : ℝ) (1 - min s 2) / Q))⁻¹)) := by
      intro r S1 S2 h1 h2 h3
      refine le_trans h1 (Real.exp_le_exp_of_le ?_)
      have hA : (2 * Cd) ^ 2 * ((1 - 2 * (Q * Q))⁻¹ + (1 - (Q * Q))⁻¹)
          ≤ (2 * Cd) ^ 2 * max 1 ((1 - 2 * (Q * Q))⁻¹ + (1 - (Q * Q))⁻¹) :=
        mul_le_mul_of_nonneg_left (le_max_right 1 _) (sq_nonneg (2 * Cd))
      have hB : (1 - (Real.rpow (2 : ℝ) (1 - min s 2) / Q)
          * (Real.rpow (2 : ℝ) (1 - min s 2) / Q))⁻¹
          ≤ max 1 ((1 - (Real.rpow (2 : ℝ) (1 - min s 2) / Q)
              * (Real.rpow (2 : ℝ) (1 - min s 2) / Q))⁻¹) := le_max_right 1 _
      have hX : (0 : ℝ) ≤ (2 * Cd) ^ 2 * ((1 - 2 * (Q * Q))⁻¹ + (1 - (Q * Q))⁻¹) :=
        mul_nonneg (sq_nonneg (2 * Cd)) hC1_pos.le
      linarith
    let sigma : ℝ := Real.rpow (2:ℝ) (1-min s 2)/Q
    let delta : ℕ→ℝ := fun j=>sigma^j
    let aa : ℕ→ℕ→ℝ := fun j k=>if k<2^j then dyadicDetailCoeff f j k/delta j else 0
    have hdpos : ∀j,0<delta j := fun j=>pow_pos hsig_pos j
    have hcancel : ∀j, Q^j*delta j=(Real.rpow (2:ℝ) (1-min s 2))^j := by
      intro j
      dsimp only [delta,sigma]
      rw [←mul_pow]
      congr 1
      field_simp [ne_of_gt hQ_pos]
    have haa : ∀j,j<J→∀k,k≤2^j→|aa j k|≤(2*Cd)*Q^j := by
      intro j hj k hk
      by_cases hkin : k<2^j
      · have hc := h_scale j
          (f (gridVertex 1 (2*2^j) (fun _:Fin 1=>2*k+1))-
            (f (gridVertex 1 (2^j) (fun _:Fin 1=>k))+f (gridVertex 1 (2^j) (fun _:Fin 1=>k+1)))/2)
          (h_coeff_pow j k (by omega))
        dsimp only [aa]
        rw [if_pos hkin,abs_div,abs_of_pos (hdpos j)]
        apply (div_le_iff₀ (hdpos j)).2
        calc |dyadicDetailCoeff f j k|≤(2*Cd)*(Real.rpow (2:ℝ) (1-min s 2))^j := hc
          _ = (2*Cd)*Q^j*delta j := by rw [←hcancel j]; ring
      · simp only [aa,if_neg hkin,abs_zero]
        positivity
    let S1 : ℝ := ∑j∈Finset.range J,∑k∈Finset.range (Statlib.Imported.ZeroUnivariate.Kj j),(aa j k)^2
    let S2 : ℝ := ∑j∈Finset.range J,(delta j)^2
    have hS1 : S1≤(2*Cd)^2*((1-2*(Q*Q))⁻¹+(1-Q*Q)⁻¹) := by
      apply le_trans ?_ (h_ledger (2*Cd) Q (by positivity) hQ_pos.le h_ratio_sq J aa haa)
      unfold S1 Statlib.Imported.ZeroUnivariate.Kj
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
        (fun k hk hnk=>sq_nonneg _)
    have hS2 : S2≤(1-sigma*sigma)⁻¹ := h_ledger_delta sigma hsig_pos.le hsig_lt_one J
    obtain ⟨R,hRw,hRrho,hRf⟩ := dyadic_chain_FNN_ledger (f (fun _:Fin 1=>0))
      (f (fun _:Fin 1=>1)-f (fun _:Fin 1=>0)) aa delta J hJ L hDL
    have hf0 : |f (fun _:Fin 1=>0)|≤1 := univariate_holder_value_bound s f hf _ (by
      intro i hi; norm_num)
    have hf1 : |f (fun _:Fin 1=>1)|≤1 := univariate_holder_value_bound s f hf _ (by
      intro i hi; norm_num)
    have hsl : |f (fun _:Fin 1=>1)-f (fun _:Fin 1=>0)|≤2 := by
      calc _ ≤ |f (fun _:Fin 1=>1)|+|f (fun _:Fin 1=>0)| := by
              simpa using abs_sub_le (f (fun _:Fin 1=>1)) 0 (f (fun _:Fin 1=>0))
        _ ≤ 2 := by linarith
    have hslope : Real.sqrt (1+(f (fun _:Fin 1=>1)-f (fun _:Fin 1=>0))^2)≤3 := by
      have hsl2 := mul_self_le_mul_self (abs_nonneg _) hsl
      rw [←pow_two,←pow_two,sq_abs] at hsl2
      have hsq := Real.sq_sqrt (by positivity : (0:ℝ)≤1+(f (fun _:Fin 1=>1)-f (fun _:Fin 1=>0))^2)
      have hn := Real.sqrt_nonneg (1+(f (fun _:Fin 1=>1)-f (fun _:Fin 1=>0))^2)
      nlinarith
    refine ⟨R,hRw.trans (by norm_num [W0]),?_,?_,?_⟩
    · have he := h_rho_final (Real.exp (S1/2+S2)) S1 S2 le_rfl hS1 hS2
      apply hRrho.trans
      apply le_trans (mul_le_mul_of_nonneg_right hslope (Real.exp_nonneg _))
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    · intro n hn
      exact (Finset.le_sup (f:=R.p) (Finset.mem_range.mpr (by omega))).trans hRw
    · intro x hx
      rw [hRf x hx,interp0_dyadic_tents f J x hx]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      unfold dyadicLevelValue
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k<2^j := Finset.mem_range.mp hk
      dsimp only [aa]
      rw [if_pos hk']
      field_simp [ne_of_gt (hdpos j)]
  /- @proof-region region.target-node.session.f8bd1393d6ebda1f end -/

end

end Statlib.Imported

