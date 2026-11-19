import Lean
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Vocabulary
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Base
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ProvedNodes.Node_4266814103_b93e81a1_a3764219
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ProvedNodes.Node_663689043_dda388d6_47f76ada
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ExternalNodes.Node_eda95299096849249963

namespace PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516



open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet
open ReLUNet

open scoped BigOperators
namespace Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
namespace Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet

set_option autoImplicit false in
theorem statopia_math_node_1051917616_c6babf79 : ∀ (k m B : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hkm : k ≤ 2 ^ m)
    (hmk : 2 ^ (m - 1) < k) (hB : 1 ≤ B)
    (N : Net B) (hN0 : N.dims 0 = 2) (hN1 : N.dims (B + 1) = 1)
    (hwidth : ∀ t : ℕ, t ≤ B + 1 → N.dims t ≤ 9)
    (hrho : rho N ≤ 3 * Real.sqrt (2 * Real.exp 1)),
    SSNN (m * B) (10 * k) k ((3 * Real.sqrt (2 * Real.exp 1)) ^ m)
      (dyadicPhi (fun u v : ℝ => evalScalar N hN1
        (hN0.symm ▸ (fun i : Fin 2 => if i = 0 then u else v))) k m) := by
  /- @proof-region region.target-node.session.17e95a459f441761 begin -/
  intro k m B hk hm hkm hmk hB N h0 h1 hwidth hrho
  set psi : ℝ → ℝ → ℝ := fun u v =>
    evalScalar N h1
      (h0.symm ▸ (fun i : Fin 2 => if i = (0 : Fin 2) then u else v)) with hpsi
  suffices h : ∃ (C : Net (m * B)) (hC0 : C.dims 0 = k) (hC1 : C.dims (m * B + 1) = 1),
      IsFNN C k (10 * k) ∧ rho C ≤ (3 * Real.sqrt (2 * Real.exp 1)) ^ m ∧
      ∀ x : Fin k → ℝ, dyadicPhi psi k m x = evalScalar C hC1 (hC0.symm ▸ x) by
    obtain ⟨C, hC0, hC1, hFNN, hCrho, hev⟩ := h
    exact ⟨C, hC0, hC1, hFNN, hCrho, hev⟩
  -- Padding network: hidden depth `0`, computes `x ↦ dyadicPad k x`, with `rho ≤ 1`.
  have padNet : ∃ (P : Net 0) (hP0 : P.dims 0 = k) (hP1 : P.dims 1 = 2 ^ m),
      (∀ t, t ≤ 1 → P.dims t ≤ 10 * k) ∧ rho P ≤ 1 ∧
      (∀ x : Fin k → ℝ, evalAux P 1 le_rfl (hP0.symm ▸ x) =
        fun i : Fin (P.dims 1) => dyadicPad k x (i : ℕ)) ∧
      matOpNorm ((P.W ⟨0, by omega⟩).submatrix
        (fun i : {i // i ∈ (Finset.univ : Finset (Fin (P.dims 1)))} => i.1)
        (fun j : {j // j ∈ (Finset.univ : Finset (Fin (P.dims 0)))} => j.1)) ≤ rho P := by
    let pd : ℕ → ℕ := fun t => if t = 0 then k else 2 ^ m
    let P : Net 0 :=
      { dims := pd
        W := fun t => Matrix.of (fun (i : Fin (pd (t.1 + 1))) (j : Fin (pd t.1)) =>
          if (i : ℕ) = (j : ℕ) then 1 else 0)
        b := fun t => fun (i : Fin (pd (t.1 + 1))) => if (i : ℕ) < k then 0 else 1 }
    have hk10 : k ≤ 10 * k := by omega
    have h2m : 2 ^ m ≤ 10 * k := by
      have h2 : 2 ^ m ≤ 2 * 2 ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ n =>
          rw [Nat.succ_sub_one, pow_succ]
          omega
      omega
    have hP0 : P.dims 0 = k := rfl
    have hP1 : P.dims 1 = 2 ^ m := rfl
    have hPw : ∀ t, t ≤ 1 → P.dims t ≤ 10 * k := by
      intro t ht
      have ht' : t = 0 ∨ t = 1 := by omega
      rcases ht' with rfl | rfl
      · exact hk10
      · exact h2m
    have hPev : ∀ x : Fin k → ℝ, evalAux P 1 le_rfl x =
        fun i : Fin (P.dims 1) => dyadicPad k x (i : ℕ) := by
      intro x
      funext i
      have hlayer : evalAux P 1 le_rfl x i =
          (P.W ⟨0, by omega⟩).mulVec x i + P.b ⟨0, by omega⟩ i := rfl
      rw [hlayer]
      have hmv : (P.W ⟨0, by omega⟩).mulVec x i =
          ∑ j : Fin k, (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) * x j := rfl
      rw [hmv]
      by_cases hi : (i : ℕ) < k
      · have hb : P.b ⟨0, by omega⟩ i = 0 := by simp [P, pd, hi]
        have hsum : (∑ j : Fin k, (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) * x j)
            = x ⟨(i : ℕ), hi⟩ := by
          refine (Finset.sum_eq_single (⟨(i : ℕ), hi⟩ : Fin k) ?_ ?_).trans ?_
          · intro j _ hj
            rw [if_neg (fun h : (i : ℕ) = (j : ℕ) => hj (Fin.ext h.symm)), zero_mul]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
          · rw [if_pos rfl, one_mul]
        rw [hsum, hb, add_zero]
        simp [dyadicPad, hi]
      · have hb : P.b ⟨0, by omega⟩ i = 1 := by simp [P, pd, hi]
        have hsum : (∑ j : Fin k, (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0) * x j) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro j _
          rw [if_neg (fun h : (i : ℕ) = (j : ℕ) => hi (h.symm ▸ j.isLt)), zero_mul]
        rw [hsum, hb, zero_add]
        simp [dyadicPad, hi]
    have hsparse : ∀ (I : Finset (Fin (P.dims 1))) (J : Finset (Fin (P.dims 0))),
        matOpNorm ((P.W ⟨0, by omega⟩).submatrix (fun i : {i // i ∈ I} => i.1)
          (fun j : {j // j ∈ J} => j.1)) ≤ 1 := by
      intro I J
      set A : Matrix {i // i ∈ I} {j // j ∈ J} ℝ :=
        (P.W ⟨0, by omega⟩).submatrix (fun i : {i // i ∈ I} => i.1)
          (fun j : {j // j ∈ J} => j.1) with hA
      have hAentry : ∀ (i : {i // i ∈ I}) (j : {j // j ∈ J}),
          A i j = if ((i.1.1 : ℕ) = (j.1.1 : ℕ)) then (1 : ℝ) else 0 := by
        intro i j
        rw [hA]
        rfl
      have hrowuniq : ∀ (i : {i // i ∈ I}) (j j' : {j // j ∈ J}),
          ((i.1.1 : ℕ) = (j.1.1 : ℕ)) → ((i.1.1 : ℕ) = (j'.1.1 : ℕ)) → j = j' := by
        rintro i j j' h1 h2
        exact Subtype.ext (Fin.ext (by omega))
      have hcoluniq : ∀ (j : {j // j ∈ J}) (i i' : {i // i ∈ I}),
          ((i.1.1 : ℕ) = (j.1.1 : ℕ)) → ((i'.1.1 : ℕ) = (j.1.1 : ℕ)) → i = i' := by
        rintro j i i' h1 h2
        exact Subtype.ext (Fin.ext (by omega))
      have hrow : ∀ (w : {j // j ∈ J} → ℝ) (i : {i // i ∈ I}),
          (A.mulVec w i) ^ 2 = ∑ j : {j // j ∈ J},
            (if ((i.1.1 : ℕ) = (j.1.1 : ℕ)) then w j ^ 2 else 0) := by
        intro w i
        have hterm : (A.mulVec w i) = ∑ j : {j // j ∈ J},
            (if ((i.1.1 : ℕ) = (j.1.1 : ℕ)) then w j else 0) := by
          rw [show (A.mulVec w i) = ∑ j : {j // j ∈ J}, A i j * w j from rfl]
          exact Finset.sum_congr rfl (fun j _ => by
            rw [hAentry i j]
            by_cases hc : ((i.1.1 : ℕ) = (j.1.1 : ℕ)) <;> simp [hc])
        rw [hterm]
        by_cases hex : ∃ j : {j // j ∈ J}, ((i.1.1 : ℕ) = (j.1.1 : ℕ))
        · obtain ⟨j₀, hj₀⟩ := hex
          have hlhs : (∑ j : {j // j ∈ J},
              (if ((i.1.1 : ℕ) = (j.1.1 : ℕ)) then w j else 0)) = w j₀ := by
            rw [Finset.sum_eq_single j₀
              (fun j _ hj => by
                rw [if_neg (fun h => hj (hrowuniq i j j₀ h hj₀))])
              (fun hmem => absurd (Finset.mem_univ _) hmem), if_pos hj₀]
          have hrhs : (∑ j : {j // j ∈ J},
              (if ((i.1.1 : ℕ) = (j.1.1 : ℕ)) then w j ^ 2 else 0)) = w j₀ ^ 2 := by
            rw [Finset.sum_eq_single j₀
              (fun j _ hj => by
                rw [if_neg (fun h => hj (hrowuniq i j j₀ h hj₀))])
              (fun hmem => absurd (Finset.mem_univ _) hmem), if_pos hj₀]
          rw [hlhs, hrhs]
        · have hlhs : (∑ j : {j // j ∈ J},
              (if ((i.1.1 : ℕ) = (j.1.1 : ℕ)) then w j else 0)) = 0 := by
            refine Finset.sum_eq_zero (fun j _ => ?_)
            rw [if_neg (fun h => hex ⟨j, h⟩)]
          have hrhs : (∑ j : {j // j ∈ J},
              (if ((i.1.1 : ℕ) = (j.1.1 : ℕ)) then w j ^ 2 else 0)) = 0 := by
            refine Finset.sum_eq_zero (fun j _ => ?_)
            rw [if_neg (fun h => hex ⟨j, h⟩)]
          rw [hlhs, hrhs]
          norm_num
      have hbound : ∀ (w : {j // j ∈ J} → ℝ),
          ∑ i : {i // i ∈ I}, (A.mulVec w i) ^ 2 ≤ ∑ j : {j // j ∈ J}, (w j) ^ 2 := by
        intro w
        have h2 : ∀ (j : {j // j ∈ J}),
            (∑ i : {i // i ∈ I},
              (if ((i.1.1 : ℕ) = (j.1.1 : ℕ)) then w j ^ 2 else 0)) ≤ w j ^ 2 := by
          intro j
          by_cases hex : ∃ i : {i // i ∈ I}, ((i.1.1 : ℕ) = (j.1.1 : ℕ))
          · obtain ⟨i₀, hi₀⟩ := hex
            rw [Finset.sum_eq_single i₀
              (fun i _ hi => by
                rw [if_neg (fun h => hi (hcoluniq j i i₀ h hi₀))])
              (fun hmem => absurd (Finset.mem_univ _) hmem), if_pos hi₀]
          · rw [Finset.sum_eq_zero (fun i _ => by rw [if_neg (fun h => hex ⟨i, h⟩)])]
            exact sq_nonneg _
        have h1 : ∑ i : {i // i ∈ I}, (A.mulVec w i) ^ 2
            = ∑ j : {j // j ∈ J}, (∑ i : {i // i ∈ I},
                (if ((i.1.1 : ℕ) = (j.1.1 : ℕ)) then w j ^ 2 else 0)) := by
          rw [Finset.sum_congr rfl
            (fun i (_ : i ∈ (Finset.univ : Finset {i // i ∈ I})) => hrow w i)]
          rw [Finset.sum_comm]
        rw [h1]
        exact Finset.sum_le_sum (fun j _ => h2 j)
      unfold matOpNorm
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
      intro v
      rw [one_mul]
      change ‖(Matrix.toEuclideanLin A) v‖ ≤ ‖v‖
      calc ‖(Matrix.toEuclideanLin A) v‖
          = √(∑ i : {i // i ∈ I}, ‖((Matrix.toEuclideanLin A) v).ofLp i‖ ^ 2) :=
            EuclideanSpace.norm_eq _
        _ = √(∑ i : {i // i ∈ I}, ‖A.mulVec v.ofLp i‖ ^ 2) := by
            rw [Matrix.ofLp_toEuclideanLin_apply]
        _ ≤ √(∑ j : {j // j ∈ J}, ‖v.ofLp j‖ ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            simpa using hbound v.ofLp
        _ = ‖v‖ := (EuclideanSpace.norm_eq v).symm
    have hrho_one : ssnpAt P ⟨0, by omega⟩ ≤ 1 := by
      unfold ssnpAt
      refine csSup_le ⟨_, Finset.univ, by simp [Irows], Finset.univ, by simp [Icols], rfl⟩ ?_
      rintro y ⟨I, hI, J, hJ, rfl⟩
      have hIu : I = Finset.univ := by simpa [Irows] using hI
      have hJu : J = Finset.univ := by simpa [Icols] using hJ
      rw [hIu, hJu]
      exact hsparse Finset.univ Finset.univ
    have hPrho : rho P ≤ 1 := by
      have h : rho P = ssnpAt P ⟨0, by omega⟩ := by simp [rho]
      rw [h]
      exact hrho_one
    have hPnorm : matOpNorm ((P.W ⟨0, by omega⟩).submatrix
        (fun i : {i // i ∈ (Finset.univ : Finset (Fin (P.dims 1)))} => i.1)
        (fun j : {j // j ∈ (Finset.univ : Finset (Fin (P.dims 0)))} => j.1)) ≤ rho P := by
      have h : rho P = ssnpAt P ⟨0, by omega⟩ := by simp [rho]
      rw [h]
      unfold ssnpAt
      exact le_csSup
        ⟨1, by rintro y ⟨I, hI, J, hJ, rfl⟩; exact hsparse I J⟩
        ⟨Finset.univ, by simp [Irows], Finset.univ, by simp [Icols], rfl⟩
    exact ⟨P, rfl, rfl, hPw, hPrho, hPev, hPnorm⟩
  -- Chain construction: `C_r` has hidden depth `r * B`, input dimension `k`, output dimension
  -- `2 ^ (m - r)`, width at most `10 * k`, `rho ≤ (3√(2e))^r`, and evaluates to `z^{(r)}`.
  have chainAll : ∀ r : ℕ, r ≤ m → ∃ (C : Net (r * B)) (hC0 : C.dims 0 = k)
      (hC : C.dims (r * B + 1) = 2 ^ (m - r)),
      (∀ t, t ≤ r * B + 1 → C.dims t ≤ 10 * k) ∧
      rho C ≤ (3 * Real.sqrt (2 * Real.exp 1)) ^ r ∧
      ∀ (x : Fin k → ℝ) (l : Fin (C.dims (r * B + 1))),
        evalAux C (r * B + 1) le_rfl (hC0.symm ▸ x) l = dyadicZ psi k r x (l : ℕ) := by
    intro r
    induction r with
    | zero =>
      intro _
      obtain ⟨P, hP0, hP1, hPw, hPrho, hPev, hPn⟩ := padNet
      rw [Nat.zero_mul]
      have hPd : P.dims (0 + 1) = 2 ^ (m - 0) := by simpa using hP1
      refine ⟨P, hP0, hPd, ?_, ?_, ?_⟩
      · intro t ht
        exact hPw t ht
      · exact hPrho
      · intro x l
        rw [hPev x]
        simp [dyadicZ]
    | succ n ih =>
      intro hn
      obtain ⟨C, hC0, hC, hCw, hCrho, hCev⟩ := ih (by omega)
      set c : ℕ := 2 ^ (m - (n + 1)) with hcdef
      have hcpos : 0 < c := by
        rw [hcdef]
        positivity
      obtain ⟨S, hS0, hS1, hSdims, hSssnp, hSrho, hSev⟩ :=
        statopia_math_node_4266814103_b93e81a1 B c hcpos N h0 h1
      have h2split : 2 ^ (m - n) = 2 * c := by
        rw [hcdef]
        have h1' : m - n = (m - (n + 1)) + 1 := by omega
        conv_lhs => rw [h1']
        rw [pow_succ]
        ring
      have hcomp : C.dims (n * B + 1) = S.dims 0 := by
        rw [hC, hS0, h2split]
      rw [Nat.succ_mul]
      obtain ⟨C', h0', hout', hC'dimsC, hC'dimsS, hC'rho, hC'ev⟩ :=
        statopia_math_node_663689043_dda388d6 B (n * B) hB C S hcomp
      have hC'0 : C'.dims 0 = k := by
        rw [h0']
        exact hC0
      have hC'out : C'.dims (n * B + B + 1) = 2 ^ (m - (n + 1)) := by
        rw [hout']
        exact hS1
      refine ⟨C', hC'0, hC'out, ?_, ?_, ?_⟩
      · intro t ht
        rcases Nat.lt_or_ge (n * B) t with hlt | hge
        · obtain ⟨s, rfl⟩ : ∃ s, t = n * B + s := ⟨t - n * B, by omega⟩
          have hs1 : 1 ≤ s := by omega
          have hs2 : s ≤ B + 1 := by omega
          rw [hC'dimsS s hs1 hs2, hSdims s hs2]
          have hN : N.dims s ≤ 9 := hwidth s hs2
          have hle : c ≤ 2 ^ (m - 1) := by
            have hpos : 0 < 2 ^ n := by positivity
            have hkey : c * 2 ^ n = 2 ^ (m - 1) := by
              rw [hcdef, show m - 1 = (m - (n + 1)) + n from by omega, pow_add]
            have h1 : c * 1 ≤ c * 2 ^ n := Nat.mul_le_mul_left c (by omega)
            rw [hkey] at h1
            simpa using h1
          have hc9 : c * 9 ≤ 10 * k := by
            have h3 : 2 ^ (m - 1) * 9 < k * 9 :=
              Nat.mul_lt_mul_of_pos_right hmk (by norm_num)
            have h4 : k * 9 ≤ k * 10 := Nat.mul_le_mul_left k (by norm_num)
            have h5 : c * 9 ≤ 2 ^ (m - 1) * 9 := Nat.mul_le_mul_right 9 hle
            omega
          calc c * N.dims s ≤ c * 9 := Nat.mul_le_mul_left c hN
            _ ≤ 10 * k := hc9
        · rw [hC'dimsC t hge]
          exact hCw t (by omega)
      · have hX : 0 ≤ 3 * Real.sqrt (2 * Real.exp 1) := by positivity
        have hssnp_nn : ∀ (H : ℕ) (M : Net H) (t : Fin (H + 1)), 0 ≤ ssnpAt M t := by
          intro H M t
          unfold ssnpAt
          exact Real.sSup_nonneg (by
            rintro y ⟨I, hI, J, hJ, rfl⟩
            exact norm_nonneg _)
        have hRnn : 0 ≤ rho S := by
          unfold rho
          exact Finset.prod_nonneg (fun t _ => hssnp_nn B S t)
        have hSS : rho S ≤ 3 * Real.sqrt (2 * Real.exp 1) := hSrho.trans hrho
        have hprod : rho C * rho S ≤
            (3 * Real.sqrt (2 * Real.exp 1)) ^ n * (3 * Real.sqrt (2 * Real.exp 1)) :=
          mul_le_mul hCrho hSS hRnn (pow_nonneg hX n)
        calc rho C' ≤ rho C * rho S := hC'rho
          _ ≤ (3 * Real.sqrt (2 * Real.exp 1)) ^ n *
              (3 * Real.sqrt (2 * Real.exp 1)) := hprod
          _ = (3 * Real.sqrt (2 * Real.exp 1)) ^ (n + 1) := by rw [pow_succ]
      · intro x l
        have hcf : ∀ {a b : ℕ} (h : a = b) (f : Fin a → ℝ) (i : Fin b),
            (h ▸ f) i = f (Fin.cast h.symm i) := by
          intro a b h f i
          cases h
          exact congrArg f (Fin.ext rfl)
        have hcf' : ∀ {a b : ℕ} (h : a = b) (i : Fin a), (h ▸ i : Fin b) = Fin.cast h i := by
          intro a b h i
          cases h
          exact Fin.ext rfl
        have htrans : ∀ {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (f : Fin a → ℝ),
            (h₂ ▸ (h₁ ▸ f) : Fin c → ℝ) = ((h₁.trans h₂) ▸ f) := by
          intro a b c h₁ h₂ f
          cases h₁
          cases h₂
          rfl
        set g : Fin (C.dims (n * B + 1)) → ℝ :=
          evalAux C (n * B + 1) le_rfl (hC0.symm ▸ x) with hg
        set l₀ : Fin (S.dims (B + 1)) := Fin.cast hout' l with hl₀
        set j : Fin c := Fin.cast hS1 l₀
        set y' : Fin (2 * c) → ℝ :=
          fun p => g (Fin.cast (hS0.symm.trans hcomp.symm) p)
        have hgv : ∀ (p : Fin (C.dims (n * B + 1))), g p = dyadicZ psi k n x (p : ℕ) := by
          intro p
          rw [hg]
          exact hCev x p
        have hin : (h0'.symm ▸ (hC0.symm ▸ x) : Fin (C'.dims 0) → ℝ) = (hC'0.symm ▸ x) :=
          (htrans hC0.symm h0'.symm x).trans
            (congrArg (fun h : k = C'.dims 0 => (h ▸ x : Fin (C'.dims 0) → ℝ))
              (Subsingleton.elim _ _))
        have hidx : (hout'.symm ▸ l₀ : Fin (C'.dims (n * B + B + 1))) = l := by
          rw [hl₀, hcf' hout'.symm (Fin.cast hout' l)]
          exact Fin.ext rfl
        have hgy : (hS0.symm ▸ y' : Fin (S.dims 0) → ℝ) = (hcomp ▸ g) := by
          funext q
          calc (hS0.symm ▸ y') q = y' (Fin.cast hS0 q) := hcf hS0.symm y' q
            _ = g (Fin.cast (hS0.symm.trans hcomp.symm) (Fin.cast hS0 q)) := rfl
            _ = g (Fin.cast hcomp.symm q) := congrArg g (Fin.ext rfl)
            _ = (hcomp ▸ g) q := (hcf hcomp g q).symm
        set lS : Fin (S.dims (B + 1)) := ⟨j.val, by omega⟩ with hlS
        have hidx2 : l₀ = lS := Fin.ext rfl
        have hstep : evalAux C' (n * B + B + 1) le_rfl (hC'0.symm ▸ x) l
            = evalAux S (B + 1) le_rfl (hcomp ▸ g) l₀ := by
          have h1 := hC'ev (hC0.symm ▸ x) l₀
          rw [hin, hidx, ← hg] at h1
          exact h1
        have hyv0 : y' ⟨2 * j.val + 0, by omega⟩ = dyadicZ psi k n x (2 * l.val) := by
          show g (Fin.cast (hS0.symm.trans hcomp.symm) ⟨2 * j.val + 0, by omega⟩)
            = dyadicZ psi k n x (2 * l.val)
          rw [hg, hCev x]
          rfl
        have hyv1 : y' ⟨2 * j.val + 1, by omega⟩ = dyadicZ psi k n x (2 * l.val + 1) := by
          show g (Fin.cast (hS0.symm.trans hcomp.symm) ⟨2 * j.val + 1, by omega⟩)
            = dyadicZ psi k n x (2 * l.val + 1)
          rw [hg, hCev x]
          rfl
        have hfun : (fun i : Fin 2 => y' ⟨2 * j.val + i.val, by omega⟩)
            = fun i : Fin 2 => if i = (0 : Fin 2) then dyadicZ psi k n x (2 * l.val)
              else dyadicZ psi k n x (2 * l.val + 1) := by
          funext i
          fin_cases i
          · simpa using hyv0
          · simpa using hyv1
        calc evalAux C' (n * B + B + 1) le_rfl (hC'0.symm ▸ x) l
            = evalAux S (B + 1) le_rfl (hcomp ▸ g) l₀ := hstep
          _ = evalAux S (B + 1) le_rfl (hS0.symm ▸ y') l₀ := by rw [hgy]
          _ = evalAux S (B + 1) le_rfl (hS0.symm ▸ y') lS :=
              congrArg (fun p : Fin (S.dims (B + 1)) =>
                evalAux S (B + 1) le_rfl (hS0.symm ▸ y') p) hidx2
          _ = evalScalar N h1
                (h0.symm ▸ (fun i : Fin 2 => y' ⟨2 * j.val + i.val, by omega⟩)) :=
              hSev hS0 hS1 y' j
          _ = evalScalar N h1 (h0.symm ▸ (fun i : Fin 2 => if i = (0 : Fin 2) then
                dyadicZ psi k n x (2 * l.val) else dyadicZ psi k n x (2 * l.val + 1))) := by
              rw [hfun]
          _ = dyadicZ psi k (n + 1) x l.val := rfl
  obtain ⟨C, hC0, hC, hCw, hCrho, hCev⟩ := chainAll m le_rfl
  have hC1 : C.dims (m * B + 1) = 1 := by
    rw [hC]
    simp
  refine ⟨C, hC0, hC1, ⟨hC0, hCw, hC1⟩, hCrho, ?_⟩
  intro x
  show dyadicPhi psi k m x = evalAux C (m * B + 1) le_rfl (hC0.symm ▸ x) ⟨0, by omega⟩
  rw [hCev x ⟨0, by omega⟩]
  rfl
  /- @proof-region region.target-node.session.17e95a459f441761 end -/

end Imported
end Statlib

