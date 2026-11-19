import Lean
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Vocabulary
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Base
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.ProvedNodes.Node_3028656565_84cd488f_ee3ebd33

namespace PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df
open scoped BigOperators
open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported.FNN

open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3494979375_f6d390a5 : ∀ (d : ℕ) (hd : 2 ≤ d) (alpha beta : Fin (d - 1) → ℝ) (hab : ∀ k, alpha k < beta k)
    (B : ℝ) (hB : 0 ≤ B),
    ∃ (N : FNN 1) (h0 : N.p 0 = d) (h1 : N.p 1 = 2 * d - 1) (h2 : N.p 2 = 2 * d - 1),
      
      
      (∀ (i : Fin (N.p 1)) (j : Fin (N.p 0)),
          N.W ⟨0, by omega⟩ i j =
            (if (j : ℕ) = 0 then (if (i : ℕ) = 0 then (1 : ℝ) else 0)
             else if (i : ℕ) = (j : ℕ) then (1 : ℝ)
             else if (i : ℕ) = d + ((j : ℕ) - 1) then -(Rstar d B alpha beta) else 0)) ∧
      
      (∀ (i : Fin (N.p 1)),
          N.b ⟨0, by omega⟩ i =
            (if (i : ℕ) < d then (0 : ℝ)
             else if h : (i : ℕ) - d < d - 1 then
               Rstar d B alpha beta * beta ⟨(i : ℕ) - d, h⟩
             else 0)) ∧
      
      (∀ (i : Fin (N.p 2)) (j : Fin (N.p 1)),
          N.W ⟨1, by omega⟩ i j = (if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0)) ∧
      
      (∀ (i : Fin (N.p 2)), N.b ⟨1, by omega⟩ i = 0) ∧
      
      N.width ≤ 2 * d - 1 ∧
      
      N.rho ≤ Real.sqrt (1 + Rstar d B alpha beta ^ 2) ∧
      
          (∀ H ∈ Set.Icc (0 : ℝ) B, ∀ z : Fin (d - 1) → ℝ,
            (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
              (N.realize (h0.symm ▸ consVec H z)) ⟨0, by
                show 0 < N.p 2
                omega⟩ = H ∧
              (∀ k : Fin (d - 1),
                  (N.realize (h0.symm ▸ consVec H z)) ⟨1 + (k : ℕ), by
                    show 1 + (k : ℕ) < N.p 2
                    omega⟩ = z k) ∧
              (∀ k : Fin (d - 1),
                  (N.realize (h0.symm ▸ consVec H z)) ⟨d + (k : ℕ), by
                    show d + (k : ℕ) < N.p 2
                    omega⟩ = Rstar d B alpha beta * relu (beta k - z k))) := by
  /- @proof-region region.target-node.session.28b47e170fd4521b begin -/
  intro d hd alpha beta hab B hB
  let p : ℕ → ℕ := fun k => match k with | 0 => d | (_ + 1) => 2 * d - 1
  let V : Matrix (Fin (2 * d - 1)) (Fin d) ℝ := fun i j =>
    if (j : ℕ) = 0 then (if (i : ℕ) = 0 then (1 : ℝ) else 0)
    else if (i : ℕ) = (j : ℕ) then (1 : ℝ)
    else if (i : ℕ) = d + ((j : ℕ) - 1) then -(Rstar d B alpha beta) else 0
  let bv : Fin (2 * d - 1) → ℝ := fun i =>
    if (i : ℕ) < d then (0 : ℝ)
    else if h : (i : ℕ) - d < d - 1 then Rstar d B alpha beta * beta ⟨(i : ℕ) - d, h⟩
    else 0
  let Im : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℝ := fun i j =>
    if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0
  let N : FNN 1 :=
    { p := p
      W := fun ℓ => Fin.cases V (fun _ => Im) ℓ
      b := fun ℓ => Fin.cases bv (fun _ => fun _ => (0 : ℝ)) ℓ }
  refine ⟨N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · intro i j; rfl
  · intro i; rfl
  · intro i j; rfl
  · intro i; rfl
  · have hpd0 : N.p 0 = d := rfl
    have hpd1 : N.p 1 = 2 * d - 1 := rfl
    have hpd2 : N.p 2 = 2 * d - 1 := rfl
    refine Finset.sup_le (fun k hk => ?_)
    simp only [Finset.mem_range] at hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · calc N.p 0 = d := hpd0
        _ ≤ 2 * d - 1 := by omega
    · calc N.p 1 = 2 * d - 1 := hpd1
        _ ≤ 2 * d - 1 := le_rfl
    · calc N.p 2 = 2 * d - 1 := hpd2
        _ ≤ 2 * d - 1 := le_rfl
  · obtain ⟨hVb, hImb⟩ :=
      statopia_math_node_3028656565_84cd488f d hd (Rstar d B alpha beta) (Real.sqrt_nonneg _)
    have hsq : (0 : ℝ) ≤ Real.sqrt (1 + Rstar d B alpha beta ^ 2) := Real.sqrt_nonneg _
    have hfac0 : N.splitFactor (0 : Fin 2) ≤ Real.sqrt (1 + Rstar d B alpha beta ^ 2) := by
      show sSup {x : ℝ | ∃ I ∈ N.admFamily ((0 : Fin 2).1 + 1) (by omega),
          ∃ J ∈ N.admFamily (0 : Fin 2).1 (by omega), x = subOpNorm (N.W (0 : Fin 2)) I J}
        ≤ Real.sqrt (1 + Rstar d B alpha beta ^ 2)
      refine Real.sSup_le (fun x hx => ?_) hsq
      obtain ⟨I, hI, J, hJ, rfl⟩ := hx
      have hJ' : J = Finset.univ := by
        have hJ'' : J ∈ ({Finset.univ} : Finset (Finset (Fin (N.p 0)))) := hJ
        simpa using hJ''
      rw [hJ']
      exact hVb I
    have hfac1 : N.splitFactor (1 : Fin 2) ≤ 1 := by
      show sSup {x : ℝ | ∃ I ∈ N.admFamily ((1 : Fin 2).1 + 1) (by omega),
          ∃ J ∈ N.admFamily (1 : Fin 2).1 (by omega), x = subOpNorm (N.W (1 : Fin 2)) I J} ≤ 1
      refine Real.sSup_le (fun x hx => ?_) zero_le_one
      obtain ⟨I, hI, J, hJ, rfl⟩ := hx
      have hI' : I = Finset.univ := by
        have hI'' : I ∈ ({Finset.univ} : Finset (Finset (Fin (N.p 2)))) := hI
        simpa using hI''
      rw [hI']
      exact hImb J
    have hfac1nn : (0 : ℝ) ≤ N.splitFactor (1 : Fin 2) := by
      refine Real.sSup_nonneg (fun x hx => ?_)
      obtain ⟨I, hI, J, hJ, rfl⟩ := hx
      show (0 : ℝ) ≤ (if I.Nonempty ∧ J.Nonempty then
        spectralNorm ((N.W (1 : Fin 2)).submatrix (fun i : I => (i : Fin (N.p 2)))
          (fun j : J => (j : Fin (N.p 1)))) else 0)
      split_ifs with h
      · exact norm_nonneg _
      · exact le_rfl
    calc N.rho = N.splitFactor (0 : Fin 2) * N.splitFactor (1 : Fin 2) := by
          show (∏ k : Fin (1 + 1), N.splitFactor k) = _
          rw [Fin.prod_univ_two]
      _ ≤ Real.sqrt (1 + Rstar d B alpha beta ^ 2) * 1 := mul_le_mul hfac0 hfac1 hfac1nn hsq
      _ = Real.sqrt (1 + Rstar d B alpha beta ^ 2) := mul_one _
  · intro H hH z hz
    obtain ⟨hH0, hHB⟩ := hH
    have hreal : ∀ v : Fin d → ℝ, N.realize v = reluVec (fun i => V.mulVec v i + bv i) := by
      intro v
      have e1 : N.realize v = FNN.step N 1 (by omega) (FNN.step N 0 (by omega) v) := rfl
      have e2 : FNN.step N 0 (by omega) v = reluVec (fun i => V.mulVec v i + bv i) := rfl
      have e3 : FNN.step N 1 (by omega) (reluVec (fun i => V.mulVec v i + bv i))
          = reluVec (fun i => V.mulVec v i + bv i) := by
        show (fun i => Im.mulVec (reluVec (fun i => V.mulVec v i + bv i)) i + (0 : ℝ))
            = reluVec (fun i => V.mulVec v i + bv i)
        have hIm1 : Im = (1 : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℝ) := by
          ext i j
          rw [Matrix.one_apply]
          simp only [Im]
          by_cases hij : i = j
          · subst hij; simp
          · rw [if_neg (fun hc : (i : ℕ) = (j : ℕ) => hij (Fin.ext hc)), if_neg hij]
        rw [hIm1, Matrix.one_mulVec]
        ext i
        simp
      rw [e1, e2, e3]
    refine ⟨?_, ?_, ?_⟩
    · rw [hreal]
      have hi0 : (0 : ℕ) < 2 * d - 1 := by omega
      have hj0 : (0 : ℕ) < d := by omega
      show max (V.mulVec (consVec H z) (⟨0, hi0⟩ : Fin (2 * d - 1))
            + bv (⟨0, hi0⟩ : Fin (2 * d - 1))) 0 = H
      have hXH : consVec H z (⟨0, hj0⟩ : Fin d) = H := by simp [consVec]
      have hb0 : bv (⟨0, hi0⟩ : Fin (2 * d - 1)) = 0 := by
        simp only [bv]
        rw [if_pos (by show (0 : ℕ) < d; omega)]
      have hV0 : V.mulVec (consVec H z) (⟨0, hi0⟩ : Fin (2 * d - 1)) = H := by
        show ∑ j : Fin d, V (⟨0, hi0⟩ : Fin (2 * d - 1)) j * consVec H z j = H
        have hterm : ∀ j : Fin d,
            V (⟨0, hi0⟩ : Fin (2 * d - 1)) j * consVec H z j
              = if j = (⟨0, hj0⟩ : Fin d) then consVec H z j else 0 := by
          intro j
          by_cases hj : j = (⟨0, hj0⟩ : Fin d)
          · subst hj; simp [V]
          · have hjv : (j : ℕ) ≠ 0 := by
              intro hc
              exact hj (Fin.ext (by simpa using hc))
            have h2 : ¬ ((0 : ℕ) = (j : ℕ)) := by omega
            have h3 : ¬ ((0 : ℕ) = d + ((j : ℕ) - 1)) := by omega
            simp [V, hjv, h2, h3, hj]
        rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
        simpa using hXH
      rw [hV0, hb0]
      simp only [add_zero]
      exact max_eq_left hH0
    · intro k
      rw [hreal]
      have hk1 : 1 + (k : ℕ) < 2 * d - 1 := by omega
      have hkd : 1 + (k : ℕ) < d := by omega
      have hk0 : ¬ ((1 + (k : ℕ)) = 0) := by omega
      show max (V.mulVec (consVec H z) (⟨1 + (k : ℕ), hk1⟩ : Fin (2 * d - 1))
            + bv (⟨1 + (k : ℕ), hk1⟩ : Fin (2 * d - 1))) 0 = z k
      have hX1 : consVec H z (⟨1 + (k : ℕ), hkd⟩ : Fin d) = z k := by
        simp only [consVec]
        rw [dif_neg (by show ¬ ((1 + (k : ℕ)) = 0); omega)]
        congr 1
        exact Fin.ext (by simp)
      have hb1 : bv (⟨1 + (k : ℕ), hk1⟩ : Fin (2 * d - 1)) = 0 := by
        simp only [bv]
        rw [if_pos (by show (1 + (k : ℕ)) < d; omega)]
      have hV1 : V.mulVec (consVec H z) (⟨1 + (k : ℕ), hk1⟩ : Fin (2 * d - 1)) = z k := by
        show ∑ j : Fin d, V (⟨1 + (k : ℕ), hk1⟩ : Fin (2 * d - 1)) j * consVec H z j = z k
        have hterm : ∀ j : Fin d,
            V (⟨1 + (k : ℕ), hk1⟩ : Fin (2 * d - 1)) j * consVec H z j
              = if j = (⟨1 + (k : ℕ), hkd⟩ : Fin d) then consVec H z j else 0 := by
          intro j
          by_cases hj : j = (⟨1 + (k : ℕ), hkd⟩ : Fin d)
          · subst hj
            simp [V]
          · have h2 : ¬ ((1 + (k : ℕ)) = (j : ℕ)) := by
              intro hc
              exact hj (Fin.ext hc.symm)
            have h3 : ¬ ((1 + (k : ℕ)) = d + ((j : ℕ) - 1)) := by omega
            simp [V, h2, h3, hj]
        rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
        simpa using hX1
      rw [hV1, hb1]
      simp only [add_zero]
      exact max_eq_left (hz k).1
    · intro k
      rw [hreal]
      have hkd1 : d + (k : ℕ) < 2 * d - 1 := by omega
      have hk1 : 1 + (k : ℕ) < d := by omega
      have hdk0 : ¬ (d + (k : ℕ) = 0) := by omega
      have hk0 : ¬ ((1 + (k : ℕ)) = 0) := by omega
      have hne2 : ¬ (d + (k : ℕ) = 1 + (k : ℕ)) := by omega
      show max (V.mulVec (consVec H z) (⟨d + (k : ℕ), hkd1⟩ : Fin (2 * d - 1))
            + bv (⟨d + (k : ℕ), hkd1⟩ : Fin (2 * d - 1))) 0
          = Rstar d B alpha beta * relu (beta k - z k)
      have hX1 : consVec H z (⟨1 + (k : ℕ), hk1⟩ : Fin d) = z k := by
        simp only [consVec]
        rw [dif_neg (by show ¬ ((1 + (k : ℕ)) = 0); omega)]
        congr 1
        exact Fin.ext (by simp)
      have hbvk : bv (⟨d + (k : ℕ), hkd1⟩ : Fin (2 * d - 1))
          = Rstar d B alpha beta * beta k := by
        simp only [bv]
        rw [if_neg (by show ¬ (d + (k : ℕ) < d); omega)]
        rw [dif_pos (by show d + (k : ℕ) - d < d - 1; omega)]
        exact congrArg (fun t => Rstar d B alpha beta * beta t)
          (show (⟨d + (k : ℕ) - d, by omega⟩ : Fin (d - 1)) = k from
            Fin.ext (by show d + (k : ℕ) - d = (k : ℕ); omega))
      have hVk : V.mulVec (consVec H z) (⟨d + (k : ℕ), hkd1⟩ : Fin (2 * d - 1))
          = -(Rstar d B alpha beta) * z k := by
        show ∑ j : Fin d, V (⟨d + (k : ℕ), hkd1⟩ : Fin (2 * d - 1)) j * consVec H z j
            = -(Rstar d B alpha beta) * z k
        have hVentry : V (⟨d + (k : ℕ), hkd1⟩ : Fin (2 * d - 1)) (⟨1 + (k : ℕ), hk1⟩ : Fin d)
            = -(Rstar d B alpha beta) := by
          simp only [V]
          rw [if_neg (by show ¬ ((1 + (k : ℕ)) = 0); omega)]
          rw [if_neg (by show ¬ (d + (k : ℕ) = 1 + (k : ℕ)); omega)]
          rw [if_pos (by show d + (k : ℕ) = d + ((1 + (k : ℕ)) - 1); omega)]
        have hterm : ∀ j : Fin d,
            V (⟨d + (k : ℕ), hkd1⟩ : Fin (2 * d - 1)) j * consVec H z j
              = if j = (⟨1 + (k : ℕ), hk1⟩ : Fin d) then
                  -(Rstar d B alpha beta) * consVec H z j else 0 := by
          intro j
          by_cases hj : j = (⟨1 + (k : ℕ), hk1⟩ : Fin d)
          · subst hj
            rw [hVentry, if_pos rfl]
          · have hjv : (j : ℕ) ≠ 1 + (k : ℕ) := fun hc => hj (Fin.ext hc)
            have hV0 : V (⟨d + (k : ℕ), hkd1⟩ : Fin (2 * d - 1)) j = 0 := by
              simp only [V]
              by_cases hj0 : (j : ℕ) = 0
              · rw [if_pos hj0]
                rw [if_neg (by show ¬ (d + (k : ℕ) = 0); omega)]
              · rw [if_neg hj0]
                rw [if_neg (by show ¬ (d + (k : ℕ) = (j : ℕ)); omega)]
                rw [if_neg (by show ¬ (d + (k : ℕ) = d + ((j : ℕ) - 1)); omega)]
            rw [hV0, if_neg hj]
            ring
        rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
        simpa using congrArg (fun t => -(Rstar d B alpha beta) * t) hX1
      rw [hVk, hbvk]
      have hRnn : (0 : ℝ) ≤ Rstar d B alpha beta := Real.sqrt_nonneg _
      rw [show -(Rstar d B alpha beta) * z k + Rstar d B alpha beta * beta k
            = Rstar d B alpha beta * (beta k - z k) by ring]
      have hfin : max (Rstar d B alpha beta * (beta k - z k)) 0
          = Rstar d B alpha beta * relu (beta k - z k) := by
        rw [relu]
        rcases le_total (0 : ℝ) (beta k - z k) with hle | hle
        · rw [max_eq_left hle, max_eq_left (by nlinarith [hRnn, hle])]
        · rw [max_eq_right hle, max_eq_right (by nlinarith [hRnn, hle])]
          ring
      exact hfin
  /- @proof-region region.target-node.session.28b47e170fd4521b end -/

end

end Statlib.Imported

