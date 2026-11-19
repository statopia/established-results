import Lean
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Vocabulary
import ProverJobs.job_paper_79948d677d28410bbdf90d4dc851e7df.Base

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
theorem statopia_math_node_546647489_0636337d : ∀ (d : ℕ) (hd : 2 ≤ d) (B : ℝ) (hB : 0 ≤ B)
    (alpha beta : Fin (d - 1) → ℝ)
    (hR : Rstar d B alpha beta ≠ 0)
    (J : Finset (Fin (d + 3))),
    let cc : ℝ := (Real.sqrt 2)⁻¹
    let q : Fin (d - 1) → ℝ := fun k => Rk d B alpha beta k / Rstar d B alpha beta
    let W1M : Matrix (Fin (d + 3)) (Fin (2 * d - 1)) ℝ := fun i j =>
      if (i : ℕ) = 0 then
        cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
          + cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0)
      else if (i : ℕ) = 1 then
        -(cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
          + cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0))
      else if (i : ℕ) = 2 then
        cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
          - cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0)
      else if (i : ℕ) = 3 then
        -(cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
          - cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0))
      else if (i : ℕ) - 4 < d - 1 then
        (if (j : ℕ) = 1 + ((i : ℕ) - 4) then (1 : ℝ) else 0)
      else 0
    let W2M : Matrix (Fin d) (Fin (d + 3)) ℝ := fun i j =>
      if (i : ℕ) = 0 then
        (if (j : ℕ) = 0 then cc else if (j : ℕ) = 1 then -cc
          else if (j : ℕ) = 2 then -cc else if (j : ℕ) = 3 then -cc else 0)
      else if (i : ℕ) - 1 < d - 1 then
        (if (j : ℕ) = 4 + ((i : ℕ) - 1) then (1 : ℝ) else 0)
      else 0
    J ∈ admSets W1M (fun _ => (0 : ℝ)) → subOpNorm W2M Finset.univ J ≤ 1 := by
  /- @proof-region region.target-node.session.420569d2cbc1cbed begin -/
  intro d hd B hB alpha beta hR J
  intro cc q W1M W2M hJ
  unfold subOpNorm
  split_ifs with hne
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    have hn : 1 ≤ n := by omega
    have hcond : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        (W1M i, (0 : ℝ)) ≠ -(W1M j, (0 : ℝ)) := by
      have h := (Finset.mem_filter.mp hJ).2
      simpa using h
    have e0v : ((0 : Fin (n + 4)) : ℕ) = 0 := Nat.zero_mod _
    have e1v : ((1 : Fin (n + 4)) : ℕ) = 1 := Nat.mod_eq_of_lt (a := 1) (b := n + 4) (by omega)
    have e2v : ((2 : Fin (n + 4)) : ℕ) = 2 := Nat.mod_eq_of_lt (a := 2) (b := n + 4) (by omega)
    have e3v : ((3 : Fin (n + 4)) : ℕ) = 3 := Nat.mod_eq_of_lt (a := 3) (b := n + 4) (by omega)
    have f10 : (1 : ℕ) ≠ 0 := by norm_num
    have f12 : (1 : ℕ) ≠ 2 := by norm_num
    have f13 : (1 : ℕ) ≠ 3 := by norm_num
    have f20 : (2 : ℕ) ≠ 0 := by norm_num
    have f21 : (2 : ℕ) ≠ 1 := by norm_num
    have f23 : (2 : ℕ) ≠ 3 := by norm_num
    have f30 : (3 : ℕ) ≠ 0 := by norm_num
    have f31 : (3 : ℕ) ≠ 1 := by norm_num
    have f32 : (3 : ℕ) ≠ 2 := by norm_num
    have hne01 : (0 : Fin (n + 4)) ≠ 1 := by
      intro h
      have hv : ((0 : Fin (n + 4)) : ℕ) = ((1 : Fin (n + 4)) : ℕ) := congrArg Fin.val h
      rw [e0v, e1v] at hv
      exact absurd hv (by norm_num)
    have hne23 : (2 : Fin (n + 4)) ≠ 3 := by
      intro h
      have hv : ((2 : Fin (n + 4)) : ℕ) = ((3 : Fin (n + 4)) : ℕ) := congrArg Fin.val h
      rw [e2v, e3v] at hv
      exact absurd hv (by norm_num)
    have hrow1 : W1M (1 : Fin (n + 4)) = -W1M (0 : Fin (n + 4)) := by
      funext j
      simp [W1M, e0v, e1v, f10, f12, f13]
    have i2f : (2 : Fin (n + 4)) = ⟨2, by omega⟩ := Fin.ext e2v
    have i3f : (3 : Fin (n + 4)) = ⟨3, by omega⟩ := Fin.ext e3v
    have hrow3 : W1M (3 : Fin (n + 4)) = -W1M (2 : Fin (n + 4)) := by
      rw [i3f, i2f]
      funext j
      simp [W1M, f20, f21, f23, f30, f31, f32]
    have h01 : ¬ ((0 : Fin (n + 4)) ∈ J ∧ (1 : Fin (n + 4)) ∈ J) := by
      rintro ⟨h0, h1⟩
      refine hcond 0 h0 1 h1 hne01 ?_
      rw [hrow1]
      simp
    have h23 : ¬ ((2 : Fin (n + 4)) ∈ J ∧ (3 : Fin (n + 4)) ∈ J) := by
      rintro ⟨h2, h3⟩
      refine hcond 2 h2 3 h3 hne23 ?_
      rw [hrow3]
      simp
    let A : Matrix (↥(Finset.univ : Finset (Fin (n + 1)))) ↥J ℝ :=
      W2M.submatrix (fun i => (i : Fin (n + 1))) (fun j => (j : Fin (n + 4)))
    show spectralNorm A ≤ 1
    unfold spectralNorm
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro x
    rw [one_mul]
    set y : ↥J → ℝ := x.ofLp with hy
    set Y : Fin (n + 4) → ℝ := fun c => if h : c ∈ J then y ⟨c, h⟩ else 0 with hY
    have hcc2 : cc * cc = 1 / 2 := by
      have hmul : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        rw [← pow_two]
        exact Real.sq_sqrt (by norm_num)
      show (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2
      rw [← mul_inv_rev, hmul]
      norm_num
    have hY01 : Y 0 * Y 1 = 0 := by
      by_cases h0 : (0 : Fin (n + 4)) ∈ J
      · by_cases h1 : (1 : Fin (n + 4)) ∈ J
        · exact absurd ⟨h0, h1⟩ h01
        · simp [hY, h1]
      · simp [hY, h0]
    have hY23 : Y 2 * Y 3 = 0 := by
      by_cases h2 : (2 : Fin (n + 4)) ∈ J
      · by_cases h3 : (3 : Fin (n + 4)) ∈ J
        · exact absurd ⟨h2, h3⟩ h23
        · simp [hY, h3]
      · simp [hY, h2]
    have hn1 : ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x‖ ^ 2
        = ∑ i : ↥(Finset.univ : Finset (Fin (n + 1))), ((A.mulVec y) i) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ => ℝ)]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hc : ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x).ofLp i
          = (A.mulVec y) i := by
        have h1 : ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x).ofLp i
            = ((Matrix.toEuclideanLin A) x).ofLp i := by
          rw [LinearMap.coe_toContinuousLinearMap']
        rw [h1, show ((Matrix.toEuclideanLin A) x).ofLp i = (A.mulVec x.ofLp) i from
          congrFun (Matrix.ofLp_toEuclideanLin_apply A x) i, ← hy]
      rw [hc]
      simp [Real.norm_eq_abs, sq_abs]
    have hn2 : ‖x‖ ^ 2 = ∑ j : ↥J, (y j) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ => ℝ)]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← hy]
      simp [Real.norm_eq_abs, sq_abs]
    have hAunfold : ∀ (i : ↥(Finset.univ : Finset (Fin (n + 1)))) (v : ↥J → ℝ),
        (A.mulVec v) i = ∑ j : ↥J, W2M (i : Fin (n + 1)) (j : Fin (n + 4)) * v j := by
      intro i v
      have hAval : A = W2M.submatrix (fun i : ↥(Finset.univ : Finset (Fin (n + 1))) => (i : Fin (n + 1)))
          (fun j : ↥J => (j : Fin (n + 4))) := rfl
      rw [hAval]
      simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hstep : (∑ i : ↥(Finset.univ : Finset (Fin (n + 1))), ((A.mulVec y) i) ^ 2)
        = ∑ k : Fin (n + 1), (∑ j : ↥J, W2M k (j : Fin (n + 4)) * y j) ^ 2 := by
      have h1 : (∑ i : ↥(Finset.univ : Finset (Fin (n + 1))), ((A.mulVec y) i) ^ 2)
          = ∑ i : ↥(Finset.univ : Finset (Fin (n + 1))),
              (∑ j : ↥J, W2M (i : Fin (n + 1)) (j : Fin (n + 4)) * y j) ^ 2 :=
        Finset.sum_congr rfl (fun i _ => by rw [hAunfold i y])
      rw [h1]
      exact (Finset.sum_subtype (s := (Finset.univ : Finset (Fin (n + 1)))) (h := fun x => Iff.rfl)
        (f := fun k => (∑ j : ↥J, W2M k (j : Fin (n + 4)) * y j) ^ 2)).symm
    have hA : ∀ k : Fin (n + 1),
        (∑ j : ↥J, W2M k (j : Fin (n + 4)) * y j) = ∑ c : Fin (n + 4), W2M k c * Y c := by
      intro k
      have h1 : (∑ c : Fin (n + 4), W2M k c * Y c) = ∑ c ∈ J, W2M k c * Y c :=
        (Finset.sum_subset (f := fun c : Fin (n + 4) => W2M k c * Y c) (Finset.subset_univ J)
          (fun c _ hc => by simp [hY, hc])).symm
      have h2 : (∑ c ∈ J, W2M k c * Y c)
          = ∑ j : ↥J, W2M k (j : Fin (n + 4)) * Y (j : Fin (n + 4)) :=
        Finset.sum_subtype J (fun x => Iff.rfl) (fun c => W2M k c * Y c)
      have h3 : (∑ j : ↥J, W2M k (j : Fin (n + 4)) * Y (j : Fin (n + 4)))
          = ∑ j : ↥J, W2M k (j : Fin (n + 4)) * y j := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [show Y (j : Fin (n + 4)) = y j from by simp [hY, j.2]]
      rw [h1, h2, h3]
    have hsingle : ∀ (a : ℕ) (ha : a < n + 4) (v : Fin (n + 4) → ℝ),
        (∑ c : Fin (n + 4), (if (c : ℕ) = a then v c else 0)) = v ⟨a, ha⟩ := by
      intro a ha v
      rw [Finset.sum_eq_single (⟨a, ha⟩ : Fin (n + 4))]
      · simp
      · intro c _ hc
        have hne : (c : ℕ) ≠ a := fun h => hc (Fin.ext h)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h0l : 0 < n + 4 := by omega
    have h1l : 1 < n + 4 := by omega
    have h2l : 2 < n + 4 := by omega
    have h3l : 3 < n + 4 := by omega
    have h4l : ∀ k : Fin n, 4 + (k : ℕ) < n + 4 := fun k => by omega
    have s0 : (0 : Fin (n + 4)) = ⟨0, h0l⟩ := by
      apply Fin.ext
      exact e0v
    have s1 : (Fin.succ (0 : Fin (n + 3)) : Fin (n + 4)) = ⟨1, h1l⟩ := by
      apply Fin.ext
      simp [Nat.zero_mod]
    have s2 : (Fin.succ (Fin.succ (0 : Fin (n + 2))) : Fin (n + 4)) = ⟨2, h2l⟩ := by
      apply Fin.ext
      simp [Nat.zero_mod]
    have s3 : (Fin.succ (Fin.succ (Fin.succ (0 : Fin (n + 1)))) : Fin (n + 4)) = ⟨3, h3l⟩ := by
      apply Fin.ext
      simp [Nat.zero_mod]
    have hY01' : Y ⟨0, h0l⟩ * Y ⟨1, h1l⟩ = 0 := by
      rw [← s0, ← s1]
      exact hY01
    have hY23' : Y ⟨2, h2l⟩ * Y ⟨3, h3l⟩ = 0 := by
      rw [← s2, ← s3]
      exact hY23
    have hrow0v : ((0 : Fin (n + 1)) : ℕ) = 0 := Nat.zero_mod _
    have hval0 : (∑ c : Fin (n + 4), W2M (0 : Fin (n + 1)) c * Y c)
        = cc * Y ⟨0, h0l⟩ - cc * Y ⟨1, h1l⟩ - cc * Y ⟨2, h2l⟩ - cc * Y ⟨3, h3l⟩ := by
      have hpt : ∀ c : Fin (n + 4), W2M (0 : Fin (n + 1)) c * Y c
          = (if (c : ℕ) = 0 then cc * Y c else 0) + (if (c : ℕ) = 1 then -(cc * Y c) else 0)
            + (if (c : ℕ) = 2 then -(cc * Y c) else 0) + (if (c : ℕ) = 3 then -(cc * Y c) else 0) := by
        intro c
        simp only [W2M]
        rw [if_pos hrow0v]
        by_cases h0 : (c : ℕ) = 0
        · have h1 : ¬(c : ℕ) = 1 := by omega
          have h2 : ¬(c : ℕ) = 2 := by omega
          have h3 : ¬(c : ℕ) = 3 := by omega
          simp only [if_pos h0, if_neg h1, if_neg h2, if_neg h3]
          ring
        · by_cases h1 : (c : ℕ) = 1
          · have h2 : ¬(c : ℕ) = 2 := by omega
            have h3 : ¬(c : ℕ) = 3 := by omega
            simp only [if_neg h0, if_pos h1, if_neg h2, if_neg h3]
            ring
          · by_cases h2 : (c : ℕ) = 2
            · have h3 : ¬(c : ℕ) = 3 := by omega
              simp only [if_neg h0, if_neg h1, if_pos h2, if_neg h3]
              ring
            · by_cases h3 : (c : ℕ) = 3
              · simp only [if_neg h0, if_neg h1, if_neg h2, if_pos h3]
                ring
              · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3]
                ring
      calc (∑ c : Fin (n + 4), W2M (0 : Fin (n + 1)) c * Y c)
          = ∑ c : Fin (n + 4), ((if (c : ℕ) = 0 then cc * Y c else 0)
              + (if (c : ℕ) = 1 then -(cc * Y c) else 0)
              + (if (c : ℕ) = 2 then -(cc * Y c) else 0)
              + (if (c : ℕ) = 3 then -(cc * Y c) else 0)) :=
            Finset.sum_congr rfl (fun c _ => hpt c)
        _ = cc * Y ⟨0, h0l⟩ - cc * Y ⟨1, h1l⟩ - cc * Y ⟨2, h2l⟩ - cc * Y ⟨3, h3l⟩ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
              hsingle 0 h0l (fun c => cc * Y c),
              hsingle 1 h1l (fun c => -(cc * Y c)),
              hsingle 2 h2l (fun c => -(cc * Y c)),
              hsingle 3 h3l (fun c => -(cc * Y c))]
            ring
    have hvalk : ∀ k : Fin n,
        (∑ c : Fin (n + 4), W2M (Fin.succ k) c * Y c) = Y (Fin.succ (Fin.succ (Fin.succ (Fin.succ k)))) := by
      intro k
      have hv2 : ((Fin.succ k : Fin (n + 1)) : ℕ) ≠ 0 := by
        simp
      have hv3 : ((Fin.succ k : Fin (n + 1)) : ℕ) - 1 = (k : ℕ) := by
        simp
      have hv4 : ((Fin.succ k : Fin (n + 1)) : ℕ) - 1 < (n + 1) - 1 := by
        simp
      have hpt : ∀ c : Fin (n + 4), W2M (Fin.succ k) c * Y c
          = (if (c : ℕ) = 4 + (k : ℕ) then Y c else 0) := by
        intro c
        simp only [W2M]
        rw [if_neg hv2, if_pos hv4, hv3]
        by_cases hc : (c : ℕ) = 4 + (k : ℕ)
        · rw [if_pos hc, if_pos hc, one_mul]
        · rw [if_neg hc, if_neg hc, zero_mul]
      calc (∑ c : Fin (n + 4), W2M (Fin.succ k) c * Y c)
          = ∑ c : Fin (n + 4), (if (c : ℕ) = 4 + (k : ℕ) then Y c else 0) :=
            Finset.sum_congr rfl (fun c _ => hpt c)
        _ = Y ⟨4 + (k : ℕ), h4l k⟩ := hsingle (4 + (k : ℕ)) (h4l k) Y
        _ = Y (Fin.succ (Fin.succ (Fin.succ (Fin.succ k)))) := by
            congr 1
            apply Fin.ext
            simp only [Fin.val_succ]
            omega
    have hYs : (∑ c : Fin (n + 4), (Y c) ^ 2) = ∑ j : ↥J, (y j) ^ 2 := by
      have h1 : (∑ c : Fin (n + 4), (Y c) ^ 2) = ∑ c ∈ J, (Y c) ^ 2 :=
        (Finset.sum_subset (f := fun c : Fin (n + 4) => (Y c) ^ 2) (Finset.subset_univ J)
          (fun c _ hc => by simp [hY, hc])).symm
      have h2 : (∑ c ∈ J, (Y c) ^ 2) = ∑ j : ↥J, (Y (j : Fin (n + 4))) ^ 2 :=
        Finset.sum_subtype J (fun x => Iff.rfl) (fun c => (Y c) ^ 2)
      have h3 : (∑ j : ↥J, (Y (j : Fin (n + 4))) ^ 2) = ∑ j : ↥J, (y j) ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [show Y (j : Fin (n + 4)) = y j from by simp [hY, j.2]]
      rw [h1, h2, h3]
    have hs1 : (∑ c : Fin (n + 4), (Y c) ^ 2)
        = (Y (0 : Fin (n + 4))) ^ 2 + ∑ c : Fin (n + 3), (Y (Fin.succ c)) ^ 2 :=
      Fin.sum_univ_succ (f := fun c : Fin (n + 4) => (Y c) ^ 2)
    have hs2 : (∑ c : Fin (n + 3), (Y (Fin.succ c)) ^ 2)
        = (Y (Fin.succ (0 : Fin (n + 3)))) ^ 2
            + ∑ c : Fin (n + 2), (Y (Fin.succ (Fin.succ c))) ^ 2 :=
      Fin.sum_univ_succ (f := fun c : Fin (n + 3) => (Y (Fin.succ c)) ^ 2)
    have hs3 : (∑ c : Fin (n + 2), (Y (Fin.succ (Fin.succ c))) ^ 2)
        = (Y (Fin.succ (Fin.succ (0 : Fin (n + 2))))) ^ 2
            + ∑ c : Fin (n + 1), (Y (Fin.succ (Fin.succ (Fin.succ c)))) ^ 2 :=
      Fin.sum_univ_succ (f := fun c : Fin (n + 2) => (Y (Fin.succ (Fin.succ c))) ^ 2)
    have hs4 : (∑ c : Fin (n + 1), (Y (Fin.succ (Fin.succ (Fin.succ c)))) ^ 2)
        = (Y (Fin.succ (Fin.succ (Fin.succ (0 : Fin (n + 1)))))) ^ 2
            + ∑ c : Fin n, (Y (Fin.succ (Fin.succ (Fin.succ (Fin.succ c))))) ^ 2 :=
      Fin.sum_univ_succ (f := fun c : Fin (n + 1) => (Y (Fin.succ (Fin.succ (Fin.succ c)))) ^ 2)
    have hdecomp : (∑ c : Fin (n + 4), (Y c) ^ 2) =
        (Y ⟨0, h0l⟩) ^ 2 + (Y ⟨1, h1l⟩) ^ 2 + (Y ⟨2, h2l⟩) ^ 2 + (Y ⟨3, h3l⟩) ^ 2
          + ∑ k : Fin n, (Y (Fin.succ (Fin.succ (Fin.succ (Fin.succ k))))) ^ 2 := by
      rw [hs1, hs2, hs3, hs4, s0, s1, s2, s3]
      ring
    have hbound0 : (cc * Y ⟨0, h0l⟩ - cc * Y ⟨1, h1l⟩ - cc * Y ⟨2, h2l⟩ - cc * Y ⟨3, h3l⟩) ^ 2
        ≤ (Y ⟨0, h0l⟩) ^ 2 + (Y ⟨1, h1l⟩) ^ 2 + (Y ⟨2, h2l⟩) ^ 2 + (Y ⟨3, h3l⟩) ^ 2 := by
      have hb1 : (Y ⟨0, h0l⟩ - Y ⟨1, h1l⟩) ^ 2
          = (Y ⟨0, h0l⟩) ^ 2 + (Y ⟨1, h1l⟩) ^ 2 := by
        rw [show (Y ⟨0, h0l⟩ - Y ⟨1, h1l⟩) ^ 2
            = (Y ⟨0, h0l⟩) ^ 2 - 2 * (Y ⟨0, h0l⟩ * Y ⟨1, h1l⟩) + (Y ⟨1, h1l⟩) ^ 2 by ring,
          hY01']
        ring
      have hb2 : (Y ⟨2, h2l⟩ + Y ⟨3, h3l⟩) ^ 2
          = (Y ⟨2, h2l⟩) ^ 2 + (Y ⟨3, h3l⟩) ^ 2 := by
        rw [show (Y ⟨2, h2l⟩ + Y ⟨3, h3l⟩) ^ 2
            = (Y ⟨2, h2l⟩) ^ 2 + 2 * (Y ⟨2, h2l⟩ * Y ⟨3, h3l⟩) + (Y ⟨3, h3l⟩) ^ 2 by ring,
          hY23']
        ring
      have hcc : cc ^ 2 = 1 / 2 := by
        rw [pow_two]
        exact hcc2
      have hkey : ((Y ⟨0, h0l⟩ - Y ⟨1, h1l⟩) - (Y ⟨2, h2l⟩ + Y ⟨3, h3l⟩)) ^ 2
          ≤ 2 * ((Y ⟨0, h0l⟩ - Y ⟨1, h1l⟩) ^ 2 + (Y ⟨2, h2l⟩ + Y ⟨3, h3l⟩) ^ 2) := by
        have e : 2 * ((Y ⟨0, h0l⟩ - Y ⟨1, h1l⟩) ^ 2 + (Y ⟨2, h2l⟩ + Y ⟨3, h3l⟩) ^ 2)
            - ((Y ⟨0, h0l⟩ - Y ⟨1, h1l⟩) - (Y ⟨2, h2l⟩ + Y ⟨3, h3l⟩)) ^ 2
            = ((Y ⟨0, h0l⟩ - Y ⟨1, h1l⟩) + (Y ⟨2, h2l⟩ + Y ⟨3, h3l⟩)) ^ 2 := by
          ring
        rw [← sub_nonneg, e]
        exact sq_nonneg _
      have hfac : cc * Y ⟨0, h0l⟩ - cc * Y ⟨1, h1l⟩ - cc * Y ⟨2, h2l⟩ - cc * Y ⟨3, h3l⟩
          = cc * ((Y ⟨0, h0l⟩ - Y ⟨1, h1l⟩) - (Y ⟨2, h2l⟩ + Y ⟨3, h3l⟩)) := by
        ring
      rw [hfac, mul_pow, hcc]
      have h1 := mul_le_mul_of_nonneg_left hkey (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [hb1, hb2] at h1
      exact h1.trans (le_of_eq (by ring))
    have hmain : (∑ i : ↥(Finset.univ : Finset (Fin (n + 1))), ((A.mulVec y) i) ^ 2)
        ≤ ∑ j : ↥J, (y j) ^ 2 := by
      calc (∑ i : ↥(Finset.univ : Finset (Fin (n + 1))), ((A.mulVec y) i) ^ 2)
          = ∑ k : Fin (n + 1), (∑ j : ↥J, W2M k (j : Fin (n + 4)) * y j) ^ 2 := hstep
        _ = ∑ k : Fin (n + 1), (∑ c : Fin (n + 4), W2M k c * Y c) ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro k _
              rw [hA k]
        _ = (∑ c : Fin (n + 4), W2M (0 : Fin (n + 1)) c * Y c) ^ 2
              + ∑ k : Fin n, (∑ c : Fin (n + 4), W2M (Fin.succ k) c * Y c) ^ 2 := by
              rw [Fin.sum_univ_succ]
        _ = (cc * Y ⟨0, h0l⟩ - cc * Y ⟨1, h1l⟩ - cc * Y ⟨2, h2l⟩ - cc * Y ⟨3, h3l⟩) ^ 2
              + ∑ k : Fin n, (Y (Fin.succ (Fin.succ (Fin.succ (Fin.succ k))))) ^ 2 := by
              have hs : (∑ k : Fin n, (∑ c : Fin (n + 4), W2M (Fin.succ k) c * Y c) ^ 2)
                  = ∑ k : Fin n, (Y (Fin.succ (Fin.succ (Fin.succ (Fin.succ k))))) ^ 2 :=
                Finset.sum_congr rfl (fun k _ => by rw [hvalk k])
              rw [hval0, hs]
        _ ≤ ((Y ⟨0, h0l⟩) ^ 2 + (Y ⟨1, h1l⟩) ^ 2 + (Y ⟨2, h2l⟩) ^ 2 + (Y ⟨3, h3l⟩) ^ 2)
              + ∑ k : Fin n, (Y (Fin.succ (Fin.succ (Fin.succ (Fin.succ k))))) ^ 2 := by
              exact add_le_add hbound0 (le_refl _)
        _ = ∑ c : Fin (n + 4), (Y c) ^ 2 := hdecomp.symm
        _ = ∑ j : ↥J, (y j) ^ 2 := hYs
    rw [← Real.sqrt_sq (norm_nonneg x)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [hn1, hn2]
    exact hmain
  · norm_num
  /- @proof-region region.target-node.session.420569d2cbc1cbed end -/

end

end Statlib.Imported

