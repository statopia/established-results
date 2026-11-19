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
theorem statopia_math_node_2835278474_3cd50a68 : ∀ (d : ℕ) (hd : 2 ≤ d) (B : ℝ) (hB : 0 ≤ B) (alpha beta : Fin (d - 1) → ℝ)
    (hR : Rstar d B alpha beta ≠ 0)
    (I : Finset (Fin (d + 3))) (J : Finset (Fin (2 * d - 1))),
    let cc : ℝ := (Real.sqrt 2)⁻¹
    let q : Fin (d - 1) → ℝ := fun k => Rk d B alpha beta k / Rstar d B alpha beta
    let W0M : Matrix (Fin (2 * d - 1)) (Fin d) ℝ := fun i j =>
      if (j : ℕ) = 0 then (if (i : ℕ) = 0 then (1 : ℝ) else 0)
      else if (i : ℕ) = (j : ℕ) then (1 : ℝ)
      else if (i : ℕ) = d + ((j : ℕ) - 1) then -(Rstar d B alpha beta) else 0
    let b0M : Fin (2 * d - 1) → ℝ := fun i =>
      if (i : ℕ) < d then (0 : ℝ)
      else if h : (i : ℕ) - d < d - 1 then Rstar d B alpha beta * beta ⟨(i : ℕ) - d, h⟩
      else 0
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
      else if (i : ℕ) - 4 < d - 1 then (if (j : ℕ) = 1 + ((i : ℕ) - 4) then (1 : ℝ) else 0)
      else 0
    I ∈ admSets W1M (fun _ => (0 : ℝ)) → J ∈ admSets W0M b0M → subOpNorm W1M I J ≤ 1 := by
  /- @proof-region region.target-node.session.85e4628537353d11 begin -/
  intro d hd B hB alpha beta hR I J
  let cc : ℝ := (Real.sqrt 2)⁻¹
  let q : Fin (d - 1) → ℝ := fun k => Rk d B alpha beta k / Rstar d B alpha beta
  let W0M : Matrix (Fin (2 * d - 1)) (Fin d) ℝ := fun i j =>
      if (j : ℕ) = 0 then (if (i : ℕ) = 0 then (1 : ℝ) else 0)
      else if (i : ℕ) = (j : ℕ) then (1 : ℝ)
      else if (i : ℕ) = d + ((j : ℕ) - 1) then -(Rstar d B alpha beta) else 0
  let b0M : Fin (2 * d - 1) → ℝ := fun i =>
      if (i : ℕ) < d then (0 : ℝ)
      else if h : (i : ℕ) - d < d - 1 then Rstar d B alpha beta * beta ⟨(i : ℕ) - d, h⟩
      else 0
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
      else if (i : ℕ) - 4 < d - 1 then (if (j : ℕ) = 1 + ((i : ℕ) - 4) then (1 : ℝ) else 0)
      else 0
  dsimp only
  intro hI hJ
  have hcc_sq : cc ^ 2 = 1 / 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hccv : cc = (Real.sqrt 2)⁻¹ := rfl
    rw [hccv, inv_pow, h2]
    norm_num
  have hRstar_sq :
      Rstar d B alpha beta ^ 2 = ∑ k : Fin (d - 1), Rk d B alpha beta k ^ 2 := by
    unfold Rstar
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg (Rk d B alpha beta k)))]
  have hq_sq : ∑ k : Fin (d - 1), q k ^ 2 = 1 := by
    calc ∑ k : Fin (d - 1), q k ^ 2
        = ∑ k : Fin (d - 1), Rk d B alpha beta k ^ 2 / Rstar d B alpha beta ^ 2 := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          have hqv : q k = Rk d B alpha beta k / Rstar d B alpha beta := rfl
          rw [hqv, div_pow]
      _ = (∑ k : Fin (d - 1), Rk d B alpha beta k ^ 2) / Rstar d B alpha beta ^ 2 := by
          rw [Finset.sum_div]
      _ = Rstar d B alpha beta ^ 2 / Rstar d B alpha beta ^ 2 := by rw [hRstar_sq]
      _ = 1 := div_self (pow_ne_zero 2 hR)
  by_cases hne : I.Nonempty ∧ J.Nonempty
  · have hIn : I.Nonempty := hne.1
    have hJn : J.Nonempty := hne.2
    let A : Matrix I J ℝ :=
      W1M.submatrix (fun i : I => (i : Fin (d + 3))) (fun j : J => (j : Fin (2 * d - 1)))
    have hsub : subOpNorm W1M I J = spectralNorm A := by
      unfold subOpNorm
      rw [if_pos hne]
    have hspec_le : spectralNorm A ≤ 1 := by
      unfold spectralNorm
      refine ContinuousLinearMap.opNorm_le_bound
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) (by norm_num) (fun x => ?_)
      show ‖Matrix.toEuclideanLin A x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      have hsq : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Matrix.ofLp_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]
        have hmv : ∀ i : I, (A.mulVec x.ofLp) i = ∑ j : J, A i j * x.ofLp j := fun i => rfl
        let y : Fin (2 * d - 1) → ℝ := fun j => if h : j ∈ J then x.ofLp ⟨j, h⟩ else 0
        have hy : ∀ j : Fin (2 * d - 1), y j = if h : j ∈ J then x.ofLp ⟨j, h⟩ else 0 :=
          fun j => rfl
        have hyJ : ∀ j : J, y (j : Fin (2 * d - 1)) = x.ofLp j := by
          intro j
          rw [hy]
          exact dif_pos j.2
        have hy0 : ∀ j : Fin (2 * d - 1), j ∉ J → y j = 0 := by
          intro j hj
          rw [hy]
          exact dif_neg hj
        have hsum_off : ∀ (f : Fin (2 * d - 1) → ℝ), (∀ j, j ∉ J → f j = 0) →
            (∑ j : Fin (2 * d - 1), f j) = ∑ j : J, f (j : Fin (2 * d - 1)) := by
          intro f hf
          rw [← Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => hf j hj)]
          rw [← Finset.sum_attach (s := J) (f := f)]
          rw [Finset.univ_eq_attach]
        have hLHS : ∀ i : I, (∑ j : J, A i j * x.ofLp j)
            = ∑ j : Fin (2 * d - 1), W1M (i : Fin (d + 3)) j * y j := by
          intro i
          have hoff : ∀ j : Fin (2 * d - 1), j ∉ J →
              W1M (i : Fin (d + 3)) j * y j = 0 := by
            intro j hj
            show W1M (i : Fin (d + 3)) j * y j = 0
            rw [hy0 j hj, mul_zero]
          calc ∑ j : J, A i j * x.ofLp j
              = ∑ j : J, W1M (i : Fin (d + 3)) (j : Fin (2 * d - 1))
                  * y (j : Fin (2 * d - 1)) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                have hAj : A i j = W1M (i : Fin (d + 3)) (j : Fin (2 * d - 1)) := rfl
                rw [hyJ j, hAj]
            _ = ∑ j : Fin (2 * d - 1), W1M (i : Fin (d + 3)) j * y j :=
                (hsum_off (fun j => W1M (i : Fin (d + 3)) j * y j) hoff).symm
        have hRHS : (∑ j : Fin (2 * d - 1), y j ^ 2) = ∑ j : J, (x.ofLp j) ^ 2 := by
          rw [hsum_off (fun j => y j ^ 2) (fun j hj => by
            show y j ^ 2 = 0
            rw [hy0 j hj]
            ring)]
          exact Finset.sum_congr rfl (fun j _ => by rw [hyJ j])
        have hcore : (∑ i : I, (∑ j : Fin (2 * d - 1), W1M (i : Fin (d + 3)) j * y j) ^ 2)
            ≤ ∑ j : Fin (2 * d - 1), y j ^ 2 := by
          let e0 : Fin (2 * d - 1) := ⟨0, by omega⟩
          let ed : Fin (d - 1) → Fin (2 * d - 1) := fun k => ⟨d + (k : ℕ), by omega⟩
          let eu : Fin (d - 1) → Fin (2 * d - 1) := fun k => ⟨1 + (k : ℕ), by omega⟩
          let i0 : Fin (d + 3) := ⟨0, by omega⟩
          let i1 : Fin (d + 3) := ⟨1, by omega⟩
          let i2 : Fin (d + 3) := ⟨2, by omega⟩
          let i3 : Fin (d + 3) := ⟨3, by omega⟩
          have he0v : ((e0 : Fin (2 * d - 1)) : ℕ) = 0 := rfl
          have hedv : ∀ k : Fin (d - 1), ((ed k : Fin (2 * d - 1)) : ℕ) = d + (k : ℕ) := fun k => rfl
          have hdelta : ∀ (a : Fin (2 * d - 1)) (z : Fin (2 * d - 1) → ℝ),
              (∑ j : Fin (2 * d - 1), (if j = a then (1 : ℝ) else 0) * z j) = z a := by
            intro a z
            have h1 : (∑ j : Fin (2 * d - 1), (if j = a then (1 : ℝ) else 0) * z j)
                = (if a = a then (1 : ℝ) else 0) * z a := by
              refine Finset.sum_eq_single
                (f := fun j : Fin (2 * d - 1) => (if j = a then (1 : ℝ) else 0) * z j) a ?_ ?_
              · intro b _ hb
                show (if b = a then (1 : ℝ) else 0) * z b = 0
                rw [if_neg hb, zero_mul]
              · intro ha
                exact absurd (Finset.mem_univ a) ha
            rw [h1]
            simp
          have hcv0 : ∀ j : Fin (2 * d - 1),
              (if (j : ℕ) = 0 then (1 : ℝ) else 0) = (if j = e0 then (1 : ℝ) else 0) := by
            intro j
            by_cases h : j = e0
            · have hv : (j : ℕ) = 0 := by simp only [h, he0v]
              rw [if_pos hv, if_pos h]
            · have hv : ¬ ((j : ℕ) = 0) := by
                intro hh
                exact h (Fin.ext (by rw [he0v]; exact hh))
              rw [if_neg hv, if_neg h]
          have hcvk : ∀ (j : Fin (2 * d - 1)) (k : Fin (d - 1)),
              (if (j : ℕ) = d + (k : ℕ) then q k else 0) = (if j = ed k then q k else 0) := by
            intro j k
            by_cases h : j = ed k
            · have hv : (j : ℕ) = d + (k : ℕ) := by simp only [h, hedv]
              rw [if_pos hv, if_pos h]
            · have hv : ¬ ((j : ℕ) = d + (k : ℕ)) := by
                intro hh
                exact h (Fin.ext (by rw [hedv k]; exact hh))
              rw [if_neg hv, if_neg h]
          have hW0pt : ∀ j : Fin (2 * d - 1), W1M i0 j
              = cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
                + cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0) := by
            intro j
            simp only [W1M, i0]
            simp
          have hW1pt : ∀ j : Fin (2 * d - 1), W1M i1 j = -W1M i0 j := by
            intro j
            simp only [W1M, i0, i1]
            simp
          have hW2pt : ∀ j : Fin (2 * d - 1), W1M i2 j
              = cc * (if (j : ℕ) = 0 then (1 : ℝ) else 0)
                - cc * (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0) := by
            intro j
            simp only [W1M, i2]
            simp
          have hW3pt : ∀ j : Fin (2 * d - 1), W1M i3 j = -W1M i2 j := by
            intro j
            simp only [W1M, i2, i3]
            simp
          have hD2 : (∑ j : Fin (2 * d - 1),
                (∑ k : Fin (d - 1), if j = ed k then q k else 0) * y j)
              = ∑ k : Fin (d - 1), q k * y (ed k) := by
            calc (∑ j : Fin (2 * d - 1),
                  (∑ k : Fin (d - 1), if j = ed k then q k else 0) * y j)
                = ∑ j : Fin (2 * d - 1),
                    ∑ k : Fin (d - 1), (if j = ed k then q k else 0) * y j :=
                  Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])
              _ = ∑ k : Fin (d - 1),
                    ∑ j : Fin (2 * d - 1), (if j = ed k then q k else 0) * y j :=
                  Finset.sum_comm
              _ = ∑ k : Fin (d - 1), q k * y (ed k) := by
                  refine Finset.sum_congr rfl (fun k _ => ?_)
                  have hpt : ∀ j : Fin (2 * d - 1),
                      (if j = ed k then q k else 0) * y j
                        = (if j = ed k then q k * y j else 0) := by
                    intro j
                    by_cases h : j = ed k
                    · rw [if_pos h, if_pos h]
                    · rw [if_neg h, if_neg h, zero_mul]
                  have hsum : (∑ j : Fin (2 * d - 1),
                        (if j = ed k then q k * y j else 0))
                      = (if ed k = ed k then q k * y (ed k) else 0) := by
                    refine Finset.sum_eq_single
                      (f := fun j : Fin (2 * d - 1) => if j = ed k then q k * y j else 0)
                      (ed k) ?_ ?_
                    · intro b _ hb
                      show (if b = ed k then q k * y b else 0) = 0
                      rw [if_neg hb]
                    · intro ha
                      exact absurd (Finset.mem_univ (ed k)) ha
                  calc (∑ j : Fin (2 * d - 1), (if j = ed k then q k else 0) * y j)
                      = ∑ j : Fin (2 * d - 1), (if j = ed k then q k * y j else 0) :=
                        Finset.sum_congr rfl (fun j _ => hpt j)
                    _ = (if ed k = ed k then q k * y (ed k) else 0) := hsum
                    _ = q k * y (ed k) := by simp
          have hS0 : (∑ j : Fin (2 * d - 1), W1M i0 j * y j)
              = cc * y e0 + cc * (∑ k : Fin (d - 1), q k * y (ed k)) := by
            calc (∑ j : Fin (2 * d - 1), W1M i0 j * y j)
                = ∑ j : Fin (2 * d - 1),
                    (cc * ((if j = e0 then (1 : ℝ) else 0) * y j)
                      + cc * ((∑ k : Fin (d - 1), if j = ed k then q k else 0) * y j)) := by
                  refine Finset.sum_congr rfl (fun j _ => ?_)
                  rw [hW0pt j, hcv0 j,
                    show (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0)
                        = ∑ k : Fin (d - 1), if j = ed k then q k else 0 from
                      Finset.sum_congr rfl (fun k _ => hcvk j k)]
                  ring
              _ = cc * (∑ j : Fin (2 * d - 1), (if j = e0 then (1 : ℝ) else 0) * y j)
                    + cc * (∑ j : Fin (2 * d - 1),
                        (∑ k : Fin (d - 1), if j = ed k then q k else 0) * y j) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              _ = cc * y e0 + cc * (∑ k : Fin (d - 1), q k * y (ed k)) := by
                  rw [hdelta e0 y, hD2]
          have hS2 : (∑ j : Fin (2 * d - 1), W1M i2 j * y j)
              = cc * y e0 - cc * (∑ k : Fin (d - 1), q k * y (ed k)) := by
            calc (∑ j : Fin (2 * d - 1), W1M i2 j * y j)
                = ∑ j : Fin (2 * d - 1),
                    (cc * ((if j = e0 then (1 : ℝ) else 0) * y j)
                      - cc * ((∑ k : Fin (d - 1), if j = ed k then q k else 0) * y j)) := by
                  refine Finset.sum_congr rfl (fun j _ => ?_)
                  rw [hW2pt j, hcv0 j,
                    show (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then q k else 0)
                        = ∑ k : Fin (d - 1), if j = ed k then q k else 0 from
                      Finset.sum_congr rfl (fun k _ => hcvk j k)]
                  ring
              _ = cc * (∑ j : Fin (2 * d - 1), (if j = e0 then (1 : ℝ) else 0) * y j)
                    - cc * (∑ j : Fin (2 * d - 1),
                        (∑ k : Fin (d - 1), if j = ed k then q k else 0) * y j) := by
                  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              _ = cc * y e0 - cc * (∑ k : Fin (d - 1), q k * y (ed k)) := by
                  rw [hdelta e0 y, hD2]
          have hS1 : (∑ j : Fin (2 * d - 1), W1M i1 j * y j)
              = -(cc * y e0 + cc * (∑ k : Fin (d - 1), q k * y (ed k))) := by
            calc (∑ j : Fin (2 * d - 1), W1M i1 j * y j)
                = ∑ j : Fin (2 * d - 1), -(W1M i0 j * y j) := by
                  refine Finset.sum_congr rfl (fun j _ => ?_)
                  rw [hW1pt j]
                  ring
              _ = -(∑ j : Fin (2 * d - 1), W1M i0 j * y j) := by
                  rw [Finset.sum_neg_distrib]
              _ = -(cc * y e0 + cc * (∑ k : Fin (d - 1), q k * y (ed k))) := by
                  rw [hS0]
          have hS3 : (∑ j : Fin (2 * d - 1), W1M i3 j * y j)
              = -(cc * y e0 - cc * (∑ k : Fin (d - 1), q k * y (ed k))) := by
            calc (∑ j : Fin (2 * d - 1), W1M i3 j * y j)
                = ∑ j : Fin (2 * d - 1), -(W1M i2 j * y j) := by
                  refine Finset.sum_congr rfl (fun j _ => ?_)
                  rw [hW3pt j]
                  ring
              _ = -(∑ j : Fin (2 * d - 1), W1M i2 j * y j) := by
                  rw [Finset.sum_neg_distrib]
              _ = -(cc * y e0 - cc * (∑ k : Fin (d - 1), q k * y (ed k))) := by
                  rw [hS2]
          have heuv : ∀ k : Fin (d - 1), ((eu k : Fin (2 * d - 1)) : ℕ) = 1 + (k : ℕ) :=
            fun k => rfl
          have hi0v : ((i0 : Fin (d + 3)) : ℕ) = 0 := rfl
          have hi1v : ((i1 : Fin (d + 3)) : ℕ) = 1 := rfl
          have hi2v : ((i2 : Fin (d + 3)) : ℕ) = 2 := rfl
          have hi3v : ((i3 : Fin (d + 3)) : ℕ) = 3 := rfl
          have hIadm : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
              (W1M i, (fun _ => (0 : ℝ)) i) ≠ -(W1M j, (fun _ => (0 : ℝ)) j) := by
            have hmem : I ∈ Finset.univ.powerset.filter
                (fun I => ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
                  (W1M i, (fun _ => (0 : ℝ)) i) ≠ -(W1M j, (fun _ => (0 : ℝ)) j)) := hI
            exact (Finset.mem_filter.1 hmem).2
          have hrow01 : W1M i0 = -W1M i1 := by
            funext j
            simp only [W1M, i0, i1]
            simp
          have hrow23 : W1M i2 = -W1M i3 := by
            funext j
            simp only [W1M, i2, i3]
            simp
          have hnot01 : ¬ ((i0 : Fin (d + 3)) ∈ I ∧ (i1 : Fin (d + 3)) ∈ I) := by
            rintro ⟨h0, h1⟩
            have hne : i0 ≠ i1 := by
              intro h
              have hv := congrArg (fun x : Fin (d + 3) => (x : ℕ)) h
              simp only [hi0v, hi1v] at hv
              exact absurd hv (by norm_num)
            exact hIadm i0 h0 i1 h1 hne (by rw [hrow01]; simp)
          have hnot23 : ¬ ((i2 : Fin (d + 3)) ∈ I ∧ (i3 : Fin (d + 3)) ∈ I) := by
            rintro ⟨h0, h1⟩
            have hne : i2 ≠ i3 := by
              intro h
              have hv := congrArg (fun x : Fin (d + 3) => (x : ℕ)) h
              simp only [hi2v, hi3v] at hv
              exact absurd hv (by norm_num)
            exact hIadm i2 h0 i3 h1 hne (by rw [hrow23]; simp)
          have hU : 2 * (cc * y e0) ^ 2 = (y e0) ^ 2 := by
            rw [mul_pow, hcc_sq]
            ring
          have hV : 2 * (cc * (∑ k : Fin (d - 1), q k * y (ed k))) ^ 2
              ≤ ∑ k : Fin (d - 1), (y (ed k)) ^ 2 := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq
              (s := (Finset.univ : Finset (Fin (d - 1)))) (f := q)
              (g := fun k : Fin (d - 1) => y (ed k))
            rw [hq_sq, one_mul] at hcs
            rw [mul_pow, hcc_sq]
            nlinarith [hcs]
          have hcoord : (y e0) ^ 2 + (∑ k : Fin (d - 1), (y (ed k)) ^ 2)
              + (∑ k : Fin (d - 1), (y (eu k)) ^ 2) ≤ ∑ j : Fin (2 * d - 1), (y j) ^ 2 := by
            let Phi : Fin (d - 1) ⊕ Fin (d - 1) → Fin (2 * d - 1) := fun x =>
              match x with
              | Sum.inl k => eu k
              | Sum.inr k => ed k
            have hinj : Function.Injective Phi := by
              intro x z hxz
              rcases x with k | k <;> rcases z with k' | k' <;> simp only [Phi] at hxz
              · have h : ((eu k : Fin (2 * d - 1)) : ℕ) = ((eu k' : Fin (2 * d - 1)) : ℕ) := by
                  rw [hxz]
                simp only [heuv k, heuv k'] at h
                rw [Fin.ext (by omega : (k : ℕ) = (k' : ℕ))]
              · have h : ((eu k : Fin (2 * d - 1)) : ℕ) = ((ed k' : Fin (2 * d - 1)) : ℕ) := by
                  rw [hxz]
                simp only [heuv k, hedv k'] at h
                omega
              · have h : ((ed k : Fin (2 * d - 1)) : ℕ) = ((eu k' : Fin (2 * d - 1)) : ℕ) := by
                  rw [hxz]
                simp only [hedv k, heuv k'] at h
                omega
              · have h : ((ed k : Fin (2 * d - 1)) : ℕ) = ((ed k' : Fin (2 * d - 1)) : ℕ) := by
                  rw [hxz]
                simp only [hedv k, hedv k'] at h
                rw [Fin.ext (by omega : (k : ℕ) = (k' : ℕ))]
            have hnotin : e0 ∉ Finset.univ.image Phi := by
              intro hmem
              rw [Finset.mem_image] at hmem
              obtain ⟨x, -, hx⟩ := hmem
              rcases x with k | k
              · have h := congrArg (fun t : Fin (2 * d - 1) => (t : ℕ)) hx
                simp only [Phi, heuv k, he0v] at h
                omega
              · have h := congrArg (fun t : Fin (2 * d - 1) => (t : ℕ)) hx
                simp only [Phi, hedv k, he0v] at h
                omega
            have himg : (∑ j ∈ Finset.univ.image Phi, (y j) ^ 2)
                = (∑ k : Fin (d - 1), (y (eu k)) ^ 2)
                  + (∑ k : Fin (d - 1), (y (ed k)) ^ 2) := by
              have h1 : (∑ j ∈ Finset.univ.image Phi, (y j) ^ 2)
                  = ∑ x : Fin (d - 1) ⊕ Fin (d - 1), (y (Phi x)) ^ 2 :=
                Finset.sum_image (fun a _ b _ hab => hinj hab)
              rw [h1, Fintype.sum_sum_type]
            calc (y e0) ^ 2 + (∑ k : Fin (d - 1), (y (ed k)) ^ 2)
                  + (∑ k : Fin (d - 1), (y (eu k)) ^ 2)
                = (y e0) ^ 2 + ((∑ k : Fin (d - 1), (y (eu k)) ^ 2)
                  + (∑ k : Fin (d - 1), (y (ed k)) ^ 2)) := by ring
              _ = (y e0) ^ 2 + (∑ j ∈ Finset.univ.image Phi, (y j) ^ 2) := by rw [himg]
              _ = (∑ j ∈ insert e0 (Finset.univ.image Phi), (y j) ^ 2) :=
                  (Finset.sum_insert (f := fun j : Fin (2 * d - 1) => (y j) ^ 2) hnotin).symm
              _ ≤ ∑ j : Fin (2 * d - 1), (y j) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin (2 * d - 1) => (y j) ^ 2)
                    (Finset.subset_univ _) (fun j _ _ => sq_nonneg (y j))
          have hIite : ∀ (a : Fin (d + 3)) (c : ℝ),
              (∑ i ∈ I, (if i = a then c else 0)) = (if a ∈ I then c else 0) := by
            intro a c
            by_cases ha : a ∈ I
            · refine (Finset.sum_eq_single
                (f := fun i : Fin (d + 3) => if i = a then c else 0) a ?_ ?_).trans ?_
              · intro b _ hb
                show (if b = a then c else 0) = 0
                rw [if_neg hb]
              · intro h
                exact absurd ha h
              · simp [ha]
            · have hzero : (∑ i ∈ I, (if i = a then c else 0)) = 0 := by
                refine Finset.sum_eq_zero (fun i hi => ?_)
                show (if i = a then c else 0) = 0
                have hia : ¬ (i = a) := by
                  rintro rfl
                  exact ha hi
                rw [if_neg hia]
              rw [hzero]
              simp [ha]
          have hIitev : ∀ (k : ℕ) (a : Fin (d + 3)), (a : ℕ) = k → ∀ c : ℝ,
              (∑ i ∈ I, (if (i : ℕ) = k then c else 0)) = (if a ∈ I then c else 0) := by
            intro k a hk c
            have hc : ∀ i : Fin (d + 3),
                (if (i : ℕ) = k then c else 0) = (if i = a then c else 0) := by
              intro i
              by_cases h : i = a
              · have hv : (i : ℕ) = k := by rw [h, hk]
                rw [if_pos hv, if_pos h]
              · have hv : ¬ ((i : ℕ) = k) := by
                  intro hh
                  exact h (Fin.ext (by rw [hh, hk]))
                rw [if_neg hv, if_neg h]
            exact (Finset.sum_congr rfl (fun i _ => hc i)).trans (hIite a c)
          have hstructeq : (∑ i ∈ I, (if (i : ℕ) < 4
                then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
              = (∑ i ∈ I, (if (i : ℕ) = 0 then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
                + (∑ i ∈ I, (if (i : ℕ) = 1 then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
                + (∑ i ∈ I, (if (i : ℕ) = 2 then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
                + (∑ i ∈ I, (if (i : ℕ) = 3 then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            by_cases h4 : (i : ℕ) < 4
            · have hc : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 := by omega
              rcases hc with h | h | h | h
              · rw [h]; simp
              · rw [h]; simp
              · rw [h]; simp
              · rw [h]; simp
            · have e0 : (i : ℕ) ≠ 0 := by omega
              have e1 : (i : ℕ) ≠ 1 := by omega
              have e2 : (i : ℕ) ≠ 2 := by omega
              have e3 : (i : ℕ) ≠ 3 := by omega
              simp [h4, e0, e1, e2, e3]
          have hs0 : (∑ i ∈ I, (if (i : ℕ) = 0
                then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
              = (if i0 ∈ I
                  then (cc * y e0 + cc * (∑ k : Fin (d - 1), q k * y (ed k))) ^ 2 else 0) := by
            have hcc : (∑ i ∈ I, (if (i : ℕ) = 0
                  then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
                = ∑ i ∈ I, (if (i : ℕ) = 0
                  then (cc * y e0 + cc * (∑ k : Fin (d - 1), q k * y (ed k))) ^ 2 else 0) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              by_cases h : (i : ℕ) = 0
              · have hii : i = i0 := Fin.ext (by rw [h, hi0v])
                rw [if_pos h, if_pos h, hii, hS0]
              · rw [if_neg h, if_neg h]
            exact hcc.trans (hIitev 0 i0 hi0v _)
          have hs1 : (∑ i ∈ I, (if (i : ℕ) = 1
                then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
              = (if i1 ∈ I
                  then (cc * y e0 + cc * (∑ k : Fin (d - 1), q k * y (ed k))) ^ 2 else 0) := by
            have hcc : (∑ i ∈ I, (if (i : ℕ) = 1
                  then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
                = ∑ i ∈ I, (if (i : ℕ) = 1
                  then (cc * y e0 + cc * (∑ k : Fin (d - 1), q k * y (ed k))) ^ 2 else 0) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              by_cases h : (i : ℕ) = 1
              · have hii : i = i1 := Fin.ext (by rw [h, hi1v])
                rw [if_pos h, if_pos h, hii, hS1]
                ring
              · rw [if_neg h, if_neg h]
            exact hcc.trans (hIitev 1 i1 hi1v _)
          have hs2 : (∑ i ∈ I, (if (i : ℕ) = 2
                then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
              = (if i2 ∈ I
                  then (cc * y e0 - cc * (∑ k : Fin (d - 1), q k * y (ed k))) ^ 2 else 0) := by
            have hcc : (∑ i ∈ I, (if (i : ℕ) = 2
                  then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
                = ∑ i ∈ I, (if (i : ℕ) = 2
                  then (cc * y e0 - cc * (∑ k : Fin (d - 1), q k * y (ed k))) ^ 2 else 0) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              by_cases h : (i : ℕ) = 2
              · have hii : i = i2 := Fin.ext (by rw [h, hi2v])
                rw [if_pos h, if_pos h, hii, hS2]
              · rw [if_neg h, if_neg h]
            exact hcc.trans (hIitev 2 i2 hi2v _)
          have hs3 : (∑ i ∈ I, (if (i : ℕ) = 3
                then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
              = (if i3 ∈ I
                  then (cc * y e0 - cc * (∑ k : Fin (d - 1), q k * y (ed k))) ^ 2 else 0) := by
            have hcc : (∑ i ∈ I, (if (i : ℕ) = 3
                  then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
                = ∑ i ∈ I, (if (i : ℕ) = 3
                  then (cc * y e0 - cc * (∑ k : Fin (d - 1), q k * y (ed k))) ^ 2 else 0) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              by_cases h : (i : ℕ) = 3
              · have hii : i = i3 := Fin.ext (by rw [h, hi3v])
                rw [if_pos h, if_pos h, hii, hS3]
                ring
              · rw [if_neg h, if_neg h]
            exact hcc.trans (hIitev 3 i3 hi3v _)
          have hstruct : (∑ i ∈ I, (if (i : ℕ) < 4
                then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
              ≤ 2 * (cc * y e0) ^ 2 + 2 * (cc * (∑ k : Fin (d - 1), q k * y (ed k))) ^ 2 := by
            rw [hstructeq, hs0, hs1, hs2, hs3]
            let U : ℝ := cc * y e0
            let V : ℝ := cc * (∑ k : Fin (d - 1), q k * y (ed k))
            show ((if i0 ∈ I then (U + V) ^ 2 else 0) + (if i1 ∈ I then (U + V) ^ 2 else 0)
                + (if i2 ∈ I then (U - V) ^ 2 else 0)) + (if i3 ∈ I then (U - V) ^ 2 else 0)
              ≤ 2 * U ^ 2 + 2 * V ^ 2
            have hA : (if i0 ∈ I then (U + V) ^ 2 else 0) + (if i1 ∈ I then (U + V) ^ 2 else 0)
                ≤ (U + V) ^ 2 := by
              by_cases m0 : i0 ∈ I
              · have m1 : i1 ∉ I := fun h => hnot01 ⟨m0, h⟩
                rw [if_pos m0, if_neg m1]
                simp
              · by_cases m1 : i1 ∈ I
                · rw [if_neg m0, if_pos m1]
                  simp
                · rw [if_neg m0, if_neg m1, zero_add]
                  exact sq_nonneg _
            have hB : (if i2 ∈ I then (U - V) ^ 2 else 0) + (if i3 ∈ I then (U - V) ^ 2 else 0)
                ≤ (U - V) ^ 2 := by
              by_cases m2 : i2 ∈ I
              · have m3 : i3 ∉ I := fun h => hnot23 ⟨m2, h⟩
                rw [if_pos m2, if_neg m3]
                simp
              · by_cases m3 : i3 ∈ I
                · rw [if_neg m2, if_pos m3]
                  simp
                · rw [if_neg m2, if_neg m3, zero_add]
                  exact sq_nonneg _
            have hring : 2 * U ^ 2 + 2 * V ^ 2 = (U + V) ^ 2 + (U - V) ^ 2 := by ring
            rw [hring]
            calc ((if i0 ∈ I then (U + V) ^ 2 else 0) + (if i1 ∈ I then (U + V) ^ 2 else 0)
                  + (if i2 ∈ I then (U - V) ^ 2 else 0)) + (if i3 ∈ I then (U - V) ^ 2 else 0)
                = ((if i0 ∈ I then (U + V) ^ 2 else 0) + (if i1 ∈ I then (U + V) ^ 2 else 0))
                  + ((if i2 ∈ I then (U - V) ^ 2 else 0) + (if i3 ∈ I then (U - V) ^ 2 else 0)) := by
                  ring
              _ ≤ (U + V) ^ 2 + (U - V) ^ 2 := add_le_add hA hB
          have hcvu : ∀ (m : ℕ) (a : Fin (2 * d - 1)), (a : ℕ) = 1 + m →
              ∀ j : Fin (2 * d - 1),
              (if (j : ℕ) = 1 + m then (1 : ℝ) else 0) = (if j = a then (1 : ℝ) else 0) := by
            intro m a ha j
            by_cases h : j = a
            · have hv : (j : ℕ) = 1 + m := by rw [h, ha]
              rw [if_pos hv, if_pos h]
            · have hv : ¬ ((j : ℕ) = 1 + m) := by
                intro hh
                exact h (Fin.ext (by rw [hh, ha]))
              rw [if_neg hv, if_neg h]
          have hunitrow : ∀ i : Fin (d + 3), ¬ ((i : ℕ) < 4) →
              (∑ j : Fin (2 * d - 1), W1M i j * y j)
                = y (eu ⟨(i : ℕ) - 4, by omega⟩) := by
            intro i hi
            have h0 : (i : ℕ) ≠ 0 := by omega
            have h1 : (i : ℕ) ≠ 1 := by omega
            have h2 : (i : ℕ) ≠ 2 := by omega
            have h3 : (i : ℕ) ≠ 3 := by omega
            have h5 : (i : ℕ) - 4 < d - 1 := by omega
            have hpt : ∀ j : Fin (2 * d - 1), W1M i j
                = (if (j : ℕ) = 1 + ((i : ℕ) - 4) then (1 : ℝ) else 0) := by
              intro j
              simp only [W1M]
              simp [h0, h1, h2, h3, h5]
            calc (∑ j : Fin (2 * d - 1), W1M i j * y j)
                = ∑ j : Fin (2 * d - 1),
                    (if (j : ℕ) = 1 + ((i : ℕ) - 4) then (1 : ℝ) else 0) * y j :=
                  Finset.sum_congr rfl (fun j _ => by rw [hpt j])
              _ = ∑ j : Fin (2 * d - 1),
                    (if j = (⟨1 + ((i : ℕ) - 4), by omega⟩ : Fin (2 * d - 1))
                      then (1 : ℝ) else 0) * y j :=
                  Finset.sum_congr rfl (fun j _ => by
                    rw [hcvu ((i : ℕ) - 4) ⟨1 + ((i : ℕ) - 4), by omega⟩ rfl j])
              _ = y (⟨1 + ((i : ℕ) - 4), by omega⟩ : Fin (2 * d - 1)) := hdelta _ y
              _ = y (eu ⟨(i : ℕ) - 4, by omega⟩) := rfl
          have hunit : (∑ i ∈ I, (if (i : ℕ) < 4 then (0 : ℝ)
                else (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2))
              ≤ ∑ k : Fin (d - 1), (y (eu k)) ^ 2 := by
            let psi : Fin (d + 3) → Fin (d - 1) := fun i => ⟨(i : ℕ) - 4, by omega⟩
            let S : Finset (Fin (d + 3)) := I.filter (fun i : Fin (d + 3) => ¬ ((i : ℕ) < 4))
            have hfil : (∑ i ∈ I, (if (i : ℕ) < 4 then (0 : ℝ)
                  else (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2))
                = ∑ i ∈ S, (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 := by
              have h1 : (∑ i ∈ I.filter (fun i : Fin (d + 3) => ¬ ((i : ℕ) < 4)),
                    (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2)
                  = ∑ i ∈ S, (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 := rfl
              rw [← h1,
                Finset.sum_filter (p := fun i : Fin (d + 3) => ¬ ((i : ℕ) < 4))
                  (f := fun i : Fin (d + 3) =>
                    (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2)]
              exact Finset.sum_congr rfl (fun i _ => by by_cases h : (i : ℕ) < 4 <;> simp [h])
            rw [hfil]
            have hrow : ∀ i ∈ S,
                (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 = (y (eu (psi i))) ^ 2 := by
              intro i hi
              have hi4 : ¬ ((i : ℕ) < 4) := (Finset.mem_filter.1 hi).2
              rw [hunitrow i hi4]
            have himg : (∑ k ∈ S.image psi, (y (eu k)) ^ 2)
                = ∑ i ∈ S, (y (eu (psi i))) ^ 2 :=
              Finset.sum_image (fun a ha b hb hab => by
                have ha4 : ¬ ((a : ℕ) < 4) := (Finset.mem_filter.1 ha).2
                have hb4 : ¬ ((b : ℕ) < 4) := (Finset.mem_filter.1 hb).2
                have hv : (a : ℕ) - 4 = (b : ℕ) - 4 := by
                  have h2 : (psi a : ℕ) = (psi b : ℕ) :=
                    congrArg (fun k : Fin (d - 1) => (k : ℕ)) hab
                  simpa only [psi] using h2
                exact Fin.ext (by omega))
            calc (∑ i ∈ S, (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2)
                = ∑ i ∈ S, (y (eu (psi i))) ^ 2 := Finset.sum_congr rfl hrow
              _ = ∑ k ∈ S.image psi, (y (eu k)) ^ 2 := himg.symm
              _ ≤ ∑ k : Fin (d - 1), (y (eu k)) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (f := fun k : Fin (d - 1) => (y (eu k)) ^ 2)
                    (Finset.subset_univ _) (fun k _ _ => sq_nonneg (y (eu k)))
          have hconv : (∑ i : I, (∑ j : Fin (2 * d - 1), W1M (i : Fin (d + 3)) j * y j) ^ 2)
              = ∑ i ∈ I, (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 := by
            rw [← Finset.sum_attach (s := I)
              (f := fun i : Fin (d + 3) => (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2)]
            rw [Finset.univ_eq_attach]
          rw [hconv]
          have hsplit : (∑ i ∈ I, (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2)
              = (∑ i ∈ I, (if (i : ℕ) < 4
                  then (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2 else 0))
                + (∑ i ∈ I, (if (i : ℕ) < 4 then (0 : ℝ)
                  else (∑ j : Fin (2 * d - 1), W1M i j * y j) ^ 2)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun i _ => by by_cases h : (i : ℕ) < 4 <;> simp [h])
          rw [hsplit]
          refine le_trans (add_le_add hstruct hunit) ?_
          have h1 : 2 * (cc * y e0) ^ 2 + 2 * (cc * (∑ k : Fin (d - 1), q k * y (ed k))) ^ 2
              ≤ (y e0) ^ 2 + (∑ k : Fin (d - 1), (y (ed k)) ^ 2) :=
            add_le_add (le_of_eq hU) hV
          exact le_trans
            (add_le_add h1 (le_refl (∑ k : Fin (d - 1), (y (eu k)) ^ 2))) hcoord
        calc ∑ i : I, ((A.mulVec x.ofLp) i) ^ 2
            = ∑ i : I, (∑ j : J, A i j * x.ofLp j) ^ 2 := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [hmv i]
          _ = ∑ i : I, (∑ j : Fin (2 * d - 1), W1M (i : Fin (d + 3)) j * y j) ^ 2 :=
              Finset.sum_congr rfl (fun i _ => by rw [hLHS i])
          _ ≤ ∑ j : Fin (2 * d - 1), y j ^ 2 := hcore
          _ = ∑ j : J, (x.ofLp j) ^ 2 := hRHS
      rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hsq
      exact hsq
    exact hsub.trans_le hspec_le
  · simp [subOpNorm, hne]
  /- @proof-region region.target-node.session.85e4628537353d11 end -/

end

end Statlib.Imported

