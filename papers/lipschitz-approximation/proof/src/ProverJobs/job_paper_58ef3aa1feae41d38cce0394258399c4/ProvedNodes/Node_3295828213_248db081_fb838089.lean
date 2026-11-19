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
theorem statopia_math_node_3295828213_248db081 : ∀ (n : ℕ) (c h : ℝ) (M : Fin n → ℝ)
    (Theta : SSNN) (s Ms K : ℝ) (hs : s = Real.sqrt (1 / 2)) (hdepth : Theta.depth = 2)
    (hd1 : 2 * n + 4 = Theta.dim 1) (hd2 : n + 4 = Theta.dim 2)
    (hd3 : n + 2 = Theta.dim 3)
    (hW1 : ∀ (i : Fin (n + 4)) (q : Fin (2 * n + 4)),
      Theta.weight 1 (Fin.cast hd2 i) (Fin.cast hd1 q) =
        if i.val = 0 then
          ((if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 1 then
          ((if q.val = 0 then s else 0) + (if q.val = n + 2 then s * c / Ms else 0)
            + (if q.val = n + 3 then s * c / Ms else 0)
            + ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 2 then
          (-(if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 3 then (if q.val = 1 then (1 : ℝ) else 0)
        else (if q.val = 2 + (i.val - 4) then (1 : ℝ) else 0))
    (hb1 : ∀ (i : Fin (n + 4)),
      Theta.bias 1 (Fin.cast hd2 i) =
        if i.val = 0 then s * (c * (h / 2) + K)
        else if i.val = 1 then -(s * (c * (h / 2)))
        else if i.val = 2 then s * (c * (h / 2)) else 0)
    (hW2 : ∀ (i : Fin (n + 2)) (q : Fin (n + 4)),
      Theta.weight 2 (Fin.cast hd3 i) (Fin.cast hd2 q) =
        if i.val = 0 then
          (s * (if q.val = 0 then (1 : ℝ) else 0) + s * (if q.val = 1 then 1 else 0)
            + s * (if q.val = 2 then 1 else 0))
        else if i.val = 1 then (if q.val = 3 then (1 : ℝ) else 0)
        else (if q.val = (i.val - 2) + 4 then (1 : ℝ) else 0))
    (J : Finset (Fin (Theta.dim 2))) (hJ : J ∈ admSet Theta 2) (y : ↥J → ℝ),
    ∑ i : ↥(Finset.univ : Finset (Fin (Theta.dim (2 + 1)))),
        (∑ j : ↥J, Theta.weight 2 (↑i) (↑j) * y j) ^ 2 ≤
      ∑ j : ↥J, (y j) ^ 2 := by
  /- @proof-region region.target-node.session.321c8b958439f56e begin -/
  intro n c h M Theta s Ms K hs hdepth hd1 hd2 hd3 hW1 hb1 hW2 J hJ y
  have hd_ne : ¬ (1 = Theta.depth) := by omega
  have hJc : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → rowPair Theta 1 i ≠ -rowPair Theta 1 j := by
    have h := hJ
    simp only [admSet, hdepth, if_neg (by norm_num : ¬(1 = 2)), Set.mem_setOf_eq] at h
    exact h
  have h1v : (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4)).val = 1 := rfl
  have h2v : (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4)).val = 2 := rfl
  have hrow_eq :
      rowPair Theta 1 (Fin.cast hd2 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4))) =
        -rowPair Theta 1 (Fin.cast hd2 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4))) := by
    have hw :
        (fun q => Theta.weight 1 (Fin.cast hd2 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4))) q) =
          -(fun q => Theta.weight 1 (Fin.cast hd2 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4))) q) := by
      funext q
      show Theta.weight 1 (Fin.cast hd2 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4))) q =
        -Theta.weight 1 (Fin.cast hd2 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4))) q
      have hq : Fin.cast hd1 (Fin.cast hd1.symm q) = q := Fin.ext rfl
      have e1 := hW1 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4)) (Fin.cast hd1.symm q)
      have e2 := hW1 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4)) (Fin.cast hd1.symm q)
      rw [hq] at e1 e2
      rw [e1, e2, h1v, h2v]
      rw [if_neg (by norm_num : ¬((1:ℕ) = 0)), if_pos (by norm_num : ((1:ℕ) = 1)),
        if_neg (by norm_num : ¬((2:ℕ) = 0)), if_neg (by norm_num : ¬((2:ℕ) = 1)),
        if_pos (by norm_num : ((2:ℕ) = 2))]
      ring
    have hb :
        Theta.bias 1 (Fin.cast hd2 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4))) =
          -Theta.bias 1 (Fin.cast hd2 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4))) := by
      have e1 := hb1 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4))
      have e2 := hb1 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4))
      rw [e1, e2, h1v, h2v]
      rw [if_neg (by norm_num : ¬((1:ℕ) = 0)), if_pos (by norm_num : ((1:ℕ) = 1)),
        if_neg (by norm_num : ¬((2:ℕ) = 0)), if_neg (by norm_num : ¬((2:ℕ) = 1)),
        if_pos (by norm_num : ((2:ℕ) = 2))]
    simp only [rowPair]
    rw [hw, hb]
    rfl
  have hne : Fin.cast hd2 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4)) ≠
      Fin.cast hd2 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4)) := by
    intro h
    exact absurd (show (1:ℕ) = 2 from congrArg Fin.val ((Fin.cast_inj hd2).mp h)) (by norm_num)
  have hnotboth : ¬ ((Fin.cast hd2 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4))) ∈ J ∧
      (Fin.cast hd2 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4))) ∈ J) := by
    rintro ⟨h1, h2⟩
    exact hJc _ h1 _ h2 hne hrow_eq
  let u : Fin (n + 4) → ℝ :=
    fun c => if h : Fin.cast hd2 c ∈ J then y ⟨Fin.cast hd2 c, h⟩ else 0
  have sum_single : ∀ (c : ℕ) (hc : c < n + 4),
      ∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = c then (1:ℝ) else 0) * y j = u ⟨c, hc⟩ := by
    intro c hc
    show ∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = c then (1:ℝ) else 0) * y j
        = (if h : (Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4))) ∈ J
            then y ⟨Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4)), h⟩ else 0)
    have hval : (Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4))).val = c := rfl
    by_cases hcJ : (Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4))) ∈ J
    · rw [dif_pos hcJ]
      have key : (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = c then (1:ℝ) else 0) * y j)
          = (if (Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4))).val = c then (1:ℝ) else 0)
            * y ⟨Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4)), hcJ⟩ := by
        refine Finset.sum_eq_single (⟨Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4)), hcJ⟩ : ↥J) ?_ ?_
        · intro b _ hb
          rw [if_neg (fun hbc : (↑b : Fin (Theta.dim 2)).val = c =>
            hb (Subtype.ext (Fin.ext (by rw [hbc, hval])))), zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [key, if_pos hval]
      simp
    · rw [dif_neg hcJ]
      refine Finset.sum_eq_zero ?_
      intro j _
      rw [if_neg (fun hjc : (↑j : Fin (Theta.dim 2)).val = c =>
        hcJ (by
          have hje : (↑j : Fin (Theta.dim 2)) = Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4)) :=
            Fin.ext (by rw [hjc, hval])
          rw [← hje]
          exact j.2)), zero_mul]
  have hu_sum : ∑ c : Fin (n + 4), (u c)^2 = ∑ j : ↥J, (y j)^2 := by
    have h1 : ∑ c : Fin (n + 4), (u c)^2
        = ∑ a : Fin (Theta.dim 2), (if h : a ∈ J then y ⟨a, h⟩ else 0)^2 := by
      rw [← Equiv.sum_comp (finCongr hd2.symm) (fun c : Fin (n + 4) => (u c)^2)]
      apply Finset.sum_congr rfl
      intro a _
      rfl
    rw [h1]
    have h2 : ∑ a : Fin (Theta.dim 2), (if h : a ∈ J then y ⟨a, h⟩ else 0)^2
        = ∑ a ∈ J, (if h : a ∈ J then y ⟨a, h⟩ else 0)^2 := by
      have hzero : ∀ x ∈ (Finset.univ : Finset (Fin (Theta.dim 2))), x ∉ J →
          (if h : x ∈ J then y ⟨x, h⟩ else 0)^2 = 0 := by
        intro x _ hx
        rw [dif_neg hx]
        ring
      exact (Finset.sum_subset (fun x _ => Finset.mem_univ x) hzero).symm
    rw [h2]
    have h3 : ∑ a ∈ J, (if h : a ∈ J then y ⟨a, h⟩ else 0)^2 = ∑ j : ↥J, (y j)^2 := by
      rw [← Finset.sum_attach J (fun a => (if h : a ∈ J then y ⟨a, h⟩ else 0)^2),
        Finset.univ_eq_attach]
      apply Finset.sum_congr rfl
      intro x _
      rw [dif_pos x.2]
    rw [h3]
  let g : Fin (n + 2) → ℝ := fun i => ∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j
  have hW2r : ∀ (i : Fin (n + 2)) (j : ↥J),
      Theta.weight 2 (Fin.cast hd3 i) (↑j) =
        (if i.val = 0 then (s * (if (↑j : Fin (Theta.dim 2)).val = 0 then (1:ℝ) else 0)
            + s * (if (↑j : Fin (Theta.dim 2)).val = 1 then (1:ℝ) else 0)
            + s * (if (↑j : Fin (Theta.dim 2)).val = 2 then (1:ℝ) else 0))
        else if i.val = 1 then (if (↑j : Fin (Theta.dim 2)).val = 3 then (1:ℝ) else 0)
        else (if (↑j : Fin (Theta.dim 2)).val = (i.val - 2) + 4 then (1:ℝ) else 0)) := by
    intro i j
    have hq : Fin.cast hd2 (Fin.cast hd2.symm (↑j : Fin (Theta.dim 2))) = ↑j := Fin.ext rfl
    have e := hW2 i (Fin.cast hd2.symm (↑j : Fin (Theta.dim 2)))
    rw [hq] at e
    exact e
  have row0 : g 0 = s * u ⟨0, by omega⟩ + s * u ⟨1, by omega⟩ + s * u ⟨2, by omega⟩ := by
    show (∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 (0 : Fin (n + 2))) (↑j) * y j)
        = s * u ⟨0, by omega⟩ + s * u ⟨1, by omega⟩ + s * u ⟨2, by omega⟩
    have h00 : (0 : Fin (n + 2)).val = 0 := rfl
    have step : ∀ j : ↥J, Theta.weight 2 (Fin.cast hd3 (0 : Fin (n + 2))) (↑j) * y j
        = s * ((if (↑j : Fin (Theta.dim 2)).val = 0 then (1:ℝ) else 0) * y j)
          + s * ((if (↑j : Fin (Theta.dim 2)).val = 1 then (1:ℝ) else 0) * y j)
          + s * ((if (↑j : Fin (Theta.dim 2)).val = 2 then (1:ℝ) else 0) * y j) := by
      intro j
      rw [hW2r, if_pos h00]
      ring
    rw [Finset.sum_congr rfl (fun j _ => step j), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_single 0 (by omega), sum_single 1 (by omega), sum_single 2 (by omega)]
  have row1 : g ((0 : Fin (n + 1)).succ) = u ⟨3, by omega⟩ := by
    show (∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 ((0 : Fin (n + 1)).succ)) (↑j) * y j)
        = u ⟨3, by omega⟩
    have h11 : ((0 : Fin (n + 1)).succ : Fin (n + 2)).val = 1 := rfl
    have h10 : ¬ (((0 : Fin (n + 1)).succ : Fin (n + 2)).val = 0) := by rw [h11]; omega
    have step : ∀ j : ↥J, Theta.weight 2 (Fin.cast hd3 ((0 : Fin (n + 1)).succ)) (↑j) * y j
        = (if (↑j : Fin (Theta.dim 2)).val = 3 then (1:ℝ) else 0) * y j := by
      intro j
      rw [hW2r, if_neg h10, if_pos h11]
    rw [Finset.sum_congr rfl (fun j _ => step j), sum_single 3 (by omega)]
  have rowk : ∀ k : Fin n, g (k.succ.succ) = u ⟨k.val + 4, by omega⟩ := by
    intro k
    show (∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 (k.succ.succ)) (↑j) * y j) = u ⟨k.val + 4, by omega⟩
    have hk : (k.succ.succ : Fin (n + 2)).val = k.val + 2 := rfl
    have hk0 : ¬ ((k.succ.succ : Fin (n + 2)).val = 0) := by rw [hk]; omega
    have hk1 : ¬ ((k.succ.succ : Fin (n + 2)).val = 1) := by rw [hk]; omega
    have hk2 : (k.succ.succ : Fin (n + 2)).val - 2 + 4 = k.val + 4 := by rw [hk]; omega
    have step : ∀ j : ↥J, Theta.weight 2 (Fin.cast hd3 (k.succ.succ)) (↑j) * y j
        = (if (↑j : Fin (Theta.dim 2)).val = k.val + 4 then (1:ℝ) else 0) * y j := by
      intro j
      rw [hW2r, if_neg hk0, if_neg hk1, hk2]
    rw [Finset.sum_congr rfl (fun j _ => step j), sum_single (k.val + 4) (by omega)]
  have hu12 : u ⟨1, by omega⟩ * u ⟨2, by omega⟩ = 0 := by
    show (if h : Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4)) ∈ J
            then y ⟨Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4)), h⟩ else 0)
        * (if h : Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4)) ∈ J
            then y ⟨Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4)), h⟩ else 0) = 0
    by_cases h1 : Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4)) ∈ J
    · by_cases h2 : Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4)) ∈ J
      · exact absurd ⟨h1, h2⟩ hnotboth
      · rw [dif_pos h1, dif_neg h2, mul_zero]
    · rw [dif_neg h1, zero_mul]
  have key : (s * (u ⟨0, by omega⟩ + u ⟨1, by omega⟩ + u ⟨2, by omega⟩))^2
      ≤ u ⟨0, by omega⟩^2 + u ⟨1, by omega⟩^2 + u ⟨2, by omega⟩^2 := by
    have hs2 : s ^ 2 = 1 / 2 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
    have h1 : (s * (u ⟨0, by omega⟩ + u ⟨1, by omega⟩ + u ⟨2, by omega⟩))^2
        = (1/2) * (u ⟨0, by omega⟩ + u ⟨1, by omega⟩ + u ⟨2, by omega⟩)^2 := by
      rw [mul_pow, hs2]
    rw [h1]
    have e : 2 * (u ⟨0, by omega⟩^2 + u ⟨1, by omega⟩^2 + u ⟨2, by omega⟩^2)
        - (u ⟨0, by omega⟩ + u ⟨1, by omega⟩ + u ⟨2, by omega⟩)^2
        = (u ⟨0, by omega⟩ - u ⟨1, by omega⟩ - u ⟨2, by omega⟩)^2
          - 4 * (u ⟨1, by omega⟩ * u ⟨2, by omega⟩) := by ring
    nlinarith [sq_nonneg (u ⟨0, by omega⟩ - u ⟨1, by omega⟩ - u ⟨2, by omega⟩), hu12, e]
  have houter : ∑ i : ↥(Finset.univ : Finset (Fin (Theta.dim (2 + 1)))),
        (∑ j : ↥J, Theta.weight 2 (↑i) (↑j) * y j) ^ 2
      = ∑ i : Fin (n + 2), (g i)^2 := by
    rw [Finset.univ_eq_attach]
    have hsa : (∑ i ∈ (Finset.univ : Finset (Fin (Theta.dim (2 + 1)))).attach,
          (∑ j : ↥J, Theta.weight 2 (↑i) (↑j) * y j) ^ 2)
        = ∑ i ∈ (Finset.univ : Finset (Fin (Theta.dim (2 + 1)))),
            (∑ j : ↥J, Theta.weight 2 i (↑j) * y j) ^ 2 :=
      Finset.sum_attach (Finset.univ : Finset (Fin (Theta.dim (2 + 1))))
        (fun z => (∑ j : ↥J, Theta.weight 2 z (↑j) * y j) ^ 2)
    rw [hsa]
    exact (Equiv.sum_comp (finCongr hd3) (fun z : Fin (Theta.dim (2 + 1)) =>
        (∑ j : ↥J, Theta.weight 2 z (↑j) * y j) ^ 2)).symm
  have hsplit : ∑ i : Fin (n + 2), (g i)^2
      = (g 0)^2 + (g ((0 : Fin (n + 1)).succ))^2 + ∑ k : Fin n, (g (k.succ.succ))^2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    ring
  have huc : ∑ c : Fin (n + 4), (u c)^2
      = (u ⟨0, by omega⟩)^2 + (u ⟨1, by omega⟩)^2 + (u ⟨2, by omega⟩)^2
        + (u ⟨3, by omega⟩)^2 + ∑ k : Fin n, (u ⟨k.val + 4, by omega⟩)^2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have e0 : (0 : Fin (n + 4)) = (⟨0, by omega⟩ : Fin (n + 4)) := Fin.ext rfl
    have e1 : (Fin.succ (0 : Fin (n + 3)) : Fin (n + 4)) = (⟨1, by omega⟩ : Fin (n + 4)) :=
      Fin.ext rfl
    have e2 : (Fin.succ (Fin.succ (0 : Fin (n + 2))) : Fin (n + 4)) =
        (⟨2, by omega⟩ : Fin (n + 4)) := Fin.ext rfl
    have e3 : (Fin.succ (Fin.succ (Fin.succ (0 : Fin (n + 1)))) : Fin (n + 4)) =
        (⟨3, by omega⟩ : Fin (n + 4)) := Fin.ext rfl
    have esum : (∑ x : Fin n, (u (Fin.succ (Fin.succ (Fin.succ (Fin.succ x)))))^2)
        = ∑ k : Fin n, (u ⟨k.val + 4, by omega⟩)^2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [show (Fin.succ (Fin.succ (Fin.succ (Fin.succ x))) : Fin (n + 4)) =
        (⟨x.val + 4, by omega⟩ : Fin (n + 4)) from Fin.ext rfl]
    rw [e0, e1, e2, e3, esum]
    ring
  have hbound : (g 0)^2 + (g ((0 : Fin (n + 1)).succ))^2 + ∑ k : Fin n, (g (k.succ.succ))^2
      ≤ (u ⟨0, by omega⟩^2 + u ⟨1, by omega⟩^2 + u ⟨2, by omega⟩^2)
        + (u ⟨3, by omega⟩)^2 + ∑ k : Fin n, (u ⟨k.val + 4, by omega⟩)^2 := by
    have h0 : (g 0)^2 ≤ u ⟨0, by omega⟩^2 + u ⟨1, by omega⟩^2 + u ⟨2, by omega⟩^2 := by
      have hfac : g 0 = s * (u ⟨0, by omega⟩ + u ⟨1, by omega⟩ + u ⟨2, by omega⟩) := by
        rw [row0]; ring
      rw [hfac]
      exact key
    have h1 : (g ((0 : Fin (n + 1)).succ))^2 = (u ⟨3, by omega⟩)^2 := by rw [row1]
    exact add_le_add (add_le_add h0 (le_of_eq h1))
      (Finset.sum_le_sum (fun k _ => le_of_eq (by rw [rowk k])))
  calc ∑ i : ↥(Finset.univ : Finset (Fin (Theta.dim (2 + 1)))),
        (∑ j : ↥J, Theta.weight 2 (↑i) (↑j) * y j) ^ 2
      = ∑ i : Fin (n + 2), (g i)^2 := houter
    _ = (g 0)^2 + (g ((0 : Fin (n + 1)).succ))^2 + ∑ k : Fin n, (g (k.succ.succ))^2 := hsplit
    _ ≤ (u ⟨0, by omega⟩^2 + u ⟨1, by omega⟩^2 + u ⟨2, by omega⟩^2)
          + (u ⟨3, by omega⟩)^2 + ∑ k : Fin n, (u ⟨k.val + 4, by omega⟩)^2 := hbound
    _ = ∑ c : Fin (n + 4), (u c)^2 := huc.symm
    _ = ∑ j : ↥J, (y j)^2 := hu_sum
  /- @proof-region region.target-node.session.321c8b958439f56e end -/

end
end Statlib.Imported

