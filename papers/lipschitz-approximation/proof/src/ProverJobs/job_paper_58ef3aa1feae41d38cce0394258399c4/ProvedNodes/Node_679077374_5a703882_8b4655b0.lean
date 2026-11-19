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
theorem statopia_math_node_679077374_5a703882 : ∀ (n : ℕ) (c t h : ℝ) (M beta : Fin n → ℝ)
    (hc : 0 ≤ c) (hh : 0 < h) (hM : ∀ k : Fin n, 0 ≤ M k)
    (hnd : ¬ (c = 0 ∧ ∀ k : Fin n, M k = 0))
    (Theta : SSNN) (s Ms K : ℝ)
    (hs : s = Real.sqrt (1 / 2))
    (hMs : Ms = Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2))
    (hdepth : Theta.depth = 2)
    (hd0 : n + 2 = Theta.dim 0)
    (hd1 : 2 * n + 4 = Theta.dim 1)
    (hd2 : n + 4 = Theta.dim 2)
    (hW0 : ∀ (i : Fin (2 * n + 4)) (q : Fin (n + 2)),
      Theta.weight 0 (Fin.cast hd1 i) (Fin.cast hd0 q) =
        if q = (if hh1 : i.val < n + 2 then (⟨i.val, hh1⟩ : Fin (n + 2))
                else if hh2 : i.val < n + 4 then (⟨1, by omega⟩ : Fin (n + 2))
                else (⟨i.val - (n + 2), by have hi := i.isLt; omega⟩ : Fin (n + 2)))
        then (if i.val < n + 2 then (1 : ℝ)
              else if i.val = n + 2 then Ms
              else if i.val = n + 3 then -Ms else -Ms)
        else 0)
    (hb0 : ∀ (i : Fin (2 * n + 4)),
      Theta.bias 0 (Fin.cast hd1 i) =
        if hh1 : i.val < n + 2 then (0 : ℝ)
        else if hh2 : i.val = n + 2 then -(Ms * t)
        else if hh3 : i.val = n + 3 then Ms * t
        else Ms * beta (⟨i.val - (n + 4), by have hi := i.isLt; omega⟩ : Fin n))
    (hW1 : ∀ (i : Fin (n + 4)) (q : Fin (2 * n + 4)),
      Theta.weight 1 (Fin.cast hd2 i) (Fin.cast hd1 q) =
        if i.val = 0 then
          ((if q.val = 0 then s else 0)
            - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if i.val = 1 then
          ((if q.val = 0 then s else 0)
            + (if q.val = n + 2 then s * c / Ms else 0)
            + (if q.val = n + 3 then s * c / Ms else 0)
            + (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if i.val = 2 then
          (-(if q.val = 0 then s else 0)
            - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if i.val = 3 then (if q.val = 1 then (1 : ℝ) else 0)
        else (if q.val = 2 + (i.val - 4) then (1 : ℝ) else 0))
    (hb1 : ∀ (i : Fin (n + 4)),
      Theta.bias 1 (Fin.cast hd2 i) =
        if i.val = 0 then s * (c * (h / 2) + K)
        else if i.val = 1 then -(s * (c * (h / 2)))
        else if i.val = 2 then s * (c * (h / 2))
        else 0),
    SSNN.ssnpFactor Theta 1 ≤ 1 := by
  /- @proof-region region.target-node.session.2017d824ea3f81d0 begin -/
  intro n c t h M beta hc hh hM hnd Theta s Ms K hs hMs hdepth hd0 hd1 hd2 hW0 hb0 hW1 hb1
  have hs2 : s ^ 2 = 1 / 2 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  have hSnn : 0 ≤ ∑ k : Fin n, (M k) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg (M k))
  have hrad : 0 < c ^ 2 + ∑ k : Fin n, (M k) ^ 2 := by
    rcases lt_or_eq_of_le (show (0:ℝ) ≤ c ^ 2 + ∑ k : Fin n, (M k) ^ 2 by nlinarith [sq_nonneg c]) with hg | hg
    · exact hg
    · exfalso
      apply hnd
      have hS0 : ∑ k : Fin n, (M k) ^ 2 = 0 := by nlinarith
      refine ⟨?_, fun k => ?_⟩
      · have hc0 : c ^ 2 = 0 := by nlinarith
        exact sq_eq_zero_iff.mp hc0
      · have hle : (M k) ^ 2 ≤ ∑ j : Fin n, (M j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (M j)) (Finset.mem_univ k)
        have hk0 : (M k) ^ 2 = 0 := by nlinarith
        exact sq_eq_zero_iff.mp hk0
  have hMs2 : Ms ^ 2 = c ^ 2 + ∑ k : Fin n, (M k) ^ 2 := by
    rw [hMs]; exact Real.sq_sqrt hrad.le
  have hMs_pos : 0 < Ms := by rw [hMs]; exact Real.sqrt_pos.mpr hrad
  have hMs_ne : Ms ≠ 0 := ne_of_gt hMs_pos
  have mem_adm2 : ∀ I : Finset (Fin (Theta.dim 2)), I ∈ admSet Theta 2 →
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → rowPair Theta 1 i ≠ -(rowPair Theta 1 j) := by
    intro I hI
    simpa [admSet, hdepth] using hI
  have mem_adm1 : ∀ J : Finset (Fin (Theta.dim 1)), J ∈ admSet Theta 1 →
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → rowPair Theta 0 i ≠ -(rowPair Theta 0 j) := by
    intro J hJ
    simpa [admSet, hdepth] using hJ
  have hsq_abs : ∀ z : ℝ, ‖z‖ ^ 2 = z ^ 2 := by
    intro z; rw [Real.norm_eq_abs]; exact sq_abs z
  have hrow : ∀ (p : Fin (Theta.dim 2)) (q : Fin (Theta.dim 1)),
      Theta.weight 1 p q =
        (if p.val = 0 then
          ((if q.val = 0 then (s : ℝ) else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if p.val = 1 then
          ((if q.val = 0 then (s : ℝ) else 0) + (if q.val = n + 2 then s * c / Ms else 0)
            + (if q.val = n + 3 then s * c / Ms else 0)
            + (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if p.val = 2 then
          (-(if q.val = 0 then (s : ℝ) else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if p.val = 3 then (if q.val = 1 then (1:ℝ) else 0)
        else (if q.val = 2 + (p.val - 4) then (1:ℝ) else 0)) := by
    intro p q
    have hp : Fin.cast hd2 (Fin.cast hd2.symm p) = p := Fin.ext rfl
    have hq : Fin.cast hd1 (Fin.cast hd1.symm q) = q := Fin.ext rfl
    have h := hW1 (Fin.cast hd2.symm p) (Fin.cast hd1.symm q)
    rw [hp, hq] at h
    simpa using h

  have hmain : ∀ (I : Finset (Fin (Theta.dim 2))) (J : Finset (Fin (Theta.dim 1))),
      I ∈ admSet Theta 2 → J ∈ admSet Theta 1 → ∀ y : ↥J → ℝ,
      ∑ i : ↥I, (∑ j : ↥J, Theta.weight 1 (↑i) (↑j) * y j) ^ 2 ≤ ∑ j : ↥J, (y j) ^ 2 := by
    intro I J hI hJ y
    classical
    set Z : ℕ → ℝ := fun m => ∑ j : ↥J, if (j : Fin (Theta.dim 1)).val = m then y j else 0 with hZ
    have hZ' : ∀ m, Z m = ∑ j : ↥J, if (j : Fin (Theta.dim 1)).val = m then y j else 0 := fun m => rfl
    have hmul_ite : ∀ (m : ℕ) (a : ℝ),
        ∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = m then a else 0) * y j = a * Z m := by
      intro m a
      rw [hZ']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : (j : Fin (Theta.dim 1)).val = m
      · simp [h]
      · simp [h]
    have hrow4 : ∀ (g : Fin n → ℝ),
        ∑ j : ↥J, (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then g k else 0)) * y j
          = ∑ k : Fin n, g k * Z (n + 4 + k.val) := by
      intro g
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ => hmul_ite (n + 4 + k.val) (g k))
    have hcomboSub : ∀ (r0 r2 r3 : ℝ) (rc : Fin n → ℝ),
        ∑ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then r0 else 0)
            - (if (j : Fin (Theta.dim 1)).val = n + 2 then r2 else 0)
            - (if (j : Fin (Theta.dim 1)).val = n + 3 then r3 else 0)
            - (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then rc k else 0))) * y j)
          = r0 * Z 0 - r2 * Z (n + 2) - r3 * Z (n + 3) - ∑ k : Fin n, rc k * Z (n + 4 + k.val) := by
      intro r0 r2 r3 rc
      have step : ∀ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then r0 else 0)
            - (if (j : Fin (Theta.dim 1)).val = n + 2 then r2 else 0)
            - (if (j : Fin (Theta.dim 1)).val = n + 3 then r3 else 0)
            - (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then rc k else 0))) * y j)
          = ((if (j : Fin (Theta.dim 1)).val = 0 then r0 else 0) * y j)
            - ((if (j : Fin (Theta.dim 1)).val = n + 2 then r2 else 0) * y j)
            - ((if (j : Fin (Theta.dim 1)).val = n + 3 then r3 else 0) * y j)
            - ((∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then rc k else 0)) * y j) := by
        intro j; ring
      simp only [step]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        hmul_ite 0 r0, hmul_ite (n + 2) r2, hmul_ite (n + 3) r3, hrow4 rc]
    have hcomboAdd : ∀ (r0 r2 r3 : ℝ) (rc : Fin n → ℝ),
        ∑ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then r0 else 0)
            + (if (j : Fin (Theta.dim 1)).val = n + 2 then r2 else 0)
            + (if (j : Fin (Theta.dim 1)).val = n + 3 then r3 else 0)
            + (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then rc k else 0))) * y j)
          = r0 * Z 0 + r2 * Z (n + 2) + r3 * Z (n + 3) + ∑ k : Fin n, rc k * Z (n + 4 + k.val) := by
      intro r0 r2 r3 rc
      have step : ∀ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then r0 else 0)
            + (if (j : Fin (Theta.dim 1)).val = n + 2 then r2 else 0)
            + (if (j : Fin (Theta.dim 1)).val = n + 3 then r3 else 0)
            + (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then rc k else 0))) * y j)
          = ((if (j : Fin (Theta.dim 1)).val = 0 then r0 else 0) * y j)
            + ((if (j : Fin (Theta.dim 1)).val = n + 2 then r2 else 0) * y j)
            + ((if (j : Fin (Theta.dim 1)).val = n + 3 then r3 else 0) * y j)
            + ((∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then rc k else 0)) * y j) := by
        intro j; ring
      simp only [step]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hmul_ite 0 r0, hmul_ite (n + 2) r2, hmul_ite (n + 3) r3, hrow4 rc]
    have hZsq : ∀ m : ℕ, (Z m) ^ 2 = ∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = m then (y j) ^ 2 else 0) := by
      intro m
      have hatmost : ∀ i i' : ↥J, (if (i : Fin (Theta.dim 1)).val = m then y i else 0) ≠ 0 →
          (if (i' : Fin (Theta.dim 1)).val = m then y i' else 0) ≠ 0 → i = i' := by
        intro i i' hi hi'
        have h1 : (i : Fin (Theta.dim 1)).val = m := by
          by_contra h; exact hi (if_neg h)
        have h2 : (i' : Fin (Theta.dim 1)).val = m := by
          by_contra h; exact hi' (if_neg h)
        exact Subtype.ext (Fin.ext (h1.trans h2.symm))
      rw [hZ']
      by_cases hex : ∃ i : ↥J, (if (i : Fin (Theta.dim 1)).val = m then y i else 0) ≠ 0
      · obtain ⟨i₀, hi₀⟩ := hex
        have hi₀' : (i₀ : Fin (Theta.dim 1)).val = m := by
          by_contra h; exact hi₀ (if_neg h)
        have h1 : (∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = m then y j else 0))
            = (if (i₀ : Fin (Theta.dim 1)).val = m then y i₀ else 0) := by
          refine Finset.sum_eq_single i₀ ?_ ?_
          · intro b _ hb
            by_contra hne
            exact hb (hatmost b i₀ hne hi₀)
          · intro h; exact absurd (Finset.mem_univ i₀) h
        have h2 : (∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = m then (y j) ^ 2 else 0))
            = (if (i₀ : Fin (Theta.dim 1)).val = m then (y i₀) ^ 2 else 0) := by
          refine Finset.sum_eq_single i₀ ?_ ?_
          · intro b _ hb
            have hbj : (if (b : Fin (Theta.dim 1)).val = m then y b else 0) = 0 := by
              by_contra hne; exact hb (hatmost b i₀ hne hi₀)
            by_cases hbm : (b : Fin (Theta.dim 1)).val = m
            · have hyb : y b = 0 := by rw [if_pos hbm] at hbj; exact hbj
              rw [if_pos hbm, hyb]; ring
            · rw [if_neg hbm]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        rw [h1, h2, hi₀']; simp
      · push_neg at hex
        have h1 : (∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = m then y j else 0)) = 0 :=
          Finset.sum_eq_zero (fun j _ => hex j)
        have h2 : (∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = m then (y j) ^ 2 else 0)) = 0 := by
          refine Finset.sum_eq_zero (fun j _ => ?_)
          by_cases hjm : (j : Fin (Theta.dim 1)).val = m
          · have hyj : y j = 0 := by have := hex j; rw [if_pos hjm] at this; exact this
            rw [if_pos hjm, hyj]; ring
          · rw [if_neg hjm]
        rw [h1, h2]; ring
    have HZ : ∀ S : Finset ℕ, (∑ m ∈ S, (Z m) ^ 2) ≤ ∑ j : ↥J, (y j) ^ 2 := by
      intro S
      simp only [hZsq]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases hmem : (j : Fin (Theta.dim 1)).val ∈ S
      · have hsingle : (∑ m ∈ S, (if (j : Fin (Theta.dim 1)).val = m then (y j) ^ 2 else 0))
            = (y j) ^ 2 := by
          have e1 : (∑ m ∈ S, (if (j : Fin (Theta.dim 1)).val = m then (y j) ^ 2 else 0))
              = ∑ m ∈ S, (if m = (j : Fin (Theta.dim 1)).val then (y j) ^ 2 else 0) :=
            Finset.sum_congr rfl (fun m _ => by
              by_cases h : (j : Fin (Theta.dim 1)).val = m
              · rw [if_pos h, if_pos h.symm]
              · rw [if_neg h, if_neg (fun hh => h hh.symm)])
          rw [e1, Finset.sum_ite_eq', if_pos hmem]
        rw [hsingle]
      · have hzero : (∑ m ∈ S, (if (j : Fin (Theta.dim 1)).val = m then (y j) ^ 2 else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          have hne : ¬ ((j : Fin (Theta.dim 1)).val = m) := by
            intro hcon
            apply hmem
            rw [hcon]
            exact hm
          rw [if_neg hne]
        rw [hzero]; exact sq_nonneg _
    set Cn : ℝ := c * Z (n + 2) + c * Z (n + 3) + ∑ k : Fin n, M k * Z (n + 4 + k.val) with hCn
    have hsum_scale : (∑ k : Fin n, (s * M k / Ms) * Z (n + 4 + k.val))
        = (s / Ms) * (∑ k : Fin n, M k * Z (n + 4 + k.val)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hr0 : ∀ p : Fin (Theta.dim 2), p.val = 0 →
        ∑ j : ↥J, Theta.weight 1 p ↑j * y j = s * Z 0 - (s / Ms) * Cn := by
      intro p hp
      have hstep : (∑ j : ↥J, Theta.weight 1 p ↑j * y j)
          = ∑ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then (s:ℝ) else 0)
              - (if (j : Fin (Theta.dim 1)).val = n + 2 then s * c / Ms else 0)
              - (if (j : Fin (Theta.dim 1)).val = n + 3 then s * c / Ms else 0)
              - (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then s * M k / Ms else 0))) * y j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hrow p ↑j]
        simp [hp]
      rw [hstep, hcomboSub s (s * c / Ms) (s * c / Ms) (fun k => s * M k / Ms), hsum_scale, hCn]
      ring
    have hr1 : ∀ p : Fin (Theta.dim 2), p.val = 1 →
        ∑ j : ↥J, Theta.weight 1 p ↑j * y j = s * Z 0 + (s / Ms) * Cn := by
      intro p hp
      have hstep : (∑ j : ↥J, Theta.weight 1 p ↑j * y j)
          = ∑ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then (s:ℝ) else 0)
              + (if (j : Fin (Theta.dim 1)).val = n + 2 then s * c / Ms else 0)
              + (if (j : Fin (Theta.dim 1)).val = n + 3 then s * c / Ms else 0)
              + (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then s * M k / Ms else 0))) * y j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hrow p ↑j]
        simp [hp]
      rw [hstep, hcomboAdd s (s * c / Ms) (s * c / Ms) (fun k => s * M k / Ms), hsum_scale, hCn]
      ring
    have hr2 : ∀ p : Fin (Theta.dim 2), p.val = 2 →
        ∑ j : ↥J, Theta.weight 1 p ↑j * y j = -(s * Z 0) - (s / Ms) * Cn := by
      intro p hp
      have hstep : (∑ j : ↥J, Theta.weight 1 p ↑j * y j)
          = ∑ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then (-s:ℝ) else 0)
              - (if (j : Fin (Theta.dim 1)).val = n + 2 then s * c / Ms else 0)
              - (if (j : Fin (Theta.dim 1)).val = n + 3 then s * c / Ms else 0)
              - (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then s * M k / Ms else 0))) * y j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hrow p ↑j]
        simp only [hp]
        by_cases hc : (j : Fin (Theta.dim 1)).val = 0
        · simp [hc]
        · simp [hc]
      rw [hstep, hcomboSub (-s) (s * c / Ms) (s * c / Ms) (fun k => s * M k / Ms), hsum_scale, hCn]
      ring
    have hr3 : ∀ p : Fin (Theta.dim 2), p.val = 3 →
        ∑ j : ↥J, Theta.weight 1 p ↑j * y j = Z 1 := by
      intro p hp
      have hstep : (∑ j : ↥J, Theta.weight 1 p ↑j * y j)
          = ∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = 1 then (1:ℝ) else 0) * y j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hrow p ↑j]
        simp [hp]
      rw [hstep, hmul_ite 1 1]
      ring
    have hr4 : ∀ p : Fin (Theta.dim 2), 4 ≤ p.val →
        ∑ j : ↥J, Theta.weight 1 p ↑j * y j = Z (2 + (p.val - 4)) := by
      intro p hp
      have hstep : (∑ j : ↥J, Theta.weight 1 p ↑j * y j)
          = ∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = 2 + (p.val - 4) then (1:ℝ) else 0) * y j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hrow p ↑j]
        simp [show ¬ (p.val = 0) by omega, show ¬ (p.val = 1) by omega,
          show ¬ (p.val = 2) by omega, show ¬ (p.val = 3) by omega]
      rw [hstep, hmul_ite (2 + (p.val - 4)) 1]
      ring
    let i2 : Fin (2 * n + 4) := ⟨n + 2, by omega⟩
    let i3 : Fin (2 * n + 4) := ⟨n + 3, by omega⟩
    have hi2 : i2.val = n + 2 := rfl
    have hi3 : i3.val = n + 3 := rfl
    let c1 : Fin (n + 2) := ⟨1, by omega⟩
    have hw2' : ∀ q : Fin (n + 2),
        Theta.weight 0 (Fin.cast hd1 i2) (Fin.cast hd0 q) = (if q = c1 then Ms else 0) := by
      intro q
      rw [hW0 i2 q]
      rw [dif_neg (by omega : ¬ (i2.val < n + 2))]
      rw [dif_pos (by omega : i2.val < n + 4)]
      rw [if_neg (by omega : ¬ (i2.val < n + 2))]
      rw [if_pos (by omega : i2.val = n + 2)]
    have hw3' : ∀ q : Fin (n + 2),
        Theta.weight 0 (Fin.cast hd1 i3) (Fin.cast hd0 q) = (if q = c1 then -Ms else 0) := by
      intro q
      rw [hW0 i3 q]
      rw [dif_neg (by omega : ¬ (i3.val < n + 2))]
      rw [dif_pos (by omega : i3.val < n + 4)]
      rw [if_neg (by omega : ¬ (i3.val < n + 2))]
      rw [if_neg (by omega : ¬ (i3.val = n + 2))]
      rw [if_pos (by omega : i3.val = n + 3)]
    have hb2 : Theta.bias 0 (Fin.cast hd1 i2) = -(Ms * t) := by
      rw [hb0 i2]
      rw [dif_neg (by omega : ¬ (i2.val < n + 2))]
      rw [dif_pos (by omega : i2.val = n + 2)]
    have hb3 : Theta.bias 0 (Fin.cast hd1 i3) = Ms * t := by
      rw [hb0 i3]
      rw [dif_neg (by omega : ¬ (i3.val < n + 2))]
      rw [dif_neg (by omega : ¬ (i3.val = n + 2))]
      rw [dif_pos (by omega : i3.val = n + 3)]
    have hpair : rowPair Theta 0 (Fin.cast hd1 i2) = -(rowPair Theta 0 (Fin.cast hd1 i3)) := by
      refine Prod.ext ?_ ?_
      · show (fun q => Theta.weight 0 (Fin.cast hd1 i2) q) = -(fun q => Theta.weight 0 (Fin.cast hd1 i3) q)
        funext q
        show Theta.weight 0 (Fin.cast hd1 i2) q = -(Theta.weight 0 (Fin.cast hd1 i3) q)
        have hq : Fin.cast hd0 (Fin.cast hd0.symm q) = q := Fin.ext rfl
        rw [← hq, hw2' (Fin.cast hd0.symm q), hw3' (Fin.cast hd0.symm q)]
        by_cases hc : (Fin.cast hd0.symm q) = c1
        · simp [hc]
        · simp [hc]
      · show Theta.bias 0 (Fin.cast hd1 i2) = -(Theta.bias 0 (Fin.cast hd1 i3))
        rw [hb2, hb3]
    have hexcl : ¬ (Fin.cast hd1 i2 ∈ J ∧ Fin.cast hd1 i3 ∈ J) := by
      rintro ⟨hm2, hm3⟩
      refine mem_adm1 J hJ (Fin.cast hd1 i2) hm2 (Fin.cast hd1 i3) hm3 ?_ hpair
      intro h
      have hii : i2 = i3 := (Fin.cast_inj hd1).mp h
      have hv : i2.val = i3.val := by rw [hii]
      rw [hi2, hi3] at hv
      omega
    have hZzero : ∀ m : ℕ, (∀ j : ↥J, (j : Fin (Theta.dim 1)).val ≠ m) → Z m = 0 := by
      intro m hm
      rw [hZ']
      exact Finset.sum_eq_zero (fun j _ => if_neg (hm j))
    have hprod : Z (n + 2) * Z (n + 3) = 0 := by
      by_cases h2 : Fin.cast hd1 i2 ∈ J
      · have h3 : Fin.cast hd1 i3 ∉ J := fun h => hexcl ⟨h2, h⟩
        have hz3 : Z (n + 3) = 0 := hZzero (n + 3) (fun j hj => by
          have e : (j : Fin (Theta.dim 1)) = Fin.cast hd1 i3 := Fin.ext (by rw [hj]; rfl)
          exact h3 (by rw [← e]; exact j.2))
        rw [hz3, mul_zero]
      · have hz2 : Z (n + 2) = 0 := hZzero (n + 2) (fun j hj => by
          have e : (j : Fin (Theta.dim 1)) = Fin.cast hd1 i2 := Fin.ext (by rw [hj]; rfl)
          exact h2 (by rw [← e]; exact j.2))
        rw [hz2, zero_mul]
    have hsqadd : ∀ a b : ℝ, a * b = 0 → (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
      intro a b hab
      have h : (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
      rw [h, hab]; ring
    have hcs2 : ∀ (al wv sv tv uv : ℝ), 0 ≤ tv → sv ^ 2 ≤ tv * uv → 0 ≤ uv →
        (al * wv + sv) ^ 2 ≤ (al ^ 2 + tv) * (wv ^ 2 + uv) := by
      intro al wv sv tv uv htv hsv huv
      have e : tv * (al ^ 2 * uv + tv * wv ^ 2 - 2 * al * wv * sv)
          = (al * sv - tv * wv) ^ 2 + al ^ 2 * (tv * uv - sv ^ 2) := by ring
      have e2 : (al ^ 2 + tv) * (wv ^ 2 + uv) - (al * wv + sv) ^ 2
          = (al ^ 2 * uv + tv * wv ^ 2 - 2 * al * wv * sv) + (tv * uv - sv ^ 2) := by ring
      have hX : 0 ≤ al ^ 2 * uv + tv * wv ^ 2 - 2 * al * wv * sv := by
        rcases lt_or_eq_of_le htv with htp | ht0
        · have h2 : 0 ≤ al ^ 2 * (tv * uv - sv ^ 2) := by
            apply mul_nonneg (sq_nonneg al); linarith [hsv]
          have h3 : 0 ≤ tv * (al ^ 2 * uv + tv * wv ^ 2 - 2 * al * wv * sv) := by
            rw [e]
            have h1 : 0 ≤ (al * sv - tv * wv) ^ 2 := sq_nonneg _
            linarith [h1, h2]
          by_contra hneg
          push_neg at hneg
          have h4 := mul_neg_of_pos_of_neg htp hneg
          linarith [h3, h4]
        · have ht0' : tv = 0 := ht0.symm
          have hsv0 : sv ^ 2 ≤ 0 := by rw [ht0'] at hsv; linarith [hsv]
          have hsvz : sv = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg sv])
          rw [ht0', hsvz]
          have h5 : 0 ≤ al ^ 2 * uv := mul_nonneg (sq_nonneg al) huv
          linarith [h5]
      linarith [hX, hsv, e2]
    set KK : ℝ := (Z (n + 2)) ^ 2 + (Z (n + 3)) ^ 2 + ∑ k : Fin n, (Z (n + 4 + k.val)) ^ 2 with hKK
    have hCsq : Cn ^ 2 ≤ Ms ^ 2 * KK := by
      have hTU0 : (∑ k : Fin n, M k * Z (n + 4 + k.val)) ^ 2
          ≤ (∑ k : Fin n, (M k) ^ 2) * (∑ k : Fin n, (Z (n + 4 + k.val)) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have hTn0 : 0 ≤ ∑ k : Fin n, (M k) ^ 2 :=
        Finset.sum_nonneg (fun k _ => sq_nonneg (M k))
      have hUn0 : 0 ≤ ∑ k : Fin n, (Z (n + 4 + k.val)) ^ 2 :=
        Finset.sum_nonneg (fun k _ => sq_nonneg (Z (n + 4 + k.val)))
      have hWsq : (Z (n + 2)) ^ 2 + (Z (n + 3)) ^ 2 = (Z (n + 2) + Z (n + 3)) ^ 2 :=
        (hsqadd (Z (n + 2)) (Z (n + 3)) hprod).symm
      have hCnEq : Cn = c * (Z (n + 2) + Z (n + 3)) + ∑ k : Fin n, M k * Z (n + 4 + k.val) := by
        rw [hCn]; ring
      rw [hCnEq, hKK, hMs2, hWsq]
      exact hcs2 c (Z (n + 2) + Z (n + 3)) (∑ k : Fin n, M k * Z (n + 4 + k.val))
        (∑ k : Fin n, (M k) ^ 2) (∑ k : Fin n, (Z (n + 4 + k.val)) ^ 2) hTn0 hTU0 hUn0
    let p0 : Fin (Theta.dim 2) := ⟨0, by omega⟩
    let p1 : Fin (Theta.dim 2) := ⟨1, by omega⟩
    have hp0 : p0.val = 0 := rfl
    have hp1 : p1.val = 1 := rfl
    have e0 : (∑ j : ↥J, Theta.weight 1 p0 ↑j * y j) = s * Z 0 - (s / Ms) * Cn := hr0 p0 hp0
    have e1 : (∑ j : ↥J, Theta.weight 1 p1 ↑j * y j) = s * Z 0 + (s / Ms) * Cn := hr1 p1 hp1
    have h2s : 2 * s ^ 2 = 1 := by rw [hs2]; norm_num
    have hL1 : ∀ a b : ℝ, (a - b) ^ 2 + (a + b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by
      intro a b; ring
    have hL2 : ∀ z : ℝ, 2 * (s * z) ^ 2 = z ^ 2 := by
      intro z
      have e : 2 * (s * z) ^ 2 = (2 * s ^ 2) * z ^ 2 := by ring
      rw [e, h2s, one_mul]
    have hL3 : ∀ (b c : ℝ), c ≠ 0 → 2 * ((s / c) * b) ^ 2 = 2 * s ^ 2 * (b ^ 2 / c ^ 2) := by
      intro b c hc
      field_simp
    have hMs2pos : (0 : ℝ) < Ms ^ 2 := pow_pos hMs_pos 2
    have hdiv : Cn ^ 2 / Ms ^ 2 ≤ KK := by
      rw [div_le_iff₀ hMs2pos, mul_comm]
      exact hCsq
    have hcore : (∑ j : ↥J, Theta.weight 1 p0 ↑j * y j) ^ 2
        + (∑ j : ↥J, Theta.weight 1 p1 ↑j * y j) ^ 2 ≤ Z 0 ^ 2 + KK := by
      rw [e0, e1, hL1 (s * Z 0) ((s / Ms) * Cn)]
      rw [hL2 (Z 0), hL3 Cn Ms hMs_ne]
      rw [show (2:ℝ) * s ^ 2 * (Cn ^ 2 / Ms ^ 2) = Cn ^ 2 / Ms ^ 2 by rw [h2s, one_mul]]
      linarith [hdiv]
    have hatmost : ∀ (ι : Type) [Fintype ι] (g : ι → ℕ) (c : ℝ), 0 ≤ c →
        (∀ a b : ι, g a = g b → a = b) → ∀ m : ℕ, (∑ i : ι, (if g i = m then c else 0)) ≤ c := by
      intro ι _ g c hc hinj m
      by_cases hex : ∃ i : ι, g i = m
      · obtain ⟨i₀, hi₀⟩ := hex
        have es : (∑ i : ι, (if g i = m then c else 0)) = (if g i₀ = m then c else 0) := by
          refine Finset.sum_eq_single i₀ ?_ ?_
          · intro b _ hb
            exact if_neg (fun h => hb (hinj b i₀ (h.trans hi₀.symm)))
          · intro h; exact absurd (Finset.mem_univ i₀) h
        rw [es, if_pos hi₀]
      · push_neg at hex
        have es : (∑ i : ι, (if g i = m then c else 0)) = 0 :=
          Finset.sum_eq_zero (fun i _ => if_neg (hex i))
        rw [es]; exact hc
    let s1 : Fin (n + 4) := ⟨1, by omega⟩
    let s2 : Fin (n + 4) := ⟨2, by omega⟩
    have hpair1 : rowPair Theta 1 (Fin.cast hd2 s1) = -(rowPair Theta 1 (Fin.cast hd2 s2)) := by
      refine Prod.ext ?_ ?_
      · show (fun q => Theta.weight 1 (Fin.cast hd2 s1) q)
          = -(fun q => Theta.weight 1 (Fin.cast hd2 s2) q)
        funext q
        show Theta.weight 1 (Fin.cast hd2 s1) q = -(Theta.weight 1 (Fin.cast hd2 s2) q)
        rw [hrow (Fin.cast hd2 s1) q, hrow (Fin.cast hd2 s2) q]
        rw [show (Fin.cast hd2 s1).val = 1 from rfl, show (Fin.cast hd2 s2).val = 2 from rfl]
        simp <;> ring
      · show Theta.bias 1 (Fin.cast hd2 s1) = -(Theta.bias 1 (Fin.cast hd2 s2))
        rw [hb1 s1, hb1 s2]
        rw [show s1.val = 1 from rfl, show s2.val = 2 from rfl]
        simp
    have hexcl2 : ¬ (Fin.cast hd2 s1 ∈ I ∧ Fin.cast hd2 s2 ∈ I) := by
      rintro ⟨h1, h2⟩
      refine mem_adm2 I hI (Fin.cast hd2 s1) h1 (Fin.cast hd2 s2) h2 ?_ hpair1
      intro h
      have hss : s1 = s2 := (Fin.cast_inj hd2).mp h
      have hv : s1.val = s2.val := by rw [hss]
      rw [show s1.val = 1 from rfl, show s2.val = 2 from rfl] at hv
      omega
    have hZK : Z 0 ^ 2 + KK
        = ∑ j : ↥J, ((if (j : Fin (Theta.dim 1)).val = 0 then (y j) ^ 2 else 0)
            + ((if (j : Fin (Theta.dim 1)).val = n + 2 then (y j) ^ 2 else 0)
            + ((if (j : Fin (Theta.dim 1)).val = n + 3 then (y j) ^ 2 else 0)
            + ∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then (y j) ^ 2 else 0)))) := by
      rw [hKK]
      simp only [hZsq]
      rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      rw [← Finset.sum_add_distrib]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    have hpt : ∀ i : ↥I, (∑ j : ↥J, Theta.weight 1 (↑i) (↑j) * y j) ^ 2 ≤
        (if (↑i : Fin (Theta.dim 2)).val = 0
            then (∑ j : ↥J, Theta.weight 1 p0 (↑j) * y j) ^ 2 else 0)
        + ((if (↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2
            then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0)
          + (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
            then (Z ((↑i : Fin (Theta.dim 2)).val - 2)) ^ 2 else 0)) := by
      intro i
      by_cases h4 : (↑i : Fin (Theta.dim 2)).val < 4
      · have hv : (↑i : Fin (Theta.dim 2)).val = 0 ∨ (↑i : Fin (Theta.dim 2)).val = 1
            ∨ (↑i : Fin (Theta.dim 2)).val = 2 ∨ (↑i : Fin (Theta.dim 2)).val = 3 := by omega
        rcases hv with h | h | h | h
        · have i1 : ¬ ((↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2) := by omega
          have i2 : ¬ (3 ≤ (↑i : Fin (Theta.dim 2)).val) := by omega
          rw [if_pos h, if_neg i1, if_neg i2, hr0 (↑i) h, e0]
          linarith
        · have i0 : ¬ ((↑i : Fin (Theta.dim 2)).val = 0) := by omega
          have i2 : ¬ (3 ≤ (↑i : Fin (Theta.dim 2)).val) := by omega
          rw [if_neg i0,
            if_pos (by omega : (↑i : Fin (Theta.dim 2)).val = 1
              ∨ (↑i : Fin (Theta.dim 2)).val = 2),
            if_neg i2, hr1 (↑i) h, e1]
          linarith
        · have i0 : ¬ ((↑i : Fin (Theta.dim 2)).val = 0) := by omega
          have i2 : ¬ (3 ≤ (↑i : Fin (Theta.dim 2)).val) := by omega
          rw [if_neg i0,
            if_pos (by omega : (↑i : Fin (Theta.dim 2)).val = 1
              ∨ (↑i : Fin (Theta.dim 2)).val = 2),
            if_neg i2, hr2 (↑i) h, e1]
          have hsq : (-(s * Z 0) - (s / Ms) * Cn) ^ 2 = (s * Z 0 + (s / Ms) * Cn) ^ 2 := by ring
          rw [hsq]
          linarith
        · have i0 : ¬ ((↑i : Fin (Theta.dim 2)).val = 0) := by omega
          have i12 : ¬ ((↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2) := by omega
          rw [if_neg i0, if_neg i12,
            if_pos (by omega : 3 ≤ (↑i : Fin (Theta.dim 2)).val), hr3 (↑i) h]
          rw [h, show (3:ℕ) - 2 = 1 from rfl]
          linarith
      · push_neg at h4
        have i0 : ¬ ((↑i : Fin (Theta.dim 2)).val = 0) := by omega
        have i12 : ¬ ((↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2) := by omega
        rw [if_neg i0, if_neg i12,
          if_pos (by omega : 3 ≤ (↑i : Fin (Theta.dim 2)).val), hr4 (↑i) h4]
        have hz : 2 + ((↑i : Fin (Theta.dim 2)).val - 4) = (↑i : Fin (Theta.dim 2)).val - 2 := by omega
        rw [hz]
        linarith
    have hinjI : ∀ a b : ↥I, (↑a : Fin (Theta.dim 2)).val = (↑b : Fin (Theta.dim 2)).val → a = b :=
      fun a b h => Subtype.ext (Fin.ext h)
    have hval1 : ∀ x : ↥I, (↑x : Fin (Theta.dim 2)).val = 1 →
        (↑x : Fin (Theta.dim 2)) = Fin.cast hd2 s1 :=
      fun x h => Fin.ext (by rw [h]; rfl)
    have hval2 : ∀ x : ↥I, (↑x : Fin (Theta.dim 2)).val = 2 →
        (↑x : Fin (Theta.dim 2)) = Fin.cast hd2 s2 :=
      fun x h => Fin.ext (by rw [h]; rfl)
    have hsumA : (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 0
        then (∑ j : ↥J, Theta.weight 1 p0 (↑j) * y j) ^ 2 else 0))
        ≤ (∑ j : ↥J, Theta.weight 1 p0 (↑j) * y j) ^ 2 :=
      hatmost ↥I (fun i => (↑i : Fin (Theta.dim 2)).val)
        ((∑ j : ↥J, Theta.weight 1 p0 (↑j) * y j) ^ 2) (sq_nonneg _) hinjI 0
    have hsumB : (∑ i : ↥I,
        (if ((↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2)
          then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0))
        ≤ (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 := by
      have hstep : (∑ i : ↥I,
          (if ((↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2)
            then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0))
          = (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 1
              then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0))
            + (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 2
              then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases ha : (↑i : Fin (Theta.dim 2)).val = 1
        · have hb : ¬ ((↑i : Fin (Theta.dim 2)).val = 2) := by omega
          rw [if_pos (Or.inl ha), if_pos ha, if_neg hb, add_zero]
        · by_cases hb : (↑i : Fin (Theta.dim 2)).val = 2
          · rw [if_pos (Or.inr hb), if_neg ha, if_pos hb, zero_add]
          · have hab : ¬ ((↑i : Fin (Theta.dim 2)).val = 1
                ∨ (↑i : Fin (Theta.dim 2)).val = 2) := by omega
            rw [if_neg hab, if_neg ha, if_neg hb, add_zero]
      have h1 : (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 1
          then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0))
          ≤ (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 :=
        hatmost ↥I (fun i => (↑i : Fin (Theta.dim 2)).val)
          ((∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2) (sq_nonneg _) hinjI 1
      have h2 : (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 2
          then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0))
          ≤ (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 :=
        hatmost ↥I (fun i => (↑i : Fin (Theta.dim 2)).val)
          ((∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2) (sq_nonneg _) hinjI 2
      rw [hstep]
      by_cases hA : Fin.cast hd2 s1 ∈ I
      · have hB : Fin.cast hd2 s2 ∉ I := fun h => hexcl2 ⟨hA, h⟩
        have hz : (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 2
            then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0)) = 0 := by
          refine Finset.sum_eq_zero (fun i _ => ?_)
          have hne : ¬ ((↑i : Fin (Theta.dim 2)).val = 2) := by
            intro hcon
            exact hB (by rw [← hval2 i hcon]; exact i.2)
          rw [if_neg hne]
        rw [hz, add_zero]; exact h1
      · have hz : (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 1
            then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0)) = 0 := by
          refine Finset.sum_eq_zero (fun i _ => ?_)
          have hne : ¬ ((↑i : Fin (Theta.dim 2)).val = 1) := by
            intro hcon
            exact hA (by rw [← hval1 i hcon]; exact i.2)
          rw [if_neg hne]
        rw [hz, zero_add]; exact h2
    have hzeroK : ∀ (m : ℕ) (cc : ℝ), (∀ k : Fin n, m ≠ n + 4 + k.val) →
        (∑ k : Fin n, (if m = n + 4 + k.val then cc else 0)) = 0 := by
      intro m cc hm
      exact Finset.sum_eq_zero (fun k _ => if_neg (hm k))
    have hindk : ∀ a b : Fin n, n + 4 + a.val = n + 4 + b.val → a = b :=
      fun a b h => Fin.ext (by omega)
    have hsumk : ∀ (m : ℕ) (cc : ℝ), 0 ≤ cc →
        (∑ k : Fin n, (if m = n + 4 + k.val then cc else 0)) ≤ cc := by
      intro m cc hc0
      have e : (∑ k : Fin n, (if m = n + 4 + k.val then cc else 0))
          = ∑ k : Fin n, (if n + 4 + k.val = m then cc else 0) :=
        Finset.sum_congr rfl (fun k _ => by
          by_cases h : m = n + 4 + k.val
          · rw [if_pos h, if_pos h.symm]
          · rw [if_neg h, if_neg (fun hh => h hh.symm)])
      rw [e]
      exact hatmost (Fin n) (fun k => n + 4 + k.val) cc hc0 hindk m
    have hzeroH : ∀ j : ↥J, (∀ i : ↥I, ¬ (3 ≤ (↑i : Fin (Theta.dim 2)).val
          ∧ (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2)) →
        (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
          then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
            then (y j) ^ 2 else 0) else 0)) = 0 := by
      intro j hj
      refine Finset.sum_eq_zero (fun i _ => ?_)
      by_cases h3 : 3 ≤ (↑i : Fin (Theta.dim 2)).val
      · rw [if_pos h3, if_neg (fun he => hj i ⟨h3, he⟩)]
      · rw [if_neg h3]
    have hhigh : ∀ j : ↥J, (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
          then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
            then (y j) ^ 2 else 0) else 0)) ≤ (y j) ^ 2 := by
      intro j
      have hc0 : (0:ℝ) ≤ (y j) ^ 2 := sq_nonneg _
      have hb : (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
            then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
              then (y j) ^ 2 else 0) else 0))
          ≤ ∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = (↑j : Fin (Theta.dim 1)).val + 2
              then (y j) ^ 2 else 0) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        by_cases h : (↑i : Fin (Theta.dim 2)).val = (↑j : Fin (Theta.dim 1)).val + 2
        · by_cases hvj : (↑j : Fin (Theta.dim 1)).val = 0
          · have h3 : ¬ (3 ≤ (↑i : Fin (Theta.dim 2)).val) := by omega
            rw [if_pos h, if_neg h3]
            exact hc0
          · have h3 : 3 ≤ (↑i : Fin (Theta.dim 2)).val := by omega
            have he : (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2 := by omega
            rw [if_pos h, if_pos h3, if_pos he]
        · rw [if_neg h]
          by_cases h3 : 3 ≤ (↑i : Fin (Theta.dim 2)).val
          · have hlt : ¬ ((↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2) := by
              intro hh
              exact h (by omega)
            rw [if_pos h3, if_neg hlt]
          · rw [if_neg h3]
      exact le_trans hb (hatmost ↥I (fun i => (↑i : Fin (Theta.dim 2)).val) ((y j) ^ 2)
        hc0 hinjI ((↑j : Fin (Theta.dim 1)).val + 2))
    have hShigh : (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
          then (Z ((↑i : Fin (Theta.dim 2)).val - 2)) ^ 2 else 0))
        = ∑ i : ↥I, ∑ j : ↥J, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
          then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
            then (y j) ^ 2 else 0) else 0) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h3 : 3 ≤ (↑i : Fin (Theta.dim 2)).val
      · rw [if_pos h3, hZsq ((↑i : Fin (Theta.dim 2)).val - 2)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [if_pos h3]
      · rw [if_neg h3]
        exact (Finset.sum_eq_zero (fun j _ => if_neg h3)).symm
    have hpj : ∀ j : ↥J,
        ((if (j : Fin (Theta.dim 1)).val = 0 then (y j) ^ 2 else 0)
            + ((if (j : Fin (Theta.dim 1)).val = n + 2 then (y j) ^ 2 else 0)
            + ((if (j : Fin (Theta.dim 1)).val = n + 3 then (y j) ^ 2 else 0)
            + ∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then (y j) ^ 2 else 0))))
          + (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
            then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
              then (y j) ^ 2 else 0) else 0))
        ≤ (y j) ^ 2 := by
      intro j
      by_cases hA0 : (j : Fin (Theta.dim 1)).val = 0
      · have hA2 : ¬ ((j : Fin (Theta.dim 1)).val = n + 2) := by omega
        have hA3 : ¬ ((j : Fin (Theta.dim 1)).val = n + 3) := by omega
        have h4 : ∀ k : Fin n, (j : Fin (Theta.dim 1)).val ≠ n + 4 + k.val := by
          intro k hk; omega
        have hH : (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
            then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
              then (y j) ^ 2 else 0) else 0)) = 0 := by
          refine hzeroH j (fun i hcon => ?_)
          have hi : (↑i : Fin (Theta.dim 2)).val < n + 4 := by
            have h := (↑i : Fin (Theta.dim 2)).isLt; omega
          omega
        rw [if_pos hA0, if_neg hA2, if_neg hA3,
          hzeroK ((j : Fin (Theta.dim 1)).val) ((y j) ^ 2) h4, hH]
        linarith
      · by_cases hA2 : (j : Fin (Theta.dim 1)).val = n + 2
        · have hA3 : ¬ ((j : Fin (Theta.dim 1)).val = n + 3) := by omega
          have h4 : ∀ k : Fin n, (j : Fin (Theta.dim 1)).val ≠ n + 4 + k.val := by
            intro k hk; omega
          have hH : (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
              then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
                then (y j) ^ 2 else 0) else 0)) = 0 := by
            refine hzeroH j (fun i hcon => ?_)
            have hi : (↑i : Fin (Theta.dim 2)).val < n + 4 := by
              have h := (↑i : Fin (Theta.dim 2)).isLt; omega
            omega
          rw [if_neg hA0, if_pos hA2, if_neg hA3,
            hzeroK ((j : Fin (Theta.dim 1)).val) ((y j) ^ 2) h4, hH]
          linarith
        · by_cases hA3 : (j : Fin (Theta.dim 1)).val = n + 3
          · have h4 : ∀ k : Fin n, (j : Fin (Theta.dim 1)).val ≠ n + 4 + k.val := by
              intro k hk; omega
            have hH : (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
                then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
                  then (y j) ^ 2 else 0) else 0)) = 0 := by
              refine hzeroH j (fun i hcon => ?_)
              have hi : (↑i : Fin (Theta.dim 2)).val < n + 4 := by
                have h := (↑i : Fin (Theta.dim 2)).isLt; omega
              omega
            rw [if_neg hA0, if_neg hA2, if_pos hA3,
              hzeroK ((j : Fin (Theta.dim 1)).val) ((y j) ^ 2) h4, hH]
            linarith
          · by_cases hA4 : n + 4 ≤ (j : Fin (Theta.dim 1)).val
            · have hS : (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val
                  then (y j) ^ 2 else 0)) ≤ (y j) ^ 2 :=
                hsumk ((j : Fin (Theta.dim 1)).val) ((y j) ^ 2) (sq_nonneg _)
              have hH : (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
                  then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
                    then (y j) ^ 2 else 0) else 0)) = 0 := by
                refine hzeroH j (fun i hcon => ?_)
                have hi : (↑i : Fin (Theta.dim 2)).val < n + 4 := by
                  have h := (↑i : Fin (Theta.dim 2)).isLt; omega
                omega
              rw [if_neg hA0, if_neg hA2, if_neg hA3, hH]
              linarith
            · have h4 : ∀ k : Fin n, (j : Fin (Theta.dim 1)).val ≠ n + 4 + k.val := by
                intro k hk; omega
              have hH := hhigh j
              rw [if_neg hA0, if_neg hA2, if_neg hA3,
                hzeroK ((j : Fin (Theta.dim 1)).val) ((y j) ^ 2) h4]
              linarith
    have hP : (∑ i : ↥I, (∑ j : ↥J, Theta.weight 1 (↑i) (↑j) * y j) ^ 2)
        ≤ Z 0 ^ 2 + KK + ∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
            then (Z ((↑i : Fin (Theta.dim 2)).val - 2)) ^ 2 else 0) := by
      have hA : (∑ i : ↥I, (∑ j : ↥J, Theta.weight 1 (↑i) (↑j) * y j) ^ 2)
          ≤ ∑ i : ↥I, (((if (↑i : Fin (Theta.dim 2)).val = 0
              then (∑ j : ↥J, Theta.weight 1 p0 (↑j) * y j) ^ 2 else 0)
            + ((if ((↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2)
              then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0)
              + (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
                then (Z ((↑i : Fin (Theta.dim 2)).val - 2)) ^ 2 else 0)))) :=
        Finset.sum_le_sum (fun i _ => hpt i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hA
      linarith [hA, hsumA, hsumB, hcore]
    have hQ : Z 0 ^ 2 + KK + (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
            then (Z ((↑i : Fin (Theta.dim 2)).val - 2)) ^ 2 else 0))
        ≤ ∑ j : ↥J, (y j) ^ 2 := by
      rw [hZK]
      rw [hShigh]
      rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j _ => hpj j)
    linarith [hP, hQ]
  have hsub : ∀ (I : Finset (Fin (Theta.dim 2))) (J : Finset (Fin (Theta.dim 1))),
      I ∈ admSet Theta 2 → J ∈ admSet Theta 1 → submatrixNorm (Theta.weight 1) I J ≤ 1 := by
    intro I J hI hJ
    rw [submatrixNorm]
    by_cases hne : I.Nonempty ∧ J.Nonempty
    · rw [if_pos hne]
      rw [matOpNorm]
      rw [ContinuousLinearMap.opNorm_le_iff (by norm_num : (0:ℝ) ≤ 1)]
      intro x
      have hxle : ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => Theta.weight 1 (↑i) (↑j))) x‖ ≤ ‖x‖ := by
        have hsq : ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => Theta.weight 1 (↑i) (↑j))) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec, hsq_abs]
          exact hmain I J hI hJ x.ofLp
        calc ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => Theta.weight 1 (↑i) (↑j))) x‖
            = Real.sqrt (‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => Theta.weight 1 (↑i) (↑j))) x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
          _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)
      simpa using hxle
    · rw [if_neg hne]; norm_num
  rw [ssnpFactor]
  apply Real.sSup_le
  · rintro x ⟨I, J, hI, hJ, hx⟩
    rw [hx]
    exact hsub I J hI hJ
  · norm_num
  /- @proof-region region.target-node.session.2017d824ea3f81d0 end -/

end
end Statlib.Imported

