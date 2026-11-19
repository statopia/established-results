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
theorem statopia_math_node_2093646569_237dc4f7 : ∀ (d : ℕ) (hd : 2 ≤ d) (alpha beta : Fin (d - 1) → ℝ) (hab : ∀ k, alpha k < beta k)
    (B : ℝ) (hB : 0 ≤ B) (hRstar : 0 < Rstar d B alpha beta),
    (let A : Matrix (Fin (d + 1)) (Fin (2 * d - 1)) ℝ := fun i j =>
        if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
        else if (i : ℕ) = 1 then
          (∑ k : Fin (d - 1),
            if (j : ℕ) = d + (k : ℕ) then Rk d B alpha beta k / Rstar d B alpha beta else 0)
              else (if (j : ℕ) = 1 + ((i : ℕ) - 2) then (1 : ℝ) else 0);
            (∀ i i' : Fin (d + 1),
                (∑ j : Fin (2 * d - 1), A i j * A i' j) = if i = i' then (1 : ℝ) else 0) ∧
              A * A.transpose = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ∧
              spectralNorm A = 1) := by
  /- @proof-region region.target-node.session.8f9658a72ecccd71 begin -/
  intro d hd alpha beta hab B hB hRstar
  let A : Matrix (Fin (d + 1)) (Fin (2 * d - 1)) ℝ := fun i j =>
    if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
    else if (i : ℕ) = 1 then
      (∑ k : Fin (d - 1),
        if (j : ℕ) = d + (k : ℕ) then Rk d B alpha beta k / Rstar d B alpha beta else 0)
    else (if (j : ℕ) = 1 + ((i : ℕ) - 2) then (1 : ℝ) else 0)
  change (∀ i i' : Fin (d + 1), (∑ j : Fin (2 * d - 1), A i j * A i' j) = if i = i' then (1 : ℝ) else 0) ∧
    A * A.transpose = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ∧ spectralNorm A = 1
  let z : Fin (2 * d - 1) := ⟨0, by omega⟩
  let colA : Fin (d - 1) → Fin (2 * d - 1) := fun k => ⟨d + (k : ℕ), by have hk := k.isLt; omega⟩
  let colB : Fin (d + 1) → Fin (2 * d - 1) := fun i =>
    ⟨if (i : ℕ) = 0 then 0 else (i : ℕ) - 1, by
      by_cases h : (i : ℕ) = 0
      · rw [if_pos h]; omega
      · rw [if_neg h]; have hi := i.isLt; omega⟩
  let spread : Fin (2 * d - 1) → ℝ := fun j =>
    ∑ k : Fin (d - 1), if j = colA k then Rk d B alpha beta k / Rstar d B alpha beta else 0
  have hAapp : ∀ (i : Fin (d + 1)) (j : Fin (2 * d - 1)),
      A i j = (if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
        else if (i : ℕ) = 1 then
          (∑ k : Fin (d - 1), if (j : ℕ) = d + (k : ℕ) then Rk d B alpha beta k / Rstar d B alpha beta else 0)
        else (if (j : ℕ) = 1 + ((i : ℕ) - 2) then (1 : ℝ) else 0)) := fun i j => rfl
  have zval : (z : ℕ) = 0 := rfl
  have colAval : ∀ k : Fin (d - 1), (colA k : ℕ) = d + (k : ℕ) := fun k => rfl
  have colBval : ∀ i : Fin (d + 1), (colB i : ℕ) = if (i : ℕ) = 0 then 0 else (i : ℕ) - 1 := fun i => rfl
  have spreadval : ∀ j : Fin (2 * d - 1),
      spread j = ∑ k : Fin (d - 1), if j = colA k then Rk d B alpha beta k / Rstar d B alpha beta else 0 :=
    fun j => rfl
  have hR2 : Rstar d B alpha beta ^ 2 = ∑ k : Fin (d - 1), Rk d B alpha beta k ^ 2 := by
    simp only [Rstar]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (Rk d B alpha beta k))]
  have hc : ∑ k : Fin (d - 1), (Rk d B alpha beta k / Rstar d B alpha beta) * (Rk d B alpha beta k / Rstar d B alpha beta) = 1 := by
    have h1 : ∑ k : Fin (d - 1), (Rk d B alpha beta k / Rstar d B alpha beta) * (Rk d B alpha beta k / Rstar d B alpha beta)
        = (∑ k : Fin (d - 1), Rk d B alpha beta k ^ 2) / Rstar d B alpha beta ^ 2 := by
      simp only [div_mul_div_comm, sq, Finset.sum_div]
    rw [h1, ← hR2, div_self (ne_of_gt (pow_pos hRstar 2))]
  have hrow0 : ∀ (i : Fin (d + 1)), (i : ℕ) = 0 → ∀ j : Fin (2 * d - 1),
      A i j = if j = z then (1 : ℝ) else 0 := by
    intro i hi j
    rw [hAapp, if_pos hi]
    by_cases hj : j = z
    · rw [if_pos hj, if_pos (show (j : ℕ) = 0 from by rw [hj, zval])]
    · rw [if_neg hj, if_neg (show ¬ ((j : ℕ) = 0) from fun h => hj (Fin.ext (by rw [h, zval])))]
  have hrow1 : ∀ (i : Fin (d + 1)), (i : ℕ) = 1 → ∀ j : Fin (2 * d - 1),
      A i j = spread j := by
    intro i hi j
    rw [hAapp, if_neg (by omega : ¬ ((i : ℕ) = 0)), if_pos hi, spreadval]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : j = colA k
    · rw [if_pos hk, if_pos (show (j : ℕ) = d + (k : ℕ) from by rw [hk, colAval])]
    · rw [if_neg hk,
        if_neg (show ¬ ((j : ℕ) = d + (k : ℕ)) from fun h => hk (Fin.ext (by rw [h, colAval])))]
  have hrow2 : ∀ (i : Fin (d + 1)), (i : ℕ) ≠ 0 → (i : ℕ) ≠ 1 → ∀ j : Fin (2 * d - 1),
      A i j = if j = colB i then (1 : ℝ) else 0 := by
    intro i hi0 hi1 j
    rw [hAapp, if_neg hi0, if_neg hi1]
    have hb : (colB i : ℕ) = (i : ℕ) - 1 := by rw [colBval, if_neg hi0]
    by_cases hj : j = colB i
    · rw [if_pos hj, if_pos (show (j : ℕ) = 1 + ((i : ℕ) - 2) from by rw [hj, hb]; omega)]
    · rw [if_neg hj,
        if_neg (show ¬ ((j : ℕ) = 1 + ((i : ℕ) - 2)) from fun h => hj (Fin.ext (by rw [h, hb]; omega)))]
  have hind : ∀ (N : ℕ) (a : Fin N) (x : ℝ) (f : Fin N → ℝ),
      (∑ j : Fin N, (if j = a then x else 0) * f j) = x * f a := by
    intro N a x f
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hind' : ∀ (N : ℕ) (a : Fin N) (x : ℝ) (f : Fin N → ℝ),
      (∑ j : Fin N, f j * (if j = a then x else 0)) = f a * x := by
    intro N a x f
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hind2 : ∀ (N : ℕ) (a b : Fin N) (x y : ℝ),
      (∑ j : Fin N, (if j = a then x else 0) * (if j = b then y else 0)) = if a = b then x * y else 0 := by
    intro N a b x y
    rw [Finset.sum_eq_single a]
    · by_cases h : a = b
      · simp [h]
      · simp [h]
    · intro c _ hc
      simp [hc]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hzA : ∀ k : Fin (d - 1), z ≠ colA k := by
    intro k h
    have h' : (z : ℕ) = (colA k : ℕ) := congrArg Fin.val h
    rw [zval, colAval] at h'
    have hk := k.isLt
    omega
  have hspread0 : ∀ a : Fin (2 * d - 1), (∀ k : Fin (d - 1), a ≠ colA k) → spread a = 0 := by
    intro a ha
    rw [spreadval]
    exact Finset.sum_eq_zero fun k _ => by rw [if_neg (ha k)]
  have hBA : ∀ (i : Fin (d + 1)), (i : ℕ) ≠ 0 → (i : ℕ) ≠ 1 → ∀ k : Fin (d - 1), colB i ≠ colA k := by
    intro i hi0 hi1 k h
    have h1 : (colB i : ℕ) = (i : ℕ) - 1 := by rw [colBval, if_neg hi0]
    have h2 : (colB i : ℕ) = (colA k : ℕ) := congrArg Fin.val h
    rw [h1, colAval] at h2
    have hi := i.isLt
    have hk := k.isLt
    omega
  have hBz : ∀ (i : Fin (d + 1)), (i : ℕ) ≠ 0 → (i : ℕ) ≠ 1 → z ≠ colB i := by
    intro i hi0 hi1 h
    have h1 : (colB i : ℕ) = (i : ℕ) - 1 := by rw [colBval, if_neg hi0]
    have h2 : (z : ℕ) = (colB i : ℕ) := congrArg Fin.val h
    rw [zval, h1] at h2
    omega
  have hBB : ∀ (i i' : Fin (d + 1)), (i : ℕ) ≠ 0 → (i' : ℕ) ≠ 0 → (i : ℕ) ≠ 1 → (i' : ℕ) ≠ 1 →
      (colB i = colB i' ↔ i = i') := by
    intro i i' hi0 hi0' hi1 hi1'
    constructor
    · intro h
      have h1 : (colB i : ℕ) = (i : ℕ) - 1 := by rw [colBval, if_neg hi0]
      have h2 : (colB i' : ℕ) = (i' : ℕ) - 1 := by rw [colBval, if_neg hi0']
      have h3 : (colB i : ℕ) = (colB i' : ℕ) := congrArg Fin.val h
      rw [h1, h2] at h3
      exact Fin.ext (by omega)
    · intro h
      rw [h]
  have hss : (∑ j : Fin (2 * d - 1), spread j * spread j) = 1 := by
    have hinj : Function.Injective colA := by
      intro k k' h
      have h' : (colA k : ℕ) = (colA k' : ℕ) := congrArg Fin.val h
      rw [colAval, colAval] at h'
      exact Fin.ext (by omega)
    have hconv : (∑ j : Fin (2 * d - 1), spread j * spread j)
        = ∑ j : Fin (2 * d - 1),
            (∑ k : Fin (d - 1), (if j = colA k then (Rk d B alpha beta k / Rstar d B alpha beta) else 0)) *
            (∑ k : Fin (d - 1), (if j = colA k then (Rk d B alpha beta k / Rstar d B alpha beta) else 0)) :=
      Finset.sum_congr rfl fun j _ => rfl
    rw [hconv]
    have hstep : ∀ j : Fin (2 * d - 1),
        (∑ k : Fin (d - 1), (if j = colA k then (Rk d B alpha beta k / Rstar d B alpha beta) else 0)) *
        (∑ k : Fin (d - 1), (if j = colA k then (Rk d B alpha beta k / Rstar d B alpha beta) else 0))
        = ∑ k : Fin (d - 1), (if j = colA k then (Rk d B alpha beta k / Rstar d B alpha beta) else 0) *
          (∑ k' : Fin (d - 1), (if j = colA k' then (Rk d B alpha beta k' / Rstar d B alpha beta) else 0)) := by
      intro j
      rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_comm]
    have hinner2 : ∀ k : Fin (d - 1),
        (∑ j : Fin (2 * d - 1), (if j = colA k then (Rk d B alpha beta k / Rstar d B alpha beta) else 0) *
          (∑ k' : Fin (d - 1), (if j = colA k' then (Rk d B alpha beta k' / Rstar d B alpha beta) else 0)))
        = (Rk d B alpha beta k / Rstar d B alpha beta) * (Rk d B alpha beta k / Rstar d B alpha beta) := by
      intro k
      have h1 : (∑ j : Fin (2 * d - 1), (if j = colA k then (Rk d B alpha beta k / Rstar d B alpha beta) else 0) *
          (∑ k' : Fin (d - 1), (if j = colA k' then (Rk d B alpha beta k' / Rstar d B alpha beta) else 0)))
          = ∑ j : Fin (2 * d - 1), (if j = colA k then (Rk d B alpha beta k / Rstar d B alpha beta) else 0) * spread j :=
        Finset.sum_congr rfl fun j _ => rfl
      rw [h1, hind (2 * d - 1) (colA k) (Rk d B alpha beta k / Rstar d B alpha beta) spread, spreadval]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        rw [if_neg (fun h : colA k = colA b => hb (hinj h).symm)]
      · intro h
        exact absurd (Finset.mem_univ k) h
    rw [Finset.sum_congr rfl (fun k _ => hinner2 k), hc]
  have key2 : ∀ (i i' : Fin (d + 1)) (a b : Fin (2 * d - 1)) (x y : ℝ),
      (∀ j : Fin (2 * d - 1), A i j = (if j = a then x else 0)) →
      (∀ j : Fin (2 * d - 1), A i' j = (if j = b then y else 0)) →
      (∑ j : Fin (2 * d - 1), A i j * A i' j) = if a = b then x * y else 0 := by
    intro i i' a b x y hu hv
    have h1 : (∑ j : Fin (2 * d - 1), A i j * A i' j)
        = ∑ j : Fin (2 * d - 1), (if j = a then x else 0) * (if j = b then y else 0) :=
      Finset.sum_congr rfl fun j _ => by rw [hu j, hv j]
    rw [h1, hind2]
  have keyL : ∀ (i i' : Fin (d + 1)) (a : Fin (2 * d - 1)) (x : ℝ),
      (∀ j : Fin (2 * d - 1), A i j = (if j = a then x else 0)) →
      (∀ j : Fin (2 * d - 1), A i' j = spread j) →
      (∑ j : Fin (2 * d - 1), A i j * A i' j) = x * spread a := by
    intro i i' a x hu hv
    have h1 : (∑ j : Fin (2 * d - 1), A i j * A i' j)
        = ∑ j : Fin (2 * d - 1), (if j = a then x else 0) * spread j :=
      Finset.sum_congr rfl fun j _ => by rw [hu j, hv j]
    rw [h1, hind (2 * d - 1) a x spread]
  have keyR : ∀ (i i' : Fin (d + 1)) (b : Fin (2 * d - 1)) (y : ℝ),
      (∀ j : Fin (2 * d - 1), A i j = spread j) →
      (∀ j : Fin (2 * d - 1), A i' j = (if j = b then y else 0)) →
      (∑ j : Fin (2 * d - 1), A i j * A i' j) = spread b * y := by
    intro i i' b y hu hv
    have h1 : (∑ j : Fin (2 * d - 1), A i j * A i' j)
        = ∑ j : Fin (2 * d - 1), spread j * (if j = b then y else 0) :=
      Finset.sum_congr rfl fun j _ => by rw [hu j, hv j]
    rw [h1, hind' (2 * d - 1) b y spread]
  have keyS : ∀ (i i' : Fin (d + 1)),
      (∀ j : Fin (2 * d - 1), A i j = spread j) →
      (∀ j : Fin (2 * d - 1), A i' j = spread j) →
      (∑ j : Fin (2 * d - 1), A i j * A i' j) = 1 := by
    intro i i' hu hv
    have h1 : (∑ j : Fin (2 * d - 1), A i j * A i' j)
        = ∑ j : Fin (2 * d - 1), spread j * spread j :=
      Finset.sum_congr rfl fun j _ => by rw [hu j, hv j]
    rw [h1, hss]
  have hinner : ∀ i i' : Fin (d + 1),
      (∑ j : Fin (2 * d - 1), A i j * A i' j) = if i = i' then (1 : ℝ) else 0 := by
    intro i i'
    by_cases hi0 : (i : ℕ) = 0
    · by_cases hj0 : (i' : ℕ) = 0
      · rw [key2 i i' z z 1 1 (hrow0 i hi0) (hrow0 i' hj0)]
        have hii : i = i' := Fin.ext (by rw [hi0, hj0])
        rw [if_pos hii]
        norm_num
      · by_cases hj1 : (i' : ℕ) = 1
        · rw [keyL i i' z 1 (hrow0 i hi0) (hrow1 i' hj1), one_mul]
          have hne : i ≠ i' := by
            intro h
            have h2 : (i : ℕ) = (i' : ℕ) := by rw [h]
            omega
          rw [if_neg hne, hspread0 z hzA]
        · rw [key2 i i' z (colB i') 1 1 (hrow0 i hi0) (hrow2 i' hj0 hj1)]
          have hne : i ≠ i' := by
            intro h
            have h2 : (i : ℕ) = (i' : ℕ) := by rw [h]
            omega
          rw [if_neg hne, if_neg (hBz i' hj0 hj1)]
    · by_cases hi1 : (i : ℕ) = 1
      · by_cases hj0 : (i' : ℕ) = 0
        · rw [keyR i i' z 1 (hrow1 i hi1) (hrow0 i' hj0), mul_one]
          have hne : i ≠ i' := by
            intro h
            have h2 : (i : ℕ) = (i' : ℕ) := by rw [h]
            omega
          rw [if_neg hne, hspread0 z hzA]
        · by_cases hj1 : (i' : ℕ) = 1
          · rw [keyS i i' (hrow1 i hi1) (hrow1 i' hj1)]
            have hii : i = i' := Fin.ext (by rw [hi1, hj1])
            rw [if_pos hii]
          · rw [keyR i i' (colB i') 1 (hrow1 i hi1) (hrow2 i' hj0 hj1), mul_one]
            have hne : i ≠ i' := by
              intro h
              have h2 : (i : ℕ) = (i' : ℕ) := by rw [h]
              omega
            rw [if_neg hne, hspread0 (colB i') (hBA i' hj0 hj1)]
      · by_cases hj0 : (i' : ℕ) = 0
        · rw [key2 i i' (colB i) z 1 1 (hrow2 i hi0 hi1) (hrow0 i' hj0)]
          have hne : i ≠ i' := by
            intro h
            have h2 : (i : ℕ) = (i' : ℕ) := by rw [h]
            omega
          rw [if_neg hne, if_neg (Ne.symm (hBz i hi0 hi1))]
        · by_cases hj1 : (i' : ℕ) = 1
          · rw [keyL i i' (colB i) 1 (hrow2 i hi0 hi1) (hrow1 i' hj1), one_mul]
            have hne : i ≠ i' := by
              intro h
              have h2 : (i : ℕ) = (i' : ℕ) := by rw [h]
              omega
            rw [if_neg hne, hspread0 (colB i) (hBA i hi0 hi1)]
          · rw [key2 i i' (colB i) (colB i') 1 1 (hrow2 i hi0 hi1) (hrow2 i' hj0 hj1)]
            have hp : (colB i = colB i') ↔ (i = i') := hBB i i' hi0 hj0 hi1 hj1
            by_cases h : colB i = colB i'
            · rw [if_pos h, if_pos (hp.mp h)]
              norm_num
            · rw [if_neg h, if_neg (fun hh => h (hp.mpr hh))]
  refine ⟨hinner, ?_, ?_⟩
  · ext i i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    exact hinner i i'
  · have hAsq : ∀ y : Fin (d + 1) → ℝ,
        (∑ j : Fin (2 * d - 1), (∑ i : Fin (d + 1), y i * A i j) ^ 2) =
          ∑ i : Fin (d + 1), y i ^ 2 := by
      intro y
      have h1 : ∀ j : Fin (2 * d - 1),
          (∑ i : Fin (d + 1), y i * A i j) ^ 2
            = ∑ i : Fin (d + 1), ∑ i' : Fin (d + 1), (A i j * A i' j) * (y i * y i') := by
        intro j
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i' _ => by ring
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      have h2 : ∀ i' : Fin (d + 1),
          (∑ j : Fin (2 * d - 1), (A i j * A i' j) * (y i * y i'))
            = (if i = i' then (1 : ℝ) else 0) * (y i * y i') := by
        intro i'
        rw [← Finset.sum_mul, hinner i i']
      rw [Finset.sum_congr rfl (fun i' _ => h2 i')]
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro b _ hb
        rw [if_neg (fun h : i = b => hb h.symm)]
        ring
      · intro h
        exact absurd (Finset.mem_univ i) h
    have hT : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
        ‖(Matrix.toEuclideanLin A.transpose) x‖ = ‖x‖ := by
      intro x
      have hsq : ‖(Matrix.toEuclideanLin A.transpose) x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        have hof : ∀ j : Fin (2 * d - 1),
            (((Matrix.toEuclideanLin A.transpose) x).ofLp) j
              = ∑ i : Fin (d + 1), x.ofLp i * A i j := by
          intro j
          rw [Matrix.toEuclideanLin_apply, Matrix.mulVec_transpose]
          show Matrix.vecMul x.ofLp A j = ∑ i : Fin (d + 1), x.ofLp i * A i j
          simp only [Matrix.vecMul]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hstep : (∑ j : Fin (2 * d - 1), ((((Matrix.toEuclideanLin A.transpose) x).ofLp) j) ^ 2)
            = ∑ j : Fin (2 * d - 1), (∑ i : Fin (d + 1), x.ofLp i * A i j) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [hof j]
        rw [hstep, hAsq x.ofLp]
      calc ‖(Matrix.toEuclideanLin A.transpose) x‖
          = Real.sqrt (‖(Matrix.toEuclideanLin A.transpose) x‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt (‖x‖ ^ 2) := by rw [hsq]
        _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)
    have hbridgeA : spectralNorm A = ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A‖ :=
      rfl
    have hbridgeT : spectralNorm A.transpose =
        ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A.transpose‖ :=
      rfl
    let yv : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun _ : Fin (d + 1) => (1 : ℝ))
    have hy : ‖yv‖ ^ 2 = ((d : ℝ) + 1) := by
      rw [EuclideanSpace.norm_sq_eq]
      show (∑ _i : Fin (d + 1), ‖(1 : ℝ)‖ ^ 2) = (d : ℝ) + 1
      simp
    have hypos : (0 : ℝ) < ‖yv‖ := by
      by_contra hcon
      rw [not_lt] at hcon
      have h0 : ‖yv‖ = 0 := le_antisymm hcon (norm_nonneg _)
      have hneg : ((d : ℝ) + 1) = 0 := by rw [← hy, h0]; norm_num
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    have hspecT : spectralNorm A.transpose = 1 := by
      show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.transpose)‖ = 1
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
        show ‖(Matrix.toEuclideanLin A.transpose) x‖ ≤ 1 * ‖x‖
        rw [hT x, one_mul]
      · have hle := ContinuousLinearMap.le_opNorm
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.transpose)) yv
        rw [show (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.transpose)) yv
              = (Matrix.toEuclideanLin A.transpose) yv from rfl, hT yv] at hle
        have hb : (1 : ℝ) * ‖yv‖
            ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A.transpose)‖ * ‖yv‖ := by
          rw [one_mul]
          exact hle
        exact le_of_mul_le_mul_right hb hypos
    have hcT : A.conjTranspose = A.transpose := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hfinal : spectralNorm A = spectralNorm A.transpose := by
      rw [hbridgeA, hbridgeT, ← Matrix.l2_opNorm_def A,
        ← Matrix.l2_opNorm_def A.transpose, ← Matrix.l2_opNorm_conjTranspose A, hcT]
    rw [hfinal, hspecT]
  /- @proof-region region.target-node.session.8f9658a72ecccd71 end -/

end

end Statlib.Imported

