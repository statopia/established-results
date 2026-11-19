import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_2011403856_c319f8f9 : ∀ (D : ℕ) (hD : 1 ≤ D),
    (∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        ∀ j : ℕ, 1 ≤ j → j ≤ D → dyadZ t j ∈ Set.Icc (0 : ℝ) (dyadA j)) ∧
      (dyadF D 0 = 0 ∧ dyadF D 1 = 1) ∧
        (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → dyadF D s ≤ dyadF D t) ∧
          (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
              t ^ 2 ≤ dyadF D t ∧
                dyadF D t ≤ t ^ 2 + (2 : ℝ) ^ (-(2 * (D : ℤ) + 2))) ∧
            (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ dyadF D t) := by
  /- @proof-region region.target-node.session.02f13cb4058301d6 begin -/
  intro D hD
  let a : ℕ → ℝ := dyadA
  let Z : ℝ → ℕ → ℝ := dyadZ
  let f : ℕ → ℝ → ℝ := dyadF
  have ha : ∀ n : ℕ, a n = (1 / 2 : ℝ) ^ n := fun n => rfl
  have ha_pos : ∀ n : ℕ, (0 : ℝ) < a n := by
    intro n
    rw [ha n]
    positivity
  have ha_succ : ∀ n : ℕ, a (n + 1) = a n / 2 := by
    intro n
    rw [ha (n + 1), ha n, pow_succ]
    ring
  let T : ℝ → ℝ := fun x => 1 - |2 * x - 1|
  let W : ℝ → ℕ → ℝ := fun x n => Nat.rec (motive := fun _ => ℝ) x (fun _ y => T y) n
  have hW0 : ∀ x : ℝ, W x 0 = x := fun x => rfl
  have hWs : ∀ (x : ℝ) (n : ℕ), W x (n + 1) = T (W x n) := fun x n => rfl
  have hTval : ∀ x : ℝ, T x = 1 - |2 * x - 1| := fun x => rfl
  have hWshift : ∀ (n : ℕ) (x : ℝ), W x (n + 1) = W (T x) n := by
    intro n
    induction n with
    | zero =>
        intro x
        show W x (0 + 1) = W (T x) 0
        rw [hWs x 0, hW0, hW0]
    | succ n ih =>
        intro x
        show W x (n + 1 + 1) = W (T x) (n + 1)
        rw [hWs x (n + 1), hWs (T x) n, ih x]
  have hZW : ∀ (x : ℝ) (n : ℕ), Z x n = a n * W x n := by
    intro x n
    induction n with
    | zero =>
        show Z x 0 = a 0 * W x 0
        rw [show Z x 0 = x from rfl, show a 0 = 1 from rfl, hW0, one_mul]
    | succ n ih =>
        show Z x (n + 1) = a (n + 1) * W x (n + 1)
        rw [show Z x (n + 1) = a n / 2 - |Z x n - a n / 2| from rfl, ih, ha_succ n, hWs x n,
          hTval]
        have hkey : |a n * W x n - a n / 2| = a n / 2 * |2 * W x n - 1| := by
          have h1 : a n * W x n - a n / 2 = (a n / 2) * (2 * W x n - 1) := by ring
          rw [h1, abs_mul, abs_of_pos (by have hp := ha_pos n; linarith : (0 : ℝ) < a n / 2)]
        rw [hkey]
        ring
  have hT0 : T 0 = 0 := by
    show (1 : ℝ) - |2 * 0 - 1| = 0
    have e : (2 * (0 : ℝ) - 1) = -1 := by norm_num
    rw [e, abs_neg, abs_one]
    norm_num
  have hT1 : T 1 = 0 := by
    show (1 : ℝ) - |2 * 1 - 1| = 0
    have e : (2 * (1 : ℝ) - 1) = 1 := by norm_num
    rw [e, abs_one]
    norm_num
  have hW_zero : ∀ j : ℕ, W 0 (j + 1) = 0 := by
    intro j
    induction j with
    | zero =>
        show W 0 (0 + 1) = 0
        rw [hWs, hW0, hT0]
    | succ j ih =>
        show W 0 (j + 1 + 1) = 0
        rw [hWs 0 (j + 1), ih, hT0]
  have hW_one : ∀ j : ℕ, W 1 (j + 1) = 0 := by
    intro j
    induction j with
    | zero =>
        show W 1 (0 + 1) = 0
        rw [hWs, hW0, hT1]
    | succ j ih =>
        show W 1 (j + 1 + 1) = 0
        rw [hWs 1 (j + 1), ih, hT0]
  have hZrange : ∀ (j : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → Z t j ∈ Set.Icc (0 : ℝ) (a j) := by
    intro j
    induction j with
    | zero =>
        intro t ht
        show Z t 0 ∈ Set.Icc (0 : ℝ) (a 0)
        rw [show Z t 0 = t from rfl, show a 0 = 1 from rfl]
        exact ht
    | succ j ih =>
        intro t ht
        show Z t (j + 1) ∈ Set.Icc (0 : ℝ) (a (j + 1))
        obtain ⟨hx0, hxa⟩ := ih t ht
        have habs : |Z t j - a j / 2| ≤ a j / 2 := by
          rw [abs_le]
          constructor <;> linarith
        have hZ : Z t (j + 1) = a j / 2 - |Z t j - a j / 2| := rfl
        rw [hZ, ha_succ j]
        constructor
        · linarith [abs_nonneg (Z t j - a j / 2)]
        · linarith [abs_nonneg (Z t j - a j / 2)]
  have h1 : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ j : ℕ, 1 ≤ j → j ≤ D → Z t j ∈ Set.Icc (0 : ℝ) (a j) := by
    intro t ht j hj1 hj2
    exact hZrange j t ht
  have hT_range : ∀ x ∈ Set.Icc (0 : ℝ) 1, T x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    have habs : |2 * x - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hTv : T x = 1 - |2 * x - 1| := hTval x
    rw [hTv]
    constructor
    · linarith
    · linarith [abs_nonneg (2 * x - 1)]
  have hW_range : ∀ (n : ℕ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → W x n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero =>
        intro x hx
        rw [hW0]
        exact hx
    | succ n ih =>
        intro x hx
        show W x (n + 1) ∈ Set.Icc (0 : ℝ) 1
        rw [hWs]
        exact hT_range _ (ih x hx)
  have hT_lip : ∀ x y : ℝ, |T x - T y| ≤ 2 * |x - y| := by
    intro x y
    have e1 : T x - T y = |2 * y - 1| - |2 * x - 1| := by
      rw [hTval, hTval]
      ring
    have hle : |2 * y - 1| - |2 * x - 1| ≤ 2 * |x - y| := by
      have h := abs_add_le ((2 * y - 1) - (2 * x - 1)) (2 * x - 1)
      rw [show (2 * y - 1) - (2 * x - 1) + (2 * x - 1) = 2 * y - 1 from by ring] at h
      have hd : |(2 * y - 1) - (2 * x - 1)| = 2 * |x - y| := by
        have e : (2 * y - 1) - (2 * x - 1) = -(2 * (x - y)) := by ring
        rw [e, abs_neg, abs_mul]
        norm_num
      rw [hd] at h
      linarith
    have hge : -(2 * |x - y|) ≤ |2 * y - 1| - |2 * x - 1| := by
      have h := abs_add_le ((2 * x - 1) - (2 * y - 1)) (2 * y - 1)
      rw [show (2 * x - 1) - (2 * y - 1) + (2 * y - 1) = 2 * x - 1 from by ring] at h
      have hd : |(2 * x - 1) - (2 * y - 1)| = 2 * |x - y| := by
        have e : (2 * x - 1) - (2 * y - 1) = 2 * (x - y) := by ring
        rw [e, abs_mul]
        norm_num
      rw [hd] at h
      linarith
    rw [e1, abs_le]
    constructor
    · linarith
    · linarith
  have hW_lip : ∀ (n : ℕ) (x y : ℝ), |W x n - W y n| ≤ (2 : ℝ) ^ n * |x - y| := by
    intro n
    induction n with
    | zero =>
        intro x y
        show |W x 0 - W y 0| ≤ (2 : ℝ) ^ 0 * |x - y|
        rw [hW0, hW0, pow_zero, one_mul]
    | succ n ih =>
        intro x y
        show |W x (n + 1) - W y (n + 1)| ≤ (2 : ℝ) ^ (n + 1) * |x - y|
        rw [hWs x n, hWs y n, pow_succ]
        calc |T (W x n) - T (W y n)| ≤ 2 * |W x n - W y n| := hT_lip _ _
          _ ≤ 2 * (2 ^ n * |x - y|) := by
              apply mul_le_mul_of_nonneg_left (ih x y) (by norm_num)
          _ = 2 ^ n * 2 * |x - y| := by ring
  have hIcc_split : ∀ N : ℕ, Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    intro N
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hgeom : ∀ N : ℕ, (∑ j ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ j) = 1 - (1 / 2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        show (∑ j ∈ Finset.Icc 1 (N + 1), (1 / 2 : ℝ) ^ j) = 1 - (1 / 2 : ℝ) ^ (N + 1)
        rw [hIcc_split N, Finset.sum_insert (by simp), ih, pow_succ]
        ring
  have hgeom_le : (∑ j ∈ Finset.Icc 1 D, (1 / 2 : ℝ) ^ j) ≤ 1 := by
    rw [hgeom D]
    have hp : (0 : ℝ) ≤ (1 / 2) ^ D := by positivity
    linarith
  have hpow4 : ∀ j : ℕ, (1 / 2 : ℝ) ^ j / (2 : ℝ) ^ j = (1 / 4 : ℝ) ^ j := by
    intro j
    rw [← div_pow]
    norm_num
  have hterm : ∀ (x : ℝ) (j : ℕ), Z x j / (2 : ℝ) ^ j = (1 / 4 : ℝ) ^ j * W x j := by
    intro x j
    rw [hZW x j]
    have hc : a j / (2 : ℝ) ^ j = (1 / 4 : ℝ) ^ j := by
      rw [ha j]
      exact hpow4 j
    calc a j * W x j / (2 : ℝ) ^ j = (a j / (2 : ℝ) ^ j) * W x j := by ring
      _ = (1 / 4 : ℝ) ^ j * W x j := by rw [hc]
  have hfW : ∀ x : ℝ, f D x = x - ∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * W x j := by
    intro x
    show x - ∑ j ∈ Finset.Icc 1 D, Z x j / (2 : ℝ) ^ j
        = x - ∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * W x j
    rw [Finset.sum_congr rfl (fun j (hj : j ∈ Finset.Icc 1 D) => hterm x j)]
  have hsum_zero : (∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * W 0 j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨hj1, hj2⟩ := hj
    obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [hk, hW_zero k, mul_zero]
  have hsum_one : (∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * W 1 j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨hj1, hj2⟩ := hj
    obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [hk, hW_one k, mul_zero]
  have hf0 : f D 0 = 0 := by
    rw [hfW 0, hsum_zero]
    ring
  have hf1 : f D 1 = 1 := by
    rw [hfW 1, hsum_one]
    ring
  have hIcc_range : ∀ (n : ℕ) (x : ℝ),
      (∑ j ∈ Finset.Icc 1 n, (1 / 4 : ℝ) ^ j * W x j)
        = ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ (j + 1) * W x (j + 1) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
        intro x
        show (∑ j ∈ Finset.Icc 1 (n + 1), (1 / 4 : ℝ) ^ j * W x j)
            = ∑ j ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ (j + 1) * W x (j + 1)
        rw [hIcc_split n, Finset.sum_insert (by simp), Finset.sum_range_succ, ih x]
        ring
  have hmono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → f D s ≤ f D t := by
    intro s t h0 hst h1
    rw [hfW s, hfW t]
    have hS : (∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * W s j)
        - ∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * W t j
        = ∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * (W s j - W t j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j hj => by ring)
    have hb : |∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * (W s j - W t j)| ≤ |s - t| := by
      have h1' : |∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * (W s j - W t j)|
          ≤ ∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ j * |s - t|) := by
        refine (Finset.abs_sum_le_sum_abs (s := Finset.Icc 1 D)
          (fun j => (1 / 4 : ℝ) ^ j * (W s j - W t j))).trans (Finset.sum_le_sum ?_)
        intro j hj
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ j)]
        exact mul_le_mul_of_nonneg_left (hW_lip j s t) (by positivity)
      have h2' : (∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ j * |s - t|))
          = (∑ j ∈ Finset.Icc 1 D, (1 / 2 : ℝ) ^ j) * |s - t| := by
        have ht2 : ∀ j ∈ Finset.Icc 1 D,
            (1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ j * |s - t|) = (1 / 2 : ℝ) ^ j * |s - t| := by
          intro j hj
          have hp : (1 / 4 : ℝ) ^ j * (2 : ℝ) ^ j = (1 / 2 : ℝ) ^ j := by
            rw [← mul_pow]
            norm_num
          calc (1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ j * |s - t|)
              = ((1 / 4 : ℝ) ^ j * (2 : ℝ) ^ j) * |s - t| := by ring
            _ = (1 / 2 : ℝ) ^ j * |s - t| := by rw [hp]
        rw [Finset.sum_congr rfl ht2, Finset.sum_mul]
      calc |∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * (W s j - W t j)|
          ≤ ∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ j * |s - t|) := h1'
        _ = (∑ j ∈ Finset.Icc 1 D, (1 / 2 : ℝ) ^ j) * |s - t| := h2'
        _ ≤ 1 * |s - t| := mul_le_mul_of_nonneg_right hgeom_le (abs_nonneg _)
        _ = |s - t| := by ring
    have hst' : |s - t| = t - s := by
      rw [abs_of_nonpos (by linarith : s - t ≤ 0)]
      ring
    have hA : (∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * W s j)
        - ∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * W t j ≥ -(t - s) := by
      rw [hS]
      linarith [neg_abs_le (∑ j ∈ Finset.Icc 1 D, (1 / 4 : ℝ) ^ j * (W s j - W t j)), hb, hst']
    linarith
  have hquad : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      t ^ 2 ≤ f D t ∧ f D t ≤ t ^ 2 + (2 : ℝ) ^ (-(2 * (D : ℤ) + 2)) := by
    let E : ℕ → ℝ → ℝ :=
      fun n x => x - x ^ 2 - ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ (j + 1) * W x (j + 1)
    have hpeel : ∀ (n : ℕ) (g : ℕ → ℝ),
        (∑ j ∈ Finset.range (n + 1), g j) = g 0 + ∑ j ∈ Finset.range n, g (j + 1) := by
      intro n
      induction n with
      | zero =>
          intro g
          simp
      | succ n ih =>
          intro g
          show (∑ j ∈ Finset.range (n + 1 + 1), g j)
              = g 0 + ∑ j ∈ Finset.range (n + 1), g (j + 1)
          rw [Finset.sum_range_succ, ih g, Finset.sum_range_succ]
          ring
    have hGrec : ∀ (n : ℕ) (x : ℝ),
        (∑ j ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ (j + 1) * W x (j + 1))
          = (1 / 4) * T x
            + (1 / 4) * ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ (j + 1) * W (T x) (j + 1) := by
      intro n x
      have ht2 : ∀ j : ℕ,
          (1 / 4 : ℝ) ^ (j + 1 + 1) * W x (j + 1 + 1)
            = (1 / 4) * ((1 / 4 : ℝ) ^ (j + 1) * W (T x) (j + 1)) := by
        intro j
        have e1 : (1 / 4 : ℝ) ^ (j + 1 + 1) = (1 / 4) * (1 / 4 : ℝ) ^ (j + 1) := by
          rw [pow_succ]
          ring
        have e2 : W x (j + 1 + 1) = W (T x) (j + 1) := hWshift (j + 1) x
        rw [e1, e2]
        ring
      have hfirst : (1 / 4 : ℝ) ^ (0 + 1) * W x (0 + 1) = (1 / 4) * T x := by
        show (1 / 4 : ℝ) ^ 1 * W x 1 = (1 / 4) * T x
        rw [show W x 1 = T (W x 0) from hWs x 0, hW0, pow_one]
      rw [hpeel n (fun j => (1 / 4 : ℝ) ^ (j + 1) * W x (j + 1))]
      show (1 / 4 : ℝ) ^ (0 + 1) * W x (0 + 1)
          + ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ (j + 1 + 1) * W x (j + 1 + 1)
          = (1 / 4) * T x
            + (1 / 4) * ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ (j + 1) * W (T x) (j + 1)
      rw [hfirst, Finset.sum_congr rfl (fun j hj => ht2 j), Finset.mul_sum]
    have hA : ∀ x : ℝ, x - x ^ 2 - (1 / 4) * T x = (1 / 4) * (T x - (T x) ^ 2) := by
      intro x
      have h4 : 4 * (x - x ^ 2) = 2 * T x - (T x) ^ 2 := by
        have hsq : |2 * x - 1| ^ 2 = (2 * x - 1) ^ 2 := sq_abs (2 * x - 1)
        rw [show T x = 1 - |2 * x - 1| from rfl, sub_sq, hsq]
        ring
      linarith
    have hErec : ∀ (n : ℕ) (x : ℝ), E (n + 1) x = (1 / 4) * E n (T x) := by
      intro n x
      show x - x ^ 2 - ∑ j ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ (j + 1) * W x (j + 1)
          = (1 / 4) * (T x - (T x) ^ 2
            - ∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ (j + 1) * W (T x) (j + 1))
      rw [hGrec n x]
      linarith [hA x]
    have hEclosed : ∀ (n : ℕ) (x : ℝ), E n x = (1 / 4 : ℝ) ^ n * (W x n - (W x n) ^ 2) := by
      intro n
      induction n with
      | zero =>
          intro x
          show x - x ^ 2 - ∑ j ∈ Finset.range 0, (1 / 4 : ℝ) ^ (j + 1) * W x (j + 1)
              = (1 / 4 : ℝ) ^ 0 * (W x 0 - (W x 0) ^ 2)
          simp [hW0]
      | succ n ih =>
          intro x
          show E (n + 1) x = (1 / 4 : ℝ) ^ (n + 1) * (W x (n + 1) - (W x (n + 1)) ^ 2)
          rw [hErec n x, ih (T x), show W (T x) n = W x (n + 1) from (hWshift n x).symm, pow_succ]
          ring
    have hfE : ∀ x : ℝ, f D x - x ^ 2 = E D x := by
      intro x
      rw [hfW x, hIcc_range D x]
      show x - ∑ j ∈ Finset.range D, (1 / 4 : ℝ) ^ (j + 1) * W x (j + 1) - x ^ 2
          = x - x ^ 2 - ∑ j ∈ Finset.range D, (1 / 4 : ℝ) ^ (j + 1) * W x (j + 1)
      ring
    intro t h0 h1
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, h1⟩
    obtain ⟨hu0, hu1⟩ := hW_range D t ht
    have hEnn : 0 ≤ W t D - (W t D) ^ 2 := by
      nlinarith [mul_nonneg hu0 (show (0 : ℝ) ≤ 1 - W t D by linarith)]
    have hEle : W t D - (W t D) ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_nonneg (W t D - 1 / 2)]
    have hc4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ D := by positivity
    have hEval := hEclosed D t
    have hfEt := hfE t
    have hconst : (2 : ℝ) ^ (-(2 * (D : ℤ) + 2)) = (1 / 4 : ℝ) ^ (D + 1) := by
      have hm : (-(2 * (D : ℤ) + 2)) = -(((2 * (D + 1) : ℕ)) : ℤ) := by
        push_cast
        ring
      rw [hm, zpow_neg, zpow_natCast]
      have hp2 : (2 : ℝ) ^ (2 * (D + 1)) = (4 : ℝ) ^ (D + 1) := by
        rw [pow_mul]
        norm_num
      rw [hp2]
      have hq : (1 / 4 : ℝ) = (4 : ℝ)⁻¹ := by norm_num
      rw [hq, inv_pow]
    constructor
    · have hnn : (0 : ℝ) ≤ E D t := by
        rw [hEval]
        exact mul_nonneg hc4 hEnn
      linarith
    · have hle : E D t ≤ (1 / 4 : ℝ) ^ (D + 1) := by
        rw [hEval, pow_succ]
        exact mul_le_mul_of_nonneg_left hEle hc4
      rw [hconst]
      linarith
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f D t := by
    intro t ht
    have hle : f D 0 ≤ f D t := hmono 0 t (le_refl 0) ht.1 ht.2
    rw [hf0] at hle
    exact hle
  exact ⟨h1, ⟨hf0, hf1⟩, hmono, hquad, hpos⟩
  /- @proof-region region.target-node.session.02f13cb4058301d6 end -/

end Statlib.Imported

