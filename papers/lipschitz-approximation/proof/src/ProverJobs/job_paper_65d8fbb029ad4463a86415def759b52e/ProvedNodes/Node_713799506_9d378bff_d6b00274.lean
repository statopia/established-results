import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_33224146_a256594f_163f2d59

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_713799506_9d378bff : ∀ (d q : ℕ) (hqd : q ≤ d) (J : ℕ) (hJ : 1 ≤ J) (α : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (r : ℕ)
    (b : Fin (d - q) → Fin (2 ^ J + 1))
    (a : Fin q → ℝ) (ha0 : ∀ i : Fin q, 0 ≤ a i) (ha1 : ∀ i : Fin q, a i ≤ 1)
    (hal : ∀ i : Fin q, 0 < α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩)
    (hr : r = ∑ i : Fin q, α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩),
    let K : ℝ := (2 : ℝ) ^ J;
    let h : ℝ := K⁻¹;
    let al : Fin q → ℕ := fun i => α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩;
    let k0 : Fin q → ℕ := fun i => ⌊K * a i⌋₊;
    let t : Fin q → ℝ := fun i => K * a i - (k0 i : ℝ);
    let z : Fin (d - q) → ℝ := fun j => ((b j : ℕ) : ℝ) / K;
    let Psi : (Fin q → Fin 2) → ℝ := fun nu =>
      ∏ i : Fin q,
        psi (t i - ((nu i : Fin 2) : ℝ)) *
          (a i - ((k0 i : ℝ) + ((nu i : Fin 2) : ℝ)) * h) ^ (al i);
    let V : ℝ := ∏ i : Fin q, vTent h (k0 i) (a i);
    let Theta : (Fin q → ℕ) → ℝ := fun eta =>
      if V = 0 then 0
      else (-1 : ℝ) ^ (∑ i : Fin q, al i * k0 i) * ((2 : ℝ) ^ q)⁻¹ * (h ^ (r - q))⁻¹ *
        ((∑ nu : Fin q → Fin 2,
            (-1 : ℝ) ^ (∑ i : Fin q, eta i * (k0 i + ((nu i : Fin 2) : ℕ))) * Psi nu) / V);
    let E : Finset (Fin q → ℕ) :=
      (Finset.univ : Finset (Fin q → Fin 2)).image (fun m i => ((m i : Fin 2) : ℕ));
    (∑ tau' : Fin q → Fin (2 ^ J + 1),
        (partialDeriv f α
            (splitPt (d := d) q h (fun i => ((tau' i : Fin (2 ^ J + 1)) : ℕ)) (fun _ => 0) z) /
          (midxFact α : ℝ)) *
          (∏ i : Fin q, psi (K * a i - (((tau' i : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
          (∏ i : Fin q, (a i - (((tau' i : Fin (2 ^ J + 1)) : ℕ) : ℝ) * h) ^ (al i))) =
      h ^ (r - q) *
        (∑ eta ∈ E, Theta eta *
          ∑ k : Fin q → Fin (2 ^ J),
            (∏ i : Fin q, vTent h ((k i : ℕ)) (a i)) *
              coefA (d := d) q h
                (fun w : Fin d → ℝ => partialDeriv f α w / (midxFact α : ℝ))
                al eta (fun i : Fin q => ((k i : ℕ))) z) := by
  /- @proof-region region.target-node.session.8b92b631205d95ce begin -/
  intro d q hqd J hJ α f r b0 a ha0 ha1 hal hr
  classical
  set h : ℝ := (((2 : ℝ) ^ J))⁻¹ with hh
  let al : Fin q → ℕ := fun i => α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩
  let E : Finset (Fin q → ℕ) :=
    (Finset.univ : Finset (Fin q → Fin 2)).image (fun m i => ((m i : Fin 2) : ℕ))
  let cl : (Fin q → ℝ) → Fin q → ℝ := fun z i => max 0 (min 1 (z i))
  let kk : (Fin q → ℝ) → Fin q → ℕ := fun z i => ⌊((2 : ℝ) ^ J) * cl z i⌋₊
  let tt : (Fin q → ℝ) → Fin q → ℝ :=
    fun z i => ((2 : ℝ) ^ J) * cl z i - ((kk z i : ℕ) : ℝ)
  let Psi : (Fin q → ℝ) → (Fin q → Fin 2) → ℝ := fun z ν =>
    ∏ i : Fin q,
      psi (tt z i - ((ν i : Fin 2) : ℝ)) *
        (cl z i - (((kk z i : ℕ) : ℝ) + ((ν i : Fin 2) : ℝ)) * h) ^ (al i)
  let V : (Fin q → ℝ) → ℝ := fun z => ∏ i : Fin q, vTent h (kk z i) (cl z i)
  let Theta : (Fin q → ℕ) → (Fin q → ℝ) → ℝ := fun η z =>
    if V z = 0 then 0 else
      (-1 : ℝ) ^ (∑ i : Fin q, al i * kk z i) * ((2 : ℝ) ^ q)⁻¹ * (h ^ (r - q))⁻¹ *
        ((∑ ν : Fin q → Fin 2,
          (-1 : ℝ) ^ (∑ i : Fin q, η i * (kk z i + ((ν i : Fin 2) : ℕ))) * Psi z ν) / V z)
  have hαpos : ∀ i : Fin q, 1 ≤ α ⟨(i : ℕ), lt_of_lt_of_le i.isLt hqd⟩ := hal
  have hhpos : 0 < h := by
    rw [hh]
    positivity
  have hpsi_nonneg : ∀ t : ℝ, 0 ≤ psi t := fun t => le_max_right _ _
  have hpsi_eq_zero : ∀ t : ℝ, psi t = 0 ↔ 1 ≤ |t| := by
    intro t
    simp only [psi, relu]
    constructor
    · intro h0
      by_contra hlt
      push_neg at hlt
      have hpos : 0 < max (1 - |t|) 0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      linarith
    · intro hge
      exact max_eq_right (by linarith)
  have hpsi_pos : ∀ t : ℝ, 0 < psi t ↔ |t| < 1 := by
    intro t
    simp only [psi, relu]
    constructor
    · intro h0
      by_contra hge
      push_neg at hge
      have hz : max (1 - |t|) 0 = 0 := max_eq_right (by linarith)
      linarith
    · intro hlt
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hvTent_pos : ∀ (k : ℕ) (y : ℝ),
      0 < vTent h k y ↔ |y - ((k : ℝ) + 1 / 2) * h| < h / 2 := by
    intro k y
    simp only [vTent]
    constructor
    · intro h0
      by_contra hge
      push_neg at hge
      have hz : max (h / 2 - |y - ((k : ℝ) + 1 / 2) * h|) 0 = 0 := max_eq_right (by linarith)
      linarith
    · intro hlt
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hvTent_formula : ∀ (k : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      vTent h k (((k : ℝ) + t) * h) = h * min t (1 - t) := by
    intro k t ht0 ht1
    have hmin : min t (1 - t) = 1 / 2 - |t - 1 / 2| := by
      rcases le_total t (1 / 2) with hle | hle
      · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]
        ring
    have habs : |((k : ℝ) + t) * h - ((k : ℝ) + 1 / 2) * h| = |t - 1 / 2| * h := by
      have h1 : ((k : ℝ) + t) * h - ((k : ℝ) + 1 / 2) * h = (t - 1 / 2) * h := by ring
      rw [h1, abs_mul, abs_of_pos hhpos]
    have hnonneg : 0 ≤ 1 / 2 - |t - 1 / 2| := by
      rw [← hmin]
      exact le_min ht0 (by linarith)
    simp only [vTent]
    rw [habs, hmin, max_eq_left (by nlinarith)]
    ring
  have hKpos : (0:ℝ) < (2:ℝ)^J := by positivity
  have hKh : ((2:ℝ)^J) * h = 1 := by
    rw [hh]
    exact mul_inv_cancel₀ (ne_of_gt hKpos)
  have hcastK : ((2 ^ J : ℕ) : ℝ) = (2:ℝ)^J := by norm_cast
  have hclA' : ∀ i : Fin q, cl a i = a i := by
    intro i
    dsimp only [cl]
    rw [min_eq_right (ha1 i), max_eq_right (ha0 i)]
  have hsupp_lem : ∀ (x : ℝ) (m : ℕ), 0 ≤ x → |x - (m : ℝ)| < 1 →
      m = ⌊x⌋₊ ∨ m = ⌊x⌋₊ + 1 := by
    intro x m hx0 hlt
    have habs := abs_lt.mp hlt
    have hf0 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
    have hf1 : x < ((⌊x⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one x
    have hle1 : m ≤ ⌊x⌋₊ + 1 := by
      have h : (m : ℝ) < ((⌊x⌋₊ + 2 : ℕ) : ℝ) := by
        push_cast
        linarith [habs.2, hf1]
      have h2 : m < ⌊x⌋₊ + 2 := by exact_mod_cast h
      omega
    have hge1 : ⌊x⌋₊ ≤ m := by
      have h : ((⌊x⌋₊ : ℕ) : ℝ) < (m : ℝ) + 1 := by linarith [habs.2, hf0]
      have h2 : ⌊x⌋₊ < m + 1 := by exact_mod_cast h
      omega
    omega
  have hvTent_range : ∀ (y : ℝ) (k : ℕ), 0 < vTent h k y →
      (k : ℝ) < (2 : ℝ) ^ J * y ∧ (2 : ℝ) ^ J * y < (k : ℝ) + 1 := by
    intro y k hk
    have habs0 := (hvTent_pos k y).mp hk
    have habs := abs_lt.mp habs0

    have h1 : ((k : ℝ) + 1 / 2) * h - h / 2 < y := by linarith [habs.1]
    have h2 : y < ((k : ℝ) + 1 / 2) * h + h / 2 := by linarith [habs.2]
    have h3 : ((k : ℝ) + 1 / 2) * h - h / 2 = (k : ℝ) * h := by ring
    have h4 : ((k : ℝ) + 1 / 2) * h + h / 2 = ((k : ℝ) + 1) * h := by ring
    rw [h3] at h1
    rw [h4] at h2
    constructor
    · nlinarith [h1, hKh, hKpos]
    · nlinarith [h2, hKh, hKpos]
  have hcl_tt : ∀ (z : Fin q → ℝ) (i : Fin q),
      cl z i = (((kk z i : ℕ) : ℝ) + tt z i) * h := by
    intro z i
    have h1 : (((kk z i : ℕ) : ℝ) + tt z i) = ((2 : ℝ) ^ J) * cl z i := by
      simp only [tt]
      ring
    rw [h1, mul_comm ((2 : ℝ) ^ J) (cl z i), mul_assoc, hKh, mul_one]
  have hTheta_zero : ∀ (η : Fin q → ℕ) (z : Fin q → ℝ), V z = 0 → Theta η z = 0 := by
    intro η z hV0
    simp only [Theta, if_pos hV0]
  have hpsi_supp : ∀ (a : ℝ) (m : ℕ), 0 ≤ a →
      psi (((2 : ℝ) ^ J) * a - (m : ℝ)) ≠ 0 →
        m = ⌊((2 : ℝ) ^ J) * a⌋₊ ∨ m = ⌊((2 : ℝ) ^ J) * a⌋₊ + 1 := by
    intro a m ha0 hne
    have hpos : 0 < psi (((2 : ℝ) ^ J) * a - (m : ℝ)) :=
      lt_of_le_of_ne (hpsi_nonneg _) (Ne.symm hne)
    have hlt : |((2 : ℝ) ^ J) * a - (m : ℝ)| < 1 := (hpsi_pos _).mp hpos
    exact hsupp_lem _ m (mul_nonneg (le_of_lt hKpos) ha0) hlt
  have htt_mem : ∀ (z : Fin q → ℝ) (i : Fin q), 0 ≤ tt z i ∧ tt z i < 1 := by
    intro z i
    have hk0 : ((kk z i : ℕ) : ℝ) ≤ ((2 : ℝ) ^ J) * cl z i := Nat.floor_le (by positivity)
    have hk1 : ((2 : ℝ) ^ J) * cl z i < ((kk z i : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    simp only [tt]
    constructor <;> linarith
  have hvTent_k_eq : ∀ (y : ℝ) (k : ℕ), 0 < vTent h k y →
      k = ⌊((2 : ℝ) ^ J) * y⌋₊ := by
    intro y k hk
    have hr := hvTent_range y k hk
    have hfl_le : ((⌊((2 : ℝ) ^ J) * y⌋₊ : ℕ) : ℝ) ≤ ((2 : ℝ) ^ J) * y :=
      Nat.floor_le (by linarith [hr.1])
    have hfl_lt : ((2 : ℝ) ^ J) * y < ((⌊((2 : ℝ) ^ J) * y⌋₊ : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h3 : ((k + 1 : ℕ) : ℝ) ≤ ((⌊((2 : ℝ) ^ J) * y⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at h3
      linarith [hr.2, hfl_le, h3]
    · have h3 : ((⌊((2 : ℝ) ^ J) * y⌋₊ + 1 : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at h3
      linarith [hr.1, hfl_lt, h3]
  have htau_supp : ∀ (τ' : Fin q → Fin (2 ^ J + 1)) (i : Fin q),
      psi (((2 : ℝ) ^ J) * a i -
          (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ)) ≠ 0 →
        ((τ' i : Fin (2 ^ J + 1)) : ℕ) = kk a i ∨
          ((τ' i : Fin (2 ^ J + 1)) : ℕ) = kk a i + 1 := by
    intro τ' i hne
    have h0 : 0 ≤ a i := by
      rw [← hclA' i]
      exact le_max_left _ _
    have hs := hpsi_supp (a i) ((τ' i : Fin (2 ^ J + 1)) : ℕ) h0 hne
    have hkk : kk a i = ⌊((2 : ℝ) ^ J) * a i⌋₊ := by
      simp only [kk, hclA' i]
    rw [hkk]
    exact hs
  have hkk_lt : ∀ (z : Fin q → ℝ), V z ≠ 0 → ∀ i : Fin q, kk z i < 2 ^ J := by
    intro z hV i
    have hfac : 0 < vTent h (kk z i) (cl z i) := by
      rcases lt_or_ge 0 (vTent h (kk z i) (cl z i)) with hlt0 | hle0
      · exact hlt0
      · have hz : vTent h (kk z i) (cl z i) = 0 := le_antisymm hle0 (le_max_right _ _)
        exact absurd (Finset.prod_eq_zero (Finset.mem_univ i) hz) hV
    have hr := hvTent_range (cl z i) (kk z i) hfac
    have hcl1 : cl z i ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h1 : ((kk z i : ℕ) : ℝ) < (2 : ℝ) ^ J := by
      have h2 : (2 : ℝ) ^ J * cl z i ≤ (2 : ℝ) ^ J * 1 :=
        mul_le_mul_of_nonneg_left hcl1 (le_of_lt hKpos)
      linarith [hr.1, h2]
    have hcast : ((kk z i : ℕ) : ℝ) < ((2 ^ J : ℕ) : ℝ) := by
      rw [hcastK]
      exact h1
    exact_mod_cast hcast
  have hkk_succ_lt : ∀ (z : Fin q → ℝ), V z ≠ 0 → ∀ i : Fin q, kk z i + 1 < 2 ^ J + 1 := by
    intro z hV i
    have := hkk_lt z hV i
    omega
  have hV_zero_fac : ∀ (z : Fin q → ℝ), V z = 0 →
      ∃ i : Fin q, vTent h (kk z i) (cl z i) = 0 := by
    intro z hV
    by_contra hcon
    push_neg at hcon
    have h1 : (∏ j ∈ (Finset.univ : Finset (Fin q)), vTent h (kk z j) (cl z j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hcon i)
    exact h1 hV
  have hsum_single : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (x0 : ι),
      (∀ i, i ≠ x0 → f i = 0) → ∑ i, f i = f x0 := by
    intro ι _ _ f x0 hf
    have h1 : (∑ i, f i) = ∑ i, (if i = x0 then f x0 else (0 : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = x0
      · rw [if_pos hi, hi]
      · rw [if_neg hi]
        exact hf i hi
    rw [h1]
    simp

  have hvT_grid : ∀ (z : Fin q → ℝ) (i : Fin q), vTent h (kk z i) (cl z i) = 0 →
      tt z i = 0 := by
    intro z i hz
    have h0 : 0 ≤ tt z i := (htt_mem z i).1
    have h1 : tt z i < 1 := (htt_mem z i).2
    have hvT : vTent h (kk z i) (cl z i) = h * min (tt z i) (1 - tt z i) := by
      have h2 := hvTent_formula (kk z i) (tt z i) h0 (le_of_lt h1)
      rw [← hcl_tt z i] at h2
      exact h2
    rw [hvT] at hz
    have hmin0 : min (tt z i) (1 - tt z i) = 0 := by
      rcases mul_eq_zero.mp hz with h2 | h2
      · exact absurd h2 (ne_of_gt hhpos)
      · exact h2
    by_cases hle : tt z i ≤ 1 - tt z i
    · rw [min_eq_left hle] at hmin0
      exact hmin0
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hle))] at hmin0
      linarith


  have htau_shift : ∀ (z : Fin q → ℝ) (τ' : Fin q → Fin (2 ^ J + 1)),
      (∀ i : Fin q, ((τ' i : Fin (2 ^ J + 1)) : ℕ) = kk z i ∨
        ((τ' i : Fin (2 ^ J + 1)) : ℕ) = kk z i + 1) →
        ∃ ν : Fin q → Fin 2, ∀ i : Fin q,
          ((τ' i : Fin (2 ^ J + 1)) : ℕ) = kk z i + ((ν i : Fin 2) : ℕ) := by
    intro z τ' hsupp
    refine ⟨fun i => if ((τ' i : Fin (2 ^ J + 1)) : ℕ) = kk z i then ⟨0, by omega⟩
      else ⟨1, by omega⟩, ?_⟩
    intro i
    simp only []
    by_cases hc : ((τ' i : Fin (2 ^ J + 1)) : ℕ) = kk z i
    · rw [if_pos hc]
      show ((τ' i : Fin (2 ^ J + 1)) : ℕ) = kk z i + 0
      omega
    · rw [if_neg hc]
      show ((τ' i : Fin (2 ^ J + 1)) : ℕ) = kk z i + 1
      rcases hsupp i with h1 | h1
      · exact absurd h1 hc
      · exact h1
  have hint_diff : ∀ (m n : ℕ), m ≠ n → (1 : ℝ) ≤ |((m : ℝ)) - ((n : ℝ))| := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hgt | hgt
    · have h1 : ((m : ℝ)) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h1 : ((n : ℝ)) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hgrid_ka : ∀ (i : Fin q), tt a i = 0 →
      ((2 : ℝ) ^ J) * a i = ((kk a i : ℕ) : ℝ) := by
    intro i htt0
    have h1 := hcl_tt a i
    rw [htt0, add_zero] at h1
    have ha : a i = ((kk a i : ℕ) : ℝ) * h := by
      rw [← hclA' i, h1]
    rw [ha, mul_comm ((2 : ℝ) ^ J) ((((kk a i : ℕ)) : ℝ) * h), mul_assoc,
      mul_comm h ((2 : ℝ) ^ J), hKh, mul_one]
  have hkill_tau : ∀ (τ' : Fin q → Fin (2 ^ J + 1)) (i : Fin q),
      ((τ' i : Fin (2 ^ J + 1)) : ℕ) ≠ kk a i →
        ((τ' i : Fin (2 ^ J + 1)) : ℕ) ≠ kk a i + 1 →
          psi (((2 : ℝ) ^ J) * a i -
            (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ)) = 0 := by
    intro τ' i h1 h2
    by_contra hne
    rcases htau_supp τ' i hne with h | h
    · exact h1 h
    · exact h2 h
  have hkill_tent : ∀ (z : Fin q → ℝ) (k : Fin q → Fin (2 ^ J)) (i : Fin q),
      ((k i : ℕ)) ≠ kk z i → (∏ j : Fin q, vTent h ((k j : ℕ)) (cl z j)) = 0 := by
    intro z k i hne
    have hz : vTent h ((k i : ℕ)) (cl z i) = 0 := by
      rcases lt_or_ge 0 (vTent h ((k i : ℕ)) (cl z i)) with hlt0 | hle0
      · exact absurd (hvTent_k_eq (cl z i) ((k i : ℕ)) hlt0) hne
      · exact le_antisymm hle0 (le_max_right _ _)
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz
  have hk_collapse : ∀ (z : Fin q → ℝ) (hV : V z ≠ 0)
      (F : (Fin q → Fin (2 ^ J)) → ℝ),

      (∑ k : Fin q → Fin (2 ^ J), (∏ i : Fin q, vTent h ((k i : ℕ)) (cl z i)) * F k)
        = (∏ i : Fin q, vTent h (kk z i) (cl z i)) *
            F (fun i => ⟨kk z i, hkk_lt z hV i⟩) := by
    intro z hV F
    have hkey : ∀ k : Fin q → Fin (2 ^ J),
        k ≠ (fun i => ⟨kk z i, hkk_lt z hV i⟩) →
          (∏ i : Fin q, vTent h ((k i : ℕ)) (cl z i)) * F k = 0 := by
      intro k hk
      have hne : ∃ i : Fin q, k i ≠ (fun i => ⟨kk z i, hkk_lt z hV i⟩) i := by
        by_contra h
        push_neg at h
        exact hk (funext h)
      obtain ⟨i, hi⟩ := hne
      have hval : ((k i : ℕ)) ≠ kk z i := by
        intro hh
        apply hi
        apply Fin.ext
        exact hh
      rw [hkill_tent z k i hval, zero_mul]
    exact hsum_single (fun k => (∏ i : Fin q, vTent h ((k i : ℕ)) (cl z i)) * F k)
      (fun i => ⟨kk z i, hkk_lt z hV i⟩) hkey
  have hk_collapse_A : ∀ (hV : V a ≠ 0)
      (F : (Fin q → Fin (2 ^ J)) → ℝ),
      (∑ k : Fin q → Fin (2 ^ J),
          (∏ i : Fin q, vTent h ((k i : ℕ)) (a i)) * F k)
        = (∏ i : Fin q, vTent h (kk a i) (a i)) *
            F (fun i => ⟨kk a i, hkk_lt a hV i⟩) := by
    intro hV F
    have hkey : ∀ k : Fin q → Fin (2 ^ J),
        (∏ i : Fin q, vTent h ((k i : ℕ)) (a i))
          = (∏ i : Fin q, vTent h ((k i : ℕ)) (cl a i)) := by
      intro k
      apply Finset.prod_congr rfl
      intro i _
      rw [hclA' i]
    have hkey2 : (∏ i : Fin q, vTent h (kk a i) (a i))
          = (∏ i : Fin q, vTent h (kk a i) (cl a i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hclA' i]
    have hsum_eq : (∑ k : Fin q → Fin (2 ^ J),
          (∏ i : Fin q, vTent h ((k i : ℕ)) (a i)) * F k)
        = (∑ k : Fin q → Fin (2 ^ J),
          (∏ i : Fin q, vTent h ((k i : ℕ)) (cl a i)) * F k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hkey k]
    rw [hsum_eq, hk_collapse a hV F, hkey2]



  have hV_zero_of_tt0 : ∀ (z : Fin q → ℝ) (i : Fin q), tt z i = 0 → V z = 0 := by
    intro z i hti
    have hvT : vTent h (kk z i) (cl z i) = h * min (tt z i) (1 - tt z i) := by
      have h2 := hvTent_formula (kk z i) (tt z i) (htt_mem z i).1 (le_of_lt (htt_mem z i).2)
      rw [← hcl_tt z i] at h2
      exact h2
    have hz : vTent h (kk z i) (cl z i) = 0 := by
      rw [hvT, hti]
      simp
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz
  have hV_zero_iff : ∀ (z : Fin q → ℝ), V z = 0 ↔ ∃ i : Fin q, tt z i = 0 := by
    intro z
    constructor
    · intro hV
      obtain ⟨i, hi⟩ := hV_zero_fac z hV
      exact ⟨i, hvT_grid z i hi⟩
    · rintro ⟨i, hi⟩
      exact hV_zero_of_tt0 z i hi
  have hStep1 : ∀ (z : Fin q → ℝ) (hz : ∀ i : Fin q, cl z i = z i) (ν : Fin q → Fin 2),
      (∏ i : Fin q, psi (((2 : ℝ) ^ J) * z i -
          (((kk z i + ((ν i : Fin 2) : ℕ) : ℕ)) : ℝ))) *
        (∏ i : Fin q,
          (z i - (((kk z i + ((ν i : Fin 2) : ℕ) : ℕ)) : ℝ) * h) ^ (al i))
      = Psi z ν := by
    intro z hz ν
    rw [← Finset.prod_mul_distrib]
    simp only [Psi]
    apply Finset.prod_congr rfl
    intro i _
    have hcast : (((kk z i + ((ν i : Fin 2) : ℕ) : ℕ)) : ℝ)
        = ((kk z i : ℕ) : ℝ) + ((ν i : Fin 2) : ℝ) := by
      push_cast
      ring
    rw [hcast]
    have h1 : ((2 : ℝ) ^ J) * z i - (((kk z i : ℕ) : ℝ) + ((ν i : Fin 2) : ℝ))
        = tt z i - ((ν i : Fin 2) : ℝ) := by
      simp only [tt]
      rw [← hz i]
      ring
    have h2 : z i - (((kk z i : ℕ) : ℝ) + ((ν i : Fin 2) : ℝ)) * h
        = cl z i - (((kk z i : ℕ) : ℝ) + ((ν i : Fin 2) : ℝ)) * h := by
      rw [← hz i]
    rw [h1, h2]
  have hStep1_zero : ∀ (τ' : Fin q → Fin (2 ^ J + 1)),
      (∃ i : Fin q, ((τ' i : Fin (2 ^ J + 1)) : ℕ) ≠ kk a i ∧
        ((τ' i : Fin (2 ^ J + 1)) : ℕ) ≠ kk a i + 1) →
        (∏ i : Fin q, psi (((2 : ℝ) ^ J) * a i -
          (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ))) = 0 := by
    intro τ' h
    obtain ⟨i, h1, h2⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hkill_tau τ' i h1 h2)
  have hknu_inj : ∀ (z : Fin q → ℝ) (ν ν' : Fin q → Fin 2),
      (∀ i : Fin q, kk z i + ((ν i : Fin 2) : ℕ) = kk z i + ((ν' i : Fin 2) : ℕ)) →
        ν = ν' := by
    intro z ν ν' h
    funext i
    have h2 : ((ν i : Fin 2) : ℕ) = ((ν' i : Fin 2) : ℕ) := by
      have := h i
      omega
    exact Fin.ext h2

  have hper : ∀ b : Fin (d - q) → Fin (2 ^ J + 1),
      (∑ τ' : Fin q → Fin (2 ^ J + 1),
        (partialDeriv f α (splitPt q h (fun i => ((τ' i : Fin (2 ^ J + 1)) : ℕ)) (fun _ => 0)
            (fun j => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J))) /
          (midxFact α : ℝ)) *
          (∏ i : Fin q, psi (((2 : ℝ) ^ J) * a i -
            (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ))) *
          (∏ i : Fin q,
            (a i - (((τ' i : Fin (2 ^ J + 1)) : ℕ) : ℝ) * h) ^ (al i))) =
        h ^ (r - q) * (∑ η ∈ E, Theta η a *
          ∑ k : Fin q → Fin (2 ^ J),
            (∏ i : Fin q, vTent h ((k i : ℕ)) (a i)) *
              coefA (d := d) q h (fun w : Fin d → ℝ => partialDeriv f α w / (midxFact α : ℝ))
                al η (fun i : Fin q => ((k i : ℕ)))
                (fun j : Fin (d - q) => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ) ^ J))) := by
    intro b
    let z : Fin (d - q) → ℝ := fun j => (((b j : Fin (2 ^ J + 1)) : ℕ) : ℝ) / ((2 : ℝ)^J)
    let g : (Fin d → ℝ) → ℝ := fun w => partialDeriv f α w / (midxFact α : ℝ)
    let wt : (Fin q → Fin (2^J+1)) → ℝ := fun τ =>
      g (splitPt q h (fun i => (τ i : ℕ)) (fun _ => 0) z) *
        (∏ i : Fin q, psi ((2:ℝ)^J * a i - (τ i : ℝ))) *
        (∏ i : Fin q, (a i - (τ i : ℝ)*h)^(al i))
    change (∑ τ, wt τ) = h^(r-q) * ∑ η ∈ E, Theta η a *
      ∑ k : Fin q → Fin (2^J), (∏ i : Fin q, vTent h (k i : ℕ) (a i)) *
        coefA q h g al η (fun i => (k i : ℕ)) z
    by_cases hV : V a = 0
    · have hzero : ∀ τ, wt τ = 0 := by
        intro τ
        obtain ⟨i, hi⟩ := (hV_zero_iff a).mp hV
        have hgrid := hgrid_ka i hi
        by_cases he : (τ i : ℕ) = kk a i
        · have ha : a i - (τ i : ℝ)*h = 0 := by
            have heR : (τ i : ℝ) = (kk a i : ℝ) := by exact_mod_cast he
            have h1 := hcl_tt a i
            rw [hi, add_zero, hclA' i] at h1
            rw [heR, h1]
            ring
          have hp : 0 < al i := hαpos i
          dsimp only [wt]
          have hz : (∏ j : Fin q, (a j - (τ j : ℝ)*h)^(al j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ha]; exact zero_pow (by omega))
          rw [hz, mul_zero]
        · have hp : psi ((2:ℝ)^J * a i - (τ i : ℝ)) = 0 := by
            apply (hpsi_eq_zero _).2
            rw [hgrid]
            exact hint_diff (kk a i) (τ i : ℕ) (Ne.symm he)
          dsimp only [wt]
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hp, mul_zero, zero_mul]
      simp_rw [hzero]
      simp only [Finset.sum_const_zero, hTheta_zero _ _ hV, zero_mul, mul_zero]
    · let τν : (Fin q → Fin 2) → (Fin q → Fin (2^J+1)) :=
        fun ν i => ⟨kk a i + (ν i : ℕ), by have := hkk_succ_lt a hV i; have := (ν i).isLt; omega⟩
      have hτinj : Function.Injective τν := by
        intro ν μ he
        apply hknu_inj a ν μ
        intro i
        exact congrArg (fun t : Fin q → Fin (2^J+1) => (t i : ℕ)) he
      have hpt : ∀ ν, splitPt (d:=d) q h (fun i => (τν ν i : ℕ)) (fun _ => 0) z =
          splitPt q h (kk a) (fun i => (ν i : ℕ)) z := by
        intro ν
        funext i
        simp only [splitPt]
        split_ifs <;> simp [τν, Nat.cast_add]
      have hwt : ∀ ν, wt (τν ν) = g (splitPt q h (kk a) (fun i => (ν i : ℕ)) z) * Psi a ν := by
        intro ν
        dsimp only [wt]
        rw [hpt]
        rw [mul_assoc, hStep1 a (fun i => hclA' i) ν]
      have hoff : ∀ τ, τ ∉ (Finset.univ.image τν) → wt τ = 0 := by
        intro τ hn
        have hb : ∃ i, (τ i : ℕ) ≠ kk a i ∧ (τ i : ℕ) ≠ kk a i + 1 := by
          by_contra hc
          push_neg at hc
          have hs : ∀ i, (τ i : ℕ) = kk a i ∨ (τ i : ℕ) = kk a i + 1 := by
            intro i
            by_cases he : (τ i : ℕ) = kk a i
            · exact Or.inl he
            · exact Or.inr (hc i he)
          obtain ⟨ν, hν⟩ := htau_shift a τ hs
          apply hn
          apply Finset.mem_image.mpr
          refine ⟨ν, Finset.mem_univ _, ?_⟩
          funext i
          apply Fin.ext
          exact (hν i).symm
        dsimp only [wt]
        rw [hStep1_zero τ hb, mul_zero, zero_mul]
      have hsumgrid : (∑ τ, wt τ) = ∑ ν : Fin q → Fin 2,
          g (splitPt q h (kk a) (fun i => (ν i : ℕ)) z) * Psi a ν := by
        calc (∑ τ, wt τ) = ∑ τ ∈ Finset.univ.image τν, wt τ := by
              symm
              apply Finset.sum_subset (Finset.subset_univ _)
              intro τ _ hn
              exact hoff τ hn
          _ = ∑ ν : Fin q → Fin 2, wt (τν ν) := by
              rw [Finset.sum_image]
              intro ν _ μ _ he
              exact hτinj he
          _ = _ := Finset.sum_congr rfl (fun ν _ => hwt ν)
      rw [hsumgrid]
      have hVa : (∏ i : Fin q, vTent h (kk a i) (a i)) = V a := by
        dsimp only [V]
        apply Finset.prod_congr rfl
        intro i _
        rw [hclA' i]
      have hcollapsed : ∀ η : Fin q → ℕ,
          (∑ k : Fin q → Fin (2^J), (∏ i : Fin q, vTent h (k i : ℕ) (a i)) *
            coefA q h g al η (fun i => (k i : ℕ)) z) =
          V a * coefA q h g al η (kk a) z := by
        intro η
        calc _ = (∏ i : Fin q, vTent h (kk a i) (a i)) * coefA q h g al η (kk a) z :=
                hk_collapse_A hV _
          _ = _ := by rw [hVa]
      simp_rw [hcollapsed]
      have hE_sum : (∑ η ∈ E, Theta η a * (V a * coefA q h g al η (kk a) z)) =
          ∑ η : Fin q → Fin 2, Theta (fun i => (η i : ℕ)) a *
            (V a * coefA q h g al (fun i => (η i : ℕ)) (kk a) z) := by
        dsimp only [E]
        rw [Finset.sum_image]
        intro η _ ε _ he
        funext i
        apply Fin.ext
        exact congrFun he i
      rw [hE_sum]
      simpa only [Theta, if_neg hV, coefA] using
        (Statlib.Imported.statopia_math_node_33224146_a256594f q (kk a) al h (V a) (r-q) (Psi a)
          (fun ν => g (splitPt q h (kk a) (fun i => (ν i : ℕ)) z)) hV (ne_of_gt hhpos)).symm
  simpa only [Theta, Psi, V, kk, tt, al, E, hh, hclA'] using hper b0
  /- @proof-region region.target-node.session.8b92b631205d95ce end -/

end Statlib.Imported
end

