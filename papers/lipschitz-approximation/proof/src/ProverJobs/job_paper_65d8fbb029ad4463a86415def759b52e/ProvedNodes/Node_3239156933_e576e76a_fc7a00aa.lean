import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2145055476_95972b8d_c6587181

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
theorem statopia_math_node_3239156933_e576e76a : ∀ (s : ℝ) (hs : 3 / 2 < s)
    (f : (Fin 1 → ℝ) → ℝ) (hf : f ∈ HolderClass 1 s 1)
    (J : ℕ) (hJ : 1 ≤ J),
    let K : ℕ := 2 ^ J
    let h : ℝ := 1 / (K : ℝ)
    let sbar : ℝ := min (s - 1) 1
    let a : ℕ → ℝ :=
      fun k => partialDeriv f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => (k : ℝ) * h)
    let Delta : ℕ → ℝ := fun k => a k - a (k + 1)
    let t : ℕ → ℝ → ℝ := fun k x => (x - (k : ℝ) * h) / h
    let H : ℕ → ℝ → ℝ := fun m x => relu (1 - |x - (m : ℝ) * h| / h)
    let Hpar : ℕ → ℝ → ℝ := fun gamma x =>
      ∑ m ∈ Finset.range (K + 1), if m % 2 = gamma then H m x else 0
    let R : ℝ → ℝ := fun x => max (Hpar 0 x) (Hpar 1 x)
    let P : ℝ → ℝ := fun x => ∑ k ∈ Finset.range K, relu (Delta k) * vTent h k x
    let N : ℝ → ℝ := fun x => ∑ k ∈ Finset.range K, relu (-(Delta k)) * vTent h k x
    (∀ k ∈ Finset.range K, ∀ x : ℝ, (k : ℝ) * h ≤ x → x ≤ ((k : ℝ) + 1) * h →
        TKalpha K f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => x)
          = h * Delta k * (t k x * (1 - t k x)))
      ∧ (∀ k ∈ Finset.range K, ∀ x : ℝ, (k : ℝ) * h ≤ x → x ≤ ((k : ℝ) + 1) * h →
        TKr 1 K f (fun _ : Fin 1 => x) = h * Delta k * (t k x * (1 - t k x)))
      ∧ (∀ k ∈ Finset.range K, ∀ x : ℝ, (k : ℝ) * h ≤ x → x ≤ ((k : ℝ) + 1) * h →
        vTent h k x * R x = h * (t k x * (1 - t k x)))
      ∧ (∀ x : ℝ, 0 ≤ x → x ≤ 1 → TKr 1 K f (fun _ : Fin 1 => x) = (P x - N x) * R x)
      ∧ (∀ k ∈ Finset.range K, |Delta k| ≤ h ^ sbar)
      ∧ ((∑ k ∈ Finset.range K, |Delta k| ^ 2) ≤ (K : ℝ) * h ^ (2 * sbar))
      ∧ ((K : ℝ) * h ^ (2 * sbar) = h ^ (2 * sbar - 1))
      ∧ (h ^ (2 * sbar - 1) ≤ 1) := by
  /- @proof-region region.target-node.session.9a899f1a553d6c66 begin -/
  intro s hs f hf J hJ
  have _diag_marker : (0 : ℝ) < 1 := by norm_num
  let K : ℕ := 2 ^ J
  let h : ℝ := 1 / (K : ℝ)
  let sbar : ℝ := min (s - 1) 1
  let a : ℕ → ℝ := fun k => partialDeriv f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => (k : ℝ) * h)
  let Delta : ℕ → ℝ := fun k => a k - a (k + 1)
  let t : ℕ → ℝ → ℝ := fun k x => (x - (k : ℝ) * h) / h
  let V : ℕ → ℝ → ℝ := fun k x =>
      relu (h / 2 - relu (x - ((k : ℝ) + 1 / 2) * h) - relu (((k : ℝ) + 1 / 2) * h - x))
  let Hm : ℕ → ℝ → ℝ := fun m x => relu (1 - (|x - (m : ℝ) * h|) / h)
  let Hpar : ℕ → ℝ → ℝ := fun gamma x =>
      ∑ m ∈ (Finset.range (K + 1)).filter (fun m => m % 2 = gamma), Hm m x
  let R : ℝ → ℝ := fun x => max (Hpar 0 x) (Hpar 1 x)
  let P : ℝ → ℝ := fun x => ∑ k ∈ Finset.range K, relu (Delta k) * V k x
  let N : ℝ → ℝ := fun x => ∑ k ∈ Finset.range K, relu (-(Delta k)) * V k x
  dsimp only
  have hrelu : ∀ a : ℝ, relu a + relu (-a) = |a| := by
    intro a
    simp only [relu, max_def]
    rcases lt_trichotomy a 0 with h | h | h
    · rw [if_pos h.le, if_neg (by linarith), abs_of_neg h]; ring
    · subst h; norm_num
    · rw [if_neg (by linarith), if_pos (by linarith), abs_of_pos h]; ring
  have hVeq : ∀ (k : ℕ) (x : ℝ), vTent ((1:ℝ) / ((2 ^ J : ℕ) : ℝ)) k x = V k x := by
    intro k x
    show max (h / 2 - |x - ((k:ℝ)+1/2)*h|) 0 = relu (h / 2 - relu (x - ((k:ℝ)+1/2)*h) - relu (((k:ℝ)+1/2)*h - x))
    rw [show ((k:ℝ)+1/2)*h - x = -(x - ((k:ℝ)+1/2)*h) from by ring,
        show h / 2 - relu (x - ((k:ℝ)+1/2)*h) - relu (-(x - ((k:ℝ)+1/2)*h)) = h / 2 - |x - ((k:ℝ)+1/2)*h| from by
          have hh := hrelu (x - ((k:ℝ)+1/2)*h)
          linarith]
    rfl
  simp only [hVeq, ← Finset.sum_filter]
  have hA3 : ∀ (k : ℕ), k < K → ∀ x : ℝ, (k : ℝ) * h ≤ x → x ≤ ((k : ℝ) + 1) * h →
      TKalpha K f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => x) = h * Delta k * (t k x * (1 - t k x)) := by
    intro k hk x hx1 hx2
    unfold TKalpha
    unfold PsiK monomial gridPt midxFact
    simp only [Fin.prod_univ_one, Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    show (∑ τ : Fin 1 → Fin (K + 1), partialDeriv f (fun _ : Fin 1 => 1) (fun j => ((τ j : ℕ) : ℝ) / (K : ℝ)) * psi ((K : ℝ) * x - ((τ 0 : ℕ) : ℝ)) * (x - ((τ 0 : ℕ) : ℝ) / (K : ℝ))) = h * Delta k * (t k x * (1 - t k x))
    rw [Fintype.sum_equiv
      (⟨fun (τ : Fin 1 → Fin (K + 1)) => τ 0, fun (i : Fin (K + 1)) => fun _ => i,
        fun τ => by funext j; fin_cases j; rfl, fun i => rfl⟩ : (Fin 1 → Fin (K + 1)) ≃ Fin (K + 1))
      (fun τ : Fin 1 → Fin (K + 1) => partialDeriv f (fun _ : Fin 1 => 1) (fun j => ((τ j : ℕ) : ℝ) / (K : ℝ)) * psi ((K : ℝ) * x - ((τ 0 : ℕ) : ℝ)) * (x - ((τ 0 : ℕ) : ℝ) / (K : ℝ)))
      (fun i : Fin (K + 1) => partialDeriv f (fun _ : Fin 1 => 1) (fun j => ((i : ℕ) : ℝ) / (K : ℝ)) * psi ((K : ℝ) * x - ((i : ℕ) : ℝ)) * (x - ((i : ℕ) : ℝ) / (K : ℝ)))
      (fun τ => by
        show partialDeriv f (fun _ : Fin 1 => 1) (fun j => ((τ j : ℕ) : ℝ) / (K : ℝ)) * psi ((K : ℝ) * x - ((τ 0 : ℕ) : ℝ)) * (x - ((τ 0 : ℕ) : ℝ) / (K : ℝ)) = partialDeriv f (fun _ : Fin 1 => 1) (fun j => ((τ 0 : ℕ) : ℝ) / (K : ℝ)) * psi ((K : ℝ) * x - ((τ 0 : ℕ) : ℝ)) * (x - ((τ 0 : ℕ) : ℝ) / (K : ℝ))
        rw [show (fun j : Fin 1 => ((τ j : ℕ) : ℝ) / (K : ℝ)) = (fun j : Fin 1 => ((τ 0 : ℕ) : ℝ) / (K : ℝ)) from by funext j; fin_cases j; rfl])]
    have hKpos : (0:ℝ) < (K:ℝ) := by
      have hKJ : (0:ℕ) < K := by show (0:ℕ) < 2 ^ J; exact pow_pos (by norm_num) J
      exact_mod_cast hKJ
    have hKh : (K:ℝ) * h = 1 := by
      show (K:ℝ) * (1 / (K:ℝ)) = 1
      rw [mul_one_div, div_self (ne_of_gt hKpos)]
    have hKx_low : (k:ℝ) ≤ (K:ℝ) * x := by
      have h1 := mul_le_mul_of_nonneg_left hx1 hKpos.le
      rwa [show (K:ℝ) * ((k:ℝ) * h) = (k:ℝ) from by
        have e : (K:ℝ) * ((k:ℝ) * h) = (k:ℝ) * ((K:ℝ) * h) := by ring
        rw [e, hKh, mul_one]] at h1
    have hKx_high : (K:ℝ) * x ≤ (k:ℝ) + 1 := by
      have h1 := mul_le_mul_of_nonneg_left hx2 hKpos.le
      rwa [show (K:ℝ) * (((k:ℝ) + 1) * h) = (k:ℝ) + 1 from by
        have e : (K:ℝ) * (((k:ℝ) + 1) * h) = ((k:ℝ) + 1) * ((K:ℝ) * h) := by ring
        rw [e, hKh, mul_one]] at h1
    have hpsi0 : ∀ t : ℝ, |t| ≥ 1 → psi t = 0 := by
      intro t ht
      show relu (1 - |t|) = 0
      have h1 : 1 - |t| ≤ 0 := by linarith
      show max (1 - |t|) 0 = 0
      exact le_antisymm (max_le h1 (le_refl 0)) (le_max_right _ _)
    have hzero : ∀ i : Fin (K + 1), (i : ℕ) ≠ k → (i : ℕ) ≠ k + 1 →
        partialDeriv f (fun _ : Fin 1 => 1) (fun j => ((i : ℕ) : ℝ) / (K : ℝ)) * psi ((K : ℝ) * x - ((i : ℕ) : ℝ)) * (x - ((i : ℕ) : ℝ) / (K : ℝ)) = 0 := by
      intro i hik hik1
      have hlt : (i : ℕ) < k ∨ k + 1 < (i : ℕ) := by omega
      have habs : |(K : ℝ) * x - ((i : ℕ) : ℝ)| ≥ 1 := by
        rcases hlt with hi | hi
        · have hle : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
            have h1 : (i : ℕ) + 1 ≤ k := hi
            exact_mod_cast h1
          rw [abs_of_nonneg (by linarith [hKx_low, hle])]
          linarith [hKx_low, hle]
        · have hge : (k : ℝ) + 2 ≤ ((i : ℕ) : ℝ) := by
            have h1 : k + 2 ≤ (i : ℕ) := by omega
            exact_mod_cast h1
          rw [abs_of_nonpos (by linarith [hKx_high, hge])]
          linarith [hKx_high, hge]
      have hpsi : psi ((K : ℝ) * x - ((i : ℕ) : ℝ)) = 0 := hpsi0 _ habs
      rw [hpsi, mul_zero, zero_mul]
    let gs : Fin (K + 1) → ℝ := fun i => partialDeriv f (fun _ : Fin 1 => 1) (fun j => ((i : ℕ) : ℝ) / (K : ℝ)) * psi ((K : ℝ) * x - ((i : ℕ) : ℝ)) * (x - ((i : ℕ) : ℝ) / (K : ℝ))
    change (∑ i : Fin (K + 1), gs i) = h * Delta k * (t k x * (1 - t k x))
    have hne : (⟨k, by omega⟩ : Fin (K + 1)) ≠ ⟨k + 1, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_mk] at hv
      omega
    have hsub : (∑ i ∈ ({⟨k, by omega⟩, ⟨k + 1, by omega⟩} : Finset (Fin (K + 1))), gs i) = ∑ i : Fin (K + 1), gs i := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      obtain ⟨hia, hib⟩ := hi
      exact hzero i (fun h => hia (Fin.ext h)) (fun h => hib (Fin.ext h))
    rw [← hsub, Finset.sum_pair hne]
    have hhpos : (0:ℝ) < h := by
      show (0:ℝ) < 1 / (K:ℝ)
      exact div_pos one_pos hKpos
    have hKx : (K:ℝ) * x * h = x := by
      rw [mul_comm (K:ℝ) x, mul_assoc, hKh, mul_one]
    have htt0 : 0 ≤ t k x := by
      show (0:ℝ) ≤ (x - (k:ℝ)*h)/h
      exact div_nonneg (by linarith [hx1]) hhpos.le
    have htt1 : t k x ≤ 1 := by
      show (x - (k:ℝ)*h)/h ≤ 1
      rw [div_le_one hhpos]
      have e2 : ((k:ℝ)+1)*h = (k:ℝ)*h + h := by ring
      linarith [hx2, e2]
    have hpsit : psi (t k x) = 1 - t k x := by
      show relu (1 - |t k x|) = 1 - t k x
      rw [abs_of_nonneg htt0]
      show max (1 - t k x) 0 = 1 - t k x
      exact le_antisymm (max_le (le_refl _) (by linarith)) (le_max_left _ _)
    have hkeq : (K:ℝ)*x - (k:ℝ) = t k x := by
      apply mul_right_cancel₀ (ne_of_gt hhpos)
      show ((K:ℝ)*x - (k:ℝ))*h = (x - (k:ℝ)*h)/h * h
      rw [sub_mul, hKx]
      field_simp
    have hgs_k : gs ⟨k, by omega⟩ = a k * (1 - t k x) * (t k x * h) := by
      show partialDeriv f (fun _ : Fin 1 => 1) (fun j => (k:ℝ)/(K:ℝ)) * psi ((K:ℝ)*x - (k:ℝ)) * (x - (k:ℝ)/(K:ℝ)) = a k * (1 - t k x) * (t k x * h)
      have harg : (fun j : Fin 1 => (k:ℝ)/(K:ℝ)) = (fun _ : Fin 1 => (k:ℝ)*h) := by
        funext j
        show (k:ℝ)/(K:ℝ) = (k:ℝ)*(1/(K:ℝ))
        rw [div_eq_mul_inv, one_div]
      have hxkeq : x - (k:ℝ)/(K:ℝ) = t k x * h := by
        have hfk : (k:ℝ)/(K:ℝ) = (k:ℝ)*h := by
          show (k:ℝ)/(K:ℝ) = (k:ℝ)*(1/(K:ℝ))
          rw [div_eq_mul_inv, one_div]
        rw [hfk]
        show x - (k:ℝ)*h = (x - (k:ℝ)*h)/h * h
        field_simp
      rw [harg, hkeq, hxkeq, hpsit, show a k = partialDeriv f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => (k:ℝ)*h) from rfl]
    rw [hgs_k]
    have hgs_k1 : gs ⟨k + 1, by omega⟩ = a (k + 1) * t k x * ((t k x - 1) * h) := by
      show partialDeriv f (fun _ : Fin 1 => 1) (fun j => ((k+1:ℕ):ℝ)/(K:ℝ)) * psi ((K:ℝ)*x - ((k+1:ℕ):ℝ)) * (x - ((k+1:ℕ):ℝ)/(K:ℝ)) = a (k + 1) * t k x * ((t k x - 1) * h)
      have harg : (fun j : Fin 1 => ((k+1:ℕ):ℝ)/(K:ℝ)) = (fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h) := by
        funext j
        show ((k+1:ℕ):ℝ)/(K:ℝ) = ((k+1:ℕ):ℝ)*(1/(K:ℝ))
        rw [div_eq_mul_inv, one_div]
      have hpsik1 : psi ((K:ℝ)*x - ((k+1:ℕ):ℝ)) = t k x := by
        have hk1eq : (K:ℝ)*x - ((k+1:ℕ):ℝ) = t k x - 1 := by
          rw [Nat.cast_add, Nat.cast_one]
          rw [show (K:ℝ)*x - ((k:ℝ)+1) = ((K:ℝ)*x - (k:ℝ)) - 1 from by ring]
          rw [hkeq]
        rw [hk1eq]
        show relu (1 - |t k x - 1|) = t k x
        have habs : |t k x - 1| = 1 - t k x := by
          rw [abs_of_nonpos (by linarith [htt1])]; ring
        rw [habs]
        show max (1 - (1 - t k x)) 0 = t k x
        rw [show (1:ℝ) - (1 - t k x) = t k x from by ring]
        exact le_antisymm (max_le (le_refl _) htt0) (le_max_left _ _)
      have hxkeq1 : x - ((k+1:ℕ):ℝ)/(K:ℝ) = (t k x - 1) * h := by
        have hfk1 : ((k+1:ℕ):ℝ)/(K:ℝ) = ((k+1:ℕ):ℝ)*h := by
          show ((k+1:ℕ):ℝ)/(K:ℝ) = ((k+1:ℕ):ℝ)*(1/(K:ℝ))
          rw [div_eq_mul_inv, one_div]
        rw [hfk1]
        have ht1exp : (t k x - 1) * h = (x - (k:ℝ)*h) - h := by
          show ((x - (k:ℝ)*h)/h - 1) * h = (x - (k:ℝ)*h) - h
          field_simp
        rw [ht1exp, Nat.cast_add, Nat.cast_one]
        ring
      rw [harg, hpsik1, hxkeq1, show a (k + 1) = partialDeriv f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h) from rfl]
    rw [hgs_k1, show Delta k = a k - a (k + 1) from rfl]
    ring
  have hA4 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∃ k : ℕ, k < K ∧ (k:ℝ) * h ≤ x ∧ x ≤ ((k:ℝ) + 1) * h ∧
        TKr 1 K f (fun _ : Fin 1 => x) = h * Delta k * (t k x * (1 - t k x)) := by
    intro x hx0 hx1
    change ∃ k : ℕ, k < K ∧ (k:ℝ) * h ≤ x ∧ x ≤ ((k:ℝ) + 1) * h ∧
      TKr 1 K f (fun _ : Fin 1 => x) = h * Delta k * (t k x * (1 - t k x))
    have hKpos : (0:ℝ) < (K:ℝ) := by
      have hKJ : (0:ℕ) < K := by show (0:ℕ) < 2 ^ J; exact pow_pos (by norm_num) J
      exact_mod_cast hKJ
    have hhpos : (0:ℝ) < h := by
      show (0:ℝ) < 1 / (K:ℝ)
      exact div_pos one_pos hKpos
    have hK1 : (1:ℕ) ≤ K := by
      have hp := pow_pos (by norm_num : (0:ℕ) < 2) J
      omega
    have hxh0 : (0:ℝ) ≤ x / h := div_nonneg hx0 hhpos.le
    set n : ℕ := Nat.floor (x / h) with hn
    have hn_le : (n:ℝ) ≤ x / h := by rw [hn]; exact Nat.floor_le hxh0
    have hn_lt : x / h < (n:ℝ) + 1 := by rw [hn]; exact Nat.lt_floor_add_one (x / h)
    have hxh : (x / h) * h = x := by field_simp
    have hnlow : (n:ℝ) * h ≤ x := by
      have h := mul_le_mul_of_nonneg_right hn_le hhpos.le
      rwa [hxh] at h
    have hnhigh : x < (n:ℝ) * h + h := by
      have hh := mul_lt_mul_of_pos_right hn_lt hhpos
      rw [hxh] at hh
      rwa [show ((n:ℝ) + 1) * h = (n:ℝ) * h + h from by ring] at hh
    set k : ℕ := min n (K - 1) with hk
    have hkK : k < K := by
      have h1 : k ≤ K - 1 := by rw [hk]; exact Nat.min_le_right n (K - 1)
      have h2 : 1 ≤ K := hK1
      omega
    refine ⟨k, hkK, ?_, ?_, ?_⟩
    · have h1 : (k:ℝ) ≤ (n:ℝ) := by
        have h2 : k ≤ n := by rw [hk]; exact Nat.min_le_left n (K - 1)
        exact_mod_cast h2
      have h3 := mul_le_mul_of_nonneg_right h1 hhpos.le
      linarith [h3, hnlow]
    · rcases lt_or_ge (K - 1) n with hgt | hle
      · have hkval : k = K - 1 := by rw [hk]; exact Nat.min_eq_right (le_of_lt hgt)
        rw [hkval]
        have hcast : (((K - 1 : ℕ) : ℝ)) + 1 = (K:ℝ) := by
          rw [Nat.cast_sub hK1]; ring
        rw [hcast, show (K:ℝ) * h = 1 from by
          show (K:ℝ) * (1 / (K:ℝ)) = 1
          rw [mul_one_div, div_self (ne_of_gt hKpos)]]
        exact hx1
      · have hkval : k = n := by rw [hk]; exact Nat.min_eq_left hle
        rw [hkval, show ((n:ℝ) + 1) * h = (n:ℝ) * h + h from by ring]
        linarith [hnhigh]
    · have hTKr : TKr 1 K f (fun _ : Fin 1 => x) = TKalpha K f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => x) := by
        unfold TKr
        calc (∑ α : Fin 1 → Fin (1 + 1), (if midxNorm (fun j => (α j : ℕ)) = 1 then TKalpha K f (fun j => (α j : ℕ)) (fun _ : Fin 1 => x) else 0))
            = (if midxNorm (fun j : Fin 1 => (((fun _ : Fin 1 => (⟨1, by norm_num⟩ : Fin (1 + 1))) j) : ℕ)) = 1 then TKalpha K f (fun j : Fin 1 => (((fun _ : Fin 1 => (⟨1, by norm_num⟩ : Fin (1 + 1))) j) : ℕ)) (fun _ : Fin 1 => x) else 0) := by
              refine Finset.sum_eq_single (fun _ : Fin 1 => (⟨1, by norm_num⟩ : Fin (1 + 1))) ?_ ?_
              · intro b hb hbne
                refine if_neg ?_
                intro hmidx
                apply hbne
                have h0 : (b 0 : ℕ) = 1 := by
                  simp only [midxNorm, Fin.sum_univ_one] at hmidx
                  exact hmidx
                funext i
                fin_cases i
                exact Fin.ext (by simpa using h0)
              · intro h
                exact absurd (Finset.mem_univ _) h
          _ = TKalpha K f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => x) := by
              rw [if_pos (by simp only [midxNorm, Fin.sum_univ_one])]
      rw [hTKr]
      have hk_low : (k:ℝ) * h ≤ x := by
        have h1 : (k:ℝ) ≤ (n:ℝ) := by
          have h2 : k ≤ n := by rw [hk]; exact Nat.min_le_left n (K - 1)
          exact_mod_cast h2
        have h3 := mul_le_mul_of_nonneg_right h1 hhpos.le
        linarith [h3, hnlow]
      have hk_high : x ≤ ((k:ℝ) + 1) * h := by
        rcases lt_or_ge (K - 1) n with hgt | hle
        · have hkval : k = K - 1 := by rw [hk]; exact Nat.min_eq_right (le_of_lt hgt)
          rw [hkval]
          have hcast : (((K - 1 : ℕ) : ℝ)) + 1 = (K:ℝ) := by
            rw [Nat.cast_sub hK1]; ring
          rw [hcast, show (K:ℝ) * h = 1 from by
            show (K:ℝ) * (1 / (K:ℝ)) = 1
            rw [mul_one_div, div_self (ne_of_gt hKpos)]]
          exact hx1
        · have hkval : k = n := by rw [hk]; exact Nat.min_eq_left hle
          rw [hkval, show ((n:ℝ) + 1) * h = (n:ℝ) * h + h from by ring]
          linarith [hnhigh]
      exact hA3 k hkK x hk_low hk_high
  have hA5 : ∀ (k : ℕ), k < K → ∀ x : ℝ, (k:ℝ)*h ≤ x → x ≤ ((k:ℝ)+1)*h → V k x * R x = h * (t k x * (1 - t k x)) := by
    intro k hk x hx1 hx2
    have hrelu : ∀ a : ℝ, relu a + relu (-a) = |a| := by
      intro a
      simp only [relu, max_def]
      rcases lt_trichotomy a 0 with h | h | h
      · rw [if_pos h.le, if_neg (by linarith), abs_of_neg h]; ring
      · subst h; norm_num
      · rw [if_neg (by linarith), if_pos (by linarith), abs_of_pos h]; ring
    have hV : V k x = h/2 - |x - ((k:ℝ)+1/2)*h| := by
      show relu (h/2 - relu (x - ((k:ℝ)+1/2)*h) - relu (((k:ℝ)+1/2)*h - x)) = h/2 - |x - ((k:ℝ)+1/2)*h|
      have h1 : ((k:ℝ)+1/2)*h - x = -(x - ((k:ℝ)+1/2)*h) := by ring
      rw [h1]
      have hsplit : h/2 - relu (x - ((k:ℝ)+1/2)*h) - relu (-(x - ((k:ℝ)+1/2)*h)) = h/2 - (relu (x - ((k:ℝ)+1/2)*h) + relu (-(x - ((k:ℝ)+1/2)*h))) := by ring
      rw [hsplit, hrelu (x - ((k:ℝ)+1/2)*h)]
      have hbnd : |x - ((k:ℝ)+1/2)*h| ≤ h/2 := by
        have e : ((k:ℝ)+1/2)*h = (k:ℝ)*h + h/2 := by ring
        have e2 : ((k:ℝ)+1)*h = (k:ℝ)*h + h := by ring
        rw [abs_le, e]
        constructor <;> linarith [hx1, hx2, e2]
      show max (h/2 - |x - ((k:ℝ)+1/2)*h|) 0 = h/2 - |x - ((k:ℝ)+1/2)*h|
      exact le_antisymm (max_le (le_refl _) (by linarith [hbnd])) (le_max_left _ _)
    have hmin : ∀ u : ℝ, 1/2 - |u - 1/2| = min u (1 - u) := by
      intro u
      rcases le_total u (1/2) with h | h
      · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]; ring
    have hhpos : 0 < h := by
      have hKpos : (0:ℝ) < (K:ℝ) := by
        have hKJ : (0:ℕ) < K := by show (0:ℕ) < 2 ^ J; exact pow_pos (by norm_num) J
        exact_mod_cast hKJ
      show (0:ℝ) < 1 / (K:ℝ)
      exact div_pos one_pos hKpos
    have hVmin : V k x = h * min (t k x) (1 - t k x) := by
      rw [hV]
      have ht : h * (t k x - 1/2) = x - ((k:ℝ)+1/2)*h := by
        show h * ((x - (k:ℝ)*h)/h - 1/2) = x - ((k:ℝ)+1/2)*h
        field_simp
        ring
      rw [← ht, abs_mul, abs_of_pos hhpos, ← hmin (t k x)]
      ring
    have htt0 : 0 ≤ t k x := by
      show (0:ℝ) ≤ (x - (k:ℝ)*h)/h
      exact div_nonneg (by linarith [hx1]) hhpos.le
    have htt1 : t k x ≤ 1 := by
      show (x - (k:ℝ)*h)/h ≤ 1
      rw [div_le_one hhpos]
      have e2 : ((k:ℝ)+1)*h = (k:ℝ)*h + h := by ring
      linarith [hx2, e2]
    have hHk : Hm k x = 1 - t k x := by
      show relu (1 - |x - (k:ℝ)*h| / h) = 1 - t k x
      have hxnn : 0 ≤ x - (k:ℝ)*h := by linarith [hx1]
      rw [abs_of_nonneg hxnn]
      show max (1 - (x - (k:ℝ)*h)/h) 0 = 1 - t k x
      have hu : 0 ≤ 1 - (x - (k:ℝ)*h)/h := by
        rw [sub_nonneg, div_le_one hhpos]
        have e2 : ((k:ℝ)+1)*h = (k:ℝ)*h + h := by ring
        linarith [hx2, e2]
      exact le_antisymm (max_le (le_refl _) hu) (le_max_left _ _)
    have hHk1 : Hm (k+1) x = t k x := by
      show relu (1 - |x - ((k+1:ℕ):ℝ)*h| / h) = t k x
      have hcast : ((k+1:ℕ):ℝ) = (k:ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
      have hxle : x - ((k+1:ℕ):ℝ)*h ≤ 0 := by rw [hcast]; linarith [hx2]
      rw [abs_of_nonpos hxle]
      rw [show -(x - ((k+1:ℕ):ℝ)*h) = ((k+1:ℕ):ℝ)*h - x from by ring]
      show max (1 - (((k+1:ℕ):ℝ)*h - x)/h) 0 = t k x
      have he : (((k+1:ℕ):ℝ)*h - x)/h = 1 - t k x := by
        rw [hcast]
        show (((k:ℝ)+1)*h - x)/h = 1 - (x - (k:ℝ)*h)/h
        field_simp
        ring
      rw [he, show (1:ℝ) - (1 - t k x) = t k x from by ring]
      exact le_antisymm (max_le (le_refl _) htt0) (le_max_left _ _)
    have hzeros : ∀ m : ℕ, m ≠ k → m ≠ k + 1 → Hm m x = 0 := by
      intro m hmk hmk1
      show relu (1 - |x - (m:ℝ)*h| / h) = 0
      have hkey : 1 - |x - (m:ℝ)*h| / h ≤ 0 := by
        have habs : h ≤ |x - (m:ℝ)*h| := by
          rcases lt_or_ge m k with hlt | hge
          · have hkm : (1:ℝ) ≤ (k:ℝ) - (m:ℝ) := by
              have h1 : ((m:ℝ) + 1) ≤ (k:ℝ) := by
                have h2 : ((m+1:ℕ):ℝ) ≤ (k:ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
                push_cast at h2
                linarith
              linarith
            have hx : h ≤ x - (m:ℝ)*h := by
              calc h = 1 * h := by rw [one_mul]
                _ ≤ ((k:ℝ) - (m:ℝ)) * h := mul_le_mul_of_nonneg_right hkm hhpos.le
                _ = (k:ℝ)*h - (m:ℝ)*h := by ring
                _ ≤ x - (m:ℝ)*h := by linarith [hx1]
            rwa [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - (m:ℝ)*h)]
          · have hlt : k < m := lt_of_le_of_ne hge (Ne.symm hmk)
            have hkm : k + 2 ≤ m := by omega
            have hxn : x - (m:ℝ)*h ≤ 0 := by
              have h1 : (k:ℝ) + 1 ≤ (m:ℝ) := by
                have h2 : ((k+1:ℕ):ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr (by omega)
                push_cast at h2
                linarith
              have h3 : ((k:ℝ)+1)*h ≤ (m:ℝ)*h := mul_le_mul_of_nonneg_right h1 hhpos.le
              linarith [hx2]
            rw [abs_of_nonpos hxn, show -(x - (m:ℝ)*h) = (m:ℝ)*h - x from by ring]
            have hge1 : (1:ℝ) ≤ (m:ℝ) - ((k:ℝ) + 1) := by
              have h2 : ((k+2:ℕ):ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr hkm
              have h3 : ((k+2:ℕ):ℝ) = (k:ℝ) + 2 := by push_cast; ring
              linarith
            calc h = 1 * h := by rw [one_mul]
              _ ≤ ((m:ℝ) - ((k:ℝ)+1)) * h := mul_le_mul_of_nonneg_right hge1 hhpos.le
              _ = (m:ℝ)*h - ((k:ℝ)+1)*h := by ring
              _ ≤ (m:ℝ)*h - x := by linarith [hx2]
        have h1 : (1:ℝ) ≤ |x - (m:ℝ)*h| / h := by
          rw [show (1:ℝ) = h / h from (div_self (ne_of_gt hhpos)).symm,
            div_le_div_iff_of_pos_right hhpos]
          linarith [habs]
        linarith
      show max (1 - |x - (m:ℝ)*h| / h) 0 = 0
      exact le_antisymm (max_le hkey (le_refl 0)) (le_max_right _ _)
    have hpar : (k + 1) % 2 ≠ k % 2 := by
      have h2 : (k + 1) % 2 = (k % 2 + 1) % 2 := Nat.add_mod k 1 2
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h2, h] <;> norm_num
    have hHpar_k : Hpar (k % 2) x = Hm k x := by
      show (∑ m ∈ (Finset.range (K+1)).filter (fun m => m % 2 = k % 2), Hm m x) = Hm k x
      refine Finset.sum_eq_single k ?_ ?_
      · intro b hb hbk
        simp only [Finset.mem_filter, Finset.mem_range] at hb
        exact hzeros b hbk (by intro hb1; subst hb1; exact hpar hb.2)
      · intro hknot
        exact absurd (show k ∈ (Finset.range (K+1)).filter (fun m => m % 2 = k % 2) from
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩) hknot
    have hHpar_k1 : Hpar ((k+1) % 2) x = Hm (k+1) x := by
      show (∑ m ∈ (Finset.range (K+1)).filter (fun m => m % 2 = (k+1) % 2), Hm m x) = Hm (k+1) x
      refine Finset.sum_eq_single (k+1) ?_ ?_
      · intro b hb hbk
        simp only [Finset.mem_filter, Finset.mem_range] at hb
        exact hzeros b (by intro hb1; subst hb1; exact hpar hb.2.symm) hbk
      · intro hknot
        exact absurd (show (k+1) ∈ (Finset.range (K+1)).filter (fun m => m % 2 = (k+1) % 2) from
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩) hknot
    have hRk : R x = max (t k x) (1 - t k x) := by
      show max (Hpar 0 x) (Hpar 1 x) = max (t k x) (1 - t k x)
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · have h1 : (k + 1) % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one (k+1) with h' | h'
          · exact absurd (h'.trans h.symm) hpar
          · exact h'
        rw [show (0:ℕ) = k % 2 from h.symm, show (1:ℕ) = (k+1) % 2 from h1.symm,
          hHpar_k, hHpar_k1, hHk, hHk1]
        exact max_comm _ _
      · have h0 : (k + 1) % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one (k+1) with h' | h'
          · exact h'
          · exact absurd (h'.trans h.symm) hpar
        rw [show (1:ℕ) = k % 2 from h.symm, show (0:ℕ) = (k+1) % 2 from h0.symm,
          hHpar_k1, hHpar_k, hHk1, hHk]
    have hmm : min (t k x) (1 - t k x) * max (t k x) (1 - t k x) = t k x * (1 - t k x) := by
      rcases le_total (t k x) (1 - t k x) with h | h
      · rw [min_eq_left h, show max (t k x) (1 - t k x) = 1 - t k x from le_antisymm (max_le h (le_refl _)) (le_max_right _ _)]
      · rw [min_eq_right h, show max (t k x) (1 - t k x) = t k x from le_antisymm (max_le (le_refl _) h) (le_max_left _ _)]
        ring
    show V k x * R x = h * (t k x * (1 - t k x))
    rw [hVmin, hRk, mul_assoc, hmm]
  have hA7 : ∀ (k : ℕ), k < K → |Delta k| ≤ h ^ sbar := by
    intro k hk
    change |Delta k| ≤ h ^ (min (s - 1) 1)
    obtain ⟨hP, hQ, hR⟩ := hf
    have hhpos : 0 < h := by
      have hKpos : (0:ℝ) < (K:ℝ) := by
        have hKJ : (0:ℕ) < K := by show (0:ℕ) < 2 ^ J; exact pow_pos (by norm_num) J
        exact_mod_cast hKJ
      show (0:ℝ) < 1 / (K:ℝ)
      exact div_pos one_pos hKpos
    by_cases hs2 : s ≤ 2
    · have hge : 2 ≤ Nat.ceil s := by
        have h1 : (1:ℕ) < Nat.ceil s := by rw [Nat.lt_ceil]; push_cast; linarith
        omega
      have hle : Nat.ceil s ≤ 2 := by
        by_contra hcon
        have h2 : (2:ℕ) < Nat.ceil s := by omega
        rw [Nat.lt_ceil] at h2
        push_cast at h2
        linarith
      have hceil : Nat.ceil s = 2 := by omega
      have hKpos : (0:ℝ) < (K:ℝ) := by
        have hKJ : (0:ℕ) < K := by show (0:ℕ) < 2 ^ J; exact pow_pos (by norm_num) J
        exact_mod_cast hKJ
      have hKh : (K:ℝ) * h = 1 := by
        show (K:ℝ) * (1 / (K:ℝ)) = 1
        rw [mul_one_div, div_self (ne_of_gt hKpos)]
      have hsbar1 : min (s - 1) 1 = s - 1 := min_eq_left (by linarith)
      have hmidx : midxNorm (fun _ : Fin 1 => (1:ℕ)) = Nat.ceil s - 1 := by
        have h1 : midxNorm (fun _ : Fin 1 => (1:ℕ)) = 1 := by simp [midxNorm]
        rw [h1, hceil]
      have hmem : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → (fun _ : Fin 1 => c) ∈ unitCube 1 := by
        intro c hc0 hc1
        simp only [unitCube, Set.mem_Icc, Pi.le_def]
        refine ⟨?_, ?_⟩
        · intro i; fin_cases i; simpa using hc0
        · intro i; fin_cases i; simpa using hc1
      have hx_mem : (fun _ : Fin 1 => (k:ℝ)*h) ∈ unitCube 1 :=
        hmem ((k:ℝ)*h) (mul_nonneg (Nat.cast_nonneg k) hhpos.le) (by
          calc (k:ℝ)*h ≤ (K:ℝ)*h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hk)) hhpos.le
            _ = 1 := hKh)
      have hy_mem : (fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h) ∈ unitCube 1 :=
        hmem (((k+1:ℕ):ℝ)*h) (mul_nonneg (Nat.cast_nonneg _) hhpos.le) (by
          calc ((k+1:ℕ):ℝ)*h ≤ (K:ℝ)*h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hk)) hhpos.le
            _ = 1 := hKh)
      have hxy : (fun _ : Fin 1 => (k:ℝ)*h) ≠ (fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h) := by
        intro heq
        have h0 : (k:ℝ)*h = ((k+1:ℕ):ℝ)*h := congrFun heq 0
        have hcast : (k:ℝ) = ((k+1:ℕ):ℝ) := mul_right_cancel₀ (ne_of_gt hhpos) h0
        have : (k:ℕ) = k + 1 := by exact_mod_cast hcast
        omega
      have hlnorm : l2norm ((fun _ : Fin 1 => (k:ℝ)*h) - (fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h)) = h := by
        rw [l2norm]
        have hsum : (∑ i : Fin 1, (((fun _ : Fin 1 => (k:ℝ)*h) - (fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h)) i)^2) = h^2 := by
          rw [Fin.sum_univ_one]
          show ((k:ℝ)*h - ((k+1:ℕ):ℝ)*h)^2 = h^2
          have hcast : ((k+1:ℕ):ℝ) = (k:ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
          rw [hcast]; ring
        rw [hsum, Real.sqrt_sq hhpos.le]
      have hbound := hR (fun _ : Fin 1 => (1:ℕ)) hmidx (fun _ : Fin 1 => (k:ℝ)*h) hx_mem (fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h) hy_mem hxy
      rw [hlnorm] at hbound
      have hexp : s - ((Nat.ceil s : ℝ) - 1) = s - 1 := by rw [hceil]; norm_num
      rw [hexp] at hbound
      have hpowe : (0:ℝ) < h ^ (s - 1) := Real.rpow_pos_of_pos hhpos (s - 1)
      rw [div_le_one hpowe] at hbound
      rw [hsbar1]
      exact hbound
    · have hsbar1 : min (s - 1) 1 = 1 := min_eq_right (by linarith)
      have hKpos : (0:ℝ) < (K:ℝ) := by
        have hKJ : (0:ℕ) < K := by show (0:ℕ) < 2 ^ J; exact pow_pos (by norm_num) J
        exact_mod_cast hKJ
      have hKh : (K:ℝ) * h = 1 := by
        show (K:ℝ) * (1 / (K:ℝ)) = 1
        rw [mul_one_div, div_self (ne_of_gt hKpos)]
      have hmem : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → (fun _ : Fin 1 => c) ∈ unitCube 1 := by
        intro c hc0 hc1
        simp only [unitCube, Set.mem_Icc, Pi.le_def]
        refine ⟨?_, ?_⟩
        · intro i; fin_cases i; simpa using hc0
        · intro i; fin_cases i; simpa using hc1
      have hx_mem : (fun _ : Fin 1 => (k:ℝ)*h) ∈ unitCube 1 :=
        hmem ((k:ℝ)*h) (mul_nonneg (Nat.cast_nonneg k) hhpos.le) (by
          calc (k:ℝ)*h ≤ (K:ℝ)*h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hk)) hhpos.le
            _ = 1 := hKh)
      have hy_mem : (fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h) ∈ unitCube 1 :=
        hmem (((k+1:ℕ):ℝ)*h) (mul_nonneg (Nat.cast_nonneg _) hhpos.le) (by
          calc ((k+1:ℕ):ℝ)*h ≤ (K:ℝ)*h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hk)) hhpos.le
            _ = 1 := hKh)
      have hlnorm : l2norm ((fun _ : Fin 1 => (k:ℝ)*h) - (fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h)) = h := by
        rw [l2norm]
        have hsum : (∑ i : Fin 1, (((fun _ : Fin 1 => (k:ℝ)*h) - (fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h)) i)^2) = h^2 := by
          rw [Fin.sum_univ_one]
          show ((k:ℝ)*h - ((k+1:ℕ):ℝ)*h)^2 = h^2
          have hcast : ((k+1:ℕ):ℝ) = (k:ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
          rw [hcast]; ring
        rw [hsum, Real.sqrt_sq hhpos.le]
      rw [hsbar1, Real.rpow_one]
      have hdirs1 : midxDirs (fun _ : Fin 1 => 1) = [0] := by
        simp [midxDirs, List.ofFn_eq_map]
      have hg : partialDeriv f (fun _ : Fin 1 => 1) = dirDeriv 0 f := by
        show iterDirDeriv (midxDirs (fun _ : Fin 1 => 1)) f = dirDeriv 0 f
        rw [hdirs1]
        rfl
      have hceil3 : 3 ≤ Nat.ceil s := by
        have h2 : (2:ℕ) < Nat.ceil s := by rw [Nat.lt_ceil]; push_cast; linarith
        omega
      have hdirs2 : midxDirs (fun _ : Fin 1 => 2) = [0,0] := by
        simp [midxDirs, List.ofFn_eq_map]
      have hg2 : partialDeriv f (fun _ : Fin 1 => 2) = dirDeriv 0 (dirDeriv 0 f) := by
        show iterDirDeriv (midxDirs (fun _ : Fin 1 => 2)) f = dirDeriv 0 (dirDeriv 0 f)
        rw [hdirs2]
        rfl
      have hconv : Convex ℝ (unitCube 1) := by
        intro x hx y hy a b ha hb hab
        simp only [unitCube, Set.mem_Icc, Pi.le_def] at hx hy ⊢
        obtain ⟨hx0, hx1⟩ := hx
        obtain ⟨hy0, hy1⟩ := hy
        constructor
        · intro i
          show (0:ℝ) ≤ a * x i + b * y i
          exact add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i))
        · intro i
          show a * x i + b * y i ≤ 1
          have e1 : a * x i ≤ a := by
            have h := mul_le_mul_of_nonneg_left (hx1 i) ha
            simpa [Pi.one_apply] using h
          have e2 : b * y i ≤ b := by
            have h := mul_le_mul_of_nonneg_left (hy1 i) hb
            simpa [Pi.one_apply] using h
          linarith
      have hval2 : ∀ z ∈ unitCube 1, |fderiv ℝ (partialDeriv f (fun _ : Fin 1 => 1)) z (dirVec 0)| ≤ 1 := by
        intro z hz
        by_cases hd : DifferentiableAt ℝ (partialDeriv f (fun _ : Fin 1 => 1)) z
        · have huw : UniqueDiffWithinAt ℝ (unitCube 1) z := by
            refine uniqueDiffWithinAt_convex hconv ?_ (subset_closure hz)
            exact ⟨fun _ => (1/2 : ℝ), by
              rw [unitCube]
              exact mem_interior_iff_mem_nhds.mpr (pi_Icc_mem_nhds (fun i => by norm_num) (fun i => by norm_num))⟩
          have hfw : fderiv ℝ (partialDeriv f (fun _ : Fin 1 => 1)) z
              = fderivWithin ℝ (partialDeriv f (fun _ : Fin 1 => 1)) (unitCube 1) z :=
            (hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin huw).symm
          rw [hfw]
          have hbw : fderivWithin ℝ (partialDeriv f (fun _ : Fin 1 => 1)) (unitCube 1) z (dirVec 0)
              = partialDeriv f (fun _ : Fin 1 => 2) z := by
            rw [hg, hg2]; rfl
          rw [hbw]
          refine hQ (fun _ : Fin 1 => 2) ?_ z hz
          have hm2 : midxNorm (fun _ : Fin 1 => 2) = 2 := by simp [midxNorm]
          omega
        · rw [fderiv_zero_of_not_differentiableAt hd]
          simp
      have hdiff : DifferentiableOn ℝ (partialDeriv f (fun _ : Fin 1 => 1)) (unitCube 1) :=
        hP (fun _ : Fin 1 => 1) (by
          have h1 : midxNorm (fun _ : Fin 1 => (1:ℕ)) = 1 := by simp [midxNorm]
          omega)
      have hb : ∀ z ∈ unitCube 1, ‖fderivWithin ℝ (partialDeriv f (fun _ : Fin 1 => 1)) (unitCube 1) z‖ ≤ 1 :=
        statopia_math_node_2145055476_95972b8d (partialDeriv f (fun _ : Fin 1 => 1)) hdiff hval2
      have hmvt := Convex.norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) (C := 1) hdiff hb hconv hx_mem hy_mem
      have hval : ‖partialDeriv f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h) - partialDeriv f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => (k:ℝ)*h)‖ = |Delta k| := by
        have hneg : partialDeriv f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h) - partialDeriv f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => (k:ℝ)*h) = -(Delta k) := by
          show a (k+1) - a k = -(Delta k)
          show a (k+1) - a k = -(a k - a (k+1))
          ring
        rw [hneg, norm_neg, Real.norm_eq_abs]
      have hnrm : ‖(fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h) - (fun _ : Fin 1 => (k:ℝ)*h)‖ = h := by
        have hfn : (fun _ : Fin 1 => ((k+1:ℕ):ℝ)*h) - (fun _ : Fin 1 => (k:ℝ)*h) = (fun _ : Fin 1 => h) := by
          funext i; fin_cases i; simp only [Pi.sub_apply]; push_cast; ring
        rw [hfn]
        simp [Real.norm_eq_abs, abs_of_pos hhpos]
      rw [hval, hnrm, one_mul] at hmvt
      exact hmvt


  have hTKreq : ∀ (x : ℝ), TKr 1 K f (fun _ : Fin 1 => x) = TKalpha K f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => x) := by
    intro x
    unfold TKr
    calc (∑ α : Fin 1 → Fin (1 + 1), (if midxNorm (fun j => (α j : ℕ)) = 1 then TKalpha K f (fun j => (α j : ℕ)) (fun _ : Fin 1 => x) else 0))
        = (if midxNorm (fun j : Fin 1 => (((fun _ : Fin 1 => (⟨1, by norm_num⟩ : Fin (1 + 1))) j) : ℕ)) = 1 then TKalpha K f (fun j : Fin 1 => (((fun _ : Fin 1 => (⟨1, by norm_num⟩ : Fin (1 + 1))) j) : ℕ)) (fun _ : Fin 1 => x) else 0) := by
          refine Finset.sum_eq_single (fun _ : Fin 1 => (⟨1, by norm_num⟩ : Fin (1 + 1))) ?_ ?_
          · intro b hb hbne
            refine if_neg ?_
            intro hmidx
            apply hbne
            have h0 : (b 0 : ℕ) = 1 := by
              simp only [midxNorm, Fin.sum_univ_one] at hmidx
              exact hmidx
            funext i
            fin_cases i
            exact Fin.ext (by simpa using h0)
          · intro h
            exact absurd (Finset.mem_univ _) h
      _ = TKalpha K f (fun _ : Fin 1 => 1) (fun _ : Fin 1 => x) := by
          rw [if_pos (by simp only [midxNorm, Fin.sum_univ_one])]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk x hx1 hx2
    exact hA3 k (Finset.mem_range.mp hk) x hx1 hx2
  · intro k hk x hx1 hx2
    rw [hTKreq x]
    exact hA3 k (Finset.mem_range.mp hk) x hx1 hx2
  · intro k hk x hx1 hx2
    exact hA5 k (Finset.mem_range.mp hk) x hx1 hx2
  · intro x hx0 hx1
    change TKr 1 K f (fun _ : Fin 1 => x) = (P x - N x) * R x
    obtain ⟨k, hkK, hk_low, hk_high, hTKr⟩ := hA4 x hx0 hx1
    have hhpos : (0:ℝ) < h := by
      have hKpos : (0:ℝ) < (K:ℝ) := by
        have hKJ : (0:ℕ) < K := by show (0:ℕ) < 2 ^ J; exact pow_pos (by norm_num) J
        exact_mod_cast hKJ
      show (0:ℝ) < 1 / (K:ℝ)
      exact div_pos one_pos hKpos
    have hVkR := hA5 k hkK x hk_low hk_high
    have hVzero : ∀ m : ℕ, m ≠ k → V m x = 0 := by
      intro m hmk
      show max (h/2 - relu (x - ((m:ℝ)+1/2)*h) - relu (((m:ℝ)+1/2)*h - x)) 0 = 0
      have hinner : h/2 - relu (x - ((m:ℝ)+1/2)*h) - relu (((m:ℝ)+1/2)*h - x) ≤ 0 := by
        rcases lt_or_ge m k with hlt | hge
        · have hm1k : (m:ℝ) + 1 ≤ (k:ℝ) := by
            have h2 : ((m+1:ℕ):ℝ) ≤ (k:ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
            rwa [Nat.cast_add, Nat.cast_one] at h2
          have hcm : ((m:ℝ)+1/2)*h + h/2 ≤ (k:ℝ)*h := by
            rw [show ((m:ℝ)+1/2)*h + h/2 = ((m:ℝ)+1)*h from by ring]
            exact mul_le_mul_of_nonneg_right hm1k hhpos.le
          have hxcm : h/2 ≤ x - ((m:ℝ)+1/2)*h := by linarith [hcm, hk_low]
          have hge1 : h/2 ≤ relu (x - ((m:ℝ)+1/2)*h) := le_trans hxcm (le_max_left _ _)
          have hr0 : relu (((m:ℝ)+1/2)*h - x) = 0 := by
            show max (((m:ℝ)+1/2)*h - x) 0 = 0
            exact le_antisymm (max_le (by linarith [hxcm, hhpos]) (le_refl 0)) (le_max_right _ _)
          rw [hr0]; linarith [hge1]
        · have hlt' : k < m := lt_of_le_of_ne hge (Ne.symm hmk)
          have hk1m : (k:ℝ) + 1 ≤ (m:ℝ) := by
            have h2 : ((k+1:ℕ):ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt')
            rwa [Nat.cast_add, Nat.cast_one] at h2
          have hcm : ((k:ℝ)+1)*h ≤ ((m:ℝ)+1/2)*h - h/2 := by
            rw [show ((m:ℝ)+1/2)*h - h/2 = (m:ℝ)*h from by ring]
            exact mul_le_mul_of_nonneg_right hk1m hhpos.le
          have hcmx : h/2 ≤ ((m:ℝ)+1/2)*h - x := by linarith [hcm, hk_high]
          have hge1 : h/2 ≤ relu (((m:ℝ)+1/2)*h - x) := le_trans hcmx (le_max_left _ _)
          have hr0 : relu (x - ((m:ℝ)+1/2)*h) = 0 := by
            show max (x - ((m:ℝ)+1/2)*h) 0 = 0
            exact le_antisymm (max_le (by linarith [hcmx, hhpos]) (le_refl 0)) (le_max_right _ _)
          rw [hr0]; linarith [hge1]
      exact le_antisymm (max_le hinner (le_refl 0)) (le_max_right _ _)
    have hP : P x = relu (Delta k) * V k x := by
      show (∑ m ∈ Finset.range K, relu (Delta m) * V m x) = relu (Delta k) * V k x
      refine Finset.sum_eq_single k ?_ ?_
      · intro b _ hbk
        rw [hVzero b hbk, mul_zero]
      · intro hknot
        exact absurd (Finset.mem_range.mpr hkK) hknot
    have hN : N x = relu (-(Delta k)) * V k x := by
      show (∑ m ∈ Finset.range K, relu (-(Delta m)) * V m x) = relu (-(Delta k)) * V k x
      refine Finset.sum_eq_single k ?_ ?_
      · intro b _ hbk
        rw [hVzero b hbk, mul_zero]
      · intro hknot
        exact absurd (Finset.mem_range.mpr hkK) hknot
    have hrd : relu (Delta k) - relu (-(Delta k)) = Delta k := by
      simp only [relu, max_def]
      rcases lt_trichotomy (Delta k) 0 with h | h | h
      · rw [if_pos h.le, if_neg (by linarith)]; ring
      · rw [h]; norm_num
      · rw [if_neg (by linarith), if_pos (by linarith)]; ring
    have hPN : P x - N x = Delta k * V k x := by
      rw [hP, hN, ← sub_mul, hrd]
    rw [hTKr, hPN, mul_assoc (Delta k) (V k x) (R x), hVkR]
    ring
  · intro k hk
    exact hA7 k (Finset.mem_range.mp hk)

  · have hKpos : (0:ℝ) < (K:ℝ) := by
      have hKJ : (0:ℕ) < K := by show (0:ℕ) < 2 ^ J; exact pow_pos (by norm_num) J
      exact_mod_cast hKJ
    have hhpos : 0 < h := by
      show (0:ℝ) < 1 / (K:ℝ)
      exact div_pos one_pos hKpos
    have hptw : ∀ k ∈ Finset.range K, |Delta k| ≤ h ^ sbar := by
      intro k hk
      rw [Finset.mem_range] at hk
      exact hA7 k hk
    have hsq : (h ^ sbar)^2 = h ^ (2 * sbar) := by
      rw [pow_two, ← Real.rpow_add hhpos sbar sbar]
      rw [show sbar + sbar = 2 * sbar from by ring]
    calc ∑ k ∈ Finset.range K, (|Delta k|)^2
        ≤ ∑ k ∈ Finset.range K, (h ^ sbar)^2 := Finset.sum_le_sum (fun k hk => by
            have h1 := hptw k hk
            have h2 : (0:ℝ) ≤ h ^ sbar := le_of_lt (Real.rpow_pos_of_pos hhpos sbar)
            nlinarith [h1, abs_nonneg (Delta k), h2])
      _ = ∑ k ∈ Finset.range K, h ^ (2 * sbar) := by rw [hsq]
      _ = (K:ℝ) * h ^ (2 * sbar) := by
            rw [Finset.sum_const, Finset.card_range]
            simp
  · have hKpos : (0:ℝ) < (K:ℝ) := by
      have hKJ : (0:ℕ) < K := by show (0:ℕ) < 2 ^ J; exact pow_pos (by norm_num) J
      exact_mod_cast hKJ
    have hhpos : 0 < h := by
      show (0:ℝ) < 1 / (K:ℝ)
      exact div_pos one_pos hKpos
    have hKh : (K:ℝ) * h = 1 := by
      show (K:ℝ) * (1 / (K:ℝ)) = 1
      rw [mul_one_div, div_self (ne_of_gt hKpos)]
    have hsub : h ^ (2 * sbar - 1) = h ^ (2 * sbar) / h := by
      rw [Real.rpow_sub hhpos, Real.rpow_one]
    rw [hsub, eq_div_iff (ne_of_gt hhpos)]
    have hkey : (K:ℝ) * h ^ (2 * sbar) * h = h ^ (2 * sbar) * ((K:ℝ) * h) := by ring
    rw [hkey, hKh, mul_one]
  · have hsbar : (1:ℝ)/2 < sbar := lt_min (by linarith) (by norm_num)
    have hKpos : (0:ℝ) < (K:ℝ) := by
      have hKJ : (0:ℕ) < K := by show (0:ℕ) < 2 ^ J; exact pow_pos (by norm_num) J
      exact_mod_cast hKJ
    have hhpos : 0 < h := by
      show (0:ℝ) < 1 / (K:ℝ)
      exact div_pos one_pos hKpos
    have hK1 : (1:ℝ) ≤ (K:ℝ) := by
      have hKJ : (1:ℕ) ≤ K := by
        show (1:ℕ) ≤ 2 ^ J
        have hp := pow_pos (by norm_num : (0:ℕ) < 2) J
        omega
      exact_mod_cast hKJ
    have hhle : h ≤ 1 := by
      show (1:ℝ) / (K:ℝ) ≤ 1
      rw [div_le_one hKpos]
      exact hK1
    have hexp : (0:ℝ) ≤ 2 * sbar - 1 := by linarith
    calc h ^ (2*sbar-1) ≤ 1 ^ (2*sbar-1) := Real.rpow_le_rpow (le_of_lt hhpos) hhle hexp
      _ = 1 := by rw [Real.one_rpow]
  /- @proof-region region.target-node.session.9a899f1a553d6c66 end -/

end Statlib.Imported
end

