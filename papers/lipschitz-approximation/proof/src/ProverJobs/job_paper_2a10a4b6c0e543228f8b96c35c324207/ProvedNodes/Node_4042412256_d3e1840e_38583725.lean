import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_4042412256_d3e1840e : ∀ (d : ℕ) (A : Finset (Fin d))
    (lev : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hx : x ∈ unitCube d),
    ∃ (N : ℕ) (c : Fin N → ℝ) (ptE : Fin N → (k : Fin d) → Fin 2)
      (ptA : Fin N → (k : Fin d) → Fin (2 ^ levEff d A lev k)),
      (∑ i : Fin N, |c i| ≤ 1) ∧
      ULambda d A lev f x
        = ∑ i : Fin N, c i *
            mixedCenterDiff d A lev f (epsVal (ptE i)) (fun k => (ptA i k).val) := by
  /- @proof-region region.target-node.session.d4220bc20f336f9e begin -/
  intro d A lev f x hx
  have hmem : ∀ k : Fin d, 0 ≤ x k ∧ x k ≤ 1 := by
    first
      | exact fun k => ⟨hx.1 k, hx.2 k⟩
      | exact fun k => ⟨(hx k).1, (hx k).2⟩
  have h0 : ∀ (k : Fin d) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      (0 ≤ y k ∧ y k ≤ 1) →
      interpCoord d 0 k g y
        = (1 - y k) * g (Function.update y k 0) + y k * g (Function.update y k 1) := by
    intro k g y hy
    obtain ⟨hy0, hy1⟩ := hy
    simp only [interpCoord, pow_zero, Nat.cast_one, div_one, one_mul]
    change (∑ x : Fin 2, g (Function.update y k ((x : ℝ))) * max (1 - |y k - ((x : ℝ))|) 0)
      = (1 - y k) * g (Function.update y k 0) + y k * g (Function.update y k 1)
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero]
    have e1 : max (1 - |y k|) 0 = 1 - y k := by
      rw [abs_of_nonneg hy0]
      rw [max_eq_left (by linarith : (0:ℝ) ≤ 1 - y k)]
    have e2 : max (1 - |y k - 1|) 0 = y k := by
      have h : |y k - 1| = 1 - y k := by
        rw [abs_of_nonpos (by linarith), neg_sub]
      rw [h, max_eq_left (by linarith : (0:ℝ) ≤ 1 - (1 - y k))]
      linarith
    rw [e1, e2]
    ring
  have hsum_gen : ∀ (n : ℕ) (N t : ℝ) (G : ℕ → ℝ),
      ((n : ℝ) = N) → 0 < N → 0 ≤ t → t ≤ 1 →
      (∑ τ : Fin (n + 1), G τ * max (1 - |N * t - (τ : ℝ)|) 0)
        = (1 - (N * t - (Nat.floor (N * t) : ℝ))) * G (Nat.floor (N * t))
          + (N * t - (Nat.floor (N * t) : ℝ)) * G (Nat.floor (N * t) + 1) := by
    intro n N t G hNR hNpos ht0 ht1
    set a : ℕ := Nat.floor (N * t)
    set s : ℝ := N * t - (a : ℝ) with hs
    have hu0 : 0 ≤ N * t := mul_nonneg hNpos.le ht0
    have ha_le : (a : ℝ) ≤ N * t := Nat.floor_le hu0
    have hlt : N * t < (a : ℝ) + 1 := Nat.lt_floor_add_one (N * t)
    have hs0 : 0 ≤ s := by rw [hs]; linarith
    have hs1 : s < 1 := by rw [hs]; linarith
    have huN : N * t ≤ N := by nlinarith
    have haN : a < n + 1 := by
      have h1 : (a : ℝ) ≤ (n : ℝ) := by rw [hNR]; linarith
      have h2 : ((a : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    have hzero : ∀ τ : ℕ, τ ≠ a → τ ≠ a + 1 → max (1 - |N * t - (τ : ℝ)|) 0 = 0 := by
      intro τ h1 h2
      have hcast : N * t - (τ : ℝ) = s + ((a : ℝ) - (τ : ℝ)) := by rw [hs]; ring
      have habs : (1 : ℝ) ≤ |s + ((a : ℝ) - (τ : ℝ))| := by
        rcases lt_or_gt_of_ne h1 with h | h
        · have hc : (τ : ℝ) + 1 ≤ (a : ℝ) := by
            exact_mod_cast (show τ + 1 ≤ a by omega)
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have h2' : a + 2 ≤ τ := by omega
          have hc : (a : ℝ) + 2 ≤ (τ : ℝ) := by exact_mod_cast h2'
          have hneg : s + ((a : ℝ) - (τ : ℝ)) ≤ 0 := by linarith
          rw [abs_of_nonpos hneg]
          linarith
      rw [hcast]
      exact max_eq_right (by linarith)
    have hpt : ∀ τ : Fin (n + 1),
        G τ * max (1 - |N * t - (τ : ℝ)|) 0
          = (if (τ : ℕ) = a then (1 - s) * G a else 0)
            + (if (τ : ℕ) = a + 1 then s * G (a + 1) else 0) := by
      intro τ
      by_cases h1 : (τ : ℕ) = a
      · have hτR : ((τ : ℝ)) = (a : ℝ) := by
          have hh := congrArg (fun m : ℕ => (m : ℝ)) h1
          simpa using hh
        have hE : N * t - (τ : ℝ) = s := by rw [hτR, hs]
        have hmax : max (1 - |N * t - (τ : ℝ)|) 0 = 1 - s := by
          rw [hE, abs_of_nonneg hs0, max_eq_left (by linarith)]
        rw [hmax, h1, if_pos rfl, if_neg (show ¬ (a = a + 1) by omega), add_zero]
        ring
      · by_cases h2 : (τ : ℕ) = a + 1
        · have hτR : ((τ : ℝ)) = (a : ℝ) + 1 := by
            have hh := congrArg (fun m : ℕ => (m : ℝ)) h2
            push_cast at hh
            exact hh
          have hE : N * t - (τ : ℝ) = s - 1 := by rw [hτR, hs]; ring
          have habs : |s - 1| = 1 - s := by
            rw [abs_of_nonpos (by linarith), neg_sub]
          have hmax : max (1 - |N * t - (τ : ℝ)|) 0 = s := by
            rw [hE, habs, max_eq_left (by linarith)]
            ring
          rw [hmax, h2, if_neg (show ¬ (a + 1 = a) by omega), if_pos rfl, zero_add]
          ring
        · rw [hzero (τ : ℕ) h1 h2, mul_zero, if_neg h1, if_neg h2, add_zero]
    have hsplit : (∑ τ : Fin (n + 1), G τ * max (1 - |N * t - (τ : ℝ)|) 0)
        = (∑ τ : Fin (n + 1), (if (τ : ℕ) = a then (1 - s) * G a else 0))
          + (∑ τ : Fin (n + 1), (if (τ : ℕ) = a + 1 then s * G (a + 1) else 0)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun τ _ => hpt τ)
    have hfirst : (∑ τ : Fin (n + 1), (if (τ : ℕ) = a then (1 - s) * G a else 0))
        = (1 - s) * G a := by
      have hz : ∀ b ∈ (Finset.univ : Finset (Fin (n + 1))), b ≠ (⟨a, haN⟩ : Fin (n + 1)) →
          (if (b : ℕ) = a then (1 - s) * G a else 0) = 0 := by
        intro b _ hb
        rw [if_neg (fun h => hb (Fin.ext h))]
      have hz2 : (⟨a, haN⟩ : Fin (n + 1)) ∉ (Finset.univ : Finset (Fin (n + 1))) →
          (if (((⟨a, haN⟩ : Fin (n + 1))) : ℕ) = a then (1 - s) * G a else 0) = 0 := by
        intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_eq_single (a := (⟨a, haN⟩ : Fin (n + 1))) hz hz2]
      simp
    have hsecond : (∑ τ : Fin (n + 1), (if (τ : ℕ) = a + 1 then s * G (a + 1) else 0))
        = s * G (a + 1) := by
      by_cases hcase : a + 1 < n + 1
      · have hz : ∀ b ∈ (Finset.univ : Finset (Fin (n + 1))), b ≠ (⟨a + 1, hcase⟩ : Fin (n + 1)) →
            (if (b : ℕ) = a + 1 then s * G (a + 1) else 0) = 0 := by
          intro b _ hb
          rw [if_neg (fun h => hb (Fin.ext h))]
        have hz2 : (⟨a + 1, hcase⟩ : Fin (n + 1)) ∉ (Finset.univ : Finset (Fin (n + 1))) →
            (if (((⟨a + 1, hcase⟩ : Fin (n + 1))) : ℕ) = a + 1 then s * G (a + 1) else 0) = 0 := by
          intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_eq_single (a := (⟨a + 1, hcase⟩ : Fin (n + 1))) hz hz2]
        simp
      · have hae : a = n := by omega
        have hs0' : s = 0 := by
          rw [hs]
          have hna : (a : ℝ) = (n : ℝ) := by rw [hae]
          rw [hna, hNR]
          linarith
        rw [hs0', zero_mul]
        exact Finset.sum_eq_zero (fun τ _ => by split <;> rfl)
    rw [hsplit, hfirst, hsecond]
  have hint : ∀ (j : ℕ) (k : Fin d) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      (0 ≤ y k ∧ y k ≤ 1) →
      interpCoord d j k g y
        = (1 - ((2 : ℝ) ^ j * y k - (Nat.floor ((2 : ℝ) ^ j * y k) : ℝ)))
            * g (Function.update y k ((Nat.floor ((2 : ℝ) ^ j * y k) : ℝ) / (2 : ℝ) ^ j))
          + ((2 : ℝ) ^ j * y k - (Nat.floor ((2 : ℝ) ^ j * y k) : ℝ))
            * g (Function.update y k (((Nat.floor ((2 : ℝ) ^ j * y k) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j)) := by
    intro j k g y hy
    obtain ⟨hy0, hy1⟩ := hy
    have hNR : (((2 : ℕ) ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have key := hsum_gen ((2 : ℕ) ^ j) ((2 : ℝ) ^ j) (y k)
      (fun τ : ℕ => g (Function.update y k ((τ : ℝ) / (2 : ℝ) ^ j))) hNR hpos hy0 hy1
    simpa only [interpCoord] using key
  have hdelta : ∀ (l : ℕ) (k : Fin d) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      (0 ≤ y k ∧ y k ≤ 1) →
      deltaCoord d k l g y
        = (2 * min ((2:ℝ)^l * y k - (Nat.floor ((2:ℝ)^l * y k) : ℝ))
                   (1 - ((2:ℝ)^l * y k - (Nat.floor ((2:ℝ)^l * y k) : ℝ))))
          * (g (Function.update y k (((Nat.floor ((2:ℝ)^l * y k) : ℝ) + 1/2) / (2:ℝ)^l))
              - (g (Function.update y k ((Nat.floor ((2:ℝ)^l * y k) : ℝ) / (2:ℝ)^l))
                  + g (Function.update y k (((Nat.floor ((2:ℝ)^l * y k) : ℝ) + 1) / (2:ℝ)^l))) / 2) := by
    intro l k g y hy
    have hy0 : 0 ≤ y k := hy.1
    have hy1 : y k ≤ 1 := hy.2
    set a : ℕ := Nat.floor ((2:ℝ)^l * y k) with ha
    set s : ℝ := (2:ℝ)^l * y k - (a:ℝ) with hs
    have hNle : (a:ℝ) ≤ (2:ℝ)^l * y k := Nat.floor_le (by positivity)
    have hNlt : (2:ℝ)^l * y k < (a:ℝ) + 1 := Nat.lt_floor_add_one _
    have hs0 : 0 ≤ s := by rw [hs]; linarith
    have hs1 : s < 1 := by rw [hs]; linarith
    have hA : interpCoord d l k g y
        = (1 - s) * g (Function.update y k ((a:ℝ)/(2:ℝ)^l))
          + s * g (Function.update y k (((a:ℝ)+1)/(2:ℝ)^l)) := by
      have h := hint l k g y hy
      simpa only [← ha, ← hs, Nat.cast_add, Nat.cast_one] using h
    set b : ℕ := Nat.floor ((2:ℝ)^(l+1) * y k) with hb
    set s2 : ℝ := (2:ℝ)^(l+1) * y k - (b:ℝ) with hs2
    have hB : interpCoord d (l+1) k g y
        = (1 - s2) * g (Function.update y k ((b:ℝ)/(2:ℝ)^(l+1)))
          + s2 * g (Function.update y k (((b:ℝ)+1)/(2:ℝ)^(l+1))) := by
      have h := hint (l+1) k g y hy
      simpa only [← hb, ← hs2, Nat.cast_add, Nat.cast_one] using h
    have huy : (2:ℝ)^(l+1) * y k = 2*(a:ℝ) + 2*s := by
      rw [pow_succ, hs]; ring
    have hu0' : (0:ℝ) ≤ (2:ℝ)^(l+1) * y k := by positivity
    have hb_le : (b:ℝ) ≤ 2*(a:ℝ) + 2*s := by
      rw [← huy]; exact Nat.floor_le hu0'
    have hb_gt : 2*(a:ℝ) + 2*s < (b:ℝ) + 1 := by
      rw [← huy]; exact Nat.lt_floor_add_one _
    have hbLt : b < 2*a + 2 := by
      have h : (b:ℝ) < ((2*a + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h
    have hge : 2*a ≤ b := by
      have h : ((2*a : ℕ) : ℝ) < (b:ℝ) + 1 := by push_cast; linarith
      have h' : 2*a < b + 1 := by exact_mod_cast h
      omega
    unfold deltaCoord
    rcases lt_or_ge (2*s) 1 with hc | hc
    · have hbval : b = 2*a := by
        have hlt' : b < 2*a + 1 := by
          have h : (b:ℝ) < ((2*a + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast h
        omega
      have hs2val : s2 = 2*s := by
        rw [hs2, hbval]; push_cast; linarith
      have harg1 : ((b:ℝ)/(2:ℝ)^(l+1)) = (a:ℝ)/(2:ℝ)^l := by
        rw [hbval]; push_cast; rw [pow_succ]; field_simp; try ring
      have harg2 : (((b:ℝ)+1)/(2:ℝ)^(l+1)) = ((a:ℝ)+1/2)/(2:ℝ)^l := by
        rw [hbval]; push_cast; rw [pow_succ]; field_simp; try ring
      rw [hB, hA, hs2val, harg1, harg2]
      have hmin : min s (1-s) = s := min_eq_left (by linarith)
      rw [hmin]
      ring
    · have hbval : b = 2*a + 1 := by
        have hgt' : 2*a < b := by
          have h : ((2*a : ℕ) : ℝ) < (b:ℝ) := by push_cast; linarith
          exact_mod_cast h
        omega
      have hs2val : s2 = 2*s - 1 := by
        rw [hs2, hbval]; push_cast; linarith
      have harg1 : ((b:ℝ)/(2:ℝ)^(l+1)) = ((a:ℝ)+1/2)/(2:ℝ)^l := by
        rw [hbval]; push_cast; rw [pow_succ]; field_simp; try ring
      have harg2 : (((b:ℝ)+1)/(2:ℝ)^(l+1)) = ((a:ℝ)+1)/(2:ℝ)^l := by
        rw [hbval]; push_cast; rw [pow_succ]; field_simp; try ring
      rw [hB, hA, hs2val, harg1, harg2]
      have hmin : min s (1-s) = 1-s := min_eq_right (by linarith)
      rw [hmin]
      ring
  have hdecB : ∀ (k : Fin d) (g : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ),
      (0 ≤ z k ∧ z k ≤ 1) →
      interpCoord d 0 k g z
        = ∑ ν : Fin 3,
            (if (ν : ℕ) = 0 then (1 - z k) else if (ν : ℕ) = 1 then z k else 0) *
              g (Function.update z k (if (ν : ℕ) = 0 then 0 else 1)) := by
    intro k g z hz
    rw [h0 k g z hz]
    rw [Fin.sum_univ_three]
    simp
  have hdecA : ∀ (k : Fin d) (g : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ),
      (0 ≤ z k ∧ z k ≤ 1) →
      deltaCoord d k (lev k) g z
        = ∑ ν : Fin 3,
            ((2 * min ((2:ℝ)^(lev k) * z k - (Nat.floor ((2:ℝ)^(lev k) * z k) : ℝ))
                      (1 - ((2:ℝ)^(lev k) * z k - (Nat.floor ((2:ℝ)^(lev k) * z k) : ℝ))))
              * weightStep ν)
              * g (Function.update z k (dyadicMid (lev k) (Nat.floor ((2:ℝ)^(lev k) * z k))
                  + shiftStep ν * (hScale (lev k) / 2))) := by
    intro k g z hz
    set a0 : ℕ := Nat.floor ((2:ℝ)^(lev k) * z k) with ha0
    rw [hdelta (lev k) k g z hz]
    have hs0 : shiftStep (0:Fin 3) = -1 := by simp [shiftStep]
    have hs1 : shiftStep (1:Fin 3) = 0 := by simp [shiftStep]
    have hs2 : shiftStep (2:Fin 3) = 1 := by simp [shiftStep]
    have hw0 : weightStep (0:Fin 3) = -1/2 := by simp [weightStep]
    have hw1 : weightStep (1:Fin 3) = 1 := by simp [weightStep]
    have hw2 : weightStep (2:Fin 3) = -1/2 := by simp [weightStep]
    have e0 : dyadicMid (lev k) a0 + (-1) * (hScale (lev k) / 2) = (a0:ℝ)/(2:ℝ)^(lev k) := by
      simp only [dyadicMid, hScale]; ring
    have e1 : dyadicMid (lev k) a0 + 0 * (hScale (lev k) / 2) = ((a0:ℝ)+1/2)/(2:ℝ)^(lev k) := by
      simp only [dyadicMid, hScale]; ring
    have e2 : dyadicMid (lev k) a0 + 1 * (hScale (lev k) / 2) = ((a0:ℝ)+1)/(2:ℝ)^(lev k) := by
      simp only [dyadicMid, hScale]; ring
    rw [Fin.sum_univ_three, hs0, hs1, hs2, hw0, hw1, hw2, e0, e1, e2]
    ring

  have hcornersum : ∀ (w : Fin d → ℝ), (∀ k, 0 ≤ w k) → (∀ k, w k ≤ 1) →
      (∑ eps : (k : Fin d) → Fin 2,
        ∏ k : Fin d, (if (eps k : ℕ) = 0 then 1 - w k else w k)) = 1 := by
    intro w hw0 hw1
    rw [← Fintype.piFinset_univ]
    rw [← Finset.prod_univ_sum (t := fun _ : Fin d => (Finset.univ : Finset (Fin 2)))
      (f := fun (k : Fin d) (j : Fin 2) => if (j : ℕ) = 0 then 1 - w k else w k)]
    apply Finset.prod_eq_one
    intro k _
    rw [Fin.sum_univ_two]
    simp
    try ring

  set P : ℝ := ∏ k ∈ A, 2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                          (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))) with hP
  set C : ((k : Fin d) → Fin 2) → ℝ := fun eps =>
      P * (∏ k : Fin d, if (eps k : ℕ) = 0 then 1 - (if k ∈ A then 0 else x k) else (if k ∈ A then 0 else x k)) with hCdef
  set aa : Fin d → ℕ := fun k => min (Nat.floor ((2:ℝ)^(levEff d A lev k) * x k)) ((2 ^ levEff d A lev k) - 1) with hadef
  have hcollapse : ∀ (k0 : Fin d) (X : ((k : Fin d) → Fin 3) → ℝ),
      (∀ ν ν', (∀ k, k ≠ k0 → ν k = ν' k) → X ν = X ν') →
      ∀ j : Fin 3, (∑ ν : (k : Fin d) → Fin 3, (if ν k0 = 0 then X ν else 0))
        = ∑ ν : (k : Fin d) → Fin 3, (if ν k0 = j then X ν else 0) := by
    intro k0 X hX j
    set ψ : Fin 3 → Fin 3 := fun m => if m = 0 then j else if m = j then 0 else m with hψ
    have hψψ : ∀ m : Fin 3, ψ (ψ m) = m := by
      intro m
      fin_cases j <;> fin_cases m <;> simp [hψ]
    have hψj : ∀ m : Fin 3, (ψ m = j) ↔ (m = 0) := by
      intro m
      fin_cases j <;> fin_cases m <;> simp [hψ]
    set σ : ((k : Fin d) → Fin 3) → ((k : Fin d) → Fin 3) :=
      fun ν k => if k = k0 then ψ (ν k0) else ν k with hσ
    have hσk : ∀ ν, σ ν k0 = ψ (ν k0) := by
      intro ν
      rw [hσ]
      show (if k0 = k0 then ψ (ν k0) else ν k0) = ψ (ν k0)
      rw [if_pos rfl]
    have hσo : ∀ ν (k : Fin d), k ≠ k0 → σ ν k = ν k := by
      intro ν k hk
      rw [hσ]
      show (if k = k0 then ψ (ν k0) else ν k) = ν k
      rw [if_neg hk]
    have hσinv : ∀ ν, σ (σ ν) = ν := by
      intro ν
      funext k
      by_cases hk : k = k0
      · subst hk; rw [hσk, hσk, hψψ]
      · rw [hσo (σ ν) k hk, hσo ν k hk]
    have hσinj : Function.Injective σ := by
      intro a b hab
      have h2 := congrArg σ hab
      rwa [hσinv, hσinv] at h2
    have hXσ : ∀ ν, X (σ ν) = X ν := by
      intro ν
      exact hX (σ ν) ν (fun k hk => hσo ν k hk)
    refine Finset.sum_bij
      (fun ν (_ : ν ∈ (Finset.univ : Finset ((k : Fin d) → Fin 3))) => σ ν)
      (fun ν _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab; exact hσinj hab
    · intro b _
      exact ⟨σ b, Finset.mem_univ _, hσinv b⟩
    · intro a _
      show (if a k0 = 0 then X a else 0) = (if σ a k0 = j then X (σ a) else 0)
      have hkey : (σ a k0 = j) ↔ (a k0 = 0) := by rw [hσk]; exact hψj (a k0)
      by_cases h : a k0 = 0
      · rw [if_pos h, if_pos (hkey.mpr h), hXσ]
      · rw [if_neg h, if_neg (fun hc => h (hkey.mp hc))]
  set Wk : (k : Fin d) → (Fin d → ℝ) → Fin 3 → ℝ := fun k z j =>
      if k ∈ A then (2 * min ((2:ℝ)^(lev k) * z k - (Nat.floor ((2:ℝ)^(lev k) * z k) : ℝ))
                              (1 - ((2:ℝ)^(lev k) * z k - (Nat.floor ((2:ℝ)^(lev k) * z k) : ℝ)))) * weightStep j
      else (if (j : ℕ) = 0 then 1 - z k else if (j : ℕ) = 1 then z k else 0) with hWk
  set Pk : (k : Fin d) → (Fin d → ℝ) → Fin 3 → ℝ := fun k z j =>
      if k ∈ A then dyadicMid (lev k) (Nat.floor ((2:ℝ)^(lev k) * z k)) + shiftStep j * (hScale (lev k) / 2)
      else (if (j : ℕ) = 0 then 0 else 1) with hPk
  have hprod_gen : ∀ (l : List (Fin d)), l.Nodup → ∀ (g : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ),
      (∀ i : Fin d, 0 ≤ z i ∧ z i ≤ 1) →
      ((l.foldl (fun (g : (Fin d → ℝ) → ℝ) (k : Fin d) =>
          if k ∈ A then deltaCoord d k (lev k) g else interpCoord d 0 k g) g)) z
        = ∑ ν : (k : Fin d) → Fin 3,
            (∏ k : Fin d, if k ∈ l then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0))
              * g (fun k : Fin d => if k ∈ l then Pk k z (ν k) else z k) := by
    intro l
    induction l with
    | nil =>
      intro _ g z hz
      have hfac : (∑ ν : (k : Fin d) → Fin 3,
          ∏ k : Fin d, (if (ν k : ℕ) = 0 then (1:ℝ) else 0)) = 1 := by
        rw [← Fintype.piFinset_univ]
        rw [← Finset.prod_univ_sum (t := fun _ : Fin d => (Finset.univ : Finset (Fin 3)))
          (f := fun (k : Fin d) (j : Fin 3) => if (j : ℕ) = 0 then (1:ℝ) else 0)]
        apply Finset.prod_eq_one
        intro k _
        rw [Fin.sum_univ_three]
        simp
      show g z = ∑ ν : (k : Fin d) → Fin 3,
          (∏ k : Fin d, (if (ν k : ℕ) = 0 then (1:ℝ) else 0)) * g z
      rw [← Finset.sum_mul, hfac, one_mul]
    | cons k0 l ih =>
      intro hl g z hz
      obtain ⟨hk0l, hlnod⟩ := List.nodup_cons.mp hl
      rw [List.foldl_cons]
      rw [ih hlnod (if k0 ∈ A then deltaCoord d k0 (lev k0) g else interpCoord d 0 k0 g) z hz]
      have hpsplit : ∀ (f : Fin d → ℝ),
          (∏ k : Fin d, f k) = f k0 * ∏ k ∈ (Finset.univ.erase k0), f k := by
        intro f
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ k0)]
        rw [Finset.prod_insert (Finset.notMem_erase k0 (Finset.univ))]
      set Q : ((k : Fin d) → Fin 3) → Fin d → ℝ :=
        fun ν k => if k ∈ l then Pk k z (ν k) else z k with hQ
      have hQk0 : ∀ ν, Q ν k0 = z k0 := by
        intro ν
        rw [hQ]
        show (if k0 ∈ l then Pk k0 z (ν k0) else z k0) = z k0
        rw [if_neg hk0l]
      have hQmem : ∀ ν, 0 ≤ Q ν k0 ∧ Q ν k0 ≤ 1 := by
        intro ν
        rw [hQk0 ν]
        exact hz k0
      have hmemCons : ∀ k : Fin d, k ≠ k0 → (k ∈ (k0 :: l) ↔ k ∈ l) := by
        intro k hk
        rw [List.mem_cons]
        constructor
        · rintro (h | h)
          · exact absurd h hk
          · exact h
        · exact Or.inr
      have hstep : ∀ ν : (k : Fin d) → Fin 3,
          (if k0 ∈ A then deltaCoord d k0 (lev k0) g else interpCoord d 0 k0 g) (Q ν)
            = ∑ j : Fin 3, Wk k0 z j * g (Function.update (Q ν) k0 (Pk k0 z j)) := by
        intro ν
        by_cases hA : k0 ∈ A
        · rw [if_pos hA, hdecA k0 g (Q ν) (hQmem ν)]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp [hWk, hPk, hQk0 ν, hA]
        · rw [if_neg hA, hdecB k0 g (Q ν) (hQmem ν)]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp [hWk, hPk, hQk0 ν, hA]
      set Ab : ((k : Fin d) → Fin 3) → ℝ :=
        fun ν => ∏ k ∈ (Finset.univ.erase k0), (if k ∈ l then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0)) with hAb
      have hAeq : ∀ ν : (k : Fin d) → Fin 3,
          (∏ k : Fin d, if k ∈ l then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0))
            = (if (ν k0 : ℕ) = 0 then (1:ℝ) else 0) * Ab ν := by
        intro ν
        have hpA : (∏ k : Fin d, if k ∈ l then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0))
            = (if k0 ∈ l then Wk k0 z (ν k0) else (if (ν k0 : ℕ) = 0 then 1 else 0))
              * ∏ k ∈ (Finset.univ.erase k0), (if k ∈ l then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0)) :=
          hpsplit (fun k => if k ∈ l then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0))
        rw [hpA]
        have hk : (if k0 ∈ l then Wk k0 z (ν k0) else (if (ν k0 : ℕ) = 0 then 1 else 0))
            = (if (ν k0 : ℕ) = 0 then (1:ℝ) else 0) := by rw [if_neg hk0l]
        simp only [hAb, hk]
      have hBeq : ∀ ν : (k : Fin d) → Fin 3,
          (∏ k : Fin d, if k ∈ (k0 :: l) then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0))
            = Ab ν * Wk k0 z (ν k0) := by
        intro ν
        have hpB : (∏ k : Fin d, if k ∈ (k0 :: l) then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0))
            = (if k0 ∈ (k0 :: l) then Wk k0 z (ν k0) else (if (ν k0 : ℕ) = 0 then 1 else 0))
              * ∏ k ∈ (Finset.univ.erase k0), (if k ∈ (k0 :: l) then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0)) :=
          hpsplit (fun k => if k ∈ (k0 :: l) then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0))
        rw [hpB]
        have hk : (if k0 ∈ (k0 :: l) then Wk k0 z (ν k0) else (if (ν k0 : ℕ) = 0 then 1 else 0))
            = Wk k0 z (ν k0) := by rw [if_pos (by simp)]
        have hpe : (∏ k ∈ (Finset.univ.erase k0), (if k ∈ (k0 :: l) then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0)))
            = Ab ν := by
          simp only [hAb]
          apply Finset.prod_congr rfl
          intro k hk'
          rw [Finset.mem_erase] at hk'
          by_cases h : k ∈ l
          · rw [if_pos ((hmemCons k hk'.1).mpr h), if_pos h]
          · rw [if_neg (fun hc => h ((hmemCons k hk'.1).mp hc)), if_neg h]
        rw [hk, hpe]
        exact mul_comm _ _

      have hUS : ∀ (β : Type) (ν' : (k : Fin d) → β) (v : β),
          Function.update ν' k0 v k0 = v := by
        intro β ν' v
        simp
      have hUN : ∀ (β : Type) (ν' : (k : Fin d) → β) (v : β) (k : Fin d), k ≠ k0 →
          Function.update ν' k0 v k = ν' k := by
        intro β ν' v k hk
        rw [Function.update_apply, if_neg hk]
      set Y : ((k : Fin d) → Fin 3) → Fin d → ℝ :=
        fun ν' k => if k ∈ (k0 :: l) then Pk k z (ν' k) else z k with hY
      have hYupd : ∀ (ν : (k : Fin d) → Fin 3) (j : Fin 3),
          Function.update (Q ν) k0 (Pk k0 z j) = Y (Function.update ν k0 j) := by
        intro ν j
        funext k
        by_cases hk : k = k0
        · rw [hk, hUS ℝ (Q ν) (Pk k0 z j), hY]
          show Pk k0 z j = (if k0 ∈ (k0 :: l) then Pk k0 z (Function.update ν k0 j k0) else z k0)
          rw [hUS (Fin 3) ν j, if_pos (by simp)]
        · rw [hUN ℝ (Q ν) (Pk k0 z j) k hk, hQ, hY]
          show (if k ∈ l then Pk k z (ν k) else z k)
            = (if k ∈ (k0 :: l) then Pk k z (Function.update ν k0 j k) else z k)
          rw [hUN (Fin 3) ν j k hk]
          by_cases h : k ∈ l
          · rw [if_pos ((hmemCons k hk).mpr h), if_pos h]
          · rw [if_neg (fun hc => h ((hmemCons k hk).mp hc)), if_neg h]
      have h1 : (∑ ν : (k : Fin d) → Fin 3,
          (∏ k : Fin d, if k ∈ l then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0))
            * ((if k0 ∈ A then deltaCoord d k0 (lev k0) g else interpCoord d 0 k0 g) (Q ν)))
          = ∑ ν : (k : Fin d) → Fin 3,
              (∏ k : Fin d, if k ∈ l then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0))
                * (∑ j : Fin 3, Wk k0 z j * g (Function.update (Q ν) k0 (Pk k0 z j))) :=
        Finset.sum_congr rfl (fun ν _ => by rw [hstep ν])
      rw [h1]
      have h2 : (∑ ν : (k : Fin d) → Fin 3,
              (∏ k : Fin d, if k ∈ l then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0))
                * (∑ j : Fin 3, Wk k0 z j * g (Function.update (Q ν) k0 (Pk k0 z j))))
          = ∑ ν : (k : Fin d) → Fin 3,
              ((if (ν k0 : ℕ) = 0 then (1:ℝ) else 0) * Ab ν)
                * (∑ j : Fin 3, Wk k0 z j * g (Y (Function.update ν k0 j))) := by
        refine Finset.sum_congr rfl (fun ν _ => ?_)
        rw [hAeq ν]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => by rw [hYupd ν j])
      rw [h2]
      have hupdeq : ∀ (ν ν' : (k : Fin d) → Fin 3) (j : Fin 3),
          (∀ k, k ≠ k0 → ν k = ν' k) → Function.update ν k0 j = Function.update ν' k0 j := by
        intro ν ν' j hagree
        funext k
        by_cases hk : k = k0
        · rw [hk, hUS (Fin 3) ν j, hUS (Fin 3) ν' j]
        · rw [hUN (Fin 3) ν j k hk, hUN (Fin 3) ν' j k hk, hagree k hk]
      have hAbeq : ∀ (ν ν' : (k : Fin d) → Fin 3), (∀ k, k ≠ k0 → ν k = ν' k) → Ab ν = Ab ν' := by
        intro ν ν' hagree
        simp only [hAb]
        apply Finset.prod_congr rfl
        intro k hk'
        rw [Finset.mem_erase] at hk'
        rw [hagree k hk'.1]
      have hind : ∀ (j : Fin 3) (ν ν' : (k : Fin d) → Fin 3), (∀ k, k ≠ k0 → ν k = ν' k) →
          Ab ν * (Wk k0 z j * g (Y (Function.update ν k0 j)))
            = Ab ν' * (Wk k0 z j * g (Y (Function.update ν' k0 j))) := by
        intro j ν ν' hagree
        rw [hAbeq ν ν' hagree, hupdeq ν ν' j hagree]
      have hcond : ∀ m : Fin 3, ((if (m : ℕ) = 0 then (1:ℝ) else 0) = (if m = 0 then (1:ℝ) else 0)) := by
        intro m
        by_cases h : m = 0
        · rw [h]; simp
        · have hh : ¬ ((m : ℕ) = 0) := fun hc => h (Fin.ext (by simpa using hc))
          rw [if_neg hh, if_neg h]
      have hself : ∀ ν : (k : Fin d) → Fin 3, Function.update ν k0 (ν k0) = ν := by
        intro ν
        funext k
        by_cases hk : k = k0
        · rw [hk, hUS (Fin 3) ν (ν k0)]
        · rw [hUN (Fin 3) ν (ν k0) k hk]
      have hYval : ∀ ν : (k : Fin d) → Fin 3,
          Y ν = fun k : Fin d => if k ∈ (k0 :: l) then Pk k z (ν k) else z k := by
        intro ν
        rw [hY]
      have s1 : ∀ ν : (k : Fin d) → Fin 3,
          ((if (ν k0 : ℕ) = 0 then (1:ℝ) else 0) * Ab ν)
              * (∑ j : Fin 3, Wk k0 z j * g (Y (Function.update ν k0 j)))
            = ∑ j : Fin 3,
                (if (ν k0 : ℕ) = 0 then (1:ℝ) else 0)
                  * (Ab ν * (Wk k0 z j * g (Y (Function.update ν k0 j)))) := by
        intro ν
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have s3 : ∀ j : Fin 3,
          (∑ ν : (k : Fin d) → Fin 3,
              (if (ν k0 : ℕ) = 0 then (1:ℝ) else 0) * (Ab ν * (Wk k0 z j * g (Y (Function.update ν k0 j)))))
            = ∑ ν : (k : Fin d) → Fin 3,
                (if ν k0 = j then Ab ν * (Wk k0 z j * g (Y (Function.update ν k0 j))) else 0) := by
        intro j
        have e1 : (∑ ν : (k : Fin d) → Fin 3,
              (if (ν k0 : ℕ) = 0 then (1:ℝ) else 0) * (Ab ν * (Wk k0 z j * g (Y (Function.update ν k0 j)))))
            = ∑ ν : (k : Fin d) → Fin 3,
                (if ν k0 = 0 then Ab ν * (Wk k0 z j * g (Y (Function.update ν k0 j))) else 0) := by
          apply Finset.sum_congr rfl
          intro ν _
          rw [hcond (ν k0)]
          by_cases h : ν k0 = 0
          · rw [if_pos h, if_pos h, one_mul]
          · rw [if_neg h, if_neg h, zero_mul]
        rw [e1]
        exact hcollapse k0 (fun ν => Ab ν * (Wk k0 z j * g (Y (Function.update ν k0 j)))) (hind j) j
      calc (∑ ν : (k : Fin d) → Fin 3,
              ((if (ν k0 : ℕ) = 0 then (1:ℝ) else 0) * Ab ν)
                * (∑ j : Fin 3, Wk k0 z j * g (Y (Function.update ν k0 j))))
          = ∑ j : Fin 3, ∑ ν : (k : Fin d) → Fin 3,
              (if (ν k0 : ℕ) = 0 then (1:ℝ) else 0) * (Ab ν * (Wk k0 z j * g (Y (Function.update ν k0 j)))) := by
            rw [Finset.sum_congr rfl (fun ν _ => s1 ν), Finset.sum_comm]
        _ = ∑ j : Fin 3, ∑ ν : (k : Fin d) → Fin 3,
              (if ν k0 = j then Ab ν * (Wk k0 z j * g (Y (Function.update ν k0 j))) else 0) :=
            Finset.sum_congr rfl (fun j _ => s3 j)
        _ = ∑ ν : (k : Fin d) → Fin 3,
              Ab ν * (Wk k0 z (ν k0) * g (Y (Function.update ν k0 (ν k0)))) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro ν _
            rw [Finset.sum_eq_single (ν k0)]
            · rw [if_pos rfl]
            · intro b _ hb
              rw [if_neg]
              exact fun h => hb h.symm
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ ν : (k : Fin d) → Fin 3,
              (∏ k : Fin d, if k ∈ (k0 :: l) then Wk k z (ν k) else (if (ν k : ℕ) = 0 then 1 else 0))
                * g (fun k : Fin d => if k ∈ (k0 :: l) then Pk k z (ν k) else z k) := by
            apply Finset.sum_congr rfl
            intro ν _
            rw [hself ν, hYval ν, hBeq ν]
            ring
  have hmem_fr : ∀ k : Fin d, k ∈ List.finRange d := by
    intro k
    simp
  have hprodx : ULambda d A lev f x
      = ∑ ν : (k : Fin d) → Fin 3,
          (∏ k : Fin d, Wk k x (ν k)) * f (fun k : Fin d => Pk k x (ν k)) := by
    rw [show ULambda d A lev f x = ((List.finRange d).foldl
        (fun (g : (Fin d → ℝ) → ℝ) (k : Fin d) =>
          if k ∈ A then deltaCoord d k (lev k) g else interpCoord d 0 k g) f) x from rfl]
    rw [hprod_gen (List.finRange d) (List.nodup_finRange d) f x hmem]
    apply Finset.sum_congr rfl
    intro ν _
    have e1 : (∏ k : Fin d, if k ∈ List.finRange d then Wk k x (ν k) else (if (ν k : ℕ) = 0 then 1 else 0))
        = ∏ k : Fin d, Wk k x (ν k) :=
      Finset.prod_congr rfl (fun k _ => by rw [if_pos (hmem_fr k)])
    have e2 : (fun k : Fin d => if k ∈ List.finRange d then Pk k x (ν k) else x k)
        = (fun k : Fin d => Pk k x (ν k)) := by
      funext k
      rw [if_pos (hmem_fr k)]
    rw [e1, e2]
  have hWk_in : ∀ (k : Fin d), k ∈ A → ∀ (j : Fin 3),
      Wk k x j = (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                        (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))))
                    * weightStep j := by
    intro k hk j
    simp only [hWk, if_pos hk]
  have hWk_out : ∀ (k : Fin d), k ∉ A → ∀ (j : Fin 3),
      Wk k x j = (if (j : ℕ) = 0 then 1 - x k else if (j : ℕ) = 1 then x k else 0) := by
    intro k hk j
    simp only [hWk, if_neg hk]
  have hPk_in : ∀ (k : Fin d), k ∈ A → ∀ (j : Fin 3),
      Pk k x j = dyadicMid (lev k) (Nat.floor ((2:ℝ)^(lev k) * x k))
        + shiftStep j * (hScale (lev k) / 2) := by
    intro k hk j
    simp only [hPk, if_pos hk]
  have hPk_out : ∀ (k : Fin d), k ∉ A → ∀ (j : Fin 3),
      Pk k x j = (if (j : ℕ) = 0 then 0 else 1) := by
    intro k hk j
    simp only [hPk, if_neg hk]
  set pe : ((k : Fin d) → Fin 3) → (k : Fin d) → Fin 2 := fun eps k =>
      ⟨if (eps k : ℕ) = 0 then 0 else 1, by split <;> omega⟩ with hpe


  have hidentity : ULambda d A lev f x
      = ∑ eps : (k : Fin d) → Fin 2, C eps * mixedCenterDiff d A lev f (epsVal eps) aa := by
    rw [hprodx]
    have hexp : (∑ eps : (k : Fin d) → Fin 2, C eps * mixedCenterDiff d A lev f (epsVal eps) aa)
        = ∑ eps : (k : Fin d) → Fin 2, C eps *
            (∑ ν : (k : Fin d) → Fin 3,
              (∏ k : Fin d, if k ∈ A then weightStep (ν k) else if ν k = 0 then (1:ℝ) else 0) *
                f (fun k : Fin d =>
                  if k ∈ A then dyadicMid (lev k) (aa k) + shiftStep (ν k) * (hScale (lev k) / 2)
                  else epsVal eps k)) := by
      apply Finset.sum_congr rfl
      intro eps _
      simp only [mixedCenterDiff]
    rw [hexp]
    by_cases hbad : ∃ k ∈ A, Nat.floor ((2:ℝ)^(lev k) * x k) = 2 ^ lev k
    · obtain ⟨kb, hkbA, hkbf⟩ := hbad
      have hcast2 : (((2:ℕ)^(lev kb) : ℕ) : ℝ) = (2:ℝ)^(lev kb) := by push_cast; ring
      have hb_le : (2:ℝ)^(lev kb) * x kb ≤ (2:ℝ)^(lev kb) := by
        have hp : (0:ℝ) ≤ (2:ℝ)^(lev kb) := by positivity
        calc (2:ℝ)^(lev kb) * x kb ≤ (2:ℝ)^(lev kb) * 1 :=
              mul_le_mul_of_nonneg_left (hmem kb).2 hp
          _ = (2:ℝ)^(lev kb) := mul_one _
      have hb_ge : (2:ℝ)^(lev kb) ≤ (2:ℝ)^(lev kb) * x kb := by
        have h := Nat.floor_le (mul_nonneg (show (0:ℝ) ≤ (2:ℝ)^(lev kb) by positivity) (hmem kb).1)
        rw [hkbf] at h
        rwa [hcast2] at h
      have hx1 : x kb = 1 := by
        have hp : (0:ℝ) < (2:ℝ)^(lev kb) := by positivity
        have heq : (2:ℝ)^(lev kb) * x kb = (2:ℝ)^(lev kb) * 1 := by
          rw [mul_one]
          exact le_antisymm hb_le hb_ge
        exact mul_left_cancel₀ (ne_of_gt hp) heq
      have hs : (2:ℝ)^(lev kb) * x kb - (Nat.floor ((2:ℝ)^(lev kb) * x kb) : ℝ) = 0 := by
        rw [hkbf, hcast2, hx1, mul_one, sub_self]
      have hcval0 : 2 * min ((2:ℝ)^(lev kb) * x kb - (Nat.floor ((2:ℝ)^(lev kb) * x kb) : ℝ))
                          (1 - ((2:ℝ)^(lev kb) * x kb - (Nat.floor ((2:ℝ)^(lev kb) * x kb) : ℝ))) = 0 := by
        rw [hs]
        norm_num
      have hPz : P = 0 := by
        rw [hP]
        exact Finset.prod_eq_zero hkbA hcval0
      have hCz : ∀ eps : (k : Fin d) → Fin 2, C eps = 0 := by
        intro eps
        simp only [hCdef, hPz, zero_mul]
      have hLz : (∑ ν : (k : Fin d) → Fin 3,
          (∏ k : Fin d, Wk k x (ν k)) * f (fun k : Fin d => Pk k x (ν k))) = 0 := by
        apply Finset.sum_eq_zero
        intro ν _
        have hpz : (∏ k : Fin d, Wk k x (ν k)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ kb)
            (by rw [hWk_in kb hkbA (ν kb), hcval0, zero_mul])
        rw [hpz, zero_mul]
      have hRz : (∑ eps : (k : Fin d) → Fin 2, C eps *
          (∑ ν : (k : Fin d) → Fin 3,
            (∏ k : Fin d, if k ∈ A then weightStep (ν k) else if ν k = 0 then (1:ℝ) else 0) *
              f (fun k : Fin d =>
                if k ∈ A then dyadicMid (lev k) (aa k) + shiftStep (ν k) * (hScale (lev k) / 2)
                else epsVal eps k))) = 0 := by
        apply Finset.sum_eq_zero
        intro eps _
        rw [hCz eps, zero_mul]
      rw [hLz, hRz]
    · have hne : ∀ k : Fin d, k ∈ A → Nat.floor ((2:ℝ)^(lev k) * x k) ≠ 2 ^ lev k := by
        intro k hkA h
        exact hbad ⟨k, hkA, h⟩
      have hleA : ∀ k : Fin d, k ∈ A → Nat.floor ((2:ℝ)^(lev k) * x k) ≤ 2 ^ lev k - 1 := by
        intro k hkA
        have hp : (0:ℝ) ≤ (2:ℝ)^(lev k) * x k := mul_nonneg (by positivity) (hmem k).1
        have h1 : (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ) ≤ (2:ℝ)^(lev k) * x k := Nat.floor_le hp
        have h2 : (2:ℝ)^(lev k) * x k ≤ (2:ℝ)^(lev k) := by
          have hp0 : (0:ℝ) ≤ (2:ℝ)^(lev k) := by positivity
          calc (2:ℝ)^(lev k) * x k ≤ (2:ℝ)^(lev k) * 1 := mul_le_mul_of_nonneg_left (hmem k).2 hp0
            _ = (2:ℝ)^(lev k) := mul_one _
        have h3 : ((2 ^ lev k : ℕ) : ℝ) = (2:ℝ)^(lev k) := by push_cast; ring
        have h4 : Nat.floor ((2:ℝ)^(lev k) * x k) ≤ 2 ^ lev k := by
          have h5 : ((Nat.floor ((2:ℝ)^(lev k) * x k) : ℕ) : ℝ) ≤ ((2 ^ lev k : ℕ) : ℝ) := by
            rw [h3]; linarith
          exact_mod_cast h5
        have h6 : Nat.floor ((2:ℝ)^(lev k) * x k) < 2 ^ lev k :=
          lt_of_le_of_ne h4 (hne k hkA)
        omega
      have haaA : ∀ k : Fin d, k ∈ A → aa k = Nat.floor ((2:ℝ)^(lev k) * x k) := by
        intro k hkA
        have hle' : levEff d A lev k = lev k := by simp only [levEff, if_pos hkA]
        simp only [hadef, hle']
        exact min_eq_left (hleA k hkA)
      have hPtA : ∀ (k : Fin d), k ∈ A → ∀ (j : Fin 3),
          Pk k x j = dyadicMid (lev k) (aa k) + shiftStep j * (hScale (lev k) / 2) := by
        intro k hkA j
        rw [hPk_in k hkA j, ← haaA k hkA]
      have hLform : (∑ ν : (k : Fin d) → Fin 3,
          (∏ k : Fin d, Wk k x (ν k)) * f (fun k : Fin d => Pk k x (ν k)))
          = ∑ ν : (k : Fin d) → Fin 3,
              (∏ k : Fin d, if k ∈ A then
                  (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                          (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))) * weightStep (ν k)
                else (if (ν k : ℕ) = 0 then 1 - x k else if (ν k : ℕ) = 1 then x k else 0))
                * f (fun k : Fin d => if k ∈ A then
                    dyadicMid (lev k) (aa k) + shiftStep (ν k) * (hScale (lev k) / 2)
                  else (if (ν k : ℕ) = 0 then 0 else 1)) := by
        apply Finset.sum_congr rfl
        intro ν _
        have h1 : (∏ k : Fin d, Wk k x (ν k)) = ∏ k : Fin d, (if k ∈ A then
              (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                      (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))) * weightStep (ν k)
            else (if (ν k : ℕ) = 0 then 1 - x k else if (ν k : ℕ) = 1 then x k else 0)) := by
          apply Finset.prod_congr rfl
          intro k _
          by_cases hk : k ∈ A
          · rw [hWk_in k hk (ν k), if_pos hk]
          · rw [hWk_out k hk (ν k), if_neg hk]
        have h2 : (fun k : Fin d => Pk k x (ν k))
            = (fun k : Fin d => if k ∈ A then
                dyadicMid (lev k) (aa k) + shiftStep (ν k) * (hScale (lev k) / 2)
              else (if (ν k : ℕ) = 0 then 0 else 1)) := by
          funext k
          by_cases hk : k ∈ A
          · rw [hPtA k hk (ν k), if_pos hk]
          · rw [hPk_out k hk (ν k), if_neg hk]
        rw [h1, h2]
      have hRform : (∑ eps : (k : Fin d) → Fin 2, C eps *
            (∑ ν : (k : Fin d) → Fin 3,
              (∏ k : Fin d, if k ∈ A then weightStep (ν k) else if ν k = 0 then (1:ℝ) else 0) *
                f (fun k : Fin d =>
                  if k ∈ A then dyadicMid (lev k) (aa k) + shiftStep (ν k) * (hScale (lev k) / 2)
                  else epsVal eps k)))
          = ∑ eps : (k : Fin d) → Fin 2, ∑ ν : (k : Fin d) → Fin 3,
              (P * ∏ k : Fin d, if (eps k : ℕ) = 0 then 1 - (if k ∈ A then 0 else x k) else (if k ∈ A then 0 else x k))
                * (∏ k : Fin d, if k ∈ A then weightStep (ν k) else if ν k = 0 then (1:ℝ) else 0)
                * f (fun k : Fin d =>
                  if k ∈ A then dyadicMid (lev k) (aa k) + shiftStep (ν k) * (hScale (lev k) / 2)
                  else epsVal eps k) := by
        apply Finset.sum_congr rfl
        intro eps _
        rw [hCdef, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ν _
        ring
      have hpair : (∑ p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3),
            (P * ∏ k : Fin d, if (p.1 k : ℕ) = 0 then 1 - (if k ∈ A then 0 else x k) else (if k ∈ A then 0 else x k))
              * (∏ k : Fin d, if k ∈ A then weightStep (p.2 k) else if p.2 k = 0 then (1:ℝ) else 0)
              * f (fun k : Fin d =>
                if k ∈ A then dyadicMid (lev k) (aa k) + shiftStep (p.2 k) * (hScale (lev k) / 2)
                else epsVal p.1 k))
          = ∑ eps : (k : Fin d) → Fin 2, ∑ ν : (k : Fin d) → Fin 3,
              (P * ∏ k : Fin d, if (eps k : ℕ) = 0 then 1 - (if k ∈ A then 0 else x k) else (if k ∈ A then 0 else x k))
                * (∏ k : Fin d, if k ∈ A then weightStep (ν k) else if ν k = 0 then (1:ℝ) else 0)
                * f (fun k : Fin d =>
                  if k ∈ A then dyadicMid (lev k) (aa k) + shiftStep (ν k) * (hScale (lev k) / 2)
                  else epsVal eps k) := by
        rw [Fintype.sum_prod_type]
      set Φ : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3) → ((k : Fin d) → Fin 3) :=
        fun p k => if k ∈ A then p.2 k else if (p.1 k : ℕ) = 0 then 0 else 1 with hΦ
      set δ : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3) → ℝ :=
        fun p => ∏ k : Fin d,
          if k ∈ A then (if (p.1 k : ℕ) = 0 then (1:ℝ) else 0)
          else (if p.2 k = 0 then (1:ℝ) else 0) with hδ
      have hcore : (∑ ν : (k : Fin d) → Fin 3,
              (∏ k : Fin d, if k ∈ A then
                  (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                          (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))) * weightStep (ν k)
                else (if (ν k : ℕ) = 0 then 1 - x k else if (ν k : ℕ) = 1 then x k else 0))
                * f (fun k : Fin d => if k ∈ A then
                    dyadicMid (lev k) (aa k) + shiftStep (ν k) * (hScale (lev k) / 2)
                  else (if (ν k : ℕ) = 0 then 0 else 1)))
          = ∑ p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3),
              (P * ∏ k : Fin d, if (p.1 k : ℕ) = 0 then 1 - (if k ∈ A then 0 else x k) else (if k ∈ A then 0 else x k))
                * (∏ k : Fin d, if k ∈ A then weightStep (p.2 k) else if p.2 k = 0 then (1:ℝ) else 0)
                * f (fun k : Fin d =>
                  if k ∈ A then dyadicMid (lev k) (aa k) + shiftStep (p.2 k) * (hScale (lev k) / 2)
                  else epsVal p.1 k) := by
        have hcurry : ∀ (H : ((k : Fin d) → Fin 2 × Fin 3) → ℝ),
            (∑ p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3), H (fun k => (p.1 k, p.2 k)))
              = ∑ q : (k : Fin d) → Fin 2 × Fin 3, H q := by
          intro H
          refine Finset.sum_bij
            (fun p (_ : p ∈ (Finset.univ : Finset (((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3)))) =>
              fun k => (p.1 k, p.2 k)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro a _ b _ hab
            have h1 : a.1 = b.1 := funext (fun k => congrArg (fun z : Fin 2 × Fin 3 => z.1) (congrFun hab k))
            have h2 : a.2 = b.2 := funext (fun k => congrArg (fun z : Fin 2 × Fin 3 => z.2) (congrFun hab k))
            exact Prod.ext h1 h2
          · intro b _
            exact ⟨(fun k => (b k).1, fun k => (b k).2), Finset.mem_univ _, by funext k; rfl⟩
          · intro a _
            rfl
        have hper : ∀ (k : Fin d) (j : Fin 3),
            (∑ x : Fin 2 × Fin 3,
              (if (if k ∈ A then x.2 else (if ((x.1 : ℕ) = 0) then (0 : Fin 3) else 1)) = j
                then (if k ∈ A then (if ((x.1 : ℕ) = 0) then (1:ℝ) else 0)
                  else (if x.2 = 0 then (1:ℝ) else 0)) else 0))
              = (if k ∈ A then (1:ℝ) else (if (j : ℕ) = 2 then 0 else 1)) := by
          intro k j
          by_cases hk : k ∈ A
          · simp only [if_pos hk]
            have inner : ∀ e : Fin 2,
                (∑ m : Fin 3, (if m = j then (if ((e : ℕ) = 0) then (1:ℝ) else 0) else 0))
                  = (if ((e : ℕ) = 0) then (1:ℝ) else 0) := by
              intro e
              rw [Finset.sum_eq_single j]
              · rw [if_pos rfl]
              · intro b _ hb; rw [if_neg hb]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [Fintype.sum_prod_type]
            change (∑ e : Fin 2, ∑ m : Fin 3,
              (if m = j then (if ((e : ℕ) = 0) then (1:ℝ) else 0) else 0)) = 1
            rw [Finset.sum_congr rfl (fun e _ => inner e), Fin.sum_univ_two]
            simp
          · simp only [if_neg hk]
            have inner : ∀ e : Fin 2,
                (∑ m : Fin 3, (if (if ((e : ℕ) = 0) then (0 : Fin 3) else 1) = j
                  then (if m = 0 then (1:ℝ) else 0) else 0))
                  = (if (if ((e : ℕ) = 0) then (0 : Fin 3) else 1) = j then (1:ℝ) else 0) := by
              intro e
              by_cases hc : (if ((e : ℕ) = 0) then (0 : Fin 3) else 1) = j
              · simp only [if_pos hc]
                rw [Finset.sum_eq_single (0 : Fin 3)]
                · rw [if_pos rfl]
                · intro b _ hb; rw [if_neg hb]
                · intro h; exact absurd (Finset.mem_univ _) h
              · simp only [if_neg hc]
                simp
            rw [Fintype.sum_prod_type]
            change (∑ e : Fin 2, ∑ m : Fin 3,
              (if (if ((e : ℕ) = 0) then (0 : Fin 3) else 1) = j
                then (if m = 0 then (1:ℝ) else 0) else 0)) = (if (j : ℕ) = 2 then 0 else 1)
            rw [Finset.sum_congr rfl (fun e _ => inner e), Fin.sum_univ_two]
            fin_cases j <;> simp
        have hfacz : ∀ (ν : (k : Fin d) → Fin 3) (q : (k : Fin d) → Fin 2 × Fin 3),
            (if (fun k => if k ∈ A then (q k).2 else (if ((q k).1 : ℕ) = 0 then (0 : Fin 3) else 1)) = ν
              then (∏ k : Fin d, if k ∈ A then (if ((q k).1 : ℕ) = 0 then (1:ℝ) else 0)
                else (if (q k).2 = 0 then (1:ℝ) else 0))
              else 0)
            = ∏ k : Fin d,
                (if (if k ∈ A then (q k).2 else (if ((q k).1 : ℕ) = 0 then (0 : Fin 3) else 1)) = ν k
                  then (if k ∈ A then (if ((q k).1 : ℕ) = 0 then (1:ℝ) else 0)
                    else (if (q k).2 = 0 then (1:ℝ) else 0)) else 0) := by
          intro ν q
          by_cases hall : ∀ k, (if k ∈ A then (q k).2 else (if ((q k).1 : ℕ) = 0 then (0 : Fin 3) else 1)) = ν k
          · rw [if_pos (funext hall)]
            apply Finset.prod_congr rfl
            intro k _
            rw [if_pos (hall k)]
          · push_neg at hall
            obtain ⟨k0, hk0⟩ := hall
            rw [if_neg (fun hfeq => hk0 (congrFun hfeq k0))]
            rw [Finset.prod_eq_zero (Finset.mem_univ k0)]
            exact if_neg hk0
        have hfib1 : ∀ (ν : (k : Fin d) → Fin 3), (∀ k, k ∉ A → (ν k : ℕ) ≠ 2) →
            (∑ p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3),
              (if Φ p = ν then δ p else 0)) = 1 := by
          intro ν hgood
          have h1 : (∑ p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3),
              (if Φ p = ν then δ p else 0))
              = ∑ q : (k : Fin d) → Fin 2 × Fin 3,
                  (if (fun k => if k ∈ A then (q k).2 else (if ((q k).1 : ℕ) = 0 then (0 : Fin 3) else 1)) = ν
                    then (∏ k : Fin d, if k ∈ A then (if ((q k).1 : ℕ) = 0 then (1:ℝ) else 0)
                      else (if (q k).2 = 0 then (1:ℝ) else 0))
                    else 0) :=
            hcurry (fun q : (k : Fin d) → Fin 2 × Fin 3 =>
              (if (fun k => if k ∈ A then (q k).2 else (if ((q k).1 : ℕ) = 0 then (0 : Fin 3) else 1)) = ν
                then (∏ k : Fin d, if k ∈ A then (if ((q k).1 : ℕ) = 0 then (1:ℝ) else 0)
                  else (if (q k).2 = 0 then (1:ℝ) else 0))
                else 0))
          rw [h1]
          rw [Finset.sum_congr rfl (fun q _ => hfacz ν q)]
          rw [← Fintype.piFinset_univ]
          rw [← Finset.prod_univ_sum (t := fun _ : Fin d => (Finset.univ : Finset (Fin 2 × Fin 3)))
            (f := fun (k : Fin d) (x : Fin 2 × Fin 3) =>
              (if (if k ∈ A then x.2 else (if ((x.1 : ℕ) = 0) then (0 : Fin 3) else 1)) = ν k
                then (if k ∈ A then (if ((x.1 : ℕ) = 0) then (1:ℝ) else 0)
                  else (if x.2 = 0 then (1:ℝ) else 0)) else 0))]
          apply Finset.prod_eq_one
          intro k _
          rw [hper k (ν k)]
          by_cases hk : k ∈ A
          · rw [if_pos hk]
          · rw [if_neg hk, if_neg (hgood k hk)]
        have hcollapse2 : ∀ (L : ((k : Fin d) → Fin 3) → ℝ),
            (∀ (ν : (k : Fin d) → Fin 3), (∃ k, k ∉ A ∧ (ν k : ℕ) = 2) → L ν = 0) →
            (∑ ν : (k : Fin d) → Fin 3, L ν)
              = ∑ p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3), L (Φ p) * δ p := by
          intro L hL0
          have hpt : ∀ p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3),
              L (Φ p) * δ p
                = ∑ ν : (k : Fin d) → Fin 3, L ν * (if Φ p = ν then δ p else 0) := by
            intro p
            rw [Finset.sum_eq_single (Φ p)]
            · rw [if_pos rfl]
            · intro b _ hb
              rw [if_neg (fun h => hb h.symm), mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hfib : ∀ ν : (k : Fin d) → Fin 3,
              L ν * (∑ p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3),
                (if Φ p = ν then δ p else 0)) = L ν := by
            intro ν
            by_cases hg : ∀ k, k ∉ A → (ν k : ℕ) ≠ 2
            · rw [hfib1 ν hg, mul_one]
            · push_neg at hg
              obtain ⟨k0, hk0A, hk02⟩ := hg
              rw [hL0 ν ⟨k0, hk0A, hk02⟩, zero_mul]
          calc (∑ ν : (k : Fin d) → Fin 3, L ν)
              = ∑ ν : (k : Fin d) → Fin 3, L ν *
                  (∑ p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3),
                    (if Φ p = ν then δ p else 0)) :=
                Finset.sum_congr rfl (fun ν _ => (hfib ν).symm)
            _ = ∑ ν : (k : Fin d) → Fin 3,
                  ∑ p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3),
                    L ν * (if Φ p = ν then δ p else 0) := by
                simp only [Finset.mul_sum]
            _ = ∑ p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3),
                  ∑ ν : (k : Fin d) → Fin 3, L ν * (if Φ p = ν then δ p else 0) :=
                Finset.sum_comm
            _ = ∑ p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3), L (Φ p) * δ p :=
                Finset.sum_congr rfl (fun p _ => (hpt p).symm)
        have hPfac_gen : ∀ (T : Finset (Fin d)) (g : Fin d → ℝ),
            (∏ k ∈ T, g k) = ∏ k : Fin d, (if k ∈ T then g k else 1) := by
          intro T
          induction T using Finset.induction with
          | empty =>
              intro g
              simp
          | insert a s ha ih =>
              intro g
              rw [Finset.prod_insert ha, ih]
              have hsplitq : ∀ (q : Fin d → ℝ),
                  (∏ k : Fin d, q k) = q a * ∏ k ∈ (Finset.univ.erase a), q k := by
                intro q
                conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ a)]
                rw [Finset.prod_insert (Finset.notMem_erase a (Finset.univ))]
              rw [hsplitq (fun k => if k ∈ insert a s then g k else 1),
                hsplitq (fun k => if k ∈ s then g k else 1)]
              have hga : (if a ∈ insert a s then g a else 1) = g a := by
                rw [if_pos (Finset.mem_insert_self a s)]
              have hgs : (if a ∈ s then g a else 1) = 1 := by rw [if_neg ha]
              have herase : (∏ k ∈ (Finset.univ.erase a), (if k ∈ insert a s then g k else 1))
                  = ∏ k ∈ (Finset.univ.erase a), (if k ∈ s then g k else 1) := by
                apply Finset.prod_congr rfl
                intro k hk
                rw [Finset.mem_erase] at hk
                by_cases h : k ∈ s
                · rw [if_pos (Finset.mem_insert_of_mem h), if_pos h]
                · rw [if_neg, if_neg h]
                  intro hc
                  rcases Finset.mem_insert.mp hc with h' | h'
                  · exact absurd h' hk.1
                  · exact h h'
              rw [hga, hgs, herase, one_mul]
        have hΦin : ∀ (p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3)) (k : Fin d),
            k ∈ A → Φ p k = p.2 k := by
          intro p k hk
          rw [hΦ]
          exact if_pos hk
        have hΦout : ∀ (p : ((k : Fin d) → Fin 2) × ((k : Fin d) → Fin 3)) (k : Fin d),
            k ∉ A → Φ p k = (if (p.1 k : ℕ) = 0 then (0:Fin 3) else 1) := by
          intro p k hk
          rw [hΦ]
          exact if_neg hk
        have hPfac : P = ∏ k : Fin d, (if k ∈ A then
            (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                    (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))) else 1) := by
          rw [hP]
          exact hPfac_gen A (fun k => 2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                    (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))))
        have hvan : ∀ (ν : (k : Fin d) → Fin 3), (∃ k, k ∉ A ∧ (ν k : ℕ) = 2) →
            (∏ k : Fin d, if k ∈ A then
                (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                        (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))) * weightStep (ν k)
              else (if (ν k : ℕ) = 0 then 1 - x k else if (ν k : ℕ) = 1 then x k else 0))
              * f (fun k : Fin d => if k ∈ A then
                  dyadicMid (lev k) (aa k) + shiftStep (ν k) * (hScale (lev k) / 2)
                else (if (ν k : ℕ) = 0 then 0 else 1)) = 0 := by
          intro ν hb
          obtain ⟨k0, hk0A, hk02⟩ := hb
          have hpz : (∏ k : Fin d, if k ∈ A then
                (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                        (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))) * weightStep (ν k)
              else (if (ν k : ℕ) = 0 then 1 - x k else if (ν k : ℕ) = 1 then x k else 0)) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ k0) ?_
            rw [if_neg hk0A, if_neg (by omega : ¬ ((ν k0 : ℕ) = 0)),
              if_neg (by omega : ¬ ((ν k0 : ℕ) = 1))]
          rw [hpz, zero_mul]
        refine Eq.trans (hcollapse2 (fun ν : (k : Fin d) → Fin 3 =>
            (∏ k : Fin d, if k ∈ A then
                (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                        (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))) * weightStep (ν k)
              else (if (ν k : ℕ) = 0 then 1 - x k else if (ν k : ℕ) = 1 then x k else 0))
              * f (fun k : Fin d => if k ∈ A then
                  dyadicMid (lev k) (aa k) + shiftStep (ν k) * (hScale (lev k) / 2)
                else (if (ν k : ℕ) = 0 then 0 else 1))) hvan) ?_
        apply Finset.sum_congr rfl
        intro p _
        change (∏ k : Fin d, if k ∈ A then
              (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                      (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))) * weightStep (Φ p k)
            else (if (Φ p k : ℕ) = 0 then 1 - x k else if (Φ p k : ℕ) = 1 then x k else 0))
            * f (fun k : Fin d => if k ∈ A then
                dyadicMid (lev k) (aa k) + shiftStep (Φ p k) * (hScale (lev k) / 2)
              else (if (Φ p k : ℕ) = 0 then 0 else 1))
            * δ p
          = ((P * ∏ k : Fin d, if (p.1 k : ℕ) = 0 then 1 - (if k ∈ A then 0 else x k) else (if k ∈ A then 0 else x k))
              * (∏ k : Fin d, if k ∈ A then weightStep (p.2 k) else if p.2 k = 0 then (1:ℝ) else 0))
            * f (fun k : Fin d =>
                if k ∈ A then dyadicMid (lev k) (aa k) + shiftStep (p.2 k) * (hScale (lev k) / 2)
                else epsVal p.1 k)
        have hfarg : (fun k : Fin d => if k ∈ A then
              dyadicMid (lev k) (aa k) + shiftStep (Φ p k) * (hScale (lev k) / 2)
            else (if (Φ p k : ℕ) = 0 then 0 else 1))
            = (fun k : Fin d =>
              if k ∈ A then dyadicMid (lev k) (aa k) + shiftStep (p.2 k) * (hScale (lev k) / 2)
              else epsVal p.1 k) := by
          funext k
          by_cases hk : k ∈ A
          · simp [hk, hΦin p k hk]
          · simp only [hk, hΦout p k hk, epsVal]
            by_cases hp1 : (p.1 k : ℕ) = 0
            · simp [hp1]
            · have hp1' : (p.1 k : ℕ) = 1 := by have := (p.1 k).isLt; omega
              simp [hp1, hp1']
        have hcoef : (∏ k : Fin d, if k ∈ A then
              (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                      (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))) * weightStep (Φ p k)
            else (if (Φ p k : ℕ) = 0 then 1 - x k else if (Φ p k : ℕ) = 1 then x k else 0))
            * δ p
            = ((P * ∏ k : Fin d, if (p.1 k : ℕ) = 0 then 1 - (if k ∈ A then 0 else x k) else (if k ∈ A then 0 else x k))
              * (∏ k : Fin d, if k ∈ A then weightStep (p.2 k) else if p.2 k = 0 then (1:ℝ) else 0)) := by
          have hδexp : δ p = ∏ k : Fin d, (if k ∈ A then (if (p.1 k : ℕ) = 0 then (1:ℝ) else 0)
              else (if p.2 k = 0 then (1:ℝ) else 0)) := rfl
          have hWLexp : (∏ k : Fin d, if k ∈ A then
                (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                        (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))) * weightStep (Φ p k)
              else (if (Φ p k : ℕ) = 0 then 1 - x k else if (Φ p k : ℕ) = 1 then x k else 0))
              = ∏ k : Fin d, ((if k ∈ A then
                  (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                          (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))) else 1)
                * (if k ∈ A then weightStep (p.2 k) else (if (p.1 k : ℕ) = 0 then 1 - x k else x k))) := by
            apply Finset.prod_congr rfl
            intro k _
            by_cases hk : k ∈ A
            · simp only [if_pos hk, hΦin p k hk]
            · simp only [if_neg hk, hΦout p k hk]
              by_cases hp1 : (p.1 k : ℕ) = 0
              · simp [hp1]
              · have hp1' : (p.1 k : ℕ) = 1 := by have := (p.1 k).isLt; omega
                simp [hp1, hp1']
          rw [hδexp, hWLexp]
          rw [← Finset.prod_mul_distrib]
          rw [hPfac]
          rw [← Finset.prod_mul_distrib]
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro k _
          by_cases hk : k ∈ A <;> by_cases hp1 : (p.1 k : ℕ) = 0 <;> by_cases hp2 : p.2 k = 0 <;>
            simp [hk, hp1, hp2] <;> ring
        calc (∏ k : Fin d, if k ∈ A then
              (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                      (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))) * weightStep (Φ p k)
            else (if (Φ p k : ℕ) = 0 then 1 - x k else if (Φ p k : ℕ) = 1 then x k else 0))
            * f (fun k : Fin d => if k ∈ A then
                dyadicMid (lev k) (aa k) + shiftStep (Φ p k) * (hScale (lev k) / 2)
              else (if (Φ p k : ℕ) = 0 then 0 else 1))
            * δ p
            = ((∏ k : Fin d, if k ∈ A then
                (2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                        (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))) * weightStep (Φ p k)
              else (if (Φ p k : ℕ) = 0 then 1 - x k else if (Φ p k : ℕ) = 1 then x k else 0))
              * δ p) * f (fun k : Fin d => if k ∈ A then
                dyadicMid (lev k) (aa k) + shiftStep (Φ p k) * (hScale (lev k) / 2)
              else (if (Φ p k : ℕ) = 0 then 0 else 1)) := by ring
          _ = ((P * ∏ k : Fin d, if (p.1 k : ℕ) = 0 then 1 - (if k ∈ A then 0 else x k) else (if k ∈ A then 0 else x k))
              * (∏ k : Fin d, if k ∈ A then weightStep (p.2 k) else if p.2 k = 0 then (1:ℝ) else 0))
              * f (fun k : Fin d => if k ∈ A then
                dyadicMid (lev k) (aa k) + shiftStep (Φ p k) * (hScale (lev k) / 2)
              else (if (Φ p k : ℕ) = 0 then 0 else 1)) := by rw [hcoef]
          _ = ((P * ∏ k : Fin d, if (p.1 k : ℕ) = 0 then 1 - (if k ∈ A then 0 else x k) else (if k ∈ A then 0 else x k))
              * (∏ k : Fin d, if k ∈ A then weightStep (p.2 k) else if p.2 k = 0 then (1:ℝ) else 0))
            * f (fun k : Fin d =>
                if k ∈ A then dyadicMid (lev k) (aa k) + shiftStep (p.2 k) * (hScale (lev k) / 2)
                else epsVal p.1 k) := by rw [hfarg]
      rw [hLform, hRform, ← hpair]
      exact hcore
  have hw01 : ∀ k : Fin d, 0 ≤ (if k ∈ A then 0 else x k) ∧ (if k ∈ A then 0 else x k) ≤ 1 := by
    intro k
    by_cases hk : k ∈ A
    · rw [if_pos hk]; exact ⟨le_refl 0, by norm_num⟩
    · rw [if_neg hk]; exact hmem k
  have hcval : ∀ k : Fin d,
      0 ≤ 2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                   (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ)))
      ∧ 2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                   (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))) ≤ 1 := by
    intro k
    set s : ℝ := (2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ) with hs
    have hp : (0:ℝ) ≤ (2:ℝ)^(lev k) * x k := mul_nonneg (by positivity) (hmem k).1
    have h0 : 0 ≤ s := by rw [hs]; linarith [Nat.floor_le hp]
    have h1 : s < 1 := by rw [hs]; linarith [Nat.lt_floor_add_one ((2:ℝ)^(lev k) * x k)]
    constructor
    · have hmin : 0 ≤ min s (1 - s) := le_min h0 (by linarith)
      linarith
    · rcases lt_or_ge s (1 - s) with h | h
      · rw [min_eq_left (le_of_lt h)]; linarith
      · rw [min_eq_right h]; linarith
  have hP0 : 0 ≤ P := by
    rw [hP]; exact Finset.prod_nonneg (fun k _ => (hcval k).1)
  have hP1 : P ≤ 1 := by
    rw [hP]
    have h := Finset.prod_le_prod (s := A)
      (f := fun k => 2 * min ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))
                          (1 - ((2:ℝ)^(lev k) * x k - (Nat.floor ((2:ℝ)^(lev k) * x k) : ℝ))))
      (g := fun _ => (1:ℝ)) (fun k _ => (hcval k).1) (fun k _ => (hcval k).2)
    simpa using h
  have hbound : ∑ eps : (k : Fin d) → Fin 2, |C eps| ≤ 1 := by
    have hnonneg : ∀ eps : (k : Fin d) → Fin 2, 0 ≤ C eps := by
      intro eps
      rw [hCdef]
      refine mul_nonneg hP0 (Finset.prod_nonneg (fun k _ => ?_))
      by_cases h : (eps k : ℕ) = 0
      · rw [if_pos h]; linarith [(hw01 k).2]
      · rw [if_neg h]; exact (hw01 k).1
    have hsplit : (∑ eps : (k : Fin d) → Fin 2, C eps)
        = P * (∑ eps : (k : Fin d) → Fin 2,
            ∏ k : Fin d, if (eps k : ℕ) = 0 then 1 - (if k ∈ A then 0 else x k) else (if k ∈ A then 0 else x k)) := by
      rw [hCdef]
      simp only [Finset.mul_sum]
    have hcw := hcornersum (fun k : Fin d => if k ∈ A then 0 else x k) (fun k => (hw01 k).1) (fun k => (hw01 k).2)
    calc (∑ eps : (k : Fin d) → Fin 2, |C eps|)
        = ∑ eps : (k : Fin d) → Fin 2, C eps := by
          apply Finset.sum_congr rfl
          intro eps _
          exact abs_of_nonneg (hnonneg eps)
      _ = P * (∑ eps : (k : Fin d) → Fin 2,
            ∏ k : Fin d, if (eps k : ℕ) = 0 then 1 - (if k ∈ A then 0 else x k) else (if k ∈ A then 0 else x k)) := hsplit
      _ = P * 1 := by rw [hcw]
      _ ≤ 1 := by rw [mul_one]; exact hP1



  set NN : ℕ := Fintype.card ((k : Fin d) → Fin 2) with hNN
  set ee : ((k : Fin d) → Fin 2) ≃ Fin NN := Fintype.equivFin ((k : Fin d) → Fin 2) with hee
  have hreindex : ∀ (g : ((k : Fin d) → Fin 2) → ℝ),
      (∑ i : Fin NN, g (ee.symm i)) = ∑ eps : (k : Fin d) → Fin 2, g eps := by
    intro g
    have key : ∀ i : Fin NN,
        (∑ eps : (k : Fin d) → Fin 2, if ee eps = i then g eps else 0) = g (ee.symm i) := by
      intro i
      rw [Finset.sum_eq_single (ee.symm i)]
      · rw [if_pos (ee.apply_symm_apply i)]
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (by rw [← ee.symm_apply_apply b, h])
      · intro h; exact absurd (Finset.mem_univ _) h
    calc (∑ i : Fin NN, g (ee.symm i))
        = ∑ i : Fin NN, ∑ eps : (k : Fin d) → Fin 2,
            (if ee eps = i then g eps else 0) :=
          Finset.sum_congr rfl (fun i _ => (key i).symm)
      _ = ∑ eps : (k : Fin d) → Fin 2, ∑ i : Fin NN,
            (if ee eps = i then g eps else 0) := Finset.sum_comm
      _ = ∑ eps : (k : Fin d) → Fin 2, g eps := by
          apply Finset.sum_congr rfl
          intro eps _
          rw [Finset.sum_eq_single (ee eps)]
          · rw [if_pos rfl]
          · intro b _ hb
            rw [if_neg]
            exact fun h => hb h.symm
          · intro h; exact absurd (Finset.mem_univ _) h
  set ptA : Fin NN → (k : Fin d) → Fin (2 ^ levEff d A lev k) :=
    fun _ k => ⟨aa k, by
      have hle : aa k ≤ 2 ^ levEff d A lev k - 1 := by rw [hadef]; exact min_le_right _ _
      have hpos : 0 < 2 ^ levEff d A lev k := pow_pos (by norm_num) _
      omega⟩ with hptA
  have hptAval : ∀ (i : Fin NN) (k : Fin d), (ptA i k).val = aa k := by
    intro i k
    rw [hptA]
  refine ⟨NN, (fun i => C (ee.symm i)), (fun i => ee.symm i), ptA, ?_, ?_⟩
  · rw [hreindex (fun eps => |C eps|)]
    exact hbound
  · simp only [hptAval]
    rw [hreindex (fun eps => C eps * mixedCenterDiff d A lev f (epsVal eps) aa)]
    rw [← hidentity]
  /- @proof-region region.target-node.session.d4220bc20f336f9e end -/

end

end Statlib.Imported

