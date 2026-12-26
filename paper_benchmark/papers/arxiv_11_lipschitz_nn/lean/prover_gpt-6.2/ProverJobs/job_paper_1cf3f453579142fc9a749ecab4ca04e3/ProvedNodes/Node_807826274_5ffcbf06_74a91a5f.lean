import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes.Node_766398515_c057850f_07c64198
open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem dyadic_square_split_net_5ffcbf06 : ∀ (B : ℕ) (hB : 1 ≤ B),
    let h : ℝ := 1 / (2 : ℝ) ^ B
    
    let fB : ℝ → ℝ := fun t =>
      let j : ℝ := (Int.floor (t / h) : ℝ)
      (2 * j + 1) * t * h - j * (j + 1) * h ^ (2 : ℕ)
    ∃ N : ReLUNet 1 B,
      (∀ k : Fin (B + 2), N.p k.val ≤ 3) ∧
      N.ssnp ≤ Real.sqrt (2 * Real.exp 1) ∧
      ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → N.eval (fun _ : Fin 1 => t) = fB t := by
  /- @proof-region region.target-node.session.c10e3391967bd5f5 begin -/
  intro B hB
  let a : ℕ → ℝ := fun n => 1 / (2 : ℝ) ^ n
  have a_pos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have a_zero : a 0 = 1 := by simp [a]
  have a_succ (n : ℕ) : a (n + 1) = a n / 2 := by
    simp only [a, pow_succ]
    ring
  let f : ℕ → ℝ → ℝ := fun n t =>
    let j : ℝ := (Int.floor (t / a n) : ℝ)
    (2 * j + 1) * t * a n - j * (j + 1) * a n ^ 2
  change ∃ N : ReLUNet 1 B, (∀ k : Fin (B + 2), N.p k.val ≤ 3) ∧
    N.ssnp ≤ Real.sqrt (2 * Real.exp 1) ∧
    ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → N.eval (fun _ : Fin 1 => t) = f B t
  have f_zero (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : f 0 t = t := by
    rcases eq_or_lt_of_le ht.2 with he | hl
    · subst t
      norm_num [f, a]
    · have hj : Int.floor t = 0 := by
        apply Int.floor_eq_iff.mpr
        simpa using And.intro ht.1 hl
      simp [f, a_zero, hj]
  let p : ℕ → ℕ := fun k => if k = 0 ∨ k = B + 1 then 1 else 3
  have p0 : p 0 = 1 := by simp [p]
  have pout : p (B+1) = 1 := by simp [p]
  have ph (k : ℕ) (hk : 0 < k) (hk' : k ≤ B) : p k = 3 := by
    simp [p, show k ≠ 0 by omega, show k ≠ B+1 by omega]
  have pw (k : ℕ) : p k ≤ 3 := by dsimp [p]; split <;> omega
  let N : ReLUNet 1 B := {
    p := p
    inputWidth := p0
    outputWidth := pout
    positiveWidth := by intro k; dsimp [p]; split <;> omega
    weight := fun k i j =>
      if k.val = 0 then (if i.val = 1 then -1 else 1)
      else if k.val = B then (if j.val = 2 then 1 else a k.val)
      else if j.val < 2 then (if i.val = 0 then -1 else if i.val = 1 then 1 else a k.val)
      else if i.val = 2 then 1 else 0
    bias := fun k i =>
      if k.val = 0 then (if i.val = 0 then -(1/2) else if i.val = 1 then 1/2 else 0)
      else if k.val = B then -(a k.val)^2
      else if i.val = 0 then a k.val / 2 else if i.val = 1 then -(a k.val / 2) else -(a k.val)^2 }
  refine ⟨N, fun k => pw k.val, ?_, ?_⟩
  · let bd : Fin (B+1) → ℝ := fun k =>
      if k.val = 0 then Real.sqrt 2
      else if k.val = B then Real.exp (a B ^ 2 / 2)
      else Real.exp (a k.val / 2)
    have hsplit (l : ℕ) (hl : l < B) (I : Finset (Fin (p (l+1))))
        (hI : N.admissible (l+1) I) :
        ¬ ∃ i j : Fin (p (l+1)), i ∈ I ∧ j ∈ I ∧ i.val = 0 ∧ j.val = 1 := by
      rcases (show _ from hI) with hI'
      simp only [ReLUNet.admissible, dif_pos hl] at hI'
      rintro ⟨i, j, hi, hj, hi0, hj1⟩
      have hij : i ≠ j := by intro h; rw [h] at hi0; omega
      apply hI' i j hi hj hij
      apply Prod.ext
      · funext u
        by_cases h0 : l = 0
        · simp [N, h0, hi0, hj1]
        · by_cases hu : u.val < 2 <;> simp [N, h0, hl.ne, hi0, hj1, hu]
      · by_cases h0 : l = 0 <;> simp [N, h0, hl.ne, hi0, hj1]
    have adm (l : ℕ) : ∃ I : Finset (Fin (p l)), N.admissible l I := by
      cases l with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ l =>
        by_cases hl : l < B
        · exact ⟨∅, by simp [ReLUNet.admissible, hl]⟩
        · exact ⟨Finset.univ, by simp [ReLUNet.admissible, hl]⟩
    have layer_bound (k : Fin (B+1)) : N.layerSSNP k ≤ bd k := by
      unfold ReLUNet.layerSSNP
      apply csSup_le
      · obtain ⟨I, hI⟩ := adm (k.val+1)
        obtain ⟨J, hJ⟩ := adm k.val
        exact ⟨_, I, J, hI, hJ, rfl⟩
      · rintro x ⟨I, J, hI, hJ, rfl⟩
        change Finset (Fin (p (k.val+1))) at I
        change Finset (Fin (p k.val)) at J
        have hh := split_tent_selected_layer_norms_c057850f _ _ (pw (k.val+1)) (pw k.val) I J (N.weight k)
        by_cases h0 : k.val = 0
        · have hi : ¬ ∃ i j : Fin (p (k.val+1)), i ∈ I ∧ j ∈ I ∧ i.val = 0 ∧ j.val = 1 := by
            rcases k with ⟨_ | l, hk⟩
            · exact hsplit 0 (by omega) I hI
            · simp at h0
          rw [show bd k = Real.sqrt 2 by dsimp [bd]; rw [if_pos h0]]
          exact hh.1 (by simpa [h0] using p0) hi (by intro i j; simp [N, h0])
        · have hj : ¬ ∃ i j : Fin (p k.val), i ∈ J ∧ j ∈ J ∧ i.val = 0 ∧ j.val = 1 := by
            rcases k with ⟨_ | l, hk⟩
            · exact (h0 rfl).elim
            · exact hsplit l (by omega) J hJ
          by_cases hb : k.val = B
          · rw [show bd k = Real.exp (a k.val ^ 2 / 2) by dsimp [bd]; rw [if_neg h0, if_pos hb, hb]]
            exact hh.2.2 (a k.val) (a_pos _).le (by simpa [hb] using pout) hj
                (by intro i j; simp [N, hb, show B ≠ 0 by omega])
          · have hi := hsplit k.val (by omega) I hI
            rw [show bd k = Real.exp (a k.val / 2) by dsimp [bd]; rw [if_neg h0, if_neg hb]]
            exact hh.2.1 (a k.val) (a_pos _).le hi hj (by intro i j; simp [N, h0, hb])
    have a_le_one (k : ℕ) : a k ≤ 1 := by
      induction k with
      | zero => rw [a_zero]
      | succ k ih => rw [a_succ]; linarith
    let g : Fin (B+1) → ℝ := fun k =>
      if k.val = 0 then Real.sqrt 2 else Real.exp (a k.val / 2)
    have hbnd (k : Fin (B+1)) : bd k ≤ g k := by
      dsimp [bd, g]
      by_cases h0 : k.val = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0]
        by_cases hk : k.val = B
        · rw [if_pos hk, hk, Real.exp_le_exp]
          nlinarith [mul_nonneg (a_pos B).le (sub_nonneg.mpr (a_le_one B))]
        · rw [if_neg hk]
    have nonneg (k : Fin (B+1)) : 0 ≤ N.layerSSNP k := by
      unfold ReLUNet.layerSSNP
      apply Real.sSup_nonneg
      rintro x ⟨I, J, hI, hJ, rfl⟩
      unfold ReLUNet.submatrixNorm
      split <;> positivity
    have hexp : (∑ i : Fin B, a (i.val+1) / 2) ≤ 1 / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => a (k+1) / 2) B]
      calc
        (∑ k ∈ Finset.range B, a (k+1) / 2) =
          ∑ k ∈ Finset.range B, (-(a (k+2)) - (-(a (k+1)))) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [show k + 2 = (k+1)+1 by omega, a_succ (k+1)]
            ring
        _ = -(a (B+1)) - (-(a (0+1))) := Finset.sum_range_sub (fun k => -(a (k+1))) B
        _ ≤ 1 / 2 := by rw [a_succ 0, a_zero]; linarith [a_pos (B+1)]
    unfold ReLUNet.ssnp
    calc
      (∏ k : Fin (B+1), N.layerSSNP k) ≤ ∏ k : Fin (B+1), g k :=
        Finset.prod_le_prod (fun k _ => nonneg k) (fun k _ => (layer_bound k).trans (hbnd k))
      _ = Real.sqrt 2 * Real.exp (∑ i : Fin B, a (i.val+1) / 2) := by
        rw [Fin.prod_univ_succ, Real.exp_sum]
        change Real.sqrt 2 * (∏ i : Fin B, g i.succ) = _
        rfl
      _ ≤ Real.sqrt 2 * Real.exp (1 / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * Real.exp 1) := by rw [Real.exp_half, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  · let j : ℕ → ℝ → ℤ := fun n t => ⌊t / a n⌋
    let r : ℕ → ℝ → ℝ := fun n t => t - (j n t : ℝ) * a n
    let z : ℕ → ℝ → ℝ := fun n t => min (r n t) (a n - r n t)
    have hr (n : ℕ) (t : ℝ) : 0 ≤ r n t ∧ r n t < a n := by
      have h1 := (le_div_iff₀ (a_pos n)).mp (Int.floor_le (t / a n))
      have h2 := (div_lt_iff₀ (a_pos n)).mp (Int.lt_floor_add_one (t / a n))
      change (j n t : ℝ) * a n ≤ t at h1
      change t < ((j n t : ℝ) + 1) * a n at h2
      dsimp only [r]
      constructor <;> linarith
    have hf (n : ℕ) (t : ℝ) : f n t = t^2 + r n t * (a n - r n t) := by
      dsimp only [f, r, j]
      ring
    have fnonneg (n : ℕ) (t : ℝ) : 0 ≤ f n t := by
      rw [hf]
      exact add_nonneg (sq_nonneg t) (mul_nonneg (hr n t).1 (sub_nonneg.mpr (hr n t).2.le))
    have rstep (n : ℕ) (t : ℝ) :
        r (n+1) t = if r n t < a (n+1) then r n t else r n t - a (n+1) := by
      have ha : a n = 2 * a (n+1) := by rw [a_succ]; ring
      have ht : t = (j n t : ℝ) * a n + r n t := by dsimp only [r]; ring
      have hrn := hr n t
      have get_floor (e : ℤ) (he0 : 0 ≤ r n t - (e : ℝ) * a (n+1))
          (he1 : r n t - (e : ℝ) * a (n+1) < a (n+1)) :
          r (n+1) t = r n t - (e : ℝ) * a (n+1) := by
        have hj : j (n+1) t = 2 * j n t + e := by
          apply Int.floor_eq_iff.mpr
          push_cast
          constructor
          · apply (le_div_iff₀ (a_pos _)).mpr
            conv_rhs => rw [ht, ha]
            linarith
          · apply (div_lt_iff₀ (a_pos _)).mpr
            conv_lhs => rw [ht, ha]
            linarith
        change t - (j (n+1) t : ℝ) * a (n+1) = _
        rw [hj]
        push_cast
        nth_rw 1 [ht]
        rw [ha]
        ring
      split_ifs with h
      · simpa using get_floor 0 (by simpa using hrn.1) (by simpa using h)
      · simpa using get_floor 1 (by push_cast; linarith) (by push_cast; linarith [hrn.2])
    have fstep (n : ℕ) (t : ℝ) : f (n+1) t = f n t - a (n+1) * z n t := by
      have ha : a n = 2 * a (n+1) := by rw [a_succ]; ring
      rw [hf, hf n, rstep]
      dsimp only [z]
      rw [ha]
      split_ifs with h
      · rw [min_eq_left (by linarith)]
        ring
      · rw [min_eq_right (by linarith)]
        ring
    have zstep (n : ℕ) (t : ℝ) :
        z (n+1) t = a (n+2) - |z n t - a (n+2)| := by
      have ha : a n = 2 * a (n+1) := by rw [a_succ]; ring
      have hb : a (n+2) = a (n+1) / 2 := a_succ (n+1)
      dsimp only [z]
      rw [rstep, ha, hb]
      split_ifs with h
      · rw [min_eq_left (by linarith : r n t ≤ 2 * a (n+1) - r n t)]
        by_cases h' : r n t ≤ a (n+1) / 2
        · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]
          ring
        · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]
          ring
      · rw [min_eq_right (by linarith : 2 * a (n+1) - r n t ≤ r n t)]
        by_cases h' : r n t - a (n+1) ≤ a (n+1) - (r n t - a (n+1))
        · rw [min_eq_left h', abs_of_nonneg (by linarith)]
          ring
        · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]
          ring
    have zinit (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : z 0 t = a 1 - |t - 1/2| := by
      have ha : a 1 = 1 / 2 := by rw [a_succ 0, a_zero]
      rcases eq_or_lt_of_le ht.2 with he | hl
      · subst t
        norm_num [z, r, j, a_zero, ha, abs_of_nonneg]
      · have hj : j 0 t = 0 := by
          apply Int.floor_eq_iff.mpr
          simpa [a_zero] using And.intro ht.1 hl
        have hrt : r 0 t = t := by simp [r, hj]
        rw [ha]
        dsimp only [z]
        rw [hrt, a_zero]
        by_cases hh : t ≤ 1/2
        · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]
          ring
        · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]
          ring
    have sum_three (m : ℕ) (hm : m = 3) (F : Fin m → ℝ) :
        (∑ j, F j) = F (Fin.cast hm.symm 0) + F (Fin.cast hm.symm 1) + F (Fin.cast hm.symm 2) := by
      subst m
      exact Fin.sum_univ_three F
    have sum_one (m : ℕ) (hm : m = 1) (F : Fin m → ℝ) :
        (∑ j, F j) = F (Fin.cast hm.symm 0) := by
      subst m
      exact Fin.sum_univ_one F
    let c (k : ℕ) (hk : 0 < k) (hk' : k ≤ B) (i : Fin 3) : Fin (p k) := Fin.cast (ph k hk hk').symm i
    have cv (k : ℕ) (hk : 0 < k) (hk' : k ≤ B) (i : Fin 3) : (c k hk hk' i).val = i.val := rfl
    have split_abs (u : ℝ) : max u 0 + max (-u) 0 = |u| := by
      by_cases hu : 0 ≤ u
      · rw [max_eq_left hu, max_eq_right (by linarith), abs_of_nonneg hu, add_zero]
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith), zero_add]
    intro t ht
    let H (k : ℕ) (hk : k ≤ B) : Fin (p k) → ℝ := N.hiddenEval (fun _ => t) k hk
    have Hsucc (k : ℕ) (hk : k+1 ≤ B) (i : Fin (p (k+1))) :
        H (k+1) hk i = max (N.affine ⟨k, by omega⟩ (H k (by omega)) i) 0 := by
      rfl
    have init (i : Fin (p 1)) :
        N.affine ⟨0, by omega⟩ (H 0 (by omega)) i =
          (if i.val = 0 then t - 1/2 else if i.val = 1 then -(t - 1/2) else t) := by
      unfold ReLUNet.affine
      rw [sum_one (p 0) p0]
      change (if i.val = 1 then -1 else 1) * t +
        (if i.val = 0 then -(1/2) else if i.val = 1 then 1/2 else 0) = _
      by_cases hi0 : i.val = 0
      · simp [hi0]; ring
      · by_cases hi1 : i.val = 1 <;> simp [hi0, hi1] <;> ring
    have refine_aff (k : ℕ) (hk : 0 < k) (hb : k < B) (i : Fin (p (k+1))) :
        let x := H k (by omega) (c k hk (by omega) 0)
        let y := H k (by omega) (c k hk (by omega) 1)
        let w := H k (by omega) (c k hk (by omega) 2)
        N.affine ⟨k, by omega⟩ (H k (by omega)) i =
          (if i.val = 0 then a k / 2 - (x+y) else if i.val = 1 then -(a k / 2 - (x+y))
            else w - a k * (a k - (x+y))) := by
      dsimp only
      unfold ReLUNet.affine
      rw [sum_three (p k) (ph k hk (by omega))]
      have he := ph (k+1) (by omega) (by omega)
      have hi := (Fin.cast he i).isLt
      change i.val < 3 at hi
      have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hcases with hi | hi | hi <;>
        norm_num [N, c, show k ≠ 0 by omega, hb.ne, hi] <;> ring
    have inv (l : ℕ) (hl : l+1 ≤ B) :
        H (l+1) hl (c (l+1) (by omega) hl 0) + H (l+1) hl (c (l+1) (by omega) hl 1) =
          a (l+1) - z l t ∧
        H (l+1) hl (c (l+1) (by omega) hl 2) = f l t := by
      induction l with
      | zero =>
        constructor
        · rw [Hsucc, Hsucc, init, init, zinit t ht]
          simp only [cv]
          change max (t - 1/2) 0 + max (-(t - 1/2)) 0 = a 1 - (a 1 - |t - 1/2|)
          rw [split_abs]; ring
        · rw [Hsucc, init, f_zero t ht]
          change max t 0 = t
          exact max_eq_left ht.1
      | succ l ih =>
        obtain ⟨hxy, hw⟩ := ih (by omega)
        constructor
        · rw [Hsucc, Hsucc, refine_aff (l+1) (by omega) (by omega), refine_aff (l+1) (by omega) (by omega)]
          simp only [cv, Fin.val_zero]
          change max (a (l+1) / 2 - (_ + _)) 0 + max (-(a (l+1) / 2 - (_ + _))) 0 = _
          rw [hxy, split_abs, zstep, a_succ (l+1)]
          congr 1
          ring
        · rw [Hsucc, refine_aff (l+1) (by omega) (by omega)]
          change max (_ - a (l+1) * (a (l+1) - (_ + _))) 0 = f (l+1) t
          rw [hw, hxy, show a (l+1) - (a (l+1) - z l t) = z l t by ring, ← fstep]
          exact max_eq_left (fnonneg _ _)
    have out : N.eval (fun _ : Fin 1 => t) =
        H B le_rfl (c B (by omega) le_rfl 2) -
          a B * (a B - (H B le_rfl (c B (by omega) le_rfl 0) + H B le_rfl (c B (by omega) le_rfl 1))) := by
      unfold ReLUNet.eval ReLUNet.affine
      rw [sum_three (p B) (ph B (by omega) le_rfl)]
      simp [N, H, c, show B ≠ 0 by omega]
      ring
    rcases B with _ | l
    · omega
    · obtain ⟨hxy, hw⟩ := inv l le_rfl
      rw [out, hw, hxy, show a (l+1) - (a (l+1) - z l t) = z l t by ring, fstep]
  /- @proof-region region.target-node.session.c10e3391967bd5f5 end -/

end Statlib.Imported
