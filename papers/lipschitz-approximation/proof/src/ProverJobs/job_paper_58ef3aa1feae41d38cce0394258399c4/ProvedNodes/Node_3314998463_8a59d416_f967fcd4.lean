import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1077073016_1a861ee7_49a1f40b
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3345600802_ddfd03e1_9746ed1a
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3737643317_d6e359a6_a5828119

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
theorem statopia_math_node_3314998463_8a59d416 : ∀ (c t h : ℝ) (hc : 0 ≤ c) (hh : 0 < h),
    ∃ (Θ : SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = 2) (h3 : Θ.dim 3 = 2)
      (hout : Θ.dim (Θ.depth + 1) = 2),
      (∀ j, j ≤ 3 → Θ.dim j ≤ 5) ∧
      (∀ (H z : ℝ), 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
        (fun i : Fin 2 =>
            Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then H else z)
              (Fin.cast hout.symm i)) =
          fun i : Fin 2 =>
            if (i : ℕ) = 0 then max H (c * max 0 (h / 2 - |z - t|)) else z) ∧
      splitNormProduct Θ ≤ Real.sqrt (1 + c ^ 2) := by
  /- @proof-region region.target-node.session.46ae87fdb14d9a4b begin -/
  intro c t h hc hh
  set s : ℝ := Real.sqrt (1 / 2) with hs_def
  set K : ℝ := c * (|t| + 1) with hK_def
  let W0 : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 0, c; 0, -c]
  let b0 : Fin 4 → ℝ := ![0, 0, -(c * t), c * t]
  let W1 : Matrix (Fin 4) (Fin 4) ℝ := !![s, 0, -s, -s; s, 0, s, s; -s, 0, -s, -s; 0, 1, 0, 0]
  let b1 : Fin 4 → ℝ := ![s * (c * h / 2 + K), -(s * (c * h / 2)), s * (c * h / 2), 0]
  let W2 : Matrix (Fin 2) (Fin 4) ℝ := !![s, s, s, 0; 0, 0, 0, 1]
  let b2 : Fin 2 → ℝ := ![-K / 2, 0]
  let Θ : SSNN :=
    { depth := 2
      dim := fun j => match j with | 0 => 2 | 1 => 4 | 2 => 4 | _ => 2
      weight := fun j => match j with | 0 => W0 | 1 => W1 | 2 => W2 | _ => 0
      bias := fun j => match j with | 0 => b0 | 1 => b1 | 2 => b2 | _ => 0 }
  have hout : Θ.dim (Θ.depth + 1) = 2 := rfl
  refine ⟨Θ, rfl, rfl, rfl, hout, ?_, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · show (2 : ℕ) ≤ 5
      norm_num
    · show (4 : ℕ) ≤ 5
      norm_num
    · show (4 : ℕ) ≤ 5
      norm_num
    · show (2 : ℕ) ≤ 5
      norm_num
  · intro H z hH hz
    have hz0 : 0 ≤ z := hz.1
    have hz1 : z ≤ 1 := hz.2
    set x : Fin (Θ.dim 0) → ℝ := fun j => if (j : ℕ) = 0 then H else z with hx_def
    have hx0 : x 0 = H := by simp [hx_def]
    have hx1 : x 1 = z := by simp [hx_def]
    have hs2 : s * s = 1 / 2 := by
      have h : s ^ 2 = 1 / 2 := by
        rw [hs_def]
        exact Real.sq_sqrt (by norm_num)
      rwa [pow_two] at h
    have hs_nonneg : 0 ≤ s := by
      rw [hs_def]; positivity
    have hmax : ∀ a : ℝ, max a 0 + max (-a) 0 = |a| := by
      intro a
      rcases lt_trichotomy a 0 with h | h | h
      · have h1 : max a 0 = 0 := by rw [max_def, if_pos (le_of_lt h)]
        have h2 : max (-a) 0 = -a := by rw [max_def, if_neg (by linarith : ¬ -a ≤ 0)]
        rw [h1, h2, abs_of_neg h]; ring
      · subst h; simp
      · have h1 : max a 0 = a := by rw [max_def, if_neg (by linarith : ¬ a ≤ 0)]
        have h2 : max (-a) 0 = 0 := by rw [max_def, if_pos (by linarith : -a ≤ 0)]
        rw [h1, h2, abs_of_pos h]; ring
    have hmaxabs : ∀ a b : ℝ, max a b = (a + b) / 2 + |a - b| / 2 := by
      intro a b
      rcases lt_trichotomy a b with h | h | h
      · rw [max_def, if_pos (le_of_lt h), abs_of_nonpos (by linarith : a - b ≤ 0)]; ring
      · subst h; rw [max_self, sub_self, abs_zero]; ring
      · rw [max_def, if_neg (by linarith : ¬ a ≤ b), abs_of_nonneg (by linarith : 0 ≤ a - b)]
        ring
    let p3 : ℝ := max (c * z - c * t) 0
    let p4 : ℝ := max (-(c * z) + c * t) 0
    let q : ℝ := c * (h / 2) - (p3 + p4)
    have hp34 : p3 + p4 = c * |z - t| := by
      have h1 : p3 + p4 = |c * z - c * t| := by
        dsimp only [p3, p4]
        have h2 : -(c * z - c * t) = -(c * z) + c * t := by ring
        rw [← h2]
        exact hmax (c * z - c * t)
      rw [h1, show c * z - c * t = c * (z - t) by ring, abs_mul, abs_of_nonneg hc]
    have hq : q = c * (h / 2 - |z - t|) := by
      dsimp only [q]
      rw [hp34]; ring
    have hqK : p3 + p4 ≤ K := by
      rw [hp34, hK_def]
      refine mul_le_mul_of_nonneg_left ?_ hc
      have h1 : |z - t| ≤ |z| + |t| := by
        have h2 : z - t = z + -t := by ring
        rw [h2]
        calc |z + -t| ≤ |z| + |(-t)| := abs_add_le _ _
          _ = |z| + |t| := by rw [abs_neg]
      have h3 : |z| ≤ 1 := by rw [abs_of_nonneg hz0]; exact hz1
      linarith
    have hHqK : 0 ≤ H + q + K := by
      have h4 : 0 ≤ c * (h / 2) := mul_nonneg hc (by linarith)
      have h5 : q = c * (h / 2) - (p3 + p4) := rfl
      rw [h5]; linarith
    set u1 : ℝ := s * (H + q + K) with hu1
    set u2 : ℝ := max (s * (H - q)) 0 with hu2
    set u3 : ℝ := max (s * (q - H)) 0 with hu3
    have step1 : ∀ i : Fin 4, evalAux Θ 1 x i = max ((∑ q' : Fin 2, W0 i q' * x q') + b0 i) 0 := by
      intro i; rfl
    have hy1 : ∀ i : Fin 4, evalAux Θ 1 x i = ![H, z, p3, p4] i := by
      intro i
      rw [step1 i]
      fin_cases i <;>
        (simp [W0, b0, hx0, hx1, Fin.sum_univ_two, hH, hz0, p3, p4] <;> try rfl <;>
          try (congr 1; ring))
    have step2 : ∀ i : Fin 4, evalAux Θ 2 x i
        = max ((∑ q' : Fin 4, W1 i q' * evalAux Θ 1 x q') + b1 i) 0 := by
      intro i; rfl
    have step2' : ∀ i : Fin 4, evalAux Θ 2 x i
        = max ((∑ q' : Fin 4, W1 i q' * ![H, z, p3, p4] q') + b1 i) 0 := by
      intro i
      rw [step2 i]
      rw [show (∑ q' : Fin 4, W1 i q' * evalAux Θ 1 x q')
          = (∑ q' : Fin 4, W1 i q' * ![H, z, p3, p4] q') from by
        refine Finset.sum_congr rfl (fun q' _ => ?_)
        rw [hy1 q']]
    have e0 : (∑ q' : Fin 4, W1 0 q' * ![H, z, p3, p4] q') + b1 0 = s * (H + q + K) := by
      simp [W1, b1, Fin.sum_univ_four, q] <;> ring
    have e1 : (∑ q' : Fin 4, W1 1 q' * ![H, z, p3, p4] q') + b1 1 = s * (H - q) := by
      simp [W1, b1, Fin.sum_univ_four, q] <;> ring
    have e2 : (∑ q' : Fin 4, W1 2 q' * ![H, z, p3, p4] q') + b1 2 = s * (q - H) := by
      simp [W1, b1, Fin.sum_univ_four, q] <;> ring
    have e3 : (∑ q' : Fin 4, W1 3 q' * ![H, z, p3, p4] q') + b1 3 = z := by
      simp [W1, b1, Fin.sum_univ_four] <;> ring
    have y2_0 : evalAux Θ 2 x 0 = u1 := by
      rw [step2' 0, e0, ← hu1]
      exact max_eq_left (by rw [hu1]; exact mul_nonneg hs_nonneg hHqK)
    have y2_1 : evalAux Θ 2 x 1 = u2 := by
      rw [step2' 1, e1, ← hu2]
    have y2_2 : evalAux Θ 2 x 2 = u3 := by
      rw [step2' 2, e2, ← hu3]
    have y2_3 : evalAux Θ 2 x 3 = z := by
      rw [step2' 3, e3, max_eq_left hz0]
    have h1u : s * u1 = (H + q + K) / 2 := by
      rw [hu1, show s * (s * (H + q + K)) = (s * s) * (H + q + K) by ring, hs2]
      ring
    have h2u : u2 + u3 = s * |H - q| := by
      rw [hu2, hu3]
      have hr : s * (q - H) = -(s * (H - q)) := by ring
      rw [hr, hmax (s * (H - q)), abs_mul, abs_of_nonneg hs_nonneg]
    have h3u : s * (u2 + u3) = |H - q| / 2 := by
      rw [h2u, show s * (s * |H - q|) = (s * s) * |H - q| by ring, hs2]
      ring
    have key : s * u1 + s * u2 + s * u3 - K / 2 = max H q := by
      have e : s * u1 + s * u2 + s * u3 - K / 2 = s * u1 + s * (u2 + u3) - K / 2 := by
        ring
      rw [e, h1u, h3u, hmaxabs H q]
      ring
    have f0 : (∑ q' : Fin 4, W2 0 q' * ![u1, u2, u3, z] q') + b2 0
        = s * u1 + s * u2 + s * u3 - K / 2 := by
      simp [W2, b2, Fin.sum_univ_four] <;> ring
    have f1 : (∑ q' : Fin 4, W2 1 q' * ![u1, u2, u3, z] q') + b2 1 = z := by
      simp [W2, b2, Fin.sum_univ_four] <;> ring
    have y3_0 : evalAux Θ 3 x 0 = max H q := by
      have h0 : evalAux Θ 3 x 0 = (∑ q' : Fin 4, W2 0 q' * evalAux Θ 2 x q') + b2 0 := rfl
      rw [h0]
      rw [show (∑ q' : Fin 4, W2 0 q' * evalAux Θ 2 x q')
          = (∑ q' : Fin 4, W2 0 q' * ![u1, u2, u3, z] q') from by
        refine Finset.sum_congr rfl (fun q' _ => ?_)
        fin_cases q' <;> simp [y2_0, y2_1, y2_2, y2_3]]
      rw [f0, key]
    have y3_1 : evalAux Θ 3 x 1 = z := by
      have h0 : evalAux Θ 3 x 1 = (∑ q' : Fin 4, W2 1 q' * evalAux Θ 2 x q') + b2 1 := rfl
      rw [h0]
      rw [show (∑ q' : Fin 4, W2 1 q' * evalAux Θ 2 x q')
          = (∑ q' : Fin 4, W2 1 q' * ![u1, u2, u3, z] q') from by
        refine Finset.sum_congr rfl (fun q' _ => ?_)
        fin_cases q' <;> simp [y2_0, y2_1, y2_2, y2_3]]
      rw [f1]
    have hmulmax : ∀ τ : ℝ, c * max 0 τ = max 0 (c * τ) := by
      intro τ
      rcases le_total 0 τ with h | h
      · rw [max_eq_right h, max_eq_right (mul_nonneg hc h)]
      · rcases eq_or_lt_of_le hc with hc' | hc'
        · rw [← hc']; simp
        · have hcτ : c * τ ≤ 0 := by
            simpa using mul_le_mul_of_nonneg_left h hc
          rw [max_eq_left h, max_eq_left hcτ]
          ring
    have hfin : max H q = max H (c * max 0 (h / 2 - |z - t|)) := by
      rw [hq, hmulmax (h / 2 - |z - t|), ← max_assoc, max_eq_left hH]
    funext i
    fin_cases i
    · show evalAux Θ 3 x 0 = max H (c * max 0 (h / 2 - |z - t|))
      rw [y3_0, hfin]
    · show evalAux Θ 3 x 1 = z
      rw [y3_1]
  · have hsub_nonneg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
        (J : Finset (Fin q)), 0 ≤ submatrixNorm W I J := by
      intro p q W I J
      rw [submatrixNorm]
      split_ifs with h
      · exact norm_nonneg _
      · exact le_refl 0
    have hfac_nonneg : ∀ j : ℕ, 0 ≤ ssnpFactor Θ j := by
      intro j
      rw [ssnpFactor]
      refine Real.sSup_nonneg ?_
      rintro x ⟨I, J, hI, hJ, rfl⟩
      exact hsub_nonneg _ I J
    have hfac0 : ssnpFactor Θ 0 ≤ Real.sqrt (1 + c ^ 2) := by
      rw [ssnpFactor]
      refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
      rintro v ⟨I, J, hI, hJ, rfl⟩
      have hJuniv : J = Finset.univ := hJ
      rw [hJuniv]
      have hnot : ¬ ((2 : Fin 4) ∈ I ∧ (3 : Fin 4) ∈ I) := by
        rintro ⟨h2, h3⟩
        have hneg : rowPair Θ 0 2 = -rowPair Θ 0 3 := by
          refine Prod.ext ?_ ?_
          · funext q
            fin_cases q <;> simp [rowPair, Θ, W0]
          · simp [rowPair, Θ, b0]
        have h23 : (2 : Fin 4) ≠ 3 := by decide
        exact (hI 2 h2 3 h3 h23) hneg
      exact statopia_math_node_3737643317_d6e359a6 c hc I hnot
    have hfac1 : ssnpFactor Θ 1 ≤ 1 := by
      rw [ssnpFactor]
      refine Real.sSup_le ?_ zero_le_one
      rintro v ⟨I, J, hI, hJ, rfl⟩
      have hnotI : ¬ ((1 : Fin 4) ∈ I ∧ (2 : Fin 4) ∈ I) := by
        rintro ⟨h1, h2⟩
        have hneg : rowPair Θ 1 1 = -rowPair Θ 1 2 := by
          refine Prod.ext ?_ ?_
          · funext q
            fin_cases q <;> simp [rowPair, Θ, W1]
          · simp [rowPair, Θ, b1]
        have h12 : (1 : Fin 4) ≠ 2 := by decide
        exact (hI 1 h1 2 h2 h12) hneg
      have hnotJ : ¬ ((2 : Fin 4) ∈ J ∧ (3 : Fin 4) ∈ J) := by
        rintro ⟨h2, h3⟩
        have hneg : rowPair Θ 0 2 = -rowPair Θ 0 3 := by
          refine Prod.ext ?_ ?_
          · funext q
            fin_cases q <;> simp [rowPair, Θ, W0]
          · simp [rowPair, Θ, b0]
        have h23 : (2 : Fin 4) ≠ 3 := by decide
        exact (hJ 2 h2 3 h3 h23) hneg
      exact statopia_math_node_1077073016_1a861ee7 I J hnotI hnotJ
    have hfac2 : ssnpFactor Θ 2 ≤ 1 := by
      rw [ssnpFactor]
      refine Real.sSup_le ?_ zero_le_one
      rintro v ⟨I, J, hI, hJ, rfl⟩
      have hIuniv : I = Finset.univ := hI
      rw [hIuniv]
      have hnotJ : ¬ ((1 : Fin 4) ∈ J ∧ (2 : Fin 4) ∈ J) := by
        rintro ⟨h1, h2⟩
        have hneg : rowPair Θ 1 1 = -rowPair Θ 1 2 := by
          refine Prod.ext ?_ ?_
          · funext q
            fin_cases q <;> simp [rowPair, Θ, W1]
          · simp [rowPair, Θ, b1]
        have h12 : (1 : Fin 4) ≠ 2 := by decide
        exact (hJ 1 h1 2 h2 h12) hneg
      exact statopia_math_node_3345600802_ddfd03e1 J hnotJ
    have hpe : ∏ j ∈ Finset.range 3, ssnpFactor Θ j
        = ssnpFactor Θ 0 * ssnpFactor Θ 1 * ssnpFactor Θ 2 := by
      rw [show (3 : ℕ) = 0 + 1 + 1 + 1 by norm_num]
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_zero]
      ring
    rw [splitNormProduct, show Θ.depth + 1 = 3 from rfl, hpe]
    calc ssnpFactor Θ 0 * ssnpFactor Θ 1 * ssnpFactor Θ 2
        ≤ Real.sqrt (1 + c ^ 2) * 1 * 1 := by
          refine mul_le_mul (mul_le_mul hfac0 hfac1 (hfac_nonneg 1) (Real.sqrt_nonneg _))
            hfac2 (hfac_nonneg 2) ?_
          exact mul_nonneg (Real.sqrt_nonneg _) zero_le_one
      _ = Real.sqrt (1 + c ^ 2) := by ring
  /- @proof-region region.target-node.session.46ae87fdb14d9a4b end -/

end
end Statlib.Imported

