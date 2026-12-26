import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_2577268440_a1e0214c_da8d5283
open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem common_layer_bounds_serial_chain_9993143d : ∀ (m : ℕ) (c : Fin m → ℝ) (hc : ∀ i : Fin m, 1 ≤ c i),
    ∃ g : Fin (2 * m + 1) → ℝ,
      (∀ k : Fin (2 * m + 1), 0 ≤ g k) ∧
      (∏ k : Fin (2 * m + 1), g k) ≤ (∏ i : Fin m, (c i) ^ (2 : ℕ)) ∧
      ∀ (d s q W : ℕ) (A : VectorReLUNet d s 0) (Z : VectorReLUNet s q 0),
        A.width ≤ W → A.layerSSNP 0 ≤ 1 →
        Z.width ≤ W → Z.layerSSNP 0 ≤ 1 →
        ∀ F : Fin m → VectorReLUNet s s 2,
          (∀ i : Fin m, (F i).width ≤ W ∧
            (F i).layerSSNP 0 ≤ c i ∧ (F i).layerSSNP 1 ≤ 1 ∧
            (F i).layerSSNP 2 ≤ c i) →
          ∃ N : VectorReLUNet d q (2 * m),
            N.width ≤ W ∧
            (∀ k : Fin (2 * m + 1), N.layerSSNP k ≤ g k) ∧
            (∀ x : Fin d → ℝ,
              N.eval x = Z.eval ((List.finRange m).foldl
                (fun (v : Fin s → ℝ) (i : Fin m) => (F i).eval v) (A.eval x))) ∧
            (∀ (x : Fin d → ℝ) (u : Fin (m + 1) → Fin s → ℝ),
              u 0 = A.eval x →
              (∀ i : Fin m, u i.succ = (F i).eval (u i.castSucc)) →
              N.eval x = Z.eval (u (Fin.last m))) := by
  /- @proof-region region.target-node.session.233c8ce9c44b5725 begin -/
  intro m c hc
  have fold_state : ∀ (n : ℕ) (V : Type) (f : Fin n → V → V)
      (u : Fin (n + 1) → V),
      (∀ i : Fin n, u i.succ = f i (u i.castSucc)) →
      (List.finRange n).foldl (fun v i => f i v) (u 0) = u (Fin.last n) := by
    intro n
    induction n with
    | zero =>
      intro V f u hu
      rfl
    | succ n ih =>
      intro V f u hu
      have hp := ih V (fun i => f i.castSucc) (fun j => u j.castSucc) (by
        intro i
        simpa only [Fin.succ_castSucc] using hu i.castSucc)
      have hz : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := Fin.castSucc_zero
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
      simp only [hz] at hp
      change f (Fin.last n) ((List.finRange n).foldl (fun v i => f i.castSucc v) (u 0)) =
        u (Fin.last (n + 1))
      rw [hp]
      exact (hu (Fin.last n)).symm
  have layer_nonneg {d q L : ℕ} (P : VectorReLUNet d q L) (k : Fin (L + 1)) :
      0 ≤ P.layerSSNP k := by
    apply Real.sSup_nonneg
    rintro _ ⟨I, J, _, _, rfl⟩
    unfold VectorReLUNet.submatrixNorm
    split
    · exact le_rfl
    · exact norm_nonneg _
  have build_prefix : ∀ (n : ℕ) (b : Fin n → ℝ), (∀ i, 1 ≤ b i) →
      ∃ g : Fin (2 * n + 1) → ℝ,
        (∀ k, 0 ≤ g k) ∧ (∏ k, g k) ≤ (∏ i, (b i) ^ (2 : ℕ)) ∧
        ∀ (d s W : ℕ) (A : VectorReLUNet d s 0), A.width ≤ W →
          A.layerSSNP 0 ≤ 1 → ∀ F : Fin n → VectorReLUNet s s 2,
          (∀ i, (F i).width ≤ W ∧ (F i).layerSSNP 0 ≤ b i ∧
            (F i).layerSSNP 1 ≤ 1 ∧ (F i).layerSSNP 2 ≤ b i) →
          ∃ P : VectorReLUNet d s (2 * n), P.width ≤ W ∧
            (∀ k, P.layerSSNP k ≤ g k) ∧
            ∀ x, P.eval x = (List.finRange n).foldl (fun v i => (F i).eval v) (A.eval x) := by
    intro n
    induction n with
    | zero =>
      intro b hb
      refine ⟨fun _ => 1, fun _ => zero_le_one, by simp, ?_⟩
      intro d s W A hAw hA F hF
      refine ⟨A, hAw, ?_, fun _ => rfl⟩
      intro k
      rw [Fin.eq_zero k]
      exact hA
    | succ n ih =>
      intro b hb
      obtain ⟨g, hg, hprod, hbuild⟩ := ih (fun i => b i.castSucc) (fun i => hb i.castSucc)
      let a : ℝ := b (Fin.last n)
      have ha : 0 ≤ a := zero_le_one.trans (hb (Fin.last n))
      let g₀ : Fin (2 * n + 1) → ℝ :=
        Fin.lastCases (g (Fin.last (2 * n)) * a) (fun i => g i.castSucc)
      let g₁ : Fin (2 * n + 2) → ℝ := Fin.lastCases 1 g₀
      let g₂ : Fin (2 * (n + 1) + 1) → ℝ := Fin.lastCases a g₁
      have hlast : g₂ (Fin.last (2 * n + 2)) = a := by
        exact Fin.lastCases_last
      have hmiddle : g₂ (Fin.last (2 * n + 1)).castSucc = 1 := by
        unfold g₂
        rw [Fin.lastCases_castSucc]
        exact Fin.lastCases_last
      have hjoin : g₂ (Fin.last (2 * n)).castSucc.castSucc = g (Fin.last (2 * n)) * a := by
        unfold g₂
        rw [Fin.lastCases_castSucc]
        unfold g₁
        rw [Fin.lastCases_castSucc]
        exact Fin.lastCases_last
      have hearly (l : Fin (2 * n)) : g₂ l.castSucc.castSucc.castSucc = g l.castSucc := by
        unfold g₂
        rw [Fin.lastCases_castSucc]
        unfold g₁
        rw [Fin.lastCases_castSucc]
        exact Fin.lastCases_castSucc l
      refine ⟨g₂, ?_, ?_, ?_⟩
      · intro k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · change 0 ≤ g₂ (Fin.last (2 * n + 2))
          rw [hlast]
          exact ha
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · change 0 ≤ g₂ (Fin.last (2 * n + 1)).castSucc
            rw [hmiddle]
            exact zero_le_one
          · refine Fin.lastCases ?_ (fun l => ?_) j
            · change 0 ≤ g₂ (Fin.last (2 * n)).castSucc.castSucc
              rw [hjoin]
              exact mul_nonneg (hg (Fin.last (2 * n))) ha
            · rw [hearly]
              exact hg l.castSucc
      · have hp₀ : (∏ i, g₀ i) = (∏ i, g i) * a := by
          rw [Fin.prod_univ_castSucc g₀, Fin.prod_univ_castSucc g]
          simp only [g₀, Fin.lastCases_last, Fin.lastCases_castSucc]
          ring
        have hp₁ : (∏ i, g₁ i) = ∏ i, g₀ i := by
          rw [Fin.prod_univ_castSucc g₁]
          simp only [g₁, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one]
        have hp₂ : (∏ i, g₂ i) = (∏ i, g i) * a ^ 2 := by
          rw [Fin.prod_univ_castSucc g₂]
          simp only [g₂, Fin.lastCases_last, Fin.lastCases_castSucc]
          change (∏ i, g₁ i) * a = _
          rw [hp₁, hp₀]
          ring
        rw [hp₂, Fin.prod_univ_castSucc (fun i => (b i) ^ (2 : ℕ))]
        exact mul_le_mul_of_nonneg_right hprod (sq_nonneg a)
      · intro d s W A hAw hA F hF
        obtain ⟨P, hPw, hPg, hPe⟩ := hbuild d s W A hAw hA
          (fun i => F i.castSucc) (fun i => hF i.castSucc)
        obtain ⟨hFw, hF₀, hF₁, hF₂⟩ := hF (Fin.last n)
        obtain ⟨Q, hQw, hQe, hpre, hseam, hsuf⟩ :=
          vector_relu_affine_seam_composition_a1e0214c d s s (2 * n) 2 P (F (Fin.last n))
        refine ⟨Q, hQw.trans (max_le_iff.mpr ⟨hPw, hFw⟩), ?_, ?_⟩
        · have hs := hseam.trans (mul_le_mul (hPg (Fin.last (2 * n))) hF₀
              (layer_nonneg _ _) (hg (Fin.last (2 * n))))
          intro k
          refine Fin.lastCases ?_ (fun i => ?_) k
          · change _ ≤ g₂ (Fin.last (2 * n + 2))
            rw [hlast]
            exact (hsuf 1 (by decide)).trans hF₂
          · refine Fin.lastCases ?_ (fun j => ?_) i
            · change _ ≤ g₂ (Fin.last (2 * n + 1)).castSucc
              rw [hmiddle]
              exact (hsuf 0 (by decide)).trans hF₁
            · refine Fin.lastCases ?_ (fun l => ?_) j
              · change _ ≤ g₂ (Fin.last (2 * n)).castSucc.castSucc
                rw [hjoin]
                exact hs
              · rw [hearly]
                exact (hpre l.val l.isLt).trans (hPg l.castSucc)
        · intro x
          rw [hQe, hPe, List.finRange_succ_last, List.foldl_append, List.foldl_map] <;> rfl
  obtain ⟨g, hg, hp, hbuild⟩ := build_prefix m c hc
  refine ⟨g, hg, hp, ?_⟩
  intro d s q W A Z hAw hA hZw hZ F hF
  obtain ⟨P, hPw, hPg, hPe⟩ := hbuild d s W A hAw hA F hF
  obtain ⟨N, hNw, hNe, hpre, hseam, _⟩ :=
    vector_relu_affine_seam_composition_a1e0214c d s q (2 * m) 0 P Z
  have hEval (x : Fin d → ℝ) :
      N.eval x = Z.eval ((List.finRange m).foldl (fun v i => (F i).eval v) (A.eval x)) := by
    rw [hNe, hPe]
  refine ⟨N, hNw.trans (max_le_iff.mpr ⟨hPw, hZw⟩), ?_, hEval, ?_⟩
  · intro k
    refine Fin.lastCases ?_ (fun i => (hpre i.val i.isLt).trans (hPg i.castSucc)) k
    have hs := mul_le_mul (hPg (Fin.last (2 * m))) hZ (layer_nonneg Z 0) (hg _)
    exact hseam.trans (by simpa only [mul_one] using hs)
  · intro x u hu₀ hu
    rw [hEval, ← hu₀, fold_state m (Fin s → ℝ) (fun i v => (F i).eval v) u hu]
  /- @proof-region region.target-node.session.233c8ce9c44b5725 end -/

end

end Statlib.Imported
