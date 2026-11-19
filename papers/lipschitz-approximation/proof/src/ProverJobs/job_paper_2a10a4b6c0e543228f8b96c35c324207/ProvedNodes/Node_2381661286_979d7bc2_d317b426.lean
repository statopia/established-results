import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator.ReluNet
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_2381661286_979d7bc2 : ∀ (w0 wk : ℕ) (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (bk : m → ℝ) (Jset : Set (Finset n))
    (Brow : Fin wk → ℝ) (a Gamma c : ℝ)
    (pkr : m ≃ (Fin 1 ⊕ Fin w0)) (pkc : n ≃ ((Fin 1 ⊕ Fin w0) ⊕ Fin wk))
    (ha : 0 < a) (hGamma : 0 < Gamma) (hc : c * c * (1 + a * Gamma) ≤ 1)
    (hW : ∀ (i : m) (j : n), W i j = (match pkr i, pkc j with
      | Sum.inl _, Sum.inl (Sum.inl _) => c
      | Sum.inl _, Sum.inl (Sum.inr _) => 0
      | Sum.inl _, Sum.inr t => c * Real.sqrt a * Brow t
      | Sum.inr r, Sum.inl (Sum.inl _) => 0
      | Sum.inr r, Sum.inl (Sum.inr s) => if r = s then 1 else 0
      | Sum.inr r, Sum.inr _ => 0))
    (hB : ∀ J ∈ Jset,
      ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then (Brow t) ^ 2 else 0) ≤ Gamma),
    ssnp W bk Jset ≤ 1 := by
  /- @proof-region region.target-node.session.926aa25efa92facc begin -/
  intro w0 wk m n _ _ _ _ W bk Jset Brow a Gamma c pkr pkc ha hGamma hc hW hB
  unfold ssnp
  refine Real.sSup_le (a := 1) ?_ (by norm_num)
  rintro r ⟨I, hI, J, hJ, rfl⟩
  set M : Matrix ↥I ↥J ℝ := W.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n) with hMdef
  have hsq : ∀ t : ℝ, ‖t‖ ^ 2 = t ^ 2 := by
    intro t; rw [Real.norm_eq_abs, sq_abs]
  let T : (Fin 1 ⊕ Fin w0) → ((Fin 1 ⊕ Fin w0) ⊕ Fin wk) → ℝ := fun p q =>
    match p, q with
    | Sum.inl _, Sum.inl (Sum.inl _) => c
    | Sum.inl _, Sum.inl (Sum.inr _) => 0
    | Sum.inl _, Sum.inr t => c * Real.sqrt a * Brow t
    | Sum.inr r, Sum.inl (Sum.inl _) => 0
    | Sum.inr r, Sum.inl (Sum.inr s) => if r = s then 1 else 0
    | Sum.inr r, Sum.inr _ => 0
  have hWpt : ∀ (i : m) (j : n), W i j = T (pkr i) (pkc j) := hW
  have e1 : ∀ (s s' : Fin 1), T (Sum.inl s) (Sum.inl (Sum.inl s')) = c := fun _ _ => rfl
  have e2 : ∀ (s : Fin 1) (r : Fin w0), T (Sum.inl s) (Sum.inl (Sum.inr r)) = 0 := fun _ _ => rfl
  have e3 : ∀ (s : Fin 1) (t : Fin wk), T (Sum.inl s) (Sum.inr t) = c * Real.sqrt a * Brow t :=
    fun _ _ => rfl
  have e4 : ∀ (r : Fin w0) (s : Fin 1), T (Sum.inr r) (Sum.inl (Sum.inl s)) = 0 := fun _ _ => rfl
  have e5 : ∀ (r s : Fin w0), T (Sum.inr r) (Sum.inl (Sum.inr s)) = if r = s then 1 else 0 :=
    fun _ _ => rfl
  have e6 : ∀ (r : Fin w0) (t : Fin wk), T (Sum.inr r) (Sum.inr t) = 0 := fun _ _ => rfl
  have hinl : ∀ (u : ((Fin 1 ⊕ Fin w0) ⊕ Fin wk) → ℝ) (s : Fin 1),
      (∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, T (Sum.inl s) q * u q)
        = c * u (Sum.inl (Sum.inl 0)) + ∑ t : Fin wk, (c * Real.sqrt a * Brow t) * u (Sum.inr t) := by
    intro u s
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [e1, e2, e3, Fin.sum_univ_one]
    simp
  have hinr : ∀ (u : ((Fin 1 ⊕ Fin w0) ⊕ Fin wk) → ℝ) (r : Fin w0),
      (∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, T (Sum.inr r) q * u q) = u (Sum.inl (Sum.inr r)) := by
    intro u r
    have h1 : (∑ s : Fin 1, T (Sum.inr r) (Sum.inl (Sum.inl s)) * u (Sum.inl (Sum.inl s))) = 0 := by
      simp [e4]
    have h2 : (∑ s : Fin w0, T (Sum.inr r) (Sum.inl (Sum.inr s)) * u (Sum.inl (Sum.inr s)))
        = u (Sum.inl (Sum.inr r)) := by
      rw [Finset.sum_boole_mul]
      simp
    have h3 : (∑ t : Fin wk, T (Sum.inr r) (Sum.inr t) * u (Sum.inr t)) = 0 := by
      simp [e6]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2, h3]
    ring
  have hsplit : ∀ u : ((Fin 1 ⊕ Fin w0) ⊕ Fin wk) → ℝ,
      (∑ p : Fin 1 ⊕ Fin w0, (∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, T p q * u q) ^ 2)
        = (c * u (Sum.inl (Sum.inl 0)) + ∑ t : Fin wk, (c * Real.sqrt a * Brow t) * u (Sum.inr t)) ^ 2
          + ∑ r : Fin w0, (u (Sum.inl (Sum.inr r))) ^ 2 := by
    intro u
    rw [Fintype.sum_sum_type]
    simp only [hinl u, hinr u, Fin.sum_univ_one]
  have husum : ∀ u : ((Fin 1 ⊕ Fin w0) ⊕ Fin wk) → ℝ,
      (∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, (u q) ^ 2)
        = (u (Sum.inl (Sum.inl 0))) ^ 2 + (∑ r : Fin w0, (u (Sum.inl (Sum.inr r))) ^ 2)
          + ∑ t : Fin wk, (u (Sum.inr t)) ^ 2 := by
    intro u
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one]
  have hcore : ∀ u : ((Fin 1 ⊕ Fin w0) ⊕ Fin wk) → ℝ,
      (∀ t : Fin wk, (¬ ∃ j ∈ J, pkc j = Sum.inr t) → u (Sum.inr t) = 0) →
      (∑ p : Fin 1 ⊕ Fin w0, (∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, T p q * u q) ^ 2)
        ≤ ∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, (u q) ^ 2 := by
    intro u hu
    have hfac : (∑ t : Fin wk, (c * Real.sqrt a * Brow t) * u (Sum.inr t))
        = c * Real.sqrt a * ∑ t : Fin wk, Brow t * u (Sum.inr t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t _ => by ring)
    have hsig : (∑ t : Fin wk, Brow t * u (Sum.inr t))
        = ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) * u (Sum.inr t) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases ht : ∃ j ∈ J, pkc j = Sum.inr t
      · simp only [ht, if_true]
      · simp only [ht, if_false, hu t ht, mul_zero, zero_mul]
    have hbM : (∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) ^ 2) ≤ Gamma := by
      refine le_trans (le_of_eq ?_) (hB J hJ)
      refine Finset.sum_congr rfl (fun t _ => ?_)
      by_cases ht : ∃ j ∈ J, pkc j = Sum.inr t
      · simp only [ht, if_true]
      · simp only [ht, if_false]
        ring
    let f : Fin 1 ⊕ Fin wk → ℝ := fun z =>
      match z with
      | Sum.inl _ => (1 : ℝ)
      | Sum.inr t => Real.sqrt a * (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0)
    let g : Fin 1 ⊕ Fin wk → ℝ := fun z =>
      match z with
      | Sum.inl _ => u (Sum.inl (Sum.inl 0))
      | Sum.inr t => u (Sum.inr t)
    have hfg : (∑ z : Fin 1 ⊕ Fin wk, f z * g z)
        = u (Sum.inl (Sum.inl 0))
          + Real.sqrt a
            * ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) * u (Sum.inr t) := by
      rw [Fintype.sum_sum_type]
      dsimp only [f, g]
      simp only [Fin.sum_univ_one, one_mul]
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun t _ => by ring)
    have hf2 : (∑ z : Fin 1 ⊕ Fin wk, f z ^ 2)
        = 1 + a * ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) ^ 2 := by
      rw [Fintype.sum_sum_type]
      dsimp only [f]
      simp only [Fin.sum_univ_one, one_pow]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [mul_pow, Real.sq_sqrt ha.le]
    have hg2 : (∑ z : Fin 1 ⊕ Fin wk, g z ^ 2)
        = (u (Sum.inl (Sum.inl 0))) ^ 2 + ∑ t : Fin wk, (u (Sum.inr t)) ^ 2 := by
      rw [Fintype.sum_sum_type]
      dsimp only [g]
      simp only [Fin.sum_univ_one]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 1 ⊕ Fin wk)) f g
    rw [hfg, hf2, hg2] at hcs
    have hNnn : 0 ≤ ∑ t : Fin wk, (u (Sum.inr t)) ^ 2 := Finset.sum_nonneg (fun t _ => sq_nonneg _)
    have hSnn : 0 ≤ (u (Sum.inl (Sum.inl 0))) ^ 2 + ∑ t : Fin wk, (u (Sum.inr t)) ^ 2 := by
      nlinarith [sq_nonneg (u (Sum.inl (Sum.inl 0))), hNnn]
    have hcM : c * c
        * (1 + a * ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) ^ 2) ≤ 1 := by
      have h1 : 1 + a * (∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) ^ 2)
          ≤ 1 + a * Gamma := by nlinarith [hbM, ha.le]
      have h2 := mul_le_mul_of_nonneg_left h1 (by nlinarith [sq_nonneg c] : (0 : ℝ) ≤ c * c)
      linarith [hc]
    have hCS : (c * u (Sum.inl (Sum.inl 0)) + ∑ t : Fin wk, (c * Real.sqrt a * Brow t) * u (Sum.inr t)) ^ 2
        ≤ (u (Sum.inl (Sum.inl 0))) ^ 2 + ∑ t : Fin wk, (u (Sum.inr t)) ^ 2 := by
      rw [hfac, hsig]
      have hX : c * u (Sum.inl (Sum.inl 0))
            + c * Real.sqrt a
              * ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) * u (Sum.inr t)
          = c * (u (Sum.inl (Sum.inl 0))
            + Real.sqrt a
              * ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) * u (Sum.inr t)) := by
        ring
      rw [hX]
      have hY2 : (c * (u (Sum.inl (Sum.inl 0))
            + Real.sqrt a
              * ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) * u (Sum.inr t))) ^ 2
          = c * c * (u (Sum.inl (Sum.inl 0))
            + Real.sqrt a
              * ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) * u (Sum.inr t)) ^ 2 := by
        ring
      rw [hY2]
      have hstep2 : c * c * (u (Sum.inl (Sum.inl 0))
            + Real.sqrt a
              * ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) * u (Sum.inr t)) ^ 2
          ≤ c * c * ((1 + a * ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) ^ 2)
            * ((u (Sum.inl (Sum.inl 0))) ^ 2 + ∑ t : Fin wk, (u (Sum.inr t)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by nlinarith [sq_nonneg c])
      have hstep3 : c * c * ((1 + a * ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) ^ 2)
            * ((u (Sum.inl (Sum.inl 0))) ^ 2 + ∑ t : Fin wk, (u (Sum.inr t)) ^ 2))
          ≤ (u (Sum.inl (Sum.inl 0))) ^ 2 + ∑ t : Fin wk, (u (Sum.inr t)) ^ 2 := by
        rw [show c * c * ((1 + a * ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) ^ 2)
              * ((u (Sum.inl (Sum.inl 0))) ^ 2 + ∑ t : Fin wk, (u (Sum.inr t)) ^ 2))
            = (c * c * (1 + a * ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) ^ 2))
              * ((u (Sum.inl (Sum.inl 0))) ^ 2 + ∑ t : Fin wk, (u (Sum.inr t)) ^ 2) from by ring]
        calc (c * c * (1 + a * ∑ t : Fin wk, (if ∃ j ∈ J, pkc j = Sum.inr t then Brow t else 0) ^ 2))
              * ((u (Sum.inl (Sum.inl 0))) ^ 2 + ∑ t : Fin wk, (u (Sum.inr t)) ^ 2)
            ≤ 1 * ((u (Sum.inl (Sum.inl 0))) ^ 2 + ∑ t : Fin wk, (u (Sum.inr t)) ^ 2) :=
              mul_le_mul_of_nonneg_right hcM hSnn
          _ = (u (Sum.inl (Sum.inl 0))) ^ 2 + ∑ t : Fin wk, (u (Sum.inr t)) ^ 2 := by ring
      linarith [hstep2, hstep3]
    rw [hsplit u, husum u]
    linarith [hCS]
  have key : ∀ v : ↥J → ℝ, (∑ i : ↥I, (M.mulVec v i) ^ 2) ≤ ∑ j : ↥J, (v j) ^ 2 := by
    intro v
    let u : ((Fin 1 ⊕ Fin w0) ⊕ Fin wk) → ℝ :=
      fun b => if h : pkc.symm b ∈ J then v ⟨pkc.symm b, h⟩ else 0
    have hu : ∀ t : Fin wk, (¬ ∃ j ∈ J, pkc j = Sum.inr t) → u (Sum.inr t) = 0 := by
      intro t ht
      have hnp : ¬ ((pkc.symm (Sum.inr t)) ∈ J) :=
        fun h => ht ⟨pkc.symm (Sum.inr t), h, by simp⟩
      show (if h : (pkc.symm (Sum.inr t)) ∈ J then v ⟨pkc.symm (Sum.inr t), h⟩ else 0) = 0
      rw [dif_neg hnp]
    have hφ : ∀ j : ↥J, u (pkc (j : n)) = v j := by
      intro j
      show (if h : pkc.symm (pkc (j : n)) ∈ J then v ⟨pkc.symm (pkc (j : n)), h⟩ else 0) = v j
      have hmem : ((j : n)) ∈ J := j.2
      simp only [Equiv.symm_apply_apply, dif_pos hmem]
    have hoff : ∀ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk,
        q ∉ (Finset.univ : Finset ↥J).image (fun j : ↥J => pkc (j : n)) → u q = 0 := by
      intro q hq
      have hnotmem : ¬ (pkc.symm q ∈ J) := by
        intro h
        exact hq (Finset.mem_image.mpr ⟨⟨pkc.symm q, h⟩, Finset.mem_univ _, by simp⟩)
      show (if h : pkc.symm q ∈ J then v ⟨pkc.symm q, h⟩ else 0) = 0
      rw [dif_neg hnotmem]
    have hinjJ : ∀ x ∈ (Finset.univ : Finset ↥J), ∀ y ∈ (Finset.univ : Finset ↥J),
        (fun j : ↥J => pkc (j : n)) x = (fun j : ↥J => pkc (j : n)) y → x = y :=
      fun x _ y _ hxy => Subtype.ext (pkc.injective hxy)
    have hinjI : ∀ x ∈ (Finset.univ : Finset ↥I), ∀ y ∈ (Finset.univ : Finset ↥I),
        (fun i : ↥I => pkr (i : m)) x = (fun i : ↥I => pkr (i : m)) y → x = y :=
      fun x _ y _ hxy => Subtype.ext (pkr.injective hxy)
    have hsum_u : (∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, (u q) ^ 2) = ∑ j : ↥J, (v j) ^ 2 := by
      have himg : (∑ q ∈ (Finset.univ : Finset ↥J).image (fun j : ↥J => pkc (j : n)), (u q) ^ 2)
          = ∑ j : ↥J, (v j) ^ 2 := by
        rw [Finset.sum_image hinjJ]
        exact Finset.sum_congr rfl (fun j _ => by rw [hφ j])
      have hsub : (∑ q ∈ (Finset.univ : Finset ↥J).image (fun j : ↥J => pkc (j : n)), (u q) ^ 2)
          = ∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, (u q) ^ 2 :=
        Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by rw [hoff x hx]; ring)
      rw [← hsub, himg]
    have hMv : ∀ i : ↥I, M.mulVec v i
        = ∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, T (pkr ↑i) q * u q := by
      intro i
      have h1 : M.mulVec v i = ∑ j : ↥J, T (pkr (i : m)) (pkc (j : n)) * v j := by
        simp only [Matrix.mulVec, dotProduct, hMdef, Matrix.submatrix]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        show W ↑i ↑j * v j = T (pkr (i : m)) (pkc (j : n)) * v j
        rw [hWpt]
      have h2 : (∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, T (pkr (i : m)) q * u q)
          = ∑ j : ↥J, T (pkr (i : m)) (pkc (j : n)) * v j := by
        have himg : (∑ q ∈ (Finset.univ : Finset ↥J).image (fun j : ↥J => pkc (j : n)),
              T (pkr (i : m)) q * u q)
            = ∑ j : ↥J, T (pkr (i : m)) (pkc (j : n)) * v j := by
          rw [Finset.sum_image hinjJ]
          exact Finset.sum_congr rfl (fun j _ => by rw [hφ j])
        have hsub : (∑ q ∈ (Finset.univ : Finset ↥J).image (fun j : ↥J => pkc (j : n)),
              T (pkr (i : m)) q * u q)
            = ∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, T (pkr (i : m)) q * u q :=
          Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by rw [hoff x hx, mul_zero])
        rw [← hsub, himg]
      rw [h1, h2]
    have hIle : (∑ i : ↥I, (M.mulVec v i) ^ 2)
        ≤ ∑ p : Fin 1 ⊕ Fin w0, (∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, T p q * u q) ^ 2 := by
      have himg : (∑ p ∈ (Finset.univ : Finset ↥I).image (fun i : ↥I => pkr (i : m)),
            (∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, T p q * u q) ^ 2)
          = ∑ i : ↥I, (M.mulVec v i) ^ 2 := by
        rw [Finset.sum_image hinjI]
        exact Finset.sum_congr rfl (fun i _ => by rw [hMv i])
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => sq_nonneg _)
    calc (∑ i : ↥I, (M.mulVec v i) ^ 2)
        ≤ ∑ p : Fin 1 ⊕ Fin w0, (∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, T p q * u q) ^ 2 := hIle
      _ ≤ ∑ q : (Fin 1 ⊕ Fin w0) ⊕ Fin wk, (u q) ^ 2 := hcore u hu
      _ = ∑ j : ↥J, (v j) ^ 2 := hsum_u
  suffices h : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ ≤ 1 by
    simpa [opNorm] using h
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
  intro x
  have hx : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x
      = WithLp.toLp 2 (M.mulVec x.ofLp) := by
    show (Matrix.toEuclideanLin M) x = WithLp.toLp 2 (M.mulVec x.ofLp)
    exact Matrix.toEuclideanLin_apply M x
  rw [hx, one_mul]
  have h2 : ‖WithLp.toLp 2 (M.mulVec x.ofLp)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [WithLp.ofLp_toLp, hsq]
    exact key x.ofLp
  nlinarith [norm_nonneg (WithLp.toLp 2 (M.mulVec x.ofLp)), norm_nonneg x]
  /- @proof-region region.target-node.session.926aa25efa92facc end -/

end

end Statlib.Imported

