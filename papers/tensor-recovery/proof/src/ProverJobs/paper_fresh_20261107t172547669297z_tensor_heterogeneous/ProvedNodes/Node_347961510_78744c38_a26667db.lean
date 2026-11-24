import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixRecovery.MatrixRipRecoveryBound
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_342635520_af2d06c8_bc56f114

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_347961510_78744c38 : ∀ {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : TensorFrame k E) (lamLR lamSP : ℝ) (I_LR I_SP : Finset (Fin k))
    (hlamLR : I_LR.Nonempty → 0 ≤ lamLR) (hlamSP : I_SP.Nonempty → 0 ≤ lamSP),
    (∀ M H : E,
        Rpen F lamLR lamSP I_LR I_SP (M + H)
          ≤ Rpen F lamLR lamSP I_LR I_SP M + Rpen F lamLR lamSP I_LR I_SP H) ∧
    (∀ M : E, Rpen F lamLR lamSP I_LR I_SP (-M) = Rpen F lamLR lamSP I_LR I_SP M) ∧
    (Rpen F lamLR lamSP I_LR I_SP 0 = 0 ∧
      ∀ M : E, 0 ≤ Rpen F lamLR lamSP I_LR I_SP M) ∧
    (∀ (c : ℝ) (M : E),
        Rpen F lamLR lamSP I_LR I_SP (c • M) = |c| * Rpen F lamLR lamSP I_LR I_SP M) ∧
    (∀ (t : ℝ) (M H : E), 0 ≤ t → t ≤ 1 →
        Rpen F lamLR lamSP I_LR I_SP ((1 - t) • M + t • H)
          ≤ (1 - t) * Rpen F lamLR lamSP I_LR I_SP M
            + t * Rpen F lamLR lamSP I_LR I_SP H) := by
  /- @proof-region region.target-node.session.2a8ed109791fef4c begin -/
  intro k E instAdd instIP F lamLR lamSP I_LR I_SP hLR hSP
  let SLg : E → ℝ := fun M => ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l M)
  let SPg : E → ℝ := fun M => ∑ p ∈ I_SP, l21Norm (F.unf p M)
  have nn_zero : ∀ {m n : ℕ}, Statlib.HighDim.Vocabulary.nuclearNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
    intro m n
    exact (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg (0 : Matrix (Fin m) (Fin n) ℝ)).2.mpr rfl
  have hSLsub : ∀ M H : E, SLg (M + H) ≤ SLg M + SLg H := by
    intro M H
    have key :
        (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l (M + H)))
          ≤ (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l M))
            + (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun l _ => by
        rw [map_add]
        exact Statlib.HighDim.MatrixAnalysis.nuclearNorm_add_le _ _)
    exact key
  have hSLeven : ∀ M : E, SLg (-M) = SLg M := by
    intro M
    have key :
        (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l (-M)))
          = (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l M)) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [map_neg, Statlib.HighDim.MatrixRecovery.nuclearNorm_neg]
    exact key
  have hSLzero : SLg 0 = 0 := by
    have key : (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l (0 : E))) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      rw [map_zero]
      exact nn_zero
    exact key
  have hSLnonneg : ∀ M : E, 0 ≤ SLg M := by
    intro M
    have key : 0 ≤ (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l M)) :=
      Finset.sum_nonneg (fun l _ => (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg (F.unf l M)).1)
    exact key
  have rowL2_neg : ∀ {n : ℕ} (v : Fin n → ℝ), rowL2 (-v) = rowL2 v := by
    intro n v
    have h : (∑ j, (-v) j ^ 2) = (∑ j, v j ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Pi.neg_apply]
      ring
    show Real.sqrt (∑ j, (-v) j ^ 2) = Real.sqrt (∑ j, v j ^ 2)
    rw [h]
  have rowL2_zero : ∀ {n : ℕ}, rowL2 (0 : Fin n → ℝ) = 0 := by
    intro n
    show Real.sqrt (∑ j, (0 : Fin n → ℝ) j ^ 2) = 0
    simp
  have rowL2_nonneg : ∀ {n : ℕ} (v : Fin n → ℝ), 0 ≤ rowL2 v := by
    intro n v
    exact Real.sqrt_nonneg _
  have l21_neg : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), l21Norm (-A) = l21Norm A := by
    intro m n A
    show (∑ i, rowL2 ((-A) i)) = (∑ i, rowL2 (A i))
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.neg_apply]
    exact rowL2_neg (A i)
  have l21_zero : ∀ {m n : ℕ}, l21Norm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
    intro m n
    show (∑ i, rowL2 ((0 : Matrix (Fin m) (Fin n) ℝ) i)) = 0
    apply Finset.sum_eq_zero
    intro i _
    rw [Pi.zero_apply]
    exact rowL2_zero
  have l21_nonneg : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), 0 ≤ l21Norm A := by
    intro m n A
    show 0 ≤ ∑ i, rowL2 (A i)
    exact Finset.sum_nonneg (fun i _ => rowL2_nonneg (A i))
  have nn_smul : ∀ {m n : ℕ} (a : ℝ) (A : Matrix (Fin m) (Fin n) ℝ),
      Statlib.HighDim.Vocabulary.nuclearNorm (a • A) = |a| * Statlib.HighDim.Vocabulary.nuclearNorm A := by
    intro m n a A
    by_cases ha : 0 ≤ a
    · rw [statopia_math_node_342635520_af2d06c8 a A ha, abs_of_nonneg ha]
    · have hmain : Statlib.HighDim.Vocabulary.nuclearNorm (|a| • A)
          = |a| * Statlib.HighDim.Vocabulary.nuclearNorm A :=
        statopia_math_node_342635520_af2d06c8 |a| A (abs_nonneg a)
      have hrep : a • A = -(|a| • A) := by
        rw [abs_of_neg (not_le.mp ha), neg_smul, neg_neg]
      rw [hrep, Statlib.HighDim.MatrixRecovery.nuclearNorm_neg, hmain]
  have hSLhom : ∀ (a : ℝ) (M : E), SLg (a • M) = |a| * SLg M := by
    intro a M
    show (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l (a • M)))
        = |a| * (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l M))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul, nn_smul]
  have rowL2_add : ∀ {n : ℕ} (v w : Fin n → ℝ), rowL2 (v + w) ≤ rowL2 v + rowL2 w := by
    intro n v w
    have hAnn : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (v j))
    have hBnn : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (w j))
    have hCS : (∑ j, v j * w j) ^ 2 ≤ (∑ j, v j ^ 2) * (∑ j, w j ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
    have hAB : (Real.sqrt (∑ j, v j ^ 2) * Real.sqrt (∑ j, w j ^ 2)) ^ 2
        = (∑ j, v j ^ 2) * (∑ j, w j ^ 2) := by
      rw [mul_pow, pow_two, pow_two, Real.mul_self_sqrt hAnn, Real.mul_self_sqrt hBnn]
    have hCsq : (∑ j, v j * w j) ^ 2
        ≤ (Real.sqrt (∑ j, v j ^ 2) * Real.sqrt (∑ j, w j ^ 2)) ^ 2 := by
      rw [hAB]; exact hCS
    have hXnn : 0 ≤ Real.sqrt (∑ j, v j ^ 2) * Real.sqrt (∑ j, w j ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hCbound : (∑ j, v j * w j)
        ≤ Real.sqrt (∑ j, v j ^ 2) * Real.sqrt (∑ j, w j ^ 2) := by
      have hCsq' : (∑ j, v j * w j) ^ 2
          ≤ (Real.sqrt (∑ j, v j ^ 2) * Real.sqrt (∑ j, w j ^ 2))
            * (Real.sqrt (∑ j, v j ^ 2) * Real.sqrt (∑ j, w j ^ 2)) := by
        rw [← pow_two]; exact hCsq
      have h := Real.le_sqrt_of_sq_le hCsq'
      rwa [Real.sqrt_mul_self_eq_abs, abs_of_nonneg hXnn] at h
    have hS_eq : (∑ j, (v + w) j ^ 2)
        = (∑ j, v j ^ 2) + 2 * (∑ j, v j * w j) + (∑ j, w j ^ 2) := by
      have h1 : (∑ j, (v + w) j ^ 2) = ∑ j, (v j ^ 2 + 2 * (v j * w j) + w j ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Pi.add_apply]
        ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hAsq : Real.sqrt (∑ j, v j ^ 2) * Real.sqrt (∑ j, v j ^ 2) = ∑ j, v j ^ 2 :=
      Real.mul_self_sqrt hAnn
    have hBsq : Real.sqrt (∑ j, w j ^ 2) * Real.sqrt (∑ j, w j ^ 2) = ∑ j, w j ^ 2 :=
      Real.mul_self_sqrt hBnn
    have hfin : (∑ j, (v + w) j ^ 2)
        ≤ (Real.sqrt (∑ j, v j ^ 2) + Real.sqrt (∑ j, w j ^ 2)) ^ 2 := by
      nlinarith [hS_eq, hCbound, hAsq, hBsq]
    have hsqrt : Real.sqrt ((Real.sqrt (∑ j, v j ^ 2) + Real.sqrt (∑ j, w j ^ 2)) ^ 2)
        = Real.sqrt (∑ j, v j ^ 2) + Real.sqrt (∑ j, w j ^ 2) := by
      rw [pow_two, Real.sqrt_mul_self_eq_abs,
        abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    show Real.sqrt (∑ j, (v + w) j ^ 2)
        ≤ Real.sqrt (∑ j, v j ^ 2) + Real.sqrt (∑ j, w j ^ 2)
    rw [← hsqrt]
    exact Real.sqrt_le_sqrt hfin
  have l21_add : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ), l21Norm (A + B) ≤ l21Norm A + l21Norm B := by
    intro m n A B
    show (∑ i, rowL2 ((A + B) i)) ≤ (∑ i, rowL2 (A i)) + (∑ i, rowL2 (B i))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Pi.add_apply]
    exact rowL2_add (A i) (B i)
  have hSPsub : ∀ M H : E, SPg (M + H) ≤ SPg M + SPg H := by
    intro M H
    show (∑ p ∈ I_SP, l21Norm (F.unf p (M + H)))
        ≤ (∑ p ∈ I_SP, l21Norm (F.unf p M)) + (∑ p ∈ I_SP, l21Norm (F.unf p H))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    rw [map_add]
    exact l21_add (F.unf p M) (F.unf p H)
  have hSPeven : ∀ M : E, SPg (-M) = SPg M := by
    intro M
    show (∑ p ∈ I_SP, l21Norm (F.unf p (-M))) = (∑ p ∈ I_SP, l21Norm (F.unf p M))
    apply Finset.sum_congr rfl
    intro p _
    rw [map_neg]
    exact l21_neg (F.unf p M)
  have hSPzero : SPg 0 = 0 := by
    show (∑ p ∈ I_SP, l21Norm (F.unf p (0 : E))) = 0
    apply Finset.sum_eq_zero
    intro p _
    rw [map_zero]
    exact l21_zero
  have hSPnonneg : ∀ M : E, 0 ≤ SPg M := by
    intro M
    show 0 ≤ ∑ p ∈ I_SP, l21Norm (F.unf p M)
    exact Finset.sum_nonneg (fun p _ => l21_nonneg (F.unf p M))
  have rowL2_smul : ∀ {n : ℕ} (a : ℝ) (v : Fin n → ℝ), rowL2 (a • v) = |a| * rowL2 v := by
    intro n a v
    have hS : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (v j))
    have hsq : (∑ j, (a • v) j ^ 2) = a ^ 2 * (∑ j, v j ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Pi.smul_apply, smul_eq_mul, mul_pow]
    show Real.sqrt (∑ j, (a • v) j ^ 2) = |a| * Real.sqrt (∑ j, v j ^ 2)
    rw [hsq]
    have hkey : a ^ 2 * (∑ j, v j ^ 2)
        = (a * Real.sqrt (∑ j, v j ^ 2)) * (a * Real.sqrt (∑ j, v j ^ 2)) := by
      nlinarith [Real.mul_self_sqrt hS]
    rw [hkey, Real.sqrt_mul_self_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have l21_smul : ∀ {m n : ℕ} (a : ℝ) (A : Matrix (Fin m) (Fin n) ℝ), l21Norm (a • A) = |a| * l21Norm A := by
    intro m n a A
    show (∑ i, rowL2 ((a • A) i)) = |a| * (∑ i, rowL2 (A i))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply]
    exact rowL2_smul a (A i)
  have hSPhom : ∀ (a : ℝ) (M : E), SPg (a • M) = |a| * SPg M := by
    intro a M
    show (∑ p ∈ I_SP, l21Norm (F.unf p (a • M))) = |a| * (∑ p ∈ I_SP, l21Norm (F.unf p M))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_smul]
    exact l21_smul a (F.unf p M)
  have hLRcase : 0 ≤ lamLR ∨ ∀ M : E, SLg M = 0 := by
    by_cases h : I_LR.Nonempty
    · exact Or.inl (hLR h)
    · refine Or.inr (fun M => ?_)
      have hI : I_LR = ∅ := by
        by_contra hne
        exact h (Finset.nonempty_iff_ne_empty.mpr hne)
      have key : (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l M)) = 0 := by
        rw [hI]
        simp
      exact key
  have hSPcase : 0 ≤ lamSP ∨ ∀ M : E, SPg M = 0 := by
    by_cases h : I_SP.Nonempty
    · exact Or.inl (hSP h)
    · refine Or.inr (fun M => ?_)
      have hI : I_SP = ∅ := by
        by_contra hne
        exact h (Finset.nonempty_iff_ne_empty.mpr hne)
      have key : (∑ p ∈ I_SP, l21Norm (F.unf p M)) = 0 := by
        rw [hI]
        simp
      exact key
  have scaleProps : ∀ (c : ℝ) (g : E → ℝ),
      (0 ≤ c ∨ ∀ M : E, g M = 0) →
      (∀ M H : E, g (M + H) ≤ g M + g H) →
      (∀ M : E, g (-M) = g M) → g 0 = 0 → (∀ M : E, 0 ≤ g M) →
      (∀ (a : ℝ) (M : E), g (a • M) = |a| * g M) →
      (∀ M H : E, c * g (M + H) ≤ c * g M + c * g H) ∧
        (∀ M : E, c * g (-M) = c * g M) ∧
          (c * g 0 = 0 ∧ ∀ M : E, 0 ≤ c * g M) ∧
            (∀ (a : ℝ) (M : E), c * g (a • M) = |a| * (c * g M)) ∧
              (∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ M H : E,
                c * g ((1 - t) • M + t • H) ≤ (1 - t) * (c * g M) + t * (c * g H)) := by
    intro c g hcase hsub heven hzero hnonneg hhom
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro M H
      rcases hcase with hc | hg
      · have h := mul_le_mul_of_nonneg_left (hsub M H) hc
        rw [mul_add] at h
        exact h
      · rw [hg (M + H), hg M, hg H]; simp
    · intro M
      rcases hcase with hc | hg
      · rw [heven M]
      · rw [hg (-M), hg M]
    · refine ⟨?_, ?_⟩
      · rcases hcase with hc | hg
        · rw [hzero, mul_zero]
        · rw [hg 0, mul_zero]
      · intro M
        rcases hcase with hc | hg
        · exact mul_nonneg hc (hnonneg M)
        · rw [hg M, mul_zero]
    · intro a M
      rcases hcase with hc | hg
      · rw [hhom a M]; ring
      · rw [hg (a • M), hg M]; simp
    · intro t ht M H
      obtain ⟨ht0, ht1⟩ := ht
      rcases hcase with hc | hg
      · have h1t : 0 ≤ 1 - t := by linarith
        have hs : g ((1 - t) • M + t • H) ≤ g ((1 - t) • M) + g (t • H) :=
          hsub ((1 - t) • M) (t • H)
        rw [hhom (1 - t) M, hhom t H, abs_of_nonneg h1t, abs_of_nonneg ht0] at hs
        have h2 : c * g ((1 - t) • M + t • H) ≤ c * ((1 - t) * g M + t * g H) :=
          mul_le_mul_of_nonneg_left hs hc
        have e : c * ((1 - t) * g M + t * g H) = (1 - t) * (c * g M) + t * (c * g H) := by ring
        rw [e] at h2
        exact h2
      · rw [hg ((1 - t) • M + t • H), hg M, hg H]; simp
  have hRpen_eq : ∀ M : E, Rpen F lamLR lamSP I_LR I_SP M = lamLR * SLg M + lamSP * SPg M :=
    fun M => rfl
  have hL := scaleProps lamLR SLg hLRcase hSLsub hSLeven hSLzero hSLnonneg hSLhom
  have hR := scaleProps lamSP SPg hSPcase hSPsub hSPeven hSPzero hSPnonneg hSPhom
  obtain ⟨hLsub, hLeven, ⟨hLzero, hLnn⟩, hLhom, hLconv⟩ := hL
  obtain ⟨hRsub, hReven, ⟨hRzero, hRnn⟩, hRhom, hRconv⟩ := hR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M H
    have h1 := hLsub M H
    have h2 := hRsub M H
    rw [hRpen_eq (M + H), hRpen_eq M, hRpen_eq H]
    linarith [h1, h2]
  · intro M
    rw [hRpen_eq (-M), hRpen_eq M, hLeven M, hReven M]
  · refine ⟨?_, ?_⟩
    · rw [hRpen_eq 0, hLzero, hRzero]; ring
    · intro M
      rw [hRpen_eq M]
      linarith [hLnn M, hRnn M]
  · intro c M
    rw [hRpen_eq (c • M), hRpen_eq M, hLhom c M, hRhom c M]
    ring
  · intro t M H ht0 ht1
    have h1 := hLconv t ⟨ht0, ht1⟩ M H
    have h2 := hRconv t ⟨ht0, ht1⟩ M H
    calc Rpen F lamLR lamSP I_LR I_SP ((1 - t) • M + t • H)
        = lamLR * SLg ((1 - t) • M + t • H) + lamSP * SPg ((1 - t) • M + t • H) := hRpen_eq ((1 - t) • M + t • H)
      _ ≤ ((1 - t) * (lamLR * SLg M) + t * (lamLR * SLg H))
            + ((1 - t) * (lamSP * SPg M) + t * (lamSP * SPg H)) := by linarith [h1, h2]
      _ = (1 - t) * Rpen F lamLR lamSP I_LR I_SP M + t * Rpen F lamLR lamSP I_LR I_SP H := by
            rw [hRpen_eq M, hRpen_eq H]; ring
  /- @proof-region region.target-node.session.2a8ed109791fef4c end -/

end Statlib.Imported
