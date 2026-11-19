import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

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
theorem statopia_math_node_2696204197_bdca3f2e : ∀ (n : ℕ) (R β : Fin n → ℝ),
    (let c : ℝ := (Real.sqrt 2)⁻¹;
     let mcf : Fin ((n + 1) + n) → ℝ :=
       fun q => if hq : (q : ℕ) = 0 then 1
         else if hq2 : (q : ℕ) ≤ n then R ⟨(q : ℕ) - 1, by omega⟩
         else 0;
     let mcfm : Fin ((n + 1) + n) → ℝ :=
       fun q => if hq : (q : ℕ) = 0 then 1
         else if hq2 : (q : ℕ) ≤ n then -(R ⟨(q : ℕ) - 1, by omega⟩)
         else 0;
     let Θ : SSNN :=
       { depth := 2
         dim := fun j => match j with
           | 0 => n + 1
           | 1 => (n + 1) + n
           | 2 => 4 + n
           | _ => n + 1
         weight := fun j => match j with
           | 0 => fun (i : Fin ((n + 1) + n)) (q : Fin (n + 1)) =>
               if h0 : (i : ℕ) = 0 then (if (q : ℕ) = 0 then (1 : ℝ) else 0)
               else if h1 : (i : ℕ) ≤ n then (if (q : ℕ) = (i : ℕ) then (-1 : ℝ) else 0)
               else (if (q : ℕ) = (i : ℕ) - n then (1 : ℝ) else 0)
           | 1 => fun (i : Fin (4 + n)) (q : Fin ((n + 1) + n)) =>
               if (i : ℕ) = 0 then c * mcf q
               else if (i : ℕ) = 1 then -(c * mcf q)
               else if (i : ℕ) = 2 then c * mcfm q
               else if (i : ℕ) = 3 then -(c * mcfm q)
               else if (q : ℕ) = (i : ℕ) - 3 then (-1 : ℝ)
               else if (q : ℕ) = (i : ℕ) - 4 + (n + 1) then (1 : ℝ)
               else 0
           | 2 => fun (i : Fin (n + 1)) (q : Fin (4 + n)) =>
               if (i : ℕ) = 0 then (if (q : ℕ) = 0 then c else if (q : ℕ) = 1 then -c
                 else if (q : ℕ) = 2 then -c else if (q : ℕ) = 3 then -c else 0)
               else (if (q : ℕ) = (i : ℕ) + 3 then (1 : ℝ) else 0)
           | _ => 0
         bias := fun j => match j with
           | 0 => fun (i : Fin ((n + 1) + n)) =>
               if h0 : (i : ℕ) = 0 then 0
               else if h1 : (i : ℕ) ≤ n then β ⟨(i : ℕ) - 1, by omega⟩
               else -β ⟨(i : ℕ) - (n + 1), by omega⟩
           | 1 => fun (i : Fin (4 + n)) =>
               if h4 : 4 ≤ (i : ℕ) then β ⟨(i : ℕ) - 4, by omega⟩ else 0
           | _ => 0 };
     ssnpFactor Θ 0 ≤ 1) := by
  /- @proof-region region.target-node.session.aba70dd1f1efac3d begin -/
  intro n R β c mcf mcfm Θ
  simp only [ssnpFactor]
  refine Real.sSup_le ?_ zero_le_one
  rintro x ⟨I, J, hI, hJ, rfl⟩
  have hJ' : J = Finset.univ := hJ
  subst hJ'
  simp only [submatrixNorm]
  split_ifs with hne
  · have hI' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → rowPair Θ 0 i ≠ -(rowPair Θ 0 j) := by
      simpa [admSet, Θ] using hI
    set f : Fin ((n + 1) + n) → Fin (n + 1) := fun i =>
      if (i : ℕ) = 0 then ⟨0, by omega⟩
      else if h : (i : ℕ) ≤ n then ⟨(i : ℕ), by omega⟩
      else ⟨(i : ℕ) - n, by omega⟩ with hf
    set s : Fin ((n + 1) + n) → ℝ := fun i =>
      if (i : ℕ) = 0 then 1 else if (i : ℕ) ≤ n then -1 else 1 with hs
    have hW : ∀ (i : Fin ((n + 1) + n)) (q : Fin (n + 1)),
        Θ.weight 0 i q = if q = f i then s i else 0 := by
      intro i q
      by_cases h0 : (i : ℕ) = 0
      · have hfi : f i = (⟨0, by omega⟩ : Fin (n + 1)) := by rw [hf]; simp [h0]
        have hsi : s i = 1 := by rw [hs]; simp [h0]
        rw [hfi, hsi]
        show (if (i : ℕ) = 0 then (if (q : ℕ) = 0 then (1 : ℝ) else 0)
            else if (i : ℕ) ≤ n then (if (q : ℕ) = (i : ℕ) then (-1 : ℝ) else 0)
            else (if (q : ℕ) = (i : ℕ) - n then (1 : ℝ) else 0))
          = (if q = (⟨0, by omega⟩ : Fin (n + 1)) then (1 : ℝ) else 0)
        rw [if_pos h0]
        by_cases hq : (q : ℕ) = 0
        · rw [if_pos hq, if_pos (Fin.ext hq)]
        · rw [if_neg hq, if_neg (fun h => hq (by rw [h]))]
      · by_cases h1 : (i : ℕ) ≤ n
        · have hfi : f i = (⟨(i : ℕ), by omega⟩ : Fin (n + 1)) := by rw [hf]; simp [h0, h1]
          have hsi : s i = -1 := by rw [hs]; simp [h0, h1]
          rw [hfi, hsi]
          show (if (i : ℕ) = 0 then (if (q : ℕ) = 0 then (1 : ℝ) else 0)
              else if (i : ℕ) ≤ n then (if (q : ℕ) = (i : ℕ) then (-1 : ℝ) else 0)
              else (if (q : ℕ) = (i : ℕ) - n then (1 : ℝ) else 0))
            = (if q = (⟨(i : ℕ), by omega⟩ : Fin (n + 1)) then (-1 : ℝ) else 0)
          rw [if_neg h0, if_pos h1]
          by_cases hq : (q : ℕ) = (i : ℕ)
          · rw [if_pos hq, if_pos (Fin.ext hq)]
          · rw [if_neg hq, if_neg (fun h => hq (by rw [h]))]
        · have hfi : f i = (⟨(i : ℕ) - n, by omega⟩ : Fin (n + 1)) := by rw [hf]; simp [h0, h1]
          have hsi : s i = 1 := by rw [hs]; simp [h0, h1]
          rw [hfi, hsi]
          show (if (i : ℕ) = 0 then (if (q : ℕ) = 0 then (1 : ℝ) else 0)
              else if (i : ℕ) ≤ n then (if (q : ℕ) = (i : ℕ) then (-1 : ℝ) else 0)
              else (if (q : ℕ) = (i : ℕ) - n then (1 : ℝ) else 0))
            = (if q = (⟨(i : ℕ) - n, by omega⟩ : Fin (n + 1)) then (1 : ℝ) else 0)
          rw [if_neg h0, if_neg h1]
          by_cases hq : (q : ℕ) = (i : ℕ) - n
          · rw [if_pos hq, if_pos (Fin.ext hq)]
          · rw [if_neg hq, if_neg (fun h => hq (by rw [h]))]
    have hfv0 : ∀ (i : Fin ((n + 1) + n)), (i : ℕ) = 0 → (f i : ℕ) = 0 := by
      intro i h0
      rw [hf]
      simp [h0]
    have hfv1 : ∀ (i : Fin ((n + 1) + n)), (i : ℕ) ≠ 0 → (i : ℕ) ≤ n →
        (f i : ℕ) = (i : ℕ) := by
      intro i h0 h1
      rw [hf]
      simp [h0, h1]
    have hfv2 : ∀ (i : Fin ((n + 1) + n)), ¬ (i : ℕ) ≤ n →
        (f i : ℕ) = (i : ℕ) - n := by
      intro i h1
      have h0 : (i : ℕ) ≠ 0 := by omega
      rw [hf]
      simp [h0, h1]
    have hs0 : ∀ (i : Fin ((n + 1) + n)), (i : ℕ) = 0 → s i = 1 := by
      intro i h0
      rw [hs]
      simp [h0]
    have hs1 : ∀ (i : Fin ((n + 1) + n)), (i : ℕ) ≠ 0 → (i : ℕ) ≤ n → s i = -1 := by
      intro i h0 h1
      rw [hs]
      simp [h0, h1]
    have hs2 : ∀ (i : Fin ((n + 1) + n)), ¬ (i : ℕ) ≤ n → s i = 1 := by
      intro i h1
      have h0 : (i : ℕ) ≠ 0 := by omega
      rw [hs]
      simp [h0, h1]
    have hb1 : ∀ (i : Fin ((n + 1) + n)) (k : Fin n), (i : ℕ) = (k : ℕ) + 1 →
        Θ.bias 0 i = β k := by
      intro i k hk
      have h0 : (i : ℕ) ≠ 0 := by omega
      have h1 : (i : ℕ) ≤ n := by omega
      have hfin : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) = k := by
        apply Fin.ext
        show (i : ℕ) - 1 = (k : ℕ)
        omega
      simp only [Θ]
      rw [dif_neg h0, dif_pos h1]
      exact congrArg β hfin
    have hb2 : ∀ (i : Fin ((n + 1) + n)) (k : Fin n), (i : ℕ) = (k : ℕ) + (n + 1) →
        Θ.bias 0 i = -β k := by
      intro i k hk
      have h0 : (i : ℕ) ≠ 0 := by omega
      have h1 : ¬ (i : ℕ) ≤ n := by omega
      have hfin : (⟨(i : ℕ) - (n + 1), by omega⟩ : Fin n) = k := by
        apply Fin.ext
        show (i : ℕ) - (n + 1) = (k : ℕ)
        omega
      simp only [Θ]
      rw [dif_neg h0, dif_neg h1]
      exact congrArg (fun x => -β x) hfin
    have crossbias : ∀ (i j : Fin ((n + 1) + n)), (i : ℕ) ≠ 0 → (i : ℕ) ≤ n →
        (j : ℕ) = (i : ℕ) + n → Θ.bias 0 i = -(Θ.bias 0 j) := by
      intro i j hi0 hi1 hrel
      let k : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      have hki : (i : ℕ) = (k : ℕ) + 1 := by
        have hkk : (k : ℕ) = (i : ℕ) - 1 := rfl
        omega
      have hkj : (j : ℕ) = (k : ℕ) + (n + 1) := by
        have hkk : (k : ℕ) = (i : ℕ) - 1 := rfl
        omega
      rw [hb1 i k hki, hb2 j k hkj, neg_neg]
    have mkrow : ∀ (i j : Fin ((n + 1) + n)), f i = f j → s i = -s j →
        Θ.bias 0 i = -(Θ.bias 0 j) → rowPair Θ 0 i = -rowPair Θ 0 j := by
      intro i j hfij hsi hbi
      refine Prod.ext ?_ ?_
      · funext q
        show Θ.weight 0 i q = -(Θ.weight 0 j q)
        rw [hW i q, hW j q, hsi]
        by_cases hq : q = f j
        · rw [if_pos hq, if_pos (hfij ▸ hq)]
        · rw [if_neg hq, if_neg (fun h => hq (hfij ▸ h))]
          ring
      · show Θ.bias 0 i = -(Θ.bias 0 j)
        exact hbi
    have hinj : ∀ (i j : Fin ((n + 1) + n)), i ∈ I → j ∈ I → f i = f j → i = j := by
      intro i j hi hj hfij
      by_contra hne
      have hval : (f i : ℕ) = (f j : ℕ) := by rw [hfij]
      suffices hrow : rowPair Θ 0 i = -rowPair Θ 0 j from hI' i hi j hj hne hrow
      by_cases hi0 : (i : ℕ) = 0
      · by_cases hj0 : (j : ℕ) = 0
        · exact absurd (Fin.ext (by rw [hi0, hj0])) hne
        · by_cases hj1 : (j : ℕ) ≤ n
          · have a : (f i : ℕ) = 0 := hfv0 i hi0
            have b : (f j : ℕ) = (j : ℕ) := hfv1 j hj0 hj1
            rw [a, b] at hval
            exact absurd (Fin.ext (by rw [hi0]; omega)) hne
          · have a : (f i : ℕ) = 0 := hfv0 i hi0
            have b : (f j : ℕ) = (j : ℕ) - n := hfv2 j hj1
            rw [a, b] at hval
            exact absurd (Fin.ext (by rw [hi0]; omega)) hne
      · by_cases hi1 : (i : ℕ) ≤ n
        · by_cases hj0 : (j : ℕ) = 0
          · have a : (f i : ℕ) = (i : ℕ) := hfv1 i hi0 hi1
            have b : (f j : ℕ) = 0 := hfv0 j hj0
            rw [a, b] at hval
            exact absurd (Fin.ext (by rw [hj0]; omega)) hne
          · by_cases hj1 : (j : ℕ) ≤ n
            · have a : (f i : ℕ) = (i : ℕ) := hfv1 i hi0 hi1
              have b : (f j : ℕ) = (j : ℕ) := hfv1 j hj0 hj1
              rw [a, b] at hval
              exact absurd (Fin.ext hval) hne
            · have a : (f i : ℕ) = (i : ℕ) := hfv1 i hi0 hi1
              have b : (f j : ℕ) = (j : ℕ) - n := hfv2 j hj1
              have hrel : (j : ℕ) = (i : ℕ) + n := by rw [a, b] at hval; omega
              refine mkrow i j hfij ?_ (crossbias i j hi0 hi1 hrel)
              rw [hs1 i hi0 hi1, hs2 j hj1]
        · by_cases hj0 : (j : ℕ) = 0
          · have a : (f i : ℕ) = (i : ℕ) - n := hfv2 i hi1
            have b : (f j : ℕ) = 0 := hfv0 j hj0
            rw [a, b] at hval
            exact absurd (Fin.ext (by rw [hj0]; omega)) hne
          · by_cases hj1 : (j : ℕ) ≤ n
            · have a : (f i : ℕ) = (i : ℕ) - n := hfv2 i hi1
              have b : (f j : ℕ) = (j : ℕ) := hfv1 j hj0 hj1
              have hrel : (i : ℕ) = (j : ℕ) + n := by rw [a, b] at hval; omega
              have hbias : Θ.bias 0 i = -(Θ.bias 0 j) := by
                rw [crossbias j i hj0 hj1 hrel, neg_neg]
              refine mkrow i j hfij ?_ hbias
              rw [hs2 i hi1, hs1 j hj0 hj1]
              norm_num
            · have a : (f i : ℕ) = (i : ℕ) - n := hfv2 i hi1
              have b : (f j : ℕ) = (j : ℕ) - n := hfv2 j hj1
              have hij : (i : ℕ) = (j : ℕ) := by rw [a, b] at hval; omega
              exact absurd (Fin.ext hij) hne
    set A : Matrix ↥I ↥(Finset.univ : Finset (Fin (n + 1))) ℝ :=
      fun (i : ↥I) (j : ↥(Finset.univ : Finset (Fin (n + 1)))) =>
        Θ.weight 0 (i : Fin ((n + 1) + n)) (j : Fin (n + 1)) with hA
    have hssq : ∀ (i : Fin ((n + 1) + n)), s i * s i = 1 := by
      intro i
      by_cases h0 : (i : ℕ) = 0
      · rw [hs0 i h0]; norm_num
      · by_cases h1 : (i : ℕ) ≤ n
        · rw [hs1 i h0 h1]; norm_num
        · rw [hs2 i h1]; norm_num
    have hmul : ∀ (w : ↥(Finset.univ) → ℝ) (i : ↥I),
        (A.mulVec w) i = s (i : Fin ((n + 1) + n)) *
          w ⟨f (i : Fin ((n + 1) + n)), Finset.mem_univ _⟩ := by
      intro w i
      have hterm : ∀ j : ↥(Finset.univ),
          A i j = if ((j : ↥(Finset.univ)) : Fin (n + 1)) = f (i : Fin ((n + 1) + n))
            then s (i : Fin ((n + 1) + n)) else 0 := by
        intro j
        exact hW (i : Fin ((n + 1) + n)) (j : Fin (n + 1))
      calc (A.mulVec w) i = ∑ j : ↥(Finset.univ), A i j * w j := rfl
        _ = ∑ j : ↥(Finset.univ),
              ((if ((j : ↥(Finset.univ)) : Fin (n + 1)) = f (i : Fin ((n + 1) + n))
                then s (i : Fin ((n + 1) + n)) else 0) * w j) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hterm j]
        _ = s (i : Fin ((n + 1) + n)) *
              w ⟨f (i : Fin ((n + 1) + n)), Finset.mem_univ _⟩ := by
            refine (Finset.sum_eq_single
              (⟨f (i : Fin ((n + 1) + n)), Finset.mem_univ _⟩ :
                ↥(Finset.univ : Finset (Fin (n + 1)))) ?_ ?_).trans ?_
            · intro b _ hb
              rw [if_neg (fun h => hb (Subtype.ext h)), zero_mul]
            · intro h
              exact absurd (Finset.mem_univ _) h
            · rw [if_pos rfl]
    have hsum : ∀ (w : ↥(Finset.univ) → ℝ),
        ∑ i : ↥I, (A.mulVec w i) ^ 2 ≤ ∑ q : ↥(Finset.univ), (w q) ^ 2 := by
      intro w
      have hinjI : ∀ x ∈ (Finset.univ : Finset ↥I), ∀ y ∈ (Finset.univ : Finset ↥I),
          (⟨f (x : Fin ((n + 1) + n)), Finset.mem_univ _⟩ :
            ↥(Finset.univ : Finset (Fin (n + 1)))) =
          (⟨f (y : Fin ((n + 1) + n)), Finset.mem_univ _⟩ :
            ↥(Finset.univ : Finset (Fin (n + 1)))) → x = y := by
        intro x _ y _ hxy
        have hxy' : f (x : Fin ((n + 1) + n)) = f (y : Fin ((n + 1) + n)) :=
          congrArg Subtype.val hxy
        exact Subtype.ext (hinj (x : Fin ((n + 1) + n)) (y : Fin ((n + 1) + n)) x.2 y.2 hxy')
      have h1 : ∑ i : ↥I, (A.mulVec w i) ^ 2
          = ∑ q ∈ (Finset.univ : Finset ↥I).image
              (fun i : ↥I => (⟨f (i : Fin ((n + 1) + n)), Finset.mem_univ _⟩ :
                ↥(Finset.univ : Finset (Fin (n + 1))))), (w q) ^ 2 := by
        have h1' : ∑ i : ↥I, (A.mulVec w i) ^ 2
            = ∑ i : ↥I, (w ⟨f (i : Fin ((n + 1) + n)), Finset.mem_univ _⟩) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hmul w i, mul_pow, sq, hssq (i : Fin ((n + 1) + n)), one_mul]
        rw [h1']
        have h2 : ∑ q ∈ (Finset.univ : Finset ↥I).image
              (fun i : ↥I => (⟨f (i : Fin ((n + 1) + n)), Finset.mem_univ _⟩ :
                ↥(Finset.univ : Finset (Fin (n + 1))))), (w q) ^ 2
            = ∑ i : ↥I, (w ⟨f (i : Fin ((n + 1) + n)), Finset.mem_univ _⟩) ^ 2 := by
          apply Finset.sum_image
          exact hinjI
        exact h2.symm
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun q _ _ => sq_nonneg _)
    show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro v
    show ‖(Matrix.toEuclideanLin A) v‖ ≤ 1 * ‖v‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, one_mul,
      Matrix.ofLp_toEuclideanLin_apply]
    apply Real.sqrt_le_sqrt
    simp only [Real.norm_eq_abs, sq_abs]
    exact hsum v.ofLp
  · norm_num
  /- @proof-region region.target-node.session.aba70dd1f1efac3d end -/

end
end Statlib.Imported

