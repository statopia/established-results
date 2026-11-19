import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.InputCrossPort.Node_3274047771_a3b24dd4_d6574bc6

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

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
theorem input_cross_statopia_math_node_3207542314_84500998 : ∀ (theta1 theta2 theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hD2 : 1 ≤ theta2.depth)
    (hDim0 : theta2.dim 0 = theta1.dim (theta1.depth + 1))
    (hDepth : theta.depth = theta1.depth + theta2.depth)
    (hS1 : theta.dim (theta1.depth + 1) = theta2.dim 1)
    (hSm1 : theta.dim (theta1.depth + 2) = theta2.dim 2)
    (hQ1 : theta.dim theta1.depth = theta1.dim theta1.depth)
    (hSm0 : 1 ≤ theta1.depth →
      theta.dim ((theta1.depth - 1) + 1) = theta1.dim ((theta1.depth - 1) + 1))
    (hQ0 : 1 ≤ theta1.depth →
      theta.dim (theta1.depth - 1) = theta1.dim (theta1.depth - 1))
    (hWprev : ∀ (h1 : 1 ≤ theta1.depth)
      (i : Fin (theta.dim ((theta1.depth - 1) + 1))) (q : Fin (theta.dim (theta1.depth - 1))),
      theta.weight (theta1.depth - 1) i q =
        theta1.weight (theta1.depth - 1) (Fin.cast (hSm0 h1) i) (Fin.cast (hQ0 h1) q))
    (hBprev : ∀ (h1 : 1 ≤ theta1.depth)
      (i : Fin (theta.dim ((theta1.depth - 1) + 1))),
      theta.bias (theta1.depth - 1) i =
        theta1.bias (theta1.depth - 1) (Fin.cast (hSm0 h1) i))
    (hWglue : ∀ (i : Fin (theta.dim (theta1.depth + 1))) (q : Fin (theta.dim theta1.depth)),
      theta.weight theta1.depth i q =
        ∑ p : Fin (theta2.dim 0),
          theta2.weight 0 (Fin.cast hS1 i) p *
            theta1.weight theta1.depth (Fin.cast hDim0 p) (Fin.cast hQ1 q))
    (hBglue : ∀ (i : Fin (theta.dim (theta1.depth + 1))),
      theta.bias theta1.depth i =
        (∑ p : Fin (theta2.dim 0),
          theta2.weight 0 (Fin.cast hS1 i) p *
            theta1.bias theta1.depth (Fin.cast hDim0 p)) +
          theta2.bias 0 (Fin.cast hS1 i))
    (hWnext : ∀ (i : Fin (theta.dim (theta1.depth + 2)))
      (q : Fin (theta.dim (theta1.depth + 1))),
      theta.weight (theta1.depth + 1) i q =
        theta2.weight 1 (Fin.cast hSm1 i) (Fin.cast hS1 q))
    (hBnext : ∀ (i : Fin (theta.dim (theta1.depth + 2))),
      theta.bias (theta1.depth + 1) i = theta2.bias 1 (Fin.cast hSm1 i)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta theta1.depth ≤
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta1 theta1.depth * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 0 ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta (theta1.depth + 1) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 1 := by
  /- @proof-region region.target-node.session.f39d11b84a90f07a begin -/
  intro theta1 theta2 theta hD2 hDim0 hDepth hS1 hSm1 hQ1 hSm0 hQ0
    hWprev hBprev hWglue hBglue hWnext hBnext
  have hsub_nonneg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ)
      (I : Finset (Fin p)) (J : Finset (Fin q)), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J := by
    intro p q W I J
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    split_ifs with h
    · exact norm_nonneg _
    · exact le_refl 0
  have hbdd : ∀ (Ξ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ), BddAbove {c : ℝ |
      ∃ (I : Finset (Fin (Ξ.dim (n + 1)))) (J : Finset (Fin (Ξ.dim n))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ξ (n + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ξ n ∧ c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Ξ.weight n) I J} := by
    intro Ξ n
    have hfin : (Set.range (fun (p : Finset (Fin (Ξ.dim (n + 1))) × Finset (Fin (Ξ.dim n))) =>
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Ξ.weight n) p.1 p.2)).Finite := Set.finite_range _
    exact (hfin.subset (by rintro c ⟨I, J, -, -, rfl⟩; exact ⟨(I, J), rfl⟩)).bddAbove
  have hle_csSup : ∀ (Ξ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ) (I : Finset (Fin (Ξ.dim (n + 1))))
      (J : Finset (Fin (Ξ.dim n))), I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ξ (n + 1) → J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Ξ n →
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Ξ.weight n) I J ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Ξ n := by
    intro Ξ n I J hI hJ
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    exact le_csSup (hbdd Ξ n) ⟨I, J, hI, hJ, rfl⟩
  have hSnnp_nonneg : ∀ (Ξ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Ξ n := by
    intro Ξ n
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    exact Real.sSup_nonneg (by rintro c ⟨I, J, -, -, rfl⟩; exact hsub_nonneg _ _ _)
  constructor
  · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    refine Real.sSup_le ?_ (mul_nonneg (hSnnp_nonneg theta1 theta1.depth) (hSnnp_nonneg theta2 0))
    rintro c ⟨I, J, hI, hJ, rfl⟩
    have hsub_pos : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (S : Finset (Fin p))
        (T : Finset (Fin q)), S.Nonempty → T.Nonempty →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W S T = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥S) (j : ↥T) => W i.1 j.1) := by
      intro p q W S T h1 h2
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      rw [if_pos ⟨h1, h2⟩]
    have hsub_neg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (S : Finset (Fin p))
        (T : Finset (Fin q)), ¬ (S.Nonempty ∧ T.Nonempty) → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W S T = 0 := by
      intro p q W S T h
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      rw [if_neg h]
    have hequiv : ∀ {p q : ℕ} (h : p = q) (S : Finset (Fin p)),
        ∃ (e : ↥S ≃ ↥(S.image (Fin.cast h))),
          (∀ i, (e i).1 = Fin.cast h i.1) ∧ (∀ j, Fin.cast h (e.symm j).1 = j.1) := by
      intro p q h S
      let e : ↥S ≃ ↥(S.image (Fin.cast h)) :=
        { toFun := fun i => ⟨Fin.cast h i.1, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩
          invFun := fun j => ⟨Fin.cast h.symm j.1, by
            obtain ⟨a, ha, hja⟩ := Finset.mem_image.mp j.2
            have hcast : Fin.cast h.symm j.1 = a := by rw [← hja]; rfl
            rwa [hcast]⟩
          left_inv := fun i => Subtype.ext rfl
          right_inv := fun j => Subtype.ext rfl }
      refine ⟨e, ?_, ?_⟩
      · intro i; rfl
      · intro j
        exact congrArg Subtype.val (Equiv.apply_symm_apply e j)
    have huniv0 : (Finset.univ : Finset (Fin (theta2.dim 0))) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 0 := by
      simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
    have huniv1 :
        (Finset.univ : Finset (Fin (theta1.dim (theta1.depth + 1)))) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta1 (theta1.depth + 1) := by
      simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
    have hneD : ¬ (theta1.depth = theta.depth) := by omega
    have hne0 : ¬ (0 = theta2.depth) := by omega
    have hI₂ : I.image (Fin.cast hS1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 1 := by
      show I.image (Fin.cast hS1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 (0 + 1)
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hne0, Set.mem_setOf_eq]
      intro i hi j hj hij hneg
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
      have hi'j' : i' ≠ j' := fun h => hij (by rw [h])
      have hIpair : ∀ a ∈ I, ∀ b ∈ I, a ≠ b →
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair theta theta1.depth a ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair theta theta1.depth b) := by
        simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hneD, Set.mem_setOf_eq] using hI
      have h1p : ∀ p, theta2.weight 0 (Fin.cast hS1 i') p = -theta2.weight 0 (Fin.cast hS1 j') p :=
        fun p => congrFun (congrArg Prod.fst hneg) p
      have h2 : theta2.bias 0 (Fin.cast hS1 i') = -theta2.bias 0 (Fin.cast hS1 j') :=
        congrArg Prod.snd hneg
      refine hIpair i' hi' j' hj' hi'j' (Prod.ext ?_ ?_)
      · funext q
        show theta.weight theta1.depth i' q = -theta.weight theta1.depth j' q
        rw [hWglue i' q, hWglue j' q]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun p _ => by rw [h1p p, neg_mul])
      · show theta.bias theta1.depth i' = -theta.bias theta1.depth j'
        rw [hBglue i', hBglue j']
        have hS : (∑ p : Fin (theta2.dim 0),
              theta2.weight 0 (Fin.cast hS1 i') p * theta1.bias theta1.depth (Fin.cast hDim0 p))
            = -∑ p : Fin (theta2.dim 0),
              theta2.weight 0 (Fin.cast hS1 j') p * theta1.bias theta1.depth (Fin.cast hDim0 p) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun p _ => by rw [h1p p, neg_mul])
        rw [hS, h2, neg_add]
    have hJ₁ : J.image (Fin.cast hQ1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta1 theta1.depth := by
      have himage_univ : ∀ {p q : ℕ} (h : p = q),
          (Finset.univ : Finset (Fin p)).image (Fin.cast h) = Finset.univ := by
        intro p q h
        apply Finset.eq_univ_of_forall
        intro x
        exact Finset.mem_image.mpr ⟨Fin.cast h.symm x, Finset.mem_univ _, rfl⟩
      have hcast : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) {n n' : ℕ} (h : n = n') (S : Finset (Fin (Θ.dim n))),
          (S.image (Fin.cast (congrArg Θ.dim h)) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ n') ↔ (S ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ n) := by
        intro Θ n n' h S
        cases h
        have key : ∀ (p : Θ.dim n = Θ.dim n) (x : Finset (Fin (Θ.dim n))),
            x.image (Fin.cast p) = x := by
          intro p x
          ext y
          constructor
          · intro hy
            obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp hy
            rw [← hfa]
            exact ha
          · intro hy
            exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
        rw [key]
      have hpair : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (m : ℕ), m ≠ Θ.depth → ∀ S : Finset (Fin (Θ.dim (m + 1))),
          S ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (m + 1) → ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ m i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ m j) := by
        intro Θ m hm S hS
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hm, Set.mem_setOf_eq] at hS
        exact hS
      have hpairMem : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (m : ℕ), m ≠ Θ.depth → ∀ S : Finset (Fin (Θ.dim (m + 1))),
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ m i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ m j)) →
            S ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (m + 1) := by
        intro Θ m hm S hS
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hm, Set.mem_setOf_eq]
        exact hS
      by_cases hD1 : theta1.depth = 0
      · refine (hcast theta1 hD1 (J.image (Fin.cast hQ1))).mp ?_
        have hjuniv : J.image (Fin.cast (congrArg theta.dim hD1)) = Finset.univ := by
          have h := (hcast theta hD1 J).mpr hJ
          simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] using h
        have hJuniv : J = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro a
          have hmem : Fin.cast (congrArg theta.dim hD1) a ∈
              J.image (Fin.cast (congrArg theta.dim hD1)) := by
            rw [hjuniv]
            exact Finset.mem_univ _
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hmem
          have hba' : b = a := Fin.ext (congrArg (fun (z : Fin (theta.dim 0)) => z.1) hba)
          rw [hba'] at hb
          exact hb
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, Set.mem_setOf_eq]
        rw [hJuniv, himage_univ hQ1, himage_univ (congrArg theta1.dim hD1)]
      · have h1 : 1 ≤ theta1.depth := by omega
        have hD1eq : theta1.depth = (theta1.depth - 1) + 1 := (Nat.sub_add_cancel h1).symm
        have hcT : theta.dim theta1.depth = theta.dim ((theta1.depth - 1) + 1) :=
          congrArg theta.dim hD1eq
        have hcQ : theta1.dim theta1.depth = theta1.dim ((theta1.depth - 1) + 1) :=
          congrArg theta1.dim hD1eq
        have hcondT : (theta1.depth - 1) ≠ theta.depth := by omega
        have hcondO : (theta1.depth - 1) ≠ theta1.depth := by omega
        have hJc : J.image (Fin.cast hcT) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta ((theta1.depth - 1) + 1) :=
          (hcast theta hD1eq J).mpr hJ
        have hJpairT := hpair theta (theta1.depth - 1) hcondT (J.image (Fin.cast hcT)) hJc
        refine (hcast theta1 hD1eq (J.image (Fin.cast hQ1))).mp ?_
        have himgEq : (J.image (Fin.cast hQ1)).image (Fin.cast hcQ)
            = (J.image (Fin.cast hcT)).image (Fin.cast (hSm0 h1)) := by
          rw [Finset.image_image, Finset.image_image]
          congr 1
        rw [himgEq]
        refine hpairMem theta1 (theta1.depth - 1) hcondO _ ?_
        intro i hi j hj hij hneg
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi'
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj'
        have hab : a ≠ b := fun h => hij (by rw [h])
        have hw : ∀ q : Fin (theta.dim (theta1.depth - 1)),
            theta.weight (theta1.depth - 1) (Fin.cast hcT a) q
              = -(theta.weight (theta1.depth - 1) (Fin.cast hcT b) q) := by
          intro q
          rw [hWprev h1 (Fin.cast hcT a) q, hWprev h1 (Fin.cast hcT b) q]
          exact congrFun (congrArg Prod.fst hneg) (Fin.cast (hQ0 h1) q)
        have hb' : theta.bias (theta1.depth - 1) (Fin.cast hcT a)
            = -(theta.bias (theta1.depth - 1) (Fin.cast hcT b)) := by
          rw [hBprev h1 (Fin.cast hcT a), hBprev h1 (Fin.cast hcT b)]
          exact congrArg Prod.snd hneg
        exact hJpairT (Fin.cast hcT a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
          (Fin.cast hcT b) (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
          (fun hcon => hab (Fin.ext (congrArg (fun (z : Fin (theta.dim ((theta1.depth - 1) + 1))) => z.1) hcon)))
          (Prod.ext (funext hw) hb')
    have hA : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta2.weight 0) (I.image (Fin.cast hS1)) Finset.univ ≤
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 0 := hle_csSup theta2 0 _ _ hI₂ huniv0
    have hB : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta1.weight theta1.depth) Finset.univ (J.image (Fin.cast hQ1)) ≤
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta1 theta1.depth := hle_csSup theta1 theta1.depth _ _ huniv1 hJ₁
    have hcore : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta.weight theta1.depth) I J ≤
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta2.weight 0) (I.image (Fin.cast hS1)) Finset.univ *
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta1.weight theta1.depth) Finset.univ (J.image (Fin.cast hQ1)) := by
      by_cases hne : I.Nonempty ∧ J.Nonempty
      · by_cases hN : theta2.dim 0 = 0
        · rw [hsub_pos (theta.weight theta1.depth) I J hne.1 hne.2]
          have hzero : (fun (i : ↥I) (j : ↥J) => theta.weight theta1.depth i.1 j.1) =
              (0 : Matrix ↥I ↥J ℝ) := by
            funext i j
            show theta.weight theta1.depth i.1 j.1 = 0
            rw [hWglue i.1 j.1]
            exact Finset.sum_eq_zero (fun p _ => absurd p.2 (by omega))
          have hz : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (0 : Matrix ↥I ↥J ℝ) = 0 := by
            show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (0 : Matrix ↥I ↥J ℝ))‖ = 0
            simp
          rw [hzero, hz]
          exact mul_nonneg (hsub_nonneg _ _ _) (hsub_nonneg _ _ _)
        · obtain ⟨x, hx⟩ := hne.1
          obtain ⟨y, hy⟩ := hne.2
          have hNpos : 1 ≤ theta2.dim 0 := Nat.pos_of_ne_zero hN
          have hN1 : theta1.dim (theta1.depth + 1) ≠ 0 := by
            rw [← hDim0]; exact hN
          have hunivN : (Finset.univ : Finset (Fin (theta2.dim 0))).Nonempty :=
            ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
          have hunivU :
              (Finset.univ : Finset (Fin (theta1.dim (theta1.depth + 1)))).Nonempty :=
            ⟨⟨0, Nat.pos_of_ne_zero hN1⟩, Finset.mem_univ _⟩
          have hI₂ne : (I.image (Fin.cast hS1)).Nonempty :=
            ⟨Fin.cast hS1 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
          have hJ₁ne : (J.image (Fin.cast hQ1)).Nonempty :=
            ⟨Fin.cast hQ1 y, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
          obtain ⟨eI, -, hIsymm⟩ := hequiv hS1 I
          obtain ⟨eJ1, -, hJ1symm⟩ := hequiv hQ1 J
          let hunivEq : (Fin (theta2.dim 0)) ≃ ↥(Finset.univ : Finset (Fin (theta2.dim 0))) :=
            { toFun := fun p => ⟨p, Finset.mem_univ p⟩
              invFun := fun p => p.1
              left_inv := fun p => rfl
              right_inv := fun p => Subtype.ext rfl }
          let heB : (Fin (theta2.dim 0)) ≃
              ↥(Finset.univ : Finset (Fin (theta1.dim (theta1.depth + 1)))) :=
            { toFun := fun p => ⟨Fin.cast hDim0 p, Finset.mem_univ _⟩
              invFun := fun q => Fin.cast hDim0.symm q.1
              left_inv := fun p => Fin.ext rfl
              right_inv := fun q => Subtype.ext (Fin.ext rfl) }
          let A : Matrix ↥I (Fin (theta2.dim 0)) ℝ :=
            fun (i : ↥I) (p : Fin (theta2.dim 0)) => theta2.weight 0 (Fin.cast hS1 i.1) p
          let B : Matrix (Fin (theta2.dim 0)) ↥J ℝ :=
            fun (p : Fin (theta2.dim 0)) (j : ↥J) =>
              theta1.weight theta1.depth (Fin.cast hDim0 p) (Fin.cast hQ1 j.1)
          have hprod : (fun (i : ↥I) (j : ↥J) => theta.weight theta1.depth i.1 j.1) = A * B := by
            funext i j
            rw [Matrix.mul_apply]
            exact hWglue i.1 j.1
          have hmul : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A * B) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B := by
            have hofLp : ∀ (x y : EuclideanSpace ℝ ↥I), x.ofLp = y.ofLp → x = y := by
              intro x y hxy
              exact congrArg (WithLp.toLp 2) hxy
            have hcomp : Matrix.toEuclideanLin (A * B)
                = (Matrix.toEuclideanLin A).comp (Matrix.toEuclideanLin B) := by
              refine LinearMap.ext (fun v => ?_)
              refine hofLp _ _ ?_
              show ((A * B).toEuclideanLin v).ofLp = (A.toEuclideanLin (B.toEuclideanLin v)).ofLp
              simp only [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec_mulVec]
            have hCLM : LinearMap.toContinuousLinearMap ((A * B).toEuclideanLin)
                = (LinearMap.toContinuousLinearMap (A.toEuclideanLin)).comp
                    (LinearMap.toContinuousLinearMap (B.toEuclideanLin)) := by
              rw [hcomp]
              ext v
              rfl
            have hAB2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A * B)
                = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A * B))‖ := rfl
            have hA2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A
                = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := rfl
            have hB2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B
                = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)‖ := rfl
            rw [hAB2, hA2, hB2, hCLM]
            exact ContinuousLinearMap.opNorm_comp_le _ _
          have hAeq : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A =
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta2.weight 0) (I.image (Fin.cast hS1)) Finset.univ := by
            rw [hsub_pos (theta2.weight 0) (I.image (Fin.cast hS1)) Finset.univ hI₂ne hunivN]
            have hkey := input_cross_statopia_math_node_3274047771_a3b24dd4 (m := ↥I) (n := Fin (theta2.dim 0))
              (m' := ↥(I.image (Fin.cast hS1)))
              (n' := ↥(Finset.univ : Finset (Fin (theta2.dim 0)))) eI hunivEq A
            rw [← hkey]
            congr 1
            funext i p
            show theta2.weight 0 (Fin.cast hS1 (eI.symm i).1) (hunivEq.symm p)
                = theta2.weight 0 i.1 p.1
            rw [hIsymm i]
            have hp : hunivEq.symm p = p.1 := rfl
            rw [hp]
          have hBeq : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B =
              PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta1.weight theta1.depth) Finset.univ (J.image (Fin.cast hQ1)) := by
            rw [hsub_pos (theta1.weight theta1.depth) Finset.univ (J.image (Fin.cast hQ1)) hunivU hJ₁ne]
            have hkey := input_cross_statopia_math_node_3274047771_a3b24dd4 (m := Fin (theta2.dim 0)) (n := ↥J)
              (m' := ↥(Finset.univ : Finset (Fin (theta1.dim (theta1.depth + 1)))))
              (n' := ↥(J.image (Fin.cast hQ1))) heB eJ1 B
            rw [← hkey]
            congr 1
            funext i j
            show theta1.weight theta1.depth (Fin.cast hDim0 (heB.symm i)) (Fin.cast hQ1 (eJ1.symm j).1)
                = theta1.weight theta1.depth i.1 j.1
            rw [hJ1symm j]
            have hp : Fin.cast hDim0 (heB.symm i) = i.1 := rfl
            rw [hp]
          rw [hsub_pos (theta.weight theta1.depth) I J hne.1 hne.2, hprod]
          refine le_trans hmul ?_
          rw [hAeq, hBeq]
      · rw [hsub_neg (theta.weight theta1.depth) I J hne]
        exact mul_nonneg (hsub_nonneg _ _ _) (hsub_nonneg _ _ _)
    calc PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta.weight theta1.depth) I J
        ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta2.weight 0) (I.image (Fin.cast hS1)) Finset.univ *
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta1.weight theta1.depth) Finset.univ (J.image (Fin.cast hQ1)) := hcore
      _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta1 theta1.depth :=
          mul_le_mul hA hB (hsub_nonneg _ _ _) (hSnnp_nonneg theta2 0)
      _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta1 theta1.depth * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 0 := mul_comm _ _
  · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
    refine Real.sSup_le ?_ (hSnnp_nonneg theta2 1)
    rintro c ⟨I, J, hI, hJ, rfl⟩
    have hsub_pos : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (S : Finset (Fin p))
        (T : Finset (Fin q)), S.Nonempty → T.Nonempty →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W S T = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥S) (j : ↥T) => W i.1 j.1) := by
      intro p q W S T h1 h2
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      rw [if_pos ⟨h1, h2⟩]
    have hsub_neg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (S : Finset (Fin p))
        (T : Finset (Fin q)), ¬ (S.Nonempty ∧ T.Nonempty) → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W S T = 0 := by
      intro p q W S T h
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      rw [if_neg h]
    have hneD : ¬ (theta1.depth = theta.depth) := by omega
    have hne0 : ¬ (0 = theta2.depth) := by omega
    have hJpair : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair theta theta1.depth i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair theta theta1.depth j) := by
      simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hneD, Set.mem_setOf_eq] using hJ
    have hJ₂ : J.image (Fin.cast hS1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 1 := by
      show J.image (Fin.cast hS1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 (0 + 1)
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hne0, Set.mem_setOf_eq]
      intro i hi j hj hij hneg
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
      have hi'j' : i' ≠ j' := fun h => hij (by rw [h])
      have h1p : ∀ p, theta2.weight 0 (Fin.cast hS1 i') p = -theta2.weight 0 (Fin.cast hS1 j') p :=
        fun p => congrFun (congrArg Prod.fst hneg) p
      have h2 : theta2.bias 0 (Fin.cast hS1 i') = -theta2.bias 0 (Fin.cast hS1 j') :=
        congrArg Prod.snd hneg
      refine hJpair i' hi' j' hj' hi'j' (Prod.ext ?_ ?_)
      · funext q
        show theta.weight theta1.depth i' q = -theta.weight theta1.depth j' q
        rw [hWglue i' q, hWglue j' q]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun p _ => by rw [h1p p, neg_mul])
      · show theta.bias theta1.depth i' = -theta.bias theta1.depth j'
        rw [hBglue i', hBglue j']
        have hS : (∑ p : Fin (theta2.dim 0),
              theta2.weight 0 (Fin.cast hS1 i') p * theta1.bias theta1.depth (Fin.cast hDim0 p))
            = -∑ p : Fin (theta2.dim 0),
              theta2.weight 0 (Fin.cast hS1 j') p * theta1.bias theta1.depth (Fin.cast hDim0 p) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun p _ => by rw [h1p p, neg_mul])
        rw [hS, h2, neg_add]
    have hI₂ : I.image (Fin.cast hSm1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 2 := by
      show I.image (Fin.cast hSm1) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet theta2 (1 + 1)
      by_cases hD2one : theta2.depth = 1
      · have hcond : theta1.depth + 1 = theta.depth := by omega
        have hIuniv : I = Finset.univ := by
          simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_pos hcond, Set.mem_setOf_eq] using hI
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_pos (by omega : (1:ℕ) = theta2.depth), Set.mem_setOf_eq]
        rw [hIuniv]
        apply Finset.eq_univ_of_forall
        intro x
        exact Finset.mem_image.mpr ⟨Fin.cast hSm1.symm x, Finset.mem_univ _, rfl⟩
      · have hcond : ¬ (theta1.depth + 1 = theta.depth) := by omega
        have hIpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair theta (theta1.depth + 1) i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair theta (theta1.depth + 1) j) := by
          simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg hcond, Set.mem_setOf_eq] using hI
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, if_neg (by omega : ¬ ((1:ℕ) = theta2.depth)), Set.mem_setOf_eq]
        intro i hi j hj hij hneg
        obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
        have hi'j' : i' ≠ j' := fun h => hij (by rw [h])
        have h1p : ∀ q, theta2.weight 1 (Fin.cast hSm1 i') q = -theta2.weight 1 (Fin.cast hSm1 j') q :=
          fun q => congrFun (congrArg Prod.fst hneg) q
        have h2 : theta2.bias 1 (Fin.cast hSm1 i') = -theta2.bias 1 (Fin.cast hSm1 j') :=
          congrArg Prod.snd hneg
        refine hIpair i' hi' j' hj' hi'j' (Prod.ext ?_ ?_)
        · funext q
          show theta.weight (theta1.depth + 1) i' q = -theta.weight (theta1.depth + 1) j' q
          rw [hWnext i' q, hWnext j' q]
          exact h1p (Fin.cast hS1 q)
        · show theta.bias (theta1.depth + 1) i' = -theta.bias (theta1.depth + 1) j'
          rw [hBnext i', hBnext j']
          exact h2
    have hequiv : ∀ {p q : ℕ} (h : p = q) (S : Finset (Fin p)),
        ∃ (e : ↥S ≃ ↥(S.image (Fin.cast h))),
          (∀ i, (e i).1 = Fin.cast h i.1) ∧ (∀ j, Fin.cast h (e.symm j).1 = j.1) := by
      intro p q h S
      let e : ↥S ≃ ↥(S.image (Fin.cast h)) :=
        { toFun := fun i => ⟨Fin.cast h i.1, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩
          invFun := fun j => ⟨Fin.cast h.symm j.1, by
            obtain ⟨a, ha, hja⟩ := Finset.mem_image.mp j.2
            have hcast : Fin.cast h.symm j.1 = a := by rw [← hja]; rfl
            rwa [hcast]⟩
          left_inv := fun i => Subtype.ext rfl
          right_inv := fun j => Subtype.ext rfl }
      refine ⟨e, ?_, ?_⟩
      · intro i; rfl
      · intro j
        exact congrArg Subtype.val (Equiv.apply_symm_apply e j)
    obtain ⟨eI, hIcast, hIsymm⟩ := hequiv hSm1 I
    obtain ⟨eJ, hJcast, hJsymm⟩ := hequiv hS1 J
    by_cases hne : I.Nonempty ∧ J.Nonempty
    · obtain ⟨x, hx⟩ := hne.1
      obtain ⟨y, hy⟩ := hne.2
      have hne₂ : (I.image (Fin.cast hSm1)).Nonempty ∧ (J.image (Fin.cast hS1)).Nonempty :=
        ⟨⟨Fin.cast hSm1 x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩,
         ⟨Fin.cast hS1 y, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩⟩
      have e1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta.weight (theta1.depth + 1)) I J
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j : ↥J) => theta.weight (theta1.depth + 1) i.1 j.1) :=
        hsub_pos _ _ _ hne.1 hne.2
      have e2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta2.weight 1) (I.image (Fin.cast hSm1)) (J.image (Fin.cast hS1))
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥(I.image (Fin.cast hSm1)))
              (j : ↥(J.image (Fin.cast hS1))) => theta2.weight 1 i.1 j.1) :=
        hsub_pos _ _ _ hne₂.1 hne₂.2
      have hstep : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j : ↥J) => theta.weight (theta1.depth + 1) i.1 j.1)
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥(I.image (Fin.cast hSm1)))
              (j : ↥(J.image (Fin.cast hS1))) => theta2.weight 1 i.1 j.1) := by
        have hA : (fun (i : ↥I) (j : ↥J) => theta.weight (theta1.depth + 1) i.1 j.1)
            = (fun (i : ↥I) (j : ↥J) => theta2.weight 1 (Fin.cast hSm1 i.1) (Fin.cast hS1 j.1)) := by
          funext i j; exact hWnext i.1 j.1
        rw [hA]
        have hkey := input_cross_statopia_math_node_3274047771_a3b24dd4 (m := ↥I) (n := ↥J)
          (m' := ↥(I.image (Fin.cast hSm1))) (n' := ↥(J.image (Fin.cast hS1))) eI eJ
          (fun (i : ↥I) (j : ↥J) => theta2.weight 1 (Fin.cast hSm1 i.1) (Fin.cast hS1 j.1))
        rw [← hkey]
        congr 1
        funext i j
        show theta2.weight 1 (Fin.cast hSm1 (eI.symm i).1) (Fin.cast hS1 (eJ.symm j).1)
            = theta2.weight 1 i.1 j.1
        rw [hIsymm i, hJsymm j]
      calc PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta.weight (theta1.depth + 1)) I J
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j : ↥J) => theta.weight (theta1.depth + 1) i.1 j.1) := e1
        _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥(I.image (Fin.cast hSm1)))
              (j : ↥(J.image (Fin.cast hS1))) => theta2.weight 1 i.1 j.1) := hstep
        _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (theta2.weight 1) (I.image (Fin.cast hSm1)) (J.image (Fin.cast hS1)) := e2.symm
        _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor theta2 1 := hle_csSup theta2 1 _ _ hI₂ hJ₂
    · rw [hsub_neg (theta.weight (theta1.depth + 1)) I J hne]
      exact hSnnp_nonneg theta2 1
  /- @proof-region region.target-node.session.f39d11b84a90f07a end -/

end
end Statlib.Imported

