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
theorem input_cross_statopia_math_node_4017677425_b5a12e6c : ∀ (thetaA thetaB : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n n' : ℕ)
    (hnA : n ≤ thetaA.depth) (hnB : n' ≤ thetaB.depth)
    (hdepth : n = thetaA.depth ↔ n' = thetaB.depth)
    (hzero : n = 0 ↔ n' = 0)
    (hS : thetaA.dim (n + 1) = thetaB.dim (n' + 1))
    (hQ : thetaA.dim n = thetaB.dim n')
    (hQp : 1 ≤ n → thetaA.dim (n - 1) = thetaB.dim (n' - 1))
    (hW : ∀ (i : Fin (thetaA.dim (n + 1))) (q : Fin (thetaA.dim n)),
      thetaA.weight n i q = thetaB.weight n' (Fin.cast hS i) (Fin.cast hQ q))
    (hb : ∀ i : Fin (thetaA.dim (n + 1)),
      thetaA.bias n i = thetaB.bias n' (Fin.cast hS i))
    (hWp : ∀ (hn : 1 ≤ n) (i : Fin (thetaA.dim n)) (q : Fin (thetaA.dim (n - 1))),
      thetaA.weight (n - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) q =
        thetaB.weight (n' - 1)
          (Fin.cast (by
            have hn' : 1 ≤ n' := by
              have hne : n' ≠ 0 := fun h => by
                have h0 : n = 0 := hzero.mpr h
                omega
              omega
            rw [Nat.sub_add_cancel hn']) (Fin.cast hQ i))
          (Fin.cast (hQp hn) q))
    (hbp : ∀ (hn : 1 ≤ n) (i : Fin (thetaA.dim n)),
      thetaA.bias (n - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) =
        thetaB.bias (n' - 1)
          (Fin.cast (by
            have hn' : 1 ≤ n' := by
              have hne : n' ≠ 0 := fun h => by
                have h0 : n = 0 := hzero.mpr h
                omega
              omega
            rw [Nat.sub_add_cancel hn']) (Fin.cast hQ i))), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor thetaA n = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor thetaB n' := by
  /- @proof-region region.target-node.session.1f39f5e71267aac6 begin -/
  intro thetaA thetaB n n' hnA hnB hdepth hzero hS hQ hQp hW hb hWp hbp
  let eS : Fin (thetaA.dim (n + 1)) ≃ Fin (thetaB.dim (n' + 1)) :=
    { toFun := Fin.cast hS
      invFun := Fin.cast hS.symm
      left_inv := fun i => Fin.ext rfl
      right_inv := fun i => Fin.ext rfl }
  let eQ : Fin (thetaA.dim n) ≃ Fin (thetaB.dim n') :=
    { toFun := Fin.cast hQ
      invFun := Fin.cast hQ.symm
      left_inv := fun i => Fin.ext rfl
      right_inv := fun i => Fin.ext rfl }
  have hunivS : ∀ I : Finset (Fin (thetaA.dim (n + 1))),
      I = Finset.univ ↔ I.map eS.toEmbedding = Finset.univ := by
    intro I
    constructor
    · intro h
      rw [h, Finset.map_univ_equiv]
    · intro h
      have h2 : Finset.map eS.toEmbedding I
          = Finset.map eS.toEmbedding (Finset.univ : Finset (Fin (thetaA.dim (n + 1)))) := by
        rw [h, Finset.map_univ_equiv]
      exact Finset.map_injective eS.toEmbedding h2
  have hunivQ : ∀ J : Finset (Fin (thetaA.dim n)),
      J = Finset.univ ↔ J.map eQ.toEmbedding = Finset.univ := by
    intro J
    constructor
    · intro h
      rw [h, Finset.map_univ_equiv]
    · intro h
      have h2 : Finset.map eQ.toEmbedding J
          = Finset.map eQ.toEmbedding (Finset.univ : Finset (Fin (thetaA.dim n))) := by
        rw [h, Finset.map_univ_equiv]
      exact Finset.map_injective eQ.toEmbedding h2
  have trW : ∀ (i : Fin (thetaA.dim (n + 1))) (q : Fin (thetaB.dim n')),
      thetaB.weight n' (eS i) q = thetaA.weight n i (eQ.symm q) := by
    intro i q
    rw [hW i (eQ.symm q)]
    rw [show Fin.cast hS i = eS i from rfl,
      show Fin.cast hQ (eQ.symm q) = q from by apply Fin.ext; rfl]
  have hred : ∀ i j : Fin (thetaA.dim (n + 1)),
      (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaB n' (eS i) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaB n' (eS j)))
        ↔ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaA n i = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaA n j)) := by
    intro i j
    constructor
    · intro hcon
      have w : ∀ q : Fin (thetaA.dim n), thetaA.weight n i q = -(thetaA.weight n j q) := by
        intro q
        have hq : thetaB.weight n' (eS i) (eQ q) = -(thetaB.weight n' (eS j) (eQ q)) :=
          congrFun (congrArg Prod.fst hcon) (eQ q)
        rw [trW i (eQ q), trW j (eQ q)] at hq
        simpa using hq
      have b : thetaA.bias n i = -(thetaA.bias n j) := by
        have h1 : thetaB.bias n' (eS i) = thetaA.bias n i := (hb i).symm
        have h2 : thetaB.bias n' (eS j) = thetaA.bias n j := (hb j).symm
        rw [← h1, ← h2]
        exact congrArg Prod.snd hcon
      exact Prod.ext (funext w) b
    · intro hcon
      have w : ∀ q : Fin (thetaB.dim n'),
          thetaB.weight n' (eS i) q = -(thetaB.weight n' (eS j) q) := by
        intro q
        rw [trW i q, trW j q]
        exact congrFun (congrArg Prod.fst hcon) (eQ.symm q)
      have b : thetaB.bias n' (eS i) = -(thetaB.bias n' (eS j)) := by
        have h1 : thetaB.bias n' (eS i) = thetaA.bias n i := (hb i).symm
        have h2 : thetaB.bias n' (eS j) = thetaA.bias n j := (hb j).symm
        rw [h1, h2]
        exact congrArg Prod.snd hcon
      exact Prod.ext (funext w) b
  have hrow : ∀ I : Finset (Fin (thetaA.dim (n + 1))),
      I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaA (n + 1) ↔ I.map eS.toEmbedding ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaB (n' + 1) := by
    intro I
    by_cases hnd : n = thetaA.depth
    · have hnd' : n' = thetaB.depth := hdepth.mp hnd
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
      rw [if_pos hnd, if_pos hnd']
      exact hunivS I
    · have hnd' : ¬ (n' = thetaB.depth) := fun h => hnd (hdepth.mpr h)
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
      rw [if_neg hnd, if_neg hnd']
      constructor
      · intro h i hi j hj hij
        obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_map.mp hi
        obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hj
        exact fun hcon => h i₀ hi₀ j₀ hj₀ (fun he => hij (by rw [he])) ((hred i₀ j₀).mp hcon)
      · intro h i hi j hj hij
        intro hcon
        exact h (eS.toEmbedding i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
          (eS.toEmbedding j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
          (fun he => hij (eS.injective he)) ((hred i j).mpr hcon)
  have hcol : ∀ J : Finset (Fin (thetaA.dim n)),
      J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaA n ↔ J.map eQ.toEmbedding ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaB n' := by
    intro J
    rcases n with _ | k
    · rcases n' with _ | k'
      · simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
        exact hunivQ J
      · have h0 : k' + 1 = 0 := hzero.mp rfl
        omega
    · rcases n' with _ | k'
      · have h0 : k + 1 = 0 := hzero.mpr rfl
        omega
      · have hkA : k ≠ thetaA.depth := by omega
        have hkB : k' ≠ thetaB.depth := by omega
        have hk1 : 1 ≤ k + 1 := by omega
        have hW2 : ∀ (i : Fin (thetaA.dim (k + 1))) (q : Fin (thetaB.dim k')),
            thetaB.weight k' (eQ i) q = thetaA.weight k i (Fin.cast (hQp hk1).symm q) := by
          intro i q
          have h := hWp hk1 i (Fin.cast (hQp hk1).symm q)
          convert h.symm <;> first | exact Fin.ext rfl | rfl
        have hb2 : ∀ i : Fin (thetaA.dim (k + 1)), thetaB.bias k' (eQ i) = thetaA.bias k i := by
          intro i
          have h := hbp hk1 i
          convert h.symm <;> first | exact Fin.ext rfl | rfl
        have hred2 : ∀ i j : Fin (thetaA.dim (k + 1)),
            (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaB k' (eQ i) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaB k' (eQ j)))
              ↔ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaA k i = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair thetaA k j)) := by
          intro i j
          constructor
          · intro hcon
            have h1 : ∀ q : Fin (thetaA.dim k), thetaA.weight k i q = -(thetaA.weight k j q) := by
              intro q
              have hq : thetaB.weight k' (eQ i) (Fin.cast (hQp hk1) q)
                  = -(thetaB.weight k' (eQ j) (Fin.cast (hQp hk1) q)) :=
                congrFun (congrArg Prod.fst hcon) (Fin.cast (hQp hk1) q)
              rw [hW2 i (Fin.cast (hQp hk1) q), hW2 j (Fin.cast (hQp hk1) q)] at hq
              rwa [show Fin.cast (hQp hk1).symm (Fin.cast (hQp hk1) q) = q from Fin.ext rfl] at hq
            have h2 : thetaA.bias k i = -(thetaA.bias k j) := by
              have hq : thetaB.bias k' (eQ i) = -(thetaB.bias k' (eQ j)) := congrArg Prod.snd hcon
              rw [hb2 i, hb2 j] at hq
              exact hq
            exact Prod.ext (funext h1) h2
          · intro hcon
            have h1 : ∀ q : Fin (thetaB.dim k'),
                thetaB.weight k' (eQ i) q = -(thetaB.weight k' (eQ j) q) := by
              intro q
              rw [hW2 i q, hW2 j q]
              exact congrFun (congrArg Prod.fst hcon) (Fin.cast (hQp hk1).symm q)
            have h2 : thetaB.bias k' (eQ i) = -(thetaB.bias k' (eQ j)) := by
              rw [hb2 i, hb2 j]
              exact congrArg Prod.snd hcon
            exact Prod.ext (funext h1) h2
        simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet]
        rw [if_neg hkA, if_neg hkB]
        constructor
        · intro h i hi j hj hij
          obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_map.mp hi
          obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hj
          exact fun hcon => h i₀ hi₀ j₀ hj₀ (fun he => hij (by rw [he])) ((hred2 i₀ j₀).mp hcon)
        · intro h i hi j hj hij
          intro hcon
          exact h (eQ.toEmbedding i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
            (eQ.toEmbedding j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
            (fun he => hij (eQ.injective he)) ((hred2 i j).mpr hcon)
  have hval : ∀ (I : Finset (Fin (thetaA.dim (n + 1)))) (J : Finset (Fin (thetaA.dim n))),
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (thetaA.weight n) I J
        = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (thetaB.weight n') (I.map eS.toEmbedding) (J.map eQ.toEmbedding) := by
    intro I J
    have hneS : I.Nonempty ↔ (I.map eS.toEmbedding).Nonempty := by
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨eS.toEmbedding a, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
      · rintro ⟨b, hb⟩
        obtain ⟨a, ha, -⟩ := Finset.mem_map.mp hb
        exact ⟨a, ha⟩
    have hneQ : J.Nonempty ↔ (J.map eQ.toEmbedding).Nonempty := by
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨eQ.toEmbedding a, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
      · rintro ⟨b, hb⟩
        obtain ⟨a, ha, -⟩ := Finset.mem_map.mp hb
        exact ⟨a, ha⟩
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    by_cases h : I.Nonempty ∧ J.Nonempty
    · have h' : (I.map eS.toEmbedding).Nonempty ∧ (J.map eQ.toEmbedding).Nonempty :=
        ⟨hneS.mp h.1, hneQ.mp h.2⟩
      rw [if_pos h, if_pos h']
      let eI : ↥I ≃ ↥(I.map eS.toEmbedding) :=
        { toFun := fun x => ⟨eS x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨eS.symm y.1, by
            obtain ⟨a, ha, he⟩ := Finset.mem_map.mp y.2
            have h2 : eS.symm y.1 = a :=
              ((congrArg eS.symm he).symm).trans (Equiv.symm_apply_apply eS a)
            rw [h2]
            exact ha⟩
          left_inv := fun x => by
            apply Subtype.ext
            exact eS.symm_apply_apply x.1
          right_inv := fun y => by
            apply Subtype.ext
            exact eS.apply_symm_apply y.1 }
      let eJ : ↥J ≃ ↥(J.map eQ.toEmbedding) :=
        { toFun := fun x => ⟨eQ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨eQ.symm y.1, by
            obtain ⟨a, ha, he⟩ := Finset.mem_map.mp y.2
            have h2 : eQ.symm y.1 = a :=
              ((congrArg eQ.symm he).symm).trans (Equiv.symm_apply_apply eQ a)
            rw [h2]
            exact ha⟩
          left_inv := fun x => by
            apply Subtype.ext
            exact eQ.symm_apply_apply x.1
          right_inv := fun y => by
            apply Subtype.ext
            exact eQ.apply_symm_apply y.1 }
      have heI : ∀ y : ↥(I.map eS.toEmbedding), eS (eI.symm y).1 = y.1 :=
        fun y => eS.apply_symm_apply y.1
      have heJ : ∀ y : ↥(J.map eQ.toEmbedding), eQ (eJ.symm y).1 = y.1 :=
        fun y => eQ.apply_symm_apply y.1
      have hkey := input_cross_statopia_math_node_3274047771_a3b24dd4 ↥I ↥J ↥(I.map eS.toEmbedding)
        ↥(J.map eQ.toEmbedding) eI eJ (fun (i : ↥I) (j : ↥J) => thetaB.weight n' (eS i.1) (eQ j.1))
      have h2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j : ↥J) => thetaB.weight n' (eS i.1) (eQ j.1))
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j : ↥J) => thetaA.weight n i.1 j.1) := by
        apply congrArg PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
        funext i j
        exact (hW i.1 j.1).symm
      have h1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥(I.map eS.toEmbedding))
            (j : ↥(J.map eQ.toEmbedding)) => thetaB.weight n' i.1 j.1)
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥I) (j : ↥J) => thetaB.weight n' (eS i.1) (eQ j.1)) := by
        rw [← hkey]
        apply congrArg PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
        funext i j
        show thetaB.weight n' i.1 j.1
          = thetaB.weight n' (eS (eI.symm i).1) (eQ (eJ.symm j).1)
        rw [heI i, heJ j]
      exact h2.symm.trans h1.symm
    · have h' : ¬ ((I.map eS.toEmbedding).Nonempty ∧ (J.map eQ.toEmbedding).Nonempty) := by
        rintro ⟨h1, h2⟩
        exact h ⟨hneS.mpr h1, hneQ.mpr h2⟩
      rw [if_neg h, if_neg h']
  have hinvS : ∀ I : Finset (Fin (thetaB.dim (n' + 1))),
      (I.map eS.symm.toEmbedding).map eS.toEmbedding = I := by
    intro I
    ext x
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
      rw [← hyx, ← hzy]
      rw [show eS.toEmbedding (eS.symm.toEmbedding z) = z from Equiv.apply_symm_apply eS z]
      exact hz
    · intro hx
      exact ⟨eS.symm x, ⟨x, hx, rfl⟩, eS.apply_symm_apply x⟩
  have hinvQ : ∀ J : Finset (Fin (thetaB.dim n')),
      (J.map eQ.symm.toEmbedding).map eQ.toEmbedding = J := by
    intro J
    ext x
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
      rw [← hyx, ← hzy]
      rw [show eQ.toEmbedding (eQ.symm.toEmbedding z) = z from Equiv.apply_symm_apply eQ z]
      exact hz
    · intro hx
      exact ⟨eQ.symm x, ⟨x, hx, rfl⟩, eQ.apply_symm_apply x⟩
  have hsets : {c : ℝ | ∃ (I : Finset (Fin (thetaA.dim (n + 1))))
        (J : Finset (Fin (thetaA.dim n))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaA (n + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaA n ∧
          c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (thetaA.weight n) I J}
      = {c : ℝ | ∃ (I : Finset (Fin (thetaB.dim (n' + 1))))
        (J : Finset (Fin (thetaB.dim n'))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaB (n' + 1) ∧ J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaB n' ∧
          c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (thetaB.weight n') I J} := by
    ext c
    constructor
    · rintro ⟨I, J, hI, hJ, rfl⟩
      exact ⟨I.map eS.toEmbedding, J.map eQ.toEmbedding, (hrow I).mp hI, (hcol J).mp hJ, hval I J⟩
    · rintro ⟨I, J, hI, hJ, rfl⟩
      refine ⟨I.map eS.symm.toEmbedding, J.map eQ.symm.toEmbedding, ?_, ?_, ?_⟩
      · have h1 : (I.map eS.symm.toEmbedding).map eS.toEmbedding ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaB (n' + 1) := by
          rw [hinvS]
          exact hI
        exact (hrow _).mpr h1
      · have h1 : (J.map eQ.symm.toEmbedding).map eQ.toEmbedding ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet thetaB n' := by
          rw [hinvQ]
          exact hJ
        exact (hcol _).mpr h1
      · rw [hval, hinvS, hinvQ]
  unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
  exact congrArg sSup hsets
  /- @proof-region region.target-node.session.1f39f5e71267aac6 end -/

end
end Statlib.Imported

