import Lean
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Vocabulary
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Base
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ProvedNodes.Node_1016726454_c2fb8a79_3fc28207
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ProvedNodes.Node_3234120586_3ad7925a_704c717f

namespace PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet
open ReLUNet

open scoped BigOperators
namespace Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
namespace Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet

set_option autoImplicit false in
theorem statopia_math_node_4266814103_b93e81a1 : ∀ (B c : ℕ) (hc : 1 ≤ c) (N : Net B)
    (hN0 : N.dims 0 = 2) (hN1 : N.dims (B + 1) = 1),
    ∃ M : Net B,
      M.dims 0 = 2 * c ∧
      M.dims (B + 1) = c ∧
      (∀ t : ℕ, t ≤ B + 1 → M.dims t = c * N.dims t) ∧
      (∀ t : Fin (B + 1), ssnpAt M t ≤ ssnpAt N t) ∧
      rho M ≤ rho N ∧
      (∀ (hM0 : M.dims 0 = 2 * c) (hM1 : M.dims (B + 1) = c)
        (x : Fin (2 * c) → ℝ) (j : Fin c),
        evalAux M (B + 1) le_rfl (hM0.symm ▸ x) ⟨j.val, by omega⟩ =
          evalScalar N hN1 (hN0.symm ▸ (fun i : Fin 2 => x ⟨2 * j.val + i.val, by omega⟩))) := by
  /- @proof-region region.target-node.session.58dd84040a2a174e begin -/
  intro B c hc N hN0 hN1
  classical
  let M : Net B :=
    { dims := fun t => c * N.dims t
      W := fun t i j =>
        if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
          N.W t (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
        else 0
      b := fun t i => N.b t (finProdFinEquiv.symm i).2 }
  have hM0 : M.dims 0 = 2 * c := by
    show c * N.dims 0 = 2 * c
    rw [hN0]
    exact Nat.mul_comm c 2
  have hM1 : M.dims (B + 1) = c := by
    show c * N.dims (B + 1) = c
    rw [hN1, Nat.mul_one]
  have hMW : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ B) (x : Fin (N.dims (ℓ + 1))) (k : Fin (c * N.dims ℓ))
      (p : Fin c),
      M.W ⟨ℓ, by omega⟩ (finProdFinEquiv (p, x)) k =
        (if p = ((finProdFinEquiv (m := c) (n := N.dims ℓ)).symm k).1 then
          N.W ⟨ℓ, by omega⟩ x ((finProdFinEquiv (m := c) (n := N.dims ℓ)).symm k).2 else 0) := by
    intro ℓ hℓ x k p
    show (if ((finProdFinEquiv (m := c) (n := N.dims (ℓ + 1))).symm
          (finProdFinEquiv (p, x))).1 =
        ((finProdFinEquiv (m := c) (n := N.dims ℓ)).symm k).1 then
      N.W ⟨ℓ, by omega⟩ ((finProdFinEquiv (m := c) (n := N.dims (ℓ + 1))).symm
          (finProdFinEquiv (p, x))).2
        ((finProdFinEquiv (m := c) (n := N.dims ℓ)).symm k).2 else 0) =
      (if p = ((finProdFinEquiv (m := c) (n := N.dims ℓ)).symm k).1 then
        N.W ⟨ℓ, by omega⟩ x ((finProdFinEquiv (m := c) (n := N.dims ℓ)).symm k).2 else 0)
    rw [Equiv.symm_apply_apply]
  have hMb : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ B) (x : Fin (N.dims (ℓ + 1))) (p : Fin c),
      M.b ⟨ℓ, by omega⟩ (finProdFinEquiv (p, x)) = N.b ⟨ℓ, by omega⟩ x := by
    intro ℓ hℓ x p
    show N.b ⟨ℓ, by omega⟩ ((finProdFinEquiv (m := c) (n := N.dims (ℓ + 1))).symm
      (finProdFinEquiv (p, x))).2 = N.b ⟨ℓ, by omega⟩ x
    rw [Equiv.symm_apply_apply]
  have hfpe_inj : ∀ {d : ℕ} (p : Fin c) {i j : Fin d},
      finProdFinEquiv (p, i) = finProdFinEquiv (p, j) → i = j := by
    intro d p i j h
    have h2 := congrArg (fun z => (finProdFinEquiv (m := c) (n := d)).symm z) h
    have h3 : (p, i) = (p, j) := by simpa using h2
    exact congrArg Prod.snd h3
  have htransfer : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ B) (p : Fin c) (i j : Fin (N.dims (ℓ + 1))),
      (((fun k => N.W ⟨ℓ, by omega⟩ i k) : Fin (N.dims ℓ) → ℝ), N.b ⟨ℓ, by omega⟩ i) =
        -(((fun k => N.W ⟨ℓ, by omega⟩ j k) : Fin (N.dims ℓ) → ℝ), N.b ⟨ℓ, by omega⟩ j) →
      (((fun k => M.W ⟨ℓ, by omega⟩ (finProdFinEquiv (p, i)) k) : Fin (M.dims ℓ) → ℝ),
          M.b ⟨ℓ, by omega⟩ (finProdFinEquiv (p, i))) =
        -(((fun k => M.W ⟨ℓ, by omega⟩ (finProdFinEquiv (p, j)) k) : Fin (M.dims ℓ) → ℝ),
          M.b ⟨ℓ, by omega⟩ (finProdFinEquiv (p, j))) := by
    intro ℓ hℓ p i j hcon
    have hf : ∀ k : Fin (N.dims ℓ), N.W ⟨ℓ, by omega⟩ i k = - N.W ⟨ℓ, by omega⟩ j k := by
      intro k
      simpa using congrFun (congrArg Prod.fst hcon) k
    have hb : N.b ⟨ℓ, by omega⟩ i = - N.b ⟨ℓ, by omega⟩ j := by
      simpa using congrArg Prod.snd hcon
    refine Prod.ext ?_ ?_
    · funext k
      show M.W ⟨ℓ, by omega⟩ (finProdFinEquiv (p, i)) k
        = - M.W ⟨ℓ, by omega⟩ (finProdFinEquiv (p, j)) k
      rw [hMW ℓ hℓ i k p, hMW ℓ hℓ j k p]
      by_cases hk : p = ((finProdFinEquiv (m := c) (n := N.dims ℓ)).symm k).1
      · rw [if_pos hk, if_pos hk]
        exact hf _
      · rw [if_neg hk, if_neg hk]
        simp
    · show M.b ⟨ℓ, by omega⟩ (finProdFinEquiv (p, i))
        = - M.b ⟨ℓ, by omega⟩ (finProdFinEquiv (p, j))
      rw [hMb ℓ hℓ i p, hMb ℓ hℓ j p]
      exact hb
  have hssnp : ∀ t : Fin (B + 1), ssnpAt M t ≤ ssnpAt N t := by
    intro t
    have hrows_ne : ∀ (n : ℕ) (hn : n ≤ B),
        ∃ I : Finset (Fin (M.dims (n + 1))), I ∈ Irows M n hn := by
      intro n hn
      by_cases h : n = B
      · exact ⟨Finset.univ, by simp [Irows, h]⟩
      · exact ⟨∅, by simp [Irows, h, admissible]⟩
    have hcols_ne : ∀ (n : ℕ) (hn : n ≤ B),
        ∃ J : Finset (Fin (M.dims n)), J ∈ Icols M n hn := by
      intro n hn
      cases n with
      | zero => exact ⟨Finset.univ, by simp [Icols]⟩
      | succ m => exact ⟨∅, by simp [Icols, admissible]⟩
    have hNnonneg : 0 ≤ ssnpAt N t := by
      refine Real.sSup_nonneg ?_
      rintro y ⟨I, _, J, _, rfl⟩
      exact norm_nonneg _
    have hbdd : BddAbove {y : ℝ |
        ∃ (I : Finset (Fin (N.dims (t.1 + 1)))) (_ : I ∈ Irows N t.1 (by omega))
          (J : Finset (Fin (N.dims t.1))) (_ : J ∈ Icols N t.1 (by omega)),
          y = matOpNorm ((N.W t).submatrix (fun i : {i // i ∈ I} => i.1)
            (fun j : {j // j ∈ J} => j.1))} := by
      have hfin : (Set.range (fun q : Finset (Fin (N.dims (t.1 + 1))) ×
          Finset (Fin (N.dims t.1)) =>
            matOpNorm ((N.W t).submatrix (fun i : {i // i ∈ q.1} => i.1)
              (fun j : {j // j ∈ q.2} => j.1)))).Finite :=
        Set.finite_range _
      refine Set.Finite.bddAbove (hfin.subset ?_)
      rintro y ⟨I, -, J, -, rfl⟩
      exact ⟨(I, J), rfl⟩
    refine csSup_le ?_ ?_
    · obtain ⟨I0, hI0⟩ := hrows_ne t.1 (by omega)
      obtain ⟨J0, hJ0⟩ := hcols_ne t.1 (by omega)
      exact ⟨_, I0, hI0, J0, hJ0, rfl⟩
    · rintro y ⟨I, hI, J, hJ, rfl⟩
      let Ip : Fin c → Finset (Fin (N.dims (t.1 + 1))) :=
        fun p => Finset.univ.filter (fun k => finProdFinEquiv (p, k) ∈ I)
      let Jp : Fin c → Finset (Fin (N.dims t.1)) :=
        fun p => Finset.univ.filter (fun k => finProdFinEquiv (p, k) ∈ J)
      have hIp : ∀ p, Ip p = Finset.univ.filter (fun k => finProdFinEquiv (p, k) ∈ I) :=
        fun p => rfl
      have hJp : ∀ p, Jp p = Finset.univ.filter (fun k => finProdFinEquiv (p, k) ∈ J) :=
        fun p => rfl
      have hrowmem : ∀ p, Ip p ∈ Irows N t.1 (by omega) := by
        intro p
        by_cases hB : t.1 = B
        · have hI' : I = Finset.univ := by simpa [Irows, hB] using hI
          have hIu : (Finset.univ.filter (fun k : Fin (N.dims (t.1 + 1)) =>
              finProdFinEquiv (p, k) ∈ I)) = Finset.univ := by
            ext k
            simp [hI']
          rw [hIp p, hIu]
          simp [Irows, hB]
        · have hI' : I ∈ admissible (M.W t) (M.b t) := by simpa [Irows, hB] using hI
          have key : Ip p ∈ admissible (N.W t) (N.b t) := by
            intro i hi j hj hij hcon
            have hiI : finProdFinEquiv (p, i) ∈ I := by
              have h2 : i ∈ Finset.univ.filter (fun k : Fin (N.dims (t.1 + 1)) =>
                  finProdFinEquiv (p, k) ∈ I) := hi
              simpa [Finset.mem_filter_univ] using h2
            have hjI : finProdFinEquiv (p, j) ∈ I := by
              have h2 : j ∈ Finset.univ.filter (fun k : Fin (N.dims (t.1 + 1)) =>
                  finProdFinEquiv (p, k) ∈ I) := hj
              simpa [Finset.mem_filter_univ] using h2
            exact hI' _ hiI _ hjI (fun h => hij (hfpe_inj p h))
              (htransfer t.1 (by omega) p i j hcon)
          simpa [Irows, hB] using key
      have hcols_lift : ∀ (n : ℕ) (hn : n ≤ B) (J' : Finset (Fin (M.dims n))) (p : Fin c),
          J' ∈ Icols M n hn →
          (Finset.univ.filter (fun k : Fin (N.dims n) => finProdFinEquiv (p, k) ∈ J')) ∈
            Icols N n hn := by
        intro n hn J' p hJ'
        cases n with
        | zero =>
          have hJn : J' = Finset.univ := by simpa [Icols] using hJ'
          have hJu : (Finset.univ.filter (fun k : Fin (N.dims 0) =>
              finProdFinEquiv (p, k) ∈ J')) = Finset.univ := by
            ext k
            simp [hJn]
          rw [hJu]
          simp [Icols]
        | succ m =>
          have hmB : m ≤ B := by omega
          have hmlt : m < B + 1 := by omega
          have hJm : J' ∈ admissible (M.W ⟨m, hmlt⟩) (M.b ⟨m, hmlt⟩) := by
            simpa [Icols] using hJ'
          have key : (Finset.univ.filter (fun k : Fin (N.dims (m + 1)) =>
              finProdFinEquiv (p, k) ∈ J')) ∈
                admissible (N.W ⟨m, hmlt⟩) (N.b ⟨m, hmlt⟩) := by
            intro i hi j hj hij hcon
            have hiI : finProdFinEquiv (p, i) ∈ J' := by
              have h2 : i ∈ Finset.univ.filter (fun k : Fin (N.dims (m + 1)) =>
                  finProdFinEquiv (p, k) ∈ J') := hi
              simpa [Finset.mem_filter_univ] using h2
            have hjI : finProdFinEquiv (p, j) ∈ J' := by
              have h2 : j ∈ Finset.univ.filter (fun k : Fin (N.dims (m + 1)) =>
                  finProdFinEquiv (p, k) ∈ J') := hj
              simpa [Finset.mem_filter_univ] using h2
            exact hJm _ hiI _ hjI (fun h => hij (hfpe_inj p h))
              (htransfer m hmB p i j hcon)
          simpa [Icols] using key
      have hcolmem : ∀ p, Jp p ∈ Icols N t.1 (by omega) := by
        intro p
        rw [hJp p]
        exact hcols_lift t.1 (by omega) J p hJ
      have hblk : ∀ p : Fin c,
          matOpNorm ((N.W t).submatrix (fun i : {i // i ∈ Ip p} => i.1)
            (fun j : {j // j ∈ Jp p} => j.1)) ≤ ssnpAt N t := by
        intro p
        exact le_csSup hbdd ⟨Ip p, hrowmem p, Jp p, hcolmem p, rfl⟩
      exact statopia_math_node_1016726454_c2fb8a79 c (N.dims (t.1 + 1)) (N.dims t.1) (N.W t)
        (ssnpAt N t) hNnonneg I J Ip Jp hIp hJp hblk
  have hrho : rho M ≤ rho N := by
    refine Finset.prod_le_prod (fun t _ => ?_) (fun t _ => ?_)
    · refine Real.sSup_nonneg ?_
      rintro y ⟨I, _, J, _, rfl⟩
      exact norm_nonneg _
    · exact hssnp t
  refine ⟨M, hM0, hM1, ?_, hssnp, hrho, ?_⟩
  · intro t ht
    rfl
  · intro hM0' hM1' x j
    exact statopia_math_node_3234120586_3ad7925a B c hc N hN0 hN1 hM0' hM1' x j
  /- @proof-region region.target-node.session.58dd84040a2a174e end -/

end Imported
end Statlib

