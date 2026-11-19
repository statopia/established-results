import Lean
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Vocabulary
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Base
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ProvedNodes.Node_1379205602_5a0a0dd7_39e63979
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ProvedNodes.Node_2059537268_b44fa042_216b05b5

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
theorem statopia_math_node_4069827069_b2e935ad : ∀ (B Hc : ℕ) (hB : 1 ≤ B) (C : Net Hc) (S : Net B)
    (hcomp : C.dims (Hc + 1) = S.dims 0),
    rho (let Rdims : ℕ → ℕ := (fun t => if t ≤ Hc then C.dims t else S.dims (t - Hc))
      let W' : (t : Fin (Hc + B + 1)) →
          Matrix (Fin (Rdims (t.val + 1))) (Fin (Rdims t.val)) ℝ := by
        intro t
        by_cases h : t.val < Hc
        · have e1 : Rdims (t.val + 1) = C.dims (t.val + 1) := by
            have hle : t.val + 1 ≤ Hc := by omega
            show (if t.val + 1 ≤ Hc then C.dims (t.val + 1)
              else S.dims (t.val + 1 - Hc)) = C.dims (t.val + 1)
            rw [if_pos hle]
          have e0 : Rdims t.val = C.dims t.val := by
            have hle : t.val ≤ Hc := by omega
            show (if t.val ≤ Hc then C.dims t.val else S.dims (t.val - Hc)) = C.dims t.val
            rw [if_pos hle]
          exact Matrix.of (fun (i : Fin (Rdims (t.val + 1))) (j : Fin (Rdims t.val)) =>
            C.W ⟨t.val, by omega⟩ (Fin.cast e1 i) (Fin.cast e0 j))
        · by_cases he : t.val = Hc
          · have e1 : Rdims (t.val + 1) = S.dims 1 := by
              have hle : ¬ (t.val + 1 ≤ Hc) := by omega
              have hsub : t.val + 1 - Hc = 1 := by omega
              show (if t.val + 1 ≤ Hc then C.dims (t.val + 1)
                else S.dims (t.val + 1 - Hc)) = S.dims 1
              rw [if_neg hle, hsub]
            have e0 : Rdims t.val = C.dims Hc := by
              have hle : t.val ≤ Hc := by omega
              show (if t.val ≤ Hc then C.dims t.val else S.dims (t.val - Hc)) = C.dims Hc
              rw [if_pos hle, he]
            exact Matrix.of (fun (i : Fin (Rdims (t.val + 1))) (j : Fin (Rdims t.val)) =>
              ∑ p : Fin (S.dims 0),
                S.W ⟨0, by omega⟩ (Fin.cast e1 i) p *
                  C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p) (Fin.cast e0 j))
          · have ht : t.val < Hc + B + 1 := t.isLt
            have e1 : Rdims (t.val + 1) = S.dims (t.val - Hc + 1) := by
              have hle : ¬ (t.val + 1 ≤ Hc) := by omega
              have hsub : t.val + 1 - Hc = t.val - Hc + 1 := by omega
              show (if t.val + 1 ≤ Hc then C.dims (t.val + 1)
                else S.dims (t.val + 1 - Hc)) = S.dims (t.val - Hc + 1)
              rw [if_neg hle, hsub]
            have e0 : Rdims t.val = S.dims (t.val - Hc) := by
              have hle : ¬ (t.val ≤ Hc) := by omega
              show (if t.val ≤ Hc then C.dims t.val else S.dims (t.val - Hc)) =
                S.dims (t.val - Hc)
              rw [if_neg hle]
            exact Matrix.of (fun (i : Fin (Rdims (t.val + 1))) (j : Fin (Rdims t.val)) =>
              S.W ⟨t.val - Hc, by omega⟩ (Fin.cast e1 i) (Fin.cast e0 j))
      let b' : (t : Fin (Hc + B + 1)) → Fin (Rdims (t.val + 1)) → ℝ := by
        intro t
        by_cases h : t.val < Hc
        · have e1 : Rdims (t.val + 1) = C.dims (t.val + 1) := by
            have hle : t.val + 1 ≤ Hc := by omega
            show (if t.val + 1 ≤ Hc then C.dims (t.val + 1)
              else S.dims (t.val + 1 - Hc)) = C.dims (t.val + 1)
            rw [if_pos hle]
          exact fun (i : Fin (Rdims (t.val + 1))) =>
            C.b ⟨t.val, by omega⟩ (Fin.cast e1 i)
        · by_cases he : t.val = Hc
          · have e1 : Rdims (t.val + 1) = S.dims 1 := by
              have hle : ¬ (t.val + 1 ≤ Hc) := by omega
              have hsub : t.val + 1 - Hc = 1 := by omega
              show (if t.val + 1 ≤ Hc then C.dims (t.val + 1)
                else S.dims (t.val + 1 - Hc)) = S.dims 1
              rw [if_neg hle, hsub]
            exact fun (i : Fin (Rdims (t.val + 1))) =>
              (∑ p : Fin (S.dims 0),
                  S.W ⟨0, by omega⟩ (Fin.cast e1 i) p *
                    C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p)) +
                S.b ⟨0, by omega⟩ (Fin.cast e1 i)
          · have ht : t.val < Hc + B + 1 := t.isLt
            have e1 : Rdims (t.val + 1) = S.dims (t.val - Hc + 1) := by
              have hle : ¬ (t.val + 1 ≤ Hc) := by omega
              have hsub : t.val + 1 - Hc = t.val - Hc + 1 := by omega
              show (if t.val + 1 ≤ Hc then C.dims (t.val + 1)
                else S.dims (t.val + 1 - Hc)) = S.dims (t.val - Hc + 1)
              rw [if_neg hle, hsub]
            exact fun (i : Fin (Rdims (t.val + 1))) =>
              S.b ⟨t.val - Hc, by omega⟩ (Fin.cast e1 i)
      ({ dims := Rdims, W := W', b := b' } : Net (Hc + B))) ≤ rho C * rho S := by
  /- @proof-region region.target-node.session.6706be7aa4d10517 begin -/
  intro B Hc hB C S hcomp
  let Rdims : ℕ → ℕ := fun t => if t ≤ Hc then C.dims t else S.dims (t - Hc)
  let W' : (t : Fin (Hc + B + 1)) →
      Matrix (Fin (Rdims (t.val + 1))) (Fin (Rdims t.val)) ℝ := by
    intro t
    by_cases h : t.val < Hc
    · have e1 : Rdims (t.val + 1) = C.dims (t.val + 1) := by
        have hle : t.val + 1 ≤ Hc := by omega
        show (if t.val + 1 ≤ Hc then C.dims (t.val + 1)
          else S.dims (t.val + 1 - Hc)) = C.dims (t.val + 1)
        rw [if_pos hle]
      have e0 : Rdims t.val = C.dims t.val := by
        have hle : t.val ≤ Hc := by omega
        show (if t.val ≤ Hc then C.dims t.val else S.dims (t.val - Hc)) = C.dims t.val
        rw [if_pos hle]
      exact Matrix.of (fun (i : Fin (Rdims (t.val + 1))) (j : Fin (Rdims t.val)) =>
        C.W ⟨t.val, by omega⟩ (Fin.cast e1 i) (Fin.cast e0 j))
    · by_cases he : t.val = Hc
      · have e1 : Rdims (t.val + 1) = S.dims 1 := by
          have hle : ¬ (t.val + 1 ≤ Hc) := by omega
          have hsub : t.val + 1 - Hc = 1 := by omega
          show (if t.val + 1 ≤ Hc then C.dims (t.val + 1)
            else S.dims (t.val + 1 - Hc)) = S.dims 1
          rw [if_neg hle, hsub]
        have e0 : Rdims t.val = C.dims Hc := by
          have hle : t.val ≤ Hc := by omega
          show (if t.val ≤ Hc then C.dims t.val else S.dims (t.val - Hc)) = C.dims Hc
          rw [if_pos hle, he]
        exact Matrix.of (fun (i : Fin (Rdims (t.val + 1))) (j : Fin (Rdims t.val)) =>
          ∑ p : Fin (S.dims 0),
            S.W ⟨0, by omega⟩ (Fin.cast e1 i) p *
              C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p) (Fin.cast e0 j))
      · have ht : t.val < Hc + B + 1 := t.isLt
        have e1 : Rdims (t.val + 1) = S.dims (t.val - Hc + 1) := by
          have hle : ¬ (t.val + 1 ≤ Hc) := by omega
          have hsub : t.val + 1 - Hc = t.val - Hc + 1 := by omega
          show (if t.val + 1 ≤ Hc then C.dims (t.val + 1)
            else S.dims (t.val + 1 - Hc)) = S.dims (t.val - Hc + 1)
          rw [if_neg hle, hsub]
        have e0 : Rdims t.val = S.dims (t.val - Hc) := by
          have hle : ¬ (t.val ≤ Hc) := by omega
          show (if t.val ≤ Hc then C.dims t.val else S.dims (t.val - Hc)) =
            S.dims (t.val - Hc)
          rw [if_neg hle]
        exact Matrix.of (fun (i : Fin (Rdims (t.val + 1))) (j : Fin (Rdims t.val)) =>
          S.W ⟨t.val - Hc, by omega⟩ (Fin.cast e1 i) (Fin.cast e0 j))
  let b' : (t : Fin (Hc + B + 1)) → Fin (Rdims (t.val + 1)) → ℝ := by
    intro t
    by_cases h : t.val < Hc
    · have e1 : Rdims (t.val + 1) = C.dims (t.val + 1) := by
        have hle : t.val + 1 ≤ Hc := by omega
        show (if t.val + 1 ≤ Hc then C.dims (t.val + 1)
          else S.dims (t.val + 1 - Hc)) = C.dims (t.val + 1)
        rw [if_pos hle]
      exact fun (i : Fin (Rdims (t.val + 1))) =>
        C.b ⟨t.val, by omega⟩ (Fin.cast e1 i)
    · by_cases he : t.val = Hc
      · have e1 : Rdims (t.val + 1) = S.dims 1 := by
          have hle : ¬ (t.val + 1 ≤ Hc) := by omega
          have hsub : t.val + 1 - Hc = 1 := by omega
          show (if t.val + 1 ≤ Hc then C.dims (t.val + 1)
            else S.dims (t.val + 1 - Hc)) = S.dims 1
          rw [if_neg hle, hsub]
        exact fun (i : Fin (Rdims (t.val + 1))) =>
          (∑ p : Fin (S.dims 0),
              S.W ⟨0, by omega⟩ (Fin.cast e1 i) p *
                C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p)) +
            S.b ⟨0, by omega⟩ (Fin.cast e1 i)
      · have ht : t.val < Hc + B + 1 := t.isLt
        have e1 : Rdims (t.val + 1) = S.dims (t.val - Hc + 1) := by
          have hle : ¬ (t.val + 1 ≤ Hc) := by omega
          have hsub : t.val + 1 - Hc = t.val - Hc + 1 := by omega
          show (if t.val + 1 ≤ Hc then C.dims (t.val + 1)
            else S.dims (t.val + 1 - Hc)) = S.dims (t.val - Hc + 1)
          rw [if_neg hle, hsub]
        exact fun (i : Fin (Rdims (t.val + 1))) =>
          S.b ⟨t.val - Hc, by omega⟩ (Fin.cast e1 i)
  let C' : Net (Hc + B) := { dims := Rdims, W := W', b := b' }
  change rho C' ≤ rho C * rho S
  have hIrowsNe : ∀ {H : ℕ} (N : Net H) (t : Fin (H + 1)),
      (Irows N t.val (by omega)).Nonempty := by
    intro H N t
    unfold Irows
    by_cases h : t.val = H
    · rw [dif_pos h]
      exact ⟨Finset.univ, rfl⟩
    · rw [dif_neg h]
      refine ⟨∅, ?_⟩
      rw [admissible]
      intro i hi
      exact absurd hi (by simp)
  have hIcolsNe : ∀ {H : ℕ} (N : Net H) (t : Fin (H + 1)),
      (Icols N t.val (by omega)).Nonempty := by
    intro H N t
    obtain ⟨n, hn⟩ := t
    cases n with
    | zero => exact ⟨Finset.univ, rfl⟩
    | succ k =>
        refine ⟨∅, ?_⟩
        intro i hi
        exact absurd hi (by simp)
  have hbddRange : ∀ {H : ℕ} (N : Net H) (t : Fin (H + 1)),
      BddAbove (Set.range (fun p : Finset (Fin (N.dims (t.val + 1))) × Finset (Fin (N.dims t.val)) =>
        matOpNorm ((N.W t).submatrix (fun i : {i // i ∈ p.1} => i.1)
          (fun j : {j // j ∈ p.2} => j.1)))) := by
    intro H N t
    exact Set.Finite.bddAbove (Set.finite_range _)
  have hssnpBdd : ∀ {H : ℕ} (N : Net H) (t : Fin (H + 1)),
      BddAbove {y : ℝ |
        ∃ (I : Finset (Fin (N.dims (t.val + 1)))) (_ : I ∈ Irows N t.val (by omega))
          (J : Finset (Fin (N.dims t.val))) (_ : J ∈ Icols N t.val (by omega)),
          y = matOpNorm ((N.W t).submatrix (fun i : {i // i ∈ I} => i.1)
            (fun j : {j // j ∈ J} => j.1))} := by
    intro H N t
    refine (hbddRange N t).mono ?_
    rintro y ⟨I, hI, J, hJ, rfl⟩
    exact ⟨(I, J), rfl⟩
  have hssnpNonneg : ∀ {H : ℕ} (N : Net H) (t : Fin (H + 1)), 0 ≤ ssnpAt N t := by
    intro H N t
    obtain ⟨I, hI⟩ := hIrowsNe N t
    obtain ⟨J, hJ⟩ := hIcolsNe N t
    have hbdd := hssnpBdd N t
    have hmem : matOpNorm ((N.W t).submatrix (fun i : {i // i ∈ I} => i.1)
        (fun j : {j // j ∈ J} => j.1)) ∈ {y : ℝ |
          ∃ (I : Finset (Fin (N.dims (t.val + 1)))) (_ : I ∈ Irows N t.val (by omega))
            (J : Finset (Fin (N.dims t.val))) (_ : J ∈ Icols N t.val (by omega)),
            y = matOpNorm ((N.W t).submatrix (fun i : {i // i ∈ I} => i.1)
              (fun j : {j // j ∈ J} => j.1))} := ⟨I, hI, J, hJ, rfl⟩
    have hle := le_csSup hbdd hmem
    unfold ssnpAt
    exact le_trans (norm_nonneg _) hle
  let gC' : ℕ → ℝ := fun t => if h : t < Hc + B + 1 then ssnpAt C' ⟨t, h⟩ else 0
  let gC : ℕ → ℝ := fun t => if h : t < Hc + 1 then ssnpAt C ⟨t, h⟩ else 0
  let gS : ℕ → ℝ := fun t => if h : t < B + 1 then ssnpAt S ⟨t, h⟩ else 0
  have hgC' : ∀ (t : ℕ) (h : t < Hc + B + 1), gC' t = ssnpAt C' ⟨t, h⟩ := by
    intro t h
    simp only [gC']
    rw [dif_pos h]
  have hgC : ∀ (t : ℕ) (h : t < Hc + 1), gC t = ssnpAt C ⟨t, h⟩ := by
    intro t h
    simp only [gC]
    rw [dif_pos h]
  have hgS : ∀ (t : ℕ) (h : t < B + 1), gS t = ssnpAt S ⟨t, h⟩ := by
    intro t h
    simp only [gS]
    rw [dif_pos h]
  have hcast_symm : ∀ {a b : ℕ} (e : a = b) (i : Fin a), Fin.cast e.symm (Fin.cast e i) = i := by
    intro a b e i
    exact Fin.ext rfl
  have hcast_cancel : ∀ {a b : ℕ} (e : a = b) (i : Fin b), Fin.cast e (Fin.cast e.symm i) = i := by
    intro a b e i
    exact Fin.ext rfl
  have hfc : ∀ {a b : ℕ} (e : a = b), Fin a ≃ Fin b := fun e =>
    { toFun := Fin.cast e
      invFun := Fin.cast e.symm
      left_inv := fun i => hcast_symm e i
      right_inv := fun i => hcast_cancel e i }
  let hmapsub : ∀ {a b : ℕ} (e : a = b) (I : Finset (Fin a)),
      {i // i ∈ I} ≃ {i' : Fin b // i' ∈ I.image (fun x => Fin.cast e x)} :=
    fun e I =>
      { toFun := fun i => ⟨Fin.cast e i.1, Finset.mem_image_of_mem _ i.2⟩
        invFun := fun i' => ⟨Fin.cast e.symm i'.1, by
          obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp i'.2
          rw [← hxe, hcast_symm e x]
          exact hx⟩
        left_inv := fun i => Subtype.ext (hcast_symm e i.1)
        right_inv := fun i' => Subtype.ext (hcast_cancel e i'.1) }
  have hnorm_sub : ∀ {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) {p' q' : ℕ}
      (ep : p' = p) (eq : q' = q) (I' : Finset (Fin p')) (J' : Finset (Fin q')),
      matOpNorm ((A.submatrix (fun i => Fin.cast ep i) (fun j => Fin.cast eq j)).submatrix
          (fun i : {i // i ∈ I'} => i.1) (fun j : {j // j ∈ J'} => j.1))
        = matOpNorm (A.submatrix
          (fun i : {i // i ∈ I'.image (fun x => Fin.cast ep x)} => i.1)
          (fun j : {j // j ∈ J'.image (fun x => Fin.cast eq x)} => j.1)) := by
    intro p q A p' q' ep eq I' J'
    have hmat : (A.submatrix (fun i => Fin.cast ep i) (fun j => Fin.cast eq j)).submatrix
          (fun i : {i // i ∈ I'} => i.1) (fun j : {j // j ∈ J'} => j.1)
        = (A.submatrix
          (fun i : {i // i ∈ I'.image (fun x => Fin.cast ep x)} => i.1)
          (fun j : {j // j ∈ J'.image (fun x => Fin.cast eq x)} => j.1)).submatrix
          (fun i => (hmapsub ep I') i) (fun j => (hmapsub eq J') j) := by
      have hv1 : ∀ (i : {i // i ∈ I'}),
          (↑((hmapsub ep I') i) : Fin p) = Fin.cast ep ↑i := by
        intro i
        simp [hmapsub]
      have hv2 : ∀ (j : {j // j ∈ J'}),
          (↑((hmapsub eq J') j) : Fin q) = Fin.cast eq ↑j := by
        intro j
        simp [hmapsub]
      ext i j
      simp only [Matrix.submatrix_apply, hv1, hv2]
    rw [hmat, statopia_math_node_2059537268_b44fa042]
  have hadm : ∀ {r p r' p' : ℕ} (W : Matrix (Fin r) (Fin p) ℝ) (c : Fin r → ℝ)
      (W' : Matrix (Fin r') (Fin p') ℝ) (c' : Fin r' → ℝ)
      (e1 : r' = r) (e2 : p' = p)
      (hW : W' = W.submatrix (fun i => Fin.cast e1 i) (fun j => Fin.cast e2 j))
      (hc : ∀ i : Fin r', c' i = c (Fin.cast e1 i)),
      ∀ I : Finset (Fin r'), I ∈ admissible W' c' →
        I.image (fun x => Fin.cast e1 x) ∈ admissible W c := by
    intro r p r' p' W c W' c' e1 e2 hW hc I hI
    have hWij : ∀ (i : Fin r') (j : Fin p'), W' i j = W (Fin.cast e1 i) (Fin.cast e2 j) := by
      intro i j
      rw [hW]
      rfl
    intro i hi j hj hij
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp hj
    have hij₀ : i₀ ≠ j₀ := fun hh => hij (by rw [hh])
    intro H
    apply hI i₀ hi₀ j₀ hj₀ hij₀
    have H' : (((fun k : Fin p => W (Fin.cast e1 i₀) k) : Fin p → ℝ), c (Fin.cast e1 i₀))
        = (-(fun k : Fin p => W (Fin.cast e1 j₀) k), -(c (Fin.cast e1 j₀))) := H
    have h1 : (fun k : Fin p => W (Fin.cast e1 i₀) k)
        = -(fun k : Fin p => W (Fin.cast e1 j₀) k) := congrArg Prod.fst H'
    have h2 : c (Fin.cast e1 i₀) = -(c (Fin.cast e1 j₀)) := congrArg Prod.snd H'
    have hv : (fun k : Fin p' => W' i₀ k) = -(fun k : Fin p' => W' j₀ k) := by
      ext k
      show W' i₀ k = -(W' j₀ k)
      rw [hWij i₀ k, hWij j₀ k]
      simpa using congrFun h1 (Fin.cast e2 k)
    have hcc : c' i₀ = -(c' j₀) := by
      rw [hc i₀, hc j₀]
      exact h2
    rw [show -(((fun k : Fin p' => W' j₀ k) : Fin p' → ℝ), c' j₀)
        = (-(fun k : Fin p' => W' j₀ k), -(c' j₀)) from rfl]
    exact Prod.ext hv hcc
  have hstep : ∀ {K H : ℕ} (M : Net K) (N : Net H) (s r : ℕ) (hs : s ≤ K) (hr : r ≤ H)
      (e1 : M.dims (s + 1) = N.dims (r + 1)) (e0 : M.dims s = N.dims r)
      (hW : M.W ⟨s, by omega⟩ = (N.W ⟨r, by omega⟩).submatrix
        (fun i => Fin.cast e1 i) (fun j => Fin.cast e0 j))
      (hIrow : ∀ I : Finset (Fin (M.dims (s + 1))), I ∈ Irows M s hs →
        I.image (fun x => Fin.cast e1 x) ∈ Irows N r hr)
      (hIcol : ∀ J : Finset (Fin (M.dims s)), J ∈ Icols M s hs →
        J.image (fun x => Fin.cast e0 x) ∈ Icols N r hr),
      ssnpAt M ⟨s, by omega⟩ ≤ ssnpAt N ⟨r, by omega⟩ := by
    intro K H M N s r hs hr e1 e0 hW hIrow hIcol
    refine Real.sSup_le ?_ (hssnpNonneg N ⟨r, by omega⟩)
    intro y hy
    obtain ⟨I, hI, J, hJ, rfl⟩ := hy
    have hmemb : matOpNorm ((N.W ⟨r, by omega⟩).submatrix
        (fun i : {i // i ∈ I.image (fun x => Fin.cast e1 x)} => i.1)
        (fun j : {j // j ∈ J.image (fun x => Fin.cast e0 x)} => j.1)) ∈
        {y : ℝ | ∃ (I : Finset (Fin (N.dims (r + 1)))) (_ : I ∈ Irows N r hr)
          (J : Finset (Fin (N.dims r))) (_ : J ∈ Icols N r hr),
          y = matOpNorm ((N.W ⟨r, by omega⟩).submatrix (fun i : {i // i ∈ I} => i.1)
            (fun j : {j // j ∈ J} => j.1))} :=
      ⟨_, hIrow I hI, _, hIcol J hJ, rfl⟩
    refine le_trans (le_of_eq ?_) (le_csSup (hssnpBdd N ⟨r, by omega⟩) hmemb)
    rw [hW]
    exact hnorm_sub (N.W ⟨r, by omega⟩) e1 e0 I J
  have e1gen : ∀ (u : ℕ), u + 1 ≤ Hc → Rdims (u + 1) = C.dims (u + 1) := by
    intro u hu
    show (if u + 1 ≤ Hc then C.dims (u + 1) else S.dims (u + 1 - Hc)) = C.dims (u + 1)
    rw [if_pos hu]
  have e0gen : ∀ (u : ℕ), u ≤ Hc → Rdims u = C.dims u := by
    intro u hu
    show (if u ≤ Hc then C.dims u else S.dims (u - Hc)) = C.dims u
    rw [if_pos hu]
  have hWent : ∀ (u : ℕ) (hu : u < Hc) (i : Fin (Rdims (u + 1))) (j : Fin (Rdims u)),
      (C'.W ⟨u, by omega⟩) i j
        = C.W ⟨u, by omega⟩ (Fin.cast (e1gen u (by omega)) i)
          (Fin.cast (e0gen u (by omega)) j) := by
    intro u hu i j
    simp only [C', W', dif_pos hu, Matrix.of_apply]
  have hWgen : ∀ (u : ℕ) (hu : u < Hc),
      (C'.W ⟨u, by omega⟩) = (C.W ⟨u, by omega⟩).submatrix
        (fun i => Fin.cast (e1gen u (by omega)) i)
        (fun j => Fin.cast (e0gen u (by omega)) j) := by
    intro u hu
    ext i j
    exact hWent u hu i j
  have hbgen : ∀ (u : ℕ) (hu : u < Hc) (i : Fin (Rdims (u + 1))),
      (C'.b ⟨u, by omega⟩) i = C.b ⟨u, by omega⟩ (Fin.cast (e1gen u (by omega)) i) := by
    intro u hu i
    simp only [C', b', dif_pos hu]
  have hCpart : ∀ (t : ℕ) (ht : t < Hc),
      ssnpAt C' ⟨t, by omega⟩ ≤ ssnpAt C ⟨t, by omega⟩ := by
    intro t ht
    refine hstep C' C t t (by omega) (by omega) (e1gen t (by omega)) (e0gen t (by omega))
      (hWgen t ht) ?_ ?_
    · intro I hI
      have hI' : I ∈ admissible (C'.W ⟨t, by omega⟩) (C'.b ⟨t, by omega⟩) := by
        have h := hI
        unfold Irows at h
        rw [dif_neg (show t ≠ Hc + B by omega)] at h
        exact h
      unfold Irows
      rw [dif_neg (show t ≠ Hc by omega)]
      exact hadm (C.W ⟨t, by omega⟩) (C.b ⟨t, by omega⟩) (C'.W ⟨t, by omega⟩)
        (C'.b ⟨t, by omega⟩) (e1gen t (by omega)) (e0gen t (by omega)) (hWgen t ht)
        (fun i => hbgen t ht i) I hI'
    · intro J hJ
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · obtain rfl : t = 0 := h0
        have hJun : J = Finset.univ := by
          have h := hJ
          simp only [Icols] at h
          simpa using h
        subst hJun
        have himg : (Finset.univ : Finset (Fin (C'.dims 0))).image
            (fun x => Fin.cast (e0gen 0 (by omega)) x) = Finset.univ := by
          ext x
          constructor
          · intro _
            exact Finset.mem_univ x
          · intro _
            exact Finset.mem_image.mpr
              ⟨Fin.cast (e0gen 0 (by omega)).symm x, Finset.mem_univ _,
                hcast_cancel (e0gen 0 (by omega)) x⟩
        rw [himg]
        simp only [Icols]
        exact rfl
      · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        have hk : k < Hc := by omega
        have hJ' : J ∈ admissible (C'.W ⟨k, by omega⟩) (C'.b ⟨k, by omega⟩) := by
          have h := hJ
          simp only [Icols] at h
          exact h
        simp only [Icols]
        exact hadm (C.W ⟨k, by omega⟩) (C.b ⟨k, by omega⟩) (C'.W ⟨k, by omega⟩)
          (C'.b ⟨k, by omega⟩) (e0gen (k + 1) (by omega)) (e0gen k (by omega))
          (hWgen k hk) (fun i => hbgen k hk i) J hJ'
  have hnorm_mul : ∀ {m n p : Type} [Fintype m] [Fintype n] [DecidableEq n]
      [Fintype p] [DecidableEq p] (P : Matrix m n ℝ) (Q : Matrix n p ℝ),
      matOpNorm (P * Q) ≤ matOpNorm P * matOpNorm Q := by
    intro m n p _ _ _ _ _ P Q
    unfold matOpNorm
    have hmul : Matrix.toEuclideanLin (P * Q)
        = (Matrix.toEuclideanLin P).comp (Matrix.toEuclideanLin Q) := by
      refine LinearMap.ext fun v => ?_
      conv_lhs => rw [← WithLp.toLp_ofLp 2 v]
      conv_rhs => rw [← WithLp.toLp_ofLp 2 v]
      simp only [LinearMap.comp_apply, Matrix.toEuclideanLin_apply_piLp_toLp,
        Matrix.mulVec_mulVec]
    rw [hmul]
    have hcomp : (LinearMap.toContinuousLinearMap
          ((Matrix.toEuclideanLin P) ∘ₗ (Matrix.toEuclideanLin Q)) :
          EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ m)
        = (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)).comp
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q)) := by
      ext x
      rfl
    rw [hcomp]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have eB1 : Rdims (Hc + 1) = S.dims 1 := by
    have hle : ¬ (Hc + 1 ≤ Hc) := by omega
    have hsub : Hc + 1 - Hc = 1 := by omega
    show (if Hc + 1 ≤ Hc then C.dims (Hc + 1) else S.dims (Hc + 1 - Hc)) = S.dims 1
    rw [if_neg hle, hsub]
  have eB0 : Rdims Hc = C.dims Hc := by
    show (if Hc ≤ Hc then C.dims Hc else S.dims (Hc - Hc)) = C.dims Hc
    rw [if_pos (le_refl Hc)]
  have hWF : ∀ (i : Fin (Rdims (Hc + 1))) (j : Fin (Rdims Hc)),
      (C'.W ⟨Hc, by omega⟩) i j = ∑ p : Fin (S.dims 0),
        S.W ⟨0, by omega⟩ (Fin.cast eB1 i) p *
          C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p) (Fin.cast eB0 j) := by
    intro i j
    simp only [C', W', dif_neg (by omega : ¬ (Hc < Hc)), dif_pos trivial, Matrix.of_apply]
  have hBF : ∀ (i : Fin (Rdims (Hc + 1))),
      (C'.b ⟨Hc, by omega⟩) i =
        (∑ p : Fin (S.dims 0), S.W ⟨0, by omega⟩ (Fin.cast eB1 i) p *
            C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p)) +
          S.b ⟨0, by omega⟩ (Fin.cast eB1 i) := by
    intro i
    simp only [C', b', dif_neg (by omega : ¬ (Hc < Hc)), dif_pos trivial]
  have hrow_fused : ∀ (I : Finset (Fin (Rdims (Hc + 1)))),
      I ∈ admissible (C'.W ⟨Hc, by omega⟩) (C'.b ⟨Hc, by omega⟩) →
        I.image (fun x => Fin.cast eB1 x) ∈
          admissible (S.W ⟨0, by omega⟩) (S.b ⟨0, by omega⟩) := by
    intro I hI i' hi' j' hj' hij'
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp hj'
    have hij₀ : i₀ ≠ j₀ := fun hh => hij' (by rw [hh])
    intro H
    apply hI i₀ hi₀ j₀ hj₀ hij₀
    have H' : (((fun k : Fin (S.dims 0) =>
          S.W ⟨0, by omega⟩ (Fin.cast eB1 i₀) k) : Fin (S.dims 0) → ℝ),
        S.b ⟨0, by omega⟩ (Fin.cast eB1 i₀))
        = (-(fun k : Fin (S.dims 0) => S.W ⟨0, by omega⟩ (Fin.cast eB1 j₀) k),
          -(S.b ⟨0, by omega⟩ (Fin.cast eB1 j₀))) := H
    have h1 : ∀ k : Fin (S.dims 0),
        S.W ⟨0, by omega⟩ (Fin.cast eB1 i₀) k
          = -(S.W ⟨0, by omega⟩ (Fin.cast eB1 j₀) k) := by
      intro k
      have hh : (fun k : Fin (S.dims 0) => S.W ⟨0, by omega⟩ (Fin.cast eB1 i₀) k)
          = -(fun k : Fin (S.dims 0) => S.W ⟨0, by omega⟩ (Fin.cast eB1 j₀) k) := by
        simpa using congrArg Prod.fst H'
      simpa using congrFun hh k
    have h2 : S.b ⟨0, by omega⟩ (Fin.cast eB1 i₀)
        = -(S.b ⟨0, by omega⟩ (Fin.cast eB1 j₀)) := by
      simpa using congrArg Prod.snd H'
    have hsum : ∀ (k : Fin (Rdims Hc)),
        (∑ p : Fin (S.dims 0), S.W ⟨0, by omega⟩ (Fin.cast eB1 i₀) p *
            C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p) (Fin.cast eB0 k))
          = -(∑ p : Fin (S.dims 0), S.W ⟨0, by omega⟩ (Fin.cast eB1 j₀) p *
            C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p) (Fin.cast eB0 k)) := by
      intro k
      rw [← neg_one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [h1 p, neg_mul, neg_one_mul]
    have hsumB :
        (∑ p : Fin (S.dims 0), S.W ⟨0, by omega⟩ (Fin.cast eB1 i₀) p *
            C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p))
          = -(∑ p : Fin (S.dims 0), S.W ⟨0, by omega⟩ (Fin.cast eB1 j₀) p *
            C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p)) := by
      rw [← neg_one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [h1 p, neg_mul, neg_one_mul]
    have hv : (fun k : Fin (Rdims Hc) => (C'.W ⟨Hc, by omega⟩) i₀ k)
        = -(fun k : Fin (Rdims Hc) => (C'.W ⟨Hc, by omega⟩) j₀ k) := by
      ext k
      show (C'.W ⟨Hc, by omega⟩) i₀ k = -((C'.W ⟨Hc, by omega⟩) j₀ k)
      rw [hWF i₀ k, hWF j₀ k]
      exact hsum k
    have hcc : (C'.b ⟨Hc, by omega⟩) i₀ = -((C'.b ⟨Hc, by omega⟩) j₀) := by
      rw [hBF i₀, hBF j₀, hsumB, h2, neg_add]
    rw [show -(((fun k : Fin (Rdims Hc) => (C'.W ⟨Hc, by omega⟩) j₀ k) :
        Fin (Rdims Hc) → ℝ), (C'.b ⟨Hc, by omega⟩) j₀)
        = (-(fun k : Fin (Rdims Hc) => (C'.W ⟨Hc, by omega⟩) j₀ k),
          -((C'.b ⟨Hc, by omega⟩) j₀)) from rfl]
    exact Prod.ext hv hcc
  have hIcolMatch : ∀ (u : ℕ) (hu : u ≤ Hc) (J : Finset (Fin (Rdims u))),
      J ∈ Icols C' u (by omega) →
        J.image (fun x => Fin.cast (e0gen u (by omega)) x) ∈ Icols C u (by omega) := by
    intro u hu J hJ
    rcases Nat.eq_zero_or_pos u with h0 | hpos
    · obtain rfl : u = 0 := h0
      have hJun : J = Finset.univ := by
        have h := hJ
        simp only [Icols] at h
        simpa using h
      subst hJun
      have himg : (Finset.univ : Finset (Fin (Rdims 0))).image
          (fun x => Fin.cast (e0gen 0 (by omega)) x) = Finset.univ := by
        ext x
        constructor
        · intro _
          exact Finset.mem_univ x
        · intro _
          exact Finset.mem_image.mpr
            ⟨Fin.cast (e0gen 0 (by omega)).symm x, Finset.mem_univ _,
              hcast_cancel (e0gen 0 (by omega)) x⟩
      rw [himg]
      simp only [Icols]
      exact rfl
    · obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
      have hk : k < Hc := by omega
      have hJ' : J ∈ admissible (C'.W ⟨k, by omega⟩) (C'.b ⟨k, by omega⟩) := by
        have h := hJ
        simp only [Icols] at h
        exact h
      simp only [Icols]
      exact hadm (C.W ⟨k, by omega⟩) (C.b ⟨k, by omega⟩) (C'.W ⟨k, by omega⟩)
        (C'.b ⟨k, by omega⟩) (e0gen (k + 1) (by omega)) (e0gen k (by omega))
        (hWgen k hk) (fun i => hbgen k hk i) J hJ'
  have hIrowC' : ∀ (I : Finset (Fin (Rdims (Hc + 1)))),
      I ∈ Irows C' Hc (by omega) →
        I ∈ admissible (C'.W ⟨Hc, by omega⟩) (C'.b ⟨Hc, by omega⟩) := by
    intro I hI
    have h := hI
    unfold Irows at h
    by_cases hh : Hc = Hc + B
    · exact absurd hh (by omega)
    · rwa [dif_neg hh] at h
  have hIrowS0 : ∀ (I : Finset (Fin (S.dims (0 + 1)))),
      I ∈ admissible (S.W ⟨0, by omega⟩) (S.b ⟨0, by omega⟩) →
        I ∈ Irows S 0 (by omega) := by
    intro I hI
    unfold Irows
    by_cases hh : 0 = B
    · exact absurd hh (by omega)
    · rwa [dif_neg hh]
  have hfusedL : ssnpAt C' ⟨Hc, by omega⟩ ≤
      ssnpAt S ⟨0, by omega⟩ * ssnpAt C ⟨Hc, by omega⟩ := by
    refine Real.sSup_le ?_ (mul_nonneg (hssnpNonneg S ⟨0, by omega⟩)
      (hssnpNonneg C ⟨Hc, by omega⟩))
    intro y hy
    obtain ⟨I, hI, J, hJ, rfl⟩ := hy
    have hIadm := hIrowC' I hI
    have hSrow := hIrowS0 _ (hrow_fused I hIadm)
    have hCcol := hIcolMatch Hc (le_refl Hc) J hJ
    have hunivS : (Finset.univ : Finset (Fin (S.dims 0))) ∈ Icols S 0 (by omega) := by
      simp only [Icols]
      exact rfl
    have hunivC : (Finset.univ : Finset (Fin (C.dims (Hc + 1)))) ∈ Irows C Hc (by omega) := by
      unfold Irows
      by_cases hh : Hc = Hc
      · rw [dif_pos hh]
        exact rfl
      · exact absurd rfl hh
    let eUS : Fin (S.dims 0) ≃
        {j : Fin (S.dims 0) // j ∈ (Finset.univ : Finset (Fin (S.dims 0)))} :=
      { toFun := fun j => ⟨j, Finset.mem_univ j⟩
        invFun := fun j => j.1
        left_inv := fun j => rfl
        right_inv := fun j => Subtype.ext rfl }
    have hvUS : ∀ j : Fin (S.dims 0), (↑(eUS j) : Fin (S.dims 0)) = j := by
      intro j
      simp [eUS]
    let eUC : Fin (S.dims 0) ≃
        {i : Fin (C.dims (Hc + 1)) // i ∈ (Finset.univ : Finset (Fin (C.dims (Hc + 1))))} :=
      { toFun := fun p => ⟨Fin.cast hcomp.symm p, Finset.mem_univ _⟩
        invFun := fun i => Fin.cast hcomp i.1
        left_inv := fun p => hcast_symm hcomp.symm p
        right_inv := fun i => Subtype.ext (hcast_symm hcomp i.1) }
    have hvUC : ∀ p : Fin (S.dims 0),
        (↑(eUC p) : Fin (C.dims (Hc + 1))) = Fin.cast hcomp.symm p := by
      intro p
      simp [eUC]
    let L : Matrix {i // i ∈ I} (Fin (S.dims 0)) ℝ :=
      (S.W ⟨0, by omega⟩).submatrix (fun i : {i // i ∈ I} => Fin.cast eB1 i.1) (fun p => p)
    let R : Matrix (Fin (S.dims 0)) {j // j ∈ J} ℝ :=
      (C.W ⟨Hc, by omega⟩).submatrix (fun p : Fin (S.dims 0) => Fin.cast hcomp.symm p)
        (fun j : {j // j ∈ J} => Fin.cast eB0 j.1)
    have hLnorm : matOpNorm L = matOpNorm ((S.W ⟨0, by omega⟩).submatrix
          (fun i : {i // i ∈ I.image (fun x => Fin.cast eB1 x)} => i.1)
          (fun j : {j : Fin (S.dims 0) //
            j ∈ (Finset.univ : Finset (Fin (S.dims 0)))} => j.1)) := by
      rw [show L = ((S.W ⟨0, by omega⟩).submatrix
            (fun i : {i // i ∈ I.image (fun x => Fin.cast eB1 x)} => i.1)
            (fun j : {j : Fin (S.dims 0) //
              j ∈ (Finset.univ : Finset (Fin (S.dims 0)))} => j.1)).submatrix
            (fun i => (hmapsub eB1 I) i) (fun j => eUS j) from by
        have hv1 : ∀ (i : {i // i ∈ I}),
            (↑((hmapsub eB1 I) i) : Fin (S.dims 1)) = Fin.cast eB1 ↑i := by
          intro i
          simp [hmapsub]
        ext i j
        simp only [L, Matrix.submatrix_apply, hv1, hvUS]]
      rw [statopia_math_node_2059537268_b44fa042]
    have hRnorm : matOpNorm R = matOpNorm ((C.W ⟨Hc, by omega⟩).submatrix
          (fun i : {i : Fin (C.dims (Hc + 1)) //
            i ∈ (Finset.univ : Finset (Fin (C.dims (Hc + 1))))} => i.1)
          (fun j : {j // j ∈ J.image (fun x => Fin.cast eB0 x)} => j.1)) := by
      rw [show R = ((C.W ⟨Hc, by omega⟩).submatrix
            (fun i : {i : Fin (C.dims (Hc + 1)) //
              i ∈ (Finset.univ : Finset (Fin (C.dims (Hc + 1))))} => i.1)
            (fun j : {j // j ∈ J.image (fun x => Fin.cast eB0 x)} => j.1)).submatrix
            (fun p => eUC p) (fun j => (hmapsub eB0 J) j) from by
        have hv2 : ∀ (j : {j // j ∈ J}),
            (↑((hmapsub eB0 J) j) : Fin (C.dims Hc)) = Fin.cast eB0 ↑j := by
          intro j
          simp [hmapsub]
        ext p j
        simp only [R, Matrix.submatrix_apply, hvUC, hv2]]
      rw [statopia_math_node_2059537268_b44fa042]
    have hLb : matOpNorm L ≤ ssnpAt S ⟨0, by omega⟩ := by
      refine le_csSup (hssnpBdd S ⟨0, by omega⟩) ⟨_, hSrow, Finset.univ, hunivS, ?_⟩
      exact hLnorm
    have hRb : matOpNorm R ≤ ssnpAt C ⟨Hc, by omega⟩ := by
      refine le_csSup (hssnpBdd C ⟨Hc, by omega⟩)
        ⟨Finset.univ, hunivC, _, hCcol, ?_⟩
      exact hRnorm
    have hfac : (C'.W ⟨Hc, by omega⟩).submatrix (fun i : {i // i ∈ I} => i.1)
          (fun j : {j // j ∈ J} => j.1) = L * R := by
      ext i j
      simp only [L, R, Matrix.submatrix_apply, Matrix.mul_apply]
      exact hWF i.1 j.1
    rw [hfac]
    exact le_trans (hnorm_mul L R) (mul_le_mul hLb hRb (norm_nonneg _)
      (hssnpNonneg S ⟨0, by omega⟩))
  have hSpart : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ B),
      ssnpAt C' ⟨Hc + s, by omega⟩ ≤ ssnpAt S ⟨s, by omega⟩ := by
    exact fun s hs1 hs2 =>
      statopia_math_node_1379205602_5a0a0dd7 B Hc hB C S hcomp s hs1 hs2
  have hrhoC' : rho C' = ∏ t ∈ Finset.range (Hc + B + 1), gC' t := by
    unfold rho
    rw [show (∏ t : Fin (Hc + B + 1), ssnpAt C' t) = ∏ t : Fin (Hc + B + 1), gC' t from by
      apply Finset.prod_congr rfl
      intro i _
      exact (hgC' i.val i.isLt).symm]
    exact Fin.prod_univ_eq_prod_range gC' (Hc + B + 1)
  have hsplitC' : (∏ t ∈ Finset.range (Hc + B + 1), gC' t)
      = (∏ t ∈ Finset.range Hc, gC' t) * (∏ s ∈ Finset.range (B + 1), gC' (Hc + s)) := by
    rw [Nat.add_assoc Hc B 1, Finset.prod_range_add gC' Hc (B + 1)]
  have hsplitB : (∏ s ∈ Finset.range (B + 1), gC' (Hc + s))
      = gC' Hc * (∏ s ∈ Finset.range B, gC' (Hc + (1 + s))) := by
    rw [show B + 1 = 1 + B from Nat.add_comm B 1,
      Finset.prod_range_add (fun s => gC' (Hc + s)) 1 B, Finset.prod_range_one]
    simp
  have hrhoC : rho C = (∏ t ∈ Finset.range Hc, gC t) * gC Hc := by
    unfold rho
    rw [show (∏ t : Fin (Hc + 1), ssnpAt C t) = ∏ t : Fin (Hc + 1), gC t from by
      apply Finset.prod_congr rfl
      intro i _
      exact (hgC i.val i.isLt).symm]
    rw [Fin.prod_univ_eq_prod_range gC (Hc + 1), Finset.prod_range_add gC Hc 1,
      Finset.prod_range_one]
    simp
  have hrhoS : rho S = gS 0 * (∏ s ∈ Finset.range B, gS (1 + s)) := by
    unfold rho
    rw [show (∏ t : Fin (B + 1), ssnpAt S t) = ∏ t : Fin (B + 1), gS t from by
      apply Finset.prod_congr rfl
      intro i _
      exact (hgS i.val i.isLt).symm]
    rw [Fin.prod_univ_eq_prod_range gS (B + 1), show B + 1 = 1 + B from Nat.add_comm B 1,
      Finset.prod_range_add gS 1 B, Finset.prod_range_one]
  have hblock1 : (∏ t ∈ Finset.range Hc, gC' t) ≤ ∏ t ∈ Finset.range Hc, gC t := by
    refine Finset.prod_le_prod ?_ ?_
    · intro i hi
      have hi' : i < Hc := Finset.mem_range.mp hi
      rw [hgC' i (by omega)]
      exact hssnpNonneg C' ⟨i, by omega⟩
    · intro i hi
      have hi' : i < Hc := Finset.mem_range.mp hi
      rw [hgC' i (by omega), hgC i (by omega)]
      exact hCpart i hi'
  have hblock3 : (∏ s ∈ Finset.range B, gC' (Hc + (1 + s))) ≤
      ∏ s ∈ Finset.range B, gS (1 + s) := by
    refine Finset.prod_le_prod ?_ ?_
    · intro i hi
      have hi' : i < B := Finset.mem_range.mp hi
      rw [hgC' (Hc + (1 + i)) (by omega)]
      exact hssnpNonneg C' ⟨Hc + (1 + i), by omega⟩
    · intro i hi
      have hi' : i < B := Finset.mem_range.mp hi
      rw [hgC' (Hc + (1 + i)) (by omega), hgS (1 + i) (by omega)]
      exact hSpart (1 + i) (by omega) (by omega)
  have hnonnegA : 0 ≤ ∏ t ∈ Finset.range Hc, gC t := by
    refine Finset.prod_nonneg ?_
    intro i hi
    have hi' : i < Hc := Finset.mem_range.mp hi
    rw [hgC i (by omega)]
    exact hssnpNonneg C ⟨i, by omega⟩
  have hnonnegK : 0 ≤ ∏ s ∈ Finset.range B, gS (1 + s) := by
    refine Finset.prod_nonneg ?_
    intro i hi
    have hi' : i < B := Finset.mem_range.mp hi
    rw [hgS (1 + i) (by omega)]
    exact hssnpNonneg S ⟨1 + i, by omega⟩
  have hnonnegF' : 0 ≤ gC' Hc := by
    rw [hgC' Hc (by omega)]
    exact hssnpNonneg C' ⟨Hc, by omega⟩
  have hnonnegK' : 0 ≤ ∏ s ∈ Finset.range B, gC' (Hc + (1 + s)) := by
    refine Finset.prod_nonneg ?_
    intro i hi
    have hi' : i < B := Finset.mem_range.mp hi
    rw [hgC' (Hc + (1 + i)) (by omega)]
    exact hssnpNonneg C' ⟨Hc + (1 + i), by omega⟩
  have hnonnegF : 0 ≤ gS 0 * gC Hc := by
    rw [hgS 0 (by omega), hgC Hc (by omega)]
    exact mul_nonneg (hssnpNonneg S ⟨0, by omega⟩) (hssnpNonneg C ⟨Hc, by omega⟩)
  have hblock2 : gC' Hc ≤ gS 0 * gC Hc := by
    rw [hgC' Hc (by omega), hgS 0 (by omega), hgC Hc (by omega)]
    exact hfusedL
  calc rho C'
      = (∏ t ∈ Finset.range Hc, gC' t) *
          (gC' Hc * ∏ s ∈ Finset.range B, gC' (Hc + (1 + s))) := by
        rw [hrhoC', hsplitC', hsplitB]
    _ ≤ (∏ t ∈ Finset.range Hc, gC t) *
          ((gS 0 * gC Hc) * ∏ s ∈ Finset.range B, gS (1 + s)) := by
        exact mul_le_mul hblock1 (mul_le_mul hblock2 hblock3 hnonnegK' hnonnegF)
          (mul_nonneg hnonnegF' hnonnegK') hnonnegA
    _ = rho C * rho S := by
        rw [hrhoC, hrhoS]
        ring
  /- @proof-region region.target-node.session.6706be7aa4d10517 end -/

end Imported
end Statlib

