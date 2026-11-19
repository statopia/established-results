import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_4212480208_39076fc8_cb850cef
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_1c32c16b8c6f451dadb7

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported
open PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2543007454_06e3edf8 : ∀ (d L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (weight : Fin (L + 1) → Matrix (Fin (Wd d)) (Fin (Wd d)) ℝ)
    (bias : Fin (L + 1) → (Fin (Wd d) → ℝ))
    (N : LNN.FNNRep d L)
    (hp_zero : N.p 0 = d)
    (hp_last : N.p (L + 1) = 1)
    (hp_mid : ∀ l : ℕ, 1 ≤ l → l ≤ L → N.p l = Wd d)
    (hW : ∀ (l : ℕ) (hl : l ≤ L) (i : Fin (N.p (l + 1))) (j : Fin (N.p l))
      (hi : (i : ℕ) < Wd d) (hj : (j : ℕ) < Wd d),
      N.W l i j = weight ⟨l, Nat.lt_succ_of_le hl⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩)
    (hb : ∀ (l : ℕ) (hl : l ≤ L) (i : Fin (N.p (l + 1))) (hi : (i : ℕ) < Wd d),
      N.b l i = bias ⟨l, Nat.lt_succ_of_le hl⟩ ⟨(i : ℕ), hi⟩)
    (Y : Fin (L + 1) → Set (Finset (Fin (Wd d))))
    (hY_zero : Y 0 = ({Finset.univ.filter (fun i : Fin (Wd d) => (i : ℕ) < d)} :
      Set (Finset (Fin (Wd d)))))
    (hY_succ : ∀ (j : ℕ) (hj : j + 1 < L + 1),
      Y ⟨j + 1, hj⟩ = admissibleSets (weight ⟨j, Nat.lt_of_succ_lt hj⟩)
        (bias ⟨j, Nat.lt_of_succ_lt hj⟩)),
    (∀ (j : ℕ) (hj : j < L),
      N.ssnpLayer j ≤ layerNorm (weight ⟨j, Nat.lt_succ_of_lt hj⟩) (Y ⟨j, Nat.lt_succ_of_lt hj⟩)
        (admissibleSets (weight ⟨j, Nat.lt_succ_of_lt hj⟩) (bias ⟨j, Nat.lt_succ_of_lt hj⟩))) ∧
    (N.ssnpLayer L ≤ layerNorm (weight ⟨L, Nat.lt_succ_self L⟩) (Y ⟨L, Nat.lt_succ_self L⟩)
      (outSet (Wd d))) ∧
    (∀ (j : ℕ), j ≤ L → 0 ≤ N.ssnpLayer j) := by
  /- @proof-region region.target-node.session.11fc8ee719a927ac begin -/
  intro d L hd hL weight bias N hp_zero hp_last hp_mid hW hb Y hY_zero hY_succ
  have hSplitNN : ∀ (l : Fin (L + 1)) (I J : Finset (Fin (Wd d))), 0 ≤ splitNorm (weight l) I J := by
    intro l I J
    have hchild := statopia_math_node_4212480208_39076fc8
      ((weight l).submatrix (fun i : ↥I => (i : Fin (Wd d))) (fun j : ↥J => (j : Fin (Wd d))))
      ((weight l).submatrix (fun i : ↥I => (i : Fin (Wd d))) (fun j : ↥J => (j : Fin (Wd d))))
      (Equiv.refl ↥I) (Equiv.refl ↥J) (fun i j => rfl)
    have h2 : splitNorm (weight l) I J
        = ‖(Matrix.toEuclideanLin ((weight l).submatrix (fun i : ↥I => (i : Fin (Wd d)))
          (fun j : ↥J => (j : Fin (Wd d))))).toContinuousLinearMap‖ := hchild.symm
    rw [h2]
    exact norm_nonneg _
  have hBddLayer : ∀ (M : Matrix (Fin (Wd d)) (Fin (Wd d)) ℝ)
      (A B : Set (Finset (Fin (Wd d)))),
      BddAbove {r : ℝ | ∃ I ∈ B, ∃ J ∈ A, r = splitNorm M I J} := by
    intro M A B
    have hfin : BddAbove (Set.range (fun p : Finset (Fin (Wd d)) × Finset (Fin (Wd d)) =>
        splitNorm M p.1 p.2)) := Finite.bddAbove_range _
    refine hfin.mono ?_
    rintro r ⟨I, hI, J, hJ, rfl⟩
    exact ⟨(I, J), rfl⟩
  have hdW : d ≤ Wd d := by
    have h4 : (1 : ℕ) ≤ 4 ^ d := by
      have := pow_pos (by norm_num : (0 : ℕ) < 4) d
      omega
    have h1 : d ≤ 20 * d * 4 ^ d := by
      have h2 := Nat.mul_le_mul (show d ≤ 20 * d by omega) h4
      simpa using h2
    show d ≤ 20 * d * 4 ^ d + 8 * d + 2
    omega
  have hp_le : ∀ l : ℕ, l ≤ L → N.p l ≤ Wd d := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0
      rw [hp_zero]
      exact hdW
    · rw [hp_mid l hpos hl]
  have hp_le_succ : ∀ l : ℕ, l < L → N.p (l + 1) ≤ Wd d := by
    intro l hl
    exact hp_le (l + 1) (by omega)
  have mkBij : ∀ {n : ℕ} (h : n ≤ Wd d) (s : Finset (Fin n)),
      ∃ e : ↥s ≃ ↥(s.image (fun x : Fin n => (⟨(x : ℕ), lt_of_lt_of_le x.2 h⟩ : Fin (Wd d)))),
        ∀ x : ↥s, ((e x).1 : ℕ) = (x.1 : ℕ) := by
    intro n h s
    classical
    let φ : Fin n → Fin (Wd d) := fun x => ⟨(x : ℕ), lt_of_lt_of_le x.2 h⟩
    have hφ : ∀ x : Fin n, ((φ x : Fin (Wd d)) : ℕ) = (x : ℕ) := fun x => rfl
    refine ⟨{ toFun := fun x : ↥s => ⟨φ x.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y : ↥(s.image φ) =>
                ⟨(Finset.mem_image.mp y.2).choose, (Finset.mem_image.mp y.2).choose_spec.1⟩
              left_inv := ?_
              right_inv := ?_ }, ?_⟩
    · intro x
      apply Subtype.ext
      apply Fin.ext
      have hcs := (Finset.mem_image.mp
        (Finset.mem_image.mpr (⟨x.1, x.2, rfl⟩ : ∃ a ∈ s, φ a = φ x.1))).choose_spec.2
      have := congrArg (fun z : Fin (Wd d) => (z : ℕ)) hcs
      simpa [hφ] using this
    · intro y
      apply Subtype.ext
      exact (Finset.mem_image.mp y.2).choose_spec.2
    · intro x
      exact hφ x.1
  have hWd1 : 1 ≤ Wd d := le_trans hd hdW
  have hIbound : ∀ l : ℕ, l ≤ L → N.p (l + 1) ≤ Wd d := by
    intro l hl
    rcases lt_or_eq_of_le hl with h | h
    · exact hp_le (l + 1) (by omega)
    · subst h
      rw [hp_last]
      exact hWd1
  have hJbound : ∀ l : ℕ, l ≤ L → N.p l ≤ Wd d := hp_le
  have hnormid : ∀ (l : ℕ) (hl : l ≤ L) (I : Finset (Fin (N.p (l + 1))))
      (J : Finset (Fin (N.p l))),
      subOpNorm (N.W l) I J = splitNorm (weight ⟨l, Nat.lt_succ_of_le hl⟩)
        (I.image (fun x : Fin (N.p (l + 1)) =>
          (⟨(x : ℕ), lt_of_lt_of_le x.2 (hIbound l hl)⟩ : Fin (Wd d))))
        (J.image (fun x : Fin (N.p l) =>
          (⟨(x : ℕ), lt_of_lt_of_le x.2 (hJbound l hl)⟩ : Fin (Wd d)))) := by
    intro l hl I J
    obtain ⟨e1, e1v⟩ := mkBij (hIbound l hl) I
    obtain ⟨e2, e2v⟩ := mkBij (hJbound l hl) J
    exact statopia_math_node_4212480208_39076fc8
      (Matrix.of (fun (i : ↥I) (j : ↥J) =>
        (N.W l) (i : Fin (N.p (l + 1))) (j : Fin (N.p l))))
      (Matrix.of (fun
        (i : ↥(I.image (fun x : Fin (N.p (l + 1)) =>
          (⟨(x : ℕ), lt_of_lt_of_le x.2 (hIbound l hl)⟩ : Fin (Wd d)))))
        (j : ↥(J.image (fun x : Fin (N.p l) =>
          (⟨(x : ℕ), lt_of_lt_of_le x.2 (hJbound l hl)⟩ : Fin (Wd d))))) =>
        weight ⟨l, Nat.lt_succ_of_le hl⟩ (i : Fin (Wd d)) (j : Fin (Wd d))))
      e1 e2 (by
        intro i j
        have hii : (i.1 : ℕ) < Wd d := e1v i ▸ (e1 i).1.2
        have hjj : (j.1 : ℕ) < Wd d := e2v j ▸ (e2 j).1.2
        have he1 : (e1 i).1 = (⟨(i.1 : ℕ), hii⟩ : Fin (Wd d)) := Fin.ext (e1v i)
        have he2 : (e2 j).1 = (⟨(j.1 : ℕ), hjj⟩ : Fin (Wd d)) := Fin.ext (e2v j)
        simp only [Matrix.of_apply]
        rw [he1, he2]
        exact (hW l hl i.1 j.1 hii hjj).symm)
  have hAdm : ∀ (n : ℕ) (hn : n ≤ L) (I : Finset (Fin (N.p (n + 1)))),
      I ∈ idxFamily (N.W n) (N.b n) →
      (I.image (fun x : Fin (N.p (n + 1)) =>
        (⟨(x : ℕ), lt_of_lt_of_le x.2 (hIbound n hn)⟩ : Fin (Wd d))))
        ∈ admissibleSets (weight ⟨n, Nat.lt_succ_of_le hn⟩) (bias ⟨n, Nat.lt_succ_of_le hn⟩) := by
    intro n hn I hI
    have hcond : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        ¬((∀ k, N.W n i k = - N.W n j k) ∧ N.b n i = - N.b n j) := by
      have hmem := Finset.mem_filter.mp (show I ∈
        (Finset.univ : Finset (Finset (Fin (N.p (n + 1))))).filter
          (fun I => ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
            ¬((∀ k, N.W n i k = - N.W n j k) ∧ N.b n i = - N.b n j)) from hI)
      exact hmem.2
    intro i hi j hj hij
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, hbm, rfl⟩ := Finset.mem_image.mp hj
    have hab : a ≠ b := fun e => hij (by rw [e])
    intro hcon
    apply hcond a ha b hbm hab
    constructor
    · intro k
      have hk : (k : ℕ) < Wd d := lt_of_lt_of_le k.2 (hJbound n hn)
      have e1 : N.W n a k = weight ⟨n, Nat.lt_succ_of_le hn⟩
          (⟨(a : ℕ), lt_of_lt_of_le a.2 (hIbound n hn)⟩ : Fin (Wd d))
          (⟨(k : ℕ), hk⟩ : Fin (Wd d)) :=
        hW n hn a k (lt_of_lt_of_le a.2 (hIbound n hn)) hk
      have e2 : N.W n b k = weight ⟨n, Nat.lt_succ_of_le hn⟩
          (⟨(b : ℕ), lt_of_lt_of_le b.2 (hIbound n hn)⟩ : Fin (Wd d))
          (⟨(k : ℕ), hk⟩ : Fin (Wd d)) :=
        hW n hn b k (lt_of_lt_of_le b.2 (hIbound n hn)) hk
      have hk' := congrFun (show weight ⟨n, Nat.lt_succ_of_le hn⟩
          (⟨(a : ℕ), lt_of_lt_of_le a.2 (hIbound n hn)⟩ : Fin (Wd d))
          = - weight ⟨n, Nat.lt_succ_of_le hn⟩
            (⟨(b : ℕ), lt_of_lt_of_le b.2 (hIbound n hn)⟩ : Fin (Wd d))
          from congrArg Prod.fst hcon) (⟨(k : ℕ), hk⟩ : Fin (Wd d))
      rw [e1, e2]
      exact hk'
    · have hb' := congrArg Prod.snd hcon
      have ea : N.b n a = bias ⟨n, Nat.lt_succ_of_le hn⟩
          (⟨(a : ℕ), lt_of_lt_of_le a.2 (hIbound n hn)⟩ : Fin (Wd d)) :=
        hb n hn a (lt_of_lt_of_le a.2 (hIbound n hn))
      have eb : N.b n b = bias ⟨n, Nat.lt_succ_of_le hn⟩
          (⟨(b : ℕ), lt_of_lt_of_le b.2 (hIbound n hn)⟩ : Fin (Wd d)) :=
        hb n hn b (lt_of_lt_of_le b.2 (hIbound n hn))
      rw [ea, eb]
      simpa using hb'
  have hYmem : ∀ (l : ℕ) (hl : l ≤ L) (J : Finset (Fin (N.p l))), J ∈ N.vertexFam l →
      (J.image (fun x : Fin (N.p l) =>
        (⟨(x : ℕ), lt_of_lt_of_le x.2 (hJbound l hl)⟩ : Fin (Wd d))))
        ∈ Y ⟨l, Nat.lt_succ_of_le hl⟩ := by
    intro l hl J hJ
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0
      have hv0 : N.vertexFam 0 = {Finset.univ} := by
        show (if (0 : ℕ) = L + 1 then {Finset.univ} else N.vertexFamAux 0) = {Finset.univ}
        rw [if_neg (by omega : ¬ ((0 : ℕ) = L + 1))]
        rfl
      have hJ0 : J = Finset.univ := by
        have := hv0 ▸ hJ
        simpa using this
      have hY0 : Y ⟨0, Nat.lt_succ_of_le hl⟩ =
          ({Finset.univ.filter (fun i : Fin (Wd d) => (i : ℕ) < d)} : Set (Finset (Fin (Wd d)))) :=
        hY_zero
      rw [hJ0, hY0, Set.mem_singleton_iff]
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨x, hx⟩
        rw [← hx]
        show ((⟨(x : ℕ), lt_of_lt_of_le x.2 (hJbound 0 hl)⟩ : Fin (Wd d)) : ℕ) < d
        calc ((⟨(x : ℕ), lt_of_lt_of_le x.2 (hJbound 0 hl)⟩ : Fin (Wd d)) : ℕ) = (x : ℕ) := rfl
          _ < N.p 0 := x.2
          _ = d := hp_zero
      · rintro hlt
        refine ⟨(⟨(i : ℕ), ?_⟩ : Fin (N.p 0)), ?_⟩
        · rw [hp_zero]; exact hlt
        · apply Fin.ext
          rfl
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      subst hj
      have hjl : j + 1 < L + 1 := by omega
      have hJidx : J ∈ idxFamily (N.W j) (N.b j) := by
        have hv : N.vertexFam (j + 1) = idxFamily (N.W j) (N.b j) := by
          show (if (j + 1) = L + 1 then {Finset.univ} else N.vertexFamAux (j + 1)) = _
          rw [if_neg (by omega : ¬ ((j + 1) = L + 1))]
          rfl
        rwa [hv] at hJ
      rw [show Y ⟨j + 1, Nat.lt_succ_of_le hl⟩ =
        admissibleSets (weight ⟨j, Nat.lt_of_succ_lt hjl⟩) (bias ⟨j, Nat.lt_of_succ_lt hjl⟩)
        from hY_succ j hjl]
      exact hAdm j (by omega) J hJidx
  have hBmem : ∀ (l : ℕ) (hl : l < L) (I : Finset (Fin (N.p (l + 1)))),
      I ∈ N.vertexFam (l + 1) →
      (I.image (fun x : Fin (N.p (l + 1)) =>
        (⟨(x : ℕ), lt_of_lt_of_le x.2 (hIbound l (le_of_lt hl))⟩ : Fin (Wd d))))
        ∈ admissibleSets (weight ⟨l, Nat.lt_succ_of_le (le_of_lt hl)⟩)
            (bias ⟨l, Nat.lt_succ_of_le (le_of_lt hl)⟩) := by
    intro l hl I hI
    have hIidx : I ∈ idxFamily (N.W l) (N.b l) := by
      have hv : N.vertexFam (l + 1) = idxFamily (N.W l) (N.b l) := by
        show (if (l + 1) = L + 1 then {Finset.univ} else N.vertexFamAux (l + 1)) = _
        rw [if_neg (by omega : ¬ ((l + 1) = L + 1))]
        rfl
      rwa [hv] at hI
    exact hAdm l (le_of_lt hl) I hIidx
  have hBlast : ∀ (I : Finset (Fin (N.p (L + 1)))),
      I ∈ N.vertexFam (L + 1) →
      (I.image (fun x : Fin (N.p (L + 1)) =>
        (⟨(x : ℕ), lt_of_lt_of_le x.2 (hIbound L le_rfl)⟩ : Fin (Wd d))))
        ∈ outSet (Wd d) := by
    intro I hI
    have hvL : N.vertexFam (L + 1) = {Finset.univ} := by
      show (if (L + 1) = L + 1 then {Finset.univ} else N.vertexFamAux (L + 1)) = {Finset.univ}
      rw [if_pos rfl]
    have hIu : I = Finset.univ := by
      have := hvL ▸ hI
      simpa using this
    have hout : (Finset.univ.image (fun x : Fin (N.p (L + 1)) =>
        (⟨(x : ℕ), lt_of_lt_of_le x.2 (hIbound L le_rfl)⟩ : Fin (Wd d))))
        = Finset.univ.filter (fun i : Fin (Wd d) => (i : ℕ) = 0) := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨x, hx⟩
        rw [← hx]
        show (x : ℕ) = 0
        omega
      · rintro h0
        refine ⟨(⟨0, ?_⟩ : Fin (N.p (L + 1))), ?_⟩
        · rw [hp_last]; omega
        · apply Fin.ext
          show (0 : ℕ) = (i : ℕ)
          rw [h0]
    rw [hIu, hout]
    rfl
  have hstepA : ∀ (l : ℕ) (hl : l < L) (I : Finset (Fin (N.p (l + 1)))) (J : Finset (Fin (N.p l))),
      I ∈ N.vertexFam (l + 1) → J ∈ N.vertexFam l →
      subOpNorm (N.W l) I J ≤
        layerNorm (weight ⟨l, Nat.lt_succ_of_lt hl⟩) (Y ⟨l, Nat.lt_succ_of_lt hl⟩)
          (admissibleSets (weight ⟨l, Nat.lt_succ_of_lt hl⟩) (bias ⟨l, Nat.lt_succ_of_lt hl⟩)) := by
    intro l hl I J hI hJ
    rw [hnormid l (le_of_lt hl) I J]
    have hIm := hBmem l hl I hI
    have hJm := hYmem l (le_of_lt hl) J hJ
    exact le_csSup (hBddLayer (weight ⟨l, Nat.lt_succ_of_le (le_of_lt hl)⟩) (Y ⟨l, Nat.lt_succ_of_lt hl⟩)
      (admissibleSets (weight ⟨l, Nat.lt_succ_of_lt hl⟩) (bias ⟨l, Nat.lt_succ_of_lt hl⟩)))
      ⟨_, hIm, _, hJm, rfl⟩
  have hstepL : ∀ (I : Finset (Fin (N.p (L + 1)))) (J : Finset (Fin (N.p L))),
      I ∈ N.vertexFam (L + 1) → J ∈ N.vertexFam L →
      subOpNorm (N.W L) I J ≤
        layerNorm (weight ⟨L, Nat.lt_succ_self L⟩) (Y ⟨L, Nat.lt_succ_self L⟩) (outSet (Wd d)) := by
    intro I J hI hJ
    rw [hnormid L le_rfl I J]
    have hIm := hBlast I hI
    have hJm := hYmem L le_rfl J hJ
    exact le_csSup (hBddLayer (weight ⟨L, Nat.lt_succ_self L⟩) (Y ⟨L, Nat.lt_succ_self L⟩) (outSet (Wd d)))
      ⟨_, hIm, _, hJm, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    refine Real.sSup_le ?_ ?_
    · rintro x ⟨I, hI, J, hJ, rfl⟩
      exact hstepA j hj I J hI hJ
    · refine Real.sSup_nonneg ?_
      rintro x ⟨I, hI, J, hJ, rfl⟩
      exact hSplitNN ⟨j, Nat.lt_succ_of_lt hj⟩ I J
  · refine Real.sSup_le ?_ ?_
    · rintro x ⟨I, hI, J, hJ, rfl⟩
      exact hstepL I J hI hJ
    · refine Real.sSup_nonneg ?_
      rintro x ⟨I, hI, J, hJ, rfl⟩
      exact hSplitNN ⟨L, Nat.lt_succ_self L⟩ I J
  · intro j hj
    refine Real.sSup_nonneg ?_
    rintro x ⟨I, hI, J, hJ, rfl⟩
    exact norm_nonneg _
  /- @proof-region region.target-node.session.11fc8ee719a927ac end -/

end Statlib.Imported

