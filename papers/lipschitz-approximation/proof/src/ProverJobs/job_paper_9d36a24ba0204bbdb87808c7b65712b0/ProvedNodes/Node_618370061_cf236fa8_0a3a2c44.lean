import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2215249220_1ea1862c_ccc0a971
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2520867973_7d7a88b7_639faa6e

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_618370061_cf236fa8 : ∀ (P a k : ℕ) (W : Matrix (Fin a) (Fin 2) ℝ) (b : Fin a → ℝ),
    let e : Fin P × Fin a ≃ Fin (P * a) := finProdFinEquiv (m := P) (n := a)
    let A : Matrix (Fin (P * a)) (Fin k) ℝ :=
      fun u j => if (j : ℕ) = 2 * ((e.symm u).1 : ℕ) then W (e.symm u).2 (0 : Fin 2)
        else if (j : ℕ) = 2 * ((e.symm u).1 : ℕ) + 1 then W (e.symm u).2 (1 : Fin 2) else 0
    let cc : Fin (P * a) → ℝ :=
      fun u =>
        (b (e.symm u).2
            + (if 2 * ((e.symm u).1 : ℕ) < k then (0 : ℝ) else W (e.symm u).2 (0 : Fin 2)))
          + (if 2 * ((e.symm u).1 : ℕ) + 1 < k then (0 : ℝ) else W (e.symm u).2 (1 : Fin 2))
    (∀ (I : Finset (Fin (P * a))), I ∈ admissibleIdx A cc → ∀ p : Fin P,
        (Finset.univ.filter (fun i : Fin a => e (p, i) ∈ I)) ∈ admissibleIdx W b) ∧
      (∀ (I0 : Finset (Finset (Fin k))),
        ssnpNorm (admissibleIdx A cc) I0 A ≤
          ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin 2))} W) ∧
      (∀ (PB cB kB : ℕ) (W0 : Matrix (Fin 1) (Fin cB) ℝ) (b0 : Fin 1 → ℝ),
        let e2 : Fin PB × Fin cB ≃ Fin (PB * cB) := finProdFinEquiv (m := PB) (n := cB)
        let L : Matrix (Fin kB) (Fin (PB * cB)) ℝ :=
          fun q u => if ((e2.symm u).1 : ℕ) = (q : ℕ) then W0 0 (e2.symm u).2 else 0
        let d : Fin kB → ℝ := fun q => if (q : ℕ) < PB then b0 0 else (1 : ℝ)
        ∀ (K : Finset (Finset (Fin cB))) (J : Finset (Finset (Fin (PB * cB)))),
          (∀ J' ∈ J, ∀ p : Fin PB,
            (Finset.univ.filter (fun j : Fin cB => e2 (p, j) ∈ J')) ∈ K) →
          ssnpNorm (admissibleIdx L d) J L ≤
            ssnpNorm {(Finset.univ : Finset (Fin 1))} K W0) := by
  /- @proof-region region.target-node.session.2a9c7524659ea323 begin -/
  classical
  have opNorm_nonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ),
      0 ≤ opNormSpectral B := by
    intro ι κ _ _ B
    refine Real.sSup_nonneg ?_
    rintro c ⟨x, hx, rfl⟩
    exact Real.sqrt_nonneg _
  have unit_bound : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 →
      Real.sqrt (∑ i, (∑ j, B i j * x j) ^ 2) ≤ Real.sqrt (∑ i, ∑ j, B i j ^ 2) := by
    intro ι κ _ _ B x hx
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, (∑ j, B i j * x j) ^ 2
        ≤ ∑ i, (∑ j, B i j ^ 2) * (∑ j, x j ^ 2) :=
          Finset.sum_le_sum fun i _ =>
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B i j) (fun j => x j)
      _ = ∑ i, ∑ j, B i j ^ 2 := by simp [hx]
  have opNorm_le_sqrt : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ),
      opNormSpectral B ≤ Real.sqrt (∑ i, ∑ j, B i j ^ 2) := by
    intro ι κ _ _ B
    refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro c ⟨x, hx, rfl⟩
    exact unit_bound B x hx
  have opNorm_bdd : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (B : Matrix ι κ ℝ),
      BddAbove {c : ℝ | ∃ x : κ → ℝ,
        (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i, (∑ j, B i j * x j) ^ 2)} := by
    intro ι κ _ _ B
    exact ⟨Real.sqrt (∑ i, ∑ j, B i j ^ 2),
      by rintro c ⟨x, hx, rfl⟩; exact unit_bound B x hx⟩
  have ssnp_nonneg : ∀ {m n : ℕ} (Irows : Finset (Finset (Fin m)))
      (Jcols : Finset (Finset (Fin n))) (W : Matrix (Fin m) (Fin n) ℝ),
      0 ≤ ssnpNorm Irows Jcols W := by
    intro m n Irows Jcols W
    refine Real.sSup_nonneg ?_
    rintro c ⟨I, hI, J, hJ, rfl⟩
    exact opNorm_nonneg _
  have ssnp_bdd : ∀ {m n : ℕ} (Irows : Finset (Finset (Fin m)))
      (Jcols : Finset (Finset (Fin n))) (W : Matrix (Fin m) (Fin n) ℝ),
      BddAbove {c : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols,
        c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin m))
          (fun j : ↥J => (j : Fin n)))} := by
    intro m n Irows Jcols W
    have hsub : {c : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols,
        c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin m))
          (fun j : ↥J => (j : Fin n)))} ⊆
        ↑((Irows.product Jcols).image (fun q : Finset (Fin m) × Finset (Fin n) =>
          opNormSpectral (W.submatrix (fun i : ↥q.1 => (i : Fin m))
            (fun j : ↥q.2 => (j : Fin n))))) := by
      rintro c ⟨I, hI, J, hJ, rfl⟩
      exact Finset.mem_image.mpr ⟨(I, J), Finset.mem_product.mpr ⟨hI, hJ⟩, rfl⟩
    exact (Set.Finite.subset (Finset.finite_toSet ((Irows.product Jcols).image
      (fun q : Finset (Fin m) × Finset (Fin n) =>
        opNormSpectral (W.submatrix (fun i : ↥q.1 => (i : Fin m))
          (fun j : ↥q.2 => (j : Fin n)))))) hsub).bddAbove
  intro P a k W b
  let A : Matrix (Fin (P * a)) (Fin k) ℝ := fun u j =>
      if (j : ℕ) = 2 * (((finProdFinEquiv (m := P) (n := a)).symm u).1 : ℕ)
        then W (((finProdFinEquiv (m := P) (n := a)).symm u).2) 0
      else if (j : ℕ) = 2 * (((finProdFinEquiv (m := P) (n := a)).symm u).1 : ℕ) + 1
        then W (((finProdFinEquiv (m := P) (n := a)).symm u).2) 1 else 0
  let cc : Fin (P * a) → ℝ := fun u =>
      (b (((finProdFinEquiv (m := P) (n := a)).symm u).2) +
        (if 2 * (((finProdFinEquiv (m := P) (n := a)).symm u).1 : ℕ) < k then 0
          else W (((finProdFinEquiv (m := P) (n := a)).symm u).2) 0)) +
      (if 2 * (((finProdFinEquiv (m := P) (n := a)).symm u).1 : ℕ) + 1 < k then 0
        else W (((finProdFinEquiv (m := P) (n := a)).symm u).2) 1)
  have h1 : ∀ (I : Finset (Fin (P * a))), I ∈ admissibleIdx A cc → ∀ p : Fin P,
        (Finset.univ.filter (fun i : Fin a =>
          (finProdFinEquiv (m := P) (n := a)) (p, i) ∈ I)) ∈ admissibleIdx W b := by
      intro I hI p
      have hIadm : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → (A u, cc u) ≠ -(A v, cc v) := by
        have h := (Finset.mem_filter.mp (by simpa only [admissibleIdx] using hI)).2
        intro u hu v hv huv
        exact h u hu v hv huv
      refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
      intro i hi j hj hij heq
      have hiI : (finProdFinEquiv (m := P) (n := a)) (p, i) ∈ I := (Finset.mem_filter.mp hi).2
      have hjI : (finProdFinEquiv (m := P) (n := a)) (p, j) ∈ I := (Finset.mem_filter.mp hj).2
      have hne : (finProdFinEquiv (m := P) (n := a)) (p, i) ≠
          (finProdFinEquiv (m := P) (n := a)) (p, j) := by
        intro hh
        exact hij (by simpa using (finProdFinEquiv (m := P) (n := a)).injective hh)
      have hW0 : W i 0 = - W j 0 := by simpa using congrFun (congrArg Prod.fst heq) 0
      have hW1 : W i 1 = - W j 1 := by simpa using congrFun (congrArg Prod.fst heq) 1
      have hb : b i = - b j := by simpa using congrArg Prod.snd heq
      refine hIadm _ hiI _ hjI hne ?_
      have hA : A ((finProdFinEquiv (m := P) (n := a)) (p, i)) =
          - A ((finProdFinEquiv (m := P) (n := a)) (p, j)) := by
        funext c
        dsimp only [A]
        simp only [Equiv.symm_apply_apply]
        by_cases h0 : (c : ℕ) = 2 * (p : ℕ)
        · simpa [h0] using hW0
        · by_cases h1' : (c : ℕ) = 2 * (p : ℕ) + 1
          · simpa [h0, h1'] using hW1
          · simp [h0, h1']
      have hcc : cc ((finProdFinEquiv (m := P) (n := a)) (p, i)) =
          - cc ((finProdFinEquiv (m := P) (n := a)) (p, j)) := by
        dsimp only [cc]
        simp only [Equiv.symm_apply_apply]
        by_cases h0 : 2 * (p : ℕ) < k <;> by_cases h1' : 2 * (p : ℕ) + 1 < k <;>
          simp [h0, h1', hb, hW0, hW1] <;> ring
      exact Prod.ext hA hcc
  have hB : ∀ (I0 : Finset (Finset (Fin k))),
        ssnpNorm (admissibleIdx A cc) I0 A ≤
          ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin 2))} W := by
      intro I0
      exact statopia_math_node_2215249220_1ea1862c P a k W b h1 I0
  refine ⟨h1, hB, ?_⟩
  · intro P c0 kk W0 b0 e2 L d K J hKJ
    let eRow : Fin P × Fin 1 ≃ Fin (P * 1) := finProdFinEquiv (m := P) (n := 1)
    let What : Matrix (Fin (P * 1)) (Fin (P * c0)) ℝ := fun u u' =>
      if (eRow.symm u).1 = (e2.symm u').1 then W0 (eRow.symm u).2 (e2.symm u').2 else 0
    let bhat : Fin (P * 1) → ℝ := fun u => b0 (eRow.symm u).2
    have hempty : ∀ {κ : Type} [Fintype κ] (B : Matrix ↥(∅ : Finset (Fin 1)) κ ℝ),
        opNormSpectral B ≤ 0 := by
      intro κ _ B
      refine Real.sSup_le ?_ le_rfl
      rintro c ⟨x, hx, rfl⟩
      have h0 : (∑ i : ↥(∅ : Finset (Fin 1)), (∑ j, B i j * x j) ^ 2) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i _
        exact absurd i.2 (Finset.notMem_empty (i.1))
      rw [h0, Real.sqrt_zero]
    have hsub : ∀ I : Finset (Fin 1), I = ∅ ∨ I = Finset.univ := by
      intro I
      rcases Finset.eq_empty_or_nonempty I with h | ⟨a, ha⟩
      · exact Or.inl h
      · refine Or.inr (Finset.eq_of_subset_of_card_le (Finset.subset_univ I) ?_)
        have h1 : (Finset.univ : Finset (Fin 1)).card = 1 := by simp
        have h2 : 0 < I.card := Finset.card_pos.mpr ⟨a, ha⟩
        omega
    have hstep2 : ssnpNorm (admissibleIdx What bhat) J What ≤
        ssnpNorm (admissibleIdx W0 b0) K W0 :=
      (statopia_math_node_2520867973_7d7a88b7 P 1 c0 W0 b0).2 K J hKJ
    have hstep3 : ssnpNorm (admissibleIdx W0 b0) K W0 ≤
        ssnpNorm ({(Finset.univ : Finset (Fin 1))}) K W0 := by
      refine Real.sSup_le ?_ (ssnp_nonneg ({(Finset.univ : Finset (Fin 1))}) K W0)
      rintro c ⟨I, hI, J', hJ', rfl⟩
      rcases hsub I with hI0 | hIu
      · rw [hI0]
        exact le_trans (hempty _) (ssnp_nonneg ({(Finset.univ : Finset (Fin 1))}) K W0)
      · rw [hIu]
        exact le_csSup (ssnp_bdd ({(Finset.univ : Finset (Fin 1))}) K W0)
          ⟨Finset.univ, by simp, J', hJ', rfl⟩
    refine le_trans (le_trans ?_ hstep2) hstep3
    refine Real.sSup_le ?_ (ssnp_nonneg (admissibleIdx What bhat) J What)
    rintro c ⟨I, hI, J', hJ', rfl⟩
    have hIadm := (Finset.mem_filter.mp (by simpa only [admissibleIdx] using hI)).2
    refine Real.sSup_le ?_ (ssnp_nonneg (admissibleIdx What bhat) J What)
    rintro d' ⟨y, hy, rfl⟩
    have eL : L = fun (q : Fin kk) (u : Fin (P * c0)) =>
        if ((e2.symm u).1 : ℕ) = (q : ℕ) then W0 (0 : Fin 1) (e2.symm u).2 else 0 := rfl
    have ed : d = fun (q : Fin kk) => if (q : ℕ) < P then b0 (0 : Fin 1) else 1 := rfl
    have eWhat : What = fun (u : Fin (P * 1)) (u' : Fin (P * c0)) =>
        if (eRow.symm u).1 = (e2.symm u').1 then
          W0 (eRow.symm u).2 (e2.symm u').2 else 0 := rfl
    have ebhat : bhat = fun (u : Fin (P * 1)) => b0 (eRow.symm u).2 := rfl
    have hrow : ∀ (v : Fin (P * 1)) (q : Fin kk), (q : ℕ) = ((eRow.symm v).1 : ℕ) →
        What v = L q := by
      intro v q hq
      funext u'
      rw [eWhat, eL]
      have h2 : (eRow.symm v).2 = (0 : Fin 1) := Subsingleton.elim _ _
      have hc : ((eRow.symm v).1 = (e2.symm u').1) ↔ (((e2.symm u').1 : ℕ) = (q : ℕ)) := by
        constructor
        · intro hh
          rw [hq, hh]
        · intro hh
          refine Fin.ext ?_
          rw [hq] at hh
          exact hh.symm
      simp only [h2, hc]
    have hdb : ∀ (v : Fin (P * 1)) (q : Fin kk), (q : ℕ) = ((eRow.symm v).1 : ℕ) →
        bhat v = d q := by
      intro v q hq
      have h2 : (eRow.symm v).2 = (0 : Fin 1) := Subsingleton.elim _ _
      have hqP : (q : ℕ) < P := by rw [hq]; exact ((eRow.symm v).1).isLt
      show b0 (eRow.symm v).2 = (if (q : ℕ) < P then b0 (0 : Fin 1) else 1)
      rw [h2, if_pos hqP]
    set I' : Finset (Fin (P * 1)) := Finset.univ.filter (fun v : Fin (P * 1) =>
      ∃ q : Fin kk, (q : ℕ) = ((eRow.symm v).1 : ℕ) ∧ q ∈ I) with hI'def
    have hI'mem : I' ∈ admissibleIdx What bhat := by
      refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
      intro v₁ hv₁ v₂ hv₂ hne heq
      rw [hI'def] at hv₁ hv₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      obtain ⟨q₁, hq₁, hm₁⟩ := hv₁
      obtain ⟨q₂, hq₂, hm₂⟩ := hv₂
      have hWhat₁ : What v₁ = L q₁ := hrow v₁ q₁ hq₁
      have hWhat₂ : What v₂ = L q₂ := hrow v₂ q₂ hq₂
      have hd₁ : bhat v₁ = d q₁ := hdb v₁ q₁ hq₁
      have hd₂ : bhat v₂ = d q₂ := hdb v₂ q₂ hq₂
      have hpair : (L q₁, d q₁) = -(L q₂, d q₂) := by
        rw [← hWhat₁, ← hd₁, ← hWhat₂, ← hd₂]
        exact heq
      have hqq : q₁ ≠ q₂ := by
        intro hhh
        apply hne
        have hv1 : (eRow.symm v₁).1 = (eRow.symm v₂).1 := by
          refine Fin.ext ?_
          rw [← hq₁, ← hq₂, hhh]
        have hv2 : (eRow.symm v₁).2 = (eRow.symm v₂).2 := Subsingleton.elim _ _
        exact eRow.symm.injective (Prod.ext hv1 hv2)
      exact hIadm q₁ hm₁ q₂ hm₂ hqq hpair
    have hsum : ∑ i : ↥I, (∑ j : ↥J', L ↑i ↑j * y j) ^ 2 ≤
        ∑ v : ↥I', (∑ j : ↥J', What ↑v ↑j * y j) ^ 2 := by
      set Jw : Fin (P * 1) → ℝ := fun w => (∑ j : ↥J', What w ↑j * y j) ^ 2 with hJw
      by_cases hP0 : P = 0
      · have hzero : ∀ i : ↥I, (∑ j : ↥J', L ↑i ↑j * y j) = 0 := by
          intro i
          refine Finset.sum_eq_zero (fun j _ => ?_)
          exfalso
          have h3 : ((e2.symm (↑j : Fin (P * c0))).1 : ℕ) < P :=
            ((e2.symm (↑j : Fin (P * c0))).1).isLt
          omega
        rw [Finset.sum_eq_zero (fun i _ => by rw [hzero i]; ring)]
        exact Finset.sum_nonneg (fun v _ => sq_nonneg _)
      · have hPpos : 0 < P := Nat.pos_of_ne_zero hP0
        set dflt : Fin (P * 1) := eRow ((⟨0, hPpos⟩ : Fin P), (0 : Fin 1)) with hdfltm
        set Φ : ↥I → Fin (P * 1) := fun i =>
          if h : ((i : Fin kk) : ℕ) < P then
            eRow ((⟨((i : Fin kk) : ℕ), h⟩ : Fin P), (0 : Fin 1)) else dflt with hΦm
        have hΦi : ∀ (i : ↥I) (h : ((i : Fin kk) : ℕ) < P),
            Φ i = eRow ((⟨((i : Fin kk) : ℕ), h⟩ : Fin P), (0 : Fin 1)) := by
          intro i h
          exact dif_pos h
        have hΦval : ∀ (i : ↥I) (h : ((i : Fin kk) : ℕ) < P),
            ((eRow.symm (Φ i)).1 : ℕ) = ((i : Fin kk) : ℕ) := by
          intro i h
          rw [hΦi i h, Equiv.symm_apply_apply]
        have hterm : ∀ (i : ↥I) (h : ((i : Fin kk) : ℕ) < P),
            (∑ j : ↥J', L ↑i ↑j * y j) ^ 2 = Jw (Φ i) := by
          intro i h
          have hrw : What (Φ i) = L ↑i := by
            rw [hΦi i h]
            exact hrow _ _ (by rw [Equiv.symm_apply_apply])
          rw [hJw]
          show (∑ j : ↥J', L ↑i ↑j * y j) ^ 2 = (∑ j : ↥J', What (Φ i) ↑j * y j) ^ 2
          rw [hrw]
        have hzero : ∀ (i : ↥I), ¬ (((i : Fin kk) : ℕ) < P) →
            (∑ j : ↥J', L ↑i ↑j * y j) = 0 := by
          intro i hi
          have hL0 : L ↑i = 0 := by
            funext u
            have hc : ¬ (((e2.symm u).1 : ℕ) = ((i : Fin kk) : ℕ)) := by
              intro hcc
              exact hi (by rw [← hcc]; exact ((e2.symm u).1).isLt)
            show (if ((e2.symm u).1 : ℕ) = ((i : Fin kk) : ℕ) then
              W0 (0 : Fin 1) (e2.symm u).2 else 0) = 0
            rw [if_neg hc]
          rw [hL0]
          simp
        have hinj : ∀ (i₁ i₂ : ↥I), (((i₁ : Fin kk) : ℕ) < P) → (((i₂ : Fin kk) : ℕ) < P) →
            Φ i₁ = Φ i₂ → i₁ = i₂ := by
          intro i₁ i₂ h₁ h₂ heq
          have hv : ((i₁ : Fin kk) : ℕ) = ((i₂ : Fin kk) : ℕ) := by
            have h3 : eRow ((⟨((i₁ : Fin kk) : ℕ), h₁⟩ : Fin P), (0 : Fin 1)) =
                eRow ((⟨((i₂ : Fin kk) : ℕ), h₂⟩ : Fin P), (0 : Fin 1)) :=
              ((hΦi i₁ h₁).symm.trans heq).trans (hΦi i₂ h₂)
            have h4 : ((⟨((i₁ : Fin kk) : ℕ), h₁⟩ : Fin P), (0 : Fin 1)) =
                ((⟨((i₂ : Fin kk) : ℕ), h₂⟩ : Fin P), (0 : Fin 1)) := eRow.injective h3
            have h5 : (⟨((i₁ : Fin kk) : ℕ), h₁⟩ : Fin P) = ⟨((i₂ : Fin kk) : ℕ), h₂⟩ :=
              congrArg Prod.fst h4
            exact congrArg (fun q : Fin P => (q : ℕ)) h5
          exact Subtype.ext (Fin.ext hv)
        have hmem : ∀ (i : ↥I), (((i : Fin kk) : ℕ) < P) → Φ i ∈ I' := by
          intro i h
          rw [hI'def, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          exact ⟨↑i, (hΦval i h).symm, i.2⟩
        have hattach : ∑ v : ↥I', Jw ↑v = ∑ v ∈ I'.attach, Jw ↑v := by
          rw [Finset.univ_eq_attach]
        have hstepA : ∑ i : ↥I, (∑ j : ↥J', L ↑i ↑j * y j) ^ 2 =
            ∑ i : ↥I, (if ((i : Fin kk) : ℕ) < P then Jw (Φ i) else 0) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hh : ((i : Fin kk) : ℕ) < P
          · rw [if_pos hh]
            exact hterm i hh
          · rw [if_neg hh, hzero i hh]
            ring
        have hstepB : ∑ i : ↥I, (if ((i : Fin kk) : ℕ) < P then Jw (Φ i) else 0) =
            ∑ i ∈ (Finset.univ : Finset ↥I).filter (fun i : ↥I => ((i : Fin kk) : ℕ) < P),
              Jw (Φ i) := by
          rw [Finset.sum_filter]
        have hstepC : ∑ i ∈ (Finset.univ : Finset ↥I).filter
              (fun i : ↥I => ((i : Fin kk) : ℕ) < P), Jw (Φ i) =
            ∑ v ∈ I'.attach, Jw ↑v := by
          refine Finset.sum_bij
            (fun a ha => (⟨Φ a, hmem a (Finset.mem_filter.mp ha).2⟩ : ↥I')) ?_ ?_ ?_ ?_
          · intro a ha
            exact Finset.mem_attach I' ⟨Φ a, hmem a (Finset.mem_filter.mp ha).2⟩
          · intro a₁ ha₁ a₂ ha₂ hEq
            exact hinj a₁ a₂ (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2
              (congrArg Subtype.val hEq)
          · intro b _
            have hb : (↑b : Fin (P * 1)) ∈ (Finset.univ.filter (fun v : Fin (P * 1) =>
                ∃ q : Fin kk, (q : ℕ) = ((eRow.symm v).1 : ℕ) ∧ q ∈ I)) := b.2
            rw [Finset.mem_filter] at hb
            obtain ⟨-, q, hqval, hqmem⟩ := hb
            have hqP : ((q : Fin kk) : ℕ) < P := by
              rw [hqval]
              exact ((eRow.symm (↑b : Fin (P * 1))).1).isLt
            refine ⟨⟨q, hqmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqP⟩, ?_⟩
            refine Subtype.ext ?_
            show Φ ⟨q, hqmem⟩ = (↑b : Fin (P * 1))
            rw [hΦi ⟨q, hqmem⟩ hqP]
            show eRow ((⟨((q : Fin kk) : ℕ), hqP⟩ : Fin P), (0 : Fin 1)) = (↑b : Fin (P * 1))
            have hb2 : (eRow.symm (↑b : Fin (P * 1))).2 = (0 : Fin 1) :=
              Subsingleton.elim _ _
            have hfin : (⟨((q : Fin kk) : ℕ), hqP⟩ : Fin P) =
                (eRow.symm (↑b : Fin (P * 1))).1 := by
              refine Fin.ext ?_
              exact hqval
            rw [hfin, ← hb2, Equiv.apply_symm_apply]
          · intro a ha
            rfl
        rw [hstepA, hstepB, hstepC]
        exact hattach.symm.le
    have hfin : Real.sqrt (∑ v : ↥I', (∑ j : ↥J', What ↑v ↑j * y j) ^ 2) ≤
        ssnpNorm (admissibleIdx What bhat) J What := by
      refine le_trans ?_ (le_csSup (ssnp_bdd (admissibleIdx What bhat) J What)
        ⟨I', hI'mem, J', hJ', rfl⟩)
      exact le_csSup (opNorm_bdd _) ⟨y, hy, rfl⟩
    exact le_trans (Real.sqrt_le_sqrt hsum) hfin
  /- @proof-region region.target-node.session.2a9c7524659ea323 end -/

end Statlib.Imported

