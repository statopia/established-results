import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.ProvedNodes.Node_878591599_60407021_afb2fecf

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNNRep))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3590259300_333b41f4 : ∀ (D : ℕ) (hD : 1 ≤ D) (Θ : Net D)
    (hin : Θ.dim 0 = 1) (hout : Θ.dim (D + 1) = 1)
    (hwidth : ∀ l, l ≤ D + 1 → Θ.dim l ≤ 3),
    ∃ Ψ : Net D, ∃ (h0 : Ψ.dim 0 = 3) (h3 : Ψ.dim (D + 1) = 3),
      (∀ l, l ≤ D + 1 → Ψ.dim l = 3 * Θ.dim l) ∧
      (∀ l, l ≤ D + 1 → Ψ.dim l ≤ 9) ∧
      (∀ (u : Fin 3 → ℝ) (i : Fin 3),
        (Ψ.eval (fun (j : Fin (Ψ.dim 0)) => u (Fin.cast h0 j)))
            (Fin.cast h3.symm i) =
          (Θ.eval (fun _ : Fin (Θ.dim 0) => u i))
            (Fin.cast hout.symm (0 : Fin 1))) ∧
      (∀ l, l ≤ D → layerNorm Ψ l ≤ layerNorm Θ l) ∧
      rho Ψ ≤ rho Θ := by
  /- @proof-region region.target-node.session.1e680310b155c403 begin -/
  intro D hD Θ hin hout hwidth
  classical
  let Ψ : Net D :=
    { dim := fun l => 3 * Θ.dim l
      W := fun l i j =>
        if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
          Θ.W l (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
        else 0
      b := fun l i => Θ.b l (finProdFinEquiv.symm i).2 }
  have h0 : Ψ.dim 0 = 3 := by
    show 3 * Θ.dim 0 = 3
    rw [hin]
  have h3 : Ψ.dim (D + 1) = 3 := by
    show 3 * Θ.dim (D + 1) = 3
    rw [hout]
  have hΨW : ∀ (l : ℕ) (i : Fin (3 * Θ.dim (l + 1))) (j : Fin (3 * Θ.dim l)),
      Ψ.W l i j = (if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
        Θ.W l (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 else 0) := by
    intro l i j
    rfl
  have hΨb : ∀ (l : ℕ) (i : Fin (3 * Θ.dim (l + 1))),
      Ψ.b l i = Θ.b l (finProdFinEquiv.symm i).2 := by
    intro l i
    rfl
  have hd : ∀ l, l ≤ D → layerNorm Ψ l ≤ layerNorm Θ l := by
    obtain ⟨fib, hfib⟩ : ∃ fib : ∀ (m : ℕ), Finset (Fin (3 * m)) → Fin 3 → Finset (Fin m),
        ∀ (m : ℕ) (S : Finset (Fin (3 * m))) (c : Fin 3) (k : Fin m),
          (k ∈ fib m S c ↔ finProdFinEquiv (c, k) ∈ S) := by
      refine ⟨fun m S c => (S.filter (fun i => (finProdFinEquiv.symm i).1 = c)).image
        (fun i => (finProdFinEquiv.symm i).2), ?_⟩
      intro m S c k
      constructor
      · intro hk
        obtain ⟨i, hi, hik⟩ := Finset.mem_image.mp hk
        rw [Finset.mem_filter] at hi
        obtain ⟨hiS, hi1⟩ := hi
        have hpair : (c, k) = finProdFinEquiv.symm i := by
          rw [← hi1, ← hik]
        have hik' : finProdFinEquiv (c, k) = i := by
          rw [hpair]
          exact Equiv.apply_symm_apply _ _
        rw [hik']
        exact hiS
      · intro hS
        refine Finset.mem_image.mpr ⟨finProdFinEquiv (c, k), ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨hS, by simp⟩
        · simp
    intro l hl
    have hnn : 0 ≤ layerNorm Θ l := by
      refine Real.sSup_nonneg (fun x hx => ?_)
      obtain ⟨I, hI, J, hJ, hx⟩ := hx
      rw [hx]
      exact norm_nonneg _
    refine Real.sSup_le (fun x hx => ?_) hnn
    obtain ⟨I, hI, J, hJ, hx⟩ := hx
    rw [hx]
    have hcast_val : ∀ (d : ℕ → ℕ) (A B : ℕ) (h : A = B) (x : Fin (d A)),
        (h ▸ x).val = x.val := by
      intro d A B h x
      cases h
      rfl
    have hsymm_symm : ∀ (A B : ℕ) (h : A = B), h.symm.symm = h := by
      intro A B h
      cases h
      rfl
    have hcast_round : ∀ (d : ℕ → ℕ) (A B : ℕ) (h : A = B) (X : Finset (Fin (d B))),
        (h ▸ (h.symm ▸ X)) = X := by
      intro d A B h X
      cases h
      rfl
    have hcast_mem : ∀ (d : ℕ → ℕ) (A B : ℕ) (h : A = B)
        (X : Finset (Fin (d B))) (i : Fin (d A)),
        i ∈ (h.symm ▸ X) ↔ (h ▸ i) ∈ X := by
      intro d A B h X i
      cases h
      exact Iff.rfl
    have hvalp : ∀ (n : ℕ) (c : Fin 3) (k : Fin n),
        ((finProdFinEquiv (c, k) : Fin (3 * n))).val = k.val + n * c.val := by
      intro n c k
      rfl
    have hcast_prod : ∀ (d : ℕ → ℕ) (A B : ℕ) (h : A = B) (c : Fin 3) (k : Fin (d A)),
        (h ▸ (finProdFinEquiv (c, k) : Fin (3 * d A))) = finProdFinEquiv (c, h ▸ k) := by
      intro d A B h c k
      apply Fin.ext
      rw [hcast_val (fun j => 3 * d j) A B h, hvalp (d A) c k, hvalp (d B) c (h ▸ k),
        hcast_val d A B h, show d B = d A from congrArg d h.symm]
    have hcast_mem_same : ∀ (d : ℕ → ℕ) (A B : ℕ) (e e' : A = B)
        (T : Finset (Finset (Fin (d A)))) (S : Finset (Fin (d A))),
        (e ▸ S : Finset (Fin (d B))) ∈ (e' ▸ T : Finset (Finset (Fin (d B)))) ↔ S ∈ T := by
      intro d A B e e' T S
      cases e
      cases e'
      exact Iff.rfl
    have hWentry : ∀ (l : ℕ) (c : Fin 3) (k : Fin (Θ.dim (l + 1))) (j : Fin (3 * Θ.dim l)),
        Ψ.W l (finProdFinEquiv (c, k)) j =
          (if c = (finProdFinEquiv.symm j).1 then
            Θ.W l k (finProdFinEquiv.symm j).2 else 0) := by
      intro l c k j
      rw [hΨW]
      simp [Equiv.symm_apply_apply]
    have hBentry : ∀ (l : ℕ) (c : Fin 3) (k : Fin (Θ.dim (l + 1))),
        Ψ.b l (finProdFinEquiv (c, k)) = Θ.b l k := by
      intro l c k
      rw [hΨb]
      simp [Equiv.symm_apply_apply]
    have hfam_int : ∀ (Ξ : Net D) (n : ℕ), n ≠ 0 → n ≠ D + 1 →
        ∀ (e : n - 1 + 1 = n) (S : Finset (Fin (Ξ.dim (n - 1 + 1)))),
        (e ▸ S) ∈ fam Ξ n ↔
          ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            (Ξ.W (n - 1) i, Ξ.b (n - 1) i) ≠ -(Ξ.W (n - 1) j, Ξ.b (n - 1) j) := by
      intro Ξ n hn0 hnD e S
      rw [fam, dif_neg hn0, dif_neg hnD]
      refine Iff.trans (hcast_mem_same Ξ.dim (n - 1 + 1) n e (by omega)
        (admissibleIdx (Ξ.W (n - 1)) (Ξ.b (n - 1))) S) ?_
      simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and]
    have hstep : ∀ (m : ℕ), m + 1 ≠ D + 1 →
        ∀ S : Finset (Fin (3 * Θ.dim (m + 1))), S ∈ fam Ψ (m + 1) →
        ∀ c : Fin 3, fib (Θ.dim (m + 1)) S c ∈ fam Θ (m + 1) := by
      intro m hm S hS c
      have hn0 : m + 1 ≠ 0 := by omega
      have he : m + 1 - 1 + 1 = m + 1 := by omega
      have hS0 : (he ▸ (he.symm ▸ S)) ∈ fam Ψ (m + 1) := by
        rw [hcast_round (fun j => 3 * Θ.dim j) (m + 1 - 1 + 1) (m + 1) he S]
        exact hS
      have hAdm := (hfam_int Ψ (m + 1) hn0 hm he (he.symm ▸ S)).mp hS0
      have key : (he ▸ (he.symm ▸ fib (Θ.dim (m + 1)) S c)) ∈ fam Θ (m + 1) := by
        refine (hfam_int Θ (m + 1) hn0 hm he (he.symm ▸ fib (Θ.dim (m + 1)) S c)).mpr ?_
        intro x hx y hy hxy
        have hxF : (he ▸ x) ∈ fib (Θ.dim (m + 1)) S c :=
          (hcast_mem (fun j => Θ.dim j) (m + 1 - 1 + 1) (m + 1) he
            (fib (Θ.dim (m + 1)) S c) x).mp hx
        have hyF : (he ▸ y) ∈ fib (Θ.dim (m + 1)) S c :=
          (hcast_mem (fun j => Θ.dim j) (m + 1 - 1 + 1) (m + 1) he
            (fib (Θ.dim (m + 1)) S c) y).mp hy
        have hxin : finProdFinEquiv (c, he ▸ x) ∈ S :=
          (hfib (Θ.dim (m + 1)) S c (he ▸ x)).mp hxF
        have hyin : finProdFinEquiv (c, he ▸ y) ∈ S :=
          (hfib (Θ.dim (m + 1)) S c (he ▸ y)).mp hyF
        have hcastx : (he ▸ (finProdFinEquiv (c, x) : Fin (3 * Θ.dim (m + 1 - 1 + 1))))
            = finProdFinEquiv (c, he ▸ x) :=
          hcast_prod (fun j => Θ.dim j) (m + 1 - 1 + 1) (m + 1) he c x
        have hcasty : (he ▸ (finProdFinEquiv (c, y) : Fin (3 * Θ.dim (m + 1 - 1 + 1))))
            = finProdFinEquiv (c, he ▸ y) :=
          hcast_prod (fun j => Θ.dim j) (m + 1 - 1 + 1) (m + 1) he c y
        have hxS0 : finProdFinEquiv (c, x) ∈ (he.symm ▸ S) := by
          refine (hcast_mem (fun j => 3 * Θ.dim j) (m + 1 - 1 + 1) (m + 1) he S
            (finProdFinEquiv (c, x))).mpr ?_
          rw [hcastx]
          exact hxin
        have hyS0 : finProdFinEquiv (c, y) ∈ (he.symm ▸ S) := by
          refine (hcast_mem (fun j => 3 * Θ.dim j) (m + 1 - 1 + 1) (m + 1) he S
            (finProdFinEquiv (c, y))).mpr ?_
          rw [hcasty]
          exact hyin
        have hne : finProdFinEquiv (c, x) ≠ finProdFinEquiv (c, y) := by
          intro hEq
          exact hxy (congrArg Prod.snd (finProdFinEquiv.injective hEq))
        have hopp := hAdm (finProdFinEquiv (c, x)) hxS0 (finProdFinEquiv (c, y)) hyS0 hne
        intro hcon
        apply hopp
        refine Prod.ext ?_ ?_
        · show Ψ.W (m + 1 - 1) (finProdFinEquiv (c, x))
              = -(Ψ.W (m + 1 - 1) (finProdFinEquiv (c, y)))
          funext jj
          show Ψ.W (m + 1 - 1) (finProdFinEquiv (c, x)) jj
              = -(Ψ.W (m + 1 - 1) (finProdFinEquiv (c, y)) jj)
          rw [hWentry, hWentry]
          by_cases hb : c = (finProdFinEquiv.symm jj).1
          · rw [if_pos hb, if_pos hb]
            have hrow : Θ.W (m + 1 - 1) x = -Θ.W (m + 1 - 1) y := congrArg Prod.fst hcon
            simpa using congrFun hrow (finProdFinEquiv.symm jj).2
          · rw [if_neg hb, if_neg hb]
            simp
        · show Ψ.b (m + 1 - 1) (finProdFinEquiv (c, x))
              = -(Ψ.b (m + 1 - 1) (finProdFinEquiv (c, y)))
          rw [hBentry, hBentry]
          exact congrArg Prod.snd hcon
      rwa [hcast_round (fun j => Θ.dim j) (m + 1 - 1 + 1) (m + 1) he
        (fib (Θ.dim (m + 1)) S c)] at key
    have hfamI : ∀ c : Fin 3, fib (Θ.dim (l + 1)) I c ∈ fam Θ (l + 1) := by
      intro c
      by_cases hD1 : l + 1 = D + 1
      · have hΘ1 : fam Θ (l + 1) = {Finset.univ} := by
          rw [fam, dif_neg (by omega : ¬ (l + 1 = 0)), dif_pos hD1]
        have hΨ1 : fam Ψ (l + 1) = {Finset.univ} := by
          rw [fam, dif_neg (by omega : ¬ (l + 1 = 0)), dif_pos hD1]
        have hIu : I = Finset.univ := by
          rw [hΨ1] at hI
          simpa using hI
        rw [hΘ1, Finset.mem_singleton, hIu]
        ext k
        simp [hfib]
      · exact hstep l hD1 I hI c
    have hfamJ : ∀ c : Fin 3, fib (Θ.dim l) J c ∈ fam Θ l := by
      intro c
      rcases Nat.eq_zero_or_pos l with h0 | hpos
      · subst h0
        have hΘ0 : fam Θ 0 = {Finset.univ} := by rw [fam, dif_pos rfl]
        have hΨ0 : fam Ψ 0 = {Finset.univ} := by rw [fam, dif_pos rfl]
        have hJu : J = Finset.univ := by
          rw [hΨ0] at hJ
          simpa using hJ
        rw [hΘ0, Finset.mem_singleton, hJu]
        ext k
        simp [hfib]
      · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
        exact hstep m (by omega) J hJ c
    have hmem : ∀ c : Fin 3,
        subOpNorm (Θ.W l) (fib (Θ.dim (l + 1)) I c) (fib (Θ.dim l) J c) ∈
          {x : ℝ | ∃ I' ∈ fam Θ (l + 1), ∃ J' ∈ fam Θ l, x = subOpNorm (Θ.W l) I' J'} := by
      intro c
      exact ⟨_, hfamI c, _, hfamJ c, rfl⟩
    have hbdd : BddAbove {x : ℝ | ∃ I' ∈ fam Θ (l + 1), ∃ J' ∈ fam Θ l,
        x = subOpNorm (Θ.W l) I' J'} := by
      refine ⟨∑ A ∈ fam Θ (l + 1), ∑ B ∈ fam Θ l, subOpNorm (Θ.W l) A B, ?_⟩
      rintro x ⟨A, hA, B, hB, rfl⟩
      have h1 : subOpNorm (Θ.W l) A B ≤ ∑ B' ∈ fam Θ l, subOpNorm (Θ.W l) A B' :=
        Finset.single_le_sum (f := fun B' => subOpNorm (Θ.W l) A B')
          (fun j _ => norm_nonneg _) hB
      have h2 : (∑ B' ∈ fam Θ l, subOpNorm (Θ.W l) A B') ≤
          ∑ A' ∈ fam Θ (l + 1), ∑ B' ∈ fam Θ l, subOpNorm (Θ.W l) A' B' :=
        Finset.single_le_sum (f := fun A' => ∑ B' ∈ fam Θ l, subOpNorm (Θ.W l) A' B')
          (fun i _ => Finset.sum_nonneg (fun j _ => norm_nonneg _)) hA
      exact le_trans h1 h2
    have hc : ∀ c : Fin 3, subOpNorm (Θ.W l) (fib (Θ.dim (l + 1)) I c)
        (fib (Θ.dim l) J c) ≤ layerNorm Θ l := by
      intro c
      show subOpNorm (Θ.W l) (fib (Θ.dim (l + 1)) I c) (fib (Θ.dim l) J c)
        ≤ sSup {x : ℝ | ∃ I' ∈ fam Θ (l + 1), ∃ J' ∈ fam Θ l, x = subOpNorm (Θ.W l) I' J'}
      exact (Real.isLUB_sSup ⟨_, hmem c⟩ hbdd).1 (hmem c)
    have hfibeq : ∀ (m : ℕ) (S : Finset (Fin (3 * m))) (c : Fin 3),
        fib m S c = (S.filter (fun i => (finProdFinEquiv.symm i).1 = c)).image
          (fun i => (finProdFinEquiv.symm i).2) := by
      intro m S c
      ext k
      rw [hfib]
      constructor
      · intro hS
        exact Finset.mem_image.mpr ⟨finProdFinEquiv (c, k),
          Finset.mem_filter.mpr ⟨hS, by simp⟩, by simp⟩
      · intro hk
        obtain ⟨i, hi, hik⟩ := Finset.mem_image.mp hk
        rw [Finset.mem_filter] at hi
        obtain ⟨hiS, hi1⟩ := hi
        have hpair : (c, k) = finProdFinEquiv.symm i := by
          rw [← hi1, ← hik]
        have hik' : finProdFinEquiv (c, k) = i := by
          rw [hpair]
          exact Equiv.apply_symm_apply _ _
        rw [hik']
        exact hiS
    have hblock : ∀ (L : ℝ), (∀ c : Fin 3, subOpNorm (Θ.W l) (fib (Θ.dim (l + 1)) I c)
        (fib (Θ.dim l) J c) ≤ L) → subOpNorm (Ψ.W l) I J ≤ L := by
      intro L hL
      have hL0 : 0 ≤ L := le_trans (norm_nonneg _) (hL 0)
      have hbd : ∀ (i : Fin (3 * Θ.dim (l + 1))) (j : Fin (3 * Θ.dim l)),
          (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 → Ψ.W l i j = 0 := by
        intro i j hij
        rw [hΨW l i j, if_neg hij]
      have hdiag : ∀ c : Fin 3,
          ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
            (fun (a : ↥((I.filter (fun i => (finProdFinEquiv.symm i).1 = c)).image
                  (fun i => (finProdFinEquiv.symm i).2)))
                 (b : ↥((J.filter (fun j => (finProdFinEquiv.symm j).1 = c)).image
                  (fun j => (finProdFinEquiv.symm j).2))) =>
              Ψ.W l (finProdFinEquiv (c, a)) (finProdFinEquiv (c, b)))‖ ≤ L := by
        intro c
        rw [← hfibeq (Θ.dim (l + 1)) I c, ← hfibeq (Θ.dim l) J c]
        have hfun : (fun (a : ↥(fib (Θ.dim (l + 1)) I c)) (b : ↥(fib (Θ.dim l) J c)) =>
              Ψ.W l (finProdFinEquiv (c, a)) (finProdFinEquiv (c, b)))
            = fun (a : ↥(fib (Θ.dim (l + 1)) I c)) (b : ↥(fib (Θ.dim l) J c)) =>
              Θ.W l a b := by
          funext a b
          rw [hΨW l (finProdFinEquiv (c, a)) (finProdFinEquiv (c, b))]
          simp [Equiv.symm_apply_apply]
        rw [hfun]
        exact hL c
      exact statopia_math_node_878591599_60407021 (Θ.dim (l + 1)) (Θ.dim l) (Ψ.W l) I J L
        hL0 hbd hdiag
    exact hblock _ hc
  refine ⟨Ψ, h0, h3, ?_, ?_, ?_, ?_, ?_⟩
  · intro l _
    rfl
  · intro l hl
    have h := hwidth l hl
    show 3 * Θ.dim l ≤ 9
    omega
  · intro u i
    have hW : ∀ (l : ℕ) (v : Fin (3 * Θ.dim l) → ℝ) (c : Fin 3) (k : Fin (Θ.dim (l + 1))),
        (Ψ.W l).mulVec v (finProdFinEquiv (c, k)) =
          (Θ.W l).mulVec (fun k' => v (finProdFinEquiv (c, k'))) k := by
      intro l v c k
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := Θ.dim l))
        (fun j => Ψ.W l (finProdFinEquiv (c, k)) j * v j)]
      rw [Fintype.sum_prod_type]
      simp only [hΨW, Equiv.symm_apply_apply]
      rw [Fin.sum_univ_three]
      fin_cases c <;> simp
    have haff : ∀ (l : ℕ) (v : Fin (3 * Θ.dim l) → ℝ) (c : Fin 3) (k : Fin (Θ.dim (l + 1))),
        affine Ψ l v (finProdFinEquiv (c, k)) =
          affine Θ l (fun k' => v (finProdFinEquiv (c, k'))) k := by
      intro l v c k
      simp only [affine, Pi.add_apply]
      rw [hW l v c k]
      simp [hΨb, Equiv.symm_apply_apply]
    have hrelu : ∀ (l : ℕ) (v : Fin (3 * Θ.dim l) → ℝ) (c : Fin 3) (k : Fin (Θ.dim l)),
        reluVec v (finProdFinEquiv (c, k)) =
          reluVec (fun k' => v (finProdFinEquiv (c, k'))) k := by
      intro l v c k
      rfl
    have hAux : ∀ (t : ℕ) (v : Fin (3 * Θ.dim 0) → ℝ) (c : Fin 3) (k : Fin (Θ.dim t)),
        evalAux Ψ t v (finProdFinEquiv (c, k)) =
          evalAux Θ t (fun k' => v (finProdFinEquiv (c, k'))) k := by
      intro t
      induction t with
      | zero =>
          intro v c k
          rfl
      | succ t ih =>
          intro v c k
          show reluVec (affine Ψ t (evalAux Ψ t v)) (finProdFinEquiv (c, k)) =
            reluVec (affine Θ t (evalAux Θ t (fun k' => v (finProdFinEquiv (c, k'))))) k
          simp only [reluVec]
          rw [haff t (evalAux Ψ t v) c k]
          have h2 : (fun k' => evalAux Ψ t v (finProdFinEquiv (c, k'))) =
              evalAux Θ t (fun k' => v (finProdFinEquiv (c, k'))) := by
            funext k'
            exact ih v c k'
          rw [h2]
    have hval : ∀ (n : ℕ) (c : Fin 3) (k : Fin n),
        ((finProdFinEquiv (c, k) : Fin (3 * n))).val = k.val + n * c.val := by
      intro n c k
      rfl
    let q : Fin 3 × Fin (Θ.dim (D + 1)) := finProdFinEquiv.symm (Fin.cast h3.symm i)
    have hcast : finProdFinEquiv (q.1, q.2) = Fin.cast h3.symm i :=
      Equiv.apply_symm_apply _ _
    have hkval : q.2.val = 0 := by
      have := q.2.isLt
      omega
    have hmul : ∀ (c : Fin 3), Θ.dim (D + 1) * c.val = c.val := by
      intro c
      rw [hout]
      simp
    have hcval : q.1.val = i.val := by
      have h1 : (finProdFinEquiv (q.1, q.2) : Fin (3 * Θ.dim (D + 1))).val =
          q.2.val + Θ.dim (D + 1) * q.1.val := rfl
      have h2 : (finProdFinEquiv (q.1, q.2) : Fin (3 * Θ.dim (D + 1))).val = i.val := by
        rw [hcast]
        simp
      rw [h1, hkval, hmul q.1] at h2
      simpa using h2
    have hc : q.1 = i := Fin.ext hcval
    have hk : q.2 = Fin.cast hout.symm (0 : Fin 1) := by
      apply Fin.ext
      have hv : (Fin.cast hout.symm (0 : Fin 1)).val = (0 : Fin 1).val := by simp
      rw [hkval, hv]
      simp
    have hv0 : ∀ (j : Fin (Θ.dim 0)), u (Fin.cast h0 (finProdFinEquiv (i, j))) = u i := by
      intro j
      have h1 : (finProdFinEquiv (i, j) : Fin (3 * Θ.dim 0)).val = j.val + Θ.dim 0 * i.val :=
        hval _ i j
      have hj : j.val = 0 := by
        have := j.isLt
        omega
      have h3v : (finProdFinEquiv (i, j) : Fin (3 * Θ.dim 0)).val = i.val := by
        rw [h1, hj, hin]
        simp
      have hcast2 : Fin.cast h0 (finProdFinEquiv (i, j)) = i := by
        apply Fin.ext
        have hv : (Fin.cast h0 (finProdFinEquiv (i, j))).val =
            (finProdFinEquiv (i, j) : Fin (3 * Θ.dim 0)).val := by simp
        rw [hv, h3v]
      rw [hcast2]
    have hmain : affine Ψ D (evalAux Ψ D (fun j => u (Fin.cast h0 j))) (Fin.cast h3.symm i)
        = affine Θ D (evalAux Θ D (fun _ => u i)) (Fin.cast hout.symm 0) := by
      rw [← hcast]
      rw [haff D (evalAux Ψ D (fun j => u (Fin.cast h0 j))) q.1 q.2]
      have hblk : (fun k' => evalAux Ψ D (fun j => u (Fin.cast h0 j)) (finProdFinEquiv (q.1, k')))
          = evalAux Θ D (fun _ => u i) := by
        funext k'
        rw [hAux D (fun j => u (Fin.cast h0 j)) q.1 k']
        have hfun : (fun k'' => (fun (j : Fin (Ψ.dim 0)) => u (Fin.cast h0 j))
              (finProdFinEquiv (q.1, k''))) = (fun _ : Fin (Θ.dim 0) => u i) := by
          funext k''
          show u (Fin.cast h0 (finProdFinEquiv (q.1, k''))) = u i
          rw [hc]
          exact hv0 k''
        rw [hfun]
      rw [hblk, hk]
    exact hmain
  · exact hd
  · show (∏ l ∈ Finset.range (D + 1), layerNorm Ψ l) ≤
      ∏ l ∈ Finset.range (D + 1), layerNorm Θ l
    refine Finset.prod_le_prod (fun i _ => ?_) (fun i hi => ?_)
    · refine Real.sSup_nonneg (fun x hx => ?_)
      obtain ⟨I, hI, J, hJ, hx⟩ := hx
      rw [hx]
      exact norm_nonneg _
    · exact hd i (by
        have h := Finset.mem_range.mp hi
        omega)
  /- @proof-region region.target-node.session.1e680310b155c403 end -/

end Statlib.Imported

