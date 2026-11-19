import Lean
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Vocabulary
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Base
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.ProvedNodes.Node_2362698737_9478d3da_53f9debf

namespace PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Statlib.Imported
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_666988895_bdf287e6 : ∀ (d k L : ℕ) (hd : 0 < d) (hk : 0 < k)
    (hL : 1 ≤ L) (N : FNNRep k L) (hNpos : ∀ n, n ≤ L + 1 → 0 < N.p n)
    (A : Matrix (Fin k) (Fin d) ℝ) (b : Fin k → ℝ),
    let pf : ℕ → ℕ := fun n => if n = 0 then d else N.p n
    let hpf : ∀ n, pf (n + 1) = N.p (n + 1) := by
      intro n
      dsimp only [pf]
      rw [if_neg (show ¬ (n + 1 = 0) from by omega)]
    let hpf0 : pf 0 = d := by
      dsimp only [pf]
      rw [if_pos rfl]
    let Wf : (n : ℕ) → Matrix (Fin (pf (n + 1))) (Fin (pf n)) ℝ := fun n =>
      match n with
      | 0 => fun (i : Fin (pf (0 + 1))) (j : Fin (pf 0)) =>
          ∑ jj : Fin k,
            (N.W 0) (Fin.cast (hpf 0) i) (Fin.cast N.p_zero.symm jj) * A jj (Fin.cast hpf0 j)
      | (m + 1) => (N.W (m + 1)).submatrix (Fin.cast (hpf (m + 1))) (Fin.cast (hpf m))
    let bf : (n : ℕ) → Fin (pf (n + 1)) → ℝ := fun n =>
      match n with
      | 0 => fun (i : Fin (pf (0 + 1))) =>
          (∑ jj : Fin k,
            (N.W 0) (Fin.cast (hpf 0) i) (Fin.cast N.p_zero.symm jj) * b jj)
            + N.b 0 (Fin.cast (hpf 0) i)
      | (m + 1) => fun (i : Fin (pf (m + 1 + 1))) => N.b (m + 1) (Fin.cast (hpf (m + 1)) i)
    let Nf : FNNRep d L :=
      { p := pf
        p_zero := hpf0
        p_last := by
          rw [hpf L, N.p_last]
        W := Wf
        b := bf }
    Nf.ssnpRho ≤ matOpNorm A * N.ssnpRho := by
  /- @proof-region region.target-node.session.a3ea2da0585a3efb begin -/
  intro d k L hd hk hL N hNpos A b
  intro pf hpf hpf0 Wf bf Nf
  obtain ⟨h_l2NN, h_l2comp, h_bdd, h_opbound, h_submul⟩ :=
    statopia_math_node_2362698737_9478d3da
  let hpf' : ∀ n, pf (n + 1) = N.p (n + 1) := fun n => rfl
  let hpf0' : pf 0 = d := rfl
  let Wf' : (n : ℕ) → Matrix (Fin (pf (n + 1))) (Fin (pf n)) ℝ := fun n =>
    match n with
    | 0 => fun (i : Fin (pf (0 + 1))) (j : Fin (pf 0)) =>
        ∑ jj : Fin k,
          (N.W 0) (Fin.cast (hpf' 0) i) (Fin.cast N.p_zero.symm jj) * A jj (Fin.cast hpf0' j)
    | (m + 1) => (N.W (m + 1)).submatrix (Fin.cast (hpf' (m + 1))) (Fin.cast (hpf' m))
  let bf' : (n : ℕ) → Fin (pf (n + 1)) → ℝ := fun n =>
    match n with
    | 0 => fun (i : Fin (pf (0 + 1))) =>
        (∑ jj : Fin k,
          (N.W 0) (Fin.cast (hpf' 0) i) (Fin.cast N.p_zero.symm jj) * b jj)
          + N.b 0 (Fin.cast (hpf' 0) i)
    | (m + 1) => fun (i : Fin (pf (m + 1 + 1))) => N.b (m + 1) (Fin.cast (hpf' (m + 1)) i)
  let Nf' : FNNRep d L :=
    { p := pf
      p_zero := hpf0'
      p_last := by rw [hpf' L, N.p_last]
      W := Wf'
      b := bf' }
  have hpf_eq : hpf = hpf' := funext (fun n => Subsingleton.elim _ _)
  have hpf0_eq : hpf0 = hpf0' := Subsingleton.elim _ _
  have hWf : Wf = Wf' := by
    funext n
    cases n with
    | zero => dsimp only [Wf, Wf']
    | succ k => dsimp only [Wf, Wf']
  have hbf : bf = bf' := by
    funext n
    cases n with
    | zero => dsimp only [bf, bf']
    | succ k => dsimp only [bf, bf']
  have hNf : Nf = Nf' := by
    dsimp only [Nf, Nf']
  have hReindex : ∀ {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
      (B : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n),
      matOpNorm (B.submatrix (fun i => e₁ i) (fun j => e₂ j)) = matOpNorm B := by
    intro m n m' n' _ _ _ _ B e₁ e₂
    unfold matOpNorm
    congr 1
    ext r
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, hy, hry⟩
      refine ⟨fun i => y (e₂.symm i), ?_, ?_⟩
      · rw [h_l2comp y e₂.symm]; exact hy
      · rw [hry, Matrix.submatrix_mulVec_equiv]
        rw [show ((B.mulVec (y ∘ ⇑e₂.symm)) ∘ (fun i => e₁ i))
              = (fun i => (B.mulVec (y ∘ ⇑e₂.symm)) (e₁ i)) from rfl]
        simp only [h_l2comp (B.mulVec (y ∘ ⇑e₂.symm)) e₁]
        rw [show (y ∘ ⇑e₂.symm) = (fun i => y (e₂.symm i)) from rfl]
    · rintro ⟨x, hx, hrx⟩
      refine ⟨fun j => x (e₂ j), ?_, ?_⟩
      · rw [h_l2comp x e₂]; exact hx
      · rw [hrx, Matrix.submatrix_mulVec_equiv]
        have hc : (fun j => x (e₂ j)) ∘ ⇑e₂.symm = x := by
          funext i; rw [Function.comp_apply, Equiv.apply_symm_apply]
        rw [hc]
        rw [show ((B.mulVec x) ∘ (fun i => e₁ i))
              = (fun i => (B.mulVec x) (e₁ i)) from rfl]
        simp only [h_l2comp (B.mulVec x) e₁]
  have hssnpNN : ∀ {dd LL : ℕ} (net : FNNRep dd LL) (n : ℕ), 0 ≤ net.ssnpNorm n := by
    intro dd LL net n
    apply Real.sSup_nonneg
    intro y hy
    obtain ⟨I, J, hI, hJ, rfl⟩ := hy
    apply Real.sSup_nonneg
    intro r hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact Real.sqrt_nonneg _
  have hOpNN : ∀ {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ), 0 ≤ matOpNorm M := by
    intro m n _ _ M
    apply Real.sSup_nonneg
    intro r hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact Real.sqrt_nonneg _
  have hBdd : ∀ {dd LL : ℕ} (net : FNNRep dd LL) (n : ℕ),
      BddAbove {y : ℝ | ∃ (I : Finset (Fin (net.p (n + 1)))) (J : Finset (Fin (net.p n))),
        I ∈ net.Ifam (n + 1) ∧ J ∈ net.Ifam n ∧
        y = matOpNorm ((net.W n).submatrix
          (fun i : {k // k ∈ I} => i.1) (fun j : {k // k ∈ J} => j.1))} := by
    intro dd LL net n
    refine ⟨∑ I : Finset (Fin (net.p (n + 1))), ∑ J : Finset (Fin (net.p n)),
        matOpNorm ((net.W n).submatrix
          (fun i : {k // k ∈ I} => i.1) (fun j : {k // k ∈ J} => j.1)), ?_⟩
    rintro y ⟨I, J, hI, hJ, rfl⟩
    have h1 : matOpNorm ((net.W n).submatrix
          (fun i : {k // k ∈ I} => i.1) (fun j : {k // k ∈ J} => j.1))
        ≤ ∑ J' : Finset (Fin (net.p n)), matOpNorm ((net.W n).submatrix
          (fun i : {k // k ∈ I} => i.1) (fun j : {k // k ∈ J'} => j.1)) :=
      Finset.single_le_sum (f := fun J' => matOpNorm ((net.W n).submatrix
          (fun i : {k // k ∈ I} => i.1) (fun j : {k // k ∈ J'} => j.1)))
        (fun J' _ => hOpNN _) (Finset.mem_univ J)
    have h2 : (∑ J' : Finset (Fin (net.p n)), matOpNorm ((net.W n).submatrix
          (fun i : {k // k ∈ I} => i.1) (fun j : {k // k ∈ J'} => j.1)))
        ≤ ∑ I' : Finset (Fin (net.p (n + 1))), ∑ J' : Finset (Fin (net.p n)),
            matOpNorm ((net.W n).submatrix
              (fun i : {k // k ∈ I'} => i.1) (fun j : {k // k ∈ J'} => j.1)) :=
      Finset.single_le_sum (f := fun I' => ∑ J' : Finset (Fin (net.p n)),
          matOpNorm ((net.W n).submatrix
            (fun i : {k // k ∈ I'} => i.1) (fun j : {k // k ∈ J'} => j.1)))
        (fun I' _ => Finset.sum_nonneg (fun J' _ => hOpNN _)) (Finset.mem_univ I)
    exact le_trans h1 h2
  have hWf0 : ∀ (i : Fin (pf 1)) (t : Fin (pf 0)),
      Wf' 0 i t = ∑ jj : Fin k, (N.W 0 i) (Fin.cast N.p_zero.symm jj) * A jj t := by
    intro i t
    dsimp only [Wf']
    rw [show Fin.cast (hpf' 0) i = i from Fin.ext rfl,
        show Fin.cast hpf0' t = t from Fin.ext rfl]
  have hbf0 : ∀ (i : Fin (pf 1)),
      bf' 0 i = (∑ jj : Fin k, (N.W 0 i) (Fin.cast N.p_zero.symm jj) * b jj) + N.b 0 i := by
    intro i
    dsimp only [bf']
    rw [show Fin.cast (hpf' 0) i = i from Fin.ext rfl]
  have hIadm0 : Iadm (Wf' 0) (bf' 0) ⊆ Iadm (N.W 0) (N.b 0) := by
    intro I hI i hi j hj hij hEq
    have hEq' : (N.W 0 i, N.b 0 i) = (-(N.W 0 j), -(N.b 0 j)) := hEq
    have hW : N.W 0 i = -(N.W 0 j) := (Prod.ext_iff.mp hEq').1
    have hb : N.b 0 i = -(N.b 0 j) := (Prod.ext_iff.mp hEq').2
    have hWneg : Wf' 0 i = -(Wf' 0 j) := by
      funext t
      change Wf' 0 i t = -(Wf' 0 j t)
      rw [hWf0 i t, hWf0 j t, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro jj _
      rw [congrFun hW (Fin.cast N.p_zero.symm jj), Pi.neg_apply, neg_mul]
    have hsum : (∑ jj : Fin k, (N.W 0 i) (Fin.cast N.p_zero.symm jj) * b jj)
        = -(∑ jj : Fin k, (N.W 0 j) (Fin.cast N.p_zero.symm jj) * b jj) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro jj _
      rw [congrFun hW (Fin.cast N.p_zero.symm jj), Pi.neg_apply, neg_mul]
    have hbfneg : bf' 0 i = -(bf' 0 j) := by
      rw [hbf0 i, hbf0 j, hsum, hb]; ring
    exact hI i hi j hj hij (Prod.ext hWneg hbfneg)
  have hSubUniv : ∀ {α : Type} [Fintype α],
      {x : α // x ∈ (Finset.univ : Finset α)} ≃ α := by
    intro α _
    exact ⟨fun x => x.1, fun x => ⟨x, Finset.mem_univ x⟩,
      fun x => Subtype.ext rfl, fun x => rfl⟩
  have hWf0mul : Wf' 0 =
      (N.W 0).submatrix (id : Fin (N.p 1) → Fin (N.p 1))
        (fun jj : Fin k => Fin.cast N.p_zero.symm jj) * A := by
    ext i t
    rw [Matrix.mul_apply, hWf0 i t]
    rfl
  have key : ∀ n, Nf.ssnpNorm n ≤ (if n = 0 then matOpNorm A else 1) * N.ssnpNorm n := by
    have hIfam1 : Nf'.Ifam (0 + 1) ⊆ N.Ifam (0 + 1) := by
      intro J hJ
      simp only [FNNRep.Ifam] at hJ ⊢
      by_cases hc : 0 < L
      · rw [if_pos hc] at hJ ⊢; exact hIadm0 hJ
      · rw [if_neg hc] at hJ ⊢; exact hJ
    intro n
    rw [hNf]
    rcases Nat.eq_zero_or_pos n with h0 | hp
    · subst h0
      rw [if_pos rfl]
      apply Real.sSup_le
      · rintro y ⟨I, J, hI, hJ, rfl⟩
        have hJuniv : J = Finset.univ := by simpa [FNNRep.Ifam] using hJ
        subst hJuniv
        let V : Matrix (Fin (N.p 1)) (Fin k) ℝ :=
          (N.W 0).submatrix (id : Fin (N.p 1) → Fin (N.p 1))
            (fun jj : Fin k => Fin.cast N.p_zero.symm jj)
        rw [show Nf'.W 0 = Wf' 0 from rfl, hWf0mul]
        change matOpNorm ((V * A).submatrix (fun i : {k // k ∈ I} => i.1)
            (fun j : {j // j ∈ (Finset.univ : Finset (Fin (pf 0)))} => j.1))
            ≤ matOpNorm A * N.ssnpNorm 0
        have hsubmul : (V * A).submatrix (fun i : {k // k ∈ I} => i.1)
              (fun j : {j // j ∈ (Finset.univ : Finset (Fin (pf 0)))} => j.1)
            = (V.submatrix (fun i : {k // k ∈ I} => i.1) id)
              * (A.submatrix id (fun j : {j // j ∈ (Finset.univ : Finset (Fin (pf 0)))} => j.1)) := by
          ext i j
          rfl
        have hAst : matOpNorm (A.submatrix (id : Fin k → Fin k)
              (fun j : {j // j ∈ (Finset.univ : Finset (Fin (pf 0)))} => j.1)) = matOpNorm A :=
          hReindex A (Equiv.refl (Fin k))
            (⟨fun (x : {x : Fin (pf 0) // x ∈ (Finset.univ : Finset (Fin (pf 0)))}) => x.1,
              fun x => ⟨x, Finset.mem_univ x⟩, fun x => Subtype.ext rfl, fun x => rfl⟩ :
              {x : Fin (pf 0) // x ∈ (Finset.univ : Finset (Fin (pf 0)))} ≃ Fin (pf 0))
        let B0 : Matrix {k // k ∈ I} (Fin (N.p 0)) ℝ :=
          (N.W 0).submatrix (fun i : {k // k ∈ I} => i.1) id
        have hNmem : matOpNorm ((N.W 0).submatrix (fun i : {k // k ∈ I} => i.1)
              (fun j : {j // j ∈ (Finset.univ : Finset (Fin (N.p 0)))} => j.1)) ≤ N.ssnpNorm 0 := by
          apply le_csSup (hBdd N 0)
          exact ⟨I, Finset.univ, hIfam1 hI, by simp [FNNRep.Ifam], rfl⟩
        have hBeqN : matOpNorm B0
            = matOpNorm ((N.W 0).submatrix (fun i : {k // k ∈ I} => i.1)
              (fun j : {j // j ∈ (Finset.univ : Finset (Fin (N.p 0)))} => j.1)) :=
          (hReindex B0 (Equiv.refl {k // k ∈ I})
            (⟨fun (x : {x : Fin (N.p 0) // x ∈ (Finset.univ : Finset (Fin (N.p 0)))}) => x.1,
              fun x => ⟨x, Finset.mem_univ x⟩, fun x => Subtype.ext rfl, fun x => rfl⟩ :
              {x : Fin (N.p 0) // x ∈ (Finset.univ : Finset (Fin (N.p 0)))} ≃ Fin (N.p 0))).symm
        have hBeqV : matOpNorm B0
            = matOpNorm (V.submatrix (fun i : {k // k ∈ I} => i.1) id) :=
          (hReindex B0 (Equiv.refl {k // k ∈ I}) (finCongr N.p_zero.symm)).symm
        have hVle : matOpNorm (V.submatrix (fun i : {k // k ∈ I} => i.1) id) ≤ N.ssnpNorm 0 := by
          rw [← hBeqV, hBeqN]; exact hNmem
        calc matOpNorm ((V * A).submatrix (fun i : {k // k ∈ I} => i.1)
              (fun j : {j // j ∈ (Finset.univ : Finset (Fin (pf 0)))} => j.1))
            = matOpNorm ((V.submatrix (fun i : {k // k ∈ I} => i.1) id)
              * (A.submatrix id (fun j : {j // j ∈ (Finset.univ : Finset (Fin (pf 0)))} => j.1))) := by
                rw [hsubmul]
          _ ≤ matOpNorm (V.submatrix (fun i : {k // k ∈ I} => i.1) id)
              * matOpNorm (A.submatrix id (fun j : {j // j ∈ (Finset.univ : Finset (Fin (pf 0)))} => j.1)) :=
                h_submul _ _
          _ = matOpNorm (V.submatrix (fun i : {k // k ∈ I} => i.1) id) * matOpNorm A := by
                rw [hAst]
          _ ≤ N.ssnpNorm 0 * matOpNorm A :=
                mul_le_mul_of_nonneg_right hVle (hOpNN A)
          _ = matOpNorm A * N.ssnpNorm 0 := mul_comm _ _
      · exact mul_nonneg (hOpNN A) (hssnpNN N 0)
    · rw [if_neg (by omega), one_mul]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rcases Nat.eq_zero_or_pos m with hm0 | hmp
      · subst hm0
        unfold FNNRep.ssnpNorm
        apply Real.sSup_le
        · rintro y ⟨I, J, hI, hJ, rfl⟩
          exact le_csSup (hBdd N (0 + 1)) ⟨I, J, hI, hIfam1 hJ, rfl⟩
        · exact hssnpNN N (0 + 1)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        exact le_of_eq (rfl : Nf'.ssnpNorm (k + 1 + 1) = N.ssnpNorm (k + 1 + 1))
  have hnonnegN : ∀ n ∈ Finset.range (L + 1), 0 ≤ N.ssnpNorm n :=
    fun n _ => hssnpNN N n
  have hnonnegNf : ∀ n ∈ Finset.range (L + 1), 0 ≤ Nf.ssnpNorm n :=
    fun n _ => hssnpNN Nf n
  have hprod1 :
      (∏ n ∈ Finset.range (L + 1), (if n = 0 then matOpNorm A else 1)) = matOpNorm A := by
    rw [Finset.prod_eq_single (a := 0)
        (fun b _ hb => if_neg hb) (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
      if_pos rfl]
  calc Nf.ssnpRho
      = ∏ n ∈ Finset.range (L + 1), Nf.ssnpNorm n := by rw [FNNRep.ssnpRho]
    _ ≤ ∏ n ∈ Finset.range (L + 1),
          (if n = 0 then matOpNorm A else 1) * N.ssnpNorm n := by
          apply Finset.prod_le_prod
          · intro n hn; exact hnonnegNf n hn
          · intro n hn; exact key n
    _ = (∏ n ∈ Finset.range (L + 1), (if n = 0 then matOpNorm A else 1)) *
          (∏ n ∈ Finset.range (L + 1), N.ssnpNorm n) := by
          rw [Finset.prod_mul_distrib]
    _ = matOpNorm A * N.ssnpRho := by rw [hprod1, FNNRep.ssnpRho]
  /- @proof-region region.target-node.session.a3ea2da0585a3efb end -/

end Statlib.Imported

