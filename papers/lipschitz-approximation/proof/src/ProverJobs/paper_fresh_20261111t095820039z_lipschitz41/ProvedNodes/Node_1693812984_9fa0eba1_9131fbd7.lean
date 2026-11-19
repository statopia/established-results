import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base

import Mathlib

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

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1693812984_9fa0eba1 : ∀ (d L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L) (N : LNN.FNNRep d L)
    (c : ℝ) (hc : 0 ≤ c),
    ∃ M : LNN.FNNRep d L,
      (∀ x : Fin d → ℝ, M.toFun x = c * N.toFun x) ∧
      M.width = N.width ∧
      M.rho = c * N.rho ∧
      M.rho ≤ max 1 c * N.rho := by
  /- @proof-region region.target-node.session.3dfde583d2914ad8 begin -/
  intro d L hd hL N c hc
  classical
  let M : LNN.FNNRep d L :=
    { p := N.p
      hp_pos := N.hp_pos
      hp_zero := N.hp_zero
      hp_last := N.hp_last
      W := fun l => if l = L then c • N.W l else N.W l
      b := fun l => if l = L then c • N.b l else N.b l }
  have hvfAux : ∀ t ≤ L, M.vertexFamAux t = N.vertexFamAux t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkL
      have hk : k < L := by omega
      have hW : M.W k = N.W k := by simp [M, Nat.ne_of_lt hk]
      have hb : M.b k = N.b k := by simp [M, Nat.ne_of_lt hk]
      simp only [vertexFamAux, hW, hb]
  have hvf : ∀ t ≤ L + 1, M.vertexFam t = N.vertexFam t := by
    intro t ht
    by_cases h : t = L + 1
    · subst h; simp [vertexFam]
    · have htL : t ≤ L := by omega
      simp only [vertexFam]
      rw [if_neg h, if_neg h]
      exact hvfAux t htL
  have hssnp : ∀ l < L, M.ssnpLayer l = N.ssnpLayer l := by
    intro l hl
    have hW : M.W l = N.W l := by simp [M, Nat.ne_of_lt hl]
    have hset : {r : ℝ | ∃ I ∈ M.vertexFam (l + 1), ∃ J ∈ M.vertexFam l,
          r = subOpNorm (M.W l) I J}
        = {r : ℝ | ∃ I ∈ N.vertexFam (l + 1), ∃ J ∈ N.vertexFam l,
          r = subOpNorm (N.W l) I J} := by
      ext r
      constructor
      · rintro ⟨I, hI, J, hJ, rfl⟩
        exact ⟨I, by rw [← hvf (l+1) (by omega)]; exact hI,
               J, by rw [← hvf l (by omega)]; exact hJ, by rw [hW]⟩
      · rintro ⟨I, hI, J, hJ, rfl⟩
        exact ⟨I, by rw [hvf (l+1) (by omega)]; exact hI,
               J, by rw [hvf l (by omega)]; exact hJ, by rw [hW]⟩
    simp only [ssnpLayer, hset]
  have hssnpL : M.ssnpLayer L = c * N.ssnpLayer L := by
    have hsub : ∀ (W : Matrix (Fin (N.p (L+1))) (Fin (N.p L)) ℝ)
        (I : Finset (Fin (N.p (L+1)))) (J : Finset (Fin (N.p L))),
        subOpNorm (c • W) I J = c * subOpNorm W I J := by
      intro W I J
      have hsubm : (c • W).submatrix (fun i : ↥I => (i : Fin (N.p (L+1))))
            (fun j : ↥J => (j : Fin (N.p L)))
          = c • W.submatrix (fun i : ↥I => (i : Fin (N.p (L+1))))
            (fun j : ↥J => (j : Fin (N.p L))) := by
        ext i j
        rfl
      have hlin : Matrix.toEuclideanLin (c • W.submatrix (fun i : ↥I => (i : Fin (N.p (L+1))))
            (fun j : ↥J => (j : Fin (N.p L))))
          = c • Matrix.toEuclideanLin (W.submatrix (fun i : ↥I => (i : Fin (N.p (L+1))))
            (fun j : ↥J => (j : Fin (N.p L)))) := by
        apply LinearMap.ext
        intro v
        rw [LinearMap.smul_apply, Matrix.toEuclideanLin_apply, Matrix.toEuclideanLin_apply,
          Matrix.smul_mulVec, WithLp.toLp_smul]
      unfold subOpNorm
      rw [hsubm, hlin]
      have hCLMeq : LinearMap.toContinuousLinearMap (c • Matrix.toEuclideanLin
            (W.submatrix (fun i : ↥I => (i : Fin (N.p (L+1)))) (fun j : ↥J => (j : Fin (N.p L)))))
          = c • LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
            (W.submatrix (fun i : ↥I => (i : Fin (N.p (L+1)))) (fun j : ↥J => (j : Fin (N.p L))))) := by
        apply ContinuousLinearMap.ext
        intro v
        rw [ContinuousLinearMap.smul_apply]
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply]
      rw [hCLMeq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    have hMtop : M.vertexFam (L+1) = {Finset.univ} := by simp [vertexFam]
    have hNtop : N.vertexFam (L+1) = {Finset.univ} := by simp [vertexFam]
    have hJL : M.vertexFam L = N.vertexFam L := hvf L (by omega)
    have hW : M.W L = c • N.W L := by simp [M]
    have hNss : N.ssnpLayer L
        = sSup {r : ℝ | ∃ J ∈ N.vertexFam L, r = subOpNorm (N.W L) Finset.univ J} := by
      simp only [ssnpLayer]
      congr 1
      ext r
      constructor
      · rintro ⟨I, hI, J, hJ, hr⟩
        rw [hNtop, Finset.mem_singleton] at hI
        subst hI
        exact ⟨J, hJ, hr⟩
      · rintro ⟨J, hJ, hr⟩
        exact ⟨Finset.univ, by simp [hNtop], J, hJ, hr⟩
    have hMss : M.ssnpLayer L
        = sSup {r : ℝ | ∃ J ∈ N.vertexFam L, r = subOpNorm (c • N.W L) Finset.univ J} := by
      simp only [ssnpLayer]
      congr 1
      ext r
      constructor
      · rintro ⟨I, hI, J, hJ, hr⟩
        rw [hMtop, Finset.mem_singleton] at hI
        subst hI
        rw [hJL] at hJ
        rw [hW] at hr
        exact ⟨J, hJ, hr⟩
      · rintro ⟨J, hJ, hr⟩
        exact ⟨Finset.univ, by simp [hMtop], J, by rw [hJL]; exact hJ, by rw [hW]; exact hr⟩
    have hset : {r : ℝ | ∃ J ∈ N.vertexFam L, r = subOpNorm (c • N.W L) Finset.univ J}
        = Set.image (fun y : ℝ => c • y)
            {r : ℝ | ∃ J ∈ N.vertexFam L, r = subOpNorm (N.W L) Finset.univ J} := by
      ext r
      constructor
      · rintro ⟨J, hJ, hr⟩
        exact ⟨subOpNorm (N.W L) Finset.univ J, ⟨J, hJ, rfl⟩,
          by show c • subOpNorm (N.W L) Finset.univ J = r
             rw [smul_eq_mul, ← hsub (N.W L) Finset.univ J]; exact hr.symm⟩
      · rintro ⟨y, hy, hcy⟩
        obtain ⟨J, hJ, rfl⟩ := hy
        exact ⟨J, hJ, by
          rw [← hcy]
          show c • subOpNorm (N.W L) Finset.univ J = subOpNorm (c • N.W L) Finset.univ J
          rw [smul_eq_mul, hsub (N.W L) Finset.univ J]⟩
    calc M.ssnpLayer L
        = sSup {r : ℝ | ∃ J ∈ N.vertexFam L, r = subOpNorm (c • N.W L) Finset.univ J} := hMss
      _ = sSup (Set.image (fun y : ℝ => c • y)
            {r : ℝ | ∃ J ∈ N.vertexFam L, r = subOpNorm (N.W L) Finset.univ J}) := by rw [hset]
      _ = c * sSup {r : ℝ | ∃ J ∈ N.vertexFam L, r = subOpNorm (N.W L) Finset.univ J} := by
            have h := Real.sSup_smul_of_nonneg (a := c) hc
              {r : ℝ | ∃ J ∈ N.vertexFam L, r = subOpNorm (N.W L) Finset.univ J}
            simpa only [smul_eq_mul] using h
      _ = c * N.ssnpLayer L := by rw [← hNss]
  have hprod : (∏ l ∈ Finset.range L, M.ssnpLayer l)
      = ∏ l ∈ Finset.range L, N.ssnpLayer l :=
    Finset.prod_congr rfl (fun l hl => hssnp l (Finset.mem_range.mp hl))
  have hρ : M.rho = c * N.rho := by
    show (∏ l ∈ Finset.range (L+1), M.ssnpLayer l)
      = c * (∏ l ∈ Finset.range (L+1), N.ssnpLayer l)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, hprod, hssnpL]
    ring
  have hssnp_nonneg : ∀ l, 0 ≤ N.ssnpLayer l := by
    intro l
    simp only [ssnpLayer]
    apply Real.sSup_nonneg
    rintro x ⟨I, hI, J, hJ, rfl⟩
    exact norm_nonneg _
  have hNrho_nonneg : 0 ≤ N.rho := by
    show 0 ≤ ∏ l ∈ Finset.range (L+1), N.ssnpLayer l
    exact Finset.prod_nonneg (fun l _ => hssnp_nonneg l)
  have hρle : M.rho ≤ max 1 c * N.rho := by
    rw [hρ]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 c) hNrho_nonneg
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro x
    let x0 : Fin (N.p 0) → ℝ := fun i => x (Fin.cast N.hp_zero i)
    have h_eval : ∀ l ≤ L, M.evalAux x0 l = N.evalAux x0 l := by
      intro l
      induction l with
      | zero => intro _; rfl
      | succ k ih =>
        intro hkL
        have hk : k < L := by omega
        have hW : M.W k = N.W k := by simp [M, Nat.ne_of_lt hk]
        have hb : M.b k = N.b k := by simp [M, Nat.ne_of_lt hk]
        have hik := ih (by omega)
        funext i
        show (M.W k).mulVec (fun j => max (M.evalAux x0 k j) 0) i + M.b k i
          = (N.W k).mulVec (fun j => max (N.evalAux x0 k j) 0) i + N.b k i
        rw [hik, hW, hb]
    have hlast : M.evalAux x0 (L+1) = fun i => c * N.evalAux x0 (L+1) i := by
      funext i
      show (M.W L).mulVec (fun j => max (M.evalAux x0 L j) 0) i + M.b L i
        = c * ((N.W L).mulVec (fun j => max (N.evalAux x0 L j) 0) i + N.b L i)
      rw [h_eval L le_rfl]
      rw [show M.W L = c • N.W L from by simp [M]]
      rw [show M.b L = c • N.b L from by simp [M]]
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      ring
    have hmain := congrFun hlast (Fin.cast N.hp_last.symm (0 : Fin 1))
    show M.evalAux x0 (L+1) (Fin.cast N.hp_last.symm (0 : Fin 1))
      = c * N.evalAux x0 (L+1) (Fin.cast N.hp_last.symm (0 : Fin 1))
    simpa using hmain
  · rfl
  · exact hρ
  · exact hρle
  /- @proof-region region.target-node.session.3dfde583d2914ad8 end -/

end Statlib.Imported

