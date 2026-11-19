import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2107152695_e125b1dd_5d101689
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_215083009_e8819513_14d1ddce
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_97128302_b476d2fe_cb7ece69

namespace PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce



open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNP then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNP))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2985195514_dbad8386 : ∀ (D : ℕ) (p : ℕ → ℕ) (w : ℕ)
    (Theta : Representation D p) (hD : 1 ≤ D) (hw : width D p ≤ w)
    (hrho : 0 < rho Theta) (c : ℝ) (hc : 0 < c),
    ∃ Theta' : Representation D p,
      netFun Theta' = netFun Theta ∧
        ∀ j : Fin (D + 1),
          ssnp Theta' j =
            (if j.val = 0 then c else if j.val = D then rho Theta / c else 1) := by
  /- @proof-region region.target-node.session.62696e54777f6e00 begin -/
  intro D p w Theta hD hw hrho c hc
  classical
  let a : ℕ → ℝ := fun n => if h : n < D + 1 then ssnp Theta ⟨n, h⟩ else 1
  let A : ℕ → ℝ := fun k => ∏ i : Fin k, a i.val
  let s : ℕ → ℝ := fun k => if k = 0 ∨ k = D + 1 then 1 else c / A k
  let sig : Fin (D + 1) → ℝ := fun j => s (j.val + 1) / s j.val
  let Theta' : Representation D p :=
    { W := fun j => sig j • Theta.W j
      b := fun j => s (j.val + 1) • Theta.b j }
  have hW' : ∀ j : Fin (D + 1), Theta'.W j = sig j • Theta.W j := fun j => rfl
  have hb' : ∀ j : Fin (D + 1), Theta'.b j = s (j.val + 1) • Theta.b j := fun j => rfl
  have hbase : ∀ (Th : Representation D p) (j : Fin (D + 1)),
      ({v : ℝ | ∃ I ∈ Ifam Th j.succ, ∃ J ∈ Ifam Th j.castSucc,
        v = Statlib.HighDim.MatrixAnalysis.opNorm ((Th.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))} : Set ℝ).Nonempty ∧
      BddAbove {v : ℝ | ∃ I ∈ Ifam Th j.succ, ∃ J ∈ Ifam Th j.castSucc,
        v = Statlib.HighDim.MatrixAnalysis.opNorm ((Th.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))} ∧
      (∀ v ∈ {v : ℝ | ∃ I ∈ Ifam Th j.succ, ∃ J ∈ Ifam Th j.castSucc,
        v = Statlib.HighDim.MatrixAnalysis.opNorm ((Th.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))}, 0 ≤ v) ∧
      ssnp Th j = sSup {v : ℝ | ∃ I ∈ Ifam Th j.succ, ∃ J ∈ Ifam Th j.castSucc,
        v = Statlib.HighDim.MatrixAnalysis.opNorm ((Th.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))} ∧
      0 ≤ ssnp Th j := by
    intro Th j
    exact statopia_math_node_97128302_b476d2fe D p Th j
  have hssnp_pos : ∀ j : Fin (D + 1), 0 < ssnp Theta j := by
    intro j
    rcases lt_or_eq_of_le (hbase Theta j).2.2.2.2 with h | h
    · exact h
    · exfalso
      have hzero : ∏ i : Fin (D + 1), ssnp Theta i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by linarith)
      have hrho0 : rho Theta = 0 := hzero
      linarith
  have ha_eq : ∀ j : Fin (D + 1), a j.val = ssnp Theta j := by
    intro j
    have hlt : j.val < D + 1 := j.isLt
    have hidx : (⟨j.val, hlt⟩ : Fin (D + 1)) = j := Fin.ext rfl
    show (if h : j.val < D + 1 then ssnp Theta ⟨j.val, h⟩ else 1) = ssnp Theta j
    rw [dif_pos hlt, hidx]
  have ha_pos : ∀ n : ℕ, n < D + 1 → 0 < a n := by
    intro n hn
    show 0 < (if h : n < D + 1 then ssnp Theta ⟨n, h⟩ else 1)
    rw [dif_pos hn]
    exact hssnp_pos ⟨n, hn⟩
  have hA_succ : ∀ k : ℕ, A (k + 1) = A k * a k := by
    intro k
    show (∏ i : Fin (k + 1), a i.val) = (∏ i : Fin k, a i.val) * a k
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
  have hA_pos : ∀ k : ℕ, k ≤ D + 1 → 0 < A k := by
    intro k hk
    show 0 < ∏ i : Fin k, a i.val
    exact Finset.prod_pos (fun i _ => ha_pos i.val (by have := i.isLt; omega))
  have hAD1 : A (D + 1) = rho Theta := by
    show (∏ i : Fin (D + 1), a i.val) = rho Theta
    rw [rho]
    exact Finset.prod_congr rfl (fun i _ => ha_eq i)
  have hs0 : s 0 = 1 := by
    show (if 0 = 0 ∨ 0 = D + 1 then (1:ℝ) else c / A 0) = 1
    rw [if_pos (Or.inl rfl)]
  have hsD : s (D + 1) = 1 := by
    show (if D + 1 = 0 ∨ D + 1 = D + 1 then (1:ℝ) else c / A (D + 1)) = 1
    rw [if_pos (Or.inr rfl)]
  have hs_mid : ∀ k : ℕ, 1 ≤ k → k ≤ D → s k = c / A k := by
    intro k h1 h2
    have hne : ¬(k = 0 ∨ k = D + 1) := by omega
    show (if k = 0 ∨ k = D + 1 then (1:ℝ) else c / A k) = c / A k
    rw [if_neg hne]
  have hs_pos : ∀ k : ℕ, k ≤ D + 1 → 0 < s k := by
    intro k hk
    show 0 < (if k = 0 ∨ k = D + 1 then (1:ℝ) else c / A k)
    by_cases h : k = 0 ∨ k = D + 1
    · rw [if_pos h]; norm_num
    · rw [if_neg h]; exact div_pos hc (hA_pos k hk)
  have hsS_pos : ∀ j : Fin (D + 1), 0 < s (j.val + 1) :=
    fun j => hs_pos _ (by have := j.isLt; omega)
  have hσ_pos : ∀ j : Fin (D + 1), 0 < sig j := by
    intro j
    have h1 : j.val + 1 ≤ D + 1 := by have := j.isLt; omega
    have h2 : j.val ≤ D + 1 := by have := j.isLt; omega
    show 0 < s (j.val + 1) / s j.val
    exact div_pos (hs_pos _ h1) (hs_pos _ h2)
  have hsig_mul : ∀ j : Fin (D + 1), sig j * s j.val = s (j.val + 1) := by
    intro j
    have h1 : s j.val ≠ 0 := ne_of_gt (hs_pos _ (by have := j.isLt; omega))
    show s (j.val + 1) / s j.val * s j.val = s (j.val + 1)
    field_simp
  have hsub_smul : ∀ (r n r' n' : ℕ) (M : Matrix (Fin r) (Fin n) ℝ) (e : Fin r' → Fin r)
      (f : Fin n' → Fin n) (t : ℝ), (t • M).submatrix e f = t • (M.submatrix e f) := by
    intro r n r' n' M e f t
    ext i j
    simp [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hop : ∀ (r n : ℕ) (cc : ℝ) (M : Matrix (Fin r) (Fin n) ℝ),
      Statlib.HighDim.MatrixAnalysis.opNorm (cc • M)
        = |cc| * Statlib.HighDim.MatrixAnalysis.opNorm M :=
    fun r n cc M => (statopia_math_node_2107152695_e125b1dd r n M).2.1 cc
  have hpair : ∀ (r n : ℕ) (W : Matrix (Fin r) (Fin n) ℝ) (b : Fin r → ℝ) (σs t : ℝ),
      σs ≠ 0 → t ≠ 0 → ∀ i j : Fin r,
      ((σs • W) i, t • b i) = -((σs • W) j, t • b j) ↔ (W i, b i) = -(W j, b j) := by
    intro r n W b σs t hσ ht i j
    have keyσ : ∀ {ι : Type} (x y : ι → ℝ), σs • x = -(σs • y) ↔ x = -y := by
      intro ι x y
      constructor
      · intro h
        funext k
        have hk := congrFun h k
        simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hk
        have hk' : σs * x k = σs * (-(y k)) := by rw [mul_neg]; exact hk
        rcases mul_eq_mul_left_iff.mp hk' with h' | h'
        · exact h'
        · exact absurd h' hσ
      · intro h
        rw [h, smul_neg]
    have rowi : (σs • W) i = σs • (W i) := by
      ext k; simp [Matrix.smul_apply, smul_eq_mul]
    have rowj : (σs • W) j = σs • (W j) := by
      ext k; simp [Matrix.smul_apply, smul_eq_mul]
    constructor
    · intro h
      have h1 : (σs • W) i = -((σs • W) j) := by simpa using congrArg Prod.fst h
      have h2 : t • b i = -(t • b j) := by simpa using congrArg Prod.snd h
      rw [rowi, rowj] at h1
      have h2' : t * b i = -(t * b j) := by simpa [smul_eq_mul] using h2
      have h2'' : t * b i = t * (-(b j)) := by rw [mul_neg]; exact h2'
      refine Prod.ext ?_ ?_
      · exact (keyσ (W i) (W j)).mp h1
      · rcases mul_eq_mul_left_iff.mp h2'' with h' | h'
        · exact h'
        · exact absurd h' ht
    · intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      have h1' : W i = -(W j) := h1
      have h2' : b i = -(b j) := h2
      rw [rowi, rowj]
      refine Prod.ext ?_ ?_
      · exact (keyσ (W i) (W j)).mpr h1'
      · show t • b i = -(t • b j)
        rw [h2', smul_neg]
  have hIadmiss : ∀ (r n : ℕ) (W : Matrix (Fin r) (Fin n) ℝ) (b : Fin r → ℝ) (σs t : ℝ),
      σs ≠ 0 → t ≠ 0 → Iadmiss (σs • W) (t • b) = Iadmiss W b := by
    intro r n W b σs t hσ ht
    unfold Iadmiss
    apply Finset.filter_congr
    intro I _
    constructor
    · intro h i hi j hj hij hc
      exact h i hi j hj hij ((hpair r n W b σs t hσ ht i j).mpr hc)
    · intro h i hi j hj hij hc
      exact h i hi j hj hij ((hpair r n W b σs t hσ ht i j).mp hc)
  have hIadmiss' : ∀ j : Fin (D + 1),
      Iadmiss (Theta'.W j) (Theta'.b j) = Iadmiss (Theta.W j) (Theta.b j) := by
    intro j
    rw [hW' j, hb' j]
    exact hIadmiss _ _ _ _ _ _ (ne_of_gt (hσ_pos j)) (ne_of_gt (hsS_pos j))
  have hIfamAux : ∀ (k : ℕ) (h : k ≤ D + 1), IfamAux D p Theta' k h = IfamAux D p Theta k h := by
    intro k
    induction k with
    | zero =>
        intro h
        simp only [IfamAux]
    | succ m ih =>
        intro h
        simp only [IfamAux, hIadmiss']
  have hIfam : ∀ k : Fin (D + 2), Ifam Theta' k = Ifam Theta k := by
    intro k
    simp only [Ifam]
    exact hIfamAux k.val _
  have haffine : ∀ (r n : ℕ) (W : Matrix (Fin r) (Fin n) ℝ) (b : Fin r → ℝ) (σs t sv : ℝ),
      σs * sv = t → ∀ z : Fin n → ℝ,
      affineMap (σs • W) (t • b) (sv • z) = t • affineMap W b z := by
    intro r n W b σs t sv h z
    ext i
    simp only [affineMap, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun j _ => by rw [← h]; ring)
  have hrelu : ∀ (t : ℝ), 0 ≤ t → ∀ (q : ℕ) (z : Fin q → ℝ), reluVec (t • z) = t • reluVec z := by
    intro t ht q z
    ext i
    simp only [reluVec, Pi.smul_apply, smul_eq_mul, relu]
    by_cases h : 0 ≤ z i
    · rw [max_eq_left (mul_nonneg ht h), max_eq_left h]
    · have hz : z i ≤ 0 := le_of_lt (lt_of_not_ge h)
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht hz), max_eq_right hz]
      ring
  have hstep : ∀ (Th : Representation D p) (k : Fin (D + 1)) (x : Fin (p 0) → ℝ),
      netFunAux D p Th k.succ x = if k.val + 1 = D + 1 then
        affineMap (Th.W k) (Th.b k) (netFunAux D p Th k.castSucc x)
      else reluVec (affineMap (Th.W k) (Th.b k) (netFunAux D p Th k.castSucc x)) := by
    intro Th k x
    rfl
  have hstep0 : ∀ (Th : Representation D p) (x : Fin (p 0) → ℝ),
      netFunAux D p Th (0 : Fin (D + 2)) x = x := by
    intro Th x
    rfl
  have hnet_aux : ∀ (i : Fin (D + 2)) (x : Fin (p 0) → ℝ),
      netFunAux D p Theta' i x = s i.val • netFunAux D p Theta i x := by
    intro i
    refine Fin.induction ?_ ?_ i
    · intro x
      rw [hstep0 Theta' x, hstep0 Theta x]
      have hs : s ((0 : Fin (D + 2)).val) = 1 := by
        have h0z : ((0 : Fin (D + 2))).val = 0 := by simp
        rw [h0z, hs0]
      rw [hs, one_smul]
    · intro k ih x
      rw [hstep Theta' k x, hstep Theta k x, ih x]
      have hcast : s ((k.castSucc : Fin (D + 2)).val) = s k.val := rfl
      have hsucc : s ((k.succ : Fin (D + 2)).val) = s (k.val + 1) := rfl
      rw [hcast, hsucc]
      rw [hW' k, hb' k, haffine _ _ _ _ _ _ _ (hsig_mul k)]
      by_cases hk : k.val + 1 = D + 1
      · rw [if_pos hk, if_pos hk]
      · rw [if_neg hk, if_neg hk]
        exact hrelu _ (le_of_lt (hsS_pos k)) _ _
  have hSΘ : ∀ j : Fin (D + 1), ssnp Theta j = sSup {v : ℝ | ∃ I ∈ Ifam Theta j.succ,
      ∃ J ∈ Ifam Theta j.castSucc,
      v = Statlib.HighDim.MatrixAnalysis.opNorm ((Theta.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))} :=
    fun j => (hbase Theta j).2.2.2.1
  have hSΘ' : ∀ j : Fin (D + 1), ssnp Theta' j = sSup {v : ℝ | ∃ I ∈ Ifam Theta' j.succ,
      ∃ J ∈ Ifam Theta' j.castSucc,
      v = Statlib.HighDim.MatrixAnalysis.opNorm ((Theta'.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))} :=
    fun j => (hbase Theta' j).2.2.2.1
  have hssnp : ∀ j : Fin (D + 1), ssnp Theta' j = sig j * ssnp Theta j := by
    intro j
    rw [hSΘ' j, hSΘ j]
    have hS : ({v : ℝ | ∃ I ∈ Ifam Theta' j.succ, ∃ J ∈ Ifam Theta' j.castSucc,
        v = Statlib.HighDim.MatrixAnalysis.opNorm ((Theta'.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))} : Set ℝ)
        = {y : ℝ | ∃ x ∈ ({v : ℝ | ∃ I ∈ Ifam Theta j.succ, ∃ J ∈ Ifam Theta j.castSucc,
        v = Statlib.HighDim.MatrixAnalysis.opNorm ((Theta.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))} : Set ℝ),
        y = sig j * x} := by
      ext v
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨I, hI, J, hJ, hv⟩
        refine ⟨Statlib.HighDim.MatrixAnalysis.opNorm ((Theta.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)),
          ⟨I, ?_, J, ?_, rfl⟩, ?_⟩
        · rw [← hIfam j.succ]; exact hI
        · rw [← hIfam j.castSucc]; exact hJ
        · rw [hv, hW' j, hsub_smul, hop, abs_of_pos (hσ_pos j)]
      · rintro ⟨x, ⟨I, hI, J, hJ, hx⟩, rfl⟩
        refine ⟨I, ?_, J, ?_, ?_⟩
        · rw [hIfam j.succ]; exact hI
        · rw [hIfam j.castSucc]; exact hJ
        · rw [hW' j, hsub_smul, hop, abs_of_pos (hσ_pos j), hx]
    rw [hS]
    exact statopia_math_node_215083009_e8819513 _ (hbase Theta j).2.1 (sig j) (hσ_pos j)
  have hfinal : ∀ j : Fin (D + 1), sig j * ssnp Theta j =
      (if j.val = 0 then c else if j.val = D then rho Theta / c else 1) := by
    intro j
    rw [← ha_eq j]
    by_cases h0 : j.val = 0
    · rw [if_pos h0]
      have hA0 : A 0 = 1 := by
        show (∏ i : Fin 0, a i.val) = 1
        simp
      have hA1 : A 1 = a 0 := by
        have hh := hA_succ 0
        rw [hA0, one_mul] at hh
        simpa using hh
      have hs1 : s 1 = c / A 1 := hs_mid 1 (by norm_num) (by omega)
      have hsigj : sig j = c / a 0 := by
        show s (j.val + 1) / s j.val = c / a 0
        rw [h0]
        show s 1 / s 0 = c / a 0
        rw [hs1, hA1, hs0, div_one]
      have hane : a 0 ≠ 0 := ne_of_gt (ha_pos 0 (by omega))
      calc sig j * a j.val = (c / a 0) * a 0 := by rw [hsigj, h0]
        _ = c := by field_simp
    · rw [if_neg h0]
      by_cases hD' : j.val = D
      · rw [if_pos hD']
        have hAD : A (D + 1) = A D * a D := hA_succ D
        have hsm : s D = c / A D := hs_mid D (by omega) (by omega)
        have hsigj : sig j = 1 / (c / A D) := by
          show s (j.val + 1) / s j.val = 1 / (c / A D)
          rw [hD']
          show s (D + 1) / s D = 1 / (c / A D)
          rw [hsD, hsm]
        have hADne : A D ≠ 0 := ne_of_gt (hA_pos D (by omega))
        have hcne : c ≠ 0 := ne_of_gt hc
        calc sig j * a j.val = (1 / (c / A D)) * a D := by rw [hsigj, hD']
          _ = rho Theta / c := by
                rw [← hAD1, hAD]
                field_simp
      · rw [if_neg hD']
        have hj1 : 1 ≤ j.val := by omega
        have hjlt : j.val ≤ D := by have := j.isLt; omega
        have hjD2 : j.val + 1 ≤ D := by omega
        have hs_j : s j.val = c / A j.val := hs_mid j.val hj1 hjlt
        have hs_j1 : s (j.val + 1) = c / A (j.val + 1) := hs_mid (j.val + 1) (by omega) hjD2
        have hAs : A (j.val + 1) = A j.val * a j.val := hA_succ j.val
        have hsigj : sig j = (c / A (j.val + 1)) / (c / A j.val) := by
          show s (j.val + 1) / s j.val = (c / A (j.val + 1)) / (c / A j.val)
          rw [hs_j1, hs_j]
        have hAne : A j.val ≠ 0 := ne_of_gt (hA_pos j.val (by omega))
        have hcne : c ≠ 0 := ne_of_gt hc
        have hane : a j.val ≠ 0 := ne_of_gt (ha_pos j.val j.isLt)
        have hAane : A j.val * a j.val ≠ 0 := mul_ne_zero hAne hane
        calc sig j * a j.val = ((c / A (j.val + 1)) / (c / A j.val)) * a j.val := by rw [hsigj]
          _ = 1 := by
                rw [hAs]
                field_simp
  refine ⟨Theta', ?_, ?_⟩
  · funext x
    show netFunAux D p Theta' (Fin.last (D + 1)) x = netFunAux D p Theta (Fin.last (D + 1)) x
    have hsl : s ((Fin.last (D + 1)).val) = 1 := by
      rw [Fin.val_last, hsD]
    rw [hnet_aux (Fin.last (D + 1)) x, hsl, one_smul]
  · intro j
    rw [hssnp j, hfinal j]
  /- @proof-region region.target-node.session.62696e54777f6e00 end -/

end Statlib.Imported

