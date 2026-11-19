import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ExternalNodes.Node_abc8fbdb877f4aa7ba16
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ExternalNodes.Node_9c464b8affcf4f359765

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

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
theorem statopia_math_node_2458608351_cad156b5 : ∀ (k : ℕ) (hk : 2 ≤ k) (D : ℕ) (hD : 1 ≤ D),
    ∃ φ : (Fin k → ℝ) → ℝ,
      InSSNNClass k (md k * Dd k D) (10 * k)
        ((6 * Real.sqrt (2 * Real.exp 1)) ^ (md k)) φ ∧
        ∀ x ∈ unitCube k,
          |φ x - ∏ j : Fin k, x j| ≤
            9 * ((2.1 : ℝ) ^ (md k) - 1) * (2 : ℝ) ^ (-(2 * (D : ℤ))) := by
  /- @proof-region region.target-node.session.6eeb292424f9e1b0 begin -/
  intro k hk D hD
  classical
  have hDd : 1 ≤ Dd k D := by
    have h : D ≤ Dd k D := by
      unfold Dd
      omega
    omega
  have hmonoClass : ∀ (D' W' : ℕ) (G G' : ℝ) (f : (Fin k → ℝ) → ℝ),
      InSSNNClass k D' W' G f → G ≤ G' → InSSNNClass k D' W' G' f := by
    rintro D' W' G G' f ⟨Θ, hd, hin, hout, hw, hρ, hev⟩ hGG
    exact ⟨Θ, hd, hin, hout, hw, le_trans hρ hGG, hev⟩
  have hm : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k = md k := by
    have hk0 : 0 < k := by omega
    have hk1 : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk0
    have hlt : (1:ℝ) < 2 := by norm_num
    unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf md
    refine Nat.le_antisymm ?_ ?_
    · rw [Nat.ceil_le]
      have hkpow : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num : 1 < 2) k
      have hle' : (k:ℝ) ≤ (2:ℝ) ^ ((Nat.clog 2 k : ℕ) : ℝ) := by
        have h2 : (k:ℝ) ≤ ((2 ^ Nat.clog 2 k : ℕ) : ℝ) := by exact_mod_cast hkpow
        simpa using h2
      exact (Real.logb_le_iff_le_rpow hlt hk1).mpr hle'
    · rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
      have hlog : Real.logb 2 (k:ℝ) ≤ ((⌈Real.logb 2 (k:ℝ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have hkm : (k:ℝ) ≤ (2:ℝ) ^ ((⌈Real.logb 2 (k:ℝ)⌉₊ : ℕ) : ℝ) :=
        (Real.logb_le_iff_le_rpow hlt hk1).mp hlog
      rw [Real.rpow_natCast] at hkm
      exact_mod_cast hkm
  have hbridge : ∀ (H W : ℕ) (G : ℝ) (φ : (Fin k → ℝ) → ℝ),
      PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.SSNN H W k G φ →
        InSSNNClass k H W G φ := by
    intro H W G φ h
    obtain ⟨N, h0, h1, hFNN, hrho, hfun⟩ := h
    obtain ⟨-, hwidth, -⟩ := hFNN
    set wt : (j : ℕ) → Matrix (Fin (N.dims (j + 1))) (Fin (N.dims j)) ℝ :=
      fun j => if hj : j < H + 1 then N.W ⟨j, hj⟩ else 0 with hwt
    set bt : (j : ℕ) → Fin (N.dims (j + 1)) → ℝ :=
      fun j => if hj : j < H + 1 then N.b ⟨j, hj⟩ else 0 with hbt
    refine ⟨⟨H, N.dims, wt, bt⟩, rfl, h0, h1, hwidth, ?_, ?_⟩
    · have hrows : ∀ (j : ℕ) (hj : j ≤ H),
          admSet ⟨H, N.dims, wt, bt⟩ (j + 1) =
            PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows N j hj := by
        intro j hj
        have hj' : j < H + 1 := by omega
        ext I
        by_cases h : j = H
        · simp only [admSet, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows,
            h, ite_true, dif_pos, Set.mem_setOf_eq, Set.mem_singleton_iff]
        · simp only [admSet, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows,
            h, ite_false, Set.mem_setOf_eq,
            PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.admissible,
            rowPair, hwt, hbt, dif_pos hj']
          simp only [dif_neg (show ¬False from fun x => x), Set.mem_setOf_eq]
      have hcols : ∀ (j : ℕ) (hj : j ≤ H),
          admSet ⟨H, N.dims, wt, bt⟩ j =
            PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols N j hj := by
        intro j hj
        cases j with
        | zero =>
          ext I
          simp only [admSet, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols,
            Set.mem_setOf_eq, Set.mem_singleton_iff]
        | succ k =>
          have hkH : k ≠ H := by omega
          have hk' : k < H + 1 := by omega
          ext I
          simp only [admSet, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols,
            hkH, ite_false, Set.mem_setOf_eq,
            PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.admissible,
            rowPair, hwt, hbt, dif_pos hk']
      have hfac : ∀ (j : ℕ) (hj : j ≤ H),
          ssnpFactor ⟨H, N.dims, wt, bt⟩ j =
            PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N ⟨j, by omega⟩ := by
        intro j hj
        have hje : j < H + 1 := by omega
        have hR := hrows j hj
        have hC := hcols j hj
        have hsub : ∀ (I : Finset (Fin (N.dims (j + 1)))) (J : Finset (Fin (N.dims j))),
            submatrixNorm (wt j) I J =
              PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
                ((N.W ⟨j, hje⟩).submatrix (fun (i : ↥I) => ↑i) (fun (q : ↥J) => ↑q)) := by
          intro I J
          have hwtj : wt j = N.W ⟨j, hje⟩ := by
            simp only [hwt, dif_pos hje]
          rw [submatrixNorm, hwtj]
          by_cases hIJ : I.Nonempty ∧ J.Nonempty
          · rw [if_pos hIJ]
            have hmat : ((fun (i : ↥I) (j' : ↥J) => N.W ⟨j, hje⟩ i j') : Matrix ↥I ↥J ℝ)
                = (N.W ⟨j, hje⟩).submatrix (fun (i : ↥I) => ↑i) (fun (q : ↥J) => ↑q) := by
              ext i j'
              simp [Matrix.submatrix]
            rw [hmat]
            simp only [matOpNorm,
              PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm]
          · rw [if_neg hIJ]
            symm
            simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm]
            rcases not_and_or.mp hIJ with hI | hJ
            · have hIf : ∀ x, x ∉ I := fun x hx => hI ⟨x, hx⟩
              have hz : LinearMap.toContinuousLinearMap
                  (Matrix.toEuclideanLin ((N.W ⟨j, hje⟩).submatrix (fun (i : ↥I) => ↑i) (fun (q : ↥J) => ↑q))) = 0 := by
                ext y i
                exact absurd i.2 (hIf i.1)
              rw [hz]
              simp
            · have hJf : ∀ x, x ∉ J := fun x hx => hJ ⟨x, hx⟩
              have hz : LinearMap.toContinuousLinearMap
                  (Matrix.toEuclideanLin ((N.W ⟨j, hje⟩).submatrix (fun (i : ↥I) => ↑i) (fun (q : ↥J) => ↑q))) = 0 := by
                ext y i
                have hy : y = 0 := by
                  ext jj
                  exact absurd jj.2 (hJf jj.1)
                rw [hy]
                simp
              rw [hz]
              simp
        simp only [ssnpFactor,
          PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt]
        congr 1
        ext c
        constructor
        · rintro ⟨I, J, hI, hJ, rfl⟩
          exact ⟨I, by rw [← hR]; exact hI, J, by rw [← hC]; exact hJ, hsub I J⟩
        · rintro ⟨I, hI, J, hJ, rfl⟩
          exact ⟨I, J, by rw [hR]; exact hI, by rw [hC]; exact hJ, (hsub I J).symm⟩
      have hprod : SSNN.splitNormProduct ⟨H, N.dims, wt, bt⟩ =
          PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho N := by
        set f : ℕ → ℝ := fun j => if h : j < H + 1 then
          PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N ⟨j, h⟩
          else 0 with hf
        have hL : SSNN.splitNormProduct ⟨H, N.dims, wt, bt⟩
            = ∏ j ∈ Finset.range (H + 1), f j := by
          simp only [SSNN.splitNormProduct]
          refine Finset.prod_congr rfl ?_
          intro j hj
          have hj' : j < H + 1 := Finset.mem_range.mp hj
          rw [hfac j (by omega)]
          simp only [hf, dif_pos hj']
        have hR : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho N
            = ∏ j ∈ Finset.range (H + 1), f j := by
          simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho]
          have hR1 : (∏ t : Fin (H + 1),
              PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N t)
              = ∏ t : Fin (H + 1), f ↑t := by
            refine Finset.prod_congr rfl ?_
            intro t _
            simp only [hf, dif_pos t.isLt]
          rw [hR1]
          simpa using Fin.prod_univ_eq_prod_range f (H + 1)
        rw [hL, hR]
      rw [hprod]
      exact hrho
    · intro x
      have hcast : ∀ (n : ℕ) (h : N.dims 0 = n) (z : Fin n → ℝ),
          (Eq.rec (motive := fun t _ => Fin t → ℝ) z h.symm : Fin (N.dims 0) → ℝ)
            = fun i => z (Fin.cast h i) := by
        intro n h z
        cases h
        rfl
      have hcmp : ∀ (j : ℕ) (hj : j ≤ H + 1) (y : Fin (N.dims 0) → ℝ),
          PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux N j hj y
            = evalAux ⟨H, N.dims, wt, bt⟩ j y := by
        intro j
        induction j with
        | zero =>
          intro hj y
          simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux,
            evalAux]
        | succ t ih =>
          intro hj y
          have ht : t < H + 1 := by omega
          have hprev : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux N t (by omega) y
              = evalAux ⟨H, N.dims, wt, bt⟩ t y := ih (by omega) y
          simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux,
            evalAux, hprev]
          by_cases hc : t + 1 = H + 1
          · have hnot : ¬ t < H := by omega
            simp only [hc, if_true, hnot, if_false, hwt, hbt, dif_pos ht,
              PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.layerMap,
              Matrix.mulVec, dotProduct]
          · have hlt : t < H := by omega
            simp only [hc, if_false, hlt, if_true, hwt, hbt, dif_pos ht,
              PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.layerMap,
              Matrix.mulVec, dotProduct]
      have hcmpH := hcmp (H + 1) (by omega) (fun i => x (Fin.cast h0 i))
      rw [hfun x]
      simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalScalar,
        eval]
      rw [hcast k h0 x, hcmpH]
      rfl
  obtain ⟨φ, hSSNN, hbddφ, hzφ, hsup⟩ :=
    (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.paper_d74d92e956af485fba4679cc0a460516 k (Dd k D) hk hDd).2 (Dd k D) hDd
  refine ⟨φ, ?_, ?_⟩
  · have h1 := hbridge (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k * Dd k D) (10 * k)
      ((3 * Real.sqrt (2 * Real.exp 1)) ^ (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k)) φ hSSNN
    rw [hm] at h1
    refine hmonoClass _ _ _ _ _ h1 ?_
    have h3 : (3 * Real.sqrt (2 * Real.exp 1)) ≤ (6 * Real.sqrt (2 * Real.exp 1)) := by
      have h : (0:ℝ) ≤ Real.sqrt (2 * Real.exp 1) := by positivity
      linarith
    exact pow_le_pow_left₀ (by positivity) h3 (md k)
  · intro x hx
    have hx' : ∀ j, x j ∈ Set.Icc (0:ℝ) 1 := by
      simpa [unitCube] using hx
    have hxI : x ∈ Set.Icc (0 : Fin k → ℝ) 1 := by
      rw [Set.mem_Icc]
      exact ⟨fun j => (Set.mem_Icc.mp (hx' j)).1, fun j => (Set.mem_Icc.mp (hx' j)).2⟩
    have hmd1 : 1 ≤ md k := by
      have hkpow : k ≤ 2 ^ md k := by
        have h := Nat.le_pow_clog (by norm_num : 1 < 2) k
        simpa [md] using h
      by_contra hc
      have h0 : md k = 0 := by omega
      rw [h0] at hkpow
      simp at hkpow
      omega
    have hpt : ∀ y : Fin k → ℝ, y ∈ Set.Icc (0 : Fin k → ℝ) 1 → ∀ j, y j ∈ Set.Icc (0:ℝ) 1 := by
      intro y hy j
      refine Set.mem_Icc.mpr ⟨?_, ?_⟩
      · simpa using (Set.mem_Icc.mp hy).1 j
      · simpa using (Set.mem_Icc.mp hy).2 j
    have hprod : ∀ y : Fin k → ℝ, y ∈ Set.Icc (0 : Fin k → ℝ) 1 →
        (0:ℝ) ≤ ∏ j : Fin k, y j ∧ ∏ j : Fin k, y j ≤ 1 := by
      intro y hy
      have hp := hpt y hy
      refine ⟨?_, ?_⟩
      · exact Finset.prod_nonneg (fun j _ => (Set.mem_Icc.mp (hp j)).1)
      · have h := Finset.prod_le_prod (s := Finset.univ) (f := fun j : Fin k => y j)
            (g := fun _ => (1:ℝ)) (fun j _ => (Set.mem_Icc.mp (hp j)).1)
            (fun j _ => (Set.mem_Icc.mp (hp j)).2)
        simpa using h
    have habs : ∀ y : Fin k → ℝ, y ∈ Set.Icc (0 : Fin k → ℝ) 1 →
        |φ y - ∏ j : Fin k, y j| ≤ 1 := by
      intro y hy
      have hb := hbddφ y hy
      have hp := hprod y hy
      rw [abs_le]
      constructor <;> linarith [hb.1, hb.2, hp.1, hp.2]
    have hbdd1 : BddAbove ((fun y : Fin k → ℝ => |φ y - ∏ j : Fin k, y j|) '' (Set.Icc (0 : Fin k → ℝ) 1)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact habs y hy
    have hle1 : |φ x - ∏ j : Fin k, x j| ≤
        6 * ((2:ℝ) ^ (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k) - 1) *
          PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg (2 * Dd k D) := by
      have hmem : |φ x - ∏ j : Fin k, x j| ∈
          ((fun y : Fin k → ℝ => |φ y - ∏ j : Fin k, y j|) '' (Set.Icc (0 : Fin k → ℝ) 1)) :=
        ⟨x, hxI, rfl⟩
      exact le_trans (le_csSup hbdd1 hmem) hsup
    have hbody : ∀ n : ℕ, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg n
        = ((2:ℝ) ^ n)⁻¹ := by
      intro n
      simp [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg]
    have hcoef : 6 * ((2:ℝ) ^ (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k) - 1)
        ≤ 9 * ((2.1:ℝ) ^ (md k) - 1) := by
      rw [hm]
      have hone : (1:ℝ) ≤ (2.1:ℝ) ^ (md k) := by
        have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2.1) hmd1
        linarith
      have h2 : (2:ℝ) ^ (md k) ≤ (2.1:ℝ) ^ (md k) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (md k)
      linarith
    have htwo : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg (2 * Dd k D)
        ≤ (2:ℝ) ^ (-(2 * (D:ℤ))) := by
      have hDle : D ≤ Dd k D := by
        unfold Dd
        omega
      have hmono : (2:ℝ) ^ (2 * D) ≤ (2:ℝ) ^ (2 * Dd k D) :=
        pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
      have hpos : (0:ℝ) < (2:ℝ) ^ (2 * D) := by positivity
      have hinv : ((2:ℝ) ^ (2 * Dd k D))⁻¹ ≤ ((2:ℝ) ^ (2 * D))⁻¹ := by
        simpa [one_div] using one_div_le_one_div_of_le hpos hmono
      have hz : ((2:ℝ) ^ (2 * D))⁻¹ = (2:ℝ) ^ (-(2 * (D:ℤ))) := by
        rw [show -(2 * (D:ℤ)) = -((2 * D : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      calc PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg (2 * Dd k D)
          = ((2:ℝ) ^ (2 * Dd k D))⁻¹ := hbody _
        _ ≤ ((2:ℝ) ^ (2 * D))⁻¹ := hinv
        _ = (2:ℝ) ^ (-(2 * (D:ℤ))) := hz
    have hc0 : (0:ℝ) ≤ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg (2 * Dd k D) := by
      rw [hbody]
      positivity
    have hb0 : (0:ℝ) ≤ 9 * ((2.1:ℝ) ^ (md k) - 1) := by
      have hone : (1:ℝ) ≤ (2.1:ℝ) ^ (md k) := by
        have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2.1) hmd1
        linarith
      nlinarith
    exact le_trans hle1 (mul_le_mul hcoef htwo hc0 hb0)
  /- @proof-region region.target-node.session.6eeb292424f9e1b0 end -/

end
end Statlib.Imported

