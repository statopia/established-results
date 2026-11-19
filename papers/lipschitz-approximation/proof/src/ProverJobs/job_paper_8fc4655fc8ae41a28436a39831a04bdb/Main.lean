import Lean
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.ExternalNodes.Node_3223223069214a329e7e
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Vocabulary
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.ProvedNodes
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Base

namespace PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

theorem paper_8fc4655fc8ae41a28436a39831a04bdb (d k : ℕ) (hd : 0 < d) (hk : 2 ≤ k)
    (α : Fin d → ℕ) (hα : ∑ j : Fin d, α j ≤ k) :
    ∀ D : ℕ, 0 < D → ∃ φ : (Fin d → ℝ) → ℝ,
      SSNNClass d (paperM k * paperDk D k) (max d (10 * k))
          (Real.sqrt (k : ℝ) * (6 * Real.sqrt (2 * Real.exp 1)) ^ paperM k) φ ∧
        sSup ((fun x : Fin d → ℝ => |φ x - monomial α x|) '' Set.Icc (0 : Fin d → ℝ) 1) ≤
          9 * ((2.1 : ℝ) ^ paperM k - 1) * (2 : ℝ) ^ (-(2 * (paperDk D k : ℤ)))
:= by
  /- @proof-region region.root.2b731b05083f begin -/
  intro D hD
  have hk0 : 0 < k := by omega
  have hD1 : 1 ≤ D := hD
  obtain ⟨A, b, hprod, hcube, h01, hrow⟩ :=
    statopia_math_node_3513895138_f8abb7f6 d k hd hk α hα
  have hop : matOpNorm A ≤ Real.sqrt (k : ℝ) :=
    statopia_math_node_2439089424_f2edd9a7 d k A h01
      (fun p j1 h1 j2 h2 => hrow p j1 j2 h1 h2)
  obtain ⟨ψ, hψSSNN, hψrange, hψzero, hψerr⟩ :=
    (_root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.paper_d74d92e956af485fba4679cc0a460516
      k D hk hD1).1
  have hm : _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf k
      = paperM k := by
    simp only [_root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf,
      paperM]
  have hDk : _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.DkOf k D
      = paperDk D k := by
    simp only [_root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.DkOf,
      _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf,
      paperM, paperDk, div_eq_mul_inv, mul_comm, one_mul]
  have hSSNN' : _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.SSNN
      (paperM k * paperDk D k) (10 * k) k
      ((6 * Real.sqrt (2 * Real.exp 1)) ^ paperM k) ψ := by
    rw [← hm, ← hDk]
    exact hψSSNN
  obtain ⟨N, hNpos, hNwidth, hNrho, hNfun⟩ :=
    statopia_math_node_493012766_08110f6d k (paperM k * paperDk D k) (10 * k)
      ((6 * Real.sqrt (2 * Real.exp 1)) ^ paperM k) ψ hk hSSNN'
  have hL1 : 1 ≤ paperM k * paperDk D k := by
    have hm1 : 1 ≤ paperM k := by
      have hlog : (0 : ℝ) < Real.logb 2 (k : ℝ) := by
        unfold Real.logb
        exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < k by omega)))
          (Real.log_pos (by norm_num))
      simpa [paperM] using Nat.one_le_ceil_iff.mpr hlog
    have hDk1 : 1 ≤ paperDk D k := by
      simp only [paperDk]
      exact le_trans hD1 (Nat.le_add_right D _)
    simpa using Nat.mul_le_mul hm1 hDk1
  obtain ⟨Nf, -, -, -, -, -, hNfpos, hNfwidth, hNffun, hNfrho⟩ :=
    statopia_math_node_2165207284_386d6065 d k (paperM k * paperDk D k) hd hk0 hL1 N hNpos A b
  refine ⟨Nf.toFun, ?_, ?_⟩
  · refine ⟨Nf, hNfpos, (fun n hn => hNfwidth (10 * k) hNwidth n hn), ?_, rfl⟩
    have hNnonneg : (0 : ℝ) ≤ N.ssnpRho := by
      unfold FNNRep.ssnpRho
      refine Finset.prod_nonneg (fun n _ => ?_)
      unfold FNNRep.ssnpNorm
      refine Real.sSup_nonneg (fun y hy => ?_)
      obtain ⟨I, J, -, -, rfl⟩ := hy
      unfold matOpNorm
      exact Real.sSup_nonneg (fun r hr => by
        obtain ⟨x, -, rfl⟩ := hr
        exact Real.sqrt_nonneg _)
    calc Nf.ssnpRho ≤ matOpNorm A * N.ssnpRho := hNfrho
      _ ≤ Real.sqrt (k : ℝ) * (6 * Real.sqrt (2 * Real.exp 1)) ^ paperM k :=
          mul_le_mul hop hNrho hNnonneg (Real.sqrt_nonneg _)
  · have hcs : _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.cubeSup k
        (fun u : Fin k → ℝ => ψ u - ∏ j : Fin k, u j)
        = sSup ((fun u : Fin k → ℝ => |ψ u - ∏ j : Fin k, u j|) '' Set.Icc (0 : Fin k → ℝ) 1) := by
      simp only [_root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.cubeSup]
    have htp_gen : ∀ m : ℕ, (2 : ℝ) ^ (-(2 * (m : ℤ))) = (2 ^ (2 * m))⁻¹ := by
      intro m
      rw [show -(2 * (m : ℤ)) = -(((2 * m : ℕ) : ℤ)) by omega]
      rw [zpow_neg, zpow_natCast]
    have htp : _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg
        (2 * _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.DkOf k D)
        = (2 : ℝ) ^ (-(2 * (paperDk D k : ℤ))) := by
      simp only [_root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.twoPowNeg,
        _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.DkOf,
        _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.mOf,
        paperM, paperDk, div_eq_mul_inv, mul_comm, one_mul]
      exact (htp_gen _).symm
    have hE : (0 : ℝ) ≤ 9 * ((2.1 : ℝ) ^ paperM k - 1) * (2 : ℝ) ^ (-(2 * (paperDk D k : ℤ))) := by
      have h21 : (1 : ℝ) ≤ (2.1 : ℝ) ^ paperM k := one_le_pow₀ (by norm_num)
      have h1 : (0 : ℝ) ≤ (2.1 : ℝ) ^ paperM k - 1 := by linarith
      have h2 : (0 : ℝ) ≤ 9 * ((2.1 : ℝ) ^ paperM k - 1) := mul_nonneg (by norm_num) h1
      exact mul_nonneg h2 (by positivity)
    have hbound :
        sSup ((fun u : Fin k → ℝ => |ψ u - ∏ j : Fin k, u j|) '' Set.Icc (0 : Fin k → ℝ) 1)
          ≤ 9 * ((2.1 : ℝ) ^ paperM k - 1) * (2 : ℝ) ^ (-(2 * (paperDk D k : ℤ))) := by
      rw [← hcs, ← htp, ← hm]
      exact hψerr
    have hbd : ∀ y ∈ ((fun u : Fin k → ℝ => |ψ u - ∏ j : Fin k, u j|) '' Set.Icc (0 : Fin k → ℝ) 1),
        y ≤ 1 := by
      rintro y ⟨u, hu, rfl⟩
      obtain ⟨hu0, hu1⟩ := Set.mem_Icc.mp hu
      obtain ⟨hr0, hr1⟩ := hψrange u (Set.mem_Icc.mpr ⟨hu0, hu1⟩)
      have hp0 : (0 : ℝ) ≤ ∏ j : Fin k, u j := Finset.prod_nonneg (fun j _ => hu0 j)
      have hp1 : (∏ j : Fin k, u j) ≤ 1 := Finset.prod_le_one (fun j _ => hu0 j) (fun j _ => hu1 j)
      rw [abs_le]
      constructor <;> linarith
    refine Real.sSup_le (fun y hy => ?_) hE
    obtain ⟨x, hx, rfl⟩ := hy
    dsimp only
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    have hx01 : ∀ j : Fin d, 0 ≤ x j ∧ x j ≤ 1 := fun j => ⟨hx0 j, hx1 j⟩
    have hL0 : ∀ p : Fin k, 0 ≤ (A.mulVec x + b) p := fun p => (hcube x hx01 p).1
    have hLu : (A.mulVec x + b) ∈ Set.Icc (0 : Fin k → ℝ) 1 :=
      Set.mem_Icc.mpr ⟨hL0, fun p => (hcube x hx01 p).2⟩
    have hrelu : (fun i : Fin k => relu ((A.mulVec x + b) i)) = (A.mulVec x + b) := by
      funext p
      simp only [relu]
      exact le_antisymm (max_le le_rfl (hL0 p)) (le_max_left _ _)
    have hfunx : Nf.toFun x = ψ (A.mulVec x + b) := by
      rw [hNffun x hx0 hL0, hNfun]
      dsimp only
      rw [hrelu]
    have hmono : monomial α x = ∏ p : Fin k, (A.mulVec x + b) p := (hprod x).symm
    rw [hfunx, hmono]
    exact le_trans (le_csSup ⟨1, hbd⟩ ⟨_, hLu, rfl⟩) hbound
  /- @proof-region region.root.2b731b05083f end -/

end Statlib.Imported

