import Lean
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Vocabulary
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Base
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.ProvedNodes.Node_887534559_682321aa_ba8fa933

namespace PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739
open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported.Net

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2021975594_d03ebeaf : ∃ Phi : Net,
      Phi ∈ ssnnClass 1 5 1 ∧ Phi.p 0 = 3 ∧ Phi.p (Phi.D + 1) = 2 ∧
        (∀ u v w : ℝ, 0 ≤ w →
          Phi.eval (fun j : Fin (Phi.p 0) =>
              if (j : ℕ) = 0 then u else if (j : ℕ) = 1 then v else w) =
            fun i : Fin (Phi.p (Phi.D + 1)) => if (i : ℕ) = 0 then max u v else w) := by
  /- @proof-region region.target-node.session.47b441445e97a568 begin -/
  classical
  have hmax : ∀ a b : ℝ, max a b = (a + b + |a - b|) / 2 := by
    intro a b
    rcases le_total b a with h | h
    · rw [max_eq_left h, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - b)]
      ring
    · rw [max_eq_right h, abs_of_nonpos (by linarith : a - b ≤ 0)]
      ring
  have hrelu : ∀ x : ℝ, relu x = (x + |x|) / 2 := by
    intro x
    rw [relu, hmax x 0]
    simp
  have hrelu_sub : ∀ a : ℝ, relu a - relu (-a) = a := by
    intro a
    rw [hrelu a, hrelu (-a), abs_neg]
    ring
  have hrelu_add : ∀ a : ℝ, relu a + relu (-a) = |a| := by
    intro a
    rw [hrelu a, hrelu (-a), abs_neg]
    ring
  let c : ℝ := Real.sqrt (1 / 2)
  have hc2 : c ^ 2 = 1 / 2 := by
    rw [show c = Real.sqrt (1 / 2) from rfl, Real.sq_sqrt (by norm_num)]
  have hcpos : 0 ≤ c := by
    rw [show c = Real.sqrt (1 / 2) from rfl]
    exact Real.sqrt_nonneg _
  let p : ℕ → ℕ := fun k => if k = 0 then 3 else if k = 1 then 5 else 2
  let M0 : Matrix (Fin 5) (Fin 3) ℝ :=
    ![![c, c, 0], ![-c, -c, 0], ![c, -c, 0], ![-c, c, 0], ![0, 0, 1]]
  let M1 : Matrix (Fin 2) (Fin 5) ℝ :=
    ![![c, -c, c, c, 0], ![0, 0, 0, 0, 1]]
  let Phi : Net :=
    { D := 1
      p := p
      W := fun ℓ =>
        match ℓ with
        | 0 => M0
        | 1 => M1
        | _ => 0
      b := fun _ _ => 0 }
  have hD : Phi.D = 1 := rfl
  have hp0 : Phi.p 0 = 3 := rfl
  have hp2 : Phi.p (Phi.D + 1) = 2 := rfl
  have hwidth : Phi.width ≤ 5 := by
    rw [Net.width]
    show (Finset.range 3).sup Phi.p ≤ 5
    apply Finset.sup_le
    intro k hk
    rw [Finset.mem_range] at hk
    interval_cases k
    · rw [hp0]
      norm_num
    · have h : Phi.p 1 = 5 := rfl
      rw [h]
    · rw [hp2]
      norm_num
  refine ⟨Phi, ⟨⟨hD, hwidth⟩, ?_⟩, hp0, hp2, ?_⟩
  · have hchild := statopia_math_node_887534559_682321aa c hc2 hcpos
    have hpt0 : ∀ r ∈ {r : ℝ | ∃ I ∈ admFamily Phi 1, ∃ J ∈ admFamily Phi 0,
        r = opNorm (subMat Phi 0 I J)}, r ≤ 1 := by
      rintro r ⟨I, hI, J, hJ, rfl⟩
      have hJs : J = Finset.univ := Set.mem_singleton_iff.mp hJ
      rw [hJs]
      exact hchild.1 I hI
    have hs0 : ssnpFactor Phi 0 ≤ 1 := by
      rw [ssnpFactor]
      exact Real.sSup_le hpt0 zero_le_one
    have hpt1 : ∀ r ∈ {r : ℝ | ∃ I ∈ admFamily Phi 2, ∃ J ∈ admFamily Phi 1,
        r = opNorm (subMat Phi 1 I J)}, r ≤ 1 := by
      rintro r ⟨I, hI, J, hJ, rfl⟩
      have hIs : I = Finset.univ := Set.mem_singleton_iff.mp hI
      rw [hIs]
      exact hchild.2 J hJ
    have hs1 : ssnpFactor Phi 1 ≤ 1 := by
      rw [ssnpFactor]
      exact Real.sSup_le hpt1 zero_le_one
    have hnn1 : 0 ≤ ssnpFactor Phi 1 := by
      rw [ssnpFactor]
      exact Real.sSup_nonneg (fun r hr => by
        obtain ⟨I, hI, J, hJ, rfl⟩ := hr
        exact norm_nonneg _)
    have hnn1' : 0 ≤ ssnpFactor Phi 1 := by
      rw [ssnpFactor]
      exact le_trans (norm_nonneg _)
        (le_csSup ⟨1, hpt1⟩
          ⟨Finset.univ, Set.mem_singleton_iff.mpr rfl, ∅, by
            intro i hi
            exact absurd hi (by simp), rfl⟩)
    have hrho : rho Phi = ssnpFactor Phi 0 * ssnpFactor Phi 1 := by
      show (Finset.range 2).prod (fun k => ssnpFactor Phi k)
        = ssnpFactor Phi 0 * ssnpFactor Phi 1
      rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.prod_range_succ]
      rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.prod_range_succ]
      simp
    rw [hrho]
    have h2 : ssnpFactor Phi 0 * ssnpFactor Phi 1 ≤ 1 * ssnpFactor Phi 1 :=
      mul_le_mul_of_nonneg_right hs0 hnn1
    have h3 : (1 : ℝ) * ssnpFactor Phi 1 ≤ 1 * 1 :=
      mul_le_mul_of_nonneg_left hs1 zero_le_one
    linarith
  · intro u v w hw
    have hw' : relu w = w := by
      rw [hrelu w, abs_of_nonneg hw]
      ring
    have hx : (fun j : Fin (Phi.p 0) =>
        if (j : ℕ) = 0 then u else if (j : ℕ) = 1 then v else w) = ![u, v, w] := by
      funext j
      fin_cases j <;> simp
    rw [hx]
    have hW0 : Phi.W 0 = M0 := rfl
    have hb0 : Phi.b 0 = (fun _ => 0) := rfl
    have hW1 : Phi.W 1 = M1 := rfl
    have hb1 : Phi.b 1 = (fun _ => 0) := rfl
    have hhid : hiddenState Phi 1 ![u, v, w]
        = fun k => relu ((M0 *ᵥ ![u, v, w]) k) := by
      show reluVec (Phi.W 0 *ᵥ ![u, v, w] + Phi.b 0)
        = fun k => relu ((M0 *ᵥ ![u, v, w]) k)
      rw [hW0, hb0]
      funext k
      simp [reluVec]
    have hev : Phi.eval ![u, v, w]
        = fun i => (M1 *ᵥ fun k => relu ((M0 *ᵥ ![u, v, w]) k)) i := by
      show Phi.W 1 *ᵥ hiddenState Phi 1 ![u, v, w] + Phi.b 1
        = fun i => (M1 *ᵥ fun k => relu ((M0 *ᵥ ![u, v, w]) k)) i
      rw [hhid, hW1, hb1]
      funext i
      simp
    rw [hev]
    have h0 : (M0 *ᵥ ![u, v, w]) 0 = c * (u + v) := by
      simp [M0, Matrix.mulVec]
      ring
    have h1 : (M0 *ᵥ ![u, v, w]) 1 = -(c * (u + v)) := by
      simp [M0, Matrix.mulVec]
      ring
    have h2 : (M0 *ᵥ ![u, v, w]) 2 = c * (u - v) := by
      simp [M0, Matrix.mulVec]
      ring
    have h3 : (M0 *ᵥ ![u, v, w]) 3 = -(c * (u - v)) := by
      simp [M0, Matrix.mulVec]
      ring
    have h4 : (M0 *ᵥ ![u, v, w]) 4 = w := by
      simp [M0, Matrix.mulVec]
    have row0 : ∀ f : Fin 5 → ℝ, (M1 *ᵥ f) 0 = c * (f 0 - f 1) + c * (f 2 + f 3) := by
      intro f
      have hf : f = ![f 0, f 1, f 2, f 3, f 4] := by
        funext i
        fin_cases i <;> simp
      rw [hf]
      simp [M1, Matrix.mulVec]
      ring
    have row1 : ∀ f : Fin 5 → ℝ, (M1 *ᵥ f) 1 = f 4 := by
      intro f
      have hf : f = ![f 0, f 1, f 2, f 3, f 4] := by
        funext i
        fin_cases i <;> simp
      rw [hf]
      simp [M1, Matrix.mulVec]
    have hout0 : (M1 *ᵥ fun k => relu ((M0 *ᵥ ![u, v, w]) k)) 0 = max u v := by
      rw [row0]
      simp only [h0, h1, h2, h3, h4]
      have e1 : relu (c * (u + v)) - relu (-(c * (u + v))) = c * (u + v) := hrelu_sub _
      have e2 : relu (c * (u - v)) + relu (-(c * (u - v))) = |c * (u - v)| := hrelu_add _
      rw [e1, e2, abs_mul, abs_of_nonneg hcpos, hmax u v]
      have hcc : c * (c * (u + v)) + c * (c * |u - v|)
          = c ^ 2 * (u + v) + c ^ 2 * |u - v| := by ring
      rw [hcc, hc2]
      ring
    have hout1 : (M1 *ᵥ fun k => relu ((M0 *ᵥ ![u, v, w]) k)) 1 = w := by
      rw [row1]
      simp only [h4]
      exact hw'
    funext i
    fin_cases i
    · simpa using hout0
    · simpa using hout1
  /- @proof-region region.target-node.session.47b441445e97a568 end -/

end Statlib.Imported

