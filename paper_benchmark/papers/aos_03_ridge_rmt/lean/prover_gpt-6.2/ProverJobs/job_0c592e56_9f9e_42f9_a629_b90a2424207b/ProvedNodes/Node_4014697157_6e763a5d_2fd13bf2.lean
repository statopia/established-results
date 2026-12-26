import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.ProvedNodes.Node_4272618188_e7e3ab5b_43ea5bd0

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_quadratic_sixth_moment_6e763a5d : ∀ (M : ℝ) (hM : 0 ≤ M),
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (d : ℕ) (hd : 0 < d) (z : Ω → Fin d → ℝ) (hz : Measurable z)
        (hzInd : iIndepFun (fun (j : Fin d) (ω : Ω) => z ω j) μ)
        (hzMean : ∀ j : Fin d, (∫ ω, z ω j ∂μ) = 0)
        (hzSecond : ∀ j : Fin d, (∫ ω, (z ω j) ^ (2 : ℕ) ∂μ) = 1)
        (hzTwelfth : ∀ j : Fin d,
          Integrable (fun ω => (z ω j) ^ (12 : ℕ)) μ ∧
            (∫ ω, (z ω j) ^ (12 : ℕ) ∂μ) ≤ M)
        (B : Ω → Matrix (Fin d) (Fin d) ℝ) (hB : Measurable B)
        (hBInd : IndepFun z B μ) (b : ℝ) (hb : 0 ≤ b)
        (hBbound : ∀ᵐ ω ∂μ, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) (B ω)‖ ≤ b),
        let sixth : Ω → ℝ := fun ω =>
          |dotProduct (z ω) ((B ω).mulVec (z ω)) - Matrix.trace (B ω)| ^ (6 : ℕ)
        Integrable sixth μ ∧
          (∫ ω, sixth ω ∂μ) ≤ D * (d : ℝ) ^ (3 : ℕ) * b ^ (6 : ℕ) := by
  /- @proof-region region.target-node.session.42bfcd15a695cf71 begin -/
  intro M hM
  have hdet : ∃ D : ℝ, 0 ≤ D ∧
      ∀ {Ω : Type _} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (d : ℕ) (hd : 0 < d) (z : Ω → Fin d → ℝ) (hz : Measurable z)
        (hzInd : iIndepFun (fun (j : Fin d) (ω : Ω) => z ω j) μ)
        (hzMean : ∀ j : Fin d, (∫ ω, z ω j ∂μ) = 0)
        (hzSecond : ∀ j : Fin d, (∫ ω, (z ω j) ^ (2 : ℕ) ∂μ) = 1)
        (hzTwelfth : ∀ j : Fin d, Integrable (fun ω => (z ω j) ^ (12 : ℕ)) μ ∧
          (∫ ω, (z ω j) ^ (12 : ℕ) ∂μ) ≤ M)
        (A : Matrix (Fin d) (Fin d) ℝ),
        let f : Ω → ℝ := fun ω => |dotProduct (z ω) (A.mulVec (z ω)) - Matrix.trace A| ^ (6 : ℕ)
        Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤
          D * (d : ℝ) ^ (3 : ℕ) * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) A‖ ^ (6 : ℕ) := by
    obtain ⟨R, hR, hRos⟩ :=
      Statlib.StatFoundation.Concentration.MomentType.rosenthal_inequality 6 (by norm_num)
    let L : ℝ := 1 + M
    let K : ℝ := R * (L + (1 + L) ^ 3)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hK : 0 ≤ K := by dsimp [K]; positivity
    refine ⟨32 * (K + 4 ^ (6 : ℕ) * K * L), by positivity, ?_⟩
    intro Ω _ μ _ d hd z hz hzInd hzMean hzSecond hzTwelfth A
    have habs6 (x : ℝ) : |x| ^ (6 : ℕ) = (x ^ (2 : ℕ)) ^ (3 : ℕ) := by
      rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, sq_abs]
    have hdom (f g : Ω → ℝ) (hf : Measurable f) (hg : Integrable g μ)
        (hf0 : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ g ω) :
        Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ ∫ ω, g ω ∂μ := by
      have hi := hg.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]
        exact hle ω)
      exact ⟨hi, integral_mono hi hg hle⟩
    have hlinear (X : Fin d → Ω → ℝ) (hX : ∀ j, Measurable (X j))
        (hXi : iIndepFun X μ) (hXm : ∀ j, (∫ ω, X j ω ∂μ) = 0)
        (hX6 : ∀ j, Integrable (fun ω => |X j ω| ^ (6 : ℕ)) μ ∧
          (∫ ω, |X j ω| ^ (6 : ℕ) ∂μ) ≤ L) (c : Fin d → ℝ) :
        Integrable (fun ω => |∑ j, c j * X j ω| ^ (6 : ℕ)) μ ∧
          (∫ ω, |∑ j, c j * X j ω| ^ (6 : ℕ) ∂μ) ≤ K * (∑ j, c j ^ (2 : ℕ)) ^ (3 : ℕ) := by
      let Y : Fin d → Ω → ℝ := fun j ω => c j * X j ω
      have hY (j : Fin d) : Measurable (Y j) := by dsimp [Y]; fun_prop
      have hXi' : iIndepFun Y μ :=
        hXi.comp (fun j (x : ℝ) => c j * x) (by intro j; fun_prop)
      have hYm (j : Fin d) : (∫ ω, Y j ω ∂μ) = 0 := by
        simp only [Y, integral_const_mul, hXm, mul_zero]
      have hmem (j : Fin d) : MemLp (X j) 6 μ := by
        apply (integrable_norm_rpow_iff (p := 6) (hX j).aestronglyMeasurable (by norm_num)
          (by simp)).mp
        simpa using (hX6 j).1
      have hmemY (j : Fin d) : MemLp (Y j) 6 μ := (hmem j).const_mul (c j)
      have hmemSum : MemLp (fun ω => ∑ j, Y j ω) 6 μ :=
        memLp_finset_sum Finset.univ fun j _ => hmemY j
      refine ⟨?_, ?_⟩
      · have hms : MemLp (fun ω => ∑ j, Y j ω) (↑(6 : ℕ)) μ := by simpa using hmemSum
        have hi := hms.integrable_norm_pow'
        simpa only [Real.norm_eq_abs, Y] using hi
      · have he : ENNReal.ofReal (6 : ℝ) = 6 := by
          simp
        have hros₆ := hRos μ Y hY hXi' hYm (he.symm ▸ hmemY)
        have hrosNat : (∫ ω, |∑ j, Y j ω| ^ (6 : ℕ) ∂μ) ≤ R *
            ((∑ j, ∫ ω, |Y j ω| ^ (6 : ℕ) ∂μ) + (∑ j, ∫ ω, Y j ω ^ (2 : ℕ) ∂μ) ^ (3 : ℕ)) := by
          have he₆ : (6 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
          have he₃ : (((6 : ℕ) : ℝ) / 2) = ((3 : ℕ) : ℝ) := by norm_num
          simpa only [he₆, he₃, Real.rpow_natCast] using hros₆
        change (∫ ω, |∑ j, Y j ω| ^ (6 : ℕ) ∂μ) ≤ _
        refine hrosNat.trans ?_
        let S : ℝ := ∑ j, c j ^ (2 : ℕ)
        have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg (c j)
        have hcoef (j : Fin d) : c j ^ (2 : ℕ) ≤ S :=
          Finset.single_le_sum (fun i _ => sq_nonneg (c i)) (by simp)
        have hvariance (j : Fin d) : (∫ ω, X j ω ^ (2 : ℕ) ∂μ) ≤ 1 + L := by
          have hint := (integrable_const (1 : ℝ)).add (hX6 j).1
          have h := hdom (fun ω => X j ω ^ (2 : ℕ))
            (fun ω => 1 + |X j ω| ^ (6 : ℕ)) (by fun_prop) hint (fun _ => sq_nonneg _) (by
              intro ω
              change X j ω ^ (2 : ℕ) ≤ 1 + |X j ω| ^ (6 : ℕ)
              rw [habs6]
              let t : ℝ := X j ω ^ (2 : ℕ)
              change t ≤ 1 + t ^ (3 : ℕ)
              have ht : 0 ≤ t := sq_nonneg _
              by_cases hh : t ≤ 1
              · linarith [pow_nonneg ht 3]
              · have hp : (1 : ℝ) ≤ t ^ (2 : ℕ) := by
                  simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_ge hh) 2
                nlinarith [mul_nonneg ht (sub_nonneg.mpr hp)])
          refine h.2.trans ?_
          rw [integral_add (integrable_const (1 : ℝ)) (hX6 j).1, integral_const]
          simpa using add_le_add_left (hX6 j).2 1
        have hsum2 : (∑ j, ∫ ω, Y j ω ^ (2 : ℕ) ∂μ) ≤ S * (1 + L) := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro j _
          rw [show (fun ω => Y j ω ^ (2 : ℕ)) = fun ω => c j ^ (2 : ℕ) * X j ω ^ (2 : ℕ) by
            funext ω; exact mul_pow _ _ _, integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hvariance j) (sq_nonneg _)
        have hsum6 : (∑ j, ∫ ω, |Y j ω| ^ (6 : ℕ) ∂μ) ≤ S ^ (3 : ℕ) * L := by
          calc
            _ ≤ ∑ j, c j ^ (2 : ℕ) * (S ^ (2 : ℕ) * L) := by
              apply Finset.sum_le_sum
              intro j _
              rw [show (fun ω => |Y j ω| ^ (6 : ℕ)) = fun ω => |c j| ^ (6 : ℕ) * |X j ω| ^ (6 : ℕ) by
                funext ω; dsimp [Y]; rw [abs_mul, mul_pow], integral_const_mul]
              calc
                _ ≤ |c j| ^ (6 : ℕ) * L := mul_le_mul_of_nonneg_left (hX6 j).2 (by positivity)
                _ ≤ c j ^ (2 : ℕ) * (S ^ (2 : ℕ) * L) := by
                  rw [habs6]
                  calc
                    _ = c j ^ (2 : ℕ) * ((c j ^ (2 : ℕ)) ^ (2 : ℕ) * L) := by ring
                    _ ≤ _ := by gcongr; exact hcoef j
            _ = _ := by rw [← Finset.sum_mul]; change S * (S ^ 2 * L) = _; ring
        have hs2pos : 0 ≤ ∑ j, ∫ ω, Y j ω ^ (2 : ℕ) ∂μ :=
          Finset.sum_nonneg fun j _ => integral_nonneg fun ω => sq_nonneg _
        calc
          _ ≤ R * (S ^ (3 : ℕ) * L + (S * (1 + L)) ^ (3 : ℕ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hsum6 (pow_le_pow_left₀ hs2pos hsum2 3)) hR.le
          _ = _ := by change _ = (R * (L + (1 + L) ^ 3)) * S ^ 3; ring
    have hzMeas (j : Fin d) : Measurable (fun ω => z ω j) := hz.eval
    have hboundM (j : Fin d) (f : Ω → ℝ) (hf : Measurable f)
        (hf0 : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ 1 + z ω j ^ (12 : ℕ)) :
        Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ L := by
      have hh := hdom f (fun ω => 1 + z ω j ^ (12 : ℕ)) hf
        ((integrable_const (1 : ℝ)).add (hzTwelfth j).1) hf0 hle
      refine ⟨hh.1, hh.2.trans ?_⟩
      rw [integral_add (integrable_const (1 : ℝ)) (hzTwelfth j).1, integral_const]
      simpa [L] using add_le_add_left (hzTwelfth j).2 1
    have hcoord (j : Fin d) : Integrable (fun ω => |z ω j| ^ (6 : ℕ)) μ ∧
        (∫ ω, |z ω j| ^ (6 : ℕ) ∂μ) ≤ L := by
      apply hboundM j _ (by fun_prop) (fun _ => by positivity)
      intro ω
      change |z ω j| ^ (6 : ℕ) ≤ 1 + z ω j ^ (12 : ℕ)
      rw [habs6]
      nlinarith only [sq_nonneg (z ω j ^ (6 : ℕ) - (1 / 2 : ℝ))]
    let X : Fin d → Ω → ℝ := fun j ω => z ω j ^ (2 : ℕ) - 1
    have hX (j : Fin d) : Measurable (X j) := by dsimp [X]; fun_prop
    have hXi : iIndepFun X μ :=
      hzInd.comp (fun _ (x : ℝ) => x ^ (2 : ℕ) - 1) (by intro j; fun_prop)
    have hXm (j : Fin d) : (∫ ω, X j ω ∂μ) = 0 := by
      have hi := hboundM j (fun ω => z ω j ^ (2 : ℕ)) (by fun_prop) (fun _ => sq_nonneg _) (by
        intro ω
        change z ω j ^ (2 : ℕ) ≤ 1 + z ω j ^ (12 : ℕ)
        by_cases hh : z ω j ^ (2 : ℕ) ≤ 1
        · linarith [show 0 ≤ z ω j ^ (12 : ℕ) by positivity]
        · have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_ge hh) 5
          have hp' : 0 ≤ (z ω j ^ (2 : ℕ)) ^ (5 : ℕ) - 1 := by
            simpa using sub_nonneg.mpr hp
          nlinarith only [mul_nonneg (sq_nonneg (z ω j)) hp'])
      dsimp [X]
      rw [integral_sub hi.1 (integrable_const (1 : ℝ)), hzSecond j, integral_const]
      simp
    have hX6 (j : Fin d) : Integrable (fun ω => |X j ω| ^ (6 : ℕ)) μ ∧
        (∫ ω, |X j ω| ^ (6 : ℕ) ∂μ) ≤ L := by
      apply hboundM j _ (by fun_prop) (fun _ => by positivity)
      intro ω
      change |z ω j ^ (2 : ℕ) - 1| ^ (6 : ℕ) ≤ 1 + z ω j ^ (12 : ℕ)
      let x := z ω j
      change |x ^ (2 : ℕ) - 1| ^ (6 : ℕ) ≤ 1 + x ^ (12 : ℕ)
      by_cases hh : x ^ (2 : ℕ) ≤ 1
      · have ha : |x ^ (2 : ℕ) - 1| ≤ 1 := abs_le.mpr
          ⟨by linarith [sq_nonneg x], by linarith⟩
        have hp := pow_le_pow_left₀ (abs_nonneg _) ha 6
        norm_num at hp
        linarith [show 0 ≤ x ^ (12 : ℕ) by positivity]
      · have ha : |x ^ (2 : ℕ) - 1| ≤ x ^ (2 : ℕ) := abs_le.mpr
          ⟨by linarith, by linarith⟩
        calc
          _ ≤ (x ^ (2 : ℕ)) ^ (6 : ℕ) := pow_le_pow_left₀ (abs_nonneg _) ha 6
          _ = x ^ (12 : ℕ) := by ring
          _ ≤ _ := by linarith
    let N : ℝ := ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) A‖
    have hentry (i : Fin d) : |A i i| ≤ N := by
      let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
      let y : EuclideanSpace ℝ (Fin d) := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A) e
      have hy : y.ofLp i = A i i := by
        dsimp only [y, e]
        rw [Matrix.ofLp_toEuclideanCLM, EuclideanSpace.ofLp_single, Matrix.mulVec_single]
        simp [Matrix.col_apply]
      calc
        |A i i| = ‖y.ofLp i‖ := by rw [hy, Real.norm_eq_abs]
        _ ≤ ‖y‖ := PiLp.norm_apply_le y i
        _ ≤ N * ‖e‖ := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A).le_opNorm e
        _ = N := by simp [e, EuclideanSpace.norm_single]
    have hdiagSq : (∑ i : Fin d, A i i ^ (2 : ℕ)) ≤ (d : ℝ) * N ^ (2 : ℕ) := by
      calc
        _ ≤ ∑ _i : Fin d, N ^ (2 : ℕ) := by
          apply Finset.sum_le_sum
          intro i _
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hentry i) 2
        _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    let P : Ω → ℝ := fun ω => ∑ j : Fin d, A j j * X j ω
    let O : Ω → ℝ := fun ω => ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, z ω i * A i j * z ω j
    have hP := hlinear X hX hXi hXm hX6 (fun j => A j j)
    have hPint : Integrable (fun ω => |P ω| ^ (6 : ℕ)) μ := hP.1
    have hPe : (∫ ω, |P ω| ^ (6 : ℕ) ∂μ) ≤ K * (d : ℝ) ^ (3 : ℕ) * N ^ (6 : ℕ) := by
      refine hP.2.trans ?_
      calc
        _ ≤ K * ((d : ℝ) * N ^ (2 : ℕ)) ^ (3 : ℕ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => sq_nonneg (A j j)) hdiagSq 3) hK
        _ = _ := by ring
    have hO := ridge_offdiagonal_quadratic_sixth_e7e3ab5b μ d hd z hz hzInd K L hK hL
      hcoord (hlinear (fun j ω => z ω j) hzMeas hzInd hzMean hcoord) A
    have hOint : Integrable (fun ω => |O ω| ^ (6 : ℕ)) μ := hO.1
    have hOe : (∫ ω, |O ω| ^ (6 : ℕ) ∂μ) ≤ 4 ^ (6 : ℕ) * K * L * (d : ℝ) ^ (3 : ℕ) * N ^ (6 : ℕ) := hO.2
    have hsplit (ω : Ω) : dotProduct (z ω) (A.mulVec (z ω)) - Matrix.trace A = O ω + P ω := by
      have hsum (i : Fin d) : (∑ j : Fin d, z ω i * (A i j * z ω j)) =
          (∑ j ∈ Finset.univ.erase i, z ω i * A i j * z ω j) + A i i * (z ω i) ^ (2 : ℕ) := by
        simp only [← mul_assoc]
        rw [← Finset.sum_erase_add Finset.univ (fun j => z ω i * A i j * z ω j) (a := i) (by simp)]
        ring
      change (∑ i : Fin d, z ω i * (∑ j : Fin d, A i j * z ω j)) - (∑ i : Fin d, A i i) = O ω + P ω
      simp only [Finset.mul_sum, hsum, Finset.sum_add_distrib]
      dsimp [O, P, X]
      have hh : (∑ i : Fin d, A i i * (z ω i ^ (2 : ℕ) - 1)) =
          (∑ i : Fin d, A i i * z ω i ^ (2 : ℕ)) - (∑ i : Fin d, A i i) := by
        simp [mul_sub, Finset.sum_sub_distrib]
      rw [hh]
      ring
    have hpowAdd (u v : ℝ) : |u + v| ^ (6 : ℕ) ≤ 32 * (|u| ^ (6 : ℕ) + |v| ^ (6 : ℕ)) := by
      have hc : ((1 / 2 : ℝ) * |u| + (1 / 2 : ℝ) * |v|) ^ (6 : ℕ) ≤
          (1 / 2 : ℝ) * |u| ^ (6 : ℕ) + (1 / 2 : ℝ) * |v| ^ (6 : ℕ) :=
        (convexOn_pow (𝕜 := ℝ) 6).2 (Set.mem_Ici.mpr (abs_nonneg u)) (Set.mem_Ici.mpr (abs_nonneg v))
          (by norm_num) (by norm_num) (by norm_num)
      calc
        _ ≤ (|u| + |v|) ^ (6 : ℕ) := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le u v) 6
        _ = 64 * ((1 / 2 : ℝ) * |u| + (1 / 2 : ℝ) * |v|) ^ (6 : ℕ) := by ring
        _ ≤ _ := by linarith only [hc]
    let f : Ω → ℝ := fun ω => |dotProduct (z ω) (A.mulVec (z ω)) - Matrix.trace A| ^ (6 : ℕ)
    have hf : Measurable f := by unfold f Matrix.trace Matrix.mulVec dotProduct; fun_prop
    have hh := hdom f (fun ω => 32 * (|O ω| ^ (6 : ℕ) + |P ω| ^ (6 : ℕ))) hf
      ((hOint.add hPint).const_mul 32) (fun ω => pow_nonneg (abs_nonneg _) _) (by
        intro ω
        dsimp [f]
        rw [hsplit]
        exact hpowAdd (O ω) (P ω))
    refine ⟨hh.1, hh.2.trans ?_⟩
    rw [integral_const_mul, integral_add hOint hPint]
    calc
      _ ≤ 32 * ((4 ^ (6 : ℕ) * K * L * (d : ℝ) ^ (3 : ℕ) * N ^ (6 : ℕ)) +
          K * (d : ℝ) ^ (3 : ℕ) * N ^ (6 : ℕ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hOe hPe) (by norm_num)
      _ = _ := by change _ = 32 * (K + 4 ^ (6 : ℕ) * K * L) * (d : ℝ) ^ (3 : ℕ) * N ^ (6 : ℕ); ring
  obtain ⟨D, hD, hdet⟩ := hdet
  refine ⟨D, hD, ?_⟩
  intro Ω _ μ _ d hd z hz hzInd hzMean hzSecond hzTwelfth B hB hBInd b hb hBbound
  let F : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) → ℝ :=
    fun p => |dotProduct p.2 (p.1.mulVec p.2) - Matrix.trace p.1| ^ (6 : ℕ)
  have hF : Measurable F := by
    unfold F Matrix.trace Matrix.mulVec dotProduct
    fun_prop
  let f : Ω → ℝ := fun ω => F (B ω, z ω)
  have hf : Measurable f := hF.comp (hB.prodMk hz)
  have hfpos (ω : Ω) : 0 ≤ f ω := pow_nonneg (abs_nonneg _) _
  change Integrable f μ ∧ (∫ ω, f ω ∂μ) ≤ D * (d : ℝ) ^ 3 * b ^ 6
  let C : ℝ := D * (d : ℝ) ^ 3 * b ^ 6
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let ν := Measure.map z μ
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hz.aemeasurable
  let G := fun p => ENNReal.ofReal (F p)
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hprod : Measure.map (fun ω => (B ω, z ω)) μ = (Measure.map B μ).prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hz.aemeasurable).mp hBInd.symm
  have hslice : Measurable (fun A => ∫⁻ x, G (A, x) ∂ν) := by
    exact Measurable.lintegral_prod_right (f := fun A x => G (A, x)) hG
  have hbound : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) = ∫⁻ p, G p ∂(Measure.map B μ).prod ν := by
        rw [← hprod, lintegral_map hG (hB.prodMk hz)]
      _ = ∫⁻ A, ∫⁻ x, G (A, x) ∂ν ∂Measure.map B μ := lintegral_prod _ hG.aemeasurable
      _ = ∫⁻ ω, ∫⁻ x, G (B ω, x) ∂ν ∂μ := lintegral_map hslice hB
      _ ≤ ENNReal.ofReal C := by
        calc
          _ ≤ ∫⁻ _ω, ENNReal.ofReal C ∂μ := by
            apply lintegral_mono_ae
            filter_upwards [hBbound] with ω hω
            let g : Ω → ℝ := fun η => F (B ω, z η)
            have hg : Measurable g := hF.comp (measurable_const.prodMk hz)
            have hgpos : 0 ≤ᶠ[ae μ] g := Filter.Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) _
            have hgood := hdet μ d hd z hz hzInd hzMean hzSecond hzTwelfth (B ω)
            have hfin : (∫⁻ η, ENNReal.ofReal (g η) ∂μ) < ⊤ := by
              have h := (hasFiniteIntegral_iff_norm g).mp hgood.1.hasFiniteIntegral
              have hp (η : Ω) : 0 ≤ g η := pow_nonneg (abs_nonneg _) _
              simpa only [Real.norm_eq_abs, abs_of_nonneg (hp _)] using h
            have hreal : (∫ η, g η ∂μ) ≤ C := by
              refine hgood.2.trans ?_
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 6)
                (by positivity)
            have hm : Measurable (fun x : Fin d → ℝ => G (B ω, x)) :=
              hG.comp (measurable_const.prodMk measurable_id)
            change (∫⁻ x, G (B ω, x) ∂Measure.map z μ) ≤ ENNReal.ofReal C
            rw [lintegral_map hm hz]
            change (∫⁻ η, ENNReal.ofReal (g η) ∂μ) ≤ ENNReal.ofReal C
            rw [integral_eq_lintegral_of_nonneg_ae hgpos hg.aestronglyMeasurable] at hreal
            simpa only [ENNReal.ofReal_toReal hfin.ne] using ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal C := by simp
  refine ⟨⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).mpr ?_⟩, ?_⟩
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (hfpos _)] using
      hbound.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfpos) hf.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  /- @proof-region region.target-node.session.42bfcd15a695cf71 end -/

end Statlib.Imported

