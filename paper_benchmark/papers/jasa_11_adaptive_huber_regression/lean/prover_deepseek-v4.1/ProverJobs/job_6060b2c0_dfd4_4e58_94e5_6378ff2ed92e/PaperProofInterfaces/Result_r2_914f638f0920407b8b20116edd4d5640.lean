import Lean
import ProverJobs.job_paper_d5a89b5e7d314643be300b43f4c1088d.Vocabulary
import ProverJobs.job_paper_d5a89b5e7d314643be300b43f4c1088d.ProvedNodes
import ProverJobs.job_paper_d5a89b5e7d314643be300b43f4c1088d.Base

namespace PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_d5a89b5e7d314643be300b43f4c1088d
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → Fin d → ℝ) (betaStar : Fin d → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hiid : iIndepFun (fun i ω => (Y i ω, X i ω)) μ)
    (hint : ∀ i, Integrable (fun ω => resid (Y i ω) (X i ω) betaStar) μ)
    (hcenter : ∀ i, condExp (MeasurableSpace.comap (X i)
        (inferInstance : MeasurableSpace (Fin d → ℝ))) μ
        (fun ω => resid (Y i ω) (X i ω) betaStar) =ᵐ[μ] 0)
    (c_l c_u : ℝ) (hcl : 0 < c_l)
    (hcond1 : ∀ᵐ ω ∂μ,
      (empiricalGram n (fun i j => X i ω j)).PosDef ∧
      ∀ v : Fin d → ℝ,
        c_l * Statlib.HighDim.Vocabulary.l2NormSq v ≤
          dotProduct v ((empiricalGram n (fun i j => X i ω j)).mulVec v) ∧
        dotProduct v ((empiricalGram n (fun i j => X i ω j)).mulVec v) ≤
          c_u * Statlib.HighDim.Vocabulary.l2NormSq v)
    (delta : ℝ) (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1)
    (hmoment : avgErrMoment μ Y X betaStar (1 + delta) < ⊤)
    (t tau : ℝ) (ht : 0 < t) (htau : 0 < tau) :
    μ.real {ω | ∀ r : ℝ, 0 < r →
      2 * maxL2Norm (fun i j => X i ω j) * r < tau →
      ∀ β : Fin d → ℝ, ell2Norm (β - betaStar) ≤ r →
        lambdaMin (huberHessian n (fun i j => X i ω j) (fun i => Y i ω) tau β) ≥
          (1 - (2 * maxL2Norm (fun i j => X i ω j) * r / tau) ^ 2) * c_l
            - (maxL2Norm (fun i j => X i ω j)) ^ 2 *
                ((2 / tau) ^ (1 + delta) * vDelta μ Y X betaStar delta
                 + (2 * (n : ℝ)) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ))}
      > 1 - Real.exp (-t)
:= by
  /- @proof-region region.root.290f9aebb973 begin -/
  classical
  let eps : Fin n → Ω → ℝ := fun i ω => resid (Y i ω) (X i ω) betaStar
  let Z : Fin n → Ω → ℝ := fun i ω => if |eps i ω| > tau / 2 then (1 : ℝ) else 0
  let p : Fin n → ℝ := fun i => μ.real {ω | |eps i ω| > tau / 2}
  let barp : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, p i
  let barZ : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω
  let z : ℝ := Real.sqrt (t / (2 * (n : ℝ)))
  let Bterm : ℝ := (2 * (n : ℝ)) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)
  let A0 : ℝ := (2 / tau) ^ (1 + delta) * vDelta μ Y X betaStar delta
  let GA : Set Ω :=
    {ω | (empiricalGram n (fun i j => X i ω j)).PosDef ∧
      ∀ v : Fin d → ℝ,
        c_l * Statlib.HighDim.Vocabulary.l2NormSq v ≤
          dotProduct v ((empiricalGram n (fun i j => X i ω j)).mulVec v) ∧
        dotProduct v ((empiricalGram n (fun i j => X i ω j)).mulVec v) ≤
          c_u * Statlib.HighDim.Vocabulary.l2NormSq v}
  let T : Set Ω := {ω | barZ ω > barp + z}
  let E : Set Ω :=
    {ω | ∀ r : ℝ, 0 < r →
      2 * maxL2Norm (fun i j => X i ω j) * r < tau →
      ∀ β : Fin d → ℝ, ell2Norm (β - betaStar) ≤ r →
        lambdaMin (huberHessian n (fun i j => X i ω j) (fun i => Y i ω) tau β) ≥
          (1 - (2 * maxL2Norm (fun i j => X i ω j) * r / tau) ^ 2) * c_l
            - (maxL2Norm (fun i j => X i ω j)) ^ 2 * (A0 + Bterm)}
  have hz : z = Bterm := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have htn : (0 : ℝ) ≤ t := le_of_lt ht
    have h2nn : (0 : ℝ) ≤ 2 * (n : ℝ) := le_of_lt h2n
    rw [show z = Real.sqrt (t / (2 * (n : ℝ))) from rfl]
    rw [Real.sqrt_eq_rpow, Real.div_rpow htn h2nn]
    rw [show Bterm = (2 * (n : ℝ)) ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) from rfl]
    rw [Real.rpow_neg h2nn]
    ring
  have hmarkov : barp ≤ A0 := by
    have h := averaged_markov_threshold_probability_caeb8b88 μ n d hn hd Y X betaStar
      hY hX tau delta htau hdelta0 hmoment
    simpa [barp, p, eps, A0] using h
  have hTdata := strict_lattice_hoeffding_tail_4767d7e8 μ n d hn hd Y X betaStar hY hX hiid
    tau t htau ht
  have hTmeas : MeasurableSet T := by
    simpa [T, barZ, barp, z, Z, p, eps] using hTdata.1
  have hTprob : μ.real T < Real.exp (-t) := by
    simpa [T, barZ, barp, z, Z, p, eps] using hTdata.2
  have hnull1 : μ GAᶜ = 0 := by
    change μ {ω | ¬ ((empiricalGram n (fun i j => X i ω j)).PosDef ∧
      ∀ v : Fin d → ℝ,
        c_l * Statlib.HighDim.Vocabulary.l2NormSq v ≤
          dotProduct v ((empiricalGram n (fun i j => X i ω j)).mulVec v) ∧
        dotProduct v ((empiricalGram n (fun i j => X i ω j)).mulVec v) ≤
          c_u * Statlib.HighDim.Vocabulary.l2NormSq v)} = 0
    exact ae_iff.mp hcond1
  have hGnull : μ GAᶜ = 0 := hnull1
  have hdet : ∀ ω ∈ GA, ∀ r : ℝ, 0 < r →
      2 * maxL2Norm (fun i j => X i ω j) * r < tau →
      ∀ β : Fin d → ℝ, ell2Norm (β - betaStar) ≤ r →
      lambdaMin (huberHessian n (fun i j => X i ω j) (fun i => Y i ω) tau β) ≥
        (1 - (2 * maxL2Norm (fun i j => X i ω j) * r / tau) ^ 2) * c_l
          - (maxL2Norm (fun i j => X i ω j)) ^ 2 * barZ ω := by
    intro ω hω r hr htrunc β hβ
    have hGram : ∀ v : Fin d → ℝ,
        c_l * Statlib.HighDim.Vocabulary.l2NormSq v ≤
          dotProduct v ((empiricalGram n (fun i j => X i ω j)).mulVec v) := by
      intro v
      exact (hω.2 v).1
    have hbound := deterministic_huber_hessian_uniform_bound_a57981a8 n d hn hd
      (fun i j => X i ω j) (fun i => Y i ω) betaStar tau r c_l htau hr hcl hGram htrunc
    have hb := hbound β hβ
    simpa [barZ, Z, eps] using hb
  have hGsub : GA ∩ Tᶜ ⊆ E := by
    intro ω hω
    have hωG : ω ∈ GA := hω.1
    have hωT : ω ∉ T := hω.2
    intro r hr htrunc β hβ
    by_contra hnot
    have hlt :
        lambdaMin (huberHessian n (fun i j => X i ω j) (fun i => Y i ω) tau β) <
          (1 - (2 * maxL2Norm (fun i j => X i ω j) * r / tau) ^ 2) * c_l
            - (maxL2Norm (fun i j => X i ω j)) ^ 2 * (A0 + Bterm) := lt_of_not_ge hnot
    have hlow := hdet ω hωG r hr htrunc β hβ
    let M : ℝ := maxL2Norm (fun i j => X i ω j)
    have hAB :
        (1 - (2 * M * r / tau) ^ 2) * c_l - M ^ 2 * barZ ω <
          (1 - (2 * M * r / tau) ^ 2) * c_l - M ^ 2 * (A0 + Bterm) := by
      exact lt_of_le_of_lt hlow hlt
    have hmul : 0 < M ^ 2 * (barZ ω - (A0 + Bterm)) := by
      nlinarith [hAB]
    have hMsq_nonneg : 0 ≤ M ^ 2 := sq_nonneg M
    have hdiff : 0 < barZ ω - (A0 + Bterm) := by
      rcases eq_or_lt_of_le hMsq_nonneg with hzero | hpos
      · rw [← hzero] at hmul
        simp at hmul
      · by_contra hle
        have hdnonpos : barZ ω - (A0 + Bterm) ≤ 0 := le_of_not_gt hle
        have : M ^ 2 * (barZ ω - (A0 + Bterm)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hdnonpos
        linarith
    have hbar_gt : barZ ω > barp + z := by
      have h1 : A0 + Bterm < barZ ω := by linarith
      have h1' : A0 + z < barZ ω := by simpa [hz] using h1
      linarith
    exact hωT hbar_gt
  have hTsub : Tᶜ ⊆ E ∪ GAᶜ := by
    intro ω hω
    by_cases hωG : ω ∈ GA
    · left
      exact hGsub ⟨hωG, hω⟩
    · right
      exact hωG
  have hμTleE_enn : μ Tᶜ ≤ μ E := by
    calc
      μ Tᶜ ≤ μ (E ∪ GAᶜ) := measure_mono hTsub
      _ ≤ μ E + μ GAᶜ := measure_union_le E GAᶜ
      _ = μ E := by rw [hGnull, add_zero]
  have hμTleE : μ.real Tᶜ ≤ μ.real E := by
    exact ENNReal.toReal_mono (measure_ne_top μ E) hμTleE_enn
  have hcompReal : μ.real Tᶜ = 1 - μ.real T := by
    rw [measureReal_compl hTmeas]
    simp
  have hTcomp_gt : μ.real Tᶜ > 1 - Real.exp (-t) := by
    rw [hcompReal]
    linarith
  have hfinal : μ.real E > 1 - Real.exp (-t) := lt_of_lt_of_le hTcomp_gt hμTleE
  simpa [E, A0, Bterm] using hfinal
  /- @proof-region region.root.290f9aebb973 end -/

end Statlib.Imported

-- Paper root revision 3bc05e24-01de-4ab3-96a3-9ce8a0042f31

