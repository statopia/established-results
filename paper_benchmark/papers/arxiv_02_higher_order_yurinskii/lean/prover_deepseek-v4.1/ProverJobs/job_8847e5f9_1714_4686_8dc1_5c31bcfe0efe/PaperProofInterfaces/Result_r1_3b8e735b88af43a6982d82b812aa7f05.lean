import Lean
import ProverJobs.job_paper_ea6a1692b4c842a79ae9ac972b70baf2.ExternalNodes.Node_27e984de0f51470f9e58
import ProverJobs.job_paper_ea6a1692b4c842a79ae9ac972b70baf2.ExternalNodes.Node_97db519ad1d74dffb774
import ProverJobs.job_paper_ea6a1692b4c842a79ae9ac972b70baf2.ExternalNodes.Node_f36dcee5171049e5981c
import ProverJobs.job_paper_ea6a1692b4c842a79ae9ac972b70baf2.Vocabulary
import ProverJobs.job_paper_ea6a1692b4c842a79ae9ac972b70baf2.ProvedNodes
import ProverJobs.job_paper_ea6a1692b4c842a79ae9ac972b70baf2.Base

namespace PaperProofTasks.job_paper_ea6a1692b4c842a79ae9ac972b70baf2

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_ea6a1692b4c842a79ae9ac972b70baf2.{u}
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (X Y : Fin n → Ω → Fin d → ℝ)
    (hX : ∀ i : Fin n, Measurable (X i)) (hY : ∀ i : Fin n, Measurable (Y i))
    (hXind : iIndepFun X μ) (hYind : iIndepFun Y μ)
    (k : ℕ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hmom : ∀ i : Fin n,
      Integrable (fun ω =>
        lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) + lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)) μ)
    (m : ℕ) (hmk : m ≤ k)
    (hmomconst : ∀ α : Fin d → ℕ, 1 ≤ ∑ j : Fin d, α j → (∑ j : Fin d, α j) ≤ m →
      (∃ cX : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (X i ω) ∂μ) = cX) ∧
      (∃ cY : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (Y i ω) ∂μ) = cY))
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (kell : ℕ → ℕ) (hkell : ∀ ℓ : ℕ, m < ℓ → ℓ ≤ k → kell ℓ ≤ m) :
    (∀ (t η : ℝ), 0 < t → 0 < η → ∀ A : Set (Fin d → ℝ), MeasurableSet A →
      μ.real {ω : Ω | sumVec X ω ∈ A} -
          μ.real {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} ≤
        2 * Real.exp (-(t ^ 2) / 2)
        + (n : ℝ) * betaBar X Y μ p k γ * (phi d p t) ^ k / η ^ ((k : ℝ) + γ)
        + Delta X Y μ k (phi d p t / η)
        + Gamma X Y μ m k γ kell p η (phi d p t / η)) ∧
    (∀ (η : ℝ), 0 < η →
      (∀ s : ℝ, 0 < s → Delta X Y μ k s = 0 ∧ Gamma X Y μ m k γ kell p η s = 0) →
      0 < betaBar X Y μ p k γ →
      ∀ A : Set (Fin d → ℝ), MeasurableSet A →
        μ.real {ω : Ω | sumVec X ω ∈ A} -
            μ.real {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} ≤
          3 * (n : ℝ) * betaBar X Y μ p k γ / η ^ ((k : ℝ) + γ) *
            (phi d p (Real.sqrt (2 * max 0 (Real.log
              (η ^ ((k : ℝ) + γ) /
                ((n : ℝ) * betaBar X Y μ p k γ * (psi d p) ^ k))))) ^ k)) ∧
    (betaBar X Y μ p k γ = 0 →
      (∀ᵐ ω ∂μ, sumVec X ω = 0 ∧ sumVec Y ω = 0) ∧
      (∀ (η : ℝ), 0 < η → ∀ A : Set (Fin d → ℝ), MeasurableSet A →
        μ.real {ω : Ω | sumVec X ω ∈ A} -
          μ.real {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} ≤ 0))
:= by
  /- @proof-region region.root.9d056b822df9 begin -/
  have hgeneral :
      ∀ (t η : ℝ), 0 < t → 0 < η →
        ∀ A : Set (Fin d → ℝ), MeasurableSet A →
          μ.real {ω : Ω | sumVec X ω ∈ A} -
              μ.real {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} ≤
            2 * Real.exp (-(t ^ 2) / 2) +
              (n : ℝ) * betaBar X Y μ p k γ * (phi d p t) ^ k / η ^ ((k : ℝ) + γ) +
            Delta X Y μ k (phi d p t / η) +
              Gamma X Y μ m k γ kell p η (phi d p t / η) := by
    intro t η ht hη A hA
    let r : ℝ := phi d p t
    have hr0 : 0 < r := by
      dsimp [r]
      unfold phi
      by_cases hp_top : p = ⊤
      · simp [hp_top]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg _)) ht
      · simp [hp_top]
        split_ifs with hp2
        · have hp_pos : 0 < p.toReal :=
            ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) hp_top
          have hd0 : (0 : ℝ) < (d : ℝ) := by
            exact_mod_cast (lt_of_lt_of_le zero_lt_one hd)
          have h1 : 0 < Real.sqrt p.toReal * (d : ℝ) ^ p.toReal⁻¹ :=
            mul_pos (Real.sqrt_pos.mpr hp_pos) (Real.rpow_pos_of_pos hd0 _)
          have h2 : 0 < (d : ℝ) ^ (p.toReal⁻¹ - 2⁻¹) * t :=
            mul_pos (Real.rpow_pos_of_pos hd0 _) ht
          exact add_pos h1 h2
        · have hp_pos : 0 < p.toReal :=
            ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) hp_top
          have hd0 : (0 : ℝ) < (d : ℝ) := by
            exact_mod_cast (lt_of_lt_of_le zero_lt_one hd)
          have h1 : 0 < Real.sqrt p.toReal * (d : ℝ) ^ p.toReal⁻¹ :=
            mul_pos (Real.sqrt_pos.mpr hp_pos) (Real.rpow_pos_of_pos hd0 _)
          exact add_pos h1 ht
    let σ : ℝ := η / r
    have hσ : 0 < σ := div_pos hη hr0
    have hF1 :=
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.paper_795f9eff809141f5add1d76d4aafeac7
        d hd A hA p hp η σ hη hσ
    have hF2 :=
      PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.paper_cd7938f839ae494199850301b3ec64a7
        μ n d hn hd X Y hX hY hXind hYind k γ hγ0 hγ1 hmom m hmk hmomconst p hp kell hkell A hA η hη σ hσ
    have hvecX :
        (PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.sumVec X :
            Ω → Fin d → ℝ) = sumVec X := by
      funext ω
      unfold PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.sumVec
        Statlib.Imported.sumVec
      rfl
    have hg_eq : ∀ x : Fin d → ℝ,
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.gSmooth A p η x =
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG A p η x := by
      intro x
      unfold PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.gSmooth
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.distSet
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.strictEnlarge
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.lpNorm
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.lpNorm
      simp only [max_comm]
    have hfsmooth :
        (fun x : Fin d → ℝ =>
          PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.fSmooth A p η σ x) =
        (fun x => PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ x) := by
      funext x
      unfold PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.fSmooth
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF
      simp only [hg_eq]
    have hvecY :
        (PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.sumVec Y :
            Ω → Fin d → ℝ) = sumVec Y := by
      funext ω
      unfold PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.sumVec
        Statlib.Imported.sumVec
      rfl
    have hbeta :
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.betaBar
            X Y μ p k γ = betaBar X Y μ p k γ := by
      unfold PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.betaBar
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.betaI
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.lpNorm
        Statlib.Imported.betaBar Statlib.Imported.betaI Statlib.Imported.lpNorm
      rfl
    have hDelta : ∀ s : ℝ,
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.Delta
            X Y μ k s = Delta X Y μ k s := by
      intro s
      unfold PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.Delta
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.multiSum
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.deltaBar
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.deltaI
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.multiFact
        Statlib.Imported.Delta Statlib.Imported.multiSum Statlib.Imported.deltaBar
        Statlib.Imported.deltaI Statlib.Imported.multiFact
      rfl
    have hGamma :
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.Gamma
            X Y μ m k γ kell p η (1 / σ) =
          Gamma X Y μ m k γ kell p η (1 / σ) := by
      unfold PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.Gamma
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.betaBar
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.betaI
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.lpNorm
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.multiSum
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.deltaI
        PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported.multiFact
        Statlib.Imported.Gamma Statlib.Imported.betaBar Statlib.Imported.betaI
        Statlib.Imported.lpNorm Statlib.Imported.multiSum Statlib.Imported.deltaI
        Statlib.Imported.multiFact
      rfl
    have hlp1 : ∀ v : Fin d → ℝ,
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.lpNorm p v =
          lpNorm p v := by
      intro v
      unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.lpNorm
        Statlib.Imported.lpNorm
      rfl
    have hlp3 : ∀ v : Fin d → ℝ,
        PaperProofTasks.job_paper_17b54b83acfd407fa0c9835f96a50b93.Statlib.Imported.lpNorm p v =
          lpNorm p v := by
      intro v
      unfold PaperProofTasks.job_paper_17b54b83acfd407fa0c9835f96a50b93.Statlib.Imported.lpNorm
        Statlib.Imported.lpNorm
      rfl
    have hphi3 :
        PaperProofTasks.job_paper_17b54b83acfd407fa0c9835f96a50b93.Statlib.Imported.phi d p t =
          phi d p t := by
      unfold PaperProofTasks.job_paper_17b54b83acfd407fa0c9835f96a50b93.Statlib.Imported.phi
        Statlib.Imported.phi
      rfl
    have hEnlarge :
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge
            A p (3 * η) = enlarge A p (3 * η) := by
      unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge
        Statlib.Imported.enlarge
      simp only [hlp1]
    have hind : ∀ x : Fin d → ℝ,
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.indicatorOne A x =
          A.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.indicatorOne
      rfl
    let μG : Measure (Fin d → ℝ) := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d
    haveI : IsProbabilityMeasure μG :=
      Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability d
    have htaildef :
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.gaussianTail d p η σ =
          μG.real {z : Fin d → ℝ |
            PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.lpNorm p z > η / σ} := by
      unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.gaussianTail
      rfl
    have hF3 :=
      PaperProofTasks.job_paper_17b54b83acfd407fa0c9835f96a50b93.Statlib.Imported.paper_17b54b83acfd407fa0c9835f96a50b93
        μG d hd id measurable_id (by simp [μG]) p hp t (le_of_lt ht)
    have hε : PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.gaussianTail d p η σ ≤
        Real.exp (-(t ^ 2) / 2) := by
      rw [htaildef]
      have hF3' : μG.real {z : Fin d → ℝ | lpNorm p z > phi d p t} ≤
          Real.exp (-(t ^ 2) / 2) := by
        simpa [hlp3, hphi3] using hF3
      change μG.real {z : Fin d → ℝ |
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.lpNorm p z > η / σ} ≤ _
      rw [show η / σ = r by dsimp [σ]; field_simp [hη.ne']]
      have hset : {z : Fin d → ℝ |
          PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.lpNorm p z > r} =
          {z : Fin d → ℝ | lpNorm p z > phi d p t} := by
        ext z
        simp [hlp1, r]
      rwa [hset]
    let f : (Fin d → ℝ) → ℝ :=
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ
    let ε : ℝ :=
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.gaussianTail d p η σ
    have hε_le_exp : ε ≤ Real.exp (-(t ^ 2) / 2) := hε
    have hε_nonneg : 0 ≤ ε := by
      dsimp [ε]
      rw [htaildef]
      exact MeasureTheory.measureReal_nonneg
    have hε_le_one : ε ≤ 1 := by
      dsimp [ε]
      rw [htaildef]
      calc
        μG.real {z : Fin d → ℝ |
            PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.lpNorm p z > η / σ} ≤
            μG.real Set.univ := MeasureTheory.measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp
    have hF2' :
        (∫ ω, f (sumVec X ω) - f (sumVec Y ω) ∂μ) ≤
          (n : ℝ) * betaBar X Y μ p k γ / (σ ^ k * η ^ γ) +
            Delta X Y μ k (1 / σ) + Gamma X Y μ m k γ kell p η (1 / σ) := by
      simpa [f, hfsmooth, hvecX, hvecY, hbeta, hDelta, hGamma] using hF2
    have hSX : Measurable (sumVec X) := by
      rw [measurable_pi_iff]
      intro j
      simpa [sumVec] using Finset.measurable_sum Finset.univ
        (fun i _ => (measurable_pi_apply j).comp (hX i))
    have hSY : Measurable (sumVec Y) := by
      rw [measurable_pi_iff]
      intro j
      simpa [sumVec] using Finset.measurable_sum Finset.univ
        (fun i _ => (measurable_pi_apply j).comp (hY i))
    let B : Set (Fin d → ℝ) := enlarge A p (3 * η)
    have hBmeas : MeasurableSet B := by
      have hlp_cont : Continuous (fun x : Fin d → ℝ => lpNorm p x) := by
        unfold lpNorm
        by_cases hp_top : p = ⊤
        · simp only [hp_top, ↓reduceIte]
          have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          have hcont_sup'_pi : Continuous
              (Finset.univ.sup' huniv_ne (fun j : Fin d => fun x : Fin d → ℝ => |x j|)) := by
            apply Continuous.finset_sup'
            intro j _
            exact (continuous_apply j).abs
          have hcont_sup' : Continuous (fun x : Fin d → ℝ =>
              Finset.univ.sup' huniv_ne (fun j : Fin d => |x j|)) := by
            have hfun_point : Finset.univ.sup' huniv_ne
                (fun j : Fin d => fun x : Fin d → ℝ => |x j|) =
                (fun x : Fin d → ℝ => Finset.univ.sup' huniv_ne (fun j : Fin d => |x j|)) := by
              funext x
              exact Finset.sup'_apply huniv_ne (fun j x => |x j|) x
            rw [hfun_point] at hcont_sup'_pi
            exact hcont_sup'_pi
          have hfun : (fun x : Fin d → ℝ => sSup (Set.range fun j : Fin d => |x j|)) =
              (fun x : Fin d → ℝ =>
                Finset.univ.sup' huniv_ne (fun j : Fin d => |x j|)) := by
            funext x
            haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
            apply le_antisymm
            · apply csSup_le (Set.range_nonempty (fun j : Fin d => |x j|))
              rintro _ ⟨j, rfl⟩
              exact Finset.le_sup' (s := Finset.univ) (fun j : Fin d => |x j|) (Finset.mem_univ j)
            · apply Finset.sup'_le huniv_ne
              intro j _
              exact le_csSup ((Set.finite_range (fun j : Fin d => |x j|)).bddAbove)
                (Set.mem_range_self j)
          rw [hfun]
          exact hcont_sup'
        · simp only [hp_top, ↓reduceIte]
          have hp_pos : 0 < p.toReal :=
            ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) hp_top
          have hcoord : ∀ j : Fin d,
              Continuous (fun x : Fin d → ℝ => |x j| ^ p.toReal) := by
            intro j
            exact (Real.continuous_rpow_const hp_pos.le).comp (continuous_apply j).abs
          have hsum : Continuous (fun x : Fin d → ℝ =>
              ∑ j : Fin d, |x j| ^ p.toReal) := by
            have hsum_finset : ∀ s : Finset (Fin d),
                Continuous (fun x : Fin d → ℝ => ∑ j ∈ s, |x j| ^ p.toReal) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simpa using continuous_const
              | insert a s ha ih =>
                  have hins := (hcoord a).add ih
                  simpa [Finset.sum_insert ha] using hins
            simpa using hsum_finset Finset.univ
          have hexp_nonneg : 0 ≤ 1 / p.toReal := div_nonneg zero_le_one hp_pos.le
          exact (Real.continuous_rpow_const hexp_nonneg).comp hsum
      have hBopen : IsOpen B := by
        dsimp [B]
        unfold enlarge
        have hEq : {x : Fin d → ℝ | ∃ y ∈ A, lpNorm p (x - y) < 3 * η} =
            ⋃ y : A, {x : Fin d → ℝ | lpNorm p (x - (y : Fin d → ℝ)) < 3 * η} := by
          ext x
          simp only [Set.mem_setOf_eq, Set.mem_iUnion]
          constructor
          · rintro ⟨y, hy, hdist⟩
            exact ⟨⟨y, hy⟩, hdist⟩
          · rintro ⟨⟨y, hy⟩, hdist⟩
            exact ⟨y, hy, hdist⟩
        rw [hEq]
        apply isOpen_iUnion
        intro y
        have hcont_y : Continuous (fun x : Fin d → ℝ => lpNorm p (x - (y : Fin d → ℝ))) :=
          hlp_cont.comp (continuous_id.sub continuous_const)
        exact isOpen_Iio.preimage hcont_y
      exact hBopen.measurableSet
    have hpreA : MeasurableSet {ω : Ω | sumVec X ω ∈ A} := hA.preimage hSX
    have hpreB : MeasurableSet {ω : Ω | sumVec Y ω ∈ B} := hBmeas.preimage hSY
    have hindB : ∀ x : Fin d → ℝ,
        PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.indicatorOne
            (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge A p (3 * η)) x =
          B.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      rw [hEnlarge]
      unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.indicatorOne
      rfl
    have hf_bounds : ∀ x : Fin d → ℝ, 0 ≤ f x ∧ f x ≤ 1 := by
      intro x
      have hlo := (hF1.2.2.2 x).1
      have hup := (hF1.2.2.2 x).2
      have hA0 : 0 ≤ PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.indicatorOne A x := by
        unfold PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.indicatorOne
        by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
      have hB1 := hindB x
      have hB_le : PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.indicatorOne
          (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge A p (3 * η)) x ≤ 1 := by
        rw [hB1]
        by_cases hx : x ∈ B <;> simp [Set.indicator, hx]
      constructor
      · have h1 : 0 ≤ 1 - ε := by linarith
        exact le_trans (mul_nonneg h1 hA0) hlo
      · have hmul : (1 - ε) *
            PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.indicatorOne
              (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge A p (3 * η)) x ≤ 1 - ε := by
          calc
            (1 - ε) * PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.indicatorOne
                (PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge A p (3 * η)) x ≤
                (1 - ε) * 1 := mul_le_mul_of_nonneg_left hB_le (by linarith)
            _ = 1 - ε := by ring
        linarith
    have hf_meas : Measurable f := hF1.1.continuous.measurable
    have hfSX_meas : Measurable (fun ω : Ω => f (sumVec X ω)) := hf_meas.comp hSX
    have hfSY_meas : Measurable (fun ω : Ω => f (sumVec Y ω)) := hf_meas.comp hSY
    have hfSX_int : Integrable (fun ω : Ω => f (sumVec X ω)) μ := by
      refine MeasureTheory.Integrable.of_bound hfSX_meas.aestronglyMeasurable 1 ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_bounds _).1]
      exact (hf_bounds _).2
    have hfSY_int : Integrable (fun ω : Ω => f (sumVec Y ω)) μ := by
      refine MeasureTheory.Integrable.of_bound hfSY_meas.aestronglyMeasurable 1 ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_bounds _).1]
      exact (hf_bounds _).2
    have hIA_meas_fun : Measurable (fun ω : Ω =>
        A.indicator (fun _ => (1 : ℝ)) (sumVec X ω)) := by
      simpa [Set.indicator, Set.mem_setOf_eq] using
        (measurable_const : Measurable (fun _ : Ω => (1 : ℝ))).indicator hpreA
    have hIB_meas_fun : Measurable (fun ω : Ω =>
        B.indicator (fun _ => (1 : ℝ)) (sumVec Y ω)) := by
      simpa [Set.indicator, Set.mem_setOf_eq] using
        (measurable_const : Measurable (fun _ : Ω => (1 : ℝ))).indicator hpreB
    have hIA_int : Integrable (fun ω : Ω =>
        A.indicator (fun _ => (1 : ℝ)) (sumVec X ω)) μ := by
      refine MeasureTheory.Integrable.of_bound hIA_meas_fun.aestronglyMeasurable 1 ?_
      filter_upwards with ω
      by_cases hx : sumVec X ω ∈ A <;> simp [Set.indicator, hx]
    have hIB_int : Integrable (fun ω : Ω =>
        B.indicator (fun _ => (1 : ℝ)) (sumVec Y ω)) μ := by
      refine MeasureTheory.Integrable.of_bound hIB_meas_fun.aestronglyMeasurable 1 ?_
      filter_upwards with ω
      by_cases hx : sumVec Y ω ∈ B <;> simp [Set.indicator, hx]
    have hIA_int_eq :
        (∫ ω : Ω, A.indicator (fun _ => (1 : ℝ)) (sumVec X ω) ∂μ) =
          μ.real {ω : Ω | sumVec X ω ∈ A} := by
      have hfun : (fun ω : Ω => A.indicator (fun _ => (1 : ℝ)) (sumVec X ω)) =
          ({ω : Ω | sumVec X ω ∈ A}.indicator (fun _ => (1 : ℝ))) := by
        funext ω
        simp [Set.indicator, Set.mem_setOf_eq]
      rw [hfun]
      simpa using (MeasureTheory.integral_indicator_one (μ := μ) hpreA)
    have hIB_int_eq :
        (∫ ω : Ω, B.indicator (fun _ => (1 : ℝ)) (sumVec Y ω) ∂μ) =
          μ.real {ω : Ω | sumVec Y ω ∈ B} := by
      have hfun : (fun ω : Ω => B.indicator (fun _ => (1 : ℝ)) (sumVec Y ω)) =
          ({ω : Ω | sumVec Y ω ∈ B}.indicator (fun _ => (1 : ℝ))) := by
        funext ω
        simp [Set.indicator, Set.mem_setOf_eq]
      rw [hfun]
      simpa using (MeasureTheory.integral_indicator_one (μ := μ) hpreB)
    have hpoint1 : ∀ ω : Ω,
        A.indicator (fun _ => (1 : ℝ)) (sumVec X ω) - f (sumVec X ω) ≤ ε := by
      intro ω
      have hlo := (hF1.2.2.2 (sumVec X ω)).1
      rw [hind (sumVec X ω)] at hlo
      have hIA01 : A.indicator (fun _ => (1 : ℝ)) (sumVec X ω) ≤ 1 := by
        by_cases hx : sumVec X ω ∈ A <;> simp [Set.indicator, hx]
      have hIA0 : 0 ≤ A.indicator (fun _ => (1 : ℝ)) (sumVec X ω) := by
        by_cases hx : sumVec X ω ∈ A <;> simp [Set.indicator, hx]
      have hle : A.indicator (fun _ => (1 : ℝ)) (sumVec X ω) - f (sumVec X ω) ≤
          ε * A.indicator (fun _ => (1 : ℝ)) (sumVec X ω) := by linarith
      exact le_trans hle (by
        calc
          ε * A.indicator (fun _ => (1 : ℝ)) (sumVec X ω) ≤ ε * 1 :=
            mul_le_mul_of_nonneg_left hIA01 hε_nonneg
          _ = ε := by ring)
    have hpoint2 : ∀ ω : Ω,
        f (sumVec Y ω) - B.indicator (fun _ => (1 : ℝ)) (sumVec Y ω) ≤ ε := by
      intro ω
      have hup := (hF1.2.2.2 (sumVec Y ω)).2
      rw [hindB (sumVec Y ω)] at hup
      have hIB0 : 0 ≤ B.indicator (fun _ => (1 : ℝ)) (sumVec Y ω) := by
        by_cases hx : sumVec Y ω ∈ B <;> simp [Set.indicator, hx]
      have hle : f (sumVec Y ω) - B.indicator (fun _ => (1 : ℝ)) (sumVec Y ω) ≤
          ε - ε * B.indicator (fun _ => (1 : ℝ)) (sumVec Y ω) := by linarith
      have hnonneg : 0 ≤ ε * B.indicator (fun _ => (1 : ℝ)) (sumVec Y ω) :=
        mul_nonneg hε_nonneg hIB0
      linarith
    have hInt1 :
        (∫ ω : Ω, A.indicator (fun _ => (1 : ℝ)) (sumVec X ω) ∂μ) -
            (∫ ω : Ω, f (sumVec X ω) ∂μ) ≤ ε := by
      rw [← integral_sub hIA_int hfSX_int]
      calc
        (∫ ω : Ω, (A.indicator (fun _ => (1 : ℝ)) (sumVec X ω) - f (sumVec X ω)) ∂μ) ≤
            ∫ _ : Ω, ε ∂μ := by
          apply integral_mono
          · exact hIA_int.sub hfSX_int
          · exact integrable_const ε
          · exact hpoint1
        _ = ε := by simp
    have hInt2 :
        (∫ ω : Ω, f (sumVec Y ω) ∂μ) -
            (∫ ω : Ω, B.indicator (fun _ => (1 : ℝ)) (sumVec Y ω) ∂μ) ≤ ε := by
      rw [← integral_sub hfSY_int hIB_int]
      calc
        (∫ ω : Ω, (f (sumVec Y ω) - B.indicator (fun _ => (1 : ℝ)) (sumVec Y ω)) ∂μ) ≤
            ∫ _ : Ω, ε ∂μ := by
          apply integral_mono
          · exact hfSY_int.sub hIB_int
          · exact integrable_const ε
          · exact hpoint2
        _ = ε := by simp
    have hF2_int :
        (∫ ω : Ω, f (sumVec X ω) ∂μ) - (∫ ω : Ω, f (sumVec Y ω) ∂μ) ≤
          (n : ℝ) * betaBar X Y μ p k γ / (σ ^ k * η ^ γ) +
            Delta X Y μ k (1 / σ) + Gamma X Y μ m k γ kell p η (1 / σ) := by
      rw [← integral_sub hfSX_int hfSY_int]
      exact hF2'
    have hmain :
        μ.real {ω : Ω | sumVec X ω ∈ A} -
            μ.real {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} ≤
          ε + ((n : ℝ) * betaBar X Y μ p k γ / (σ ^ k * η ^ γ) +
            Delta X Y μ k (1 / σ) + Gamma X Y μ m k γ kell p η (1 / σ)) + ε := by
      rw [← hIA_int_eq, ← hIB_int_eq]
      dsimp [B] at hIB_int_eq
      have hsplit :
          (∫ ω : Ω, A.indicator (fun _ => (1 : ℝ)) (sumVec X ω) ∂μ) -
              (∫ ω : Ω, B.indicator (fun _ => (1 : ℝ)) (sumVec Y ω) ∂μ) =
            ((∫ ω : Ω, A.indicator (fun _ => (1 : ℝ)) (sumVec X ω) ∂μ) -
                (∫ ω : Ω, f (sumVec X ω) ∂μ)) +
              ((∫ ω : Ω, f (sumVec X ω) ∂μ) -
                (∫ ω : Ω, f (sumVec Y ω) ∂μ)) +
              ((∫ ω : Ω, f (sumVec Y ω) ∂μ) -
                (∫ ω : Ω, B.indicator (fun _ => (1 : ℝ)) (sumVec Y ω) ∂μ)) := by ring
      rw [hsplit]
      exact add_le_add (add_le_add hInt1 hF2_int) hInt2
    have harg : (1 / σ) = phi d p t / η := by
      dsimp [σ, r]
      field_simp [hη.ne', hr0.ne']
    have hden : 1 / (σ ^ k * η ^ γ) = r ^ k / η ^ ((k : ℝ) + γ) := by
      have hηpow_pos : 0 < η ^ γ := Real.rpow_pos_of_pos hη γ
      have hηk_pos : 0 < η ^ k := pow_pos hη k
      have hrk_pos : 0 < r ^ k := pow_pos hr0 k
      have hsum : η ^ ((k : ℝ) + γ) = η ^ k * η ^ γ := by
        rw [Real.rpow_add hη, Real.rpow_natCast]
      rw [hsum]
      dsimp [σ]
      rw [div_pow]
      field_simp [hη.ne', hr0.ne', hηk_pos.ne', hrk_pos.ne', hηpow_pos.ne']
    have hterm :
        (n : ℝ) * betaBar X Y μ p k γ / (σ ^ k * η ^ γ) =
          (n : ℝ) * betaBar X Y μ p k γ * r ^ k / η ^ ((k : ℝ) + γ) := by
      rw [div_eq_mul_inv, inv_eq_one_div, hden]
      ring
    have hstep :
        ε + ((n : ℝ) * betaBar X Y μ p k γ / (σ ^ k * η ^ γ) +
            Delta X Y μ k (1 / σ) + Gamma X Y μ m k γ kell p η (1 / σ)) + ε =
          (n : ℝ) * betaBar X Y μ p k γ * r ^ k / η ^ ((k : ℝ) + γ) +
            Delta X Y μ k (r / η) + Gamma X Y μ m k γ kell p η (r / η) + 2 * ε := by
      rw [harg, hterm]
      dsimp [r]
      ring
    have hfinal :
        ε + ((n : ℝ) * betaBar X Y μ p k γ / (σ ^ k * η ^ γ) +
            Delta X Y μ k (1 / σ) + Gamma X Y μ m k γ kell p η (1 / σ)) + ε ≤
          2 * Real.exp (-(t ^ 2) / 2) +
              (n : ℝ) * betaBar X Y μ p k γ * phi d p t ^ k / η ^ ((k : ℝ) + γ) +
            Delta X Y μ k (phi d p t / η) +
              Gamma X Y μ m k γ kell p η (phi d p t / η) := by
      calc
        ε + ((n : ℝ) * betaBar X Y μ p k γ / (σ ^ k * η ^ γ) +
              Delta X Y μ k (1 / σ) + Gamma X Y μ m k γ kell p η (1 / σ)) + ε =
            (n : ℝ) * betaBar X Y μ p k γ * phi d p t ^ k / η ^ ((k : ℝ) + γ) +
              Delta X Y μ k (phi d p t / η) +
                Gamma X Y μ m k γ kell p η (phi d p t / η) + 2 * ε := by
          simpa [r] using hstep
        _ ≤ (n : ℝ) * betaBar X Y μ p k γ * phi d p t ^ k / η ^ ((k : ℝ) + γ) +
              Delta X Y μ k (phi d p t / η) +
                Gamma X Y μ m k γ kell p η (phi d p t / η) +
                  2 * Real.exp (-(t ^ 2) / 2) := by
          linarith
        _ = 2 * Real.exp (-(t ^ 2) / 2) +
              (n : ℝ) * betaBar X Y μ p k γ * phi d p t ^ k / η ^ ((k : ℝ) + γ) +
            Delta X Y μ k (phi d p t / η) +
              Gamma X Y μ m k γ kell p η (phi d p t / η) := by ring
    exact le_trans hmain hfinal
  refine ⟨hgeneral, ?_, ?_⟩
  · intro η hη hzero hβ A hA
    let β : ℝ := betaBar X Y μ p k γ
    have hβpos : 0 < β := hβ
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le zero_lt_one hd_ge1
    have hpsi_pos : 0 < psi d p := by
      unfold psi phi
      by_cases hp_top : p = ⊤
      · simp only [if_pos hp_top, add_zero]
        apply Real.sqrt_pos.mpr
        have h2 : (1 : ℝ) < 2 * (d : ℝ) := by nlinarith
        exact mul_pos (by norm_num) (Real.log_pos h2)
      · have hp_pos : 0 < p.toReal :=
          ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) hp_top
        have hfirst : 0 < Real.sqrt p.toReal * (d : ℝ) ^ p.toReal⁻¹ :=
          mul_pos (Real.sqrt_pos.mpr hp_pos) (Real.rpow_pos_of_pos hd0 _)
        rw [if_neg hp_top]
        split_ifs with hp2
        · simpa using hfirst
        · simpa using hfirst
    have hηpow_pos : 0 < η ^ ((k : ℝ) + γ) := Real.rpow_pos_of_pos hη _
    have hpsi_pow_pos : 0 < (psi d p) ^ k := pow_pos hpsi_pos k
    have hdenpos : 0 < (n : ℝ) * β * (psi d p) ^ k :=
      mul_pos (mul_pos hnpos hβpos) hpsi_pow_pos
    let R : ℝ := η ^ ((k : ℝ) + γ) / ((n : ℝ) * β * (psi d p) ^ k)
    let tstar : ℝ := Real.sqrt (2 * max 0 (Real.log R))
    have hRpos : 0 < R := by
      dsimp [R]
      exact div_pos hηpow_pos hdenpos
    have hpsi_le_phi : ∀ t : ℝ, 0 ≤ t → psi d p ≤ phi d p t := by
      intro t ht
      unfold psi phi
      by_cases hp_top : p = ⊤
      · simp only [if_pos hp_top]
        linarith
      · rw [if_neg hp_top]
        split_ifs with hp2
        · have hcoef : 0 ≤ (d : ℝ) ^ (1 / p.toReal - 1 / 2) :=
            (Real.rpow_pos_of_pos hd0 _).le
          have htterm : 0 ≤ (d : ℝ) ^ (1 / p.toReal - 1 / 2) * t :=
            mul_nonneg hcoef ht
          simp only [mul_zero, add_zero]
          linarith
        · simp only [mul_zero, add_zero, zero_add]
          linarith
    rcases le_or_gt R 1 with hRle | hRgt
    · have hlog_nonpos : Real.log R ≤ 0 := by
        simpa using (Real.log_le_log hRpos hRle)
      have htstar0 : tstar = 0 := by
        dsimp [tstar]
        rw [max_eq_left hlog_nonpos, mul_zero, Real.sqrt_zero]
      have hleft_le_one :
          μ.real {ω : Ω | sumVec X ω ∈ A} -
              μ.real {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} ≤ 1 := by
        have h1 : μ.real {ω : Ω | sumVec X ω ∈ A} ≤ 1 := by
          calc
            μ.real {ω : Ω | sumVec X ω ∈ A} ≤ μ.real Set.univ :=
              MeasureTheory.measureReal_mono (Set.subset_univ _)
            _ = 1 := by simp
        have h2 : 0 ≤ μ.real {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} :=
          MeasureTheory.measureReal_nonneg
        linarith
      have hphit : phi d p tstar = psi d p := by
        rw [htstar0]
        simp [psi]
      have hNge : η ^ ((k : ℝ) + γ) ≤ (n : ℝ) * β * (psi d p) ^ k := by
        exact (div_le_one hdenpos).mp (by simpa [R] using hRle)
      have htarget_ge :
          (3 : ℝ) ≤ 3 * (n : ℝ) * betaBar X Y μ p k γ / η ^ ((k : ℝ) + γ) *
              (phi d p tstar) ^ k := by
        rw [hphit]
        calc
          (3 : ℝ) ≤ 3 * ((n : ℝ) * betaBar X Y μ p k γ * (psi d p) ^ k) /
              η ^ ((k : ℝ) + γ) := by
            apply (le_div_iff₀ hηpow_pos).mpr
            nlinarith
          _ = 3 * (n : ℝ) * betaBar X Y μ p k γ / η ^ ((k : ℝ) + γ) *
              (psi d p) ^ k := by ring
      linarith
    · have hlog_pos : 0 < Real.log R := Real.log_pos hRgt
      have hmaxlog : max 0 (Real.log R) = Real.log R := max_eq_right hlog_pos.le
      have htstar_pos : 0 < tstar := by
        dsimp [tstar]
        rw [hmaxlog]
        apply Real.sqrt_pos.mpr
        linarith
      have htstar_sq : tstar ^ 2 = 2 * Real.log R := by
        dsimp [tstar]
        rw [Real.sq_sqrt]
        · rw [hmaxlog]
        · rw [hmaxlog]
          linarith
      have hexpval : Real.exp (-(tstar ^ 2) / 2) = 1 / R := by
        rw [htstar_sq]
        rw [show -(2 * Real.log R) / 2 = -Real.log R by ring]
        rw [Real.exp_neg, Real.exp_log hRpos, one_div]
      have hRinv : 1 / R = ((n : ℝ) * β * (psi d p) ^ k) /
          η ^ ((k : ℝ) + γ) := by
        dsimp [R]
        rw [one_div, inv_div]
      have hphi_ge : psi d p ≤ phi d p tstar := hpsi_le_phi tstar htstar_pos.le
      have hphi_pos : 0 < phi d p tstar := lt_of_lt_of_le hpsi_pos hphi_ge
      have hphi_pow_le : (psi d p) ^ k ≤ (phi d p tstar) ^ k :=
        pow_le_pow_left₀ hpsi_pos.le hphi_ge k
      have hargpos : 0 < phi d p tstar / η := div_pos hphi_pos hη
      have hzero' := hzero (phi d p tstar / η) hargpos
      have hD0 : Delta X Y μ k (phi d p tstar / η) = 0 := hzero'.1
      have hG0 : Gamma X Y μ m k γ kell p η (phi d p tstar / η) = 0 := hzero'.2
      have hgen := hgeneral tstar η htstar_pos hη A hA
      have hgen' :
          μ.real {ω : Ω | sumVec X ω ∈ A} -
              μ.real {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} ≤
            2 * Real.exp (-(tstar ^ 2) / 2) +
              (n : ℝ) * betaBar X Y μ p k γ * (phi d p tstar) ^ k /
                η ^ ((k : ℝ) + γ) := by
        rw [hD0, hG0] at hgen
        simpa using hgen
      have hmul_pow : (n : ℝ) * betaBar X Y μ p k γ * (psi d p) ^ k ≤
          (n : ℝ) * betaBar X Y μ p k γ * (phi d p tstar) ^ k :=
        mul_le_mul_of_nonneg_left hphi_pow_le (mul_nonneg hnpos.le hβpos.le)
      have hdiv_le :
          2 * ((n : ℝ) * betaBar X Y μ p k γ * (psi d p) ^ k) /
              η ^ ((k : ℝ) + γ) ≤
            2 * ((n : ℝ) * betaBar X Y μ p k γ * (phi d p tstar) ^ k) /
              η ^ ((k : ℝ) + γ) := by
        exact div_le_div_of_nonneg_right (by linarith) hηpow_pos.le
      calc
        μ.real {ω : Ω | sumVec X ω ∈ A} -
            μ.real {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} ≤
            2 * Real.exp (-(tstar ^ 2) / 2) +
              (n : ℝ) * betaBar X Y μ p k γ * (phi d p tstar) ^ k /
                η ^ ((k : ℝ) + γ) := hgen'
        _ = 2 * ((n : ℝ) * betaBar X Y μ p k γ * (psi d p) ^ k) /
              η ^ ((k : ℝ) + γ) +
            (n : ℝ) * betaBar X Y μ p k γ * (phi d p tstar) ^ k /
              η ^ ((k : ℝ) + γ) := by
          rw [hexpval]
          rw [hRinv]
          ring
        _ ≤ 2 * ((n : ℝ) * betaBar X Y μ p k γ * (phi d p tstar) ^ k) /
              η ^ ((k : ℝ) + γ) +
            (n : ℝ) * betaBar X Y μ p k γ * (phi d p tstar) ^ k /
              η ^ ((k : ℝ) + γ) := by
          linarith
        _ = 3 * (n : ℝ) * betaBar X Y μ p k γ / η ^ ((k : ℝ) + γ) *
              (phi d p tstar) ^ k := by ring
  · intro hβ
    haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le zero_lt_one hd_ge1
    have lp_cont : ∀ q : ℝ≥0∞, 1 ≤ q →
        Continuous (fun x : Fin d → ℝ => lpNorm q x) := by
      intro q hq
      unfold lpNorm
      by_cases hq_top : q = ⊤
      · simp only [hq_top, ↓reduceIte]
        have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have hcont_sup'_pi : Continuous
            (Finset.univ.sup' huniv_ne (fun j : Fin d => fun x : Fin d → ℝ => |x j|)) := by
          apply Continuous.finset_sup'
          intro j _
          exact (continuous_apply j).abs
        have hcont_sup' : Continuous (fun x : Fin d → ℝ =>
            Finset.univ.sup' huniv_ne (fun j : Fin d => |x j|)) := by
          have hfun_point : Finset.univ.sup' huniv_ne
              (fun j : Fin d => fun x : Fin d → ℝ => |x j|) =
              (fun x : Fin d → ℝ => Finset.univ.sup' huniv_ne (fun j : Fin d => |x j|)) := by
            funext x
            exact Finset.sup'_apply huniv_ne (fun j x => |x j|) x
          rw [hfun_point] at hcont_sup'_pi
          exact hcont_sup'_pi
        have hfun : (fun x : Fin d → ℝ => sSup (Set.range fun j : Fin d => |x j|)) =
            (fun x : Fin d → ℝ =>
              Finset.univ.sup' huniv_ne (fun j : Fin d => |x j|)) := by
          funext x
          apply le_antisymm
          · apply csSup_le (Set.range_nonempty (fun j : Fin d => |x j|))
            rintro _ ⟨j, rfl⟩
            exact Finset.le_sup' (s := Finset.univ) (fun j : Fin d => |x j|) (Finset.mem_univ j)
          · apply Finset.sup'_le huniv_ne
            intro j _
            exact le_csSup ((Set.finite_range (fun j : Fin d => |x j|)).bddAbove)
              (Set.mem_range_self j)
        rw [hfun]
        exact hcont_sup'
      · simp only [hq_top, ↓reduceIte]
        have hq_pos : 0 < q.toReal :=
          ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hq)) hq_top
        have hcoord : ∀ j : Fin d,
            Continuous (fun x : Fin d → ℝ => |x j| ^ q.toReal) := by
          intro j
          exact (Real.continuous_rpow_const hq_pos.le).comp (continuous_apply j).abs
        have hsum : Continuous (fun x : Fin d → ℝ =>
            ∑ j : Fin d, |x j| ^ q.toReal) := by
          have hsum_finset : ∀ s : Finset (Fin d),
              Continuous (fun x : Fin d → ℝ => ∑ j ∈ s, |x j| ^ q.toReal) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert a s ha ih =>
                have hins := (hcoord a).add ih
                simpa [Finset.sum_insert ha] using hins
          simpa using hsum_finset Finset.univ
        have hexp_nonneg : 0 ≤ 1 / q.toReal := div_nonneg zero_le_one hq_pos.le
        exact (Real.continuous_rpow_const hexp_nonneg).comp hsum
    have hlp2_nonneg : ∀ x : Fin d → ℝ, 0 ≤ lpNorm 2 x := by
      intro x
      unfold lpNorm
      rw [if_neg (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      exact Real.rpow_nonneg
        (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg (x j)) _) _
    have hcoord_le_lp2 : ∀ (x : Fin d → ℝ) (j : Fin d), |x j| ≤ lpNorm 2 x := by
      intro x j
      let S : ℝ := ∑ k : Fin d, |x k| ^ (2 : ℝ)
      have hS_nonneg : 0 ≤ S :=
        Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg (x k)) _
      have hterm_le : |x j| ^ (2 : ℝ) ≤ S := by
        dsimp [S]
        exact Finset.single_le_sum
          (fun k _ => Real.rpow_nonneg (abs_nonneg (x k)) _) (Finset.mem_univ j)
      have hpow_le : (|x j| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ S ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (z := (1 / 2 : ℝ))
          (Real.rpow_nonneg (abs_nonneg (x j)) _) hterm_le (by norm_num)
      have hleft : (|x j| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = |x j| := by
        rw [← Real.rpow_mul (abs_nonneg (x j))]
        norm_num
      have hlp2_eq : lpNorm 2 x = S ^ (1 / 2 : ℝ) := by
        dsimp [S]
        unfold lpNorm
        rw [if_neg (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
        norm_num
      rw [hleft, ← hlp2_eq] at hpow_le
      exact hpow_le
    have hcoord_le_lpp : ∀ (x : Fin d → ℝ) (j : Fin d), |x j| ≤ lpNorm p x := by
      intro x j
      by_cases hp_top : p = ⊤
      · unfold lpNorm
        rw [if_pos hp_top]
        apply le_csSup ((Set.finite_range (fun k : Fin d => |x k|)).bddAbove)
        exact ⟨j, rfl⟩
      · have hp_pos : 0 < p.toReal :=
          ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) hp_top
        let Sp : ℝ := ∑ k : Fin d, |x k| ^ p.toReal
        have hSp_nonneg : 0 ≤ Sp :=
          Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg (x k)) _
        have hterm_le : |x j| ^ p.toReal ≤ Sp := by
          dsimp [Sp]
          exact Finset.single_le_sum
            (fun k _ => Real.rpow_nonneg (abs_nonneg (x k)) _) (Finset.mem_univ j)
        have hpow_le : (|x j| ^ p.toReal) ^ (1 / p.toReal) ≤
            Sp ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (x j)) _) hterm_le
            (div_nonneg zero_le_one hp_pos.le)
        have hleft : (|x j| ^ p.toReal) ^ (1 / p.toReal) = |x j| := by
          rw [← Real.rpow_mul (abs_nonneg (x j))]
          have hmul : p.toReal * (1 / p.toReal) = 1 := by
            field_simp [hp_pos.ne']
          rw [hmul, Real.rpow_one]
        have hlpp_eq : lpNorm p x = Sp ^ (1 / p.toReal) := by
          dsimp [Sp]
          unfold lpNorm
          rw [if_neg hp_top]
        rw [hleft, ← hlpp_eq] at hpow_le
        exact hpow_le
    have hlp_p_le : ∀ x : Fin d → ℝ, lpNorm p x ≤ (d : ℝ) * lpNorm 2 x := by
      intro x
      let L : ℝ := lpNorm 2 x
      have hL0 : 0 ≤ L := hlp2_nonneg x
      by_cases hp_top : p = ⊤
      · have hsup_le : sSup (Set.range fun k : Fin d => |x k|) ≤ L := by
          apply csSup_le (Set.range_nonempty (fun k : Fin d => |x k|))
          rintro _ ⟨k, rfl⟩
          exact hcoord_le_lp2 x k
        have hlp_le : lpNorm p x ≤ L := by
          unfold lpNorm
          rw [if_pos hp_top]
          exact hsup_le
        nlinarith
      · have hp_pos : 0 < p.toReal :=
          ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) hp_top
        have hp_one_le : (1 : ℝ) ≤ p.toReal := by
          simpa using (ENNReal.toReal_mono hp_top hp)
        let Sp : ℝ := ∑ k : Fin d, |x k| ^ p.toReal
        have hSp_nonneg : 0 ≤ Sp :=
          Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg (x k)) _
        have hsum_le : Sp ≤ (d : ℝ) * L ^ p.toReal := by
          dsimp [Sp]
          calc
            (∑ k : Fin d, |x k| ^ p.toReal) ≤ ∑ _k : Fin d, L ^ p.toReal := by
              apply Finset.sum_le_sum
              intro k _
              exact Real.rpow_le_rpow (abs_nonneg (x k)) (hcoord_le_lp2 x k) hp_pos.le
            _ = (d : ℝ) * L ^ p.toReal := by simp
        have hpow_le : Sp ^ (1 / p.toReal) ≤
            ((d : ℝ) * L ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow hSp_nonneg hsum_le (div_nonneg zero_le_one hp_pos.le)
        have hmul_rpow : ((d : ℝ) * L ^ p.toReal) ^ (1 / p.toReal) =
            (d : ℝ) ^ (1 / p.toReal) * (L ^ p.toReal) ^ (1 / p.toReal) :=
          Real.mul_rpow hd0.le (Real.rpow_nonneg hL0 _)
        have hLpow : (L ^ p.toReal) ^ (1 / p.toReal) = L := by
          rw [← Real.rpow_mul hL0]
          have hmul : p.toReal * (1 / p.toReal) = 1 := by
            field_simp [hp_pos.ne']
          rw [hmul, Real.rpow_one]
        have hdiv_le_one : 1 / p.toReal ≤ 1 := by
          exact (div_le_iff₀ hp_pos).mpr (by linarith)
        have hdpow_le : (d : ℝ) ^ (1 / p.toReal) ≤ d := by
          simpa using (Real.rpow_le_rpow_of_exponent_le hd_ge1 hdiv_le_one)
        have hlp_eq : lpNorm p x = Sp ^ (1 / p.toReal) := by
          dsimp [Sp]
          unfold lpNorm
          rw [if_neg hp_top]
        rw [hlp_eq]
        calc
          Sp ^ (1 / p.toReal) ≤ ((d : ℝ) * L ^ p.toReal) ^ (1 / p.toReal) := hpow_le
          _ = (d : ℝ) ^ (1 / p.toReal) * L := by rw [hmul_rpow, hLpow]
          _ ≤ d * L := by
            exact mul_le_mul_of_nonneg_right hdpow_le hL0
    have hterm_bound : ∀ x : Fin d → ℝ,
        lpNorm 2 x ^ k * lpNorm p x ^ γ ≤
          (d : ℝ) ^ γ * (1 + lpNorm 2 x ^ ((k : ℝ) + γ)) := by
      intro x
      let L : ℝ := lpNorm 2 x
      let P : ℝ := lpNorm p x
      let j0 : Fin d := Classical.arbitrary _
      have hL0 : 0 ≤ L := hlp2_nonneg x
      have hP0 : 0 ≤ P := le_trans (abs_nonneg (x j0)) (hcoord_le_lpp x j0)
      have hPpow_le : P ^ γ ≤ (d * L) ^ γ :=
        Real.rpow_le_rpow hP0 (hlp_p_le x) hγ0.le
      have hmul_rpow : (d * L) ^ γ = (d : ℝ) ^ γ * L ^ γ :=
        Real.mul_rpow hd0.le hL0
      have hLprod : L ^ k * L ^ γ ≤ 1 + L ^ ((k : ℝ) + γ) := by
        by_cases hLle : L ≤ 1
        · have hLk : L ^ k ≤ 1 := pow_le_one₀ hL0 hLle
          have hLγ : L ^ γ ≤ 1 := Real.rpow_le_one hL0 hLle hγ0.le
          have hLk0 : 0 ≤ L ^ k := pow_nonneg hL0 k
          have hLγ0 : 0 ≤ L ^ γ := Real.rpow_nonneg hL0 γ
          have hprod_le : L ^ k * L ^ γ ≤ 1 := by nlinarith
          have hq0 : 0 ≤ L ^ ((k : ℝ) + γ) := Real.rpow_nonneg hL0 _
          linarith
        · have hLgt1 : 1 < L := lt_of_not_ge hLle
          have hLpos : 0 < L := lt_trans zero_lt_one hLgt1
          have hEq : L ^ k * L ^ γ = L ^ ((k : ℝ) + γ) := by
            rw [← Real.rpow_natCast L k, ← Real.rpow_add hLpos]
          rw [hEq]
          have hq0 : 0 ≤ L ^ ((k : ℝ) + γ) := Real.rpow_nonneg hL0 _
          linarith
      calc
        L ^ k * P ^ γ ≤ L ^ k * (d * L) ^ γ :=
          mul_le_mul_of_nonneg_left hPpow_le (pow_nonneg hL0 k)
        _ = L ^ k * ((d : ℝ) ^ γ * L ^ γ) := by rw [hmul_rpow]
        _ = (d : ℝ) ^ γ * (L ^ k * L ^ γ) := by ring
        _ ≤ (d : ℝ) ^ γ * (1 + L ^ ((k : ℝ) + γ)) :=
          mul_le_mul_of_nonneg_left hLprod (Real.rpow_nonneg hd0.le γ)
    have hprod_zero_imp : ∀ x : Fin d → ℝ,
        lpNorm 2 x ^ k * lpNorm p x ^ γ = 0 → x = 0 := by
      intro x hzero
      by_contra hx
      have hex : ∃ j : Fin d, x j ≠ 0 := by
        by_contra hno
        apply hx
        funext j
        by_contra hj
        exact hno ⟨j, hj⟩
      rcases hex with ⟨j, hj⟩
      have hposj : 0 < |x j| := abs_pos.mpr hj
      have hLpos : 0 < lpNorm 2 x := lt_of_lt_of_le hposj (hcoord_le_lp2 x j)
      have hPpos : 0 < lpNorm p x := lt_of_lt_of_le hposj (hcoord_le_lpp x j)
      have hLkpos : 0 < lpNorm 2 x ^ k := pow_pos hLpos k
      have hPγpos : 0 < lpNorm p x ^ γ := Real.rpow_pos_of_pos hPpos γ
      have hmulpos : 0 < lpNorm 2 x ^ k * lpNorm p x ^ γ :=
        mul_pos hLkpos hPγpos
      linarith
    have hlp_nonneg : ∀ x : Fin d → ℝ, 0 ≤ lpNorm p x := by
      intro x
      exact le_trans (abs_nonneg (x (Classical.arbitrary (Fin d)))) (hcoord_le_lpp x _)
    have hG_int : ∀ i : Fin n, Integrable (fun ω : Ω =>
        lpNorm 2 (X i ω) ^ k * lpNorm p (X i ω) ^ γ +
          lpNorm 2 (Y i ω) ^ k * lpNorm p (Y i ω) ^ γ) μ := by
      intro i
      have hcont2 : Continuous (fun x : Fin d → ℝ => lpNorm 2 x) :=
        lp_cont 2 (by norm_num)
      have hcontp : Continuous (fun x : Fin d → ℝ => lpNorm p x) := lp_cont p hp
      have hcontpγ : Continuous (fun x : Fin d → ℝ => (lpNorm p x) ^ γ) :=
        (Real.continuous_rpow_const hγ0.le).comp hcontp
      have hcont_term : Continuous (fun x : Fin d → ℝ =>
          lpNorm 2 x ^ k * (lpNorm p x) ^ γ) := (hcont2.pow k).mul hcontpγ
      have hmeasX : Measurable (fun ω : Ω =>
          lpNorm 2 (X i ω) ^ k * (lpNorm p (X i ω)) ^ γ) :=
        hcont_term.measurable.comp (hX i)
      have hmeasY : Measurable (fun ω : Ω =>
          lpNorm 2 (Y i ω) ^ k * (lpNorm p (Y i ω)) ^ γ) :=
        hcont_term.measurable.comp (hY i)
      have hmeasG : Measurable (fun ω : Ω =>
          lpNorm 2 (X i ω) ^ k * (lpNorm p (X i ω)) ^ γ +
            lpNorm 2 (Y i ω) ^ k * (lpNorm p (Y i ω)) ^ γ) := hmeasX.add hmeasY
      let C : ℝ := 2 * (d : ℝ) ^ γ
      have hbase_int : Integrable (fun ω : Ω =>
          1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
            lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ))) μ :=
        (integrable_const (1 : ℝ)).add (hmom i)
      have hmaj_int : Integrable (fun ω : Ω =>
          C * (1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
            lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)))) μ := hbase_int.const_mul C
      refine MeasureTheory.Integrable.mono' hmaj_int hmeasG.aestronglyMeasurable ?_
      filter_upwards with ω
      have hLX0 : 0 ≤ lpNorm 2 (X i ω) := hlp2_nonneg _
      have hLY0 : 0 ≤ lpNorm 2 (Y i ω) := hlp2_nonneg _
      have hLPX0 : 0 ≤ lpNorm p (X i ω) := hlp_nonneg _
      have hLPY0 : 0 ≤ lpNorm p (Y i ω) := hlp_nonneg _
      have htermX0 : 0 ≤ lpNorm 2 (X i ω) ^ k * (lpNorm p (X i ω)) ^ γ :=
        mul_nonneg (pow_nonneg hLX0 k) (Real.rpow_nonneg hLPX0 γ)
      have htermY0 : 0 ≤ lpNorm 2 (Y i ω) ^ k * (lpNorm p (Y i ω)) ^ γ :=
        mul_nonneg (pow_nonneg hLY0 k) (Real.rpow_nonneg hLPY0 γ)
      have hG0 : 0 ≤ lpNorm 2 (X i ω) ^ k * (lpNorm p (X i ω)) ^ γ +
          lpNorm 2 (Y i ω) ^ k * (lpNorm p (Y i ω)) ^ γ := add_nonneg htermX0 htermY0
      rw [Real.norm_eq_abs, abs_of_nonneg hG0]
      have hbX := hterm_bound (X i ω)
      have hbY := hterm_bound (Y i ω)
      have hxq0 : 0 ≤ lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) :=
        Real.rpow_nonneg hLX0 _
      have hyq0 : 0 ≤ lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ) :=
        Real.rpow_nonneg hLY0 _
      have hdγ0 : 0 ≤ (d : ℝ) ^ γ := Real.rpow_nonneg hd0.le γ
      have hextra : 0 ≤ (d : ℝ) ^ γ * (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
          lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)) :=
        mul_nonneg hdγ0 (add_nonneg hxq0 hyq0)
      dsimp [C]
      nlinarith
    have hG_nonneg : ∀ i : Fin n, 0 ≤ (fun ω : Ω =>
        lpNorm 2 (X i ω) ^ k * (lpNorm p (X i ω)) ^ γ +
          lpNorm 2 (Y i ω) ^ k * (lpNorm p (Y i ω)) ^ γ) := by
      intro i
      intro ω
      have hLX0 : 0 ≤ lpNorm 2 (X i ω) := hlp2_nonneg _
      have hLY0 : 0 ≤ lpNorm 2 (Y i ω) := hlp2_nonneg _
      have hLPX0 : 0 ≤ lpNorm p (X i ω) := hlp_nonneg _
      have hLPY0 : 0 ≤ lpNorm p (Y i ω) := hlp_nonneg _
      exact add_nonneg
        (mul_nonneg (pow_nonneg hLX0 k) (Real.rpow_nonneg hLPX0 γ))
        (mul_nonneg (pow_nonneg hLY0 k) (Real.rpow_nonneg hLPY0 γ))
    have hbetaI_nonneg : ∀ i : Fin n, 0 ≤ betaI X Y μ p k γ i := by
      intro i
      unfold betaI
      have hfactpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by
        exact_mod_cast Nat.factorial_pos k
      have hfac : 0 < 1 / Real.sqrt (Nat.factorial k : ℝ) := by
        positivity
      exact mul_nonneg hfac.le (MeasureTheory.integral_nonneg (hG_nonneg i))
    have hsum_beta_zero : (∑ i : Fin n, betaI X Y μ p k γ i) = 0 := by
      have hβ' : (∑ i : Fin n, betaI X Y μ p k γ i) / (n : ℝ) = 0 := by
        simpa [betaBar] using hβ
      have hnR : (n : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
        exact this.ne'
      exact (div_eq_zero_iff.mp hβ').resolve_right hnR
    have hbetaI_zero : ∀ i : Fin n, betaI X Y μ p k γ i = 0 := by
      intro i
      have hle : betaI X Y μ p k γ i ≤ ∑ j : Fin n, betaI X Y μ p k γ j :=
        Finset.single_le_sum (fun j _ => hbetaI_nonneg j) (Finset.mem_univ i)
      have h0 := hbetaI_nonneg i
      linarith
    have hG_ae_zero : ∀ i : Fin n, (fun ω : Ω =>
        lpNorm 2 (X i ω) ^ k * (lpNorm p (X i ω)) ^ γ +
          lpNorm 2 (Y i ω) ^ k * (lpNorm p (Y i ω)) ^ γ) =ᵐ[μ] 0 := by
      intro i
      have hfactpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by
        exact_mod_cast Nat.factorial_pos k
      have hfac_ne : (1 / Real.sqrt (Nat.factorial k : ℝ)) ≠ 0 := by
        positivity
      have hbi := hbetaI_zero i
      unfold betaI at hbi
      have hint0 : (∫ ω : Ω,
          (lpNorm 2 (X i ω) ^ k * (lpNorm p (X i ω)) ^ γ +
            lpNorm 2 (Y i ω) ^ k * (lpNorm p (Y i ω)) ^ γ) ∂μ) = 0 :=
        (mul_eq_zero.mp hbi).resolve_left hfac_ne
      exact (MeasureTheory.integral_eq_zero_iff_of_nonneg (hG_nonneg i) (hG_int i)).mp hint0
    have hXY_ae : ∀ i : Fin n, ∀ᵐ ω ∂μ, X i ω = 0 ∧ Y i ω = 0 := by
      intro i
      filter_upwards [hG_ae_zero i] with ω hω
      dsimp at hω
      have hLX0 : 0 ≤ lpNorm 2 (X i ω) := hlp2_nonneg _
      have hLY0 : 0 ≤ lpNorm 2 (Y i ω) := hlp2_nonneg _
      have hLPX0 : 0 ≤ lpNorm p (X i ω) := hlp_nonneg _
      have hLPY0 : 0 ≤ lpNorm p (Y i ω) := hlp_nonneg _
      have hxterm_nonneg : 0 ≤ lpNorm 2 (X i ω) ^ k * (lpNorm p (X i ω)) ^ γ :=
        mul_nonneg (pow_nonneg hLX0 k) (Real.rpow_nonneg hLPX0 γ)
      have hyterm_nonneg : 0 ≤ lpNorm 2 (Y i ω) ^ k * (lpNorm p (Y i ω)) ^ γ :=
        mul_nonneg (pow_nonneg hLY0 k) (Real.rpow_nonneg hLPY0 γ)
      have hxterm_zero : lpNorm 2 (X i ω) ^ k * (lpNorm p (X i ω)) ^ γ = 0 := by
        linarith
      have hyterm_zero : lpNorm 2 (Y i ω) ^ k * (lpNorm p (Y i ω)) ^ γ = 0 := by
        linarith
      exact ⟨hprod_zero_imp _ hxterm_zero, hprod_zero_imp _ hyterm_zero⟩
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, X i ω = 0 ∧ Y i ω = 0 :=
      Filter.eventually_all.mpr hXY_ae
    have hsum_zero_ae : ∀ᵐ ω ∂μ, sumVec X ω = 0 ∧ sumVec Y ω = 0 := by
      filter_upwards [hall] with ω hω
      have hXall : ∀ i : Fin n, X i ω = 0 := fun i => (hω i).1
      have hYall : ∀ i : Fin n, Y i ω = 0 := fun i => (hω i).2
      constructor
      · funext j
        simp [sumVec, Finset.sum_apply, hXall]
      · funext j
        simp [sumVec, Finset.sum_apply, hYall]
    have hlp_zero : lpNorm p (0 : Fin d → ℝ) = 0 := by
      by_cases hp_top : p = ⊤
      · unfold lpNorm
        rw [if_pos hp_top]
        have hrange : (Set.range fun j : Fin d => |(0 : Fin d → ℝ) j|) = {0} := by
          ext a
          constructor
          · rintro ⟨j, rfl⟩
            simp
          · intro ha
            simp only [Set.mem_singleton_iff] at ha
            subst ha
            exact ⟨Classical.arbitrary (Fin d), by simp⟩
        rw [hrange]
        simp
      · have hp_pos : 0 < p.toReal :=
          ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) hp_top
        unfold lpNorm
        rw [if_neg hp_top]
        have hsum0 : (∑ j : Fin d, |(0 : Fin d → ℝ) j| ^ p.toReal) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          simp [Real.zero_rpow hp_pos.ne']
        rw [hsum0]
        exact Real.zero_rpow (one_div_ne_zero hp_pos.ne')
    constructor
    · exact hsum_zero_ae
    · intro η hη A hA
      let N : Set Ω := {ω : Ω | ¬ (sumVec X ω = 0 ∧ sumVec Y ω = 0)}
      have hN0 : μ N = 0 := by
        exact MeasureTheory.ae_iff.mp hsum_zero_ae
      have hsubset : {ω : Ω | sumVec X ω ∈ A} ⊆
          {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} ∪ N := by
        intro ω hω
        by_cases hgood : sumVec X ω = 0 ∧ sumVec Y ω = 0
        · left
          have h0A : (0 : Fin d → ℝ) ∈ A := by
            have hmem : sumVec X ω ∈ A := hω
            simpa [hgood.1] using hmem
          have h0B : (0 : Fin d → ℝ) ∈ enlarge A p (3 * η) := by
            unfold enlarge
            refine ⟨0, h0A, ?_⟩
            have hdist : lpNorm p ((0 : Fin d → ℝ) - 0) = 0 := by
              simpa using hlp_zero
            rw [hdist]
            linarith
          simpa [hgood.2] using h0B
        · right
          exact hgood
      have hmeasure_le :
          μ {ω : Ω | sumVec X ω ∈ A} ≤
            μ {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} := by
        calc
          μ {ω : Ω | sumVec X ω ∈ A} ≤
              μ ({ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} ∪ N) :=
            MeasureTheory.measure_mono hsubset
          _ ≤ μ {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} + μ N :=
            MeasureTheory.measure_union_le _ _
          _ = μ {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} := by
            rw [hN0]
            simp
      have hT_ne : μ {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} ≠ ⊤ :=
        MeasureTheory.measure_ne_top μ _
      have hreal_le :
          μ.real {ω : Ω | sumVec X ω ∈ A} ≤
            μ.real {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)} := by
        change (μ {ω : Ω | sumVec X ω ∈ A}).toReal ≤
          (μ {ω : Ω | sumVec Y ω ∈ enlarge A p (3 * η)}).toReal
        exact ENNReal.toReal_mono hT_ne hmeasure_le
      linarith
  /- @proof-region region.root.9d056b822df9 end -/

end Statlib.Imported

