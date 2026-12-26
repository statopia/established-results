import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3138491109_14fe860b_1993811b
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3492650358_b320265b_493f8381
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3866883891_d8c83153_8d2af094
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_3946976038_aa810a9a_ca935641
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_4256784101_f3b02d7c_568ca2f6
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_4289189564_3f2cadb3_144f156f
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ProvedNodes.Node_429810012_44aecf69_fa52b895
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.ExternalNodes.Node_4045f6dde9b94a2fa07f

namespace PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7



open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem high_degree_transposition_gamma_bound_6c5b82d3 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (X Y : Fin n → Ω → Fin d → ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) μ)
    (π : Fin n → Fin n → Ω → Equiv.Perm (Fin n))
    (hπ_meas : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n)),
      MeasurableSet {ω | π r i ω = τ})
    (hπ_uniform : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n)),
      μ.real {ω | π r i ω = τ} =
        if τ r = i then (Nat.factorial (n - 1) : ℝ)⁻¹ else 0)
    (hπ_indep : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n))
      (B : Set (Fin n → (Fin d → ℝ) × (Fin d → ℝ))),
      MeasurableSet B →
      μ.real ({ω | π r i ω = τ} ∩
          {ω | (fun s : Fin n => (X s ω, Y s ω)) ∈ B}) =
        μ.real {ω | π r i ω = τ} *
          μ.real {ω | (fun s : Fin n => (X s ω, Y s ω)) ∈ B})
    (k : ℕ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hMom : ∀ i : Fin n, Integrable (fun ω => lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
      lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)) μ)
    (m : ℕ) (hm : m ≤ k)
    (hmatch : ∀ α : Fin d → ℕ, 1 ≤ (∑ j : Fin d, α j) → (∑ j : Fin d, α j) ≤ m →
      (∃ c : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (X i ω) ∂μ) = c) ∧
      (∃ c : ℝ, ∀ i : Fin n, (∫ ω, multiMono α (Y i ω) ∂μ) = c))
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (kell : ℕ → ℕ) (hkell : ∀ ell, m < ell → ell ≤ k → kell ell ≤ m)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (η : ℝ) (hη : 0 < η) (σ : ℝ) (hσ : 0 < σ),
    let W : Fin n → Fin n → Ω → Fin d → ℝ := fun r i ω =>
      ∑ s : Fin n, if s < r then X (π r i ω s) ω
        else if r < s then Y (π r i ω s) ω else 0
    let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α x =>
      (multiFact α / (Nat.factorial (∑ u : Fin d, α u) : ℝ)) *
        ∑ v : Fin (∑ u : Fin d, α u) → Fin d,
          if (∀ u : Fin d,
              (Finset.univ.filter
                (fun s : Fin (∑ u : Fin d, α u) => v s = u)).card = α u)
          then (iteratedFDeriv ℝ (∑ u : Fin d, α u) (fSmooth A p η σ) x)
            (fun s => Pi.single (v s) (1 : ℝ))
          else 0
    (1 / (n : ℝ) ^ 2) *
        (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ∑ ell ∈ Finset.Icc (m + 1) k,
            multiSum ell (fun α =>
              (deltaI X Y μ α i / multiFact α) *
                (∫ ω, (D α (W r i ω) - D α (W r j ω)) ∂μ)))
      ≤ Gamma X Y μ m k γ kell p η (1 / σ) := by
  /- @proof-region region.target-node.session.6751fbb0b67a349c begin -/
  intro Ω hΩ μ hμ n d hn hd X Y hX hY hind π hπ_meas hπ_uniform hπ_indep
    k γ hγ0 hγ1 hMom m hm hmatch p hp kell hkell A hA η hη σ hσ W D
  have hμset : ∀ S : Set Ω, μ S = ENNReal.ofReal (μ.real S) := by
    intro S
    rw [measureReal_def]
    exact (ENNReal.ofReal_toReal (measure_ne_top μ S)).symm
  have hπ_law : ∀ (r i : Fin n), ∀ τ : Equiv.Perm (Fin n),
      μ {ω | π r i ω = τ} =
        if τ r = i then ((Nat.factorial (n - 1) : ℝ≥0∞))⁻¹ else 0 := by
    intro r i τ
    rw [hμset, hπ_uniform r i τ]
    split_ifs with h
    · rw [ENNReal.ofReal_inv_of_pos]
      · norm_num
      · exact_mod_cast Nat.factorial_pos (n - 1)
    · simp
  have hπ_indep_m : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n))
      (B : Set (Fin n → (Fin d → ℝ) × (Fin d → ℝ))), MeasurableSet B →
      μ ({ω | π r i ω = τ} ∩
          {ω | (fun s : Fin n => (X s ω, Y s ω)) ∈ B}) =
        μ {ω | π r i ω = τ} *
          μ {ω | (fun s : Fin n => (X s ω, Y s ω)) ∈ B} := by
    intro r i τ B hB
    rw [hμset, hμset, hμset, hπ_indep r i τ B hB, ENNReal.ofReal_mul]
    exact measureReal_nonneg
  have hπ_law_div : ∀ (r i : Fin n), ∀ τ : Equiv.Perm (Fin n),
      μ {ω | π r i ω = τ} =
        if τ r = i then (1 : ℝ≥0∞) / (Nat.factorial (n - 1) : ℝ≥0∞) else 0 := by
    intro r i τ
    simpa [one_div] using hπ_law r i τ
  have hAvg := averaged_selected_beta_moments_14fe860b μ n d hn hd X Y hX hY
    π hπ_meas hπ_law_div hπ_indep_m k γ hγ0 hMom p hp
  have hExt := PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.paper_795f9eff809141f5add1d76d4aafeac7
    d hd A hA p hp η σ hη hσ
  have hTay0 := taylor_decomposition_multiindex_d_44aecf69 μ d hd A hA p hp η σ hη hσ
    (fun _ : Ω => (fun _ : Fin d => (0 : ℝ)))
    (fun _ : Ω => (fun _ : Fin d => (0 : ℝ)))
    (fun _ : Ω => (fun _ : Fin d => (0 : ℝ)))
    measurable_const measurable_const measurable_const
    0 0 (by intro h; omega) (by intro h; omega) (fun _ => 0)
  have hD_eval := hTay0.1
  have hf_eq : fSmooth A p η σ =
      PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF A p η σ := by
    unfold fSmooth PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothF
      gSmooth PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.smoothG
      distSet PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.setLpDist
      strictEnlarge PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.strictEnlarge
      lpNorm PaperProofTasks.job_paper_795f9eff809141f5add1d76d4aafeac7.Statlib.Imported.lpNorm
    simp only [max_comm]
  have hFixed : ∀ (r i j : Fin n), i ≠ j → ∀ (ℓ : ℕ), m < ℓ → ℓ ≤ k →
      (∫ ω : Ω,
        multiSum ℓ (fun α : Fin d → ℕ =>
          (deltaI X Y μ α i / multiFact α) *
            (D α (W r i ω) - D α (W r j ω))) ∂μ)
        ≤
      ((2 / σ) ^ (ℓ + kell ℓ) / (η ^ γ * Real.sqrt (Nat.factorial (kell ℓ) : ℝ))) *
        Real.sqrt (multiSum ℓ (fun α : Fin d → ℕ =>
          (deltaI X Y μ α i) ^ 2 / multiFact α)) *
        (∫ ω : Ω,
          (lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ kell ℓ *
              lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ +
            lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ kell ℓ *
              lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ) ∂μ) := by
    intro r i j hij ℓ hℓm hℓk
    exact fixed_offdiag_ell_term_bound_f3b02d7c μ n d hn hd X Y hX hY hind
      π hπ_meas hπ_law_div hπ_indep_m k γ hγ0 hγ1 hMom m hm hmatch p hp
      (kell ℓ) (hkell ℓ hℓm hℓk) A hA η hη σ hσ i j r hij ℓ hℓm hℓk
  have hContF : ContDiff ℝ (⊤ : WithTop ℕ∞) (fSmooth A p η σ) := by
    rw [hf_eq]
    exact hExt.1
  have hD_cont : ∀ (α : Fin d → ℕ), Continuous (D α) := by
    intro α
    dsimp only [D]
    refine Continuous.mul continuous_const ?_
    refine continuous_finset_sum _ (fun v _ => ?_)
    by_cases hv : ∀ (u : Fin d),
        (Finset.univ.filter (fun k : Fin (∑ j : Fin d, α j) => v k = u)).card = α u
    · simp [hv]
      have hiter : Continuous (fun x : Fin d → ℝ =>
          iteratedFDeriv ℝ (∑ j : Fin d, α j) (fSmooth A p η σ) x) :=
        hContF.continuous_iteratedFDeriv le_top
      fun_prop
    · simp only [hv, if_false]
      exact continuous_const
  have hXπ_eval : ∀ (r i s : Fin n) (j : Fin d),
      Measurable (fun ω : Ω => X (π r i ω s) ω j) := by
    intro r i s j
    have hsum : Measurable (fun ω : Ω =>
        ∑ τ : Equiv.Perm (Fin n),
          (if π r i ω = τ then X (τ s) ω j else 0)) := by
      refine Finset.measurable_sum _ (fun τ _ => ?_)
      exact Measurable.ite (hπ_meas r i τ)
        (((continuous_apply j).measurable).comp (hX (τ s))) measurable_const
    have hfun : (fun ω : Ω => X (π r i ω s) ω j) =
        (fun ω : Ω => ∑ τ : Equiv.Perm (Fin n),
          (if π r i ω = τ then X (τ s) ω j else 0)) := by
      funext ω
      rw [Finset.sum_eq_single (π r i ω)]
      · simp
      · intro τ _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hfun]
    exact hsum
  have hYπ_eval : ∀ (r i s : Fin n) (j : Fin d),
      Measurable (fun ω : Ω => Y (π r i ω s) ω j) := by
    intro r i s j
    have hsum : Measurable (fun ω : Ω =>
        ∑ τ : Equiv.Perm (Fin n),
          (if π r i ω = τ then Y (τ s) ω j else 0)) := by
      refine Finset.measurable_sum _ (fun τ _ => ?_)
      exact Measurable.ite (hπ_meas r i τ)
        (((continuous_apply j).measurable).comp (hY (τ s))) measurable_const
    have hfun : (fun ω : Ω => Y (π r i ω s) ω j) =
        (fun ω : Ω => ∑ τ : Equiv.Perm (Fin n),
          (if π r i ω = τ then Y (τ s) ω j else 0)) := by
      funext ω
      rw [Finset.sum_eq_single (π r i ω)]
      · simp
      · intro τ _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hfun]
    exact hsum
  have hW_meas : ∀ (r i : Fin n), Measurable (W r i) := by
    intro r i
    rw [measurable_pi_iff]
    intro j
    have hsum : Measurable (fun ω : Ω =>
        ∑ s : Fin n,
          (if s < r then X (π r i ω s) ω j
          else if r < s then Y (π r i ω s) ω j else 0)) := by
      refine Finset.measurable_sum _ (fun s _ => ?_)
      by_cases h1 : s < r
      · simp only [h1, if_true]
        exact hXπ_eval r i s j
      · simp only [h1, if_false]
        by_cases h2 : r < s
        · simp only [h2, if_true]
          exact hYπ_eval r i s j
        · simp only [h2, if_false]
          exact measurable_const
    have hfun : (fun ω : Ω => W r i ω j) =
        (fun ω : Ω => ∑ s : Fin n,
          (if s < r then X (π r i ω s) ω j
          else if r < s then Y (π r i ω s) ω j else 0)) := by
      funext ω
      dsimp only [W]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl ?_
      intro s _
      split_ifs <;> rfl
    rw [hfun]
    exact hsum
  have hlp_nonneg : ∀ x : Fin d → ℝ, 0 ≤ lpNorm p x := by
    intro x
    unfold lpNorm
    split_ifs with hp_top
    · let j0 : Fin d := ⟨0, by omega⟩
      have hmem : |x j0| ∈ Set.range (fun j : Fin d => |x j|) := ⟨j0, rfl⟩
      have hbdd : BddAbove (Set.range (fun j : Fin d => |x j|)) :=
        (Set.finite_range (fun j : Fin d => |x j|)).bddAbove
      exact le_trans (abs_nonneg _) (le_csSup hbdd hmem)
    · exact Real.rpow_nonneg
        (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)) _
  have h_lp_abs_le : ∀ (x : Fin d → ℝ) (j : Fin d), |x j| ≤ lpNorm p x := by
    intro x j
    unfold lpNorm
    split_ifs with hp_top
    · have hmem : |x j| ∈ Set.range (fun l : Fin d => |x l|) := ⟨j, rfl⟩
      have hbdd : BddAbove (Set.range (fun l : Fin d => |x l|)) :=
        (Set.finite_range _).bddAbove
      exact le_csSup hbdd hmem
    · set r : ℝ := p.toReal
      have hp1 : 1 ≤ r := by
        dsimp only [r]
        have := ENNReal.toReal_mono hp_top hp
        simpa using this
      have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hp1
      have hsum_ge : |x j| ^ r ≤ ∑ l : Fin d, |x l| ^ r :=
        Finset.single_le_sum (s := Finset.univ) (f := fun l : Fin d => |x l| ^ r)
          (fun l _ => Real.rpow_nonneg (abs_nonneg (x l)) r) (Finset.mem_univ j)
      have hpowle := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (x j)) r)
        hsum_ge (by positivity : 0 ≤ r⁻¹)
      have hroot : (|x j| ^ r) ^ r⁻¹ = |x j| := by
        rw [← Real.rpow_mul (abs_nonneg (x j))]
        have hr1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hrpos.ne'
        rw [hr1, Real.rpow_one]
      simpa [hroot] using hpowle
  have h_lp_le_sum : ∀ x : Fin d → ℝ,
      lpNorm p x ≤ (d : ℝ) * ∑ j : Fin d, |x j| := by
    intro x
    unfold lpNorm
    split_ifs with hp_top
    · let j0 : Fin d := ⟨0, by omega⟩
      have hne : (Set.range (fun j : Fin d => |x j|)).Nonempty :=
        ⟨|x j0|, ⟨j0, rfl⟩⟩
      apply csSup_le hne
      intro y hy
      rcases hy with ⟨j, rfl⟩
      have hsingle : |x j| ≤ ∑ l : Fin d, |x l| :=
        Finset.single_le_sum (s := Finset.univ) (f := fun l : Fin d => |x l|)
          (fun l _ => abs_nonneg (x l)) (Finset.mem_univ j)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hS : 0 ≤ ∑ l : Fin d, |x l| :=
        Finset.sum_nonneg (fun l _ => abs_nonneg (x l))
      nlinarith
    · set r : ℝ := p.toReal
      have hp1 : 1 ≤ r := by
        dsimp only [r]
        have := ENNReal.toReal_mono hp_top hp
        simpa using this
      have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hp1
      let S : ℝ := ∑ l : Fin d, |x l|
      let T : ℝ := ∑ l : Fin d, |x l| ^ r
      have hS : 0 ≤ S := Finset.sum_nonneg (fun l _ => abs_nonneg (x l))
      have hsingle : ∀ l : Fin d, |x l| ≤ S := by
        intro l
        exact Finset.single_le_sum (s := Finset.univ) (f := fun l : Fin d => |x l|)
          (fun l _ => abs_nonneg (x l)) (Finset.mem_univ l)
      have hT : T ≤ (d : ℝ) * S ^ r := by
        calc
          T = ∑ l : Fin d, |x l| ^ r := rfl
          _ ≤ ∑ _l : Fin d, S ^ r := by
            refine Finset.sum_le_sum ?_
            intro l _
            exact Real.rpow_le_rpow (abs_nonneg (x l)) (hsingle l) hrpos.le
          _ = (d : ℝ) * S ^ r := by simp
      have hroot : (S ^ r) ^ (1 / r) = S := by
        rw [← Real.rpow_mul hS]
        have hr1 : r * (1 / r) = 1 := mul_one_div_cancel hrpos.ne'
        rw [hr1, Real.rpow_one]
      have hd0 : 0 ≤ (d : ℝ) := by positivity
      have hSr : 0 ≤ S ^ r := Real.rpow_nonneg hS r
      have hle_root : T ^ (1 / r) ≤ ((d : ℝ) * S ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (Finset.sum_nonneg (fun l _ => Real.rpow_nonneg (abs_nonneg (x l)) r))
          hT (by positivity : 0 ≤ 1 / r)
      have hmulroot : ((d : ℝ) * S ^ r) ^ (1 / r) =
          (d : ℝ) ^ (1 / r) * S := by
        rw [Real.mul_rpow hd0 hSr, hroot]
      have hdr : (d : ℝ) ^ (1 / r) ≤ d := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have hexp1 : 1 / r ≤ 1 := by
          rw [div_le_one hrpos]
          exact hp1
        simpa using Real.rpow_le_rpow_of_exponent_le hd1 hexp1
      calc
        T ^ (1 / r) ≤ ((d : ℝ) * S ^ r) ^ (1 / r) := hle_root
        _ = (d : ℝ) ^ (1 / r) * S := hmulroot
        _ ≤ (d : ℝ) * S := mul_le_mul_of_nonneg_right hdr hS
  have hD_growth : ∀ (α : Fin d → ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : Fin d → ℝ, |D α x| ≤ C * (1 + lpNorm p x ^ γ) := by
    intro α
    let z0 : Fin d → ℝ := (0 : Fin d → ℝ)
    let q : ℕ := ∑ j : Fin d, α j
    have hle : ∀ j : Fin d, α j ≤ q := by
      intro j
      simpa [q] using Finset.single_le_sum (s := Finset.univ) (f := α)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    let β0 : Fin d → Fin (q + 1) := fun j => ⟨α j, Nat.lt_succ_of_le (hle j)⟩
    have hcollapse : ∀ F : (Fin d → ℕ) → ℝ,
        multiSum q (fun θ => if θ = α then F θ else 0) = F α := by
      intro F
      unfold multiSum
      rw [Finset.sum_eq_single β0]
      · simp [β0, q]
      · intro β _ hne
        by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = q
        · simp [hβ]
          have hne' : (fun j : Fin d => (β j : ℕ)) ≠ α := by
            intro heq
            apply hne
            funext j
            apply Fin.ext
            dsimp [β0]
            exact congrFun heq j
          simp [hne']
        · simp [hβ]
      · intro hnot
        exact absurd (Finset.mem_univ β0) hnot
    let c : (Fin d → ℕ) → ℝ := fun θ => if θ = α then 1 else 0
    have hcoeff : multiSum q (fun θ => multiFact θ * c θ ^ 2) = multiFact α := by
      calc
        multiSum q (fun θ => multiFact θ * c θ ^ 2)
            = multiSum q (fun θ => if θ = α then multiFact θ else 0) := by
              apply congrArg (multiSum q)
              funext θ
              by_cases hθ : θ = α <;> simp [c, hθ]
        _ = multiFact α := hcollapse (fun θ => multiFact θ)
    let Dq : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun θ y =>
      (multiFact θ / (Nat.factorial q : ℝ)) *
        ∑ v : Fin q → Fin d,
          if (∀ j : Fin d,
              (Finset.univ.filter (fun k : Fin q => v k = j)).card = θ j)
          then (iteratedFDeriv ℝ q (fSmooth A p η σ) y)
            (fun k : Fin q => Pi.single (v k) (1 : ℝ))
          else 0
    have hDqα : Dq α = D α := by
      funext y
      simp [Dq, D, q]
    let C : ℝ := |D α z0| + Real.sqrt (multiFact α) / (η ^ γ * σ ^ q)
    refine ⟨C, ?_, ?_⟩
    · have hden : 0 < η ^ γ * σ ^ q := by positivity
      have hsqrt : 0 ≤ Real.sqrt (multiFact α) := Real.sqrt_nonneg _
      dsimp only [C]
      positivity
    · intro x
      have hw := weighted_derivative_increment_bound_d8c83153 d hd A hA p hp η σ γ hη hσ
        hγ0 hγ1 q c z0 x
      have hmain : multiSum q (fun θ => c θ * (Dq θ x - Dq θ z0)) =
          Dq α x - Dq α z0 := by
        have := hcollapse (fun θ => Dq θ x - Dq θ z0)
        simpa [c] using this
      have hw' : |Dq α x - Dq α z0| ≤
          (lpNorm p x ^ γ / (η ^ γ * σ ^ q)) * Real.sqrt (multiFact α) := by
        have hw0 : |multiSum q (fun θ => c θ * (Dq θ x - Dq θ z0))| ≤
            (lpNorm p x ^ γ / (η ^ γ * σ ^ q)) *
              Real.sqrt (multiSum q (fun θ => multiFact θ * c θ ^ 2)) := by
          simpa [Dq, z0, zero_add] using hw
        rw [hmain, hcoeff] at hw0
        exact hw0
      have hdiff : |D α x - D α z0| ≤
          (Real.sqrt (multiFact α) / (η ^ γ * σ ^ q)) * lpNorm p x ^ γ := by
        rw [← hDqα]
        calc
          |Dq α x - Dq α z0| ≤
              (lpNorm p x ^ γ / (η ^ γ * σ ^ q)) * Real.sqrt (multiFact α) := hw'
          _ = (Real.sqrt (multiFact α) / (η ^ γ * σ ^ q)) * lpNorm p x ^ γ := by ring
      have htri : |D α x| ≤ |D α z0| + |D α x - D α z0| := by
        calc
          |D α x| = |D α z0 + (D α x - D α z0)| := by ring_nf
          _ ≤ |D α z0| + |D α x - D α z0| := abs_add_le _ _
      have h1 : |D α z0| ≤ C := by
        dsimp only [C]
        have hden : 0 < η ^ γ * σ ^ q := by positivity
        have hsqrt : 0 ≤ Real.sqrt (multiFact α) := Real.sqrt_nonneg _
        have hquot : 0 ≤ Real.sqrt (multiFact α) / (η ^ γ * σ ^ q) :=
          div_nonneg hsqrt hden.le
        linarith
      have hquot_le : Real.sqrt (multiFact α) / (η ^ γ * σ ^ q) ≤ C := by
        dsimp only [C]
        have habs : 0 ≤ |D α z0| := abs_nonneg _
        linarith
      have h2 : (Real.sqrt (multiFact α) / (η ^ γ * σ ^ q)) * lpNorm p x ^ γ ≤
          C * lpNorm p x ^ γ :=
        mul_le_mul_of_nonneg_right hquot_le (Real.rpow_nonneg (hlp_nonneg x) γ)
      calc
        |D α x| ≤ |D α z0| + |D α x - D α z0| := htri
        _ ≤ |D α z0| +
            (Real.sqrt (multiFact α) / (η ^ γ * σ ^ q)) * lpNorm p x ^ γ :=
          add_le_add le_rfl hdiff
        _ ≤ C + C * lpNorm p x ^ γ := add_le_add h1 h2
        _ = C * (1 + lpNorm p x ^ γ) := by ring
  let Sel : Fin n → Fin n → Fin n → Ω → Fin d → ℝ := fun r i j ω =>
    if (π r i ω).symm j < r then X j ω else Y j ω
  have hW_eq_sel : ∀ (r i : Fin n), ∀ᵐ ω ∂μ,
      W r i ω = ∑ j : Fin n, if j = i then 0 else Sel r i j ω := by
    intro r i
    filter_upwards [hAvg.2.2 r i] with ω hri
    rcases hri with ⟨hpi, _⟩
    have hreindex : W r i ω =
        ∑ j : Fin n,
          (if (π r i ω).symm j < r then X j ω
            else if r < (π r i ω).symm j then Y j ω else 0) := by
      dsimp only [W]
      simpa using (Equiv.sum_comp (π r i ω)
        (fun j : Fin n =>
          if (π r i ω).symm j < r then X j ω
          else if r < (π r i ω).symm j then Y j ω else 0))
    rw [hreindex]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases hji : j = i
    · rw [if_pos hji]
      have hsymm : (π r i ω).symm i = r :=
        (π r i ω).injective (by simpa using hpi.symm)
      rw [hji]
      simp [hsymm]
    · have hsymm_ne : (π r i ω).symm j ≠ r := by
        intro h
        apply hji
        calc
          j = (π r i ω) ((π r i ω).symm j) := ((π r i ω).apply_symm_apply j).symm
          _ = (π r i ω) r := by rw [h]
          _ = i := hpi
      have hsel : (if (π r i ω).symm j < r then X j ω
          else if r < (π r i ω).symm j then Y j ω else 0) = Sel r i j ω := by
        dsimp only [Sel]
        by_cases hs : (π r i ω).symm j < r
        · simp [hs]
        · have hgt : r < (π r i ω).symm j :=
            lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm hsymm_ne)
          simp [hs, hgt]
      rw [hsel]
      simp [hji]
  have hsum_rpow : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ),
      (∀ j, 0 ≤ f j) → (∑ j ∈ s, f j) ^ γ ≤ ∑ j ∈ s, f j ^ γ := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow hγ0.ne']
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hfa : 0 ≤ f a := hf a
      have hs : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg (fun j _ => hf j)
      calc
        (f a + ∑ j ∈ s, f j) ^ γ ≤ f a ^ γ + (∑ j ∈ s, f j) ^ γ :=
          Real.rpow_add_le_add_rpow hfa hs hγ0.le hγ1
        _ ≤ f a ^ γ + ∑ j ∈ s, f j ^ γ := by
          exact add_le_add le_rfl ih
  have hW_norm_bound : ∀ (r i : Fin n), ∀ᵐ ω ∂μ,
      lpNorm p (W r i ω) ^ γ ≤ ((d : ℝ) ^ 2) ^ γ *
        ∑ j : Fin n, lpNorm p (Sel r i j ω) ^ γ := by
    intro r i
    filter_upwards [hW_eq_sel r i] with ω hWω
    let a : Fin n → ℝ := fun j => lpNorm p (Sel r i j ω)
    have ha_nonneg : ∀ j, 0 ≤ a j := fun j => hlp_nonneg _
    have hcoord : ∀ c : Fin d, |(W r i ω) c| ≤ ∑ j : Fin n, a j := by
      intro c
      have hWc : (W r i ω) c =
          ∑ j : Fin n, (if j = i then (0 : ℝ) else Sel r i j ω c) := by
        rw [hWω]
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl ?_
        intro j _
        by_cases hji : j = i <;> simp [hji]
      rw [hWc]
      calc
        |∑ j : Fin n, (if j = i then (0 : ℝ) else Sel r i j ω c)|
            ≤ ∑ j : Fin n, |if j = i then (0 : ℝ) else Sel r i j ω c| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, a j := by
          refine Finset.sum_le_sum ?_
          intro j _
          by_cases hji : j = i
          · simp only [hji, if_true, abs_zero]
            simpa [hji] using ha_nonneg j
          · simp only [hji, if_false]
            exact h_lp_abs_le (Sel r i j ω) c
    have hsum_coord : ∑ c : Fin d, |(W r i ω) c| ≤
        (d : ℝ) * ∑ j : Fin n, a j := by
      calc
        ∑ c : Fin d, |(W r i ω) c| ≤ ∑ c : Fin d, ∑ j : Fin n, a j :=
          Finset.sum_le_sum (fun c _ => hcoord c)
        _ = ∑ j : Fin n, ∑ c : Fin d, a j := by
          rw [Finset.sum_comm]
        _ = ∑ j : Fin n, (d : ℝ) * a j := by
          refine Finset.sum_congr rfl ?_
          intro j _
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = (d : ℝ) * ∑ j : Fin n, a j := by
          rw [Finset.mul_sum]
    have hlp_le : lpNorm p (W r i ω) ≤
        (d : ℝ) ^ 2 * ∑ j : Fin n, a j := by
      calc
        lpNorm p (W r i ω) ≤ (d : ℝ) * ∑ c : Fin d, |(W r i ω) c| :=
          h_lp_le_sum (W r i ω)
        _ ≤ (d : ℝ) * ((d : ℝ) * ∑ j : Fin n, a j) :=
          mul_le_mul_of_nonneg_left hsum_coord (by positivity)
        _ = (d : ℝ) ^ 2 * ∑ j : Fin n, a j := by ring
    have hsum_nonneg : 0 ≤ ∑ j : Fin n, a j :=
      Finset.sum_nonneg (fun j _ => ha_nonneg j)
    have hp_le := Real.rpow_le_rpow (hlp_nonneg (W r i ω)) hlp_le hγ0.le
    have hmul : ((d : ℝ) ^ 2 * ∑ j : Fin n, a j) ^ γ =
        ((d : ℝ) ^ 2) ^ γ * (∑ j : Fin n, a j) ^ γ :=
      Real.mul_rpow (by positivity) hsum_nonneg
    have hsub := hsum_rpow Finset.univ a ha_nonneg
    calc
      lpNorm p (W r i ω) ^ γ
          ≤ ((d : ℝ) ^ 2 * ∑ j : Fin n, a j) ^ γ := hp_le
      _ = ((d : ℝ) ^ 2) ^ γ * (∑ j : Fin n, a j) ^ γ := hmul
      _ ≤ ((d : ℝ) ^ 2) ^ γ * ∑ j : Fin n, a j ^ γ := by
        exact mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg (by positivity) γ)
  have hSel_int : ∀ (r i j : Fin n),
      Integrable (fun ω : Ω => lpNorm p (Sel r i j ω) ^ γ) μ := by
    intro r i j
    have h := (hAvg.1 0 (Nat.zero_le k) i j r).2.2.2
    simpa [Sel, pow_zero] using h
  have hD_W_int : ∀ (α : Fin d → ℕ) (r i : Fin n),
      Integrable (fun ω : Ω => D α (W r i ω)) μ := by
    intro α r i
    rcases hD_growth α with ⟨C, hC, hbound⟩
    let cconst : ℝ := ((d : ℝ) ^ 2) ^ γ
    have hsum_sel_int : Integrable
        (fun ω : Ω => ∑ j : Fin n, lpNorm p (Sel r i j ω) ^ γ) μ := by
      classical
      let fs : Fin n → Ω → ℝ := fun j ω => lpNorm p (Sel r i j ω) ^ γ
      have h : Integrable (fun ω : Ω => ∑ j ∈ Finset.univ, fs j ω) μ := by
        refine Finset.induction_on (s := Finset.univ) ?_ ?_
        · simpa using integrable_zero Ω ℝ μ
        · intro a s ha ih
          have hfa : Integrable (fs a) μ := hSel_int r i a
          have heq : (fun ω : Ω => ∑ j ∈ insert a s, fs j ω) =
              (fun ω : Ω => fs a ω + ∑ j ∈ s, fs j ω) := by
            funext ω
            rw [Finset.sum_insert ha]
          rw [heq]
          exact hfa.add ih
      simpa [fs] using h
    have hmaj : Integrable
        (fun ω : Ω => C * (1 + cconst *
          ∑ j : Fin n, lpNorm p (Sel r i j ω) ^ γ)) μ := by
      have hsumc : Integrable
          (fun ω : Ω => cconst * ∑ j : Fin n, lpNorm p (Sel r i j ω) ^ γ) μ :=
        hsum_sel_int.const_mul cconst
      have hadd : Integrable
          (fun ω : Ω => (1 : ℝ) + cconst *
            ∑ j : Fin n, lpNorm p (Sel r i j ω) ^ γ) μ :=
        (integrable_const (1 : ℝ)).add hsumc
      exact hadd.const_mul C
    have hmeas : Measurable (fun ω : Ω => D α (W r i ω)) :=
      (hD_cont α).measurable.comp (hW_meas r i)
    refine hmaj.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hW_norm_bound r i] with ω hω
    calc
      ‖D α (W r i ω)‖ = |D α (W r i ω)| := Real.norm_eq_abs _
      _ ≤ C * (1 + lpNorm p (W r i ω) ^ γ) := hbound _
      _ ≤ C * (1 + cconst *
          ∑ j : Fin n, lpNorm p (Sel r i j ω) ^ γ) := by
        apply mul_le_mul_of_nonneg_left _ hC
        dsimp only [cconst]
        exact add_le_add le_rfl hω
  have hlin : ∀ (r i j : Fin n) (ℓ : ℕ),
      multiSum ℓ (fun α : Fin d → ℕ =>
        (deltaI X Y μ α i / multiFact α) *
          (∫ ω : Ω, (D α (W r i ω) - D α (W r j ω)) ∂μ))
      = ∫ ω : Ω, multiSum ℓ (fun α : Fin d → ℕ =>
          (deltaI X Y μ α i / multiFact α) *
            (D α (W r i ω) - D α (W r j ω))) ∂μ := by
    intro r i j ℓ
    unfold multiSum
    symm
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro β _
      by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = ℓ
      · simp only [hβ, if_true]
        rw [← integral_const_mul]

      · simp only [hβ, if_false]
        simp
    · intro β _
      by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = ℓ
      · simp only [hβ, if_true]
        exact ((hD_W_int (fun j => (β j : ℕ)) r i).sub
          (hD_W_int (fun j => (β j : ℕ)) r j)).const_mul _
      · simp only [hβ, if_false]
        exact integrable_zero Ω ℝ μ
  have hlp2_nonneg : ∀ x : Fin d → ℝ, 0 ≤ lpNorm 2 x := by
    intro x
    unfold lpNorm
    rw [if_neg (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    exact Real.rpow_nonneg
      (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg (x j)) _)) _
  have hbeta_nonneg : ∀ (a : ℕ) (i : Fin n),
      0 ≤ betaI X Y μ p a γ i := by
    intro a i
    rw [betaI]
    have hfac : 0 ≤ 1 / Real.sqrt (Nat.factorial a : ℝ) := by positivity
    refine mul_nonneg hfac ?_
    refine integral_nonneg ?_
    intro ω
    have hXa : 0 ≤ lpNorm 2 (X i ω) ^ a :=
      pow_nonneg (hlp2_nonneg (X i ω)) a
    have hPX : 0 ≤ lpNorm p (X i ω) ^ γ :=
      Real.rpow_nonneg (hlp_nonneg (X i ω)) _
    have hYa : 0 ≤ lpNorm 2 (Y i ω) ^ a :=
      pow_nonneg (hlp2_nonneg (Y i ω)) a
    have hPY : 0 ≤ lpNorm p (Y i ω) ^ γ :=
      Real.rpow_nonneg (hlp_nonneg (Y i ω)) _
    exact add_nonneg (mul_nonneg hXa hPX) (mul_nonneg hYa hPY)
  let K : Fin n → ℕ → ℝ := fun i ℓ =>
    ((2 / σ) ^ (ℓ + kell ℓ) / η ^ γ) *
      Real.sqrt (multiSum ℓ (fun α : Fin d → ℕ =>
        (deltaI X Y μ α i) ^ 2 / multiFact α))
  have hK_nonneg : ∀ (i : Fin n) (ℓ : ℕ), 0 ≤ K i ℓ := by
    intro i ℓ
    dsimp only [K]
    have h1 : 0 ≤ (2 / σ) ^ (ℓ + kell ℓ) / η ^ γ := by positivity
    exact mul_nonneg h1 (Real.sqrt_nonneg _)
  let SelU : Fin n → Fin n → Fin n → Ω → Fin d → ℝ := fun r i j ω =>
    if (π r i ω).symm j < r then X i ω else Y i ω
  let Comb : Fin n → Fin n → Fin n → ℕ → ℝ := fun r i j t =>
    ∫ ω : Ω,
      (lpNorm 2 (Sel r i j ω) ^ t * lpNorm p (Sel r i j ω) ^ γ +
        lpNorm 2 (SelU r i j ω) ^ t * lpNorm p (SelU r i j ω) ^ γ) ∂μ
  let Ws : Fin n → Fin n → Fin n → ℕ → ℝ := fun r i j t =>
    (1 / Real.sqrt (Nat.factorial t : ℝ)) * Comb r i j t
  let T : Fin n → Fin n → Fin n → ℕ → ℝ := fun r i j ℓ =>
    multiSum ℓ (fun α : Fin d → ℕ =>
      (deltaI X Y μ α i / multiFact α) *
        (∫ ω : Ω, (D α (W r i ω) - D α (W r j ω)) ∂μ))
  have hT_off : ∀ (r i j : Fin n), i ≠ j → ∀ (ℓ : ℕ), m < ℓ → ℓ ≤ k →
      T r i j ℓ ≤ K i ℓ * Ws r i j (kell ℓ) := by
    intro r i j hij ℓ hℓm hℓk
    have hfixed := hFixed r i j hij ℓ hℓm hℓk
    have hlin' := hlin r i j ℓ
    dsimp only [T]
    rw [hlin']
    calc
      (∫ ω : Ω, multiSum ℓ (fun α : Fin d → ℕ =>
          (deltaI X Y μ α i / multiFact α) *
            (D α (W r i ω) - D α (W r j ω))) ∂μ)
          ≤ ((2 / σ) ^ (ℓ + kell ℓ) /
              (η ^ γ * Real.sqrt (Nat.factorial (kell ℓ) : ℝ))) *
            Real.sqrt (multiSum ℓ (fun α : Fin d → ℕ =>
              (deltaI X Y μ α i) ^ 2 / multiFact α)) *
            (∫ ω : Ω,
              (lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ kell ℓ *
                  lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ +
                lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ kell ℓ *
                  lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ) ∂μ) := hfixed
      _ = K i ℓ * Ws r i j (kell ℓ) := by
        dsimp only [K, Ws, Comb, Sel, SelU]
        ring
  have hT_diag : ∀ (r i : Fin n) (ℓ : ℕ), T r i i ℓ = 0 := by
    intro r i ℓ
    dsimp only [T]
    unfold multiSum
    apply Finset.sum_eq_zero
    intro β _
    by_cases hβ : (∑ j : Fin d, (β j : ℕ)) = ℓ <;> simp [hβ]
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hJ : ∀ (i : Fin n) (ℓ : ℕ), m < ℓ → ℓ ≤ k →
      ∑ j : Fin n, ∑ r : Fin n, T r i j ℓ ≤
        K i ℓ * ∑ j : Fin n,
          (n : ℝ) * ((betaI X Y μ p (kell ℓ) γ i +
            betaI X Y μ p (kell ℓ) γ j) / 2) := by
    intro i ℓ hℓm hℓk
    have htle : kell ℓ ≤ k := le_trans (hkell ℓ hℓm hℓk) hm
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hji : j = i
    · have hzero : ∑ r : Fin n, T r i j ℓ = 0 := by
        apply Finset.sum_eq_zero
        intro r _
        rw [hji]
        exact hT_diag r i ℓ
      rw [hzero]
      have hbij : betaI X Y μ p (kell ℓ) γ j =
          betaI X Y μ p (kell ℓ) γ i := by rw [hji]
      have hBnonneg : 0 ≤ (n : ℝ) *
          ((betaI X Y μ p (kell ℓ) γ i +
            betaI X Y μ p (kell ℓ) γ j) / 2) := by
        have h1 := hbeta_nonneg (kell ℓ) i
        have h2 := hbeta_nonneg (kell ℓ) j
        have hn0 : 0 ≤ (n : ℝ) := hnR.le
        nlinarith
      exact mul_nonneg (hK_nonneg i ℓ) hBnonneg
    · have hij : i ≠ j := Ne.symm hji
      refine le_trans (Finset.sum_le_sum (fun r _ => hT_off r i j hij ℓ hℓm hℓk)) ?_
      have hmulsum : ∑ r : Fin n, K i ℓ * Ws r i j (kell ℓ) =
          K i ℓ * ∑ r : Fin n, Ws r i j (kell ℓ) := by
        rw [Finset.mul_sum]
      rw [hmulsum]
      have hAv := (hAvg.2.1 (kell ℓ) htle i j hij).2.2
      have hsum_ws : ∑ r : Fin n, Ws r i j (kell ℓ) =
          (n : ℝ) * ((betaI X Y μ p (kell ℓ) γ i +
            betaI X Y μ p (kell ℓ) γ j) / 2) := by
        have hAv' : (1 / (n : ℝ)) * ∑ r : Fin n, Ws r i j (kell ℓ) =
            (betaI X Y μ p (kell ℓ) γ i +
              betaI X Y μ p (kell ℓ) γ j) / 2 := by
          simpa [Ws, Comb, Sel, SelU, add_comm] using hAv
        field_simp [hnR.ne'] at hAv' ⊢
        linarith
      rw [hsum_ws]
  have hreorder :
      (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ∑ ℓ ∈ Finset.Icc (m + 1) k, T r i j ℓ)
      = ∑ i : Fin n, ∑ ℓ ∈ Finset.Icc (m + 1) k, ∑ j : Fin n, ∑ r : Fin n,
          T r i j ℓ := by
    calc
      (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ∑ ℓ ∈ Finset.Icc (m + 1) k, T r i j ℓ)
          = ∑ i : Fin n, ∑ r : Fin n, ∑ j : Fin n,
              ∑ ℓ ∈ Finset.Icc (m + 1) k, T r i j ℓ := by
            rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n,
              ∑ ℓ ∈ Finset.Icc (m + 1) k, T r i j ℓ := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ ℓ ∈ Finset.Icc (m + 1) k,
              ∑ r : Fin n, T r i j ℓ := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ ℓ ∈ Finset.Icc (m + 1) k, ∑ j : Fin n,
              ∑ r : Fin n, T r i j ℓ := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
  have hbig_le :
      (∑ i : Fin n, ∑ ℓ ∈ Finset.Icc (m + 1) k, ∑ j : Fin n, ∑ r : Fin n,
          T r i j ℓ)
      ≤ ∑ i : Fin n, ∑ ℓ ∈ Finset.Icc (m + 1) k,
          K i ℓ * ∑ j : Fin n, (n : ℝ) *
            ((betaI X Y μ p (kell ℓ) γ i + betaI X Y μ p (kell ℓ) γ j) / 2) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro ℓ hℓ
    have hℓ' := Finset.mem_Icc.mp hℓ
    exact hJ i ℓ hℓ'.1 hℓ'.2
  have hsumj_eq : ∀ (i : Fin n) (ℓ : ℕ),
      ∑ j : Fin n, (n : ℝ) *
          ((betaI X Y μ p (kell ℓ) γ i + betaI X Y μ p (kell ℓ) γ j) / 2) =
        (n : ℝ) ^ 2 * ((betaI X Y μ p (kell ℓ) γ i +
          betaBar X Y μ p (kell ℓ) γ) / 2) := by
    intro i ℓ
    have hsum_beta : ∑ j : Fin n, betaI X Y μ p (kell ℓ) γ j =
        (n : ℝ) * betaBar X Y μ p (kell ℓ) γ := by
      rw [betaBar]
      field_simp [hnR.ne']
    calc
      ∑ j : Fin n, (n : ℝ) *
          ((betaI X Y μ p (kell ℓ) γ i + betaI X Y μ p (kell ℓ) γ j) / 2)
          = (n : ℝ) / 2 * ∑ j : Fin n,
              (betaI X Y μ p (kell ℓ) γ i + betaI X Y μ p (kell ℓ) γ j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = (n : ℝ) / 2 * ((n : ℝ) * betaI X Y μ p (kell ℓ) γ i +
            ∑ j : Fin n, betaI X Y μ p (kell ℓ) γ j) := by
            congr 1
            rw [Finset.sum_add_distrib]
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (n : ℝ) ^ 2 * ((betaI X Y μ p (kell ℓ) γ i +
            betaBar X Y μ p (kell ℓ) γ) / 2) := by
            rw [hsum_beta]
            ring
  have hn2pos : 0 < (n : ℝ) ^ 2 := by positivity
  calc
    (1 / (n : ℝ) ^ 2) *
        (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          ∑ ℓ ∈ Finset.Icc (m + 1) k, T r i j ℓ)
        = (1 / (n : ℝ) ^ 2) *
          (∑ i : Fin n, ∑ ℓ ∈ Finset.Icc (m + 1) k, ∑ j : Fin n, ∑ r : Fin n,
            T r i j ℓ) := by rw [hreorder]
    _ ≤ (1 / (n : ℝ) ^ 2) *
          (∑ i : Fin n, ∑ ℓ ∈ Finset.Icc (m + 1) k,
            K i ℓ * ∑ j : Fin n, (n : ℝ) *
              ((betaI X Y μ p (kell ℓ) γ i + betaI X Y μ p (kell ℓ) γ j) / 2)) := by
          exact mul_le_mul_of_nonneg_left hbig_le (by positivity)
    _ = Gamma X Y μ m k γ kell p η (1 / σ) := by
      unfold Gamma
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ℓ _
      rw [hsumj_eq i ℓ]
      dsimp only [K]
      field_simp [hn2pos.ne']
      ring
  /- @proof-region region.target-node.session.6751fbb0b67a349c end -/

end Statlib.Imported

