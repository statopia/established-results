import Lean
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.ExternalNodes.Node_6515c10a3b2a6920f75d
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Vocabulary
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.ProvedNodes
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Base

namespace PaperProofTasks.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory

theorem Theorem_14 {X : Type*} [MeasurableSpace X] {K : ℕ} (hK : 0 < K)
    (π : Fin K → ℝ) (hπ_pos : ∀ y : Fin K, 0 < π y)
    (hπ_sum : ∑ y : Fin K, π y = 1)
    (P_y : Fin K → Measure X) (hP_y : ∀ y : Fin K, IsProbabilityMeasure (P_y y))
    (p : Fin K → X → ℝ) (hp_meas : ∀ y : Fin K, Measurable (p y))
    (hp_nonneg : ∀ (y : Fin K) (x : X), 0 ≤ p y x)
    (hp_sum : ∀ x : X, ∑ y : Fin K, p y x = 1)
    (hp_post : ∀ y : Fin K, ENNReal.ofReal (π y) • P_y y =
      Measure.withDensity (labelMarginal π P_y) (fun x => ENNReal.ofReal (p y x)))
    (α : Fin K → ℝ) (hα : ∀ y : Fin K, 0 < α y ∧ α y < 1)
    (αTot : ℝ) (hαTot : 0 < αTot ∧ αTot < 1) (γ : ℝ) (hγ : 0 < γ) :
    (∀ c1 c2 s0 : ℝ, 0 < c1 → 0 < c2 → 0 < s0 →
      (∀ (y : Fin K) (s : ℝ), s ∈ Set.Icc (-s0) s0 →
        c1 * |s| ^ γ ≤ |labelCDFY P_y p y (oracleThresholdY P_y p α y + s)
            - labelCDFY P_y p y (oracleThresholdY P_y p α y)| ∧
        |labelCDFY P_y p y (oracleThresholdY P_y p α y + s)
            - labelCDFY P_y p y (oracleThresholdY P_y p α y)| ≤ c2 * |s| ^ γ) →
      ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 0 < n →
        ∀ (phat : (Fin n → X × Fin K) → Fin K → X → ℝ),
        (∀ y : Fin K, Measurable (fun q : (Fin n → X × Fin K) × X => phat q.1 y q.2)) →
        ∀ (ε δ : ℝ), 0 ≤ ε → 0 ≤ δ →
        (∀ y : Fin K, (labelSample n π P_y).real
            {ω : Fin n → X × Fin K | ∃ x : X, ε ≤ |phat ω y x - p y x|} ≤ δ) →
        1 - (K : ℝ) * δ - 1 / (n : ℝ) ≤
          (labelSample n π P_y).real
            {ω : Fin n → X × Fin K | ∀ y : Fin K,
              (P_y y).real (symmDiff (hatClassY phat α ω y) (oracleClassY P_y p α y))
                ≤ c * (ε ^ γ + Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))}) ∧
    (∀ c1 c2 s0 : ℝ, 0 < c1 → 0 < c2 → 0 < s0 →
      (∀ (y : Fin K) (s : ℝ), s ∈ Set.Icc (-s0) s0 →
        c1 * |s| ^ γ ≤ |labelCDFY P_y p y (oracleThresholdTotal π P_y p αTot + s)
            - labelCDFY P_y p y (oracleThresholdTotal π P_y p αTot)| ∧
        |labelCDFY P_y p y (oracleThresholdTotal π P_y p αTot + s)
            - labelCDFY P_y p y (oracleThresholdTotal π P_y p αTot)| ≤ c2 * |s| ^ γ) →
      ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 0 < n →
        ∀ (phat : (Fin n → X × Fin K) → Fin K → X → ℝ),
        (∀ y : Fin K, Measurable (fun q : (Fin n → X × Fin K) × X => phat q.1 y q.2)) →
        ∀ (ε δ : ℝ), 0 ≤ ε → 0 ≤ δ →
        (∀ y : Fin K, (labelSample n π P_y).real
            {ω : Fin n → X × Fin K | ∃ x : X, ε ≤ |phat ω y x - p y x|} ≤ δ) →
        1 - (K : ℝ) * δ - 1 / (n : ℝ) ≤
          (labelSample n π P_y).real
            {ω : Fin n → X × Fin K |
              (labelJoint π P_y).real (symmDiff (hatLabelSet phat αTot ω)
                (oracleLabelSet π P_y p αTot))
                ≤ c * (ε ^ γ + (K : ℝ) * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))})
:= by
  /- @proof-region region.root.11397416056d begin -/
  constructor
  · intro c1 c2 s0 hc1 hc2 hs0 hmargin
    obtain ⟨Nctrl, hNctrl2, hNctrl⟩ :=
      classwise_empirical_cdf_control_a9301071 hK π hπ_pos hπ_sum P_y hP_y p hp_meas
    obtain ⟨hYcdf, _hHcdf⟩ :=
      label_cdf_basic_properties_78756444 hK π hπ_pos hπ_sum P_y hP_y p hp_meas
    let lam : ℝ := sInf (Set.range π)
    have hlampos : 0 < lam := by
      haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      obtain ⟨y0, hy0⟩ := Finite.exists_min (fun y : Fin K => π y)
      have hbdd : BddBelow (Set.range π) :=
        ⟨π y0, by rintro _ ⟨y, rfl⟩; exact hy0 y⟩
      have hne : (Set.range π).Nonempty := ⟨π y0, y0, rfl⟩
      have hs : sInf (Set.range π) = π y0 := by
        apply le_antisymm
        · exact csInf_le hbdd ⟨y0, rfl⟩
        · exact le_csInf hne (by rintro _ ⟨y, rfl⟩; exact hy0 y)
      simpa [lam, hs] using hπ_pos y0
    have sqrt_pos_of_pos : ∀ {x : ℝ}, 0 < x → 0 < Real.sqrt x := by
      intro x hx
      by_contra h
      have hle : Real.sqrt x ≤ 0 := le_of_not_gt h
      have hge : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      have heq : Real.sqrt x = 0 := le_antisymm hle hge
      have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
      rw [heq] at hsq
      norm_num at hsq
      linarith
    let Acl : ℝ := 2 / Real.sqrt lam
    have hAclpos : 0 < Acl := by
      have hsqrt : 0 < Real.sqrt lam := sqrt_pos_of_pos hlampos
      exact div_pos (by norm_num) hsqrt
    have hAclnonneg : 0 ≤ Acl := le_of_lt hAclpos
    let C0 : ℝ := 2 * c2 * ((2 : ℝ) ^ (2 * γ) + (2 : ℝ) ^ (γ + 1) / c1)
    have hC0pos : 0 < C0 := by
      have h1 : 0 < (2 : ℝ) ^ (2 * γ) := Real.rpow_pos_of_pos (by norm_num) (2 * γ)
      have h2a : 0 < (2 : ℝ) ^ (γ + 1) := Real.rpow_pos_of_pos (by norm_num) (γ + 1)
      have h2 : 0 < (2 : ℝ) ^ (γ + 1) / c1 := div_pos h2a hc1
      have hsum : 0 < (2 : ℝ) ^ (2 * γ) + (2 : ℝ) ^ (γ + 1) / c1 := add_pos h1 h2
      have h := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hc2) hsum
      simpa [C0] using h
    let bdd : ℝ := c1 * (s0 / 4) ^ γ / (2 * Acl)
    have hbddpos : 0 < bdd := by
      have hs04 : 0 < s0 / 4 := by linarith [hs0]
      have hpow : 0 < (s0 / 4) ^ γ := Real.rpow_pos_of_pos hs04 γ
      have hden : 0 < 2 * Acl := mul_pos (by norm_num) hAclpos
      have h := div_pos (mul_pos hc1 hpow) hden
      simpa [bdd] using h
    let eps0 : ℝ := s0 / 8
    have heps0pos : 0 < eps0 := by
      show 0 < s0 / 8
      linarith [hs0]
    have heps0powpos : 0 < eps0 ^ γ := Real.rpow_pos_of_pos heps0pos γ
    let smallSum : ℝ :=
      ∑ n ∈ Finset.Icc 2 (Nctrl - 1),
        (Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))⁻¹
    have hsmallSum_nonneg : 0 ≤ smallSum := by
      apply Finset.sum_nonneg
      intro n _
      exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    let c : ℝ := 1 + C0 + C0 * Acl + 1 / (eps0 ^ γ) + 1 / bdd + smallSum
    have hC0nonneg : 0 ≤ C0 := le_of_lt hC0pos
    have hC0Anonneg : 0 ≤ C0 * Acl := mul_nonneg hC0nonneg hAclnonneg
    have hinvEpsNonneg : 0 ≤ 1 / (eps0 ^ γ) :=
      le_of_lt (one_div_pos.mpr heps0powpos)
    have hinvBddNonneg : 0 ≤ 1 / bdd := le_of_lt (one_div_pos.mpr hbddpos)
    have hcpos : 0 < c := by
      dsimp [c]
      linarith
    have hc_ge_C0 : C0 ≤ c := by
      dsimp [c]
      linarith
    have hc_ge_C0A : C0 * Acl ≤ c := by
      dsimp [c]
      linarith
    have hc_ge_invEps : 1 / (eps0 ^ γ) ≤ c := by
      dsimp [c]
      linarith
    have hc_ge_eps : 1 ≤ c * eps0 ^ γ := by
      have hmul := mul_le_mul_of_nonneg_right hc_ge_invEps (le_of_lt heps0powpos)
      have hne : eps0 ^ γ ≠ 0 := ne_of_gt heps0powpos
      have hone : (1 / (eps0 ^ γ)) * eps0 ^ γ = 1 := by
        field_simp [hne]
      rwa [hone] at hmul
    have hc_small : ∀ n : ℕ, 2 ≤ n → n < Nctrl →
      1 ≤ c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      intro n hn2 hnlt
      have hnmem : n ∈ Finset.Icc 2 (Nctrl - 1) := by
        rw [Finset.mem_Icc]
        exact ⟨hn2, by omega⟩
      have hterm := Finset.single_le_sum
        (s := Finset.Icc 2 (Nctrl - 1))
        (f := fun k : ℕ => (Real.sqrt (Real.log (k : ℝ) / (k : ℝ)))⁻¹)
        (by intro k _; exact inv_nonneg.mpr (Real.sqrt_nonneg _)) hnmem
      have hc_ge_sum : smallSum ≤ c := by
        dsimp [c]
        linarith [hC0nonneg, hC0Anonneg, hinvEpsNonneg, hinvBddNonneg]
      have hSpos : 0 < Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
        have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
          exact_mod_cast (by omega : 1 < n)
        have hnposR : (0 : ℝ) < (n : ℝ) := by
          exact_mod_cast (by omega : 0 < n)
        have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
        have hratio : 0 < Real.log (n : ℝ) / (n : ℝ) := div_pos hlogpos hnposR
        exact sqrt_pos_of_pos hratio
      have hle_inv : (Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))⁻¹ ≤ c :=
        le_trans hterm hc_ge_sum
      have hmul := mul_le_mul_of_nonneg_right hle_inv (le_of_lt hSpos)
      have hinv : (Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))⁻¹ *
          Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) = 1 := by
        exact inv_mul_cancel₀ (ne_of_gt hSpos)
      rwa [hinv] at hmul
    have hc_large_s : ∀ n : ℕ, 2 ≤ n →
      s0 / 4 < (2 * (Acl * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) / c1) ^ (1 / γ) →
      1 ≤ c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      intro n hn2 hbig
      let S : ℝ := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
      let x : ℝ := 2 * (Acl * S) / c1
      have hs04nonneg : 0 ≤ s0 / 4 := by linarith [hs0]
      have hSnonneg : 0 ≤ S := Real.sqrt_nonneg _
      have hxnonneg : 0 ≤ x := by
        dsimp [x]
        have hnum : 0 ≤ 2 * (Acl * S) := mul_nonneg (by norm_num) (mul_nonneg hAclnonneg hSnonneg)
        exact div_nonneg hnum (le_of_lt hc1)
      have hpowlt : (s0 / 4) ^ γ < (x ^ (1 / γ)) ^ γ :=
        Real.rpow_lt_rpow hs04nonneg (by simpa [x, S] using hbig) hγ
      have heqpow : (x ^ (1 / γ)) ^ γ = x := by
        have h := Real.rpow_inv_rpow hxnonneg (ne_of_gt hγ)
        simpa [one_div] using h
      have hxgt : (s0 / 4) ^ γ < x := by
        rwa [heqpow] at hpowlt
      have hmul : c1 * (s0 / 4) ^ γ < (2 * Acl) * S := by
        have h := mul_lt_mul_of_pos_left hxgt hc1
        dsimp [x] at h
        have hc1ne : c1 ≠ 0 := ne_of_gt hc1
        field_simp [hc1ne] at h
        nlinarith
      have hdenpos : 0 < 2 * Acl := mul_pos (by norm_num : (0 : ℝ) < 2) hAclpos
      have hbddlt : bdd < S := by
        dsimp [bdd]
        rw [div_lt_iff₀ hdenpos]
        nlinarith
      have hSpos : 0 < S := lt_trans hbddpos hbddlt
      have hinvBdd_le_c : 1 / bdd ≤ c := by
        dsimp [c]
        linarith [hC0nonneg, hC0Anonneg, hinvEpsNonneg, hsmallSum_nonneg]
      have hmul2 := mul_le_mul_of_nonneg_right hinvBdd_le_c (le_of_lt hSpos)
      have hratio : 1 < (1 / bdd) * S := by
        have h := mul_lt_mul_of_pos_left hbddlt (one_div_pos.mpr hbddpos)
        have hone : (1 / bdd) * bdd = 1 := by
          field_simp [ne_of_gt hbddpos]
        rwa [hone] at h
      exact le_of_lt (lt_of_lt_of_le hratio hmul2)
    refine ⟨c, hcpos, ?_⟩
    intro n hn phat hphat eps del heps hdel hest
    let S : ℝ := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
    haveI hjoint : IsProbabilityMeasure (labelJoint π P_y) := by
      refine ⟨?_⟩
      have hprod : ∀ y : Fin K,
          ((P_y y).prod (Measure.dirac y)) Set.univ = 1 := by
        intro y
        haveI : IsProbabilityMeasure ((P_y y).prod (Measure.dirac y)) := inferInstance
        exact MeasureTheory.IsProbabilityMeasure.measure_univ
      have hsumENN : (∑ y : Fin K, ENNReal.ofReal (π y)) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := π)
          (by intro y _; exact le_of_lt (hπ_pos y))]
        simp [hπ_sum]
      rw [labelJoint, MeasureTheory.Measure.coe_finset_sum, Finset.sum_apply]
      simp [MeasureTheory.Measure.smul_apply, hprod, hsumENN]
    haveI hsample : IsProbabilityMeasure (labelSample n π P_y) := by
      rw [labelSample]
      infer_instance
    have hepspow_nonneg : 0 ≤ eps ^ γ := Real.rpow_nonneg heps γ
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hSnonneg : 0 ≤ S := Real.sqrt_nonneg _
    let Good : Set (Fin n → X × Fin K) :=
      {ω | ∀ y : Fin K,
        (P_y y).real (symmDiff (hatClassY phat α ω y) (oracleClassY P_y p α y))
          ≤ c * (eps ^ γ + S)}
    have htarget : (1 - (K : ℝ) * del - 1 / (n : ℝ)) ≤
        (labelSample n π P_y).real Good := by
      by_cases hn1 : n = 1
      · subst n
        have hleft : 1 - (K : ℝ) * del - 1 / ((1 : ℕ) : ℝ) ≤ 0 := by
          norm_num
          have hKdel : 0 ≤ (K : ℝ) * del := mul_nonneg hK0 hdel
          linarith
        exact le_trans hleft (MeasureTheory.measureReal_nonneg)
      have hn2 : 2 ≤ n := by omega
      have finish_all : 1 ≤ c * (eps ^ γ + S) →
          (1 - (K : ℝ) * del - 1 / (n : ℝ)) ≤
            (labelSample n π P_y).real Good := by
        intro hone
        have hGood_univ : Good = Set.univ := by
          ext ω
          simp only [Good, Set.mem_setOf_eq, Set.mem_univ, iff_true]
          intro y
          haveI : IsProbabilityMeasure (P_y y) := hP_y y
          have hle1 : (P_y y).real
              (symmDiff (hatClassY phat α ω y) (oracleClassY P_y p α y)) ≤ 1 :=
            MeasureTheory.measureReal_le_one
          exact le_trans hle1 hone
        rw [hGood_univ, MeasureTheory.probReal_univ]
        have hKdel : 0 ≤ (K : ℝ) * del := mul_nonneg hK0 hdel
        have hinv : 0 ≤ 1 / (n : ℝ) := by positivity
        linarith
      have hle_of_S : 1 ≤ c * S → 1 ≤ c * (eps ^ γ + S) := by
        intro hSle
        have hSle2 : S ≤ eps ^ γ + S := by linarith
        have hmul := mul_le_mul_of_nonneg_left hSle2 (le_of_lt hcpos)
        exact le_trans hSle hmul
      by_cases hsmalln : n < Nctrl
      · exact finish_all (hle_of_S (hc_small n hn2 hsmalln))
      have hNle : Nctrl ≤ n := by omega
      by_cases hepsbig : eps0 ≤ eps
      · have hpowle : eps0 ^ γ ≤ eps ^ γ :=
          Real.rpow_le_rpow (le_of_lt heps0pos) hepsbig (le_of_lt hγ)
        have hone : 1 ≤ c * (eps ^ γ + S) := by
          have h1 : 1 ≤ c * eps ^ γ := by
            have h := mul_le_mul_of_nonneg_right hc_ge_eps (le_of_lt heps0powpos)
            nlinarith
          have hle2 : c * eps ^ γ ≤ c * (eps ^ γ + S) := by
            have := mul_le_mul_of_nonneg_left (by linarith : eps ^ γ ≤ eps ^ γ + S) (le_of_lt hcpos)
            simpa using this
          exact le_trans h1 hle2
        exact finish_all hone
      have hepslt : eps < eps0 := by linarith
      by_cases hbigs : s0 / 4 <
          (2 * (Acl * S) / c1) ^ (1 / γ)
      · exact finish_all (hle_of_S (hc_large_s n hn2 hbigs))
      have hsle : (2 * (Acl * S) / c1) ^ (1 / γ) ≤ s0 / 4 := le_of_not_gt hbigs
      -- remaining regime
      let BadEmp : Set (Fin n → X × Fin K) :=
        {ω | ∃ y : Fin K,
          let N_y : ℕ := ∑ i : Fin n, if (ω i).2 = y then (1 : ℕ) else 0;
          N_y = 0 ∨
            (0 < N_y ∧
              sSup {d : ℝ |
                ∃ t : ℝ,
                  |(1 / (N_y : ℝ)) *
                      (∑ i : Fin n,
                        (if (ω i).2 = y then (1 : ℝ) else 0) *
                        (if p y (ω i).1 ≤ t then (1 : ℝ) else 0)) -
                    labelCDFY P_y p y t| = d} >
                (2 / Real.sqrt (sInf (Set.range π))) * S)}
      let BadEstY : Fin K → Set (Fin n → X × Fin K) :=
        fun y => {ω | ∃ x : X, eps ≤ |phat ω y x - p y x|}
      let BadEst : Set (Fin n → X × Fin K) := ⋃ y : Fin K, BadEstY y
      have hBemp_bound : (labelSample n π P_y).real BadEmp ≤ 1 / (n : ℝ) := by
        simpa [BadEmp, S, lam, Acl] using hNctrl n hNle
      have hBadEst_measure : (labelSample n π P_y).real BadEst ≤ (K : ℝ) * del := by
        have hfin : ∀ s : Finset (Fin K),
            (labelSample n π P_y).real (⋃ y ∈ s, BadEstY y) ≤
              ∑ y ∈ s, (labelSample n π P_y).real (BadEstY y) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
              have hle := MeasureTheory.measureReal_union_le
                (μ := labelSample n π P_y) (BadEstY a) (⋃ y ∈ s, BadEstY y)
              linarith
        have huniv := hfin Finset.univ
        have hsumle : (∑ y ∈ (Finset.univ : Finset (Fin K)),
              (labelSample n π P_y).real (BadEstY y)) ≤ (K : ℝ) * del := by
          have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K)))
            (fun y _ => hest y)
          simpa using this
        have hEq : BadEst = ⋃ y ∈ (Finset.univ : Finset (Fin K)), BadEstY y := by
          ext ω
          simp [BadEst]
        rw [hEq]
        exact le_trans huniv hsumle
      have hgood_on_compl : ∀ ω : Fin n → X × Fin K,
          ω ∉ BadEmp → ω ∉ BadEst → ω ∈ Good := by
        intro ω hnotBemp hnotBest
        have hest_all : ∀ (y : Fin K) (x : X), |phat ω y x - p y x| ≤ eps := by
          intro y x
          have hnot : ¬ eps ≤ |phat ω y x - p y x| := by
            intro hle
            apply hnotBest
            exact Set.mem_iUnion.mpr ⟨y, ⟨x, hle⟩⟩
          exact le_of_lt (not_le.mp hnot)
        change ∀ y : Fin K,
          (P_y y).real (symmDiff (hatClassY phat α ω y) (oracleClassY P_y p α y))
            ≤ c * (eps ^ γ + S)
        intro y
        haveI : IsProbabilityMeasure (P_y y) := hP_y y
        let m : ℕ := ∑ i : Fin n, if (ω i).2 = y then (1 : ℕ) else 0
        let η : ℝ := (2 / Real.sqrt (sInf (Set.range π))) * S
        have hη_nonneg : 0 ≤ η := by
          dsimp [η]
          have hcoef : 0 ≤ 2 / Real.sqrt (sInf (Set.range π)) := by
            have hA : (2 / Real.sqrt (sInf (Set.range π))) = Acl := by
              simp [Acl, lam]
            rw [hA]
            exact hAclnonneg
          exact mul_nonneg hcoef hSnonneg
        have hYnot : ¬ (m = 0 ∨
            (0 < m ∧
              sSup {d : ℝ |
                ∃ t : ℝ,
                  |(1 / (m : ℝ)) *
                      (∑ i : Fin n,
                        (if (ω i).2 = y then (1 : ℝ) else 0) *
                        (if p y (ω i).1 ≤ t then (1 : ℝ) else 0)) -
                    labelCDFY P_y p y t| = d} > η)) := by
          intro hbad
          apply hnotBemp
          exact ⟨y, by simpa [m, η] using hbad⟩
        have hmpos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h0 | hpos
          · exact False.elim (hYnot (Or.inl h0))
          · exact hpos
        have hmR : 0 < (m : ℝ) := by exact_mod_cast hmpos
        let D : Set ℝ := {d : ℝ |
          ∃ t : ℝ,
            |(1 / (m : ℝ)) *
                (∑ i : Fin n,
                  (if (ω i).2 = y then (1 : ℝ) else 0) *
                  (if p y (ω i).1 ≤ t then (1 : ℝ) else 0)) -
              labelCDFY P_y p y t| = d}
        have hsup_le : sSup D ≤ η := by
          by_contra hnot
          have hgt : η < sSup D := lt_of_not_ge hnot
          exact hYnot (Or.inr ⟨hmpos, hgt⟩)
        have hmcard : Fintype.card {i : Fin n // (ω i).2 = y} = m := by
          have hcardf : Fintype.card {i : Fin n // (ω i).2 = y} =
              (Finset.univ.filter (fun i : Fin n => (ω i).2 = y)).card :=
            Fintype.card_ofFinset
              (Finset.univ.filter (fun i : Fin n => (ω i).2 = y))
              (by
                intro x
                change (x ∈ Finset.univ.filter (fun i : Fin n => (ω i).2 = y)) ↔
                  x ∈ ({i : Fin n | (ω i).2 = y} : Set (Fin n))
                simp)
          rw [hcardf, Finset.card_filter]
        let e : Fin m ≃ {i : Fin n // (ω i).2 = y} :=
          (Fintype.equivFinOfCardEq hmcard).symm
        let zseq : Fin m → ℝ := fun k => p y (ω (e k).1).1
        let wseq : Fin m → ℝ := fun k => phat ω y (ω (e k).1).1
        have hclose_seq : ∀ k : Fin m, |wseq k - zseq k| ≤ eps := by
          intro k
          exact hest_all y (ω (e k).1).1
        have hsum_sub : ∀ g : Fin n → ℝ,
            (∑ i : Fin n, (if (ω i).2 = y then (1 : ℝ) else 0) * g i) =
              ∑ k : Fin m, g (e k).1 := by
          intro g
          have h1 : (∑ i : Fin n,
              (if (ω i).2 = y then (1 : ℝ) else 0) * g i) =
              ∑ i : Fin n, (if (ω i).2 = y then g i else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hp : (ω i).2 = y <;> simp [hp]
          rw [h1, ← Finset.sum_filter]
          rw [Finset.sum_subtype
            (s := Finset.univ.filter (fun i : Fin n => (ω i).2 = y))
            (p := fun i : Fin n => (ω i).2 = y)
            (by intro x; simp) g]
          rw [← Equiv.sum_comp e (fun i : {i : Fin n // (ω i).2 = y} => g i.1)]
        have heq_emp : ∀ t : ℝ,
            (∑ i : Fin n,
              (if (ω i).2 = y then (1 : ℝ) else 0) *
              (if p y (ω i).1 ≤ t then (1 : ℝ) else 0)) =
            ∑ k : Fin m, if zseq k ≤ t then (1 : ℝ) else 0 := by
          intro t
          exact hsum_sub (fun i => if p y (ω i).1 ≤ t then (1 : ℝ) else 0)
        have hden : (∑ i : Fin n, if (ω i).2 = y then (1 : ℝ) else 0) =
            (m : ℝ) := by
          have := hsum_sub (fun _ : Fin n => (1 : ℝ))
          simpa [m] using this
        have hsum_sub' : ∀ t : ℝ,
            (∑ i : Fin n,
              (if t ≤ phat ω y (ω i).1 then (1 : ℝ) else 0) *
              (if (ω i).2 = y then (1 : ℝ) else 0)) =
            ∑ k : Fin m, if t ≤ wseq k then (1 : ℝ) else 0 := by
          intro t
          have h := hsum_sub (fun i : Fin n =>
            if t ≤ phat ω y (ω i).1 then (1 : ℝ) else 0)
          calc
            (∑ i : Fin n,
                (if t ≤ phat ω y (ω i).1 then (1 : ℝ) else 0) *
                (if (ω i).2 = y then (1 : ℝ) else 0))
                = ∑ i : Fin n,
                    (if (ω i).2 = y then (1 : ℝ) else 0) *
                    (if t ≤ phat ω y (ω i).1 then (1 : ℝ) else 0) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  ring
            _ = ∑ k : Fin m, if t ≤ wseq k then (1 : ℝ) else 0 := h
        have hhatCov : ∀ t : ℝ, hatCovY phat ω y t =
            (1 / (m : ℝ)) *
              (∑ k : Fin m, if t ≤ wseq k then (1 : ℝ) else 0) := by
          intro t
          dsimp [hatCovY]
          rw [hden, hsum_sub' t]
          ring
        have htauhat : hatThresholdY phat α ω y =
            sSup {t : ℝ | 1 - α y ≤
              (1 / (m : ℝ)) *
                (∑ k : Fin m, if t ≤ wseq k then (1 : ℝ) else 0)} := by
          unfold hatThresholdY
          congr 1
          ext t
          simp [hhatCov t]
        have hbound1 : ∀ t : ℝ,
            |(1 / (m : ℝ)) *
                (∑ i : Fin n,
                  (if (ω i).2 = y then (1 : ℝ) else 0) *
                  (if p y (ω i).1 ≤ t then (1 : ℝ) else 0)) -
              labelCDFY P_y p y t| ≤ 1 := by
          intro t
          have hsum_nonneg : 0 ≤ ∑ k : Fin m, if zseq k ≤ t then (1 : ℝ) else 0 := by
            apply Finset.sum_nonneg
            intro k _
            split_ifs <;> norm_num
          have hsum_le_m : (∑ k : Fin m, if zseq k ≤ t then (1 : ℝ) else 0) ≤
              (m : ℝ) := by
            have hle : (∑ k : Fin m, if zseq k ≤ t then (1 : ℝ) else 0) ≤
                ∑ _k : Fin m, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro k _
              split_ifs <;> norm_num
            simpa using hle
          have hinv_nonneg : 0 ≤ 1 / (m : ℝ) := by positivity
          have hemp_nonneg : 0 ≤
              (1 / (m : ℝ)) *
                (∑ k : Fin m, if zseq k ≤ t then (1 : ℝ) else 0) :=
            mul_nonneg hinv_nonneg hsum_nonneg
          have hemp_le_one :
              (1 / (m : ℝ)) *
                (∑ k : Fin m, if zseq k ≤ t then (1 : ℝ) else 0) ≤ 1 := by
            have hmul := mul_le_mul_of_nonneg_left hsum_le_m hinv_nonneg
            have hmm : (1 / (m : ℝ)) * (m : ℝ) = 1 := by
              field_simp [ne_of_gt hmR]
            rwa [hmm] at hmul
          rw [heq_emp t]
          have hFrange := (hYcdf y).2.1 t
          rw [abs_le]
          constructor <;> linarith
        have hDevBdd : BddAbove D := by
          refine ⟨1, ?_⟩
          rintro d ⟨t, rfl⟩
          exact hbound1 t
        have hsup_all : ∀ t : ℝ,
            |(1 / (m : ℝ)) *
                (∑ i : Fin n,
                  (if (ω i).2 = y then (1 : ℝ) else 0) *
                  (if p y (ω i).1 ≤ t then (1 : ℝ) else 0)) -
              labelCDFY P_y p y t| ≤ η := by
          intro t
          have hmem : |(1 / (m : ℝ)) *
                (∑ i : Fin n,
                  (if (ω i).2 = y then (1 : ℝ) else 0) *
                  (if p y (ω i).1 ≤ t then (1 : ℝ) else 0)) -
              labelCDFY P_y p y t| ∈ D := ⟨t, rfl⟩
          exact le_trans (le_csSup hDevBdd hmem) hsup_le
        have hη_eq : η = Acl * S := by
          simp [η, Acl, lam]
        have hR : 2 * eps + (2 * η / c1) ^ ((1 : ℝ) / γ) < s0 := by
          rw [hη_eq]
          have hepslt' : eps < s0 / 8 := by simpa [eps0] using hepslt
          have h2eps : 2 * eps < s0 / 4 := by linarith
          linarith [h2eps, hsle, hs0]
        have hW_meas : Measurable (fun x : X => phat ω y x) := by
          exact (hphat y).comp
            (Measurable.prodMk (f := fun _ : X => ω) measurable_const measurable_id)
        have hsup_all_z : ∀ t : ℝ,
            |(1 / (m : ℝ)) *
                (∑ k : Fin m, if zseq k ≤ t then (1 : ℝ) else 0) -
              labelCDFY P_y p y t| ≤ η := by
          intro t
          rw [← heq_emp t]
          exact hsup_all t
        have hdet := det_quantile_symmdiff_lemma_590c19b7
          c1 c2 s0 γ hc1 hc2 hs0 hγ
          (α y) (hα y).1 (hα y).2
          (fun t : ℝ => labelCDFY P_y p y t)
          (hYcdf y).1
          (hYcdf y).2.1
          (hYcdf y).2.2.1
          (hYcdf y).2.2.2.1
          (hYcdf y).2.2.2.2
          (oracleThresholdY P_y p α y) rfl
          (hmargin y)
          m hmpos
          zseq wseq
          eps η heps hη_nonneg
          hclose_seq
          hsup_all_z
          hR
          (hatThresholdY phat α ω y)
          htauhat
          (P_y y)
          (fun x : X => p y x)
          (fun x : X => phat ω y x)
          (hp_meas y) hW_meas
          (by intro t; rfl)
          (by intro x; exact hest_all y x)
        have hdet' : (P_y y).real
            (symmDiff (hatClassY phat α ω y) (oracleClassY P_y p α y)) ≤
            C0 * (eps ^ γ + η) := by
          simpa [C0, hatClassY, oracleClassY] using hdet
        have h1 := mul_le_mul_of_nonneg_right hc_ge_C0 hepspow_nonneg
        have h2 := mul_le_mul_of_nonneg_right hc_ge_C0A hSnonneg
        calc
          (P_y y).real
              (symmDiff (hatClassY phat α ω y) (oracleClassY P_y p α y))
              ≤ C0 * (eps ^ γ + η) := hdet'
          _ = C0 * eps ^ γ + (C0 * Acl) * S := by
              rw [hη_eq]
              ring
          _ ≤ c * eps ^ γ + c * S := add_le_add h1 h2
          _ = c * (eps ^ γ + S) := by ring
      have hcomp_subset : Goodᶜ ⊆ BadEmp ∪ BadEst := by
        intro ω hnotGood
        by_contra hnotBad
        have hnotBemp : ω ∉ BadEmp := by
          intro h
          exact hnotBad (Or.inl h)
        have hnotBest : ω ∉ BadEst := by
          intro h
          exact hnotBad (Or.inr h)
        exact hnotGood (hgood_on_compl ω hnotBemp hnotBest)
      have hBadUnion : (labelSample n π P_y).real (BadEmp ∪ BadEst) ≤
          (K : ℝ) * del + 1 / (n : ℝ) := by
        have hle := MeasureTheory.measureReal_union_le
          (μ := labelSample n π P_y) BadEmp BadEst
        linarith
      have hGoodComp : (labelSample n π P_y).real Goodᶜ ≤
          (K : ℝ) * del + 1 / (n : ℝ) := by
        exact le_trans (MeasureTheory.measureReal_mono hcomp_subset) hBadUnion
      have hunion_le : (1 : ℝ) ≤
          (labelSample n π P_y).real Good + (labelSample n π P_y).real Goodᶜ := by
        have hle := MeasureTheory.measureReal_union_le
          (μ := labelSample n π P_y) Good Goodᶜ
        have hassoc : Good ∪ Goodᶜ = Set.univ := by
          ext z
          simp
        rw [hassoc, MeasureTheory.probReal_univ] at hle
        exact hle
      linarith
    exact htarget
  · intro c1 c2 s0 hc1 hc2 hs0 hmargin
    obtain ⟨NtotCtrl, hNtot2, hNtotctrl⟩ :=
      total_empirical_cdf_control_2b59fe85 hK π hπ_pos hπ_sum P_y hP_y p hp_meas
    obtain ⟨hYcdf, hHcdf⟩ :=
      label_cdf_basic_properties_78756444 hK π hπ_pos hπ_sum P_y hP_y p hp_meas
    let tstar : ℝ := oracleThresholdTotal π P_y p αTot
    have hmargin_total : ∀ s : ℝ, s ∈ Set.Icc (-s0) s0 →
        c1 * |s| ^ γ ≤
          |labelCDF π P_y p (tstar + s) - labelCDF π P_y p tstar| ∧
        |labelCDF π P_y p (tstar + s) - labelCDF π P_y p tstar| ≤
          c2 * |s| ^ γ := by
      intro s hs
      let Dy : Fin K → ℝ := fun y =>
        labelCDFY P_y p y (tstar + s) - labelCDFY P_y p y tstar
      have hHdiff : labelCDF π P_y p (tstar + s) - labelCDF π P_y p tstar =
          ∑ y : Fin K, π y * Dy y := by
        simp [Dy, labelCDF, Finset.sum_sub_distrib, mul_sub]
      have hlow : ∑ y : Fin K, π y * (c1 * |s| ^ γ) ≤
          ∑ y : Fin K, π y * |Dy y| := by
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (hmargin y s hs).1 (le_of_lt (hπ_pos y))
      have hup : ∑ y : Fin K, π y * |Dy y| ≤
          ∑ y : Fin K, π y * (c2 * |s| ^ γ) := by
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (hmargin y s hs).2 (le_of_lt (hπ_pos y))
      have hlow' : c1 * |s| ^ γ ≤ ∑ y : Fin K, π y * |Dy y| := by
        have hsum : (∑ y : Fin K, π y * (c1 * |s| ^ γ)) = c1 * |s| ^ γ := by
          rw [← Finset.sum_mul, hπ_sum]
          ring
        rwa [hsum] at hlow
      have hup' : ∑ y : Fin K, π y * |Dy y| ≤ c2 * |s| ^ γ := by
        have hsum : (∑ y : Fin K, π y * (c2 * |s| ^ γ)) = c2 * |s| ^ γ := by
          rw [← Finset.sum_mul, hπ_sum]
          ring
        rwa [hsum] at hup
      have hAbsEq : |labelCDF π P_y p (tstar + s) - labelCDF π P_y p tstar| =
          ∑ y : Fin K, π y * |Dy y| := by
        by_cases hspos : 0 ≤ s
        · have hDnonneg : ∀ y : Fin K, 0 ≤ Dy y := by
            intro y
            have hmono := (hYcdf y).1
            have hle : tstar ≤ tstar + s := by linarith
            exact sub_nonneg.mpr (hmono hle)
          have hHnonneg : 0 ≤ labelCDF π P_y p (tstar + s) - labelCDF π P_y p tstar := by
            rw [hHdiff]
            apply Finset.sum_nonneg
            intro y _
            exact mul_nonneg (le_of_lt (hπ_pos y)) (hDnonneg y)
          rw [abs_of_nonneg hHnonneg, hHdiff]
          apply Finset.sum_congr rfl
          intro y _
          rw [abs_of_nonneg (hDnonneg y)]
        · have hspos' : s < 0 := lt_of_not_ge hspos
          have hDnonpos : ∀ y : Fin K, Dy y ≤ 0 := by
            intro y
            have hmono := (hYcdf y).1
            have hle : tstar + s ≤ tstar := by linarith
            exact sub_nonpos.mpr (hmono hle)
          have hHnonpos : labelCDF π P_y p (tstar + s) - labelCDF π P_y p tstar ≤ 0 := by
            rw [hHdiff]
            apply Finset.sum_nonpos
            intro y _
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hπ_pos y)) (hDnonpos y)
          calc
            |labelCDF π P_y p (tstar + s) - labelCDF π P_y p tstar|
                = -(labelCDF π P_y p (tstar + s) - labelCDF π P_y p tstar) :=
                  abs_of_nonpos hHnonpos
            _ = -(∑ y : Fin K, π y * Dy y) := by rw [hHdiff]
            _ = ∑ y : Fin K, -(π y * Dy y) := by rw [Finset.sum_neg_distrib]
            _ = ∑ y : Fin K, π y * (-Dy y) := by
                  apply Finset.sum_congr rfl
                  intro y _
                  ring
            _ = ∑ y : Fin K, π y * |Dy y| := by
                  apply Finset.sum_congr rfl
                  intro y _
                  rw [abs_of_nonpos (hDnonpos y)]
      rw [hAbsEq]
      exact ⟨hlow', hup'⟩
    let C0 : ℝ := 2 * c2 * ((2 : ℝ) ^ (2 * γ) + (2 : ℝ) ^ (γ + 1) / c1)
    have hC0pos : 0 < C0 := by
      have h1 : 0 < (2 : ℝ) ^ (2 * γ) := Real.rpow_pos_of_pos (by norm_num) (2 * γ)
      have h2a : 0 < (2 : ℝ) ^ (γ + 1) := Real.rpow_pos_of_pos (by norm_num) (γ + 1)
      have h2 : 0 < (2 : ℝ) ^ (γ + 1) / c1 := div_pos h2a hc1
      have hsum : 0 < (2 : ℝ) ^ (2 * γ) + (2 : ℝ) ^ (γ + 1) / c1 := add_pos h1 h2
      have h := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hc2) hsum
      simpa [C0] using h
    have hC0nonneg : 0 ≤ C0 := le_of_lt hC0pos
    let bddTot : ℝ := c1 * (s0 / 4) ^ γ / 4
    have hbddTotpos : 0 < bddTot := by
      have hs04 : 0 < s0 / 4 := by linarith [hs0]
      have hpow : 0 < (s0 / 4) ^ γ := Real.rpow_pos_of_pos hs04 γ
      have h := div_pos (mul_pos hc1 hpow) (by norm_num : (0 : ℝ) < 4)
      simpa [bddTot] using h
    let eps0 : ℝ := s0 / 8
    have heps0pos : 0 < eps0 := by
      show 0 < s0 / 8
      linarith [hs0]
    have heps0powpos : 0 < eps0 ^ γ := Real.rpow_pos_of_pos heps0pos γ
    let smallSumTot : ℝ :=
      ∑ n ∈ Finset.Icc 2 (NtotCtrl - 1),
        (Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))⁻¹
    have hsmallSumTot_nonneg : 0 ≤ smallSumTot := by
      apply Finset.sum_nonneg
      intro n _
      exact inv_nonneg.mpr (Real.sqrt_nonneg _)
    let c : ℝ := 1 + C0 + 2 * C0 + 1 / (eps0 ^ γ) + 1 / bddTot + smallSumTot
    have h2C0nonneg : 0 ≤ 2 * C0 := mul_nonneg (by norm_num) hC0nonneg
    have hinvEpsNonneg : 0 ≤ 1 / (eps0 ^ γ) :=
      le_of_lt (one_div_pos.mpr heps0powpos)
    have hinvBddNonneg : 0 ≤ 1 / bddTot := le_of_lt (one_div_pos.mpr hbddTotpos)
    have hcpos : 0 < c := by
      dsimp [c]
      linarith
    have hc_ge_C0 : C0 ≤ c := by
      dsimp [c]
      linarith
    have hc_ge_2C0 : 2 * C0 ≤ c := by
      dsimp [c]
      linarith
    have hc_ge_eps : 1 ≤ c * eps0 ^ γ := by
      have hinv_le : 1 / (eps0 ^ γ) ≤ c := by
        dsimp [c]
        linarith [hC0nonneg, h2C0nonneg, hinvBddNonneg, hsmallSumTot_nonneg]
      have hmul := mul_le_mul_of_nonneg_right hinv_le (le_of_lt heps0powpos)
      have hne : eps0 ^ γ ≠ 0 := ne_of_gt heps0powpos
      have hone : (1 / (eps0 ^ γ)) * eps0 ^ γ = 1 := by
        field_simp [hne]
      rwa [hone] at hmul
    have sqrt_pos_of_pos : ∀ {x : ℝ}, 0 < x → 0 < Real.sqrt x := by
      intro x hx
      by_contra h
      have hle : Real.sqrt x ≤ 0 := le_of_not_gt h
      have hge : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      have heq : Real.sqrt x = 0 := le_antisymm hle hge
      have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
      rw [heq] at hsq
      norm_num at hsq
      linarith
    have hc_small : ∀ n : ℕ, 2 ≤ n → n < NtotCtrl →
      1 ≤ c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      intro n hn2 hnlt
      have hnmem : n ∈ Finset.Icc 2 (NtotCtrl - 1) := by
        rw [Finset.mem_Icc]
        exact ⟨hn2, by omega⟩
      have hterm := Finset.single_le_sum
        (s := Finset.Icc 2 (NtotCtrl - 1))
        (f := fun k : ℕ => (Real.sqrt (Real.log (k : ℝ) / (k : ℝ)))⁻¹)
        (by intro k _; exact inv_nonneg.mpr (Real.sqrt_nonneg _)) hnmem
      have hc_ge_sum : smallSumTot ≤ c := by
        dsimp [c]
        linarith [hC0nonneg, h2C0nonneg, hinvEpsNonneg, hinvBddNonneg]
      have hSpos : 0 < Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
        have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
          exact_mod_cast (by omega : 1 < n)
        have hnposR : (0 : ℝ) < (n : ℝ) := by
          exact_mod_cast (by omega : 0 < n)
        have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
        have hratio : 0 < Real.log (n : ℝ) / (n : ℝ) := div_pos hlogpos hnposR
        exact sqrt_pos_of_pos hratio
      have hle_inv : (Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))⁻¹ ≤ c :=
        le_trans hterm hc_ge_sum
      have hmul := mul_le_mul_of_nonneg_right hle_inv (le_of_lt hSpos)
      have hinv : (Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))⁻¹ *
          Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) = 1 := by
        exact inv_mul_cancel₀ (ne_of_gt hSpos)
      rwa [hinv] at hmul
    have hc_large_s : ∀ n : ℕ, 2 ≤ n →
      s0 / 4 < (4 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) / c1) ^ (1 / γ) →
      1 ≤ c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      intro n hn2 hbig
      let S : ℝ := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
      let x : ℝ := 4 * S / c1
      have hs04nonneg : 0 ≤ s0 / 4 := by linarith [hs0]
      have hSnonneg : 0 ≤ S := Real.sqrt_nonneg _
      have hxnonneg : 0 ≤ x := div_nonneg (mul_nonneg (by norm_num) hSnonneg) (le_of_lt hc1)
      have hpowlt : (s0 / 4) ^ γ < (x ^ (1 / γ)) ^ γ :=
        Real.rpow_lt_rpow hs04nonneg (by simpa [x, S] using hbig) hγ
      have heqpow : (x ^ (1 / γ)) ^ γ = x := by
        have h := Real.rpow_inv_rpow hxnonneg (ne_of_gt hγ)
        simpa [one_div] using h
      have hxgt : (s0 / 4) ^ γ < x := by
        rwa [heqpow] at hpowlt
      have hmul : c1 * (s0 / 4) ^ γ < 4 * S := by
        have h := mul_lt_mul_of_pos_left hxgt hc1
        dsimp [x] at h
        have hc1ne : c1 ≠ 0 := ne_of_gt hc1
        field_simp [hc1ne] at h
        nlinarith
      have hbddlt : bddTot < S := by
        dsimp [bddTot]
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      have hSpos : 0 < S := lt_trans hbddTotpos hbddlt
      have hinv_le : 1 / bddTot ≤ c := by
        dsimp [c]
        linarith [hC0nonneg, h2C0nonneg, hinvEpsNonneg, hsmallSumTot_nonneg]
      have hmul2 := mul_le_mul_of_nonneg_right hinv_le (le_of_lt hSpos)
      have hratio : 1 < (1 / bddTot) * S := by
        have h := mul_lt_mul_of_pos_left hbddlt (one_div_pos.mpr hbddTotpos)
        have hone : (1 / bddTot) * bddTot = 1 := by
          field_simp [ne_of_gt hbddTotpos]
        rwa [hone] at h
      exact le_of_lt (lt_of_lt_of_le hratio hmul2)
    refine ⟨c, hcpos, ?_⟩
    intro n hn phat hphat eps del heps hdel hest
    let S : ℝ := Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
    haveI hjoint : IsProbabilityMeasure (labelJoint π P_y) := by
      refine ⟨?_⟩
      have hprod : ∀ y : Fin K,
          ((P_y y).prod (Measure.dirac y)) Set.univ = 1 := by
        intro y
        haveI : IsProbabilityMeasure ((P_y y).prod (Measure.dirac y)) := inferInstance
        exact MeasureTheory.IsProbabilityMeasure.measure_univ
      have hsumENN : (∑ y : Fin K, ENNReal.ofReal (π y)) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := π)
          (by intro y _; exact le_of_lt (hπ_pos y))]
        simp [hπ_sum]
      rw [labelJoint, MeasureTheory.Measure.coe_finset_sum, Finset.sum_apply]
      simp [MeasureTheory.Measure.smul_apply, hprod, hsumENN]
    haveI hsample : IsProbabilityMeasure (labelSample n π P_y) := by
      rw [labelSample]
      infer_instance
    have hepspow_nonneg : 0 ≤ eps ^ γ := Real.rpow_nonneg heps γ
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hKone : (1 : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hK)
    have hSnonneg : 0 ≤ S := Real.sqrt_nonneg _
    let Good : Set (Fin n → X × Fin K) :=
      {ω | (labelJoint π P_y).real
          (symmDiff (hatLabelSet phat αTot ω)
            (oracleLabelSet π P_y p αTot))
          ≤ c * (eps ^ γ + (K : ℝ) * S)}
    have htarget : (1 - (K : ℝ) * del - 1 / (n : ℝ)) ≤
        (labelSample n π P_y).real Good := by
      by_cases hn1 : n = 1
      · subst n
        have hleft : 1 - (K : ℝ) * del - 1 / ((1 : ℕ) : ℝ) ≤ 0 := by
          norm_num
          have hKdel : 0 ≤ (K : ℝ) * del := mul_nonneg hK0 hdel
          linarith
        exact le_trans hleft (MeasureTheory.measureReal_nonneg)
      have hn2 : 2 ≤ n := by omega
      have finish_all : 1 ≤ c * (eps ^ γ + (K : ℝ) * S) →
          (1 - (K : ℝ) * del - 1 / (n : ℝ)) ≤
            (labelSample n π P_y).real Good := by
        intro hone
        have hGood_univ : Good = Set.univ := by
          ext ω
          simp only [Good, Set.mem_setOf_eq, Set.mem_univ, iff_true]
          have hle1 : (labelJoint π P_y).real
              (symmDiff (hatLabelSet phat αTot ω)
                (oracleLabelSet π P_y p αTot)) ≤ 1 :=
            MeasureTheory.measureReal_le_one
          exact le_trans hle1 hone
        rw [hGood_univ, MeasureTheory.probReal_univ]
        have hKdel : 0 ≤ (K : ℝ) * del := mul_nonneg hK0 hdel
        have hinv : 0 ≤ 1 / (n : ℝ) := by positivity
        linarith
      have hle_of_KS : 1 ≤ c * S → 1 ≤ c * (eps ^ γ + (K : ℝ) * S) := by
        intro hSle
        have hKS : S ≤ (K : ℝ) * S := by
          simpa using mul_le_mul_of_nonneg_right hKone hSnonneg
        have htargetS : S ≤ eps ^ γ + (K : ℝ) * S := by linarith
        have hmul := mul_le_mul_of_nonneg_left htargetS (le_of_lt hcpos)
        exact le_trans hSle hmul
      by_cases hsmalln : n < NtotCtrl
      · exact finish_all (hle_of_KS (hc_small n hn2 hsmalln))
      have hNle : NtotCtrl ≤ n := by omega
      by_cases hepsbig : eps0 ≤ eps
      · have hle_eps : eps0 ^ γ ≤ eps ^ γ :=
          Real.rpow_le_rpow (le_of_lt heps0pos) hepsbig (le_of_lt hγ)
        have hone : 1 ≤ c * (eps ^ γ + (K : ℝ) * S) := by
          have h1 : 1 ≤ c * eps ^ γ := by
            have hcEps0 := mul_le_mul_of_nonneg_right hc_ge_eps (le_of_lt heps0powpos)
            -- hc_ge_eps is 1 ≤ c * eps0^γ
            have h2 : c * eps0 ^ γ ≤ c * eps ^ γ :=
              mul_le_mul_of_nonneg_left hle_eps (le_of_lt hcpos)
            exact le_trans hc_ge_eps h2
          have hle2 : c * eps ^ γ ≤ c * (eps ^ γ + (K : ℝ) * S) := by
            have hKSnonneg : 0 ≤ (K : ℝ) * S := mul_nonneg hK0 hSnonneg
            have := mul_le_mul_of_nonneg_left (by linarith : eps ^ γ ≤ eps ^ γ + (K : ℝ) * S) (le_of_lt hcpos)
            simpa using this
          exact le_trans h1 hle2
        exact finish_all hone
      have hepslt : eps < eps0 := by linarith
      by_cases hbigs : s0 / 4 < (4 * S / c1) ^ (1 / γ)
      · exact finish_all (hle_of_KS (hc_large_s n hn2 hbigs))
      have hsle : (4 * S / c1) ^ (1 / γ) ≤ s0 / 4 := le_of_not_gt hbigs
      -- remaining regime
      let BadEmp : Set (Fin n → X × Fin K) :=
        {ω | 2 * S <
          sSup {d : ℝ |
            ∃ t : ℝ,
              |(1 / (n : ℝ)) *
                  (∑ i : Fin n,
                    if p (ω i).2 (ω i).1 ≤ t then (1 : ℝ) else 0) -
                labelCDF π P_y p t| = d}}
      let BadEstY : Fin K → Set (Fin n → X × Fin K) :=
        fun y => {ω | ∃ x : X, eps ≤ |phat ω y x - p y x|}
      let BadEst : Set (Fin n → X × Fin K) := ⋃ y : Fin K, BadEstY y
      have hBemp_bound : (labelSample n π P_y).real BadEmp ≤ 1 / (n : ℝ) := by
        simpa [BadEmp, S] using hNtotctrl n hNle
      have hBadEst_measure : (labelSample n π P_y).real BadEst ≤ (K : ℝ) * del := by
        have hfin : ∀ s : Finset (Fin K),
            (labelSample n π P_y).real (⋃ y ∈ s, BadEstY y) ≤
              ∑ y ∈ s, (labelSample n π P_y).real (BadEstY y) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
              have hle := MeasureTheory.measureReal_union_le
                (μ := labelSample n π P_y) (BadEstY a) (⋃ y ∈ s, BadEstY y)
              linarith
        have huniv := hfin Finset.univ
        have hsumle : (∑ y ∈ (Finset.univ : Finset (Fin K)),
              (labelSample n π P_y).real (BadEstY y)) ≤ (K : ℝ) * del := by
          have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K)))
            (fun y _ => hest y)
          simpa using this
        have hEq : BadEst = ⋃ y ∈ (Finset.univ : Finset (Fin K)), BadEstY y := by
          ext ω
          simp [BadEst]
        rw [hEq]
        exact le_trans huniv hsumle
      have hgood_on_compl : ∀ ω : Fin n → X × Fin K,
          ω ∉ BadEmp → ω ∉ BadEst → ω ∈ Good := by
        intro ω hnotBemp hnotBest
        have hest_all : ∀ (y : Fin K) (x : X), |phat ω y x - p y x| ≤ eps := by
          intro y x
          have hnot : ¬ eps ≤ |phat ω y x - p y x| := by
            intro hle
            apply hnotBest
            exact Set.mem_iUnion.mpr ⟨y, ⟨x, hle⟩⟩
          exact le_of_lt (not_le.mp hnot)
        let ηtot : ℝ := 2 * S
        have hηtot_nonneg : 0 ≤ ηtot := by
          dsimp [ηtot]
          linarith [hSnonneg]
        let D : Set ℝ := {d : ℝ |
          ∃ t : ℝ,
            |(1 / (n : ℝ)) *
                (∑ i : Fin n,
                  if p (ω i).2 (ω i).1 ≤ t then (1 : ℝ) else 0) -
              labelCDF π P_y p t| = d}
        have hsup_le : sSup D ≤ ηtot := by
          by_contra hnot
          have hgt : ηtot < sSup D := lt_of_not_ge hnot
          apply hnotBemp
          simpa [BadEmp, D, ηtot] using hgt
        have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
        have hbound1 : ∀ t : ℝ,
            |(1 / (n : ℝ)) *
                (∑ i : Fin n,
                  if p (ω i).2 (ω i).1 ≤ t then (1 : ℝ) else 0) -
              labelCDF π P_y p t| ≤ 1 := by
          intro t
          have hsum_nonneg : 0 ≤
              ∑ i : Fin n, if p (ω i).2 (ω i).1 ≤ t then (1 : ℝ) else 0 := by
            apply Finset.sum_nonneg
            intro i _
            split_ifs <;> norm_num
          have hsum_le_n :
              (∑ i : Fin n, if p (ω i).2 (ω i).1 ≤ t then (1 : ℝ) else 0) ≤
                (n : ℝ) := by
            have hle :
                (∑ i : Fin n, if p (ω i).2 (ω i).1 ≤ t then (1 : ℝ) else 0) ≤
                  ∑ _i : Fin n, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro i _
              split_ifs <;> norm_num
            simpa using hle
          have hinv_nonneg : 0 ≤ 1 / (n : ℝ) := by positivity
          have hemp_nonneg : 0 ≤
              (1 / (n : ℝ)) *
                (∑ i : Fin n,
                  if p (ω i).2 (ω i).1 ≤ t then (1 : ℝ) else 0) :=
            mul_nonneg hinv_nonneg hsum_nonneg
          have hemp_le_one :
              (1 / (n : ℝ)) *
                (∑ i : Fin n,
                  if p (ω i).2 (ω i).1 ≤ t then (1 : ℝ) else 0) ≤ 1 := by
            have hmul := mul_le_mul_of_nonneg_left hsum_le_n hinv_nonneg
            have hnn : (1 / (n : ℝ)) * (n : ℝ) = 1 := by
              field_simp [ne_of_gt hnR]
            rwa [hnn] at hmul
          have hFrange := hHcdf.2.1 t
          rw [abs_le]
          constructor <;> linarith
        have hDevBdd : BddAbove D := by
          refine ⟨1, ?_⟩
          rintro d ⟨t, rfl⟩
          exact hbound1 t
        have hsup_all : ∀ t : ℝ,
            |(1 / (n : ℝ)) *
                (∑ i : Fin n,
                  if p (ω i).2 (ω i).1 ≤ t then (1 : ℝ) else 0) -
              labelCDF π P_y p t| ≤ ηtot := by
          intro t
          have hmem : |(1 / (n : ℝ)) *
                (∑ i : Fin n,
                  if p (ω i).2 (ω i).1 ≤ t then (1 : ℝ) else 0) -
              labelCDF π P_y p t| ∈ D := ⟨t, rfl⟩
          exact le_trans (le_csSup hDevBdd hmem) hsup_le
        let zseq : Fin n → ℝ := fun i => p (ω i).2 (ω i).1
        let wseq : Fin n → ℝ := fun i => phat ω (ω i).2 (ω i).1
        have hclose_seq : ∀ i : Fin n, |wseq i - zseq i| ≤ eps := by
          intro i
          exact hest_all (ω i).2 (ω i).1
        have hWX : ∀ y : Fin K, Measurable (fun x : X => phat ω y x) := by
          intro y
          exact (hphat y).comp
            (Measurable.prodMk (f := fun _ : X => ω) measurable_const measurable_id)
        have pair_meas : ∀ f : Fin K → X → ℝ,
            (∀ y : Fin K, Measurable (f y)) →
            Measurable (fun q : X × Fin K => f q.2 q.1) := by
          intro f hf
          let g : Fin K → X × Fin K → ℝ :=
            fun y q => if q.2 = y then f y q.1 else 0
          have hterm : ∀ y ∈ (Finset.univ : Finset (Fin K)), Measurable (g y) := by
            intro y _
            dsimp [g]
            have hcond : MeasurableSet {q : X × Fin K | q.2 = y} := by
              have hpre : (fun q : X × Fin K => q.2) ⁻¹' ({y} : Set (Fin K)) =
                  {q : X × Fin K | q.2 = y} := rfl
              rw [← hpre]
              exact measurable_snd (by simp : MeasurableSet ({y} : Set (Fin K)))
            exact Measurable.ite hcond ((hf y).comp measurable_fst) measurable_const
          have hsum : Measurable (fun q : X × Fin K =>
              ∑ y : Fin K, g y q) :=
            Finset.measurable_sum Finset.univ hterm
          have hfun : (fun q : X × Fin K => f q.2 q.1) =
              (fun q : X × Fin K => ∑ y : Fin K, g y q) := by
            funext q
            dsimp [g]
            simp
          rw [hfun]
          exact hsum
        have hZ_meas : Measurable (fun q : X × Fin K => p q.2 q.1) :=
          pair_meas p hp_meas
        have hW_meas : Measurable (fun q : X × Fin K => phat ω q.2 q.1) :=
          pair_meas (fun y x => phat ω y x) hWX
        have hZ_dist : ∀ t : ℝ,
            (labelJoint π P_y).real {q : X × Fin K | p q.2 q.1 ≤ t} =
              labelCDF π P_y p t := by
          intro t
          let St : Set (X × Fin K) := {q | p q.2 q.1 ≤ t}
          have hStmeas : MeasurableSet St := hZ_meas measurableSet_Iic
          have hprod_y : ∀ y : Fin K,
              ((P_y y).prod (Measure.dirac y)) St =
                (P_y y) {x : X | p y x ≤ t} := by
            intro y
            rw [Measure.prod_apply hStmeas]
            have hdirac_eq : (fun x : X =>
                (Measure.dirac y) (Prod.mk x ⁻¹' St)) =
                ({x : X | p y x ≤ t} : Set X).indicator (fun _ => (1 : ENNReal)) := by
              funext x
              by_cases hx : p y x ≤ t
              · simp [Measure.dirac_apply, St, Set.indicator, hx]
              · simp [Measure.dirac_apply, St, Set.indicator, hx]
            have hAmeas : MeasurableSet ({x : X | p y x ≤ t} : Set X) :=
              (hp_meas y) (t := Set.Iic t) measurableSet_Iic
            rw [hdirac_eq]
            simpa using (lintegral_indicator_one (μ := P_y y) hAmeas)
          have hsum_apply : (labelJoint π P_y) St =
              ∑ y : Fin K,
                ENNReal.ofReal (π y) * (P_y y) {x : X | p y x ≤ t} := by
            rw [labelJoint, MeasureTheory.Measure.coe_finset_sum, Finset.sum_apply]
            apply Finset.sum_congr rfl
            intro y _
            rw [MeasureTheory.Measure.smul_apply, hprod_y y]
            simp [smul_eq_mul]
          have hfinite : ∀ y ∈ (Finset.univ : Finset (Fin K)),
              ENNReal.ofReal (π y) * (P_y y) {x : X | p y x ≤ t} ≠ ⊤ := by
            intro y _
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
          change ((labelJoint π P_y) St).toReal = labelCDF π P_y p t
          rw [hsum_apply, ENNReal.toReal_sum hfinite]
          apply Finset.sum_congr rfl
          intro y _
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt (hπ_pos y))]
          rfl
        have hsup_all_z : ∀ t : ℝ,
            |(1 / (n : ℝ)) *
                (∑ i : Fin n, if zseq i ≤ t then (1 : ℝ) else 0) -
              labelCDF π P_y p t| ≤ ηtot := by
          intro t
          simpa [zseq] using hsup_all t
        have hR : 2 * eps + (2 * ηtot / c1) ^ ((1 : ℝ) / γ) < s0 := by
          have hη_eq : ηtot = 2 * S := rfl
          rw [hη_eq]
          have hepslt' : eps < s0 / 8 := by simpa [eps0] using hepslt
          have h2eps : 2 * eps < s0 / 4 := by linarith
          have hsle' : (4 * S / c1) ^ (1 / γ) ≤ s0 / 4 := hsle
          have harg : 2 * (2 * S) / c1 = 4 * S / c1 := by ring
          rw [harg]
          linarith [h2eps, hsle', hs0]
        have htauhat : hatThresholdTotal phat αTot ω =
            sSup {t : ℝ | 1 - αTot ≤
              (1 / (n : ℝ)) *
                (∑ i : Fin n, if t ≤ wseq i then (1 : ℝ) else 0)} := by
          unfold hatThresholdTotal hatCovTotal
          rfl
        have hdet := det_quantile_symmdiff_lemma_590c19b7
          c1 c2 s0 γ hc1 hc2 hs0 hγ
          αTot hαTot.1 hαTot.2
          (fun t : ℝ => labelCDF π P_y p t)
          hHcdf.1
          hHcdf.2.1
          hHcdf.2.2.1
          hHcdf.2.2.2.1
          hHcdf.2.2.2.2
          tstar rfl
          hmargin_total
          n (by omega : 1 ≤ n)
          zseq wseq
          eps ηtot heps hηtot_nonneg
          hclose_seq
          hsup_all_z
          hR
          (hatThresholdTotal phat αTot ω)
          htauhat
          (labelJoint π P_y)
          (fun q : X × Fin K => p q.2 q.1)
          (fun q : X × Fin K => phat ω q.2 q.1)
          hZ_meas hW_meas
          hZ_dist
          (by intro q; exact hest_all q.2 q.1)
        have hdet' : (labelJoint π P_y).real
            (symmDiff (hatLabelSet phat αTot ω)
              (oracleLabelSet π P_y p αTot)) ≤
            C0 * (eps ^ γ + ηtot) := by
          simpa [C0, hatLabelSet, oracleLabelSet, tstar] using hdet
        have h1 := mul_le_mul_of_nonneg_right hc_ge_C0 hepspow_nonneg
        have hKS : c * S ≤ c * ((K : ℝ) * S) := by
          have hmulK : S ≤ (K : ℝ) * S := by
            simpa using mul_le_mul_of_nonneg_right hKone hSnonneg
          have := mul_le_mul_of_nonneg_left hmulK (le_of_lt hcpos)
          simpa [mul_assoc] using this
        have h2 := mul_le_mul_of_nonneg_right hc_ge_2C0 hSnonneg
        calc
          (labelJoint π P_y).real
              (symmDiff (hatLabelSet phat αTot ω)
                (oracleLabelSet π P_y p αTot))
              ≤ C0 * (eps ^ γ + ηtot) := hdet'
          _ = C0 * eps ^ γ + (2 * C0) * S := by
              dsimp [ηtot]
              ring
          _ ≤ c * eps ^ γ + c * S := add_le_add h1 h2
          _ ≤ c * eps ^ γ + c * ((K : ℝ) * S) := add_le_add le_rfl hKS
          _ = c * (eps ^ γ + (K : ℝ) * S) := by ring
      have hcomp_subset : Goodᶜ ⊆ BadEmp ∪ BadEst := by
        intro ω hnotGood
        by_contra hnotBad
        have hnotBemp : ω ∉ BadEmp := by
          intro h
          exact hnotBad (Or.inl h)
        have hnotBest : ω ∉ BadEst := by
          intro h
          exact hnotBad (Or.inr h)
        exact hnotGood (hgood_on_compl ω hnotBemp hnotBest)
      have hBadUnion : (labelSample n π P_y).real (BadEmp ∪ BadEst) ≤
          (K : ℝ) * del + 1 / (n : ℝ) := by
        have hle := MeasureTheory.measureReal_union_le
          (μ := labelSample n π P_y) BadEmp BadEst
        linarith
      have hGoodComp : (labelSample n π P_y).real Goodᶜ ≤
          (K : ℝ) * del + 1 / (n : ℝ) := by
        exact le_trans (MeasureTheory.measureReal_mono hcomp_subset) hBadUnion
      have hunion_le : (1 : ℝ) ≤
          (labelSample n π P_y).real Good + (labelSample n π P_y).real Goodᶜ := by
        have hle := MeasureTheory.measureReal_union_le
          (μ := labelSample n π P_y) Good Goodᶜ
        have hassoc : Good ∪ Goodᶜ = Set.univ := by
          ext z
          simp
        rw [hassoc, MeasureTheory.probReal_univ] at hle
        exact hle
      linarith
    exact htarget
  /- @proof-region region.root.11397416056d end -/

end Statlib.Imported

