import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base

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
theorem finite_taylor_block_mean_zero_3f2cadb3 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (X Y : Fin n → Ω → Fin d → ℝ)
    (hX : ∀ s : Fin n, Measurable (X s)) (hY : ∀ s : Fin n, Measurable (Y s))
    (hind : iIndepFun (fun (s : Fin n) (ω : Ω) => (X s ω, Y s ω)) μ)
    (π : Fin n → Fin n → Ω → Equiv.Perm (Fin n))
    (hπ_meas : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n)),
      MeasurableSet {ω : Ω | π r i ω = τ})
    (hπ_law : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n)),
      μ {ω : Ω | π r i ω = τ} =
        if τ r = i then (Nat.factorial (n - 1) : ℝ≥0∞)⁻¹ else 0)
    (hπ_indep : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n))
      (B : Set (Fin n → (Fin d → ℝ) × (Fin d → ℝ))), MeasurableSet B →
      μ ({ω : Ω | π r i ω = τ} ∩
          (fun (ω : Ω) (s : Fin n) => (X s ω, Y s ω)) ⁻¹' B) =
        μ {ω : Ω | π r i ω = τ} *
          μ ((fun (ω : Ω) (s : Fin n) => (X s ω, Y s ω)) ⁻¹' B))
    (m : ℕ)
    (hInt : ∀ (ν : Fin d → ℕ) (s : Fin n), (∑ k : Fin d, ν k) ≤ m →
      Integrable (fun ω => multiMono ν (X s ω)) μ ∧
        Integrable (fun ω => multiMono ν (Y s ω)) μ)
    (hmatch : ∀ (ν : Fin d → ℕ), 1 ≤ (∑ k : Fin d, ν k) → (∑ k : Fin d, ν k) ≤ m →
      (∃ c : ℝ, ∀ s : Fin n, (∫ ω, multiMono ν (X s ω) ∂μ) = c) ∧
        (∃ c : ℝ, ∀ s : Fin n, (∫ ω, multiMono ν (Y s ω) ∂μ) = c)),
    ∀ (ν : Fin d → ℕ), 1 ≤ (∑ k : Fin d, ν k) → (∑ k : Fin d, ν k) ≤ m →
      ∀ (r i j : Fin n) (g : (Fin d → ℝ) → ℝ), Measurable g →
        (∃ M : ℝ, ∀ x : Fin d → ℝ, |g x| ≤ M) →
        (∫ ω, g ((∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r), X (π r i ω t) ω)
                    + (∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t), Y (π r i ω t) ω)
                    - (if (π r i ω).symm j < r then X j ω else Y j ω)) *
              (multiMono ν (if (π r i ω).symm j < r then X j ω else Y j ω)
                - multiMono ν (if (π r i ω).symm j < r then X i ω else Y i ω)) ∂μ) = 0 := by
  /- @proof-region region.target-node.session.f804214665de2bfd begin -/
  intro Ω _ μ _ n d hn hd X Y hX hY hind π hπ_meas hπ_law hπ_indep m hInt hmatch
  intro ν hν1 hνm r i j g hg hgbd
  let P : Ω → (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) :=
    fun ω s => (X s ω, Y s ω)
  have hP_meas : Measurable P := by
    exact measurable_pi_iff.mpr fun s => (hX s).prod (hY s)
  have h_fiber : ∀ (τ : Equiv.Perm (Fin n))
      (F : (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) → ℝ),
      Measurable F → Integrable (fun ω => F (P ω)) μ →
      ∫ ω in {ω : Ω | π r i ω = τ}, F (P ω) ∂μ =
        (μ {ω : Ω | π r i ω = τ}).toReal * ∫ ω, F (P ω) ∂μ := by
    intro τ F hF _
    let A : Set Ω := {ω : Ω | π r i ω = τ}
    have hA : MeasurableSet A := hπ_meas r i τ
    have hmap : Measure.map P (μ.restrict A) = (μ A) • Measure.map P μ := by
      apply Measure.ext
      intro B hB
      rw [Measure.map_apply hP_meas hB, Measure.restrict_apply (hP_meas hB)]
      rw [Set.inter_comm, hπ_indep r i τ B hB]
      rw [Measure.smul_apply, Measure.map_apply hP_meas hB, smul_eq_mul]
    calc
      ∫ ω in A, F (P ω) ∂μ
          = ∫ ω, F (P ω) ∂(μ.restrict A) := rfl
      _ = ∫ y, F y ∂Measure.map P (μ.restrict A) := by
            exact (integral_map hP_meas.aemeasurable hF.aestronglyMeasurable).symm
      _ = ∫ y, F y ∂((μ A) • Measure.map P μ) := by rw [hmap]
      _ = (μ A).toReal • ∫ y, F y ∂Measure.map P μ :=
            integral_smul_measure F (μ A)
      _ = (μ A).toReal * ∫ ω, F (P ω) ∂μ := by
            rw [integral_map hP_meas.aemeasurable hF.aestronglyMeasurable]
            rfl
  let φ : Equiv.Perm (Fin n) → (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) → ℝ :=
    fun τ x =>
      g ((∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r ∧ t ≠ τ.symm j), (x (τ t)).1)
          + (∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t ∧ t ≠ τ.symm j), (x (τ t)).2))
        * (multiMono ν (if τ.symm j < r then (x j).1 else (x j).2)
            - multiMono ν (if τ.symm j < r then (x i).1 else (x i).2))
  have hmono_meas : ∀ α : Fin d → ℕ, Measurable (fun x : Fin d → ℝ => multiMono α x) := by
    intro α
    dsimp [multiMono]
    exact Finset.measurable_prod Finset.univ
      (fun j _ => (measurable_pi_apply j).pow_const (α j))
  have hφ_meas : ∀ τ : Equiv.Perm (Fin n), Measurable (φ τ) := by
    intro τ
    dsimp [φ]
    have hsumX : Measurable (fun x : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r ∧ t ≠ τ.symm j),
          (x (τ t)).1) := by
      exact Finset.measurable_sum _ (fun t _ =>
        measurable_fst.comp (measurable_pi_apply (τ t)))
    have hsumY : Measurable (fun x : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
        ∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t ∧ t ≠ τ.symm j),
          (x (τ t)).2) := by
      exact Finset.measurable_sum _ (fun t _ =>
        measurable_snd.comp (measurable_pi_apply (τ t)))
    have hW : Measurable (fun x : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
        (∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r ∧ t ≠ τ.symm j),
            (x (τ t)).1)
          + (∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t ∧ t ≠ τ.symm j),
            (x (τ t)).2)) := hsumX.add hsumY
    have hVarg : Measurable (fun x : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
        if τ.symm j < r then (x j).1 else (x j).2) := by
      by_cases hlt : τ.symm j < r
      · simp only [hlt, if_true]
        exact measurable_fst.comp (measurable_pi_apply j)
      · simp only [hlt, if_false]
        exact measurable_snd.comp (measurable_pi_apply j)
    have hUarg : Measurable (fun x : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
        if τ.symm j < r then (x i).1 else (x i).2) := by
      by_cases hlt : τ.symm j < r
      · simp only [hlt, if_true]
        exact measurable_fst.comp (measurable_pi_apply i)
      · simp only [hlt, if_false]
        exact measurable_snd.comp (measurable_pi_apply i)
    have hVmono : Measurable (fun x : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
        multiMono ν (if τ.symm j < r then (x j).1 else (x j).2)) :=
      (hmono_meas ν).comp hVarg
    have hUmono : Measurable (fun x : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
        multiMono ν (if τ.symm j < r then (x i).1 else (x i).2)) :=
      (hmono_meas ν).comp hUarg
    exact (hg.comp hW).mul (hVmono.sub hUmono)
  have hφ_int : ∀ τ : Equiv.Perm (Fin n), Integrable (fun ω => φ τ (P ω)) μ := by
    intro τ
    obtain ⟨M, hM⟩ := hgbd
    let b : Ω → ℝ := fun ω =>
      g ((∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r ∧ t ≠ τ.symm j), (X (τ t) ω))
          + (∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t ∧ t ≠ τ.symm j), (Y (τ t) ω)))
    let c : Ω → ℝ := fun ω =>
      multiMono ν (if τ.symm j < r then X j ω else Y j ω)
        - multiMono ν (if τ.symm j < r then X i ω else Y i ω)
    have hb_meas : Measurable b := by
      dsimp [b]
      fun_prop
    have hb_bdd : ∀ᵐ ω ∂μ, ‖b ω‖ ≤ M := by
      refine Filter.Eventually.of_forall ?_
      intro ω
      simpa [b, Real.norm_eq_abs] using hM ((∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r ∧ t ≠ τ.symm j), (X (τ t) ω))
          + (∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t ∧ t ≠ τ.symm j), (Y (τ t) ω)))
    have hc_int : Integrable c μ := by
      dsimp [c]
      by_cases hlt : τ.symm j < r
      · simp only [hlt, if_true]
        exact (hInt ν j hνm).1.sub (hInt ν i hνm).1
      · simp only [hlt, if_false]
        exact (hInt ν j hνm).2.sub (hInt ν i hνm).2
    have h := hc_int.bdd_mul hb_meas.aestronglyMeasurable hb_bdd
    simpa [φ, P, b, c, mul_comm] using h
  by_cases hij : i = j
  · subst j
    simp
  ·
    have hInner : ∀ τ : Equiv.Perm (Fin n), τ r = i →
        ∫ ω, φ τ (P ω) ∂μ = 0 := by
      intro τ hτ
      let T : Finset (Fin n) := {i, j}
      let S : Finset (Fin n) := Finset.univ \ T
      let Pout : Ω → (s : ↥S) → (Fin d → ℝ) × (Fin d → ℝ) :=
        fun ω s => P ω s.1
      let Pin : Ω → (t : ↥T) → (Fin d → ℝ) × (Fin d → ℝ) :=
        fun ω t => P ω t.1
      have hPout_meas : Measurable Pout := by
        exact measurable_pi_iff.mpr fun s =>
          (measurable_pi_apply s.1).comp hP_meas
      have hPin_meas : Measurable Pin := by
        exact measurable_pi_iff.mpr fun t =>
          (measurable_pi_apply t.1).comp hP_meas
      have hPcomp_meas : ∀ s : Fin n, Measurable (fun ω : Ω => P ω s) :=
        fun s => (measurable_pi_apply s).comp hP_meas
      have hdisj : Disjoint S T := by
        simpa [S] using (Finset.sdiff_disjoint (s := T) (t := Finset.univ))
      have hgroup : Pout ⟂ᵢ[μ] Pin := by
        have h := iIndepFun.indepFun_finset (μ := μ) (f := fun (s : Fin n) (ω : Ω) => P ω s)
          S T hdisj hind hPcomp_meas
        simpa [Pout, Pin] using h
      let iT : ↥T := ⟨i, by simp [T]⟩
      let jT : ↥T := ⟨j, by simp [T]⟩
      let fill : ((s : ↥S) → (Fin d → ℝ) × (Fin d → ℝ)) →
          Fin n → (Fin d → ℝ) × (Fin d → ℝ) :=
        fun y s => if hs : s ∈ S then y ⟨s, hs⟩ else 0
      let G : ((s : ↥S) → (Fin d → ℝ) × (Fin d → ℝ)) → ℝ := fun y =>
        g ((∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r ∧ t ≠ τ.symm j),
              (fill y (τ t)).1)
            + (∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t ∧ t ≠ τ.symm j),
              (fill y (τ t)).2))
      let H : ((t : ↥T) → (Fin d → ℝ) × (Fin d → ℝ)) → ℝ := fun z =>
        multiMono ν (if τ.symm j < r then (z jT).1 else (z jT).2)
          - multiMono ν (if τ.symm j < r then (z iT).1 else (z iT).2)
      have hfill_meas : Measurable fill := by
        apply measurable_pi_iff.mpr
        intro s
        dsimp [fill]
        split_ifs with hs
        · exact measurable_pi_apply (⟨s, hs⟩ : ↥S)
        · exact measurable_const
      have hG_meas : Measurable G := by
        dsimp [G]
        have hsumX : Measurable (fun y : (s : ↥S) → (Fin d → ℝ) × (Fin d → ℝ) =>
            ∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r ∧ t ≠ τ.symm j),
              (fill y (τ t)).1) := by
          exact Finset.measurable_sum _ (fun t _ =>
            measurable_fst.comp ((measurable_pi_apply (τ t)).comp hfill_meas))
        have hsumY : Measurable (fun y : (s : ↥S) → (Fin d → ℝ) × (Fin d → ℝ) =>
            ∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t ∧ t ≠ τ.symm j),
              (fill y (τ t)).2) := by
          exact Finset.measurable_sum _ (fun t _ =>
            measurable_snd.comp ((measurable_pi_apply (τ t)).comp hfill_meas))
        exact hg.comp (hsumX.add hsumY)
      have hH_meas : Measurable H := by
        dsimp [H]
        have hargj : Measurable (fun z : (t : ↥T) → (Fin d → ℝ) × (Fin d → ℝ) =>
            if τ.symm j < r then (z jT).1 else (z jT).2) := by
          by_cases hlt : τ.symm j < r
          · simp only [hlt, if_true]
            exact measurable_fst.comp (measurable_pi_apply jT)
          · simp only [hlt, if_false]
            exact measurable_snd.comp (measurable_pi_apply jT)
        have hargi : Measurable (fun z : (t : ↥T) → (Fin d → ℝ) × (Fin d → ℝ) =>
            if τ.symm j < r then (z iT).1 else (z iT).2) := by
          by_cases hlt : τ.symm j < r
          · simp only [hlt, if_true]
            exact measurable_fst.comp (measurable_pi_apply iT)
          · simp only [hlt, if_false]
            exact measurable_snd.comp (measurable_pi_apply iT)
        exact ((hmono_meas ν).comp hargj).sub ((hmono_meas ν).comp hargi)
      have htr : τ.symm j ≠ r := by
        intro h
        apply hij
        calc
          i = τ r := hτ.symm
          _ = τ (τ.symm j) := by rw [h]
          _ = j := τ.apply_symm_apply j
      have hmemS : ∀ t : Fin n, t ≠ r → t ≠ τ.symm j → τ t ∈ S := by
        intro t htr' htj
        have hnei : τ t ≠ i := by
          intro he
          apply htr'
          apply τ.injective
          rw [he, hτ]
        have hnej : τ t ≠ j := by
          intro he
          apply htj
          simpa using congrArg τ.symm he
        simp [S, T, hnei, hnej]
      have hfill_eval : ∀ (ω : Ω) (s : Fin n), s ∈ S →
          fill (Pout ω) s = P ω s := by
        intro ω s hs
        simp [fill, Pout, hs]
      have hG_eval : ∀ ω : Ω, G (Pout ω) =
          g ((∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r ∧ t ≠ τ.symm j),
                (P ω (τ t)).1)
              + (∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t ∧ t ≠ τ.symm j),
                (P ω (τ t)).2)) := by
        intro ω
        dsimp [G]
        congr 1
        have hsX : (∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r ∧ t ≠ τ.symm j),
              (fill (Pout ω) (τ t)).1) =
            (∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r ∧ t ≠ τ.symm j),
              (P ω (τ t)).1) := by
          refine Finset.sum_congr rfl ?_
          intro t ht
          obtain ⟨htlt, htne⟩ := (Finset.mem_filter.mp ht).2
          have hm := hmemS t (ne_of_lt htlt) htne
          rw [hfill_eval ω (τ t) hm]
        have hsY : (∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t ∧ t ≠ τ.symm j),
              (fill (Pout ω) (τ t)).2) =
            (∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t ∧ t ≠ τ.symm j),
              (P ω (τ t)).2) := by
          refine Finset.sum_congr rfl ?_
          intro t ht
          obtain ⟨htgt, htne⟩ := (Finset.mem_filter.mp ht).2
          have hm := hmemS t (ne_of_gt htgt) htne
          rw [hfill_eval ω (τ t) hm]
        rw [hsX, hsY]
      have hH_eval : ∀ ω : Ω, H (Pin ω) =
          multiMono ν (if τ.symm j < r then X j ω else Y j ω)
            - multiMono ν (if τ.symm j < r then X i ω else Y i ω) := by
        intro ω
        simp [H, Pin, jT, iT, P]
      have hH_zero : ∫ ω, H (Pin ω) ∂μ = 0 := by
        have hHf : (fun ω : Ω => H (Pin ω)) =
            fun ω => multiMono ν (if τ.symm j < r then X j ω else Y j ω)
              - multiMono ν (if τ.symm j < r then X i ω else Y i ω) := by
          funext ω
          exact hH_eval ω
        rw [hHf]
        obtain ⟨hXeq, hYeq⟩ := hmatch ν hν1 hνm
        obtain ⟨cx, hcx⟩ := hXeq
        obtain ⟨cy, hcy⟩ := hYeq
        by_cases hlt : τ.symm j < r
        · simp only [hlt, if_true]
          rw [integral_sub (hInt ν j hνm).1 (hInt ν i hνm).1,
            hcx j, hcx i, sub_self]
        · simp only [hlt, if_false]
          rw [integral_sub (hInt ν j hνm).2 (hInt ν i hνm).2,
            hcy j, hcy i, sub_self]
      have hφ_eval : ∀ ω : Ω, φ τ (P ω) = G (Pout ω) * H (Pin ω) := by
        intro ω
        rw [hG_eval ω, hH_eval ω]
      have hprod := hgroup.integral_comp_mul_comp
        hPout_meas.aemeasurable hPin_meas.aemeasurable
        hG_meas.aestronglyMeasurable hH_meas.aestronglyMeasurable
      have hprod' : ∫ ω, G (Pout ω) * H (Pin ω) ∂μ =
          (∫ ω, G (Pout ω) ∂μ) * ∫ ω, H (Pin ω) ∂μ := by
        simpa [Pi.mul_apply] using hprod
      have hfun : (fun ω : Ω => φ τ (P ω)) =
          fun ω => G (Pout ω) * H (Pin ω) := by
        funext ω
        exact hφ_eval ω
      rw [hfun, hprod', hH_zero, mul_zero]
    have harg_erase : ∀ (τ : Equiv.Perm (Fin n)), τ.symm j ≠ r → ∀ ω : Ω,
        ((∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r), X (τ t) ω)
          + (∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t), Y (τ t) ω)
          - (if τ.symm j < r then X j ω else Y j ω)) =
        ((∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r ∧ t ≠ τ.symm j), (P ω (τ t)).1)
          + (∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t ∧ t ≠ τ.symm j), (P ω (τ t)).2)) := by
      intro τ htr ω
      dsimp [P]
      set t0 : Fin n := τ.symm j
      have htr0 : t0 ≠ r := by simpa [t0] using htr
      have ht0val : τ t0 = j := by simp [t0]
      by_cases hlt : t0 < r
      · have hX' : Finset.univ.filter (fun t : Fin n => t < r ∧ t ≠ t0) =
            (Finset.univ.filter (fun t : Fin n => t < r)).erase t0 := by
          ext t
          simp [and_comm]
        have hY' : Finset.univ.filter (fun t : Fin n => r < t ∧ t ≠ t0) =
            Finset.univ.filter (fun t : Fin n => r < t) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact And.left
          · intro ht
            refine ⟨ht, ?_⟩
            intro heq
            subst heq
            exact (not_lt_of_gt hlt) ht
        have ht0mem : t0 ∈ Finset.univ.filter (fun t : Fin n => t < r) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ t0, hlt⟩
        have hXsum : (∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r), X (τ t) ω) =
            X (τ t0) ω +
              ∑ t ∈ (Finset.univ.filter (fun t : Fin n => t < r)).erase t0, X (τ t) ω := by
          exact (Finset.add_sum_erase
            (Finset.univ.filter (fun t : Fin n => t < r))
            (fun t => X (τ t) ω) ht0mem).symm
        have hXt0 : X (τ t0) ω = X j ω := by rw [ht0val]
        rw [if_pos hlt, hXsum, hX', hY', hXt0]
        ring
      · have hgt : r < t0 := (lt_or_gt_of_ne htr0).resolve_left hlt
        have hX' : Finset.univ.filter (fun t : Fin n => t < r ∧ t ≠ t0) =
            Finset.univ.filter (fun t : Fin n => t < r) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact And.left
          · intro ht
            refine ⟨ht, ?_⟩
            intro heq
            subst heq
            exact (not_lt_of_gt hgt) ht
        have hY' : Finset.univ.filter (fun t : Fin n => r < t ∧ t ≠ t0) =
            (Finset.univ.filter (fun t : Fin n => r < t)).erase t0 := by
          ext t
          simp [and_comm]
        have ht0mem : t0 ∈ Finset.univ.filter (fun t : Fin n => r < t) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ t0, hgt⟩
        have hYsum : (∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t), Y (τ t) ω) =
            Y (τ t0) ω +
              ∑ t ∈ (Finset.univ.filter (fun t : Fin n => r < t)).erase t0, Y (τ t) ω := by
          exact (Finset.add_sum_erase
            (Finset.univ.filter (fun t : Fin n => r < t))
            (fun t => Y (τ t) ω) ht0mem).symm
        have hYt0 : Y (τ t0) ω = Y j ω := by rw [ht0val]
        rw [if_neg hlt, hYsum, hX', hY', hYt0]
        ring
    let Horig : Ω → ℝ := fun ω =>
      g ((∑ t ∈ Finset.univ.filter (fun t : Fin n => t < r), X (π r i ω t) ω)
          + (∑ t ∈ Finset.univ.filter (fun t : Fin n => r < t), Y (π r i ω t) ω)
          - (if (π r i ω).symm j < r then X j ω else Y j ω))
        * (multiMono ν (if (π r i ω).symm j < r then X j ω else Y j ω)
            - multiMono ν (if (π r i ω).symm j < r then X i ω else Y i ω))
    change ∫ ω, Horig ω ∂μ = 0
    have hgood_ae : ∀ᵐ ω ∂μ, (π r i ω) r = i := by
      have hall : ∀ᵐ ω ∂μ, ∀ τ : Equiv.Perm (Fin n),
          π r i ω = τ → τ r = i := by
        rw [Filter.eventually_all]
        intro τ
        by_cases hτ : τ r = i
        · exact Filter.Eventually.of_forall fun _ _ => hτ
        · have hzero : μ {ω : Ω | π r i ω = τ} = 0 := by
            rw [hπ_law r i τ]
            simp [hτ]
          have hnot : ∀ᵐ ω ∂μ, π r i ω ≠ τ := by
            rw [MeasureTheory.ae_iff]
            simpa using hzero
          exact hnot.mono fun ω hω heq => (hω heq).elim
      filter_upwards [hall] with ω hω
      exact hω (π r i ω) rfl
    let Gset : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => τ r = i)
    let R : Ω → ℝ := fun ω =>
      ∑ τ ∈ Gset,
        ({ω : Ω | π r i ω = τ}.indicator (fun ω => φ τ (P ω))) ω
    have hR_int : Integrable R μ := by
      dsimp [R]
      apply integrable_finset_sum
      intro τ _
      exact (hφ_int τ).indicator (hπ_meas r i τ)
    have hR : Horig =ᶠ[ae μ] R := by
      refine hgood_ae.mono ?_
      intro ω hgood
      have hτ0mem : π r i ω ∈ Gset := by
        simp [Gset, hgood]
      have hsumR : R ω = φ (π r i ω) (P ω) := by
        dsimp [R]
        symm
        trans (({ω' : Ω | π r i ω = π r i ω}.indicator
          (fun ω' => φ (π r i ω) (P ω'))) ω)
        · simp [Set.indicator]
        · refine (Finset.sum_eq_single (s := Gset)
            (f := fun τ : Equiv.Perm (Fin n) =>
              ({ω' : Ω | π r i ω = τ}.indicator (fun ω' => φ τ (P ω'))) ω)
            (a := π r i ω) ?_ ?_).symm
          · intro τ _ hne
            have hnot : ω ∉ ({ω' : Ω | π r i ω = τ}) := by
              intro hmem
              exact hne hmem.symm
            simp [Set.indicator_of_notMem hnot]
          · intro hnot
            exact (hnot hτ0mem).elim
      have htr : (π r i ω).symm j ≠ r := by
        intro h
        apply hij
        calc
          i = (π r i ω) r := hgood.symm
          _ = (π r i ω) ((π r i ω).symm j) := by rw [h]
          _ = j := Equiv.apply_symm_apply (π r i ω) j
      have harg := harg_erase (π r i ω) htr ω
      have hφeq : Horig ω = φ (π r i ω) (P ω) := by
        dsimp [Horig, φ]
        rw [harg]
      exact hφeq.trans hsumR.symm
    have hInt_eq : ∫ ω, Horig ω ∂μ = ∫ ω, R ω ∂μ :=
      integral_congr_ae hR
    have hR_integral : ∫ ω, R ω ∂μ = 0 := by
      dsimp [R]
      have hterm : ∀ τ ∈ Gset,
          Integrable (fun ω => ({ω : Ω | π r i ω = τ}.indicator
            (fun ω => φ τ (P ω))) ω) μ := by
        intro τ _
        exact (hφ_int τ).indicator (hπ_meas r i τ)
      rw [integral_finset_sum _ hterm]
      apply Finset.sum_eq_zero
      intro τ hτmem
      rw [integral_indicator (hπ_meas r i τ)]
      have hτgood : τ r = i := (Finset.mem_filter.mp hτmem).2
      rw [h_fiber τ (φ τ) (hφ_meas τ) (hφ_int τ), hInner τ hτgood, mul_zero]
    rw [hInt_eq, hR_integral]
  /- @proof-region region.target-node.session.f804214665de2bfd end -/

end Statlib.Imported

