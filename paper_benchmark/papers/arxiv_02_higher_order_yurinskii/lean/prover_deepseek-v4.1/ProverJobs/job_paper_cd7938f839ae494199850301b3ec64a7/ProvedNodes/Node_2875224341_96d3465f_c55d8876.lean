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
theorem permutation_averaging_identity_96d3465f : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (X Y : Fin n → Ω → Fin d → ℝ) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) μ)
    (f : (Fin d → ℝ) → ℝ) (hf : Measurable f)
    (hf_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C)
    (π : Fin n → Fin n → Ω → Fin n → Fin n)
    (hπ_meas : ∀ r i, Measurable (π r i))
    (hπ_bij : ∀ r i ω, Function.Bijective (π r i ω))
    (hπ_fix : ∀ r i ω, (π r i ω) r = i)
    (hπ_unif : ∀ r i (σ : Fin n → Fin n), Function.Bijective σ → σ r = i →
      μ.real {ω | π r i ω = σ} = 1 / (Nat.factorial (n - 1) : ℝ))
    (hπ_indep : ∀ r i, IndepFun (π r i) (fun ω (s : Fin n) => (X s ω, Y s ω)) μ),
    (let W : Fin n → Fin n → Ω → Fin d → ℝ := fun r i ω =>
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), X (π r i ω s) ω) +
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), Y (π r i ω s) ω)
     (∫ ω, (f (sumVec X ω) - f (sumVec Y ω)) ∂μ =
        (1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
          ∫ ω, (f (W r i ω + X i ω) - f (W r i ω + Y i ω)) ∂μ ∧
      ∀ r i : Fin n, IndepFun (W r i) (fun ω => (X i ω, Y i ω)) μ)) := by
  /- @proof-region region.target-node.session.4baa02346ca28080 begin -/
  intro Ω _ μ _ n d hn hd X Y hX hY hind f hf hf_bdd π hπ_meas hπ_bij hπ_fix hπ_unif hπ_indep
  dsimp only
  constructor
  · classical
    let W : Fin n → Fin n → Ω → Fin d → ℝ := fun r i ω =>
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), X (π r i ω s) ω) +
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), Y (π r i ω s) ω)
    change (∫ ω, (f (sumVec X ω) - f (sumVec Y ω)) ∂μ =
      (1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n,
        ∫ ω, (f (W r i ω + X i ω) - f (W r i ω + Y i ω)) ∂μ)
    rcases hf_bdd with ⟨C, hC, hfC⟩
    let Zall : Ω → Fin n → (Fin d → ℝ) × (Fin d → ℝ) :=
      fun ω s => (X s ω, Y s ω)
    have hZall_meas : Measurable Zall := by
      rw [measurable_pi_iff]
      intro s
      exact (hX s).prod (hY s)
    let Wσ : Equiv.Perm (Fin n) → Fin n → Ω → Fin d → ℝ := fun σ r ω =>
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), X (σ s) ω) +
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), Y (σ s) ω)
    let G : Equiv.Perm (Fin n) → Fin n → Ω → ℝ := fun σ r ω =>
      f (Wσ σ r ω + X (σ r) ω) - f (Wσ σ r ω + Y (σ r) ω)
    let H : Equiv.Perm (Fin n) → Fin n →
        (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) → ℝ := fun σ r z =>
      f (((∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), (z (σ s)).1) +
          (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), (z (σ s)).2)) +
          (z (σ r)).1) -
      f (((∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), (z (σ s)).1) +
          (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), (z (σ s)).2)) +
          (z (σ r)).2)
    have hH_meas : ∀ σ r, Measurable (H σ r) := by
      intro σ r
      have hWz : Measurable (fun z : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
          (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), (z (σ s)).1) +
          (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), (z (σ s)).2)) := by
        apply Measurable.add
        · exact Finset.measurable_sum _ (fun s _ =>
            measurable_fst.comp (measurable_pi_apply (σ s)))
        · exact Finset.measurable_sum _ (fun s _ =>
            measurable_snd.comp (measurable_pi_apply (σ s)))
      have hXz : Measurable (fun z : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
          (z (σ r)).1) :=
        measurable_fst.comp (measurable_pi_apply (σ r))
      have hYz : Measurable (fun z : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
          (z (σ r)).2) :=
        measurable_snd.comp (measurable_pi_apply (σ r))
      simpa [H] using (hf.comp (hWz.add hXz)).sub (hf.comp (hWz.add hYz))
    have hG_eq : ∀ σ r ω, G σ r ω = H σ r (Zall ω) := by
      intro σ r ω
      simp [G, H, Wσ, Zall]
    have hG_meas : ∀ σ r, Measurable (G σ r) := by
      intro σ r
      have hcomp : Measurable ((H σ r) ∘ Zall) := (hH_meas σ r).comp hZall_meas
      simpa [Function.comp_def, hG_eq] using hcomp
    have hbddG : ∀ σ r ω, |G σ r ω| ≤ 2 * C := by
      intro σ r ω
      have h1 := hfC (Wσ σ r ω + X (σ r) ω)
      have h2 := hfC (Wσ σ r ω + Y (σ r) ω)
      calc
        |G σ r ω| = |f (Wσ σ r ω + X (σ r) ω) - f (Wσ σ r ω + Y (σ r) ω)| := rfl
        _ ≤ |f (Wσ σ r ω + X (σ r) ω)| + |f (Wσ σ r ω + Y (σ r) ω)| := abs_sub _ _
        _ ≤ 2 * C := by linarith
    have hIntG : ∀ σ r, Integrable (G σ r) μ := by
      intro σ r
      refine Integrable.of_bound (hG_meas σ r).aestronglyMeasurable (2 * C) ?_
      exact Filter.Eventually.of_forall (fun ω => by
        simpa [Real.norm_eq_abs] using hbddG σ r ω)
    have htele : ∀ (σ : Equiv.Perm (Fin n)) (ω : Ω),
        f (sumVec X ω) - f (sumVec Y ω) = ∑ r : Fin n, G σ r ω := by
      intro σ ω
      let U : ℕ → (Fin d → ℝ) := fun k =>
        ∑ s : Fin n, if s.val < k then X (σ s) ω else Y (σ s) ω
      have hU0 : U 0 = sumVec Y ω := by
        simpa [U, sumVec] using Equiv.sum_comp σ (fun t => Y t ω)
      have hUn : U n = sumVec X ω := by
        have h : (∑ s : Fin n, (if s.val < n then X (σ s) ω else Y (σ s) ω)) =
            ∑ s : Fin n, X (σ s) ω := by
          apply Finset.sum_congr rfl
          intro s _
          simp [s.isLt]
        calc
          U n = ∑ s : Fin n, X (σ s) ω := by simpa [U] using h
          _ = sumVec X ω := by
            simpa [sumVec] using Equiv.sum_comp σ (fun t => X t ω)
      have hstep : ∀ r : Fin n,
          f (U (r.val + 1)) - f (U r.val) = G σ r ω := by
        intro r
        have hf_lt_succ : Finset.univ.filter (fun s : Fin n => s.val < r.val + 1) =
            insert r (Finset.univ.filter (fun s : Fin n => s.val < r.val)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hs
            by_cases hsr : s = r
            · exact Or.inl hsr
            · right
              have hne : s.val ≠ r.val := fun hv => hsr (Fin.ext hv)
              omega
          · rintro (rfl | hs)
            · omega
            · omega
        have hf_not_succ :
            Finset.univ.filter (fun s : Fin n => ¬ s.val < r.val + 1) =
              Finset.univ.filter (fun s : Fin n => r < s) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change (¬ s.val < r.val + 1) ↔ r.val < s.val
          omega
        have hf_not_r :
            Finset.univ.filter (fun s : Fin n => ¬ s.val < r.val) =
              insert r (Finset.univ.filter (fun s : Fin n => r < s)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          change (¬ s.val < r.val) ↔ (s = r ∨ r.val < s.val)
          constructor
          · intro hs
            by_cases hsr : s = r
            · exact Or.inl hsr
            · right
              have hne : s.val ≠ r.val := fun hv => hsr (Fin.ext hv)
              omega
          · rintro (rfl | hs)
            · omega
            · omega
        have hUplus_expand : U (r.val + 1) =
            (∑ s ∈ Finset.univ.filter (fun s : Fin n => s.val < r.val + 1),
                X (σ s) ω) +
            (∑ s ∈ Finset.univ.filter (fun s : Fin n => ¬ s.val < r.val + 1),
                Y (σ s) ω) := by
          simpa [U] using (Finset.sum_ite (s := Finset.univ)
            (p := fun s : Fin n => s.val < r.val + 1)
            (fun s => X (σ s) ω) (fun s => Y (σ s) ω))
        have hUr_expand : U r.val =
            (∑ s ∈ Finset.univ.filter (fun s : Fin n => s.val < r.val),
                X (σ s) ω) +
            (∑ s ∈ Finset.univ.filter (fun s : Fin n => ¬ s.val < r.val),
                Y (σ s) ω) := by
          simpa [U] using (Finset.sum_ite (s := Finset.univ)
            (p := fun s : Fin n => s.val < r.val)
            (fun s => X (σ s) ω) (fun s => Y (σ s) ω))
        have hUplus : U (r.val + 1) = Wσ σ r ω + X (σ r) ω := by
          rw [hUplus_expand, hf_lt_succ, hf_not_succ,
            Finset.sum_insert (by simp)]
          simp [Wσ]
          abel
        have hUr : U r.val = Wσ σ r ω + Y (σ r) ω := by
          rw [hUr_expand, hf_not_r, Finset.sum_insert (by simp)]
          simp [Wσ]
          abel
        rw [hUplus, hUr]
      calc
        f (sumVec X ω) - f (sumVec Y ω)
          = f (U n) - f (U 0) := by rw [hUn, hU0]
        _ = ∑ i ∈ Finset.range n, (f (U (i + 1)) - f (U i)) :=
          (Finset.sum_range_sub (fun k => f (U k)) n).symm
        _ = ∑ r : Fin n, G σ r ω := by
          rw [← Fin.sum_univ_eq_sum_range
            (fun i => f (U (i + 1)) - f (U i)) n]
          apply Finset.sum_congr rfl
          intro r _
          exact hstep r
    have hsumX_meas : Measurable (sumVec X) := by
      simpa [sumVec] using (Finset.measurable_sum (s := Finset.univ)
        (fun i _ => hX i))
    have hsumY_meas : Measurable (sumVec Y) := by
      simpa [sumVec] using (Finset.measurable_sum (s := Finset.univ)
        (fun i _ => hY i))
    have hbase_meas : Measurable (fun ω => f (sumVec X ω) - f (sumVec Y ω)) :=
      (hf.comp hsumX_meas).sub (hf.comp hsumY_meas)
    have hbdd_base : ∀ ω, |f (sumVec X ω) - f (sumVec Y ω)| ≤ 2 * C := by
      intro ω
      have h1 := hfC (sumVec X ω)
      have h2 := hfC (sumVec Y ω)
      calc
        |f (sumVec X ω) - f (sumVec Y ω)| ≤
            |f (sumVec X ω)| + |f (sumVec Y ω)| := abs_sub _ _
        _ ≤ 2 * C := by linarith
    have hIntBase : Integrable (fun ω => f (sumVec X ω) - f (sumVec Y ω)) μ := by
      refine Integrable.of_bound hbase_meas.aestronglyMeasurable (2 * C) ?_
      exact Filter.Eventually.of_forall (fun ω => by
        simpa [Real.norm_eq_abs] using hbdd_base ω)
    have hint_tele : ∀ σ : Equiv.Perm (Fin n),
        ∫ ω, (f (sumVec X ω) - f (sumVec Y ω)) ∂μ =
          ∑ r : Fin n, ∫ ω, G σ r ω ∂μ := by
      intro σ
      have hfun : (fun ω => f (sumVec X ω) - f (sumVec Y ω)) =
          fun ω => ∑ r : Fin n, G σ r ω := by
        funext ω
        exact htele σ ω
      rw [hfun]
      exact integral_finset_sum Finset.univ (fun r _ => hIntG σ r)
    have hcard_perm : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
      simpa using (Fintype.card_perm (α := Fin n))
    have hsum_perms :
        (∑ σ : Equiv.Perm (Fin n), ∑ r : Fin n, ∫ ω, G σ r ω ∂μ) =
          (Nat.factorial n : ℝ) *
            ∫ ω, (f (sumVec X ω) - f (sumVec Y ω)) ∂μ := by
      calc
        (∑ σ : Equiv.Perm (Fin n), ∑ r : Fin n, ∫ ω, G σ r ω ∂μ)
            = ∑ σ : Equiv.Perm (Fin n),
                ∫ ω, (f (sumVec X ω) - f (sumVec Y ω)) ∂μ := by
              apply Finset.sum_congr rfl
              intro σ _
              exact (hint_tele σ).symm
        _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              ∫ ω, (f (sumVec X ω) - f (sumVec Y ω)) ∂μ := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        _ = (Nat.factorial n : ℝ) *
              ∫ ω, (f (sumVec X ω) - f (sumVec Y ω)) ∂μ := by rw [hcard_perm]
    have hcond : ∀ r i : Fin n,
        ∫ ω, (f (W r i ω + X i ω) - f (W r i ω + Y i ω)) ∂μ =
          (1 / (Nat.factorial (n - 1) : ℝ)) *
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = i),
              ∫ ω, G σ r ω ∂μ := by
      intro r i
      let K : Ω → ℝ := fun ω =>
        f (W r i ω + X i ω) - f (W r i ω + Y i ω)
      let E : Equiv.Perm (Fin n) → Set Ω := fun σ =>
        {ω | π r i ω = (σ : Fin n → Fin n)}
      let I : Equiv.Perm (Fin n) → Ω → ℝ := fun σ ω =>
        (E σ).indicator (1 : Ω → ℝ) ω * G σ r ω
      have hE_meas : ∀ σ, MeasurableSet (E σ) := by
        intro σ
        exact (hπ_meas r i) (measurableSet_singleton (σ : Fin n → Fin n))
      have hInd_meas : ∀ σ, Measurable ((E σ).indicator (1 : Ω → ℝ)) := by
        intro σ
        simpa using (measurable_const : Measurable (fun _ : Ω => (1 : ℝ))).indicator
          (hE_meas σ)
      have hI_meas : ∀ σ, Measurable (I σ) := by
        intro σ
        exact (hInd_meas σ).mul (hG_meas σ r)
      have hbddI : ∀ σ ω, |I σ ω| ≤ 2 * C := by
        intro σ ω
        by_cases hω : ω ∈ E σ
        · simpa [I, Set.indicator, hω] using hbddG σ r ω
        · have hnonneg : (0 : ℝ) ≤ 2 * C := by linarith
          simpa [I, Set.indicator, hω] using hnonneg
      have hIntI : ∀ σ, Integrable (I σ) μ := by
        intro σ
        refine Integrable.of_bound (hI_meas σ).aestronglyMeasurable (2 * C) ?_
        exact Filter.Eventually.of_forall (fun ω => by
          simpa [Real.norm_eq_abs] using hbddI σ ω)
      have hKfun : K = fun ω => ∑ σ : Equiv.Perm (Fin n), I σ ω := by
        funext ω
        let e : Equiv.Perm (Fin n) := Equiv.ofBijective (π r i ω) (hπ_bij r i ω)
        have he_coe : (e : Fin n → Fin n) = π r i ω := rfl
        have he_fix : e r = i := by
          show (e : Fin n → Fin n) r = i
          rw [he_coe]
          exact hπ_fix r i ω
        have hsum : (∑ σ : Equiv.Perm (Fin n), I σ ω) = I e ω := by
          refine Finset.sum_eq_single_of_mem e (Finset.mem_univ e) ?_
          intro σ _ hσ
          have hnot : ω ∉ E σ := by
            intro hmem
            apply hσ
            apply Equiv.ext
            intro s
            have hπs : π r i ω s = (σ : Fin n → Fin n) s := congrFun hmem s
            have hes : (e : Fin n → Fin n) s = π r i ω s := congrFun he_coe s
            exact (hes.trans hπs).symm
          have hind0 : (E σ).indicator (1 : Ω → ℝ) ω = 0 := by
            simp only [Set.indicator, hnot, if_false]
          simp [I, hind0]
        have hIe : I e ω = G e r ω := by
          have hmem : ω ∈ E e := by
            simp [E, he_coe]
          simp [I, Set.indicator, hmem]
        have hW_eq : W r i ω = Wσ e r ω := by
          simp [W, Wσ, he_coe]
        have hG_eq_K : G e r ω = K ω := by
          simp [G, K, hW_eq, he_fix]
        calc
          K ω = G e r ω := hG_eq_K.symm
          _ = I e ω := hIe.symm
          _ = ∑ σ : Equiv.Perm (Fin n), I σ ω := hsum.symm
      have hI_eval : ∀ σ : Equiv.Perm (Fin n),
          ∫ ω, I σ ω ∂μ =
            if σ r = i then
              (1 / (Nat.factorial (n - 1) : ℝ)) * ∫ ω, G σ r ω ∂μ
            else 0 := by
        intro σ
        by_cases hσfix : σ r = i
        · have hprob : μ.real (E σ) = 1 / (Nat.factorial (n - 1) : ℝ) := by
            simpa [E] using hπ_unif r i (σ : Fin n → Fin n) σ.bijective hσfix
          let φ : (Fin n → Fin n) → ℝ := fun p =>
            if p = (σ : Fin n → Fin n) then 1 else 0
          have hφ : Measurable φ := by
            simpa [φ] using Measurable.ite
              (measurableSet_singleton (σ : Fin n → Fin n))
              (measurable_const : Measurable fun _ : Fin n → Fin n => (1 : ℝ))
              (measurable_const : Measurable fun _ : Fin n → Fin n => (0 : ℝ))
          have hπZ : IndepFun (π r i) Zall μ := by
            simpa [Zall] using hπ_indep r i
          have hIndraw := hπZ.comp hφ (hH_meas σ r)
          have hleft : (φ ∘ π r i) = (E σ).indicator (1 : Ω → ℝ) := by
            funext ω
            simp [φ, E, Set.indicator, Function.comp_def]
          have hright : ((H σ r) ∘ Zall) = G σ r := by
            funext ω
            exact (hG_eq σ r ω).symm
          rw [hleft, hright] at hIndraw
          have hprod := hIndraw.integral_mul_eq_mul_integral
            (hInd_meas σ).aestronglyMeasurable (hG_meas σ r).aestronglyMeasurable
          have hprod' : ∫ ω, I σ ω ∂μ =
              μ.real (E σ) * ∫ ω, G σ r ω ∂μ := by
            rw [integral_indicator_one (hE_meas σ)] at hprod
            simpa [I] using hprod
          rw [hprob] at hprod'
          simpa [hσfix] using hprod'
        · have hEmpty : E σ = ∅ := by
            ext ω
            simp only [E, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
            intro hEq
            apply hσfix
            rw [← hEq]
            exact hπ_fix r i ω
          have hzero : I σ = fun _ => (0 : ℝ) := by
            funext ω
            simp [I, hEmpty, Set.indicator]
          simp [hσfix, hzero]
      have hint_sum : ∫ ω, K ω ∂μ =
          ∑ σ : Equiv.Perm (Fin n), ∫ ω, I σ ω ∂μ := by
        rw [hKfun]
        exact integral_finset_sum Finset.univ (fun σ _ => hIntI σ)
      rw [hint_sum]
      trans (∑ σ : Equiv.Perm (Fin n),
          if σ r = i then
            (1 / (Nat.factorial (n - 1) : ℝ)) * ∫ ω, G σ r ω ∂μ
          else 0)
      · exact Finset.sum_congr rfl (fun σ _ => hI_eval σ)
      · rw [← Finset.sum_filter (s := Finset.univ)
          (p := fun σ : Equiv.Perm (Fin n) => σ r = i)
          (f := fun σ => (1 / (Nat.factorial (n - 1) : ℝ)) *
            ∫ ω, G σ r ω ∂μ)]
        rw [Finset.mul_sum]
    have hinner_to_all : ∀ r : Fin n,
        (∑ i : Fin n,
          ∫ ω, (f (W r i ω + X i ω) - f (W r i ω + Y i ω)) ∂μ) =
        (1 / (Nat.factorial (n - 1) : ℝ)) *
          ∑ σ : Equiv.Perm (Fin n), ∫ ω, G σ r ω ∂μ := by
      intro r
      have hpart :
          (∑ i : Fin n,
            ∑ σ ∈ Finset.univ.filter
              (fun σ : Equiv.Perm (Fin n) => σ r = i),
              ∫ ω, G σ r ω ∂μ) =
            ∑ σ : Equiv.Perm (Fin n), ∫ ω, G σ r ω ∂μ := by
        calc
          (∑ i : Fin n,
            ∑ σ ∈ Finset.univ.filter
              (fun σ : Equiv.Perm (Fin n) => σ r = i),
              ∫ ω, G σ r ω ∂μ)
              = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
                  if σ r = i then ∫ ω, G σ r ω ∂μ else 0 := by
                apply Finset.sum_congr rfl
                intro i _
                rw [Finset.sum_filter]
          _ = ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
                if σ r = i then ∫ ω, G σ r ω ∂μ else 0 := by
                rw [Finset.sum_comm]
          _ = ∑ σ : Equiv.Perm (Fin n), ∫ ω, G σ r ω ∂μ := by
                apply Finset.sum_congr rfl
                intro σ _
                rw [Finset.sum_ite_eq]
                simp
      calc
        (∑ i : Fin n,
          ∫ ω, (f (W r i ω + X i ω) - f (W r i ω + Y i ω)) ∂μ)
            = ∑ i : Fin n,
                (1 / (Nat.factorial (n - 1) : ℝ)) *
                  (∑ σ ∈ Finset.univ.filter
                    (fun σ : Equiv.Perm (Fin n) => σ r = i),
                    ∫ ω, G σ r ω ∂μ) := by
              apply Finset.sum_congr rfl
              intro i _
              exact hcond r i
        _ = (1 / (Nat.factorial (n - 1) : ℝ)) *
              (∑ i : Fin n,
                ∑ σ ∈ Finset.univ.filter
                  (fun σ : Equiv.Perm (Fin n) => σ r = i),
                  ∫ ω, G σ r ω ∂μ) := by
              rw [Finset.mul_sum]
        _ = (1 / (Nat.factorial (n - 1) : ℝ)) *
              (∑ σ : Equiv.Perm (Fin n), ∫ ω, G σ r ω ∂μ) := by
              rw [hpart]
    have hsumR :
        (∑ r : Fin n, ∑ i : Fin n,
          ∫ ω, (f (W r i ω + X i ω) - f (W r i ω + Y i ω)) ∂μ) =
        (1 / (Nat.factorial (n - 1) : ℝ)) *
          (∑ σ : Equiv.Perm (Fin n),
            ∑ r : Fin n, ∫ ω, G σ r ω ∂μ) := by
      calc
        (∑ r : Fin n, ∑ i : Fin n,
          ∫ ω, (f (W r i ω + X i ω) - f (W r i ω + Y i ω)) ∂μ)
            = ∑ r : Fin n,
                (1 / (Nat.factorial (n - 1) : ℝ)) *
                  (∑ σ : Equiv.Perm (Fin n), ∫ ω, G σ r ω ∂μ) := by
              apply Finset.sum_congr rfl
              intro r _
              exact hinner_to_all r
        _ = (1 / (Nat.factorial (n - 1) : ℝ)) *
              (∑ r : Fin n,
                ∑ σ : Equiv.Perm (Fin n), ∫ ω, G σ r ω ∂μ) := by
              rw [Finset.mul_sum]
        _ = (1 / (Nat.factorial (n - 1) : ℝ)) *
              (∑ σ : Equiv.Perm (Fin n),
                ∑ r : Fin n, ∫ ω, G σ r ω ∂μ) := by
              rw [Finset.sum_comm]
    have hfact_n : (n : ℝ) * (Nat.factorial (n - 1) : ℝ) =
        (Nat.factorial n : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [Nat.factorial_succ]
    have hn_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by omega)
    have hfact_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n - 1)
    have hcoef :
        (1 / (n : ℝ)) *
            ((1 / (Nat.factorial (n - 1) : ℝ)) *
              ((Nat.factorial n : ℝ) *
                ∫ ω, (f (sumVec X ω) - f (sumVec Y ω)) ∂μ)) =
          ∫ ω, (f (sumVec X ω) - f (sumVec Y ω)) ∂μ := by
      rw [← hfact_n]
      field_simp [hn_ne, hfact_ne]
    rw [hsumR, hsum_perms]
    exact hcoef.symm
  · intro r i
    let Z : Fin n → Ω → (Fin d → ℝ) × (Fin d → ℝ) := fun s ω => (X s ω, Y s ω)
    have hZmeas : ∀ s, Measurable (Z s) := fun s => (hX s).prod (hY s)
    let β : Option (Fin n) → Type _ := fun o =>
      match o with
      | none => Fin n → Fin n
      | some _ => (Fin d → ℝ) × (Fin d → ℝ)
    letI : (o : Option (Fin n)) → MeasurableSpace (β o) := fun o =>
      match o with
      | none => inferInstanceAs (MeasurableSpace (Fin n → Fin n))
      | some _ => inferInstanceAs (MeasurableSpace ((Fin d → ℝ) × (Fin d → ℝ)))
    let F : (o : Option (Fin n)) → Ω → β o := fun o ω =>
      match o with
      | none => π r i ω
      | some s => Z s ω
    have hF_meas : ∀ o, Measurable (F o) := fun o => by
      cases o with
      | none => exact hπ_meas r i
      | some s => exact hZmeas s
    have hF_ind : iIndepFun F μ := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      classical
      let S' : Finset (Option (Fin n)) := S.erase none
      let hInj : Set.InjOn (fun s : Fin n => some s) ((fun s : Fin n => some s) ⁻¹' ↑S') := by
        intro x _ y _ hxy
        exact Option.some.inj hxy
      let T : Finset (Fin n) := S'.preimage (fun s : Fin n => some s) hInj
      let Zall : Ω → Fin n → (Fin d → ℝ) × (Fin d → ℝ) := fun ω s => Z s ω
      let B : Set (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) :=
        {z | ∀ s ∈ T, z s ∈ sets (some s)}
      have hmemS_of_T : ∀ s ∈ T, some s ∈ S := by
        intro s hs
        have hs' : some s ∈ S' := (Finset.mem_preimage).mp hs
        exact Finset.mem_of_mem_erase hs'
      have hZall_eq : ⋂ s ∈ T, Z s ⁻¹' sets (some s) = Zall ⁻¹' B := by
        ext ω
        simp [B, Zall]
      have hB_meas : MeasurableSet B := by
        have hB_eq : B = ⋂ s : T,
            (fun z : Fin n → (Fin d → ℝ) × (Fin d → ℝ) => z s.1) ⁻¹' sets (some s.1) := by
          ext z
          simp [B]
        rw [hB_eq]
        apply MeasurableSet.iInter
        intro s
        exact (measurable_pi_apply s.1) (hsets (some s.1) (hmemS_of_T s.1 s.2))
      have hZind : iIndepFun Z μ := hind
      have hmeasureZ :
          μ (Zall ⁻¹' B) = ∏ s ∈ T, μ (Z s ⁻¹' sets (some s)) := by
        have h := (iIndepFun_iff_measure_inter_preimage_eq_mul).1 hZind T
          (sets := fun s => sets (some s)) (by
            intro s hs
            exact hsets (some s) (hmemS_of_T s hs))
        rw [← hZall_eq]
        exact h
      have hprodS' :
          ∏ o ∈ S', μ (F o ⁻¹' sets o) =
            ∏ s ∈ T, μ (Z s ⁻¹' sets (some s)) := by
        have h := Finset.prod_preimage (fun s : Fin n => some s) S' hInj
          (fun o => μ (F o ⁻¹' sets o)) (by
            intro x hx hxr
            cases x with
            | none =>
                exact False.elim ((Finset.mem_erase.mp hx).1 rfl)
            | some s => exact False.elim (hxr ⟨s, rfl⟩))
        simpa [T, F] using h.symm
      have hinterS' : ⋂ o ∈ S', F o ⁻¹' sets o = Zall ⁻¹' B := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, B, Zall]
        constructor
        · intro h s hs
          have hsS' : some s ∈ S' := (Finset.mem_preimage).mp hs
          simpa [F] using h (some s) hsS'
        · intro h o ho
          cases o with
          | none =>
              simp [S'] at ho
          | some s =>
              have hsT : s ∈ T := (Finset.mem_preimage).mpr ho
              simpa [F] using h s hsT
      by_cases hnone : none ∈ S
      · have hinsert : insert none S' = S := Finset.insert_erase hnone
        let Aπ : Set Ω := (π r i) ⁻¹' sets none
        have hπZ : IndepFun (π r i) Zall μ := by
          simpa [Zall, Z] using hπ_indep r i
        have hinter_eq :
            ⋂ o ∈ S, F o ⁻¹' sets o = Aπ ∩ Zall ⁻¹' B := by
          rw [← hinsert]
          ext ω
          simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_insert, Set.mem_inter_iff,
            F, Aπ, B, Zall]
          constructor
          · intro h
            refine ⟨h none (Or.inl rfl), ?_⟩
            intro s hs
            have hsS' : some s ∈ S' := (Finset.mem_preimage).mp hs
            simpa using h (some s) (Or.inr hsS')
          · intro h o ho
            rcases ho with rfl | hoS'
            · exact h.1
            · cases o with
              | none => simp [S'] at hoS'
              | some s =>
                  have hsT : s ∈ T := (Finset.mem_preimage).mpr hoS'
                  exact h.2 s hsT
        have hprod_eq :
            ∏ o ∈ S, μ (F o ⁻¹' sets o) =
              μ (Aπ) * ∏ s ∈ T, μ (Z s ⁻¹' sets (some s)) := by
          rw [← hinsert, Finset.prod_insert (by simp [S'])]
          simp only [Aπ, F]
          rw [hprodS']
        have hinter_measure :
            μ (⋂ o ∈ S, F o ⁻¹' sets o) =
              μ (Aπ ∩ Zall ⁻¹' B) := by rw [hinter_eq]
        rw [hinter_measure, (indepFun_iff_measure_inter_preimage_eq_mul).1 hπZ
          (sets none) B (hsets none hnone) hB_meas, hmeasureZ, hprod_eq]
      · have hS_eq : S' = S := by
          ext o
          simp [S', hnone]
        have hgoal : μ (⋂ o ∈ S', F o ⁻¹' sets o) =
            ∏ o ∈ S', μ (F o ⁻¹' sets o) := by
          rw [hinterS', hmeasureZ, ← hprodS']
        simpa [hS_eq] using hgoal
    let S0 : Finset (Option (Fin n)) := Finset.univ.erase (some i)
    let T0 : Finset (Option (Fin n)) := {some i}
    have hcomp : IndepFun (fun a (o : ↥S0) => F o a)
        (fun a (o : ↥T0) => F o a) μ :=
      iIndepFun.indepFun_finset (f := F) S0 T0 (by simp [S0, T0]) hF_ind hF_meas
    let pOf : ((o : ↥S0) → β o) → Fin n → Fin n :=
      fun g => g ⟨none, by simp [S0]⟩
    let xAt : ((o : ↥S0) → β o) → Fin n → (Fin d → ℝ) := fun g t =>
      if h : t = i then 0 else (g ⟨some t, by simp [S0, h]⟩).1
    let yAt : ((o : ↥S0) → β o) → Fin n → (Fin d → ℝ) := fun g t =>
      if h : t = i then 0 else (g ⟨some t, by simp [S0, h]⟩).2
    let φ : ((o : ↥S0) → β o) → (Fin d → ℝ) := fun g =>
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), xAt g (pOf g s)) +
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), yAt g (pOf g s))
    have hp_eval : ∀ s : Fin n, Measurable (fun g => pOf g s) := by
      intro s
      exact (measurable_pi_apply s).comp
        (measurable_pi_apply (⟨none, by simp [S0]⟩ : ↥S0))
    have hxAt : ∀ t, Measurable (fun g => xAt g t) := by
      intro t
      by_cases ht : t = i
      · simpa [xAt, ht] using measurable_const
      · simp [xAt, ht]
        exact measurable_fst.comp
          (measurable_pi_apply (⟨some t, by simp [S0, ht]⟩ : ↥S0))
    have hyAt : ∀ t, Measurable (fun g => yAt g t) := by
      intro t
      by_cases ht : t = i
      · simpa [yAt, ht] using measurable_const
      · simp [yAt, ht]
        exact measurable_snd.comp
          (measurable_pi_apply (⟨some t, by simp [S0, ht]⟩ : ↥S0))
    have hxVar : ∀ s, Measurable (fun g => xAt g (pOf g s)) := by
      intro s
      have hEq : (fun g => xAt g (pOf g s)) =
          fun g => ∑ t : Fin n, if pOf g s = t then xAt g t else 0 := by
        funext g
        simp
      rw [hEq]
      refine Finset.measurable_sum Finset.univ ?_
      intro t _
      have hmeas_eq : MeasurableSet {g | pOf g s = t} :=
        hp_eval s (measurableSet_singleton t)
      exact Measurable.ite hmeas_eq (hxAt t) measurable_const
    have hyVar : ∀ s, Measurable (fun g => yAt g (pOf g s)) := by
      intro s
      have hEq : (fun g => yAt g (pOf g s)) =
          fun g => ∑ t : Fin n, if pOf g s = t then yAt g t else 0 := by
        funext g
        simp
      rw [hEq]
      refine Finset.measurable_sum Finset.univ ?_
      intro t _
      have hmeas_eq : MeasurableSet {g | pOf g s = t} :=
        hp_eval s (measurableSet_singleton t)
      exact Measurable.ite hmeas_eq (hyAt t) measurable_const
    have hφ : Measurable φ := by
      exact (Finset.measurable_sum _ (fun s _ => hxVar s)).add
        (Finset.measurable_sum _ (fun s _ => hyVar s))
    let ψ : ((o : ↥T0) → β o) → (Fin d → ℝ) × (Fin d → ℝ) :=
      fun h => h ⟨some i, by simp [T0]⟩
    have hψ : Measurable ψ := by
      simpa [ψ] using (measurable_pi_apply (⟨some i, by simp [T0]⟩ : ↥T0))
    have hWver := hcomp.comp hφ hψ
    have hφF : (φ ∘ (fun (ω : Ω) (o : ↥S0) => F o ω)) =
        fun ω => (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), X (π r i ω s) ω) +
          (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), Y (π r i ω s) ω) := by
      funext ω
      simp only [Function.comp_apply, φ]
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro s hs
        have hsr : s < r := (Finset.mem_filter.mp hs).2
        have hne_sr : s ≠ r := ne_of_lt hsr
        have hne : pOf (fun o : ↥S0 => F o ω) s ≠ i := by
          intro hpi
          have hpi' : π r i ω s = i := by simpa [pOf, F] using hpi
          have hinj := (hπ_bij r i ω).1
          exact hne_sr (hinj (hpi'.trans (hπ_fix r i ω).symm))
        simp [xAt, pOf, F, Z, hne]
      · refine Finset.sum_congr rfl ?_
        intro s hs
        have hrs : r < s := (Finset.mem_filter.mp hs).2
        have hne_sr : s ≠ r := ne_of_gt hrs
        have hne : pOf (fun o : ↥S0 => F o ω) s ≠ i := by
          intro hpi
          have hpi' : π r i ω s = i := by simpa [pOf, F] using hpi
          have hinj := (hπ_bij r i ω).1
          exact hne_sr (hinj (hpi'.trans (hπ_fix r i ω).symm))
        simp [yAt, pOf, F, Z, hne]
    have hψF : (ψ ∘ (fun (ω : Ω) (o : ↥T0) => F o ω)) =
        fun ω => (X i ω, Y i ω) := by
      funext ω
      simp [Function.comp_def, ψ, F, Z]
    rw [hφF, hψF] at hWver
    exact hWver
  /- @proof-region region.target-node.session.4baa02346ca28080 end -/

end Statlib.Imported

