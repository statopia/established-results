import Lean
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.ExternalNodes.Node_98198cb14e184a5cbf22
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Vocabulary
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.ProvedNodes
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Base

namespace PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound

theorem paper_32062f97ac0b476fa42a9d5b7bfcc463
    {k p m : ℕ} (Theta : Set (Vec p)) (hopen : IsOpen Theta)
    (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure (Fin k))
    (hpi : ∀ j : Fin k, 0 < cellVector (P theta0) j)
    (B : Vec p →L[ℝ] Vec k)
    (hB : HasFDerivWithinAt (fun theta : Vec p => cellVector (P theta)) B Theta theta0)
    (psi : Vec p → Vec m) (J : Vec p →L[ℝ] Vec m)
    (hJ : HasFDerivWithinAt psi J Theta theta0)
    (H : Set (Vec p)) (hHnonempty : H.Nonempty) (hHcompact : IsCompact H)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (epsilon delta : ℕ → ℝ)
    (hprivacy : ∀ n : ℕ, 0 < n → 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ≥0∞) (hlam : lam < ⊤)
    (hgamma : Tendsto (fun n : ℕ => gamma (epsilon n) (delta n)) atTop (𝓝 0))
    (htau : Tendsto (tau epsilon delta) atTop atTop)
    (hkappaLimit : Tendsto (kappaSeq epsilon delta) atTop (𝓝 kappa))
    (hlambdaLimit : Tendsto (lambdaSeq epsilon delta) atTop (𝓝 lam)) :
    categoricalBenchmark (cellVector (P theta0)) B J W kappa lam.toReal H ≤
      Filter.liminf (fun n : ℕ =>
        let s : ℝ := sigma epsilon delta n
        ENNReal.ofReal ((s ^ 2)⁻¹) *
          minimaxRisk P psi W n (epsilon n) (delta n)
            ((fun h : Vec p => theta0 + s • h) '' H)) atTop
:= by
  /- @proof-region region.root.376e32d3e712 begin -/
  classical
  let R : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal ((sigma epsilon delta n ^ 2)⁻¹) *
      minimaxRisk P psi W n (epsilon n) (delta n)
        ((fun h : Vec p => theta0 + sigma epsilon delta n • h) '' H)
  let L : ℝ≥0∞ := liminf R atTop
  change _ ≤ L
  by_cases hLtop : L = ⊤
  · rw [hLtop]
    exact le_top
  have hL : L < ⊤ := lt_of_le_of_ne le_top hLtop
  have htpos : ∀ᶠ n : ℕ in atTop, 0 < tau epsilon delta n :=
    htau.eventually (eventually_gt_atTop (0 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp htpos
  have hgpos (n : ℕ) (hn : 0 < n) (hnN : N ≤ n) :
      0 < gamma (epsilon n) (delta n) := by
    have ht : (0 : ℝ) < (n : ℝ) * gamma (epsilon n) (delta n) := hN n hnN
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    by_contra! hg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hnr.le hg)) ht
  have hspos (n : ℕ) (hn : 0 < n) : 0 < sigma epsilon delta n := by
    unfold sigma
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (inv_pos.mpr hnr) (by positivity))
  let pi0 := cellVector (P theta0)
  have hpiSum : (∑ j : Fin k, pi0 j) = 1 := by
    have hu : (⋃ j ∈ (Finset.univ : Finset (Fin k)), ({j} : Set (Fin k))) = Set.univ := by
      ext j
      simp
    have hm : (∑ j : Fin k, (P theta0 : Measure (Fin k)) {j}) = 1 := by
      rw [← measure_biUnion_finset, hu, measure_univ]
      · intro i _ j _ hij
        simpa using hij
      · intro j _
        exact MeasurableSet.singleton j
    change ∑ j : Fin k, ((P theta0 : Measure (Fin k)) {j}).toReal = 1
    rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top _ _), hm]
    simp
  have hk : 1 ≤ k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    subst k
    simp at hpiSum
  have hs0 : Tendsto (sigma epsilon delta) atTop (𝓝 0) := by
    have hninv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have htinv : Tendsto (fun n => (tau epsilon delta n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp htau
    have hti2 : Tendsto (fun n => ((tau epsilon delta n) ^ 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [inv_pow] using htinv.pow 2
    simpa [sigma] using (hninv.add hti2).sqrt
  let e : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (1 / ((j : ℝ) + 1))
  have hepos (j : ℕ) : 0 < e j := ENNReal.ofReal_pos.mpr (by positivity)
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa [e] using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hLe (j : ℕ) : L < L + e j := by
    simpa using ENNReal.add_lt_add_left hLtop (hepos j)
  have hLetop (j : ℕ) : L + e j < ⊤ :=
    lt_of_le_of_ne le_top (ENNReal.add_ne_top.mpr ⟨hLtop, ENNReal.ofReal_ne_top⟩)
  have hpick (j b : ℕ) : ∃ n : ℕ, max N b < n ∧ R n < L + e j := by
    have hbounded : IsBoundedUnder (· ≤ ·) atTop R := ⟨⊤, Eventually.of_forall (fun _ => le_top)⟩
    have hf : ∃ᶠ n in atTop, R n < L + e j :=
      frequently_lt_of_liminf_lt hbounded.isCoboundedUnder_flip (hLe j)
    obtain ⟨n, hn, hb⟩ := (hf.and_eventually (eventually_gt_atTop (max N b))).exists
    exact ⟨n, hb, hn⟩
  choose next hnext hnextR using hpick
  let ns : ℕ → ℕ := Nat.rec (next 0 0) (fun j a => next (j + 1) a)
  have hnsStrict : StrictMono ns := strictMono_nat_of_lt_succ (fun j =>
    lt_of_le_of_lt (le_max_right N (ns j)) (hnext (j + 1) (ns j)))
  have hnsPos (j : ℕ) : 0 < ns j :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right N 0) (hnext 0 0)) (hnsStrict.monotone (Nat.zero_le j))
  have hnsN (j : ℕ) : N ≤ ns j :=
    le_trans (le_of_lt (lt_of_le_of_lt (le_max_left N 0) (hnext 0 0)))
      (hnsStrict.monotone (Nat.zero_le j))
  have hnsR (j : ℕ) : R (ns j) < L + e j := by
    cases j with
    | zero => exact hnextR 0 0
    | succ j => exact hnextR (j + 1) (ns j)
  let Win (n : ℕ) := ((fun h : Vec p => theta0 + sigma epsilon delta n • h) '' H)
  let c (n : ℕ) := ENNReal.ofReal ((sigma epsilon delta n ^ 2)⁻¹)
  have hpickM (j : ℕ) : ∃ M : {M : Kernel (Fin (ns j) → Fin k) (Vec m) //
      Private (epsilon (ns j)) (delta (ns j)) M},
      c (ns j) * (⨆ theta : Win (ns j), risk P psi W M.val theta.val) < L + e j := by
    let T := {M : Kernel (Fin (ns j) → Fin k) (Vec m) //
      Private (epsilon (ns j)) (delta (ns j)) M}
    have hbound : c (ns j) * (⨅ M : T, ⨆ theta : Win (ns j),
        risk P psi W M.val theta.val) < L + e j := hnsR j
    have hc : c (ns j) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr (pow_pos (hspos _ (hnsPos j)) _)))
    haveI : Nonempty T := by
      by_contra! hempty
      letI : IsEmpty T := hempty
      have ht : c (ns j) * (⨅ M : T, ⨆ theta : Win (ns j),
          risk P psi W M.val theta.val) = ⊤ := by rw [iInf_of_empty, ENNReal.mul_top hc]
      exact (not_lt_of_ge le_top) (ht ▸ hbound)
    rw [ENNReal.mul_iInf (fun ht _ => (ENNReal.ofReal_ne_top ht).elim)] at hbound
    exact iInf_lt_iff.mp hbound
  choose M hM using hpickM
  let scale (j : ℕ) := sigma epsilon delta (ns j)
  let theta (j : ℕ) (h : Vec p) := theta0 + scale j • h
  let shift (j : ℕ) (z : Vec m) := (scale j)⁻¹ • (z - psi theta0)
  let w (j : ℕ) (h : Vec p) := shift j (psi (theta j h))
  have hshift (j : ℕ) : Measurable (shift j) := by
    dsimp [shift]
    fun_prop
  let Mn (j : ℕ) := (M j).val.map (shift j)
  have hMn (j : ℕ) : Private (epsilon (ns j)) (delta (ns j)) (Mn j) := by
    letI : IsMarkovKernel (M j).val := (M j).property.1
    refine ⟨Kernel.IsMarkovKernel.map _ (hshift j), ?_⟩
    intro x y A hxy hA
    change ((M j).val.map (shift j)) x A ≤ _ * ((M j).val.map (shift j)) y A + _
    rw [Kernel.map_apply _ (hshift j), Kernel.map_apply _ (hshift j),
      Measure.map_apply (hshift j) hA, Measure.map_apply (hshift j) hA]
    exact (M j).property.2 x y _ hxy (hshift j hA)
  have hlossMeas (u : Vec m) : Measurable (fun z : Vec m => loss W z u) := by
    unfold loss
    apply Measurable.ennreal_ofReal
    fun_prop
  have hlossScale (j : ℕ) (z u : Vec m) :
      loss W (shift j z) (shift j u) = c (ns j) * loss W z u := by
    have hdiff : ∀ i : Fin m, shift j z i - shift j u i =
        (scale j)⁻¹ * (z i - u i) := by
      intro i
      change (scale j)⁻¹ * (z i - psi theta0 i) -
        (scale j)⁻¹ * (u i - psi theta0 i) = _
      ring
    unfold loss
    rw [show c (ns j) = ENNReal.ofReal ((scale j)⁻¹ ^ 2) by simp [c, scale, inv_pow],
      ← ENNReal.ofReal_mul (sq_nonneg ((scale j)⁻¹))]
    congr 1
    simp only [hdiff, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    ring
  let sample (n : ℕ) (q : ProbabilityMeasure (Fin k)) : Measure (Fin n → Fin k) :=
    Measure.pi (fun _ : Fin n => (q : Measure (Fin k)))
  let iid (j : ℕ) (h : Vec p) : Measure (Fin (ns j) → Fin k) :=
    sample (ns j) (P (theta j h))
  let muN (j : ℕ) (h : Vec p) : Measure (Vec m) := (iid j h).bind (Mn j)
  have hmuN (j : ℕ) (h : Vec p) : IsProbabilityMeasure (muN j h) := by
    letI : IsMarkovKernel (Mn j) := (hMn j).1
    constructor
    rw [show muN j h = (iid j h).bind (Mn j) by rfl,
      Measure.bind_apply MeasurableSet.univ (Mn j).measurable.aemeasurable]
    simp [iid]
  have hriskN (j : ℕ) (h : Vec p) (hh : h ∈ H) :
      (∫⁻ z, loss W z (w j h) ∂(muN j h)) ≤ L + e j := by
    rw [show muN j h = (iid j h).bind (Mn j) by rfl,
      Measure.lintegral_bind (Mn j).measurable.aemeasurable (hlossMeas _).aemeasurable]
    have hpoint (x : Fin (ns j) → Fin k) :
        (∫⁻ z, loss W z (w j h) ∂(Mn j x)) =
          c (ns j) * ∫⁻ z, loss W z (psi (theta j h)) ∂(M j).val x := by
      change (∫⁻ z, loss W z (w j h) ∂((M j).val.map (shift j)) x) = _
      rw [Kernel.map_apply _ (hshift j), lintegral_map (hlossMeas _) (hshift j)]
      simp_rw [w, hlossScale]
      exact lintegral_const_mul _ (hlossMeas _)
    simp_rw [hpoint]
    have hm : Measurable (fun x => ∫⁻ z, loss W z (psi (theta j h)) ∂((M j).val x)) := by
      fun_prop
    rw [lintegral_const_mul _ hm]
    apply le_trans _ (hM j).le
    apply mul_le_mul_left'
    exact le_iSup_of_le ⟨theta j h, ⟨h, hh, rfl⟩⟩ le_rfl
  have hw (h : Vec p) : Tendsto (fun j => w j h) atTop (𝓝 (J h)) := by
    have hscale : Tendsto scale atTop (𝓝 (0 : ℝ)) := hs0.comp hnsStrict.tendsto_atTop
    have hsmall : Tendsto (fun j => scale j • h) atTop (𝓝 (0 : Vec p)) := by
      simpa using hscale.smul (tendsto_const_nhds (x := h))
    have hder := (hasFDerivAt_iff_isLittleO_nhds_zero.mp
      (hJ.hasFDerivAt (hopen.mem_nhds hzero))).comp_tendsto hsmall
    have hnorm : Tendsto (fun j => ‖w j h - J h‖) atTop (𝓝 (0 : ℝ)) := by
      apply tendsto_order.mpr
      refine ⟨fun a ha => Eventually.of_forall (fun j => ha.trans_le (norm_nonneg _)), ?_⟩
      intro a ha
      have ht : 0 < a / (‖h‖ + 1) := by positivity
      filter_upwards [hder.def ht] with j hj
      have hs : 0 < scale j := hspos _ (hnsPos j)
      have hcancel : (scale j)⁻¹ • (scale j • J h) = J h := by
        rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      have heq : w j h - J h = (scale j)⁻¹ •
          (psi (theta j h) - psi theta0 - J (scale j • h)) := by
        rw [smul_sub, J.map_smul, hcancel]
      change ‖psi (theta j h) - psi theta0 - J (scale j • h)‖ ≤
        a / (‖h‖ + 1) * ‖scale j • h‖ at hj
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
      calc
        _ ≤ (scale j)⁻¹ * (a / (‖h‖ + 1) * ‖scale j • h‖) :=
          mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hs.le)
        _ = a / (‖h‖ + 1) * ‖h‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
          field_simp
        _ < a := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < ‖h‖ + 1)]
          nlinarith
    have hz := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    simpa using hz.add (tendsto_const_nhds (x := J h))
  let ep : ℕ → ℝ := epsilon ∘ ns
  let de : ℕ → ℝ := delta ∘ ns
  have hpr (j : ℕ) := hprivacy (ns j) (hnsPos j)
  let Counts (n : ℕ) := {a : Fin k → ℕ // (∑ i : Fin k, a i) = n}
  let counts (n : ℕ) (y : Fin n → Fin k) : Counts n :=
    ⟨_root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.PermutationSymmetrization.categoryCounts y, by
      simpa [_root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.PermutationSymmetrization.categoryCounts] using
        (@Finset.sum_card_fiberwise_eq_card_filter (Fin n) (Fin k)
          (fun i j => Classical.propDecidable (i = j)) Finset.univ Finset.univ y)⟩
  have hexQ (j : ℕ) : ∃ Q : Counts (ns j) → ProbabilityMeasure (Vec m),
      (∀ q : ProbabilityMeasure (Fin k),
        (sample (ns j) q).bind (Mn j) =
          (sample (ns j) q).bind (fun y => (Q (counts (ns j) y) : Measure (Vec m)))) ∧
      (∀ (a b : Counts (ns j)) (A : Set (Vec m)), MeasurableSet A →
        let r : ℕ := ∑ i : Fin k, (a.val i - b.val i)
        (Q a : Measure (Vec m)) A ≤
          ENNReal.ofReal (Real.exp ((r : ℝ) * ep j)) * (Q b : Measure (Vec m)) A +
          ENNReal.ofReal (de j * ∑ l ∈ Finset.range r, Real.exp ((l : ℝ) * ep j))) :=
    count_group_privacy_8cfb2613 (hnsPos j) (ep j) (de j) (hpr j).1 (hpr j).2 (Mn j) (hMn j)
  choose Q hQ using hexQ
  letI : MeasurableSpace (OnePoint (Vec m)) := borel (OnePoint (Vec m))
  letI : BorelSpace (OnePoint (Vec m)) := ⟨rfl⟩
  let co : Vec m → OnePoint (Vec m) := OnePoint.some
  have hco : Measurable co := OnePoint.continuous_coe.measurable
  let Qc (j : ℕ) (a : Counts (ns j)) : ProbabilityMeasure (OnePoint (Vec m)) :=
    (Q j a).map hco.aemeasurable
  have hQc (j : ℕ) (a b : Counts (ns j)) (A : Set (OnePoint (Vec m))) (hA : MeasurableSet A) :
      let r : ℕ := ∑ i : Fin k, (a.val i - b.val i)
      (Qc j a : Measure (OnePoint (Vec m))) A ≤
        ENNReal.ofReal (Real.exp ((r : ℝ) * ep j)) * (Qc j b : Measure (OnePoint (Vec m))) A +
        ENNReal.ofReal (de j * ∑ l ∈ Finset.range r, Real.exp ((l : ℝ) * ep j)) := by
    simpa only [Qc, ProbabilityMeasure.toMeasure_map, Measure.map_apply hco hA] using
      (hQ j).2 a b (co ⁻¹' A) (hco hA)
  letI : TopologicalSpace.MetrizableSpace (OnePoint (Vec m)) :=
    (onePointEquivSphereOfFinrankEq (ι := Fin (m + 1)) (V := Vec m)
      (by simp [Vec, finrank_euclideanSpace])).isEmbedding.metrizableSpace
  obtain ⟨es, Kc, hes, hKtv, hKpriv, hKconv⟩ :=
    compactified_count_extraction_68f6d3ee pi0 hpi hpiSum ns hnsStrict hnsPos ep de
      (fun j => ⟨(hpr j).1, (hpr j).2.1⟩) (fun j => hgpos _ (hnsPos j) (hnsN j))
      kappa hkappa (hgamma.comp hnsStrict.tendsto_atTop) (htau.comp hnsStrict.tendsto_atTop)
      (hkappaLimit.comp hnsStrict.tendsto_atTop) Qc hQc
  let g (n : ℕ) := gamma (epsilon n) (delta n)
  let state (n : ℕ) (a : Counts n) : CountSpace k :=
    ⟨fun i => g n * ((a.val i : ℝ) - (n : ℝ) * pi0 i), by
      have ha : (∑ i : Fin k, (a.val i : ℝ)) = (n : ℝ) := by exact_mod_cast a.property
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ha, hpiSum,
        mul_one, sub_self, mul_zero]⟩
  let X (n : ℕ) (y : Fin n → Fin k) := state n (counts n y)
  have hX (n : ℕ) (y : Fin n → Fin k) (i : Fin k) :
      (X n y).val i = g n * ((∑ l : Fin n, if y l = i then (1 : ℝ) else 0) -
        (n : ℝ) * cellVector (P theta0) i) := by
    change g n * (((counts n y).val i : ℝ) - (n : ℝ) * pi0 i) = _
    rw [Finset.sum_boole]
    congr 2
    unfold counts _root_.PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.PermutationSymmetrization.categoryCounts
    norm_cast
    simp only [Subtype.coe_mk]
    congr 1
    ext l
    simp
  let nu (h : Vec p) := gaussianCount pi0 B lam.toReal h
  have hCLT := categorical_count_map_clt_36ebd0c1 hk Theta hopen theta0 hzero P hpi hpiSum
    B hB H hHnonempty hHcompact g hgamma htau lam hlam hlambdaLimit X hX
  have hstates (h : Vec p) (hh : h ∈ H) : IsProbabilityMeasure (nu h) ∧
      ∀ f : BoundedContinuousFunction (CountSpace k) ℝ,
        Tendsto (fun j => ∫ a, f a ∂(Measure.map (X (ns (es j))) (iid (es j) h))) atTop
          (𝓝 (∫ a, f a ∂(nu h))) := by
    refine ⟨(hCLT h hh).1, fun f => ?_⟩
    exact ((hCLT h hh).2 f).comp (hnsStrict.tendsto_atTop.comp hes.tendsto_atTop)
  letI : IsMarkovKernel Kc.val := Kc.property
  let muC (h : Vec p) := (nu h).bind Kc.val
  have hmuC (h : Vec p) (hh : h ∈ H) : IsProbabilityMeasure (muC h) := by
    letI : IsProbabilityMeasure (nu h) := (hstates h hh).1
    constructor
    rw [show muC h = (nu h).bind Kc.val by rfl,
      Measure.bind_apply MeasurableSet.univ Kc.val.measurable.aemeasurable]
    simp
  have hmSample {S : Type} [MeasurableSpace S] (n : ℕ) (f : (Fin n → Fin k) → S) :
      Measurable f := measurable_of_countable f
  let Qker (j : ℕ) : Kernel (Fin (ns j) → Fin k) (OnePoint (Vec m)) :=
    ⟨fun y => (Qc j (counts (ns j) y) : Measure (OnePoint (Vec m))), hmSample (ns j) _⟩
  have hQker (j : ℕ) (h : Vec p) :
      Measure.map co (muN j h) = (iid j h).bind (Qker j) := by
    have hmix : muN j h = (iid j h).bind (fun y => (Q j (counts (ns j) y) : Measure (Vec m))) :=
      (hQ j).1 (P (theta j h))
    ext A hA
    rw [Measure.map_apply hco hA, hmix,
      Measure.bind_apply (hco hA) (hmSample (ns j) _).aemeasurable,
      Measure.bind_apply hA (Qker j).measurable.aemeasurable]
    congr 1
    funext y
    change (Q j (counts (ns j) y) : Measure (Vec m)) (co ⁻¹' A) =
      (Qc j (counts (ns j) y) : Measure (OnePoint (Vec m))) A
    dsimp only [Qc]
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hco hA]
  have hbindInt {S : Type} [MeasurableSpace S] (v : Measure S)
      (Qb : Kernel S (OnePoint (Vec m))) (f : OnePoint (Vec m) → ℝ)
      (hf : Integrable f (v.bind Qb)) :
      (∫ z, f z ∂(v.bind Qb)) = ∫ a, (∫ z, f z ∂(Qb a)) ∂v := by
    let C : Kernel Unit S := Kernel.const Unit v
    have hC : C () = v := by simp [C]
    have hcomp : (Qb ∘ₖ C) () = v.bind Qb := by rw [Kernel.comp_apply, hC]
    simpa only [hcomp, hC] using
      (Kernel.integral_comp (κ := C) (η := Qb) (a := ()) (hcomp ▸ hf))
  have hweak (h : Vec p) (hh : h ∈ H) (f : BoundedContinuousFunction (OnePoint (Vec m)) ℝ) :
      Tendsto (fun j => ∫ z, f z ∂(Measure.map co (muN (es j) h))) atTop
        (𝓝 (∫ z, f z ∂(muC h))) := by
    letI : IsProbabilityMeasure (nu h) := (hstates h hh).1
    letI : IsProbabilityMeasure (muC h) := hmuC h hh
    let input (j : ℕ) : Measure (CountSpace k) := Measure.map (X (ns (es j))) (iid (es j) h)
    have hiid (j : ℕ) : IsProbabilityMeasure (iid (es j) h) := by
      change IsProbabilityMeasure (sample (ns (es j)) (P (theta (es j) h)))
      have hs (n : ℕ) (q : ProbabilityMeasure (Fin k)) : IsProbabilityMeasure (sample n q) := by
        dsimp [sample]
        infer_instance
      exact hs _ _
    have hinput (j : ℕ) : IsProbabilityMeasure (input j) := by
      letI : IsProbabilityMeasure (iid (es j) h) := hiid j
      exact Measure.isProbabilityMeasure_map (hmSample _ (X _)).aemeasurable
    let inputP (j : ℕ) : ProbabilityMeasure (CountSpace k) := ⟨input j, hinput j⟩
    have htInput : Tendsto inputP atTop (𝓝 (⟨nu h, inferInstance⟩ : ProbabilityMeasure (CountSpace k))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (hstates h hh).2
    let F (x : CountSpace k) : ℝ := ∫ z, f z ∂(Kc.val x)
    have hFn (x : CountSpace k) : ‖F x‖ ≤ ‖f‖ := by
      have hb := norm_integral_le_of_norm_le_const (μ := Kc.val x)
        (Eventually.of_forall f.norm_coe_le_norm)
      simpa [F, Measure.real] using hb
    have hFc : Continuous F := by
      let law (x : CountSpace k) : ProbabilityMeasure (OnePoint (Vec m)) := ⟨Kc.val x, inferInstance⟩
      have hlaw : Continuous law := by
        apply continuous_iff_continuousAt.mpr
        intro u
        apply tendsto_of_forall_isClosed_limsup_le'
        intro A hA
        have hd : Continuous (fun v : CountSpace k => countDist v u) := by
          have hv (j : Fin k) : Continuous (fun v : CountSpace k => v.val j) :=
            (continuous_apply j).comp continuous_subtype_val
          have hs (s : Finset (Fin k)) : Continuous (fun v : CountSpace k =>
              ∑ i ∈ s, |v.val i - u.val i|) := by
            induction s using Finset.induction_on with
            | empty => simpa using (continuous_const : Continuous (fun _ : CountSpace k => (0 : ℝ)))
            | insert i s hi ih =>
              simpa only [Finset.sum_insert hi] using ((hv i).sub continuous_const).abs.add ih
          exact continuous_const.mul (hs Finset.univ)
        have hd0 : Tendsto (fun v : CountSpace k => countDist v u) (𝓝 u) (𝓝 (0 : ℝ)) := by
          simpa [countDist] using hd.tendsto u
        have hcoef : Tendsto (fun v : CountSpace k => ENNReal.ofReal
            (Real.exp (kappa * countDist v u))) (𝓝 u) (𝓝 1) := by
          have hc : Continuous (fun t : ℝ => Real.exp (kappa * t)) := by fun_prop
          simpa using ENNReal.tendsto_ofReal ((hc.tendsto 0).comp hd0)
        have hbias : Tendsto (fun v : CountSpace k => ENNReal.ofReal
            ((1 - kappa) * phi kappa (countDist v u))) (𝓝 u) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ => (1 - kappa) * phi kappa t) := by
            unfold phi
            by_cases hz : kappa = 0
            · simpa [hz] using (continuous_id : Continuous (fun t : ℝ => t))
            · simp only [hz, if_false]
              fun_prop
          simpa [phi] using ENNReal.tendsto_ofReal ((hc.tendsto 0).comp hd0)
        have hright : Tendsto (fun v => ENNReal.ofReal (Real.exp (kappa * countDist v u)) *
            Kc.val u A + ENNReal.ofReal ((1 - kappa) * phi kappa (countDist v u)))
            (𝓝 u) (𝓝 (Kc.val u A)) := by
          have hp := ENNReal.Tendsto.mul hcoef (Or.inl one_ne_zero)
            (tendsto_const_nhds (x := Kc.val u A)) (Or.inr (by simp))
          simpa using hp.add hbias
        change limsup (fun v : CountSpace k => Kc.val v A) (𝓝 u) ≤ Kc.val u A
        have hb : IsBoundedUnder (· ≥ ·) (𝓝 u) (fun v : CountSpace k => Kc.val v A) :=
          ⟨0, Eventually.of_forall (fun _ => bot_le)⟩
        have hle := limsup_le_limsup (Eventually.of_forall (fun v => hKpriv v u A hA.measurableSet))
          hb.isCoboundedUnder_flip ⟨⊤, Eventually.of_forall (fun _ => le_top)⟩
        simpa only [hright.limsup_eq] using hle
      exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hlaw
    let Fb : BoundedContinuousFunction (CountSpace k) ℝ :=
      ⟨⟨F, hFc⟩, ⟨2 * ‖f‖, fun x y => by
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hFn x, hFn y])⟩⟩
    have hLim : (∫ z, f z ∂(muC h)) = ∫ a, F a ∂(nu h) :=
      hbindInt (nu h) Kc.val f (f.integrable (muC h))
    have hSeq (j : ℕ) : (∫ z, f z ∂(Measure.map co (muN (es j) h))) =
        ∫ y, (∫ z, f z ∂(Qker (es j) y)) ∂(iid (es j) h) := by
      letI : IsProbabilityMeasure (muN (es j) h) := hmuN _ _
      letI : IsProbabilityMeasure (Measure.map co (muN (es j) h)) :=
        Measure.isProbabilityMeasure_map hco.aemeasurable
      have hi := f.integrable (Measure.map co (muN (es j) h))
      rw [hQker] at hi ⊢
      exact hbindInt _ _ f hi
    have hin (j : ℕ) : (∫ a, F a ∂(input j)) = ∫ y, F (X (ns (es j)) y) ∂(iid (es j) h) :=
      integral_map (hmSample _ (X _)).aemeasurable hFc.measurable.aestronglyMeasurable
    have hErr : Tendsto (fun j => (∫ z, f z ∂(Measure.map co (muN (es j) h))) -
        (∫ a, F a ∂(input j))) atTop (𝓝 0) := by
      have hs (s : Finset (Fin k)) : Continuous (fun v : Fin k → ℝ => ∑ i ∈ s, v i) := by
        induction s using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous (fun _ : Fin k → ℝ => (0 : ℝ)))
        | insert i s hi ih => simpa only [Finset.sum_insert hi] using (continuous_apply i).add ih
      have hClosed : IsClosed {v : Fin k → ℝ | ∑ i : Fin k, v i = 0} :=
        isClosed_eq (hs Finset.univ) continuous_const
      letI : CompleteSpace (CountSpace k) := @IsClosed.completeSpace_coe (Fin k → ℝ) _ _ _ hClosed
      have htight := Statlib.StatFoundation.Convergence.isTightMeasureSet_range_toMeasure_of_tendsto_probabilityMeasure htInput
      apply Metric.tendsto_nhds.mpr
      intro η hη
      let b := 2 * ‖f‖
      have hb : 0 ≤ b := by dsimp [b]; positivity
      let ρ := η / 4 / (b + 1)
      have hρ : 0 < ρ := by dsimp [ρ]; positivity
      obtain ⟨C, hC, hTail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
        (ENNReal.ofReal ρ) (ENNReal.ofReal_pos.mpr hρ)
      filter_upwards [hKconv f f.continuous C hC (η / 2) (by positivity)] with j hj
      letI : IsProbabilityMeasure (iid (es j) h) := hiid j
      let U (y : Fin (ns (es j)) → Fin k) : ℝ := ∫ z, f z ∂(Qker (es j) y)
      let V (y : Fin (ns (es j)) → Fin k) : ℝ := F (X (ns (es j)) y)
      let S := X (ns (es j)) ⁻¹' C
      have hS : MeasurableSet S := hmSample _ (X _) hC.isClosed.measurableSet
      have hU (y : Fin (ns (es j)) → Fin k) : ‖U y‖ ≤ ‖f‖ := by
        let μ : Measure (OnePoint (Vec m)) := Qc (es j) (counts (ns (es j)) y)
        have hh := norm_integral_le_of_norm_le_const (μ := μ)
          (Eventually.of_forall f.norm_coe_le_norm)
        simpa [U, Qker, μ, Measure.real] using hh
      have hV (y : Fin (ns (es j)) → Fin k) : ‖V y‖ ≤ ‖f‖ := hFn _
      have hdiff (y : Fin (ns (es j)) → Fin k) : ‖U y - V y‖ ≤ b :=
        (norm_sub_le (U y) (V y)).trans (by rw [show b = ‖f‖ + ‖f‖ by dsimp [b]; ring]; exact add_le_add (hU y) (hV y))
      have hiU : Integrable U (iid (es j) h) :=
        Integrable.of_bound (hmSample _ U).aestronglyMeasurable ‖f‖ (Eventually.of_forall hU)
      have hiV : Integrable V (iid (es j) h) :=
        Integrable.of_bound (hmSample _ V).aestronglyMeasurable ‖f‖ (Eventually.of_forall hV)
      have ht : (iid (es j) h).real Sᶜ ≤ ρ := by
        have hcj : input j Cᶜ ≤ ENNReal.ofReal ρ := hTail _ ⟨j, rfl⟩
        change Measure.map (X (ns (es j))) (iid (es j) h) Cᶜ ≤ _ at hcj
        rw [Measure.map_apply (hmSample _ (X _)) hC.isClosed.measurableSet.compl,
          Set.preimage_compl] at hcj
        simpa [Measure.real_def, ENNReal.toReal_ofReal hρ.le, S] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcj
      have hgood : ‖∫ y in S, (U y - V y) ∂(iid (es j) h)‖ ≤ η / 2 := by
        have ha : ∀ᵐ y ∂((iid (es j) h).restrict S), ‖U y - V y‖ ≤ η / 2 := by
          filter_upwards [ae_restrict_mem (μ := iid (es j) h) hS] with y hy
          have hloc := hj (counts (ns (es j)) y) hy
          exact le_of_lt hloc
        have hi := norm_integral_le_of_norm_le_const ha
        rw [Measure.real_def, Measure.restrict_apply_univ] at hi
        exact hi.trans (mul_le_of_le_one_right (by positivity) (by
          simpa only [Measure.real_def] using (measureReal_le_one (μ := iid (es j) h) (s := S))))
      have hbad : ‖∫ y in Sᶜ, (U y - V y) ∂(iid (es j) h)‖ ≤ η / 4 := by
        have hi := norm_integral_le_of_norm_le_const (μ := (iid (es j) h).restrict Sᶜ)
          (Eventually.of_forall hdiff)
        rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def] at hi
        refine hi.trans ((mul_le_mul_of_nonneg_left ht hb).trans ?_)
        calc
          b * ρ ≤ (b + 1) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
          _ = η / 4 := by dsimp [ρ]; field_simp
      rw [hSeq, hin, Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
      change ‖(∫ y, U y ∂(iid (es j) h)) - ∫ y, V y ∂(iid (es j) h)‖ < η
      have hUV : Integrable (fun y => U y - V y) (iid (es j) h) := hiU.sub hiV
      rw [← integral_sub hiU hiV, ← integral_add_compl hS hUV]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hMain : Tendsto (fun j => ∫ a, F a ∂(input j)) atTop (𝓝 (∫ a, F a ∂(nu h))) :=
      (hstates h hh).2 Fb
    rw [hLim]
    simpa only [sub_add_cancel, zero_add] using hErr.add hMain
  let T : OnePoint (Vec m) → Vec m := OnePoint.rec (C := fun _ => Vec m) 0 id
  have hT : Measurable T := by
    intro A hA
    have hfin : MeasurableSet (co '' A) :=
      OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hA
    have heq : T ⁻¹' A = (co '' A) ∪ (if (0 : Vec m) ∈ A then {OnePoint.infty} else ∅) := by
      ext z
      induction z using OnePoint.rec with
      | infty =>
        change (0 : Vec m) ∈ A ↔ _
        rw [Set.mem_union, Set.mem_image]
        have hn : ¬ ∃ x ∈ A, co x = OnePoint.infty := by
          rintro ⟨x, _, hx⟩
          exact OnePoint.coe_ne_infty x hx
        by_cases hx : (0 : Vec m) ∈ A <;> simp [hx, hn]
      | coe x =>
        change x ∈ A ↔ _
        rw [Set.mem_union, Set.mem_image]
        have hfin' : (∃ a ∈ A, co a = (x : OnePoint (Vec m))) ↔ x ∈ A := by
          constructor
          · rintro ⟨a, ha, he⟩
            exact OnePoint.coe_injective he ▸ ha
          · intro hx
            exact ⟨x, hx, rfl⟩
        rw [hfin']
        by_cases hx : (0 : Vec m) ∈ A <;> simp [hx, OnePoint.coe_ne_infty]
    rw [heq]
    exact hfin.union (by split_ifs <;> simp)
  let K := Kc.val.map T
  have hK : profilePrivate kappa K := by
    refine ⟨Kernel.IsMarkovKernel.map _ hT, ?_⟩
    intro a b A hA
    change (Kc.val.map T) a A ≤ _ * (Kc.val.map T) b A + _
    rw [Kernel.map_apply _ hT, Kernel.map_apply _ hT,
      Measure.map_apply hT hA, Measure.map_apply hT hA]
    exact hKpriv a b _ (hT hA)
  apply le_trans (iInf_le _ ⟨K, hK⟩)
  apply iSup_le
  intro hh
  let muSeq (j : ℕ) : ProbabilityMeasure (Vec m) := ⟨muN (es j) hh.val, hmuN _ _⟩
  let mu : ProbabilityMeasure (OnePoint (Vec m)) := ⟨muC hh.val, hmuC _ hh.property⟩
  have hr : limsup (fun j => ∫⁻ z, loss W z (w (es j) hh.val) ∂(muSeq j : Measure (Vec m)))
      atTop ≤ L := by
    have heL : Tendsto (fun j => L + e (es j)) atTop (𝓝 L) := by
      simpa using (tendsto_const_nhds (x := L)).add (he0.comp hes.tendsto_atTop)
    rw [← heL.limsup_eq]
    have hb : IsBoundedUnder (· ≥ ·) atTop (fun j =>
        ∫⁻ z, loss W z (w (es j) hh.val) ∂(muSeq j : Measure (Vec m))) :=
      ⟨0, Eventually.of_forall (fun _ => bot_le)⟩
    exact limsup_le_limsup (Eventually.of_forall (fun j => hriskN (es j) hh.val hh.property))
      hb.isCoboundedUnder_flip ⟨⊤, Eventually.of_forall (fun _ => le_top)⟩
  have hbound := compactified_moving_center_risk_0d22b34a W hW muSeq mu
    (hweak hh.val hh.property) (fun j => w (es j) hh.val) (J hh.val)
    ((hw hh.val).comp hes.tendsto_atTop) L hL hr
  change (∫⁻ a, ∫⁻ z, loss W z (J hh.val) ∂(K a) ∂(nu hh.val)) ≤ L
  have hmap (a : CountSpace k) : K a = Measure.map T (Kc.val a) := Kernel.map_apply _ hT a
  simp_rw [hmap, lintegral_map (hlossMeas _) hT]
  have hmeas : Measurable (fun z => loss W (T z) (J hh.val)) := (hlossMeas _).comp hT
  rw [← Measure.lintegral_bind (m := nu hh.val) Kc.val.measurable.aemeasurable
    hmeas.aemeasurable]
  refine le_trans (lintegral_mono ?_) hbound
  intro z
  induction z using OnePoint.rec with
  | infty => exact le_top
  | coe x => exact le_rfl
  /- @proof-region region.root.376e32d3e712 end -/

end Statlib.Imported

