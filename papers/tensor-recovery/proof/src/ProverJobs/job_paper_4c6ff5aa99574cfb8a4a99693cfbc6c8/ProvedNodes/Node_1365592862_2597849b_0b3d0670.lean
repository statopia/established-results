import Statlib.StatFoundation.BasicAnalysis.ENNRealBridge
import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_1446365227_4cc805e2_bfa6f042
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_2244696043_1e8318ae_73a857ec
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_270265679_e16e47ef_e6fd2c05

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8



open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_1365592862_2597849b : ∀ (C1 K sigma : ℝ) (hC1 : 4 ≤ C1) (hK : 0 < K) (hsigma : 0 < sigma)
    (m : ℕ) (hm : 0 < m)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    (Omega : Type*) [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (c : Fin m → ℝ) (hc : c ≠ 0)
    (Z : Fin m → Omega → H)
    (hZmeas : ∀ i, Measurable (Z i))
    (hZindep : iIndepFun (fun i => Z i) mu)
    (hZint : ∀ i, Integrable (Z i) mu)
    (hZ2 : ∀ i, MemLp (Z i) 2 mu)
    (hZsq : ∀ i, Integrable (fun omega => ‖Z i omega‖ ^ 2) mu)
    (hZcenter : ∀ i, ∫ omega, Z i omega ∂mu = 0)
    (hZpsi : ∀ i, wobPsi1Norm (fun omega => ‖Z i omega‖) mu ≤ ENNReal.ofReal K)
    (hZsecond : ∀ i, ∫ omega, ‖Z i omega‖ ^ 2 ∂mu ≤ sigma ^ 2),
      ∀ x : ℝ, 0 < x →
        mu {omega | x ≤ ‖∑ i, c i • Z i omega‖} ≤
          ENNReal.ofReal (2 * Real.exp (-(x ^ 2 /
            (2 * ((sigma * wobCoeffL2 c) ^ 2
              + (32 * (K * wobEll C1 K sigma * wobCoeffLinf c)) * x))))) := by
  /- @proof-region region.target-node.session.9c8a53cbc07158ed begin -/
  intro C1 K sigma hC1 hK hsigma m hm H instNAG instIPS instMeasH instBorelH instCompleteH
    Omega instMeasOmega mu instProb c hc Z hZmeas hZindep hZint hZ2 hZsq hZcenter hZpsi hZsecond
    x hx
  have hXmeas : ∀ i : Fin m, Measurable (fun omega => c i • Z i omega) :=
    fun i => (hZmeas i).const_smul (c i)
  have hcne : ∃ i : Fin m, c i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hc (funext h)
  obtain ⟨i0, hi0⟩ := hcne
  have hsumpos : 0 < ∑ i, c i ^ 2 := by
    have h1 : c i0 ^ 2 ≤ ∑ i, c i ^ 2 :=
      Finset.single_le_sum (f := fun i => c i ^ 2) (fun i _ => sq_nonneg (c i))
        (Finset.mem_univ i0)
    linarith [sq_pos_of_ne_zero hi0]
  have hL2pos : 0 < wobCoeffL2 c := Real.sqrt_pos.2 hsumpos
  have hLinfpos : 0 < wobCoeffLinf c := by
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hb : BddAbove (Set.range (fun i : Fin m => |c i|)) := (Set.finite_range _).bddAbove
    exact lt_of_lt_of_le (abs_pos.2 hi0) (le_ciSup hb i0)
  have hEllpos : 0 < wobEll C1 K sigma := by
    have hne : sigma ≠ 0 := ne_of_gt hsigma
    have hdef : wobEll C1 K sigma = 1 + wobLogPlus (C1 * K / sigma) := by
      simp only [wobEll, if_neg hne]
    rw [hdef]
    have h2 : (0:ℝ) ≤ wobLogPlus (C1 * K / sigma) := by
      simp only [wobLogPlus]
      exact le_max_right _ _
    linarith
  set A : ℝ := (sigma * wobCoeffL2 c) ^ 2 with hAdef
  set L : ℝ := 32 * (K * wobEll C1 K sigma * wobCoeffLinf c) with hLdef
  have hApos : 0 < A := by
    rw [hAdef]
    have h1 : 0 < sigma * wobCoeffL2 c := mul_pos hsigma hL2pos
    nlinarith [mul_pos h1 h1]
  have hLpos : 0 < L := by
    rw [hLdef]
    have h1 : 0 < K * wobEll C1 K sigma * wobCoeffLinf c :=
      mul_pos (mul_pos hK hEllpos) hLinfpos
    linarith
  have hcore :
      mu {omega | x ≤ ‖∑ i, c i • Z i omega‖} ≤
        ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (2 * (A + L * x))))) := by
    have hH2 : ∀ i : Fin m, (∫⁻ ω, ENNReal.ofReal (‖Z i ω‖ ^ 2) ∂mu) ≤ ENNReal.ofReal (sigma ^ 2) := by
      intro i
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hZsq i)
        (Filter.Eventually.of_forall fun ω => by positivity)]
      exact ENNReal.ofReal_le_ofReal (hZsecond i)
    have hscalar : ∀ i : Fin m,
        (∫⁻ ω, ENNReal.ofReal (Real.exp (‖Z i ω‖ / (2 * K))) ∂mu ≤ (2 : ℝ≥0∞)) ∧
        (∀ t : ℝ, 0 < t →
          mu {ω | t < ‖Z i ω‖} ≤ ENNReal.ofReal (2 * Real.exp (-(t / (2 * K))))) ∧
        (∀ q : ℕ, 2 ≤ q → ∫⁻ ω, ENNReal.ofReal (‖Z i ω‖ ^ q) ∂mu ≤
          ENNReal.ofReal ((q.factorial : ℝ) / 2 * sigma ^ 2 * (32 * K * wobEll C1 K sigma) ^ (q - 2))) := by
      intro i
      exact statopia_math_node_2244696043_1e8318ae mu (fun ω => ‖Z i ω‖) K sigma C1 hK hsigma hC1
        ((continuous_norm : Continuous (fun y : H => ‖y‖)).measurable.comp (hZmeas i))
        (fun ω => norm_nonneg (Z i ω))
        (hZpsi i) (hH2 i)
    have hmom : ∀ i : Fin m, ∀ q : ℕ, 2 ≤ q →
        ∫ ω, ‖Z i ω‖ ^ q ∂mu ≤
          (q.factorial : ℝ) / 2 * sigma ^ 2 * (32 * K * wobEll C1 K sigma) ^ (q - 2) := by
      intro i q hq
      have hmeas : Measurable fun ω => ‖Z i ω‖ :=
        (continuous_norm : Continuous (fun y : H => ‖y‖)).measurable.comp (hZmeas i)
      have hnn : ∀ ω, (0:ℝ) ≤ ‖Z i ω‖ ^ q := fun ω => by positivity
      have hlt := (hscalar i).2.2 q hq
      have hmeasq : Measurable fun ω => ‖Z i ω‖ ^ q :=
        ((continuous_pow q : Continuous fun y : ℝ => y ^ q)).measurable.comp hmeas
      have has : AEStronglyMeasurable (fun ω => ‖Z i ω‖ ^ q) mu :=
        aestronglyMeasurable_iff_aemeasurable.mpr hmeasq.aemeasurable
      have hne : (∫⁻ ω, ENNReal.ofReal (‖Z i ω‖ ^ q) ∂mu) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlt
      have hInt : Integrable (fun ω => ‖Z i ω‖ ^ q) mu := by
        rw [← MeasureTheory.lintegral_ofReal_ne_top_iff_integrable has
          (Filter.Eventually.of_forall hnn)]
        exact hne
      have hbr :=
        Statlib.StatFoundation.BasicAnalysis.ENNRealBridge.lintegral_toReal_eq_integral_of_nonneg
          (μ := mu) (f := fun ω => ‖Z i ω‖ ^ q) (Filter.Eventually.of_forall hnn) hInt
      have hto : (∫⁻ ω, ENNReal.ofReal (‖Z i ω‖ ^ q) ∂mu).toReal ≤
          (q.factorial : ℝ) / 2 * sigma ^ 2 * (32 * K * wobEll C1 K sigma) ^ (q - 2) := by
        calc (∫⁻ ω, ENNReal.ofReal (‖Z i ω‖ ^ q) ∂mu).toReal
            ≤ (ENNReal.ofReal
                ((q.factorial : ℝ) / 2 * sigma ^ 2 *
                  (32 * K * wobEll C1 K sigma) ^ (q - 2))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt
          _ = (q.factorial : ℝ) / 2 * sigma ^ 2 * (32 * K * wobEll C1 K sigma) ^ (q - 2) :=
              ENNReal.toReal_ofReal (by positivity)
      rw [hbr] at hto
      exact hto
    have hIntq : ∀ (i : Fin m) (q : ℕ), 2 ≤ q → Integrable (fun ω => ‖Z i ω‖ ^ q) mu := by
      intro i q hq
      have hmeas : Measurable fun ω => ‖Z i ω‖ :=
        (continuous_norm : Continuous (fun y : H => ‖y‖)).measurable.comp (hZmeas i)
      have hmeasq : Measurable fun ω => ‖Z i ω‖ ^ q :=
        ((continuous_pow q : Continuous fun y : ℝ => y ^ q)).measurable.comp hmeas
      have has : AEStronglyMeasurable (fun ω => ‖Z i ω‖ ^ q) mu :=
        aestronglyMeasurable_iff_aemeasurable.mpr hmeasq.aemeasurable
      have hnn : ∀ ω, (0:ℝ) ≤ ‖Z i ω‖ ^ q := fun ω => by positivity
      have hlt := (hscalar i).2.2 q hq
      have hne : (∫⁻ ω, ENNReal.ofReal (‖Z i ω‖ ^ q) ∂mu) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlt
      rw [← MeasureTheory.lintegral_ofReal_ne_top_iff_integrable has
        (Filter.Eventually.of_forall hnn)]
      exact hne
    have hL2sq : (wobCoeffL2 c) ^ 2 = ∑ i : Fin m, c i ^ 2 := Real.sq_sqrt (le_of_lt hsumpos)
    have hcoef : ∀ q : ℕ, 2 ≤ q →
        ∑ i : Fin m, |c i| ^ q ≤ (∑ i : Fin m, c i ^ 2) * wobCoeffLinf c ^ (q - 2) := by
      intro q hq
      have hterm : ∀ i : Fin m, |c i| ^ q ≤ c i ^ 2 * wobCoeffLinf c ^ (q - 2) := by
        intro i
        have hle : |c i| ≤ wobCoeffLinf c := by
          haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
          have hb : BddAbove (Set.range (fun i : Fin m => |c i|)) := (Set.finite_range _).bddAbove
          exact le_ciSup hb i
        have hsplit : |c i| ^ q = |c i| ^ 2 * |c i| ^ (q - 2) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hsplit, sq_abs]
        have hpow : |c i| ^ (q - 2) ≤ wobCoeffLinf c ^ (q - 2) := by
          gcongr
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      calc ∑ i : Fin m, |c i| ^ q
          ≤ ∑ i : Fin m, c i ^ 2 * wobCoeffLinf c ^ (q - 2) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin m, c i ^ 2) * wobCoeffLinf c ^ (q - 2) :=
            (Finset.sum_mul (s := Finset.univ) (f := fun i : Fin m => c i ^ 2)
              (a := wobCoeffLinf c ^ (q - 2))).symm
    have hsumq : ∀ q : ℕ, 2 ≤ q →
        ∑ i : Fin m, ∫ ω, ‖c i • Z i ω‖ ^ q ∂mu ≤ (q.factorial : ℝ) / 2 * A * L ^ (q - 2) := by
      intro q hq
      have hstep : ∀ i : Fin m,
          ∫ ω, ‖c i • Z i ω‖ ^ q ∂mu = |c i| ^ q * ∫ ω, ‖Z i ω‖ ^ q ∂mu := by
        intro i
        have h := MeasureTheory.Integrable.integral_smul (μ := mu)
          (f := fun ω => ‖Z i ω‖ ^ q) (|c i| ^ q) (hIntq i q hq)
        simp only [smul_eq_mul] at h
        calc ∫ ω, ‖c i • Z i ω‖ ^ q ∂mu
            = ∫ ω, |c i| ^ q * ‖Z i ω‖ ^ q ∂mu := by
              simp only [norm_smul, Real.norm_eq_abs, mul_pow]
          _ = |c i| ^ q * ∫ ω, ‖Z i ω‖ ^ q ∂mu := h
      have hbound : ∀ i : Fin m,
          ∫ ω, ‖c i • Z i ω‖ ^ q ∂mu
            ≤ |c i| ^ q * ((q.factorial : ℝ) / 2 * sigma ^ 2 *
                (32 * K * wobEll C1 K sigma) ^ (q - 2)) := by
        intro i
        rw [hstep i]
        exact mul_le_mul_of_nonneg_left (hmom i q hq) (by positivity)
      have hFnn : (0:ℝ) ≤ (q.factorial : ℝ) / 2 * sigma ^ 2 *
          (32 * K * wobEll C1 K sigma) ^ (q - 2) := by positivity
      have hAeq : A = sigma ^ 2 * (∑ i : Fin m, c i ^ 2) := by
        rw [hAdef, mul_pow, hL2sq]
      have hKeq : (32 * K * wobEll C1 K sigma) * wobCoeffLinf c = L := by
        rw [hLdef]
        ring
      have hpowmul : ((32 * K * wobEll C1 K sigma) * wobCoeffLinf c) ^ (q - 2) =
          (32 * K * wobEll C1 K sigma) ^ (q - 2) * wobCoeffLinf c ^ (q - 2) :=
        mul_pow _ _ _
      have hsum1 : ∑ i : Fin m, ∫ ω, ‖c i • Z i ω‖ ^ q ∂mu
          ≤ (∑ i : Fin m, |c i| ^ q) * ((q.factorial : ℝ) / 2 * sigma ^ 2 *
              (32 * K * wobEll C1 K sigma) ^ (q - 2)) := by
        calc ∑ i : Fin m, ∫ ω, ‖c i • Z i ω‖ ^ q ∂mu
            ≤ ∑ i : Fin m, |c i| ^ q * ((q.factorial : ℝ) / 2 * sigma ^ 2 *
                (32 * K * wobEll C1 K sigma) ^ (q - 2)) :=
              Finset.sum_le_sum fun i _ => hbound i
          _ = (∑ i : Fin m, |c i| ^ q) * ((q.factorial : ℝ) / 2 * sigma ^ 2 *
                (32 * K * wobEll C1 K sigma) ^ (q - 2)) :=
              (Finset.sum_mul (s := Finset.univ) (f := fun i : Fin m => |c i| ^ q)
                (a := (q.factorial : ℝ) / 2 * sigma ^ 2 *
                  (32 * K * wobEll C1 K sigma) ^ (q - 2))).symm
      have hsum2 : (∑ i : Fin m, |c i| ^ q) * ((q.factorial : ℝ) / 2 * sigma ^ 2 *
            (32 * K * wobEll C1 K sigma) ^ (q - 2))
          ≤ ((∑ i : Fin m, c i ^ 2) * wobCoeffLinf c ^ (q - 2)) *
            ((q.factorial : ℝ) / 2 * sigma ^ 2 * (32 * K * wobEll C1 K sigma) ^ (q - 2)) :=
        mul_le_mul_of_nonneg_right (hcoef q hq) hFnn
      have hsum3 : ((∑ i : Fin m, c i ^ 2) * wobCoeffLinf c ^ (q - 2)) *
            ((q.factorial : ℝ) / 2 * sigma ^ 2 * (32 * K * wobEll C1 K sigma) ^ (q - 2))
          = (q.factorial : ℝ) / 2 * A * L ^ (q - 2) := by
        rw [hAeq, ← hKeq, hpowmul]
        ring
      exact le_trans hsum1 (le_trans hsum2 (le_of_eq hsum3))
    have hXcenter : ∀ i : Fin m, ∫ ω, c i • Z i ω ∂mu = 0 := by
      intro i
      have h := MeasureTheory.Integrable.integral_smul (μ := mu) (f := Z i) (c i) (hZint i)
      rw [h, hZcenter i, smul_zero]
    have hXindep : iIndepFun (fun i ω => c i • Z i ω) mu := by
      have hg : ∀ i : Fin m, Measurable (fun z : H => c i • z) :=
        fun i => (continuous_const_smul (c i)).measurable
      have h := hZindep.comp (fun i (z : H) => c i • z) hg
      simpa only [Function.comp_def] using h
    have hterm_aesm : ∀ i : Fin m, AEStronglyMeasurable (fun ω => c i • Z i ω) mu :=
      fun i => MeasureTheory.AEStronglyMeasurable.const_smul'
        (hZ2 i).aestronglyMeasurable (c i)
    have hsum_aesm : AEStronglyMeasurable (fun ω => ∑ i : Fin m, c i • Z i ω) mu := by
      have hfin : ∀ s : Finset (Fin m),
          AEStronglyMeasurable (fun ω => s.sum (fun i => c i • Z i ω)) mu := by
        intro s
        induction s using Finset.induction with
        | empty =>
            simpa using
              (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Omega => (0 : H)) mu)
        | insert a s ha ih =>
            have hins : (fun ω => (insert a s).sum (fun i => c i • Z i ω))
                = fun ω => c a • Z a ω + s.sum (fun i => c i • Z i ω) := by
              funext ω
              exact Finset.sum_insert ha
            rw [hins]
            simpa only [Pi.add_apply] using (hterm_aesm a).add ih
      simpa using hfin Finset.univ
    have hSmeas : AEMeasurable (fun ω => ‖∑ i : Fin m, c i • Z i ω‖) mu :=
      hsum_aesm.norm.aemeasurable
    have hint : ∀ i : Fin m, Integrable (fun ω => c i • Z i ω) mu := by
      intro i
      have hmem : MemLp (fun ω => c i • Z i ω) 1 mu :=
        MeasureTheory.MemLp.mono_exponent (MeasureTheory.MemLp.const_smul (hZ2 i) (c i))
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      exact MeasureTheory.memLp_one_iff_integrable.mp hmem
    have h1den : (0:ℝ) < A + L * x := by
      have hP : (0:ℝ) < L * x := mul_pos hLpos hx
      linarith
    set lam : ℝ := x / (A + L * x) with hlamdef
    have hlampos : 0 < lam := by
      rw [hlamdef]
      exact div_pos hx h1den
    have hden : 1 - lam * L = A / (A + L * x) := by
      rw [hlamdef]
      have hne : A + L * x ≠ 0 := ne_of_gt h1den
      field_simp
      ring
    have hlamL : lam * L < 1 := by
      have hpos : 0 < 1 - lam * L := by
        rw [hden]
        exact div_pos hApos h1den
      linarith
    have hmomFin : ∀ (i : Fin m) (q : ℕ), 2 ≤ q →
        Integrable (fun ω => ‖c i • Z i ω‖ ^ q) mu := by
      intro i q hq
      have hstep : (fun ω => ‖c i • Z i ω‖ ^ q) = fun ω => |c i| ^ q * ‖Z i ω‖ ^ q := by
        funext ω
        simp only [norm_smul, Real.norm_eq_abs, mul_pow]
      rw [hstep]
      exact MeasureTheory.Integrable.const_mul (hIntq i q hq) (|c i| ^ q)
    have hmgf := statopia_math_node_270265679_e16e47ef H Omega mu m hm
      (fun i ω => c i • Z i ω) A L hApos hLpos hXmeas hXindep hint hXcenter hmomFin hsumq
      lam hlampos hlamL
    have hE : lam ^ 2 * A / (2 * (1 - lam * L)) = x ^ 2 / (2 * (A + L * x)) := by
      rw [hden, hlamdef]
      field_simp
    have hexp : lam ^ 2 * A / (2 * (1 - lam * L)) - lam * x = -(x ^ 2 / (2 * (A + L * x))) := by
      rw [hE, hlamdef]
      field_simp
      ring
    have hquot : 2 * Real.exp (lam ^ 2 * A / (2 * (1 - lam * L))) / Real.exp (lam * x)
        = 2 * Real.exp (-(x ^ 2 / (2 * (A + L * x)))) := by
      rw [mul_div_assoc, ← Real.exp_sub, hexp]
    have hsub : {ω | x ≤ ‖∑ i : Fin m, c i • Z i ω‖} ⊆
        {ω | ENNReal.ofReal (Real.exp (lam * x)) ≤
          ENNReal.ofReal (Real.exp (lam * ‖∑ i : Fin m, c i • Z i ω‖))} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω (le_of_lt hlampos)))
    have hexpmeas : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (lam * y)) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))
    have hfm : AEMeasurable
        (fun ω => ENNReal.ofReal (Real.exp (lam * ‖∑ i : Fin m, c i • Z i ω‖))) mu := by
      simpa only [Function.comp_def] using hexpmeas.comp_aemeasurable hSmeas
    have hε0 : ENNReal.ofReal (Real.exp (lam * x)) ≠ 0 :=
      ne_of_gt ((ENNReal.ofReal_pos).2 (Real.exp_pos (lam * x)))
    have hεtop : ENNReal.ofReal (Real.exp (lam * x)) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc mu {ω | x ≤ ‖∑ i : Fin m, c i • Z i ω‖}
        ≤ mu {ω | ENNReal.ofReal (Real.exp (lam * x)) ≤
            ENNReal.ofReal (Real.exp (lam * ‖∑ i : Fin m, c i • Z i ω‖))} := measure_mono hsub
      _ ≤ (∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ‖∑ i : Fin m, c i • Z i ω‖)) ∂mu) /
            ENNReal.ofReal (Real.exp (lam * x)) :=
          MeasureTheory.meas_ge_le_lintegral_div hfm hε0 hεtop
      _ ≤ ENNReal.ofReal (2 * Real.exp (lam ^ 2 * A / (2 * (1 - lam * L)))) /
            ENNReal.ofReal (Real.exp (lam * x)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_right' hmgf _
      _ = ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (2 * (A + L * x))))) := by
          rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos (lam * x)), hquot]
  exact hcore
  /- @proof-region region.target-node.session.9c8a53cbc07158ed end -/

end Statlib.Imported
end

