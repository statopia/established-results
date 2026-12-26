import Lean
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.Vocabulary
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.Base
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.ExternalNodes.Node_46c2d163a1254feca8cb
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.ExternalNodes.Node_4e38c0b212aeaf238af1

namespace PaperProofTasks.job_099925c1_5dbe_4a98_9581_06e544a15ec2


open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_099925c1_5dbe_4a98_9581_06e544a15ec2.Statlib.Imported

open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem level_failure_probability_bound_9a886fcd : ∀ (a : ℝ) (ha0 : 0 < a) (ha : a ≤ (1 : ℝ) / 192)
    (L : ℝ) (hL : 0 < L)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (c : ℝ) (hc : 8 ≤ c)
    (b : ℝ) (hb : 0 < b)
    (hb_furnished : b = Classical.choose
      (PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.paper_69a0ee5d99834c55ace141d18e44b847
        a ha0 ha L hL sigma hsigma c (by linarith : (3 : ℝ) ≤ c / 2 - 1))),
    ∀ (p : ℕ) (chi : Set (Fin p → ℝ)) (hchi : MeasurableSet chi)
      (μ : Measure (Covariate p chi)) (hμ : IsProbabilityMeasure μ)
      (F : Set (Func p chi)),
      (∀ f ∈ F, Measurable f) →
      (∀ f ∈ F, MemLp f 2 μ) →
      IsStarShaped F →
      BernsteinMoment μ L F →
      ∀ (d : ℝ), 0 < d → IsFiniteL2Diameter μ F d →
      ∀ (n : ℕ), 1 ≤ n → Even n →
      ∀ (eps : ℝ), 0 ≤ eps → eps ≤ (1 : ℝ) / 64 →
      ∀ (Nstar : ℕ), IsJStar μ F L sigma a c d n Nstar →
      ∀ (tree : PackingTree (Func p chi)),
        IsPackingTreeUpTo μ F d c Nstar tree →
      ∀ (est : ObsSample p chi n → Func p chi)
        (halg : IsAlgorithm2Output μ L sigma a c eps d Nstar tree est),
      ∀ (fstar : Func p chi), fstar ∈ F →
      ∀ (PxiX : Measure (ℝ × Covariate p chi)),
        IsAdmissibleNoiseLaw μ sigma PxiX →
      ∀ (Q : Measure (ObsSample p chi n × ObsSample p chi n)),
        IsStrongAdversary eps fstar PxiX Q →
      ∀ (j : ℕ), 2 ≤ j →
        j ≤ max 1 (((Finset.range (Nstar + 1)).filter
          (fun k : ℕ => 2 ≤ k ∧
            eps ≤ b * (deltaSeq d c k) ^ 2 / (L + sigma ^ 2))).sup
            (fun k : ℕ => k)) →
        Q.real {q : ObsSample p chi n × ObsSample p chi n |
          d / (2 : ℝ) ^ (j - 1) <
            l2Dist μ ((Classical.choose (halg q.2)) j) fstar}
          ≤ 8 * Real.exp (-((n : ℝ) * (etaSeq L sigma a c d j) ^ 2 / 2)) := by
  /- @proof-region region.target-node.session.5c4203dbe185cedf begin -/
  intro a ha0 ha L hL sigma hsigma c hc b hb hb_furnished
  intro p chi hchi μ hμ F hmeas hL2 hstar hbern
  intro d hd hdiam n hn hneven eps heps0 heps
  intro Nstar hJstar tree htree est halg
  intro fstar hfstar PxiX hPxiX Q hQ
  intro j hj2 hjle
  let sel : ObsSample p chi n → ℕ → Func p chi :=
    fun data k => Classical.choose (halg data) k
  let Ks : Finset ℕ := (Finset.range (Nstar + 1)).filter
    (fun k : ℕ => 2 ≤ k ∧
      eps ≤ b * (deltaSeq d c k) ^ 2 / (L + sigma ^ 2))
  have hj_sup : j ≤ Ks.sup (fun k : ℕ => k) := by
    have h := le_max_iff.mp hjle
    rcases h with h1 | h2
    · omega
    · exact h2
  have hex : ∃ k ∈ Ks, j ≤ k := by
    by_contra h
    push_neg at h
    have hle : Ks.sup (fun k : ℕ => k) ≤ j - 1 := by
      apply Finset.sup_le
      intro k hk
      have hkj : k < j := h k hk
      omega
    omega
  rcases hex with ⟨k0, hk0mem, hjk0⟩
  have hk0mem' := Finset.mem_filter.mp hk0mem
  have hk0range := Finset.mem_range.mp hk0mem'.1
  have hk0cond := hk0mem'.2
  have hk0N : k0 ≤ Nstar := by omega
  have hjN : j ≤ Nstar := le_trans hjk0 hk0N
  have hNge2 : 2 ≤ Nstar := le_trans hj2 hjN
  have hδmono : ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ j →
      deltaSeq d c k0 ≤ deltaSeq d c ℓ := by
    intro ℓ hℓ2 hℓj
    have hℓk : ℓ ≤ k0 := le_trans hℓj hjk0
    have hpow : (2 : ℝ) ^ (ℓ - 1) ≤ (2 : ℝ) ^ (k0 - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdenℓ : 0 < (2 : ℝ) ^ (ℓ - 1) := pow_pos (by norm_num) _
    have hcpos : 0 < c := by linarith
    unfold deltaSeq localScale
    have hinner : 2 * d / (2 : ℝ) ^ (k0 - 1) ≤
        2 * d / (2 : ℝ) ^ (ℓ - 1) := by
      exact div_le_div_of_nonneg_left (by positivity) hdenℓ hpow
    exact div_le_div_of_nonneg_right hinner hcpos.le
  have hcondℓ : ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ j →
      eps ≤ b * (deltaSeq d c ℓ) ^ 2 / (L + sigma ^ 2) := by
    intro ℓ hℓ2 hℓj
    have hδ := hδmono ℓ hℓ2 hℓj
    have hδ0 : 0 ≤ deltaSeq d c k0 := by
      unfold deltaSeq localScale
      positivity
    have hδsq : (deltaSeq d c k0) ^ 2 ≤ (deltaSeq d c ℓ) ^ 2 :=
      pow_le_pow_left₀ hδ0 hδ 2
    have hdenpos : 0 < L + sigma ^ 2 := by positivity
    have hmul : b * (deltaSeq d c k0) ^ 2 ≤ b * (deltaSeq d c ℓ) ^ 2 :=
      mul_le_mul_of_nonneg_left hδsq hb.le
    have hdiv := div_le_div_of_nonneg_right hmul hdenpos.le
    exact le_trans hk0cond.2 hdiv
  let treeExt :
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.PackingTree
        (PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.Func p chi) :=
    { root := tree.root
      level := tree.level
      offspring := tree.offspring
      nodeRank := tree.nodeRank }
  have htravExt : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ Nstar →
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.IsAlgorithm2TraversalUpTo
        μ L sigma a c eps d ℓ treeExt sel := by
    intro ℓ hℓ1 hℓN data
    have hspec := Classical.choose_spec (halg data)
    constructor
    · exact hspec.1
    · intro k hk1 hkℓ
      have hkN : k < Nstar := lt_of_lt_of_le hkℓ hℓN
      exact hspec.2.2 k hk1 hkN
  have htreeExtN :
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.IsPackingTreeUpTo
        μ F d c Nstar treeExt := by
    simpa [
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.IsPackingTreeUpTo,
      IsPackingTreeUpTo,
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.IsMaximalPacking,
      IsMaximalPacking,
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.maximalCoverage,
      maximalCoverage,
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.IsPackingIn,
      IsPackingIn,
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.IsPacking,
      IsPacking,
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.IsPreliminaryFamilies,
      IsPreliminaryFamilies,
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.prunedEdges,
      prunedEdges,
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.edgesChildren,
      edgesChildren,
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.survivingLevel,
      survivingLevel,
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.l2Dist,
      l2Dist,
      treeExt] using htree
  have htreeExt_ℓ : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ Nstar →
      PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.IsPackingTreeUpTo
        μ F d c ℓ treeExt := by
    intro ℓ hℓ1 hℓN
    have hfull := htreeExtN
    rw [PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.IsPackingTreeUpTo]
      at hfull ⊢
    rcases hfull with ⟨_, hroot, hlevel1, hnonempty, hinj, hlevel2, hlevel3, hchildren⟩
    refine ⟨hℓ1, hroot, hlevel1, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk1 hkℓ
      exact hnonempty k hk1 (le_trans hkℓ hℓN)
    · intro k hk1 hkℓ
      exact hinj k hk1 (le_trans hkℓ hℓN)
    · intro h2ℓ
      exact hlevel2 (le_trans h2ℓ hℓN)
    · intro k hk3 hkℓ
      exact hlevel3 k hk3 (le_trans hkℓ hℓN)
    · intro k hk1 hkℓ u hu
      exact hchildren k hk1 (lt_of_lt_of_le hkℓ hℓN) u hu
  have hdist_sq_le_L : ∀ f ∈ F, ∀ g ∈ F, (l2Dist μ f g) ^ 2 ≤ L := by
    intro f hf g hg
    let h : Covariate p chi → ℝ := fun x => f x - g x
    have hh2 : MemLp h 2 μ := (hL2 f hf).sub (hL2 g hg)
    have hint2 : Integrable (fun x => h x ^ 2) μ := hh2.integrable_sq
    have hint2_nonneg : 0 ≤ ∫ x, h x ^ 2 ∂μ :=
      MeasureTheory.integral_nonneg (fun x => sq_nonneg (h x))
    have hlin2 : ENNReal.ofReal (∫ x, h x ^ 2 ∂μ) =
        ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint2
        (Filter.Eventually.of_forall (fun x => sq_nonneg (h x)))
    have hbern4 := hbern 2 (by norm_num) f hf g hg
    have habs4 : ∀ z : ℝ, |z| ^ 4 = z ^ 4 := by
      intro z
      calc
        |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
        _ = (z ^ 2) ^ 2 := by rw [sq_abs]
        _ = z ^ 4 := by ring
    have hbern4' :
        (∫⁻ x, ENNReal.ofReal (h x ^ 4) ∂μ) ≤
          ENNReal.ofReal L * ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ := by
      simpa [h, habs4, Nat.factorial] using hbern4
    have hlin2_ne_top : (∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ) ≠ ⊤ := by
      rw [← hlin2]
      exact ENNReal.ofReal_ne_top
    have hmul_ne_top :
        ENNReal.ofReal L * (∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlin2_ne_top
    have hlin4_ne_top : (∫⁻ x, ENNReal.ofReal (h x ^ 4) ∂μ) ≠ ⊤ :=
      ne_top_of_le_ne_top hmul_ne_top hbern4'
    have hmeas_h : Measurable h := (hmeas f hf).sub (hmeas g hg)
    have hmeas_h2 : Measurable (fun x => h x * h x) := hmeas_h.mul hmeas_h
    have hmeas_h4 : Measurable (fun x => h x ^ 4) := by
      convert hmeas_h2.mul hmeas_h2 using 1
      ext x
      ring
    have hAEMeas4 : AEMeasurable (fun x => ENNReal.ofReal (h x ^ 4)) μ :=
      (ENNReal.measurable_ofReal.comp hmeas_h4).aemeasurable
    have hint4_toReal :=
      MeasureTheory.integrable_toReal_of_lintegral_ne_top hAEMeas4 hlin4_ne_top
    have hint4 : Integrable (fun x => h x ^ 4) μ := by
      convert hint4_toReal using 1
      ext x
      exact (ENNReal.toReal_ofReal (by positivity)).symm
    have hlin4 : ENNReal.ofReal (∫ x, h x ^ 4 ∂μ) =
        ∫⁻ x, ENNReal.ofReal (h x ^ 4) ∂μ :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint4
        (Filter.Eventually.of_forall (fun x => by positivity))
    have hBERN_REAL : (∫ x, h x ^ 4 ∂μ) ≤ L * (∫ x, h x ^ 2 ∂μ) := by
      rw [← hlin4, ← hlin2, ← ENNReal.ofReal_mul hL.le] at hbern4'
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.le hint2_nonneg)).mp hbern4'
    have hconv : ConvexOn ℝ Set.univ (fun y : ℝ => y ^ 2) := by
      unfold ConvexOn
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb hab
      simp only [smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_nonneg ha (show 0 ≤ 1 - a by linarith), sq_nonneg (x - y)]
    have hint4' : Integrable (fun x => (h x ^ 2) ^ 2) μ := by
      convert hint4 using 1
      ext x
      ring
    have hjensen :=
      Statlib.StatFoundation.Concentration.MomentType.jensen_inequality_prob
        μ (fun x => h x ^ 2) hint2 (fun y : ℝ => y ^ 2) hconv hint4'
    let Y : ℝ := ∫ x, h x ^ 2 ∂μ
    have hY2 : Y ^ 2 ≤ ∫ x, h x ^ 4 ∂μ := by
      have h_eq : (∫ x, (h x ^ 2) ^ 2 ∂μ) = ∫ x, h x ^ 4 ∂μ := by
        congr 1 with x
        ring
      rw [← h_eq]
      simpa [Y] using hjensen
    have hY_le_L : Y ≤ L := by
      have hsq : Y ^ 2 ≤ L * Y := le_trans hY2 hBERN_REAL
      rcases lt_or_eq_of_le hint2_nonneg with hYpos | hYzero
      · have hsq' : Y * Y ≤ L * Y := by simpa [pow_two] using hsq
        exact le_of_mul_le_mul_right hsq' hYpos
      · have hY0 : Y = 0 := by
          simpa [Y] using hYzero.symm
        rw [hY0]
        linarith
    have hl2sq : (l2Dist μ f g) ^ 2 = Y := by
      unfold l2Dist
      change (Real.sqrt ((∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ).toReal)) ^ 2 = Y
      rw [← hlin2]
      rw [ENNReal.toReal_ofReal hint2_nonneg]
      exact Real.sq_sqrt hint2_nonneg
    rw [hl2sq]
    exact hY_le_L
  have hd2_le_L : d ^ 2 ≤ L := by
    have hne : (pairwiseL2Distances μ F).Nonempty := by
      rcases hstar with ⟨fc, hfc, _⟩
      exact ⟨l2Dist μ fc fc, fc, hfc, fc, hfc, rfl⟩
    have hsup_le : sSup (pairwiseL2Distances μ F) ≤ Real.sqrt L := by
      apply csSup_le hne
      intro r hr
      rcases hr with ⟨f, hf, g, hg, rfl⟩
      exact Real.le_sqrt_of_sq_le (hdist_sq_le_L f hf g hg)
    have hd_le : d ≤ Real.sqrt L := by
      rw [hdiam.2.1]
      exact hsup_le
    have hsq := pow_le_pow_left₀ hd.le hd_le 2
    simpa [Real.sq_sqrt hL.le] using hsq
  have hcpos : 0 < c := by linarith
  have hdenpos : 0 < L + sigma ^ 2 := by positivity
  have hsqrtpos : 0 < Real.sqrt (a / (L + sigma ^ 2)) :=
    Real.sqrt_pos.mpr (div_pos ha0 hdenpos)
  have hdelta_anti : ∀ r s : ℕ, 1 ≤ r → r ≤ s →
      deltaSeq d c s ≤ deltaSeq d c r := by
    intro r s hr hrs
    have hpow : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ (s - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdenr : 0 < (2 : ℝ) ^ (r - 1) := pow_pos (by norm_num) _
    unfold deltaSeq localScale
    have hinner : 2 * d / (2 : ℝ) ^ (s - 1) ≤
        2 * d / (2 : ℝ) ^ (r - 1) :=
      div_le_div_of_nonneg_left (by positivity) hdenr hpow
    exact div_le_div_of_nonneg_right hinner hcpos.le
  have heta_pos : ∀ k : ℕ, 0 < etaSeq L sigma a c d k := by
    intro k
    unfold etaSeq deltaSeq localScale
    refine mul_pos hsqrtpos ?_
    refine div_pos ?_ hcpos
    exact div_pos (by positivity) (pow_pos (by norm_num) _)
  have heta_anti : ∀ r s : ℕ, 1 ≤ r → r ≤ s →
      etaSeq L sigma a c d s ≤ etaSeq L sigma a c d r := by
    intro r s hr hrs
    unfold etaSeq
    exact mul_le_mul_of_nonneg_left (hdelta_anti r s hr hrs) hsqrtpos.le
  have hJSC_N : JStarCondition μ F L sigma a c d n Nstar := by
    rcases hJstar.2.2 with hN1 | hNcond
    · omega
    · exact hNcond
  have hX_N_gt_log2 :
      Real.log 2 < (n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2 := by
    have hmax := hJSC_N.2
    have hlog : ((Real.log 2 : ℝ) : EReal) <
        (((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2 : ℝ) : EReal) :=
      lt_of_le_of_lt (le_max_right _ _) hmax
    exact EReal.coe_lt_coe_iff.mp hlog
  have hN_to_j_sq : (etaSeq L sigma a c d Nstar) ^ 2 ≤
      (etaSeq L sigma a c d j) ^ 2 := by
    have hle := heta_anti j Nstar (by omega) hjN
    exact pow_le_pow_left₀ (heta_pos Nstar).le hle 2
  have hX_j_ge_N :
      (n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2 ≤
        (n : ℝ) * (etaSeq L sigma a c d j) ^ 2 :=
    mul_le_mul_of_nonneg_left hN_to_j_sq (Nat.cast_nonneg n)
  have hX_j_gt_log2 :
      Real.log 2 < (n : ℝ) * (etaSeq L sigma a c d j) ^ 2 :=
    lt_of_lt_of_le hX_N_gt_log2 hX_j_ge_N
  have hδ2 : deltaSeq d c 2 = d / c := by
    unfold deltaSeq localScale
    norm_num
  have heta2_sq :
      (etaSeq L sigma a c d 2) ^ 2 =
        a / (L + sigma ^ 2) * (d / c) ^ 2 := by
    unfold etaSeq
    rw [mul_pow, Real.sq_sqrt (div_nonneg ha0.le hdenpos.le), hδ2]
  have hratio_le_one : d ^ 2 / (L + sigma ^ 2) ≤ 1 := by
    rw [div_le_one hdenpos]
    have hsig2 : 0 < sigma ^ 2 := sq_pos_of_pos hsigma
    linarith
  have heta2_sq_le_ratio :
      (etaSeq L sigma a c d 2) ^ 2 ≤ a / c ^ 2 := by
    rw [heta2_sq]
    have hc2pos : 0 < c ^ 2 := sq_pos_of_pos hcpos
    have hrewrite : a / (L + sigma ^ 2) * (d / c) ^ 2 =
        (a / c ^ 2) * (d ^ 2 / (L + sigma ^ 2)) := by
      field_simp [hdenpos.ne', hcpos.ne']
    rw [hrewrite]
    exact mul_le_of_le_one_right (div_nonneg ha0.le hc2pos.le) hratio_le_one
  have heta2_sq_le_const :
      (etaSeq L sigma a c d 2) ^ 2 ≤ (1 : ℝ) / 12288 := by
    refine le_trans heta2_sq_le_ratio ?_
    have hc2pos : 0 < c ^ 2 := sq_pos_of_pos hcpos
    have hc2_ge : (64 : ℝ) ≤ c ^ 2 := by nlinarith [hc]
    calc
      a / c ^ 2 ≤ (1 / 192) / c ^ 2 :=
        div_le_div_of_nonneg_right ha hc2pos.le
      _ ≤ (1 / 192) / 64 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hc2_ge
      _ = (1 : ℝ) / 12288 := by norm_num
  have hX2_gt_log2 :
      Real.log 2 < (n : ℝ) * (etaSeq L sigma a c d 2) ^ 2 := by
    have hle := heta_anti 2 Nstar (by omega) hNge2
    have hle_sq := pow_le_pow_left₀ (heta_pos Nstar).le hle 2
    have hX := mul_le_mul_of_nonneg_left hle_sq (Nat.cast_nonneg n)
    exact lt_of_lt_of_le hX_N_gt_log2 (by
      exact hX)
  have hn_gt : (12288 : ℝ) * Real.log 2 < (n : ℝ) := by
    have hmul_le : (n : ℝ) * (etaSeq L sigma a c d 2) ^ 2 ≤
        (n : ℝ) * ((1 : ℝ) / 12288) :=
      mul_le_mul_of_nonneg_left heta2_sq_le_const (Nat.cast_nonneg n)
    have hlt : Real.log 2 < (n : ℝ) / 12288 := by
      calc
        Real.log 2 < (n : ℝ) * (etaSeq L sigma a c d 2) ^ 2 := hX2_gt_log2
        _ ≤ (n : ℝ) * ((1 : ℝ) / 12288) := hmul_le
        _ = (n : ℝ) / 12288 := by ring
    nlinarith
  have hnpos_real : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog8 : Real.log (4 / ((1 : ℝ) / 2)) = 3 * Real.log 2 := by
    norm_num
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hzeta_bound :
      8 * eps + 24 * Real.log (4 / ((1 : ℝ) / 2)) / (n : ℝ) < 1 / 4 := by
    have hterm : 24 * Real.log (4 / ((1 : ℝ) / 2)) / (n : ℝ) < 1 / 8 := by
      rw [hlog8, div_lt_iff₀ hnpos_real]
      nlinarith
    have h8eps : 8 * eps ≤ 1 / 8 := by nlinarith
    linarith
  have hrho_exp :
      Real.exp (-(n : ℝ) / 2) / 4 ≤ (1 : ℝ) / 2 := by
    have hexppos := Real.exp_pos (-(n : ℝ) / 2)
    have hneg : -(n : ℝ) / 2 ≤ 0 := by nlinarith
    have hexp_le : Real.exp (-(n : ℝ) / 2) ≤ 1 := by
      simpa using (Real.exp_le_exp.mpr hneg)
    linarith
  have hM_mono : ∀ r s : ℕ, 1 ≤ r → r ≤ s →
      LocalPackingNumber μ F (localScale d r) (2 * c) ≤
        LocalPackingNumber μ F (localScale d s) (2 * c) := by
    intro r s hr hrs
    have hscale_pos : ∀ k : ℕ, 0 < localScale d k := by
      intro k
      unfold localScale
      positivity
    have hpow : (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ (s - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdenr : 0 < (2 : ℝ) ^ (r - 1) := pow_pos (by norm_num) _
    have hscale_le : localScale d s ≤ localScale d r := by
      unfold localScale
      exact div_le_div_of_nonneg_left (by positivity) hdenr hpow
    exact ext_lemma_1_4_from_prasadan_and_neykov_2026_4e38c0b2
      p chi hchi μ hμ F hmeas hL2 hstar (2 * c) (by linarith)
      (localScale d s) (localScale d r) (hscale_pos s) hscale_le
  let MN : ENNReal := LocalPackingNumber μ F (localScale d Nstar) (2 * c)
  have hMN_lt :
      (4 : EReal) * ENNReal.log MN <
        (((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2 : ℝ) : EReal) :=
    lt_of_le_of_lt (le_max_left _ _) hJSC_N.2
  have hMN_ne_top : MN ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.log_top] at hMN_lt
    have hmul : (4 : EReal) * ⊤ = ⊤ :=
      EReal.mul_top_of_pos (by norm_num : (0 : EReal) < 4)
    rw [hmul] at hMN_lt
    exact (not_lt_of_ge (le_top :
      (((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2 : ℝ) : EReal) ≤ ⊤)) hMN_lt
  have hMN_bound : MN ^ 2 ≤
      ENNReal.ofReal
        (Real.exp (((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2) / 2)) := by
    by_cases hzero : MN = 0
    · rw [hzero]
      simp
    · have hrpos : 0 < MN.toReal := ENNReal.toReal_pos hzero hMN_ne_top
      let r : ℝ := MN.toReal
      have hr_pos : 0 < r := hrpos
      have hr_nonneg : 0 ≤ r := hr_pos.le
      have hMN_eq : MN = ENNReal.ofReal r :=
        (ENNReal.ofReal_toReal hMN_ne_top).symm
      have hlog_eq : ENNReal.log MN = ((Real.log r : ℝ) : EReal) := by
        rw [hMN_eq, ENNReal.log_ofReal]
        simp [not_le.mpr hr_pos]
      have hlog_er : (4 : EReal) * ((Real.log r : ℝ) : EReal) <
          (((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2 : ℝ) : EReal) := by
        simpa [hlog_eq] using hMN_lt
      have hlog_real :
          (4 : ℝ) * Real.log r <
            (n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2 := by
        have h' : (((4 : ℝ) * Real.log r : ℝ) : EReal) <
            (((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2 : ℝ) : EReal) := by
          simpa using hlog_er
        exact EReal.coe_lt_coe_iff.mp h'
      have hlog_lt :
          Real.log r <
            ((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2) / 4 := by
        nlinarith
      have hr_lt_exp :
          r < Real.exp (((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2) / 4) := by
        have := Real.exp_lt_exp.mpr hlog_lt
        simpa [Real.exp_log hr_pos] using this
      have hr_sq_le :
          r ^ 2 ≤
            Real.exp (((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2) / 2) := by
        have hsq := pow_le_pow_left₀ hr_nonneg hr_lt_exp.le 2
        have hexp_sq :
            (Real.exp (((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2) / 4)) ^ 2 =
              Real.exp (((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2) / 2) := by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring
        simpa [hexp_sq] using hsq
      have hsq_eq : (ENNReal.ofReal r) ^ 2 = ENNReal.ofReal (r ^ 2) := by
        conv_lhs => rw [pow_two]
        rw [← ENNReal.ofReal_mul hr_nonneg]
        congr 1
        ring
      calc
        MN ^ 2 = (ENNReal.ofReal r) ^ 2 := by rw [hMN_eq]
        _ = ENNReal.ofReal (r ^ 2) := hsq_eq
        _ ≤ ENNReal.ofReal
              (Real.exp (((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2) / 2)) :=
          ENNReal.ofReal_le_ofReal hr_sq_le
  let Mj : ENNReal := LocalPackingNumber μ F (localScale d j) (2 * c)
  have hMj_le_MN : Mj ≤ MN := hM_mono j Nstar (by omega) hjN
  have hMj_bound : Mj ^ 2 ≤
      ENNReal.ofReal
        (Real.exp (((n : ℝ) * (etaSeq L sigma a c d j) ^ 2) / 2)) := by
    have hsq_le : Mj ^ 2 ≤ MN ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_le_mul hMj_le_MN hMj_le_MN (zero_le _) (zero_le _)
    have hexp_le :
        Real.exp (((n : ℝ) * (etaSeq L sigma a c d Nstar) ^ 2) / 2) ≤
          Real.exp (((n : ℝ) * (etaSeq L sigma a c d j) ^ 2) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    exact le_trans hsq_le (le_trans hMN_bound (ENNReal.ofReal_le_ofReal hexp_le))
  let A : ℕ → Set (ObsSample p chi n) := fun k =>
    {s | d / (2 : ℝ) ^ (k - 1) < l2Dist μ (sel s k) fstar}
  have hdist_le_d : ∀ f ∈ F, ∀ g ∈ F, l2Dist μ f g ≤ d := by
    intro f hf g hg
    rw [hdiam.2.1]
    exact le_csSup hdiam.1 ⟨f, hf, g, hg, rfl⟩
  have hA1_empty : ∀ s : ObsSample p chi n, s ∉ A 1 := by
    intro s hs
    have hsel1 : sel s 1 = tree.root :=
      (Classical.choose_spec (halg s)).1
    have hroot : tree.root ∈ F := htree.2.1
    have hle : l2Dist μ (sel s 1) fstar ≤ d := by
      rw [hsel1]
      exact hdist_le_d tree.root hroot fstar hfstar
    have hgt : d < l2Dist μ (sel s 1) fstar := by
      simpa [A] using hs
    linarith
  have hpeel : ∀ m : ℕ, 2 ≤ m → ∀ s : ObsSample p chi n, s ∈ A m →
      ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ℓ ≤ m ∧ s ∉ A (ℓ - 1) ∧ s ∈ A ℓ := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro s hs
      by_cases hm2 : 2 ≤ m
      · by_cases hprev : s ∈ A m
        · obtain ⟨ℓ, hℓ2, hℓm, hℓnot, hℓin⟩ := ih hm2 s hprev
          exact ⟨ℓ, hℓ2, by omega, hℓnot, hℓin⟩
        · exact ⟨m + 1, by omega, le_rfl, hprev, hs⟩
      · have hm1 : m = 1 := by omega
        subst hm1
        exact ⟨2, by norm_num, le_rfl, by simpa using hA1_empty s, hs⟩
  have hpaper_exists :=
    PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.paper_69a0ee5d99834c55ace141d18e44b847
      a ha0 ha L hL sigma hsigma c (by linarith : (3 : ℝ) ≤ c / 2 - 1)
  have hb_spec := Classical.choose_spec hpaper_exists
  have hone : ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ j →
      Q.real {q : ObsSample p chi n × ObsSample p chi n |
        q.2 ∉ A (ℓ - 1) ∧ q.2 ∈ A ℓ} ≤
        4 * (LocalPackingNumber μ F (localScale d ℓ) (2 * c)).toReal ^ 2 *
          Real.exp (-((n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2)) := by
    intro ℓ hℓ2 hℓj
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, ℓ = r + 2 := ⟨ℓ - 2, by omega⟩
    have hℓ1 : 1 ≤ r + 2 := by omega
    have hℓN : r + 2 ≤ Nstar := le_trans hℓj hjN
    have hcond_choose :
        eps ≤ (Classical.choose hpaper_exists) * (deltaSeq d c (r + 2)) ^ 2 /
          (L + sigma ^ 2) := by
      simpa [hb_furnished] using hcondℓ (r + 2) (by omega) hℓj
    have h_ext := hb_spec.2
      p chi hchi μ hμ F
      (fun f hf => ⟨hmeas f hf, hL2 f hf⟩)
      hstar hbern
      d hdiam n hn hneven eps heps0 heps
      (1 / 2) (by norm_num) (by norm_num) hrho_exp hzeta_bound
      (r + 2) hℓ1 treeExt (htreeExt_ℓ (r + 2) hℓ1 hℓN)
      sel (htravExt (r + 2) hℓ1 hℓN)
      fstar hfstar PxiX hPxiX Q hQ hcond_choose
    have h_ext_local :
        Q {q : ObsSample p chi n × ObsSample p chi n |
          q.2 ∉ A (r + 2 - 1) ∧ q.2 ∈ A (r + 2)} ≤
          4 * (LocalPackingNumber μ F (localScale d (r + 2)) (2 * c)) ^ 2 *
            ENNReal.ofReal
              (Real.exp (-((n : ℝ) * (etaSeq L sigma a c d (r + 2)) ^ 2))) := by
      simpa [A, sel,
        PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.failureEvent]
        using h_ext
    let Mℓ : ENNReal := LocalPackingNumber μ F (localScale d (r + 2)) (2 * c)
    have hMℓ_le_j : Mℓ ≤ LocalPackingNumber μ F (localScale d j) (2 * c) :=
      hM_mono (r + 2) j (by omega) hℓj
    have hMℓ_le_MN : Mℓ ≤ MN := le_trans hMℓ_le_j hMj_le_MN
    have hMℓ_ne_top : Mℓ ≠ ⊤ := ne_top_of_le_ne_top hMN_ne_top hMℓ_le_MN
    have hpow_ne_top : Mℓ ^ 2 ≠ ⊤ := by
      rw [pow_two]
      exact ENNReal.mul_ne_top hMℓ_ne_top hMℓ_ne_top
    have h4_ne_top : (4 : ENNReal) ≠ ⊤ := by norm_num
    have hR_ne_top :
        4 * Mℓ ^ 2 *
            ENNReal.ofReal
              (Real.exp (-((n : ℝ) * (etaSeq L sigma a c d (r + 2)) ^ 2))) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top h4_ne_top hpow_ne_top)
        ENNReal.ofReal_ne_top
    have hreal := ENNReal.toReal_mono hR_ne_top h_ext_local
    simpa [Measure.real, Mℓ, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] using hreal
  have hdelta_ratio : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ j →
      deltaSeq d c ℓ = (2 : ℝ) ^ (j - ℓ) * deltaSeq d c j := by
    intro ℓ hℓ1 hℓj
    have hpowj : (2 : ℝ) ^ (j - 1) =
        (2 : ℝ) ^ (j - ℓ) * (2 : ℝ) ^ (ℓ - 1) := by
      rw [← pow_add]
      congr 1
      omega
    unfold deltaSeq localScale
    rw [hpowj]
    field_simp [hcpos.ne', pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
  have heta_ratio : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ j →
      etaSeq L sigma a c d ℓ =
        (2 : ℝ) ^ (j - ℓ) * etaSeq L sigma a c d j := by
    intro ℓ hℓ1 hℓj
    unfold etaSeq
    rw [hdelta_ratio ℓ hℓ1 hℓj]
    ring
  have h2pow_sq : ∀ k : ℕ, (((2 : ℝ) ^ k) ^ 2) = (4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h2k : (2 : ℝ) ^ Nat.succ k = (2 : ℝ) ^ k * 2 := by rw [pow_succ]
      calc
        (((2 : ℝ) ^ Nat.succ k) ^ 2) = (((2 : ℝ) ^ k * 2) ^ 2) := by rw [h2k]
        _ = (((2 : ℝ) ^ k) ^ 2) * 4 := by ring
        _ = (4 : ℝ) ^ k * 4 := by rw [ih]
        _ = (4 : ℝ) ^ Nat.succ k := by rw [pow_succ]
  have hX_ratio : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ j →
      (n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2 =
        (4 : ℝ) ^ (j - ℓ) *
          ((n : ℝ) * (etaSeq L sigma a c d j) ^ 2) := by
    intro ℓ hℓ1 hℓj
    rw [heta_ratio ℓ hℓ1 hℓj, mul_pow, h2pow_sq]
    ring
  have hfour_ge : ∀ k : ℕ, (k : ℝ) + 1 ≤ (4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      have hmul := mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 4)
      have hlin : ((k : ℝ) + 1 + 1) ≤ ((k : ℝ) + 1) * 4 := by nlinarith
      calc
        ((Nat.succ k : ℕ) : ℝ) + 1 = (k : ℝ) + 1 + 1 := by norm_num
        _ ≤ ((k : ℝ) + 1) * 4 := hlin
        _ ≤ (4 : ℝ) ^ k * 4 := hmul
        _ = (4 : ℝ) ^ Nat.succ k := by rw [pow_succ]
  let Xj : ℝ := (n : ℝ) * (etaSeq L sigma a c d j) ^ 2
  have hXj_gt_log2 : Real.log 2 < Xj := by simpa [Xj] using hX_j_gt_log2
  have hXj_pos : 0 < Xj := lt_trans hlog2pos hXj_gt_log2
  let ρ0 : ℝ := Real.exp (-Xj)
  have hρ0_pos : 0 < ρ0 := Real.exp_pos _
  have hρ0_lt_half : ρ0 < 1 / 2 := by
    have hneg : -Xj < -Real.log 2 := by linarith
    have hexp := Real.exp_lt_exp.mpr hneg
    have hcalc : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    simpa [ρ0, hcalc] using hexp
  have hρ0_lt_one : ρ0 < 1 := by linarith
  have hgeom : ∀ m : ℕ, 2 ≤ m →
      (∑ ℓ ∈ Finset.Icc 2 m, ρ0 ^ (m - ℓ + 1)) ≤ ρ0 / (1 - ρ0) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm2 : 2 ≤ m
      · have hprev := ih hm2
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hshift :
            (∑ ℓ ∈ Finset.Icc 2 m, ρ0 ^ (Nat.succ m - ℓ + 1)) =
              ρ0 * (∑ ℓ ∈ Finset.Icc 2 m, ρ0 ^ (m - ℓ + 1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ℓ hℓ
          have hℓle : ℓ ≤ m := (Finset.mem_Icc.mp hℓ).2
          have hexp : Nat.succ m - ℓ + 1 = (m - ℓ + 1) + 1 := by omega
          rw [hexp, pow_succ, mul_comm]
        have hlast : ρ0 ^ (Nat.succ m - Nat.succ m + 1) = ρ0 := by
          norm_num
        rw [hshift, hlast]
        have hmul := mul_le_mul_of_nonneg_left hprev hρ0_pos.le
        have hid : ρ0 * (ρ0 / (1 - ρ0)) + ρ0 = ρ0 / (1 - ρ0) := by
          have h1 : 1 - ρ0 ≠ 0 := by linarith
          field_simp [h1]
          ring
        linarith
      · have hm1 : m = 1 := by omega
        subst m
        have hsum_base :
            (∑ ℓ ∈ Finset.Icc 2 (1 + 1), ρ0 ^ ((1 + 1) - ℓ + 1)) = ρ0 := by
          rw [show (1 : ℕ) + 1 = 2 by norm_num, Finset.Icc_self, Finset.sum_singleton]
          norm_num
        rw [hsum_base]
        have h1 : 0 < 1 - ρ0 := by linarith
        rw [le_div_iff₀ h1]
        nlinarith [sq_nonneg ρ0]
  have h_exp_ell : ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ j →
      Real.exp (-((n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2)) ≤
        ρ0 ^ (j - ℓ + 1) := by
    intro ℓ hℓ2 hℓj
    have hℓ1 : 1 ≤ ℓ := by omega
    have hXeq :
        (n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2 =
          (4 : ℝ) ^ (j - ℓ) * Xj := by
      have h := hX_ratio ℓ hℓ1 hℓj
      simpa [Xj] using h
    have hXge :
        (((j - ℓ : ℕ) : ℝ) + 1) * Xj ≤
          (n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2 := by
      rw [hXeq]
      exact mul_le_mul_of_nonneg_right (hfour_ge (j - ℓ)) hXj_pos.le
    have hexp_le :
        Real.exp (-((n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2)) ≤
          Real.exp (-((((j - ℓ : ℕ) : ℝ) + 1) * Xj)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrho_term :
        Real.exp (-((((j - ℓ : ℕ) : ℝ) + 1) * Xj)) =
          ρ0 ^ (j - ℓ + 1) := by
      have harg : -((((j - ℓ : ℕ) : ℝ) + 1) * Xj) =
          (((j - ℓ + 1 : ℕ) : ℝ) * (-Xj)) := by
        push_cast
        ring
      rw [harg]
      have hnat := Real.exp_nat_mul (-Xj) (j - ℓ + 1)
      simpa [ρ0] using hnat
    exact le_trans hexp_le (le_of_eq hrho_term)
  let U : ℕ → Set (ObsSample p chi n × ObsSample p chi n) :=
    fun ℓ => {q | q.2 ∉ A (ℓ - 1) ∧ q.2 ∈ A ℓ}
  have hsubset : {q : ObsSample p chi n × ObsSample p chi n | q.2 ∈ A j} ⊆
      ⋃ ℓ ∈ Finset.Icc 2 j, U ℓ := by
    intro q hq
    rcases hpeel j hj2 q.2 hq with ⟨ℓ, hℓ2, hℓj, hnot, hin⟩
    exact Set.mem_iUnion₂.mpr
      ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ2, hℓj⟩, hnot, hin⟩
  have h_Q_union :
      Q.real {q : ObsSample p chi n × ObsSample p chi n | q.2 ∈ A j} ≤
        ∑ ℓ ∈ Finset.Icc 2 j, Q.real (U ℓ) := by
    haveI : IsProbabilityMeasure Q := hQ.1
    have h_union_ne_top : Q (⋃ ℓ ∈ Finset.Icc 2 j, U ℓ) ≠ ⊤ := by
      have huniv : Q (Set.univ : Set (ObsSample p chi n × ObsSample p chi n)) ≠ ⊤ := by
        rw [measure_univ]
        norm_num
      exact ne_top_of_le_ne_top huniv (measure_mono (Set.subset_univ _))
    calc
      Q.real {q : ObsSample p chi n × ObsSample p chi n | q.2 ∈ A j}
          ≤ Q.real (⋃ ℓ ∈ Finset.Icc 2 j, U ℓ) :=
        MeasureTheory.measureReal_mono hsubset h_union_ne_top
      _ ≤ ∑ ℓ ∈ Finset.Icc 2 j, Q.real (U ℓ) :=
        MeasureTheory.measureReal_biUnion_finset_le (Finset.Icc 2 j) U
  have h_sum_ext :
      (∑ ℓ ∈ Finset.Icc 2 j, Q.real (U ℓ)) ≤
        ∑ ℓ ∈ Finset.Icc 2 j,
          4 * (LocalPackingNumber μ F (localScale d ℓ) (2 * c)).toReal ^ 2 *
            Real.exp (-((n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2)) := by
    apply Finset.sum_le_sum
    intro ℓ hℓ
    have hℓI := Finset.mem_Icc.mp hℓ
    exact hone ℓ hℓI.1 hℓI.2
  have hMj_ne_top : Mj ≠ ⊤ := ne_top_of_le_ne_top hMN_ne_top hMj_le_MN
  have h_sum_Mj :
      (∑ ℓ ∈ Finset.Icc 2 j,
          4 * (LocalPackingNumber μ F (localScale d ℓ) (2 * c)).toReal ^ 2 *
            Real.exp (-((n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2))) ≤
        ∑ ℓ ∈ Finset.Icc 2 j,
          4 * Mj.toReal ^ 2 *
            Real.exp (-((n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2)) := by
    apply Finset.sum_le_sum
    intro ℓ hℓ
    have hℓI := Finset.mem_Icc.mp hℓ
    have hMℓ_le_j := hM_mono ℓ j (by omega) hℓI.2
    have hMreal_le :
        (LocalPackingNumber μ F (localScale d ℓ) (2 * c)).toReal ≤
          Mj.toReal :=
      ENNReal.toReal_mono hMj_ne_top hMℓ_le_j
    have hsq_le := pow_le_pow_left₀ ENNReal.toReal_nonneg hMreal_le 2
    have h4sq := mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 4)
    exact mul_le_mul_of_nonneg_right h4sq (Real.exp_pos _).le
  have h_sum_exp :
      (∑ ℓ ∈ Finset.Icc 2 j,
          Real.exp (-((n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2))) ≤ ρ0 / (1 - ρ0) := by
    have hle :
        (∑ ℓ ∈ Finset.Icc 2 j,
            Real.exp (-((n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2))) ≤
          ∑ ℓ ∈ Finset.Icc 2 j, ρ0 ^ (j - ℓ + 1) := by
      apply Finset.sum_le_sum
      intro ℓ hℓ
      have hℓI := Finset.mem_Icc.mp hℓ
      exact h_exp_ell ℓ hℓI.1 hℓI.2
    exact le_trans hle (hgeom j hj2)
  have hsum_exp_nonneg :
      0 ≤ ∑ ℓ ∈ Finset.Icc 2 j,
        Real.exp (-((n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2)) := by
    apply Finset.sum_nonneg
    intro ℓ hℓ
    exact (Real.exp_pos _).le
  have hMj_real_sq : Mj.toReal ^ 2 ≤ Real.exp (Xj / 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMj_bound
    simpa [Xj, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  have hratio_le : ρ0 / (1 - ρ0) ≤ 2 * ρ0 := by
    have hden : 0 < 1 - ρ0 := by linarith
    rw [div_le_iff₀ hden]
    have hposprod : 0 ≤ ρ0 * (1 - 2 * ρ0) :=
      mul_nonneg hρ0_pos.le (by linarith)
    nlinarith
  have hmul_exp :
      Real.exp (Xj / 2) * (2 * ρ0) = 2 * Real.exp (-(Xj / 2)) := by
    calc
      Real.exp (Xj / 2) * (2 * ρ0)
          = 2 * (Real.exp (Xj / 2) * Real.exp (-Xj)) := by
        dsimp [ρ0]
        ring
      _ = 2 * Real.exp (-(Xj / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hfinal_A :
      Q.real {q : ObsSample p chi n × ObsSample p chi n | q.2 ∈ A j} ≤
        8 * Real.exp (-((n : ℝ) * (etaSeq L sigma a c d j) ^ 2 / 2)) := by
    have hprod := mul_le_mul hMj_real_sq h_sum_exp hsum_exp_nonneg
      (Real.exp_pos _).le
    have hprod4 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 4)
    have hstep1 := mul_le_mul_of_nonneg_left hratio_le
      (Real.exp_pos (Xj / 2)).le
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 (by norm_num : (0 : ℝ) ≤ 4)
    calc
      Q.real {q : ObsSample p chi n × ObsSample p chi n | q.2 ∈ A j}
          ≤ ∑ ℓ ∈ Finset.Icc 2 j, Q.real (U ℓ) := h_Q_union
      _ ≤ ∑ ℓ ∈ Finset.Icc 2 j,
            4 * (LocalPackingNumber μ F (localScale d ℓ) (2 * c)).toReal ^ 2 *
              Real.exp (-((n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2)) := h_sum_ext
      _ ≤ ∑ ℓ ∈ Finset.Icc 2 j,
            4 * Mj.toReal ^ 2 *
              Real.exp (-((n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2)) := h_sum_Mj
      _ = 4 * Mj.toReal ^ 2 *
            (∑ ℓ ∈ Finset.Icc 2 j,
              Real.exp (-((n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2))) := by
        rw [Finset.mul_sum]
      _ = 4 * (Mj.toReal ^ 2 *
            (∑ ℓ ∈ Finset.Icc 2 j,
              Real.exp (-((n : ℝ) * (etaSeq L sigma a c d ℓ) ^ 2)))) := by ring
      _ ≤ 4 * (Real.exp (Xj / 2) * (ρ0 / (1 - ρ0))) := hprod4
      _ ≤ 4 * (Real.exp (Xj / 2) * (2 * ρ0)) := hstep2
      _ = 8 * Real.exp (-(Xj / 2)) := by
        rw [hmul_exp]
        ring
      _ = 8 * Real.exp (-((n : ℝ) * (etaSeq L sigma a c d j) ^ 2 / 2)) := by
        simp [Xj]
  simpa [A, sel] using hfinal_A
  /- @proof-region region.target-node.session.5c4203dbe185cedf end -/

end

end Statlib.Imported

