import Lean
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.Vocabulary
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.Base
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.ProvedNodes.Node_1318623357_9a886fcd_90fa6d24
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.ProvedNodes.Node_943295713_655ecd73_ab0e97eb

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
theorem continuous_tail_bound_01f471bb : ∀ (p : ℕ) (chi : Set (Fin p → ℝ)) (hchi : MeasurableSet chi)
    (μ : Measure (Covariate p chi)) (hμ : IsProbabilityMeasure μ)
    (L : ℝ) (hL : 0 < L)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (c : ℝ) (hc : 8 ≤ c)
    (a : ℝ) (ha0 : 0 < a) (ha : a ≤ (1 : ℝ) / 192)
    (d : ℝ) (hd : 0 < d)
    (n : ℕ) (hn1 : 1 ≤ n) (hneven : Even n)
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps : eps ≤ (1 : ℝ) / 64)
    (F : Set (Func p chi))
    (hF : ∀ f ∈ F, Measurable f ∧ MemLp f 2 μ)
    (hstar : IsStarShaped F)
    (hbern : BernsteinMoment μ L F)
    (hdiam : IsFiniteL2Diameter μ F d)
    (Nstar : ℕ) (hJ : IsJStar μ F L sigma a c d n Nstar)
    (T : PackingTree (Func p chi))
    (hT : IsPackingTreeUpTo μ F d c Nstar T)
    (est : ObsSample p chi n → Func p chi)
    (halg : IsAlgorithm2Output μ L sigma a c eps d Nstar T est)
    (hmeas : MeasurableEstimatorIntoF F Nstar T est)
    (fstar : Func p chi) (hfstar : fstar ∈ F)
    (PxiX : Measure (ℝ × Covariate p chi))
    (hPxi : IsAdmissibleNoiseLaw μ sigma PxiX)
    (Q : Measure (ObsSample p chi n × ObsSample p chi n))
    (hQ : IsStrongAdversary eps fstar PxiX Q)
    (b : ℝ) (hb : 0 < b)
    (hb_furnished : b = Classical.choose
      (PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported.paper_69a0ee5d99834c55ace141d18e44b847
        a ha0 ha L hL sigma hsigma c (by linarith : (3 : ℝ) ≤ c / 2 - 1)))
    (x : ℝ)
    (hx : etaSeq L sigma a c d
      (max (1 : ℕ) (((Finset.range (Nstar + 1)).filter
        (fun k : ℕ => 2 ≤ k ∧
          eps ≤ b * (deltaSeq d c k) ^ 2 / (L + sigma ^ 2))).sup
        (fun k : ℕ => k))) ≤ x),
    Q.real {q : ObsSample p chi n × ObsSample p chi n |
      (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) * x ≤
        l2Dist μ (est q.2) fstar}
      ≤ 8 * Real.exp (-((n : ℝ) * x ^ 2 / 8)) := by
  /- @proof-region region.target-node.session.bfe5aa18153f6a24 begin -/
  intro p chi hchi μ hμ L hL sigma hsigma c hc a ha0 ha d hd n hn1 hneven
    eps heps0 heps F hF hstar hbern hdiam Nstar hJ T hT est halg hmeas fstar
    hfstar PxiX hPxi Q hQ b hb hb_furnished x hx
  classical
  let J : ℕ := max (1 : ℕ) (((Finset.range (Nstar + 1)).filter
    (fun k : ℕ => 2 ≤ k ∧
      eps ≤ b * (deltaSeq d c k) ^ 2 / (L + sigma ^ 2))).sup (fun k : ℕ => k))
  have hxJ : etaSeq L sigma a c d J ≤ x := hx
  have hJ1 : 1 ≤ J := le_max_left _ _
  have hJleN : J ≤ Nstar := by
    apply max_le hT.1
    apply Finset.sup_le
    intro k hk
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  have hc0 : 0 < c := by linarith
  have hLsig : 0 < L + sigma ^ 2 := by nlinarith [sq_nonneg sigma]
  have ha_div_pos : 0 < a / (L + sigma ^ 2) := div_pos ha0 hLsig
  have hSpos : 0 < Real.sqrt (a / (L + sigma ^ 2)) := Real.sqrt_pos.mpr ha_div_pos
  have hAdiv : 0 < (L + sigma ^ 2) / a := div_pos hLsig ha0
  have hKpos : 0 < (1 + 3 * c) / 2 * Real.sqrt ((L + sigma ^ 2) / a) := by
    have hnum : 0 < (1 + 3 * c) / 2 := by linarith
    exact mul_pos hnum (Real.sqrt_pos.mpr hAdiv)
  have diam_le : ∀ {f g : Func p chi}, f ∈ F → g ∈ F → l2Dist μ f g ≤ d := by
    intro f g hf hg
    calc
      l2Dist μ f g ≤ sSup (pairwiseL2Distances μ F) :=
        le_csSup hdiam.1 ⟨f, hf, g, hg, rfl⟩
      _ = d := hdiam.2.1.symm
  have hY_le_d : ∀ q : ObsSample p chi n × ObsSample p chi n,
      l2Dist μ (est q.2) fstar ≤ d := by
    intro q
    exact diam_le (hmeas.1 q.2) hfstar
  have h_delta_pos : ∀ j : ℕ, 1 ≤ j → 0 < deltaSeq d c j := by
    intro j hj
    unfold deltaSeq localScale
    apply div_pos
    · exact div_pos (by linarith) (pow_pos (by norm_num) _)
    · exact hc0
  have h_eta_pos : ∀ j : ℕ, 1 ≤ j → 0 < etaSeq L sigma a c d j := by
    intro j hj
    unfold etaSeq
    exact mul_pos hSpos (h_delta_pos j hj)
  have h_eta_rec : ∀ j : ℕ, 1 ≤ j →
      etaSeq L sigma a c d j = 2 * etaSeq L sigma a c d (j + 1) := by
    intro j hj
    unfold etaSeq deltaSeq localScale
    have hpow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [pow_succ]
      ring
    rw [show j + 1 - 1 = j by omega, hpow]
    have h2 : (2 : ℝ) ^ (j - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hc0.ne', h2]
  have h_kappa_eta : ∀ j : ℕ, 1 ≤ j →
      (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) *
          etaSeq L sigma a c d j =
        d * (1 + 3 * c) / (c * (2 : ℝ) ^ (j - 1)) := by
    intro j hj
    unfold etaSeq deltaSeq localScale
    have hsqrtprod : Real.sqrt ((L + sigma ^ 2) / a) *
        Real.sqrt (a / (L + sigma ^ 2)) = 1 := by
      rw [← Real.sqrt_mul (le_of_lt hAdiv)]
      have hprod : ((L + sigma ^ 2) / a) * (a / (L + sigma ^ 2)) = 1 := by
        field_simp [ha0.ne', hLsig.ne']
      rw [hprod, Real.sqrt_one]
    calc
      (((1 + 3 * c) / 2) * Real.sqrt ((L + sigma ^ 2) / a)) *
          (Real.sqrt (a / (L + sigma ^ 2)) *
            (2 * d / (2 : ℝ) ^ (j - 1) / c))
          = ((1 + 3 * c) / 2) *
              (Real.sqrt ((L + sigma ^ 2) / a) *
                Real.sqrt (a / (L + sigma ^ 2))) *
              (2 * d / (2 : ℝ) ^ (j - 1) / c) := by ring
      _ = d * (1 + 3 * c) / (c * (2 : ℝ) ^ (j - 1)) := by
        rw [hsqrtprod]
        have h2 : (2 : ℝ) ^ (j - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [hc0.ne', h2]
  have h_enorm_rpow : ∀ z : ℝ, ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (z ^ 2) := by
    intro z
    rw [← ofReal_norm_eq_enorm z, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg z) (by norm_num)]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [sq_abs]
  have h_l2_eq : ∀ (f g : Func p chi), f ∈ F → g ∈ F →
      l2Dist μ f g = (eLpNorm (fun x => f x - g x) (2 : ENNReal) μ).toReal := by
    intro f g hf hg
    have hmem : MemLp (fun x => f x - g x) (2 : ENNReal) μ :=
      (hF f hf).2.sub (hF g hg).2
    rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤)]
    rw [eLpNorm'_eq_lintegral_enorm]
    rw [show ENNReal.toReal (2 : ENNReal) = (2 : ℝ) by norm_num]
    have hint : (∫⁻ a : Covariate p chi,
        ‖f a - g a‖ₑ ^ (2 : ℝ) ∂μ) =
        ∫⁻ a : Covariate p chi, ENNReal.ofReal ((f a - g a) ^ 2) ∂μ := by
      congr 1
      funext a
      exact h_enorm_rpow (f a - g a)
    rw [hint, ← ENNReal.toReal_rpow]
    unfold l2Dist
    rw [Real.sqrt_eq_rpow]
  have l2Dist_sym : ∀ {f g : Func p chi}, l2Dist μ f g = l2Dist μ g f := by
    intro f g
    unfold l2Dist
    have h : (∫⁻ x : Covariate p chi, ENNReal.ofReal ((f x - g x) ^ 2) ∂μ) =
        ∫⁻ x : Covariate p chi, ENNReal.ofReal ((g x - f x) ^ 2) ∂μ := by
      congr 1
      funext x
      congr 1
      ring
    rw [h]
  have l2_triangle : ∀ {u v w : Func p chi}, u ∈ F → v ∈ F → w ∈ F →
      l2Dist μ u w ≤ l2Dist μ u v + l2Dist μ v w := by
    intro u v w hu hv hw
    have hmu : MemLp (fun x => u x - v x) (2 : ENNReal) μ :=
      (hF u hu).2.sub (hF v hv).2
    have hmv : MemLp (fun x => v x - w x) (2 : ENNReal) μ :=
      (hF v hv).2.sub (hF w hw).2
    have hsmu : AEStronglyMeasurable (fun x => u x - v x) μ :=
      ((hF u hu).1.sub (hF v hv).1).aestronglyMeasurable
    have hsmv : AEStronglyMeasurable (fun x => v x - w x) μ :=
      ((hF v hv).1.sub (hF w hw).1).aestronglyMeasurable
    have ht := eLpNorm_add_le hsmu hsmv (by norm_num : (1 : ENNReal) ≤ 2)
    have hfun : (fun x => u x - v x) + (fun x => v x - w x) =
        fun x => u x - w x := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [hfun] at ht
    have hsum_ne : eLpNorm (fun x => u x - v x) (2 : ENNReal) μ +
        eLpNorm (fun x => v x - w x) (2 : ENNReal) μ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hmu.eLpNorm_ne_top, hmv.eLpNorm_ne_top⟩
    have hreal := ENNReal.toReal_mono hsum_ne ht
    rw [ENNReal.toReal_add hmu.eLpNorm_ne_top hmv.eLpNorm_ne_top] at hreal
    rw [← h_l2_eq u v hu hv, ← h_l2_eq v w hv hw, ← h_l2_eq u w hu hw] at hreal
    exact hreal
  have find_mem : ∀ (l : List (Func p chi)) (q : Func p chi → Bool)
      (u : Func p chi), l.find? q = some u → u ∈ l := by
    intro l q u h
    induction l with
    | nil => simp [List.find?] at h
    | cons a t ih =>
        cases hq : q a with
        | true =>
            simp [List.find?, hq] at h
            subst u
            simp
        | false =>
            simp [List.find?, hq] at h
            have ht : u ∈ t := ih h
            simp [ht]
  have pruned_second_mem : ∀ (r : ℝ) (prelim : List (Func p chi × Func p chi)),
      (∀ pair ∈ prelim, pair.2 ∈ F) →
      ∀ e ∈ prunedEdges μ r prelim, e.2 ∈ F := by
    intro r prelim hpre
    let step : List (Func p chi × Func p chi) × List (Func p chi) →
        Func p chi × Func p chi →
        List (Func p chi × Func p chi) × List (Func p chi) :=
      fun state pair =>
        match state.2.find? (fun u => decide (l2Dist μ pair.2 u ≤ r)) with
        | some u => (state.1 ++ [(pair.1, u)], state.2)
        | none => (state.1 ++ [pair], state.2 ++ [pair.2])
    have hstep : ∀ (pair : Func p chi × Func p chi), pair.2 ∈ F →
        ∀ (edges : List (Func p chi × Func p chi)) (seen : List (Func p chi)),
          (∀ e ∈ edges, e.2 ∈ F) → (∀ u ∈ seen, u ∈ F) →
          let st := step (edges, seen) pair
          (∀ e ∈ st.1, e.2 ∈ F) ∧ (∀ u ∈ st.2, u ∈ F) := by
      intro pair hp edges seen he hs
      dsimp [step]
      cases hfind : seen.find? (fun u => decide (l2Dist μ pair.2 u ≤ r)) with
      | none =>
          simp only
          constructor
          · intro e hee
            rw [List.mem_append] at hee
            rcases hee with h1 | h2
            · exact he e h1
            · rw [List.mem_singleton] at h2
              subst e
              exact hp
          · intro u hu
            rw [List.mem_append] at hu
            rcases hu with h1 | h2
            · exact hs u h1
            · rw [List.mem_singleton] at h2
              subst u
              exact hp
      | some u =>
          have hu : u ∈ seen := find_mem seen _ u hfind
          have huF : u ∈ F := hs u hu
          simp only
          constructor
          · intro e hee
            rw [List.mem_append] at hee
            rcases hee with h1 | h2
            · exact he e h1
            · rw [List.mem_singleton] at h2
              subst e
              simpa using huF
          · exact hs
    have hfold : ∀ (l : List (Func p chi × Func p chi))
        (edges : List (Func p chi × Func p chi)) (seen : List (Func p chi)),
        (∀ e ∈ edges, e.2 ∈ F) → (∀ u ∈ seen, u ∈ F) →
        (∀ pair ∈ l, pair.2 ∈ F) →
        let st := l.foldl step (edges, seen)
        (∀ e ∈ st.1, e.2 ∈ F) ∧ (∀ u ∈ st.2, u ∈ F) := by
      intro l
      induction l with
      | nil =>
          intro edges seen he hs hl
          exact ⟨he, hs⟩
      | cons a t ih =>
          intro edges seen he hs hl
          have ha : a.2 ∈ F := hl a (by simp)
          have ht : ∀ pair ∈ t, pair.2 ∈ F := by
            intro pair hpair
            exact hl pair (by simp [hpair])
          have hst := hstep a ha edges seen he hs
          exact ih (step (edges, seen) a).1 (step (edges, seen) a).2 hst.1 hst.2 ht
    have hout := hfold prelim [] [] (by simp) (by simp) hpre
    have hpruned : prunedEdges μ r prelim = (prelim.foldl step ([], [])).1 := by
      dsimp [prunedEdges, step]
      rfl
    intro e he
    have he' : e ∈ (prelim.foldl step ([], [])).1 := by
      rw [← hpruned]
      exact he
    exact hout.1 e he'
  have edgesChildren_mem : ∀ (r : ℝ) (prelim : List (Func p chi × Func p chi)),
      (∀ pair ∈ prelim, pair.2 ∈ F) → ∀ (u v : Func p chi),
      v ∈ edgesChildren (prunedEdges μ r prelim) u → v ∈ F := by
    intro r prelim hpre u v hv
    simp only [edgesChildren, List.mem_toFinset, List.mem_map, List.mem_filter] at hv
    rcases hv with ⟨pair, hpair, hpair2⟩
    have hpF : pair.2 ∈ F := pruned_second_mem r prelim hpre pair hpair.1
    rw [hpair2] at hpF
    exact hpF
  have hT_orig := hT
  rcases hT with ⟨hT1, hrootF, hlevel1, hlevelNE, hTinj, hT2, hT3, hTsucc⟩
  have off1root_mem : 2 ≤ Nstar → ∀ v ∈ T.offspring 1 T.root, v ∈ F := by
    intro hN2 v hv
    have hmax := (hT2 hN2).1
    have hoff : T.offspring 1 T.root = T.level 2 := (hT2 hN2).2.1
    rw [hoff] at hv
    exact hmax.1.1 hv
  have off_mem : ∀ (k : ℕ), 2 ≤ k → k + 1 ≤ Nstar →
      ∀ (u v : Func p chi), v ∈ T.offspring k u → v ∈ F := by
    intro k hk2 hks u v hv
    have hspec := hT3 (k + 1) (by omega) hks
    rcases hspec with ⟨prelim, hprelim, hlevelk, hoffeq⟩
    have hpreF : ∀ pair ∈ prelim, pair.2 ∈ F := by
      intro pair hp
      exact (hprelim.2.1 pair hp).2.1
    have hoffu : T.offspring k u =
        edgesChildren (prunedEdges μ
          (d / ((2 : ℝ) ^ (k + 1 - 1) * c)) prelim) u := by
      simpa using hoffeq u
    rw [hoffu] at hv
    exact edgesChildren_mem _ _ hpreF u v hv
  have chain_mem : ∀ (f : ℕ → Func p chi),
      f 1 = T.root →
      (∀ k : ℕ, 1 ≤ k → k < Nstar → f (k + 1) ∈ T.offspring k (f k)) →
      ∀ k : ℕ, 1 ≤ k → k ≤ Nstar → f k ∈ F := by
    intro f hf1 hfstep
    have hpred : ∀ n : ℕ, 1 ≤ n → (n ≤ Nstar → f n ∈ F) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
          intro hkN
          rw [hf1]
          exact hrootF
      | succ k hk ih =>
          intro hks
          have hklt : k < Nstar := by omega
          have hstepmem : f (k + 1) ∈ T.offspring k (f k) :=
            hfstep k hk hklt
          by_cases hkone : k = 1
          · subst k
            have hN2 : 2 ≤ Nstar := by omega
            have hroot1 : f 1 = T.root := hf1
            rw [hroot1] at hstepmem
            exact off1root_mem hN2 (f 2) hstepmem
          · exact off_mem k (by omega) hks (f k) (f (k + 1)) hstepmem
    intro k hk1 hkN
    exact hpred k hk1 hkN
  have inclusion : ∀ (q : ObsSample p chi n × ObsSample p chi n) (j : ℕ),
      2 ≤ j → j ≤ Nstar →
      (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) *
          etaSeq L sigma a c d j ≤ l2Dist μ (est q.2) fstar →
      d / (2 : ℝ) ^ (j - 1) <
        l2Dist μ ((Classical.choose (halg q.2)) j) fstar := by
    intro q j hj2 hjN hY
    set chain : ℕ → Func p chi := Classical.choose (halg q.2)
    have hcs := Classical.choose_spec (halg q.2)
    rcases hcs with ⟨hchain1, hchainN, hsteps⟩
    have hchainN' : chain Nstar = est q.2 := by simpa [chain] using hchainN
    have hstepmem : ∀ k : ℕ, 1 ≤ k → k < Nstar →
        chain (k + 1) ∈ T.offspring k (chain k) := by
      intro k hk1 hkN
      exact (hsteps k hk1 hkN).2.1
    have hchainF : ∀ k : ℕ, 1 ≤ k → k ≤ Nstar → chain k ∈ F :=
      chain_mem chain hchain1 hstepmem
    have hκ := h_kappa_eta j (by omega)
    rw [hκ] at hY
    by_cases hjeq : j = Nstar
    · subst j
      have heq : l2Dist μ (chain Nstar) fstar =
          l2Dist μ (est q.2) fstar := by rw [hchainN']
      rw [heq]
      have hden : 0 < (2 : ℝ) ^ (Nstar - 1) := pow_pos (by norm_num) _
      have hratio : (1 : ℝ) < (1 + 3 * c) / c := by
        rw [lt_div_iff₀ hc0]
        linarith
      have hlt : d / (2 : ℝ) ^ (Nstar - 1) <
          d * (1 + 3 * c) / (c * (2 : ℝ) ^ (Nstar - 1)) := by
        have hdpos : 0 < d / (2 : ℝ) ^ (Nstar - 1) := div_pos hd hden
        calc
          d / (2 : ℝ) ^ (Nstar - 1) =
              (d / (2 : ℝ) ^ (Nstar - 1)) * 1 := by ring
          _ < (d / (2 : ℝ) ^ (Nstar - 1)) * ((1 + 3 * c) / c) :=
              mul_lt_mul_of_pos_left hratio hdpos
          _ = d * (1 + 3 * c) / (c * (2 : ℝ) ^ (Nstar - 1)) := by
              field_simp [hc0.ne', hden.ne']
      exact lt_of_lt_of_le hlt hY
    · have hjlt : j < Nstar := by omega
      have hN2 : 2 ≤ Nstar := by omega
      have hbound := finite_path_l2_bound_655ecd73 p chi μ hμ F hF d hd hdiam
        c hc0 Nstar hN2 T hT_orig chain hchainF hchain1 hstepmem j hj2 (by omega)
      have hstrict := hbound.2 hjlt
      rw [hchainN'] at hstrict
      have htri := l2_triangle (u := est q.2) (v := chain j) (w := fstar)
        (hmeas.1 q.2) (hchainF j (by omega) hjN) hfstar
      have hsym : l2Dist μ (est q.2) (chain j) = l2Dist μ (chain j) (est q.2) :=
        l2Dist_sym
      rw [hsym] at htri
      have hpow : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [pow_succ]
        ring
      have hden : (2 : ℝ) ^ (j - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hdiff : d * (1 + 3 * c) / (c * (2 : ℝ) ^ (j - 1)) -
          d * ((2 : ℝ) + 4 * c) / (c * (2 : ℝ) ^ j) =
          d / (2 : ℝ) ^ (j - 1) := by
        rw [hpow]
        field_simp [hc0.ne', hden]
        ring
      linarith [hY, htri, hstrict, hdiff]
  haveI : IsProbabilityMeasure Q := hQ.1
  have level_bound : ∀ (j : ℕ), 2 ≤ j → j ≤ J →
      Q.real {q : ObsSample p chi n × ObsSample p chi n |
        d / (2 : ℝ) ^ (j - 1) <
          l2Dist μ ((Classical.choose (halg q.2)) j) fstar} ≤
        8 * Real.exp (-((n : ℝ) * (etaSeq L sigma a c d j) ^ 2 / 2)) := by
    intro j hj2 hjJ
    exact level_failure_probability_bound_9a886fcd a ha0 ha L hL sigma hsigma c hc
      b hb hb_furnished p chi hchi μ hμ F (fun f hf => (hF f hf).1)
      (fun f hf => (hF f hf).2) hstar hbern d hd hdiam n hn1 hneven eps heps0 heps
      Nstar hJ T hT_orig est halg fstar hfstar PxiX hPxi Q hQ j hj2
      (by simpa [J] using hjJ)
  have levelY : ∀ (j : ℕ), 2 ≤ j → j ≤ J →
      Q.real {q : ObsSample p chi n × ObsSample p chi n |
        (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) *
            etaSeq L sigma a c d j ≤ l2Dist μ (est q.2) fstar} ≤
        8 * Real.exp (-((n : ℝ) * (etaSeq L sigma a c d j) ^ 2 / 2)) := by
    intro j hj2 hjJ
    have hsub : {q : ObsSample p chi n × ObsSample p chi n |
        (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) *
            etaSeq L sigma a c d j ≤ l2Dist μ (est q.2) fstar} ⊆
        {q : ObsSample p chi n × ObsSample p chi n |
        d / (2 : ℝ) ^ (j - 1) <
          l2Dist μ ((Classical.choose (halg q.2)) j) fstar} := by
      intro q hq
      exact inclusion q j hj2 (le_trans hjJ hJleN) hq
    have hmono := measureReal_mono hsub (measure_ne_top Q _)
    exact hmono.trans (level_bound j hj2 hjJ)
  have hd_lt_kappa_eta1 :
      d < (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) *
          etaSeq L sigma a c d 1 := by
    rw [h_kappa_eta 1 (by norm_num)]
    have hpow1 : (2 : ℝ) ^ (1 - 1) = 1 := by norm_num
    rw [hpow1, mul_one]
    have hratio : (1 : ℝ) < (1 + 3 * c) / c := by
      rw [lt_div_iff₀ hc0]
      linarith
    calc
      d = d * 1 := by ring
      _ < d * ((1 + 3 * c) / c) := mul_lt_mul_of_pos_left hratio hd
      _ = d * (1 + 3 * c) / c := by ring
  have level1Y :
      Q.real {q : ObsSample p chi n × ObsSample p chi n |
        (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) *
            etaSeq L sigma a c d 1 ≤ l2Dist μ (est q.2) fstar} = 0 := by
    have hsub : {q : ObsSample p chi n × ObsSample p chi n |
        (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) *
            etaSeq L sigma a c d 1 ≤ l2Dist μ (est q.2) fstar} ⊆ ∅ := by
      intro q hq
      have hYd := hY_le_d q
      have hle : (((1 + 3 * c) / (2 : ℝ)) *
          Real.sqrt ((L + sigma ^ 2) / a)) * etaSeq L sigma a c d 1 ≤ d :=
        le_trans hq hYd
      linarith [hd_lt_kappa_eta1]
    exact measureReal_mono_null hsub (by simp) (measure_ne_top Q _)
  have dyadic : ∀ (K : ℕ), 1 ≤ K →
      etaSeq L sigma a c d K ≤ x → x ≤ etaSeq L sigma a c d 1 →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧
        etaSeq L sigma a c d j ≤ x ∧ x ≤ 2 * etaSeq L sigma a c d j := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
        intro hxK hx1
        refine ⟨1, le_rfl, le_rfl, hxK, ?_⟩
        have hpos := h_eta_pos 1 (by norm_num)
        linarith
    | succ K hK ih =>
        intro hxK1 hx1
        by_cases hle : x ≤ etaSeq L sigma a c d K
        · refine ⟨K + 1, by omega, le_rfl, hxK1, ?_⟩
          have hrec := h_eta_rec K hK
          linarith
        · have hxK : etaSeq L sigma a c d K ≤ x := by linarith
          rcases ih hxK hx1 with ⟨j, hj1, hjle, hxj, hx2j⟩
          exact ⟨j, hj1, by omega, hxj, hx2j⟩
  by_cases hxgt : etaSeq L sigma a c d 1 < x
  · have hsub : {q : ObsSample p chi n × ObsSample p chi n |
        (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) * x ≤
          l2Dist μ (est q.2) fstar} ⊆ ∅ := by
      intro q hq
      have hYd := hY_le_d q
      have hlt : (((1 + 3 * c) / (2 : ℝ)) *
          Real.sqrt ((L + sigma ^ 2) / a)) * etaSeq L sigma a c d 1 <
          (((1 + 3 * c) / (2 : ℝ)) *
          Real.sqrt ((L + sigma ^ 2) / a)) * x :=
        mul_lt_mul_of_pos_left hxgt hKpos
      have hle : (((1 + 3 * c) / (2 : ℝ)) *
          Real.sqrt ((L + sigma ^ 2) / a)) * x ≤ d := le_trans hq hYd
      linarith [hd_lt_kappa_eta1]
    have hzero := measureReal_mono_null hsub (by simp) (measure_ne_top Q _)
    rw [hzero]
    have hepos := Real.exp_pos (-((n : ℝ) * x ^ 2 / 8))
    linarith
  · have hxle : x ≤ etaSeq L sigma a c d 1 := by linarith
    rcases dyadic J hJ1 hxJ hxle with ⟨j, hj1, hjJ, hxj, hx2j⟩
    have hx_nonneg : 0 ≤ x := by
      have hposJ := h_eta_pos J hJ1
      linarith
    have hsub : {q : ObsSample p chi n × ObsSample p chi n |
        (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) * x ≤
          l2Dist μ (est q.2) fstar} ⊆
        {q : ObsSample p chi n × ObsSample p chi n |
        (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) *
            etaSeq L sigma a c d j ≤ l2Dist μ (est q.2) fstar} := by
      intro q hq
      change (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) * x ≤
        l2Dist μ (est q.2) fstar at hq
      change (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) *
          etaSeq L sigma a c d j ≤ l2Dist μ (est q.2) fstar
      have hmul : (((1 + 3 * c) / (2 : ℝ)) *
          Real.sqrt ((L + sigma ^ 2) / a)) *
            etaSeq L sigma a c d j ≤
          (((1 + 3 * c) / (2 : ℝ)) *
          Real.sqrt ((L + sigma ^ 2) / a)) * x :=
        mul_le_mul_of_nonneg_left hxj (le_of_lt hKpos)
      linarith
    have hmono := measureReal_mono hsub (measure_ne_top Q _)
    have hjbound :
        Q.real {q : ObsSample p chi n × ObsSample p chi n |
          (((1 + 3 * c) / (2 : ℝ)) * Real.sqrt ((L + sigma ^ 2) / a)) *
              etaSeq L sigma a c d j ≤ l2Dist μ (est q.2) fstar} ≤
          8 * Real.exp (-((n : ℝ) * (etaSeq L sigma a c d j) ^ 2 / 2)) := by
      by_cases hjone : j = 1
      · subst j
        rw [level1Y]
        have hepos := Real.exp_pos (-((n : ℝ) * (etaSeq L sigma a c d 1) ^ 2 / 2))
        linarith
      · exact levelY j (by omega) hjJ
    have hsquare : x ^ 2 ≤ (2 * etaSeq L sigma a c d j) ^ 2 := by
      have h2eta : 0 ≤ 2 * etaSeq L sigma a c d j := by
        have hp := h_eta_pos j hj1
        linarith
      have hprod : 0 ≤ (2 * etaSeq L sigma a c d j - x) *
          (2 * etaSeq L sigma a c d j + x) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [hprod]
    have hsquare4 : x ^ 2 ≤ 4 * (etaSeq L sigma a c d j) ^ 2 := by
      nlinarith [hsquare]
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn1
    have hexp_arg : -((n : ℝ) * (etaSeq L sigma a c d j) ^ 2 / 2) ≤
        -((n : ℝ) * x ^ 2 / 8) := by
      nlinarith [hnpos, hsquare4]
    have hexp_le : Real.exp (-((n : ℝ) * (etaSeq L sigma a c d j) ^ 2 / 2)) ≤
        Real.exp (-((n : ℝ) * x ^ 2 / 8)) := Real.exp_le_exp.mpr hexp_arg
    have hrhs : 8 * Real.exp (-((n : ℝ) * (etaSeq L sigma a c d j) ^ 2 / 2)) ≤
        8 * Real.exp (-((n : ℝ) * x ^ 2 / 8)) :=
      mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    exact le_trans (hmono.trans hjbound) hrhs
  /- @proof-region region.target-node.session.bfe5aa18153f6a24 end -/

end

end Statlib.Imported

