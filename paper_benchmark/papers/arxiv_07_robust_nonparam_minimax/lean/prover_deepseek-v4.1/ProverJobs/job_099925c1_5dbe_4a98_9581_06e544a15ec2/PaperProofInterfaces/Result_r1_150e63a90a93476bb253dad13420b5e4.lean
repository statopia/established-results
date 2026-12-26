import Lean
import ProverJobs.job_paper_69a0ee5d99834c55ace141d18e44b847.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_69a0ee5d99834c55ace141d18e44b847.ExternalNodes.Node_873d43471e6244df9778
import ProverJobs.job_paper_69a0ee5d99834c55ace141d18e44b847.ExternalNodes.Node_fb844d03e3a64488907b
import ProverJobs.job_paper_69a0ee5d99834c55ace141d18e44b847.Vocabulary
import ProverJobs.job_paper_69a0ee5d99834c55ace141d18e44b847.ProvedNodes
import ProverJobs.job_paper_69a0ee5d99834c55ace141d18e44b847.Base

namespace PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

theorem paper_69a0ee5d99834c55ace141d18e44b847 :
    ∀ (a : ℝ), 0 < a → a ≤ (1 : ℝ) / 192 →
    ∀ (L : ℝ), 0 < L →
    ∀ (sigma : ℝ), 0 < sigma →
    ∀ (c : ℝ), (3 : ℝ) ≤ c / 2 - 1 →
      ∃ b : ℝ, 0 < b ∧
        ∀ (p : ℕ) (chi : Set (Fin p → ℝ)) (_hchi : MeasurableSet chi)
          (μ : Measure (Covariate p chi)) (_hμ : IsProbabilityMeasure μ)
          (F : Set (Func p chi)),
            (∀ f ∈ F, Measurable f ∧ MemLp f 2 μ) →
            IsStarShaped F →
            BernsteinMoment μ L F →
          ∀ (d : ℝ), IsFiniteL2Diameter μ F d →
          ∀ (n : ℕ), 1 ≤ n → Even n →
          ∀ (eps : ℝ), 0 ≤ eps → eps ≤ (1 : ℝ) / 64 →
          ∀ (rho : ℝ), 0 < rho → rho < 1 →
            Real.exp (-(n : ℝ) / 2) / 4 ≤ rho →
            8 * eps + 24 * Real.log (4 / rho) / (n : ℝ) < (1 : ℝ) / 4 →
          ∀ (j : ℕ), 1 ≤ j →
          ∀ (tree : PackingTree (Func p chi)),
            IsPackingTreeUpTo μ F d c j tree →
          ∀ (sel : ObsSample p chi n → ℕ → Func p chi),
            IsAlgorithm2TraversalUpTo μ L sigma a c eps d j tree sel →
          ∀ (fstar : Func p chi), fstar ∈ F →
          ∀ (PxiX : Measure (ℝ × Covariate p chi)),
            IsAdmissibleNoiseLaw μ sigma PxiX →
          ∀ (Q : Measure (ObsSample p chi n × ObsSample p chi n)),
            IsStrongAdversary eps fstar PxiX Q →
            eps ≤ b * (deltaSeq d c j) ^ 2 / (L + sigma ^ 2) →
            Q {q : ObsSample p chi n × ObsSample p chi n |
                ¬ failureEvent μ sel fstar d (j - 1) q.2 ∧
                  failureEvent μ sel fstar d j q.2}
              ≤ (4 : ENNReal) *
                  (LocalPackingNumber μ F (localScale d j) (2 * c)) ^ 2 *
                  ENNReal.ofReal
                    (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2))
:= by
  /- @proof-region region.root.1fa958006af5 begin -/
  intro a ha0 ha1 L hL sigma hsigma c hc
  have hcpos : 0 < c := by linarith
  have hLsigma : 0 < L + sigma ^ 2 := by
    have hs2 : 0 < sigma ^ 2 := by positivity
    linarith
  obtain ⟨K, hKpos, hKprop⟩ :=
    _root_.PaperProofTasks.job_paper_32324b2e00644b5f89465cc668130070.Statlib.Imported.paper_32324b2e00644b5f89465cc668130070
      a ha0 ha1 L hL sigma hsigma c hc
  refine ⟨(L + sigma ^ 2) / K, div_pos hLsigma hKpos, ?_⟩
  intro p chi hchi μ hμ F hF hstar hBern d hdiam n hn hEven eps heps0 heps64
    rho hrho0 hrho1 hrhoLower hzetaCond j hj tree htree sel hsel fstar hfstar
    PxiX hPxiX Q hQ hscale
  haveI : IsProbabilityMeasure μ := hμ
  rcases hdiam with ⟨hbdd, hsup, hdnonneg⟩
  rcases htree with ⟨hJ1, hrootF, hlevel1, hnonempty, hrankInj, hlev2, hstep, hoffNon⟩
  have htree' : IsPackingTreeUpTo μ F d c j tree :=
    ⟨hJ1, hrootF, hlevel1, hnonempty, hrankInj, hlev2, hstep, hoffNon⟩
  by_cases hj1 : j = 1
  · have hsel1 : ∀ data : ObsSample p chi n, sel data 1 = tree.root :=
      fun data => (hsel data).1
    have hmemPair : l2Dist μ tree.root fstar ∈ pairwiseL2Distances μ F :=
      ⟨tree.root, hrootF, fstar, hfstar, rfl⟩
    have hleD : l2Dist μ tree.root fstar ≤ d := by
      rw [hsup]
      exact le_csSup hbdd hmemPair
    have hfail1 : ∀ data : ObsSample p chi n,
        ¬ failureEvent μ sel fstar d 1 data := by
      intro data
      have hnot : ¬ l2Dist μ (sel data 1) fstar > d := by
        rw [hsel1 data]
        exact not_lt_of_ge hleD
      simpa [failureEvent] using hnot
    have hempty :
        {q : ObsSample p chi n × ObsSample p chi n |
          ¬ failureEvent μ sel fstar d (j - 1) q.2 ∧
            failureEvent μ sel fstar d j q.2} = ∅ := by
      ext q
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hq
      rw [hj1] at hq
      exact (hfail1 q.2) hq.2
    rw [hempty]
    simp
  · by_cases hd0 : d = 0
    · have hprunedF : ∀ (r : ℝ) (prelim : List (Func p chi × Func p chi)),
          (∀ pair ∈ prelim, pair.2 ∈ F) →
          ∀ pair ∈ prunedEdges μ r prelim, pair.2 ∈ F := by
        intro r prelim hpre
        let step :
            List (Func p chi × Func p chi) × List (Func p chi) →
            Func p chi × Func p chi →
            List (Func p chi × Func p chi) × List (Func p chi) :=
          fun state pair =>
            match state.2.find? (fun u => decide (l2Dist μ pair.2 u ≤ r)) with
            | some u => (state.1 ++ [(pair.1, u)], state.2)
            | none => (state.1 ++ [pair], state.2 ++ [pair.2])
        have hfold : ∀ (l : List (Func p chi × Func p chi))
            (state : List (Func p chi × Func p chi) × List (Func p chi)),
            (∀ pair ∈ state.1, pair.2 ∈ F) →
            (∀ x ∈ state.2, x ∈ F) →
            (∀ pair ∈ l, pair.2 ∈ F) →
            ∀ pair ∈ (l.foldl step state).1, pair.2 ∈ F := by
          intro l
          induction l with
          | nil =>
              intro state h1 h2 hl
              simpa using h1
          | cons a t ih =>
              intro state h1 h2 hl
              have haF : a.2 ∈ F := hl a (by simp)
              have ht : ∀ pair ∈ t, pair.2 ∈ F := by
                intro pair hp
                exact hl pair (by simp [hp])
              apply ih (step state a) ?_ ?_ ht
              · intro pair hpair
                cases hlook : state.2.find?
                    (fun u => decide (l2Dist μ a.2 u ≤ r)) with
                | none =>
                    simp only [step, hlook, List.mem_append,
                      List.mem_singleton] at hpair
                    rcases hpair with hpair | rfl
                    · exact h1 pair hpair
                    · exact haF
                | some u =>
                    have huMem : u ∈ state.2 := List.mem_of_find?_eq_some hlook
                    simp only [step, hlook, List.mem_append,
                      List.mem_singleton, Prod.mk.injEq] at hpair
                    rcases hpair with hpair | ⟨rfl, rfl⟩
                    · exact h1 pair hpair
                    · exact h2 u huMem
              · intro x hx
                cases hlook : state.2.find?
                    (fun u => decide (l2Dist μ a.2 u ≤ r)) with
                | none =>
                    simp only [step, hlook, List.mem_append,
                      List.mem_singleton] at hx
                    rcases hx with hx | rfl
                    · exact h2 x hx
                    · exact haF
                | some u =>
                    simp only [step, hlook] at hx
                    exact h2 x hx
        have hres : prunedEdges μ r prelim = (prelim.foldl step ([], [])).1 := rfl
        rw [hres]
        exact hfold prelim ([], []) (by simp) (by simp) hpre
      have hlevelF : ∀ k, 1 ≤ k → k ≤ j → ∀ u ∈ tree.level k, u ∈ F := by
        intro k
        induction k with
        | zero =>
            intro hk1
            omega
        | succ k ih =>
            intro hk1 hkj u hu
            cases k with
            | zero =>
                have huEq : u = tree.root := by
                  simpa [hlevel1] using hu
                simpa [huEq] using hrootF
            | succ k' =>
                by_cases hk' : k' = 0
                · subst k'
                  have h2j : 2 ≤ j := by omega
                  obtain ⟨hmax, _, _⟩ := hlev2 h2j
                  exact hmax.1.1 hu
                · have h3 : 3 ≤ Nat.succ (Nat.succ k') := by omega
                  obtain ⟨prelim, hpre, hlevelEq, _⟩ :=
                    hstep (Nat.succ (Nat.succ k')) h3 hkj
                  rcases hpre with ⟨_, hpairs, _⟩
                  have hpr : ∀ pair ∈ prunedEdges μ
                      (d / ((2 : ℝ) ^ (Nat.succ (Nat.succ k') - 1) * c)) prelim,
                      pair.2 ∈ F :=
                    hprunedF _ prelim (fun pair hp => (hpairs pair hp).2.1)
                  rw [hlevelEq] at hu
                  have hu' : ∃ pair ∈ prunedEdges μ
                      (d / ((2 : ℝ) ^ (Nat.succ (Nat.succ k') - 1) * c)) prelim,
                      pair.2 = u := by
                    simpa [survivingLevel] using hu
                  rcases hu' with ⟨pair, hpair, hEq⟩
                  have hmemF : pair.2 ∈ F := hpr pair hpair
                  simpa [hEq] using hmemF
      have hselLevel : ∀ data : ObsSample p chi n, ∀ k, 1 ≤ k → k ≤ j →
          sel data k ∈ tree.level k := by
        intro data k
        induction k with
        | zero =>
            intro hk1
            omega
        | succ k ih =>
            intro hk1 hkj
            cases k with
            | zero =>
                have h1 : sel data 1 = tree.root := (hsel data).1
                have : sel data 1 ∈ ({tree.root} : Finset (Func p chi)) := by simp [h1]
                simpa [hlevel1] using this
            | succ k' =>
                have hlt : Nat.succ k' < j := by omega
                have hchild := (hsel data).2 (Nat.succ k') (by omega) hlt
                rcases hchild with ⟨_, hselMem, _, _⟩
                by_cases hk'' : k' = 0
                · subst k'
                  have h2j : 2 ≤ j := by omega
                  obtain ⟨_, hoffroot, _⟩ := hlev2 h2j
                  have hmemLevel2 : sel data 2 ∈ tree.level 2 := by
                    have hsel1 : sel data 1 = tree.root := (hsel data).1
                    have hmemOff : sel data 2 ∈ tree.offspring 1 tree.root := by
                      simpa [hsel1] using hselMem
                    simpa [hoffroot] using hmemOff
                  exact hmemLevel2
                · have h3 : 3 ≤ Nat.succ (Nat.succ k') := by omega
                  obtain ⟨prelim, _, hlevelEq, hoffEq⟩ :=
                    hstep (Nat.succ (Nat.succ k')) h3 hkj
                  have hidx : Nat.succ (Nat.succ k') - 1 = Nat.succ k' := by omega
                  have hoffEq' := hoffEq (sel data (Nat.succ k'))
                  simp only [hidx] at hoffEq'
                  have hmemOff := hselMem
                  rw [hoffEq'] at hmemOff
                  have hmemPair :
                      (sel data (Nat.succ k'), sel data (Nat.succ (Nat.succ k'))) ∈
                        prunedEdges μ
                          (d / ((2 : ℝ) ^ (Nat.succ (Nat.succ k') - 1) * c)) prelim := by
                    simpa [edgesChildren] using hmemOff
                  have hmemSurv :
                      sel data (Nat.succ (Nat.succ k')) ∈
                        survivingLevel (prunedEdges μ
                          (d / ((2 : ℝ) ^ (Nat.succ (Nat.succ k') - 1) * c)) prelim) := by
                    simp only [survivingLevel, List.mem_toFinset, List.mem_map]
                    exact ⟨(sel data (Nat.succ k'), sel data (Nat.succ (Nat.succ k'))),
                      hmemPair, rfl⟩
                  simpa [hlevelEq] using hmemSurv
      have hl2zero : ∀ x ∈ F, ∀ y ∈ F, l2Dist μ x y = 0 := by
        intro x hx y hy
        have hmemPair : l2Dist μ x y ∈ pairwiseL2Distances μ F :=
          ⟨x, hx, y, hy, rfl⟩
        rw [hd0] at hsup
        have hle : l2Dist μ x y ≤ 0 := by
          rw [hsup]
          exact le_csSup hbdd hmemPair
        exact le_antisymm hle (Real.sqrt_nonneg _)
      have hfailj : ∀ data : ObsSample p chi n,
          ¬ failureEvent μ sel fstar d j data := by
        intro data
        have hselFj : sel data j ∈ F :=
          hlevelF j hj le_rfl (sel data j) (hselLevel data j hj le_rfl)
        have hdist0 : l2Dist μ (sel data j) fstar = 0 :=
          hl2zero (sel data j) hselFj fstar hfstar
        have hnot : ¬ l2Dist μ (sel data j) fstar >
            d / (2 : ℝ) ^ (j - 1) := by
          rw [hd0, hdist0]
          norm_num
        cases j with
        | zero => omega
        | succ m => simpa [failureEvent] using hnot
      have hempty :
          {q : ObsSample p chi n × ObsSample p chi n |
            ¬ failureEvent μ sel fstar d (j - 1) q.2 ∧
              failureEvent μ sel fstar d j q.2} = ∅ := by
        ext q
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hq
        exact (hfailj q.2) hq.2
      rw [hempty]
      simp
    · have hdpos : 0 < d := lt_of_le_of_ne hdnonneg (Ne.symm hd0)
      have h2j : 2 ≤ j := by omega
      let r : ℝ := d / (2 : ℝ) ^ (j - 2)
      let delta : ℝ := d / ((2 : ℝ) ^ (j - 2) * c)
      have hrpos : 0 < r := by
        dsimp [r]
        positivity
      have hdeltaPos : 0 < delta := by
        dsimp [delta]
        positivity
      have hl2symm : ∀ f g : Func p chi, l2Dist μ f g = l2Dist μ g f := by
        intro f g
        unfold l2Dist
        have hint :
            (∫⁻ x : Covariate p chi,
              ENNReal.ofReal ((f x - g x) ^ 2) ∂μ) =
            (∫⁻ x : Covariate p chi,
              ENNReal.ofReal ((g x - f x) ^ 2) ∂μ) := by
          congr 1 with x
          congr 1
          ring
        rw [hint]
      have hl2self : ∀ f : Func p chi, l2Dist μ f f = 0 := by
        intro f
        simp [l2Dist]
      have hdeltaSeqEq : deltaSeq d c j = delta := by
        unfold deltaSeq localScale
        dsimp [delta]
        have hjpow : j - 1 = (j - 2) + 1 := by omega
        rw [hjpow, pow_succ]
        field_simp
      have hetaSq :
          (etaSeq L sigma a c d j) ^ 2 = a * delta ^ 2 / (L + sigma ^ 2) := by
        unfold etaSeq
        rw [mul_pow, Real.sq_sqrt (by positivity), hdeltaSeqEq]
        field_simp
      have hthreshold : (c / 2) * delta = d / (2 : ℝ) ^ (j - 1) := by
        dsimp [delta]
        have hjpow : j - 1 = (j - 2) + 1 := by omega
        rw [hjpow, pow_succ]
        field_simp
      have hKepsDelta : K * eps ≤ delta ^ 2 := by
        have hsum_eq :
            ((L + sigma ^ 2) / K) * (deltaSeq d c j) ^ 2 / (L + sigma ^ 2) =
              (deltaSeq d c j) ^ 2 / K := by
          field_simp
        have hleDiv : eps ≤ (deltaSeq d c j) ^ 2 / K := by
          have hs := hscale
          rw [hsum_eq] at hs
          exact hs
        have hmul := mul_le_mul_of_nonneg_left hleDiv (le_of_lt hKpos)
        have hcancel :
            K * ((deltaSeq d c j) ^ 2 / K) = (deltaSeq d c j) ^ 2 := by
          field_simp
        rw [hcancel] at hmul
        simpa [hdeltaSeqEq] using hmul
      let M : ENNReal := LocalPackingNumber μ F r (2 * c)
      have hlocalEq : localScale d j = r := by
        dsimp [r]
        unfold localScale
        have hjpow : j - 1 = (j - 2) + 1 := by omega
        rw [hjpow, pow_succ]
        field_simp
      have hMlocal : LocalPackingNumber μ F (localScale d j) (2 * c) = M := by
        dsimp [M, r]
        rw [hlocalEq]
      by_cases hMtop : M = ⊤
      · have hExpPos : 0 < Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2) :=
          Real.exp_pos _
        have hExpNZ :
            ENNReal.ofReal
              (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2)) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr hExpPos).ne'
        have hFinal :
            4 * M ^ 2 *
                ENNReal.ofReal
                  (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2)) = ⊤ := by
          rw [hMtop]
          have htopCoeff : (4 : ENNReal) * (⊤ : ENNReal) ^ 2 = ⊤ := by simp
          rw [htopCoeff, ENNReal.top_mul hExpNZ]
        rw [hMlocal, hFinal]
        exact le_top
      · have hlocalmono : LocalPackingNumber μ F r c ≤
            LocalPackingNumber μ F r (2 * c) := by
          unfold LocalPackingNumber
          apply iSup_le
          intro f
          apply le_iSup_of_le f
          unfold packingNumberL2
          apply iSup_le
          intro S
          apply le_iSup_of_le S
          by_cases hS : IsPackingIn μ
              {g | g ∈ F ∧ l2Dist μ f.1 g ≤ r} (r / c) S
          · have hr2 : r / (2 * c) ≤ r / c := by
              have hr2eq : r / (2 * c) = (r / c) * (1 / 2) := by
                field_simp
              have hnon : 0 ≤ r / c := div_nonneg (le_of_lt hrpos) (le_of_lt hcpos)
              rw [hr2eq]
              nlinarith
            have hS2 : IsPackingIn μ
                {g | g ∈ F ∧ l2Dist μ f.1 g ≤ r} (r / (2 * c)) S := by
              refine ⟨hS.1, ?_⟩
              intro x hx y hy hne
              exact le_trans hr2 (hS.2 x hx y hy hne)
            simp only [if_pos hS, if_pos hS2]
            exact le_rfl
          · simp only [if_neg hS]
            exact zero_le _
        let Pj : Finset (Func p chi) :=
          (tree.level (j - 1)).filter (fun u => l2Dist μ fstar u ≤ r)
        have hPcard_c : (Pj.card : ENNReal) ≤ LocalPackingNumber μ F r c := by
          have hExt :=
            ext_lemma_3_4_lemma_3_2_of_prasadan_and_neykov_2026_4e38c0b2
              p chi hchi μ hμ F hF hstar c hc d ⟨hbdd, hsup, hdnonneg⟩
              tree j h2j htree' fstar hfstar
          simpa [Pj, r, closedBallL2] using hExt
        have hPcard_M : (Pj.card : ENNReal) ≤ M := by
          dsimp [M]
          exact le_trans hPcard_c hlocalmono
        have hM1 : (1 : ENNReal) ≤ M := by
          let target : Set (Func p chi) :=
            {g | g ∈ F ∧ l2Dist μ fstar g ≤ r}
          let S0 : Finset (Func p chi) := {fstar}
          have hfmem : fstar ∈ target := by
            refine ⟨hfstar, ?_⟩
            rw [hl2self fstar]
            exact le_of_lt hrpos
          have hS0pin : IsPackingIn μ target (r / (2 * c)) S0 := by
            refine ⟨?_, ?_⟩
            · intro g hg
              have hg' : g = fstar := by simpa [S0] using hg
              rw [hg']
              exact hfmem
            · intro f hf g hg hne
              have hf' : f = fstar := by simpa [S0] using hf
              have hg' : g = fstar := by simpa [S0] using hg
              subst f
              subst g
              exact (hne rfl).elim
          let center : {f : Func p chi // f ∈ F} := ⟨fstar, hfstar⟩
          have hpack : (1 : ENNReal) ≤
              packingNumberL2 μ target (r / (2 * c)) := by
            unfold packingNumberL2
            apply le_iSup_of_le S0
            simp [hS0pin, S0]
          change (1 : ENNReal) ≤ LocalPackingNumber μ F r (2 * c)
          unfold LocalPackingNumber
          exact le_iSup_of_le center hpack
        by_cases hrho_ge1 : 1 ≤ pairRho L sigma a n delta
        · have hExpEq :
              Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2) =
                Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2))) := by
            rw [hetaSq]
            congr 1
            ring
          have hExpQuarter :
              (1 / 4 : ℝ) ≤
                Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2) := by
            unfold pairRho at hrho_ge1
            rw [← hExpEq] at hrho_ge1
            nlinarith
          have hM2 : (1 : ENNReal) ≤ M ^ 2 := by
            have hmul : (1 : ENNReal) * 1 ≤ M * M :=
              mul_le_mul hM1 hM1 (zero_le (1 : ENNReal)) (zero_le M)
            simpa [pow_two] using hmul
          have hEreal :
              ENNReal.ofReal (1 / 4) ≤
                ENNReal.ofReal
                  (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2)) :=
            ENNReal.ofReal_le_ofReal hExpQuarter
          have hprod :
              (1 : ENNReal) * ENNReal.ofReal (1 / 4) ≤
                M ^ 2 * ENNReal.ofReal
                  (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2)) :=
            mul_le_mul hM2 hEreal (zero_le _) (zero_le _)
          have hprod' :
              ENNReal.ofReal (1 / 4) ≤
                M ^ 2 * ENNReal.ofReal
                  (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2)) := by
            simpa using hprod
          have h4 : (4 : ENNReal) * ENNReal.ofReal (1 / 4) ≤
              4 * (M ^ 2 * ENNReal.ofReal
                (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2))) :=
            mul_le_mul (le_rfl : (4 : ENNReal) ≤ 4) hprod' (zero_le _) (zero_le _)
          have hfourQuarter :
              (4 : ENNReal) * ENNReal.ofReal (1 / 4) = 1 := by
            rw [show (4 : ENNReal) = ENNReal.ofReal (4 : ℝ) by norm_num,
              ← ENNReal.ofReal_mul (by norm_num)]
            norm_num
          rw [hfourQuarter] at h4
          have hRHS :
              (1 : ENNReal) ≤
                4 * M ^ 2 *
                  ENNReal.ofReal
                    (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2)) := by
            simpa [mul_assoc] using h4
          haveI : IsProbabilityMeasure Q := hQ.1
          have hQle1 :
              Q {q : ObsSample p chi n × ObsSample p chi n |
                  ¬ failureEvent μ sel fstar d (j - 1) q.2 ∧
                    failureEvent μ sel fstar d j q.2} ≤ 1 := by
            calc
              Q {q : ObsSample p chi n × ObsSample p chi n |
                  ¬ failureEvent μ sel fstar d (j - 1) q.2 ∧
                    failureEvent μ sel fstar d j q.2}
                  ≤ Q Set.univ := measure_mono (Set.subset_univ _)
              _ = 1 := by simp
          rw [hMlocal]
          exact le_trans hQle1 hRHS
        · have hpair_sq_le : ∀ f ∈ F, ∀ g ∈ F, (l2Dist μ f g) ^ 2 ≤ L := by
            intro f hf g hg
            let h : Covariate p chi → ℝ := fun x => f x - g x
            let A : ENNReal :=
              ∫⁻ x : Covariate p chi, ENNReal.ofReal ((h x) ^ 2) ∂μ
            let B : ENNReal :=
              ∫⁻ x : Covariate p chi, ENNReal.ofReal (|h x| ^ 4) ∂μ
            have hmeas : Measurable h := (hF f hf).1.sub (hF g hg).1
            have hmem : MemLp h 2 μ := (hF f hf).2.sub (hF g hg).2
            have hBern2 : B ≤ ENNReal.ofReal L * A := by
              have hb := hBern 2 (by norm_num) f hf g hg
              simpa [B, A, h] using hb
            have hpoint2 : ∀ x : Covariate p chi,
                ‖h x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((h x) ^ 2) := by
              intro x
              rw [Real.enorm_eq_ofReal_abs]
              have hnon : 0 ≤ |h x| := abs_nonneg _
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
              rw [← ENNReal.ofReal_pow hnon]
              congr 1
              exact sq_abs _
            have hpoint4 : ∀ x : Covariate p chi,
                ‖h x‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (|h x| ^ 4) := by
              intro x
              rw [Real.enorm_eq_ofReal_abs]
              have hnon : 0 ≤ |h x| := abs_nonneg _
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
              rw [← ENNReal.ofReal_pow hnon]
            have hAnorm : eLpNorm h (2 : ENNReal) μ = A ^ ((1 : ℝ) / 2) := by
              rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm
                (by norm_num : (2 : ENNReal) ≠ 0)
                (by norm_num : (2 : ENNReal) ≠ ⊤)]
              have hInt :
                  (∫⁻ x : Covariate p chi, ‖h x‖ₑ ^ (2 : ENNReal).toReal ∂μ) = A := by
                have htwo : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
                rw [htwo]
                dsimp [A]
                congr 1 with x
                exact hpoint2 x
              rw [hInt]
              norm_num
            have hBnorm : eLpNorm h (4 : ENNReal) μ = B ^ ((1 : ℝ) / 4) := by
              rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm
                (by norm_num : (4 : ENNReal) ≠ 0)
                (by norm_num : (4 : ENNReal) ≠ ⊤)]
              have hInt :
                  (∫⁻ x : Covariate p chi, ‖h x‖ₑ ^ (4 : ENNReal).toReal ∂μ) = B := by
                have hfour : (4 : ENNReal).toReal = (4 : ℝ) := by norm_num
                rw [hfour]
                dsimp [B]
                congr 1 with x
                exact hpoint4 x
              rw [hInt]
              norm_num
            have hnormle : eLpNorm h (2 : ENNReal) μ ≤ eLpNorm h (4 : ENNReal) μ :=
              MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le
                (by norm_num : (2 : ENNReal) ≤ 4) hmeas.aestronglyMeasurable
            have hfrac : A ^ ((1 : ℝ) / 2) ≤ B ^ ((1 : ℝ) / 4) := by
              simpa [hAnorm, hBnorm] using hnormle
            have hpow4 :
                (A ^ ((1 : ℝ) / 2)) ^ (4 : ℝ) ≤
                  (B ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) :=
              ENNReal.rpow_le_rpow hfrac (by norm_num)
            rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow4
            norm_num at hpow4
            have hA2leB : A ^ 2 ≤ B := by
              simpa [ENNReal.rpow_natCast] using hpow4
            have hA_lt : A < ⊤ := by
              have hlt :=
                MeasureTheory.lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
                  (f := h) (p := (2 : ENNReal)) (by norm_num) (by norm_num)
                  hmem.eLpNorm_lt_top
              have htwo : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
              rw [htwo] at hlt
              have hInt :
                  (∫⁻ x : Covariate p chi, ‖h x‖ₑ ^ (2 : ℝ) ∂μ) = A := by
                dsimp [A]
                congr 1 with x
                exact hpoint2 x
              rwa [hInt] at hlt
            have hA_ne_top : A ≠ ⊤ := ne_of_lt hA_lt
            have hRA_ne_top : ENNReal.ofReal L * A ≠ ⊤ := by
              exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_ne_top
            have hRA_lt : ENNReal.ofReal L * A < ⊤ :=
              lt_top_iff_ne_top.mpr hRA_ne_top
            have hB_ne_top : B ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hBern2 hRA_lt)
            have hreal1 : (A ^ 2).toReal ≤ B.toReal :=
              ENNReal.toReal_mono hB_ne_top hA2leB
            have hreal2 : B.toReal ≤ (ENNReal.ofReal L * A).toReal :=
              ENNReal.toReal_mono hRA_ne_top hBern2
            have hAreal_sq : (A ^ 2).toReal = A.toReal ^ 2 := by
              simp
            have hprodreal :
                (ENNReal.ofReal L * A).toReal = L * A.toReal := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hL)]
            have hreal : A.toReal ^ 2 ≤ L * A.toReal := by
              rw [hAreal_sq] at hreal1
              rw [hprodreal] at hreal2
              exact le_trans hreal1 hreal2
            have hAleL : A.toReal ≤ L := by
              rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := A)) with h0 | hpos
              · rw [← h0]
                exact le_of_lt hL
              · by_contra hcon
                push_neg at hcon
                have hmul := mul_lt_mul_of_pos_right hcon hpos
                nlinarith [hreal, hmul]
            dsimp [l2Dist]
            rw [Real.sq_sqrt (ENNReal.toReal_nonneg (a := A))]
            exact hAleL
          have hdist_le_sqrt : ∀ f ∈ F, ∀ g ∈ F, l2Dist μ f g ≤ Real.sqrt L := by
            intro f hf g hg
            have hsq := hpair_sq_le f hf g hg
            rw [← Real.sq_sqrt (le_of_lt hL)] at hsq
            have habs : |l2Dist μ f g| ≤ |Real.sqrt L| := sq_le_sq.mp hsq
            have hxnon : 0 ≤ l2Dist μ f g := by
              dsimp [l2Dist]
              exact Real.sqrt_nonneg _
            have hsnon : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
            simpa [abs_of_nonneg hxnon, abs_of_nonneg hsnon] using habs
          have hsetne : (pairwiseL2Distances μ F).Nonempty :=
            ⟨l2Dist μ fstar fstar, ⟨fstar, hfstar, fstar, hfstar, rfl⟩⟩
          have hsup_le : sSup (pairwiseL2Distances μ F) ≤ Real.sqrt L := by
            apply csSup_le hsetne
            intro x hx
            rcases hx with ⟨f, hf, g, hg, rfl⟩
            exact hdist_le_sqrt f hf g hg
          have hd_le_sqrt : d ≤ Real.sqrt L := by
            rw [hsup]
            exact hsup_le
          have hd_sq_le_L : d ^ 2 ≤ L := by
            have hp := pow_le_pow_left₀ hdnonneg hd_le_sqrt 2
            simpa [Real.sq_sqrt (le_of_lt hL)] using hp
          have hcge8 : (8 : ℝ) ≤ c := by linarith
          have hpowe : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 2) := by
            exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          have hden_ge : (8 : ℝ) ≤ (2 : ℝ) ^ (j - 2) * c := by
            have hm := mul_le_mul_of_nonneg_right hpowe (le_of_lt hcpos)
            nlinarith [hm, hcge8]
          have hdenpos : 0 < (2 : ℝ) ^ (j - 2) * c := by positivity
          have hdelta_le : delta ≤ d / 8 := by
            dsimp [delta]
            rw [div_le_iff₀ hdenpos]
            have hd8non : 0 ≤ d / 8 := by positivity
            have hm := mul_le_mul_of_nonneg_left hden_ge hd8non
            have hsimp : (d / 8) * 8 = d := by ring
            nlinarith [hm, hsimp]
          have hdelta_sq_le : delta ^ 2 ≤ d ^ 2 / 64 := by
            have hp := pow_le_pow_left₀ (le_of_lt hdeltaPos) hdelta_le 2
            have hcalc : (d / 8) ^ 2 = d ^ 2 / 64 := by
              field_simp
              ring
            simpa [hcalc] using hp
          have hdelta_sq_le_L : delta ^ 2 ≤ L / 64 := by
            nlinarith [hdelta_sq_le, hd_sq_le_L]
          have hratio_le : delta ^ 2 / (L + sigma ^ 2) ≤ (1 : ℝ) / 64 := by
            have h1 : delta ^ 2 / (L + sigma ^ 2) ≤
                (L / 64) / (L + sigma ^ 2) :=
              div_le_div_of_nonneg_right hdelta_sq_le_L (le_of_lt hLsigma)
            have h2 : (L / 64) / (L + sigma ^ 2) ≤ (1 : ℝ) / 64 := by
              have hsumne : L + sigma ^ 2 ≠ 0 := ne_of_gt hLsigma
              field_simp [hsumne]
              nlinarith [sq_nonneg sigma]
            exact le_trans h1 h2
          have hratio_nonneg : 0 ≤ delta ^ 2 / (L + sigma ^ 2) := by positivity
          have ha_ratio_le :
              a * (delta ^ 2 / (L + sigma ^ 2)) ≤ (1 : ℝ) / 12288 := by
            have hm := mul_le_mul ha1 hratio_le hratio_nonneg (by norm_num)
            norm_num at hm ⊢
            exact hm
          have hnnon : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hExpLower1 :
              Real.exp (-(n : ℝ) / 2) ≤ Real.exp (-(n : ℝ) / 12288) := by
            apply Real.exp_le_exp.mpr
            nlinarith
          have hExpLower2 :
              Real.exp (-(n : ℝ) / 12288) ≤
                Real.exp (-(a * (n : ℝ) * (delta ^ 2 / (L + sigma ^ 2)))) := by
            apply Real.exp_le_exp.mpr
            have hm := mul_le_mul_of_nonneg_right ha_ratio_le hnnon
            nlinarith [hm]
          have hExpLower3 :
              Real.exp (-(n : ℝ) / 2) / 16 ≤ Real.exp (-(n : ℝ) / 2) := by
            have hp := Real.exp_pos (-(n : ℝ) / 2)
            nlinarith [hp]
          have hExpLower :
              Real.exp (-(n : ℝ) / 2) / 16 ≤
                Real.exp (-(a * (n : ℝ) * (delta ^ 2 / (L + sigma ^ 2)))) :=
            le_trans hExpLower3 (le_trans hExpLower1 hExpLower2)
          have hExpArgEq :
              a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2) =
                a * (n : ℝ) * (delta ^ 2 / (L + sigma ^ 2)) := by
            ring
          have hpairPos : 0 < pairRho L sigma a n delta := by
            unfold pairRho
            positivity
          have hpairLower :
              Real.exp (-(n : ℝ) / 2) / 4 ≤ pairRho L sigma a n delta := by
            unfold pairRho
            rw [hExpArgEq]
            nlinarith [hExpLower]
          have hpairLt : pairRho L sigma a n delta < 1 := lt_of_not_ge hrho_ge1
          have hratioExp :
              4 / pairRho L sigma a n delta =
                Real.exp (a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2)) := by
            unfold pairRho
            rw [Real.exp_neg]
            have hexpne : Real.exp
                (a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2)) ≠ 0 :=
              ne_of_gt (Real.exp_pos _)
            field_simp [hexpne]
          have hlogEq :
              Real.log (4 / pairRho L sigma a n delta) / (n : ℝ) =
                a * delta ^ 2 / (L + sigma ^ 2) := by
            rw [hratioExp, Real.log_exp]
            have hnne : (n : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.ne_of_gt hn)
            field_simp [hnne]
          have hpairZetaLt : pairZeta L sigma a eps n delta < (1 : ℝ) / 4 := by
            dsimp [pairZeta]
            rw [if_neg hrho_ge1, mul_div_assoc, hlogEq]
            have ha_ratio_le' :
                a * delta ^ 2 / (L + sigma ^ 2) ≤ (1 : ℝ) / 12288 := by
              simpa [mul_div_assoc] using ha_ratio_le
            have heps8 : 8 * eps ≤ (1 : ℝ) / 8 := by linarith
            have hterm : 24 * (a * delta ^ 2 / (L + sigma ^ 2)) ≤
                (1 : ℝ) / 512 := by nlinarith [ha_ratio_le']
            nlinarith
          have hprunedFmain : ∀ (rad : ℝ) (prelim : List (Func p chi × Func p chi)),
              (∀ pair ∈ prelim, pair.2 ∈ F) →
              ∀ pair ∈ prunedEdges μ rad prelim, pair.2 ∈ F := by
            intro rad prelim hpre
            let step :
                List (Func p chi × Func p chi) × List (Func p chi) →
                Func p chi × Func p chi →
                List (Func p chi × Func p chi) × List (Func p chi) :=
              fun state pair =>
                match state.2.find? (fun u => decide (l2Dist μ pair.2 u ≤ rad)) with
                | some u => (state.1 ++ [(pair.1, u)], state.2)
                | none => (state.1 ++ [pair], state.2 ++ [pair.2])
            have hfold : ∀ (l : List (Func p chi × Func p chi))
                (state : List (Func p chi × Func p chi) × List (Func p chi)),
                (∀ pair ∈ state.1, pair.2 ∈ F) →
                (∀ x ∈ state.2, x ∈ F) →
                (∀ pair ∈ l, pair.2 ∈ F) →
                ∀ pair ∈ (l.foldl step state).1, pair.2 ∈ F := by
              intro l
              induction l with
              | nil =>
                  intro state h1 h2 hl
                  simpa using h1
              | cons aa tt ih =>
                  intro state h1 h2 hl
                  have haF : aa.2 ∈ F := hl aa (by simp)
                  have ht : ∀ pair ∈ tt, pair.2 ∈ F := by
                    intro pair hp
                    exact hl pair (by simp [hp])
                  apply ih (step state aa) ?_ ?_ ht
                  · intro pair hpair
                    cases hlook : state.2.find?
                        (fun u => decide (l2Dist μ aa.2 u ≤ rad)) with
                    | none =>
                        simp only [step, hlook, List.mem_append,
                          List.mem_singleton] at hpair
                        rcases hpair with hpair | rfl
                        · exact h1 pair hpair
                        · exact haF
                    | some u =>
                        have huMem : u ∈ state.2 := List.mem_of_find?_eq_some hlook
                        simp only [step, hlook, List.mem_append,
                          List.mem_singleton] at hpair
                        rcases hpair with hpair | ⟨rfl, rfl⟩
                        · exact h1 pair hpair
                        · exact h2 u huMem
                  · intro x hx
                    cases hlook : state.2.find?
                        (fun u => decide (l2Dist μ aa.2 u ≤ rad)) with
                    | none =>
                        simp only [step, hlook, List.mem_append,
                          List.mem_singleton] at hx
                        rcases hx with hx | rfl
                        · exact h2 x hx
                        · exact haF
                    | some u =>
                        simp only [step, hlook] at hx
                        exact h2 x hx
            have hres : prunedEdges μ rad prelim =
                (prelim.foldl step ([], [])).1 := rfl
            rw [hres]
            exact hfold prelim ([], []) (by simp) (by simp) hpre
          have hselLevelMain : ∀ data : ObsSample p chi n, ∀ k, 1 ≤ k → k ≤ j →
              sel data k ∈ tree.level k := by
            intro data k
            induction k with
            | zero =>
                intro hk1
                omega
            | succ k ih =>
                intro hk1 hkj
                cases k with
                | zero =>
                    have h1 : sel data 1 = tree.root := (hsel data).1
                    have : sel data 1 ∈ ({tree.root} : Finset (Func p chi)) := by
                      simp [h1]
                    simpa [hlevel1] using this
                | succ k' =>
                    have hlt : Nat.succ k' < j := by omega
                    have hchild := (hsel data).2 (Nat.succ k') (by omega) hlt
                    rcases hchild with ⟨_, hselMem, _, _⟩
                    by_cases hk'' : k' = 0
                    · subst k'
                      have h2j' : 2 ≤ j := by omega
                      obtain ⟨_, hoffroot, _⟩ := hlev2 h2j'
                      have hmemLevel2 : sel data 2 ∈ tree.level 2 := by
                        have hsel1 : sel data 1 = tree.root := (hsel data).1
                        have hmemOff : sel data 2 ∈ tree.offspring 1 tree.root := by
                          simpa [hsel1] using hselMem
                        simpa [hoffroot] using hmemOff
                      exact hmemLevel2
                    · have h3 : 3 ≤ Nat.succ (Nat.succ k') := by omega
                      obtain ⟨prelim, _, hlevelEq, hoffEq⟩ :=
                        hstep (Nat.succ (Nat.succ k')) h3 hkj
                      have hidx : Nat.succ (Nat.succ k') - 1 = Nat.succ k' := by omega
                      have hoffEq' := hoffEq (sel data (Nat.succ k'))
                      simp only [hidx] at hoffEq'
                      have hmemOff := hselMem
                      rw [hoffEq'] at hmemOff
                      have hmemPair :
                          (sel data (Nat.succ k'), sel data (Nat.succ (Nat.succ k'))) ∈
                            prunedEdges μ
                              (d / ((2 : ℝ) ^ (Nat.succ (Nat.succ k') - 1) * c)) prelim := by
                        simpa [edgesChildren] using hmemOff
                      have hmemSurv :
                          sel data (Nat.succ (Nat.succ k')) ∈
                            survivingLevel (prunedEdges μ
                              (d / ((2 : ℝ) ^ (Nat.succ (Nat.succ k') - 1) * c)) prelim) := by
                        simp only [survivingLevel, List.mem_toFinset, List.mem_map]
                        exact ⟨(sel data (Nat.succ k'), sel data (Nat.succ (Nat.succ k'))),
                          hmemPair, rfl⟩
                      simpa [hlevelEq] using hmemSurv
          have hpairle : ∀ f ∈ F, ∀ g ∈ F, l2Dist μ f g ≤ d := by
            intro f hf g hg
            have hmemPair : l2Dist μ f g ∈ pairwiseL2Distances μ F :=
              ⟨f, hf, g, hg, rfl⟩
            rw [hsup]
            exact le_csSup hbdd hmemPair
          have hpack_le_M : ∀ (center : Func p chi), center ∈ F →
              ∀ (T : Finset (Func p chi)),
                (↑T : Set (Func p chi)) ⊆ F →
                (∀ v ∈ T, l2Dist μ center v ≤ r) →
                IsPacking μ (r / (2 * c)) T →
                (T.card : ENNReal) ≤ M := by
            intro center hcenter T hTsub hTball hTpack
            let target : Set (Func p chi) :=
              {g | g ∈ F ∧ l2Dist μ center g ≤ r}
            have hpin : IsPackingIn μ target (r / (2 * c)) T := by
              refine ⟨?_, hTpack⟩
              intro v hv
              exact ⟨hTsub hv, hTball v hv⟩
            have h1 : (T.card : ENNReal) ≤
                packingNumberL2 μ target (r / (2 * c)) := by
              unfold packingNumberL2
              apply le_iSup_of_le T
              simp [hpin]
            have h2 : packingNumberL2 μ target (r / (2 * c)) ≤
                LocalPackingNumber μ F r (2 * c) := by
              unfold LocalPackingNumber
              exact le_iSup_of_le
                (⟨center, hcenter⟩ : {f : Func p chi // f ∈ F}) le_rfl
            exact le_trans h1 h2
          have hEventBound :
              ∀ u ∈ Pj,
                Q {q : ObsSample p chi n × ObsSample p chi n |
                    sel q.2 (j - 1) = u ∧
                      failureEvent μ sel fstar d j q.2} ≤
                  4 * M *
                    ENNReal.ofReal
                      (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2)) := by
            intro u huPj
            rcases (Finset.mem_filter.mp huPj) with ⟨huLevel, hufar⟩
            let S : Finset (Func p chi) := tree.offspring (j - 1) u
            have hufar' : l2Dist μ u fstar ≤ r := by
              rw [hl2symm]
              exact hufar
            have hSfacts :
                (↑S : Set (Func p chi)) ⊆ F ∧
                (↑S : Set (Func p chi)) ⊆ (tree.level j : Set (Func p chi)) ∧
                (∀ g : Func p chi,
                    g ∈ closedBallL2 μ u r ∩ F →
                      ∃ v ∈ S, l2Dist μ g v ≤ delta) ∧
                ((S.card : ENNReal) ≤ M) := by
              by_cases h3j : 3 ≤ j
              · obtain ⟨prelim, hpre, hlevelEq, hoffEq⟩ :=
                  hstep j h3j le_rfl
                rcases hpre with ⟨_, hpairs, _⟩
                let edges := prunedEdges μ (d / ((2 : ℝ) ^ (j - 1) * c)) prelim
                have hpr : ∀ pair ∈ edges, pair.2 ∈ F :=
                  hprunedFmain _ prelim (fun pair hp => (hpairs pair hp).2.1)
                have hoffEqU : tree.offspring (j - 1) u = edgesChildren edges u := by
                  simpa [edges] using hoffEq u
                have hExt1 :=
                  statopia_math_node_521546224_23e61906
                    p chi hchi μ hμ F hF hstar d c hdpos hcpos
                    ⟨hbdd, hsup, hdnonneg⟩ j h3j tree htree' u huLevel
                have hcoverJ : ∀ g : Func p chi,
                    g ∈ closedBallL2 μ u r ∩ F →
                      ∃ v ∈ S, l2Dist μ g v ≤ delta := by
                  intro g hg
                  have hg' : g ∈ closedBallL2 μ u (d / (2 : ℝ) ^ (j - 2)) ∩ F := by
                    simpa [r] using hg
                  have hres := hExt1.1 g hg'
                  simpa [S, delta] using hres
                have hcardJ : (S.card : ENNReal) ≤ M := by
                  have := hExt1.2
                  simpa [S, M, r] using this
                have hsubFj : (↑S : Set (Func p chi)) ⊆ F := by
                  intro v hv
                  have hv' : v ∈ edgesChildren edges u := by
                    simpa [S, hoffEqU] using hv
                  have hpair : (u, v) ∈ edges := by
                    simpa [edgesChildren] using hv'
                  exact hpr (u, v) hpair
                have hsubLevelj :
                    (↑S : Set (Func p chi)) ⊆ (tree.level j : Set (Func p chi)) := by
                  intro v hv
                  have hv' : v ∈ edgesChildren edges u := by
                    simpa [S, hoffEqU] using hv
                  have hpair : (u, v) ∈ edges := by
                    simpa [edgesChildren] using hv'
                  have hsurv : v ∈ survivingLevel edges := by
                    simp only [survivingLevel, List.mem_toFinset, List.mem_map]
                    exact ⟨(u, v), hpair, rfl⟩
                  have hlev : v ∈ tree.level j := by
                    simpa [hlevelEq, edges] using hsurv
                  simpa using hlev
                exact ⟨hsubFj, hsubLevelj, hcoverJ, hcardJ⟩
              · have hj2 : j = 2 := by omega
                subst j
                have huRoot : u = tree.root := by
                  have : u ∈ ({tree.root} : Finset (Func p chi)) := by
                    simpa [hlevel1] using huLevel
                  simpa using this
                subst u
                obtain ⟨hmax, hoffroot, _⟩ := hlev2 (by omega : 2 ≤ 2)
                have hS_eq : S = tree.level 2 := by
                  dsimp [S]
                  simpa using hoffroot
                have hdelta2 : delta = d / c := by
                  dsimp [delta]
                  norm_num
                have hSsubF2 : (↑S : Set (Func p chi)) ⊆ F := by
                  intro v hv
                  have hv' : v ∈ tree.level 2 := by simpa [hS_eq] using hv
                  exact hmax.1.1 hv'
                have hSsubLevel2 :
                    (↑S : Set (Func p chi)) ⊆ (tree.level 2 : Set (Func p chi)) := by
                  intro v hv
                  simpa [hS_eq] using hv
                have hcover2 : ∀ g : Func p chi,
                    g ∈ closedBallL2 μ tree.root r ∩ F →
                      ∃ v ∈ S, l2Dist μ g v ≤ delta := by
                  intro g hg
                  have hgF : g ∈ F := hg.2
                  have hposR : 0 < d / c := by positivity
                  have hcov := hmax.2
                  unfold maximalCoverage at hcov
                  rw [if_pos hposR] at hcov
                  have hres := hcov g hgF
                  rcases hres with ⟨v, hvLevel2, hvlt⟩
                  refine ⟨v, ?_, ?_⟩
                  · simpa [hS_eq] using hvLevel2
                  · rw [hdelta2]
                    exact le_of_lt hvlt
                have hcard2 : (S.card : ENNReal) ≤ M := by
                  have hp := hmax.1.2
                  have hsep : d / (2 * c) ≤ d / c := by
                    have h2c : 0 < 2 * c := by positivity
                    rw [div_le_div_iff₀ h2c hcpos]
                    nlinarith [hdpos]
                  have hpack2 : IsPacking μ (r / (2 * c)) S := by
                    intro f hf g hg hne
                    have hf' : f ∈ tree.level 2 := by simpa [hS_eq] using hf
                    have hg' : g ∈ tree.level 2 := by simpa [hS_eq] using hg
                    have hle := hp f hf' g hg' hne
                    have hr_eq : r = d := by dsimp [r]; norm_num
                    rw [hr_eq]
                    exact le_trans hsep hle
                  exact hpack_le_M tree.root hrootF S hSsubF2
                    (fun v hv => by
                      rw [show r = d by dsimp [r]; norm_num]
                      exact hpairle tree.root hrootF v (hSsubF2 hv))
                    hpack2
                exact ⟨hSsubF2, hSsubLevel2, hcover2, hcard2⟩
            rcases hSfacts with ⟨hSsubF, hSsubLevel, hcover, hScard⟩
            have hball : fstar ∈ closedBallL2 μ u r ∩ F := by
              refine ⟨?_, hfstar⟩
              simpa [closedBallL2] using hufar'
            rcases hcover fstar hball with ⟨g0, hg0S, hg0dist⟩
            have hg0dist' : l2Dist μ g0 fstar ≤ delta := by
              simpa [hl2symm g0 fstar] using hg0dist
            have hSnonempty : S.Nonempty := ⟨g0, hg0S⟩
            have hrankS : ∀ f ∈ S, ∀ g ∈ S,
                tree.nodeRank f = tree.nodeRank g → f = g := by
              intro f hf g hg hrank
              exact hrankInj j hj le_rfl f (hSsubLevel hf) g (hSsubLevel hg) hrank
            have hCanExists : ∀ data : ObsSample p chi n,
                ∃ f ∈ S,
                  (∀ g ∈ S,
                    discrepancy μ L sigma a c eps delta data f S ≤
                      discrepancy μ L sigma a c eps delta data g S) ∧
                  (∀ g ∈ S,
                    discrepancy μ L sigma a c eps delta data g S =
                        discrepancy μ L sigma a c eps delta data f S →
                      tree.nodeRank f ≤ tree.nodeRank g) := by
              intro data
              obtain ⟨f0, hf0mem, hf0min⟩ :=
                Finset.exists_min_image S
                  (fun f => discrepancy μ L sigma a c eps delta data f S) hSnonempty
              let A : Finset (Func p chi) :=
                S.filter (fun f =>
                  discrepancy μ L sigma a c eps delta data f S =
                    discrepancy μ L sigma a c eps delta data f0 S)
              have hAne : A.Nonempty := by
                refine ⟨f0, ?_⟩
                simp [A, hf0mem]
              obtain ⟨f1, hf1A, hf1min⟩ :=
                Finset.exists_min_image A tree.nodeRank hAne
              have hf1S : f1 ∈ S := (Finset.mem_filter.mp hf1A).1
              have hf1Eq :
                  discrepancy μ L sigma a c eps delta data f1 S =
                    discrepancy μ L sigma a c eps delta data f0 S :=
                (Finset.mem_filter.mp hf1A).2
              refine ⟨f1, hf1S, ?_, ?_⟩
              · intro g hg
                calc
                  discrepancy μ L sigma a c eps delta data f1 S =
                      discrepancy μ L sigma a c eps delta data f0 S := hf1Eq
                  _ ≤ discrepancy μ L sigma a c eps delta data g S := hf0min g hg
              · intro g hg hEq
                have hgA : g ∈ A := by
                  simp only [A, Finset.mem_filter]
                  refine ⟨hg, ?_⟩
                  rw [hEq, hf1Eq]
                exact hf1min g hgA
            let selCan : ObsSample p chi n → Func p chi :=
              fun data => Classical.choose (hCanExists data)
            have hselCanSpec : ∀ data : ObsSample p chi n,
                selCan data ∈ S ∧
                  (∀ g ∈ S,
                    discrepancy μ L sigma a c eps delta data (selCan data) S ≤
                      discrepancy μ L sigma a c eps delta data g S) ∧
                  (∀ g ∈ S,
                    discrepancy μ L sigma a c eps delta data g S =
                        discrepancy μ L sigma a c eps delta data (selCan data) S →
                      tree.nodeRank (selCan data) ≤ tree.nodeRank g) :=
              fun data => Classical.choose_spec (hCanExists data)
            have hselCanMem : ∀ data : ObsSample p chi n, selCan data ∈ S :=
              fun data => (hselCanSpec data).1
            have hselCanMin : ∀ data : ObsSample p chi n, ∀ f ∈ S,
                discrepancy μ L sigma a c eps delta data (selCan data) S ≤
                  discrepancy μ L sigma a c eps delta data f S :=
              fun data => (hselCanSpec data).2.1
            have hselCanTie : ∀ data : ObsSample p chi n, ∀ f ∈ S,
                discrepancy μ L sigma a c eps delta data f S =
                    discrepancy μ L sigma a c eps delta data (selCan data) S →
                  tree.nodeRank (selCan data) ≤ tree.nodeRank f :=
              fun data => (hselCanSpec data).2.2
            have hScard_ge1 : 1 ≤ S.card := by
              have := Finset.card_pos.mpr ⟨g0, hg0S⟩
              omega
            have hCanBound :=
              hKprop p chi hchi μ hμ F hF hstar hBern d
                ⟨hbdd, hsup, hdnonneg⟩ n hn hEven eps heps0 heps64
                delta hdeltaPos hKepsDelta hpairPos hpairLt hpairLower
                hpairZetaLt fstar hfstar S.card hScard_ge1 S rfl hSsubF
                ⟨g0, hg0S, hg0dist'⟩ tree.nodeRank hrankS selCan hselCanMem
                hselCanMin hselCanTie
            have hmeasFibers :
                ∀ f ∈ S,
                  MeasurableSet {data : ObsSample p chi n | selCan data = f} := by
              have hSortedCount : ∀ (l : List ℝ), l.Pairwise (fun a b => a ≤ b) →
                  ∀ (j : ℕ), 1 ≤ j → j ≤ l.length → ∀ t : ℝ,
                    (l.getD (j - 1) 0 ≤ t) ↔
                      j ≤ l.countP (fun x => decide (x ≤ t)) := by
                intro l
                induction l with
                | nil =>
                    intro _ j hj1 hjlen t
                    simp at hjlen
                    omega
                | cons aa rest ih =>
                    intro hp j hj1 hjlen t
                    simp only [List.pairwise_cons] at hp
                    rcases hp with ⟨hhead, hrest⟩
                    cases j with
                    | zero => omega
                    | succ k =>
                        cases k with
                        | zero =>
                            have hfirst : (aa :: rest).getD (Nat.succ 0 - 1) 0 = aa := by
                              simp
                            rw [hfirst]
                            simp only [List.countP_cons]
                            constructor
                            · intro haT
                              have hdec : decide (aa ≤ t) = true := by
                                exact decide_eq_true haT
                              simp [hdec]
                            · intro hcnt
                              by_contra hnot
                              have haNot : ¬ aa ≤ t := hnot
                              have hdec : decide (aa ≤ t) = false := by
                                exact decide_eq_false haNot
                              have hrestzero :
                                  rest.countP (fun x => decide (x ≤ t)) = 0 := by
                                apply List.countP_eq_zero.mpr
                                intro x hx hdecx
                                have hxT : x ≤ t := of_decide_eq_true hdecx
                                have hax : aa ≤ x := hhead x hx
                                exact haNot (le_trans hax hxT)
                              simp [hdec, hrestzero] at hcnt
                        | succ k' =>
                            have hjlen' : Nat.succ k' ≤ rest.length := by
                              simp only [List.length_cons] at hjlen
                              omega
                            have hget : (aa :: rest).getD (Nat.succ (Nat.succ k') - 1) 0 =
                                rest.getD (Nat.succ k' - 1) 0 := by
                              simp
                            rw [hget]
                            have hih := ih hrest (Nat.succ k') (by omega) hjlen' t
                            by_cases haT : aa ≤ t
                            · have hdec : decide (aa ≤ t) = true := decide_eq_true haT
                              rw [hih]
                              simp [List.countP_cons, hdec]
                            · have hdec : decide (aa ≤ t) = false := decide_eq_false haT
                              have hrestzero :
                                  rest.countP (fun x => decide (x ≤ t)) = 0 := by
                                apply List.countP_eq_zero.mpr
                                intro x hx hdecx
                                have hxT : x ≤ t := of_decide_eq_true hdecx
                                have hax : aa ≤ x := hhead x hx
                                exact haT (le_trans hax hxT)
                              rw [hih]
                              simp [List.countP_cons, hdec, hrestzero]
              have hOrderStatMeas : ∀ (m k : ℕ), 1 ≤ m → k ≤ m →
                  Measurable (fun z : Fin m → ℝ =>
                    nthOrderStat ((List.ofFn z).mergeSort
                      (fun x y => decide (x ≤ y))) k) := by
                intro m k hm hk
                apply measurable_of_Iic
                intro t
                let j : ℕ := if k = 0 then 1 else k
                have hj1 : 1 ≤ j := by
                  dsimp [j]
                  split_ifs with hk0
                  · omega
                  · omega
                have hjm : j ≤ m := by
                  dsimp [j]
                  split_ifs with hk0
                  · exact hm
                  · exact hk
                have hseteq :
                    {z : Fin m → ℝ |
                      nthOrderStat ((List.ofFn z).mergeSort
                        (fun x y => decide (x ≤ y))) k ≤ t} =
                    {z : Fin m → ℝ |
                      j ≤ (List.ofFn z).countP (fun x => decide (x ≤ t))} := by
                  ext z
                  let ls := (List.ofFn z).mergeSort (fun x y => decide (x ≤ y))
                  have hlen : ls.length = m := by
                    dsimp [ls]
                    simp
                  have hsorted : ls.Pairwise (fun a b => a ≤ b) := by
                    dsimp [ls]
                    have hs := List.sorted_mergeSort
                      (le := fun x y : ℝ => decide (x ≤ y))
                      (by
                        intro a b c hab hbc
                        simp only [decide_eq_true_eq] at hab hbc ⊢
                        exact le_trans hab hbc)
                      (by
                        intro a b
                        by_cases hab : a ≤ b
                        · have hab' : decide (a ≤ b) = true := decide_eq_true hab
                          simp [hab']
                        · have hba : b ≤ a := (le_total a b).resolve_left hab
                          have hba' : decide (b ≤ a) = true := decide_eq_true hba
                          simp [hba'])
                      (List.ofFn z)
                    simpa using hs
                  have hnth :
                      nthOrderStat ls k = ls.getD (j - 1) 0 := by
                    dsimp [nthOrderStat, j]
                    by_cases hk0 : k = 0 <;> simp [hk0]
                  have hiff := hSortedCount ls hsorted j hj1 (by simpa [hlen] using hjm) t
                  have hpermCount := List.Perm.countP_eq
                    (fun x : ℝ => decide (x ≤ t))
                    (List.mergeSort_perm (List.ofFn z)
                      (fun x y : ℝ => decide (x ≤ y)))
                  rw [hpermCount] at hiff
                  change nthOrderStat ls k ≤ t ↔
                    j ≤ (List.ofFn z).countP (fun x => decide (x ≤ t))
                  rw [hnth]
                  exact hiff
                change MeasurableSet {z : Fin m → ℝ |
                  nthOrderStat ((List.ofFn z).mergeSort
                    (fun x y => decide (x ≤ y))) k ≤ t}
                rw [hseteq]
                have hcardEq : ∀ z : Fin m → ℝ,
                    (List.ofFn z).countP (fun x => decide (x ≤ t)) =
                      (Finset.univ.filter (fun i : Fin m => z i ≤ t)).card := by
                  intro z
                  rw [List.countP_eq_length_filter, List.ofFn_eq_map, List.filter_map,
                    List.length_map]
                  change (List.filter (fun i : Fin m => decide (z i ≤ t))
                    (List.finRange m)).length =
                    (Finset.univ.filter (fun i : Fin m => z i ≤ t)).card
                  rw [← List.toFinset_card_of_nodup
                    (List.Nodup.filter (fun i : Fin m => decide (z i ≤ t)) (List.nodup_finRange m))]
                  rw [List.toFinset_filter]
                  congr 1
                  ext i
                  simp [List.mem_toFinset, decide_eq_true_eq]
                have hsumMeas : Measurable (fun z : Fin m → ℝ =>
                    ∑ i : Fin m, if z i ≤ t then (1 : ℕ) else 0) := by
                  apply Finset.measurable_sum
                  intro i _
                  exact Measurable.ite
                    (measurableSet_le (measurable_pi_apply i) measurable_const)
                    measurable_const measurable_const
                have hcountMeas : Measurable (fun z : Fin m → ℝ =>
                    (Finset.univ.filter (fun i : Fin m => z i ≤ t)).card) := by
                  convert hsumMeas using 1
                  funext z
                  rw [Finset.card_filter]
                have hrewrite :
                    {z : Fin m → ℝ | j ≤ (List.ofFn z).countP
                        (fun x => decide (x ≤ t))} =
                    {z : Fin m → ℝ |
                      j ≤ (Finset.univ.filter (fun i : Fin m => z i ≤ t)).card} := by
                  ext z
                  simp [hcardEq z]
                rw [hrewrite]
                exact hcountMeas (measurableSet_le measurable_const measurable_id)
              intro f hfS
              let m : ℕ := n / 2
              have hm1 : 1 ≤ m := by
                rcases hEven with ⟨r, hr⟩
                dsimp [m]
                omega
              have h2m : 2 * m = n := by
                rcases hEven with ⟨r, hr⟩
                dsimp [m]
                omega
              have hmn : m ≤ n := by omega
              have htake_ofFn : ∀ z : Fin n → ℝ,
                  (List.ofFn z).take m =
                    List.ofFn (fun i : Fin m => z ⟨i.1, by have := i.2; omega⟩) := by
                intro z
                apply List.ext_getElem
                · simp [List.length_ofFn, Nat.min_eq_left hmn]
                · intro i hi1 hi2
                  simp only [List.getElem_take, List.getElem_ofFn]
              have hnsub : n - m = m := by omega
              have hsecond_ofFn : ∀ z : Fin n → ℝ,
                  ((List.ofFn z).drop m).take m =
                    List.ofFn (fun i : Fin m =>
                      z ⟨m + i.1, by have := i.2; omega⟩) := by
                intro z
                apply List.ext_getElem
                · simp [List.length_ofFn, hnsub]
                · intro i hi1 hi2
                  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
              let zeta : ℝ := pairZeta L sigma a eps n delta
              have hZetaLt : zeta < 1 / 4 := by simpa [zeta] using hpairZetaLt
              have hZetaNonneg : 0 ≤ zeta := by
                dsimp [zeta, pairZeta]
                by_cases hrho : 1 ≤ pairRho L sigma a n delta
                · rw [if_pos hrho]
                  have hterm : 0 ≤ 24 * a * delta ^ 2 / (L + sigma ^ 2) :=
                    div_nonneg
                      (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt ha0))
                        (sq_nonneg delta))
                      (le_of_lt hLsigma)
                  exact add_nonneg (mul_nonneg (by norm_num) heps0) hterm
                · rw [if_neg hrho]
                  have hge1 : (1 : ℝ) ≤ 4 / pairRho L sigma a n delta := by
                    rw [le_div_iff₀ hpairPos]
                    nlinarith [hpairLt]
                  have hlog := Real.log_nonneg hge1
                  have hterm : 0 ≤
                      24 * Real.log (4 / pairRho L sigma a n delta) / (n : ℝ) :=
                    div_nonneg (mul_nonneg (by norm_num) hlog) (Nat.cast_nonneg n)
                  exact add_nonneg (mul_nonneg (by norm_num) heps0) hterm
              have hncast : (n : ℝ) = 2 * (m : ℝ) := by
                exact_mod_cast h2m.symm
              let ka : ℕ := Nat.ceil (zeta * (n : ℝ) / 2)
              have hka_arg : zeta * (n : ℝ) / 2 ≤ (m : ℝ) := by
                rw [hncast]
                have hring : zeta * (2 * (m : ℝ)) / 2 = zeta * (m : ℝ) := by ring
                rw [hring]
                have hmnon : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                nlinarith [hZetaLt, hmnon]
              have hka : ka ≤ m := by
                dsimp [ka]
                exact Nat.ceil_le.mpr hka_arg
              let kb : ℕ := Nat.floor ((1 - zeta) * (n : ℝ) / 2)
              have hkb_arg : (1 - zeta) * (n : ℝ) / 2 ≤ (m : ℝ) := by
                rw [hncast]
                have hring : (1 - zeta) * (2 * (m : ℝ)) / 2 = (1 - zeta) * (m : ℝ) := by ring
                rw [hring]
                have hmnon : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                nlinarith [hZetaNonneg, hmnon]
              have hkb : kb ≤ m := by
                dsimp [kb]
                calc
                  Nat.floor ((1 - zeta) * (n : ℝ) / 2) ≤ Nat.floor (m : ℝ) :=
                    Nat.floor_mono hkb_arg
                  _ = m := by simp
              have hNormObs : ∀ f ∈ S, ∀ g ∈ S,
                  Measurable (fun obs : Covariate p chi × ℝ =>
                    normalizedLossDiff μ f g obs) := by
                intro f hf g hg
                have hfm : Measurable f := (hF f (hSsubF hf)).1
                have hgm : Measurable g := (hF g (hSsubF hg)).1
                have hfm' : Measurable (fun obs : Covariate p chi × ℝ => f obs.1) :=
                  hfm.comp measurable_fst
                have hgm' : Measurable (fun obs : Covariate p chi × ℝ => g obs.1) :=
                  hgm.comp measurable_fst
                have hz1 : Measurable (fun obs : Covariate p chi × ℝ => obs.2 - f obs.1) :=
                  measurable_snd.sub hfm'
                have hz2 : Measurable (fun obs : Covariate p chi × ℝ => obs.2 - g obs.1) :=
                  measurable_snd.sub hgm'
                have hsq1 : Measurable (fun obs : Covariate p chi × ℝ =>
                    (obs.2 - f obs.1) ^ 2) := by
                  simpa [pow_two] using hz1.mul hz1
                have hsq2 : Measurable (fun obs : Covariate p chi × ℝ =>
                    (obs.2 - g obs.1) ^ 2) := by
                  simpa [pow_two] using hz2.mul hz2
                have hnum : Measurable (fun obs : Covariate p chi × ℝ =>
                    (obs.2 - f obs.1) ^ 2 - (obs.2 - g obs.1) ^ 2) :=
                  hsq1.sub hsq2
                dsimp [normalizedLossDiff]
                exact hnum.div measurable_const
              have hTrimMeas : ∀ f ∈ S, ∀ g ∈ S,
                  Measurable (fun data : ObsSample p chi n =>
                    trimmedMean μ L sigma a eps n delta data f g) := by
                intro f hf g hg
                let v : ObsSample p chi n → Fin n → ℝ := fun data i =>
                  normalizedLossDiff μ f g (data i)
                have hv : Measurable v := by
                  apply measurable_pi_iff.mpr
                  intro i
                  exact (hNormObs f hf g hg).comp (measurable_pi_apply i)
                let zF : ObsSample p chi n → Fin m → ℝ := fun data i =>
                  v data ⟨i.1, by have := i.2; omega⟩
                have hzF : Measurable zF := by
                  apply measurable_pi_iff.mpr
                  intro i
                  exact (measurable_pi_apply (⟨i.1, by have := i.2; omega⟩ : Fin n)).comp hv
                let alphaFn : ObsSample p chi n → ℝ := fun data =>
                  nthOrderStat (((List.ofFn (v data)).take m).mergeSort
                    (fun x y : ℝ => decide (x ≤ y))) ka
                have hAlphaMeas : Measurable alphaFn := by
                  have hcomp := (hOrderStatMeas m ka hm1 hka).comp hzF
                  have hfun : alphaFn =
                      (fun data : ObsSample p chi n =>
                        nthOrderStat ((List.ofFn (zF data)).mergeSort
                          (fun x y : ℝ => decide (x ≤ y))) ka) := by
                    funext data
                    dsimp [alphaFn, zF]
                    rw [htake_ofFn (v data)]
                  rw [hfun]
                  exact hcomp
                let betaFn : ObsSample p chi n → ℝ := fun data =>
                  nthOrderStat (((List.ofFn (v data)).take m).mergeSort
                    (fun x y : ℝ => decide (x ≤ y))) kb
                have hBetaMeas : Measurable betaFn := by
                  have hcomp := (hOrderStatMeas m kb hm1 hkb).comp hzF
                  have hfun : betaFn =
                      (fun data : ObsSample p chi n =>
                        nthOrderStat ((List.ofFn (zF data)).mergeSort
                          (fun x y : ℝ => decide (x ≤ y))) kb) := by
                    funext data
                    dsimp [betaFn, zF]
                    rw [htake_ofFn (v data)]
                  rw [hfun]
                  exact hcomp
                have hTruncMeas : ∀ i : Fin m,
                    Measurable (fun data : ObsSample p chi n =>
                      truncateAB (alphaFn data) (betaFn data)
                        (v data ⟨m + i.1, by have := i.2; omega⟩)) := by
                  intro i
                  have hx : Measurable (fun data : ObsSample p chi n =>
                      v data ⟨m + i.1, by have := i.2; omega⟩) :=
                    (measurable_pi_apply
                      (⟨m + i.1, by have := i.2; omega⟩ : Fin n)).comp hv
                  dsimp [truncateAB]
                  exact Measurable.ite (measurableSet_le hx hAlphaMeas) hAlphaMeas
                    (Measurable.ite (measurableSet_le hx hBetaMeas) hx hBetaMeas)
                have hSumMeas : Measurable (fun data : ObsSample p chi n =>
                    ∑ i : Fin m, truncateAB (alphaFn data) (betaFn data)
                      (v data ⟨m + i.1, by have := i.2; omega⟩)) := by
                  apply Finset.measurable_sum
                  intro i _
                  exact hTruncMeas i
                have hsumEq : ∀ data : ObsSample p chi n,
                    (List.map (fun x => truncateAB (alphaFn data) (betaFn data) x)
                      (((List.ofFn (v data)).drop m).take m)).sum =
                    ∑ i : Fin m, truncateAB (alphaFn data) (betaFn data)
                      (v data ⟨m + i.1, by have := i.2; omega⟩) := by
                  intro data
                  rw [hsecond_ofFn (v data), List.map_ofFn, List.sum_ofFn]
                  rfl
                have hTrimEq : (fun data : ObsSample p chi n =>
                    trimmedMean μ L sigma a eps n delta data f g) =
                    (fun data : ObsSample p chi n =>
                      (2 / (n : ℝ)) *
                        ∑ i : Fin m, truncateAB (alphaFn data) (betaFn data)
                          (v data ⟨m + i.1, by have := i.2; omega⟩)) := by
                  funext data
                  have htarget : trimmedMean μ L sigma a eps n delta data f g =
                      (2 / (n : ℝ)) *
                        (List.map (fun x => truncateAB (alphaFn data) (betaFn data) x)
                          (((List.ofFn (v data)).drop m).take m)).sum := by
                    dsimp [trimmedMean, m, zeta, ka, kb, alphaFn, betaFn, v]
                  rw [htarget, hsumEq data]
                rw [hTrimEq]
                exact measurable_const.mul hSumMeas
              have hDiscMeas : ∀ f ∈ S,
                  Measurable (fun data : ObsSample p chi n =>
                    discrepancy μ L sigma a c eps delta data f S) := by
                intro f hf
                have hAdmMeas : ∀ g ∈ S, MeasurableSet
                    {data : ObsSample p chi n |
                      g ∈ admissibleCompetitors μ L sigma a c eps delta data f S} := by
                  intro g hg
                  have htg := hTrimMeas f hf g hg
                  have hdomMeas : MeasurableSet
                      {data : ObsSample p chi n |
                        pairwiseDominates μ L sigma a eps delta data f g} := by
                    dsimp [pairwiseDominates]
                    by_cases hdpos : 0 < l2Dist μ f g
                    · simp only [hdpos, true_and]
                      exact measurableSet_lt measurable_const htg
                    · simp [hdpos]
                  have hset : {data : ObsSample p chi n |
                      g ∈ admissibleCompetitors μ L sigma a c eps delta data f S} =
                      {data : ObsSample p chi n |
                        pairwiseDominates μ L sigma a eps delta data f g ∧
                          (c / 2 - 1) * delta ≤ l2Dist μ f g} := by
                    ext data
                    simp [admissibleCompetitors, hg]
                  rw [hset]
                  have hconst : MeasurableSet
                      {data : ObsSample p chi n |
                        (c / 2 - 1) * delta ≤ l2Dist μ f g} := by
                    by_cases hcond : (c / 2 - 1) * delta ≤ l2Dist μ f g <;>
                      simp [hcond]
                  exact hdomMeas.inter hconst
                have hDiscLower : ∀ data : ObsSample p chi n, ∀ g,
                    g ∈ admissibleCompetitors μ L sigma a c eps delta data f S →
                      l2Dist μ f g ≤
                        discrepancy μ L sigma a c eps delta data f S := by
                  intro data g hgA
                  let A := admissibleCompetitors μ L sigma a c eps delta data f S
                  have hne : A.Nonempty := ⟨g, hgA⟩
                  have hbdd : BddAbove ((fun h => l2Dist μ f h) '' (A : Set _)) := by
                    refine ⟨d, ?_⟩
                    rintro y ⟨h, hhA, rfl⟩
                    have hhS : h ∈ S := (Finset.mem_filter.mp hhA).1
                    exact hpairle f (hSsubF hf) h (hSsubF hhS)
                  have hmem : l2Dist μ f g ∈ (fun h => l2Dist μ f h) '' (A : Set _) :=
                    ⟨g, hgA, rfl⟩
                  have hs := le_csSup hbdd hmem
                  dsimp [discrepancy, A] at hs ⊢
                  rw [if_pos hne]
                  exact hs
                have hDiscNonneg : ∀ data : ObsSample p chi n,
                    0 ≤ discrepancy μ L sigma a c eps delta data f S := by
                  intro data
                  let A := admissibleCompetitors μ L sigma a c eps delta data f S
                  dsimp [discrepancy, A]
                  by_cases hne : A.Nonempty
                  · rw [if_pos hne]
                    rcases hne with ⟨g, hgA⟩
                    have hbdd : BddAbove ((fun h => l2Dist μ f h) '' (A : Set _)) := by
                      refine ⟨d, ?_⟩
                      rintro y ⟨h, hhA, rfl⟩
                      have hhS : h ∈ S := (Finset.mem_filter.mp hhA).1
                      exact hpairle f (hSsubF hf) h (hSsubF hhS)
                    have hmem : l2Dist μ f g ∈ (fun h => l2Dist μ f h) '' (A : Set _) :=
                      ⟨g, hgA, rfl⟩
                    exact le_trans (Real.sqrt_nonneg _) (le_csSup hbdd hmem)
                  · rw [if_neg hne]
                have hdiscLE : ∀ t : ℝ,
                    {data : ObsSample p chi n |
                      discrepancy μ L sigma a c eps delta data f S ≤ t} =
                    if 0 ≤ t then
                      ⋂ g ∈ (S : Set (Func p chi)),
                        ({data : ObsSample p chi n |
                          g ∈ admissibleCompetitors μ L sigma a c eps delta data f S})ᶜ ∪
                        {data : ObsSample p chi n | l2Dist μ f g ≤ t}
                    else ∅ := by
                  intro t
                  by_cases ht : 0 ≤ t
                  · rw [if_pos ht]
                    ext data
                    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union,
                      Set.mem_compl_iff]
                    constructor
                    · intro hle g hgS
                      by_cases hgA : g ∈ admissibleCompetitors μ L sigma a c eps delta data f S
                      · exact Or.inr (le_trans (hDiscLower data g hgA) hle)
                      · exact Or.inl hgA
                    · intro hall
                      let A := admissibleCompetitors μ L sigma a c eps delta data f S
                      dsimp [discrepancy, A]
                      by_cases hne : A.Nonempty
                      · rw [if_pos hne]
                        apply csSup_le
                        · rcases hne with ⟨g, hgA⟩
                          exact ⟨l2Dist μ f g, ⟨g, hgA, rfl⟩⟩
                        · rintro y ⟨g, hgA, rfl⟩
                          have hgS : g ∈ S := (Finset.mem_filter.mp hgA).1
                          rcases hall g hgS with hnot | hle
                          · exact False.elim (hnot hgA)
                          · exact hle
                      · rw [if_neg hne]
                        exact ht
                  · rw [if_neg ht]
                    ext data
                    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
                    intro hle
                    linarith [hDiscNonneg data, hle]
                apply measurable_of_Iic
                intro t
                change MeasurableSet {data : ObsSample p chi n |
                  discrepancy μ L sigma a c eps delta data f S ≤ t}
                rw [hdiscLE t]
                by_cases ht : 0 ≤ t
                · rw [if_pos ht]
                  apply Finset.measurableSet_biInter
                  intro g hgS
                  exact (hAdmMeas g hgS).compl.union (by
                    by_cases hdist : l2Dist μ f g ≤ t
                    · simp [hdist]
                    · simp [hdist])
                · rw [if_neg ht]
                  exact MeasurableSet.empty
              have hDiscF := hDiscMeas f hfS
              have hdiscLE1 : MeasurableSet {data : ObsSample p chi n |
                  ∀ g ∈ S,
                    discrepancy μ L sigma a c eps delta data f S ≤
                      discrepancy μ L sigma a c eps delta data g S} := by
                have hEq : {data : ObsSample p chi n |
                    ∀ g ∈ S,
                      discrepancy μ L sigma a c eps delta data f S ≤
                        discrepancy μ L sigma a c eps delta data g S} =
                    ⋂ g ∈ (S : Set (Func p chi)),
                      {data : ObsSample p chi n |
                        discrepancy μ L sigma a c eps delta data f S ≤
                          discrepancy μ L sigma a c eps delta data g S} := by
                  ext data
                  simp
                rw [hEq]
                apply Finset.measurableSet_biInter
                intro g hgS
                exact measurableSet_le hDiscF (hDiscMeas g hgS)
              have hdiscLE2 : MeasurableSet {data : ObsSample p chi n |
                  ∀ g ∈ S,
                    discrepancy μ L sigma a c eps delta data g S =
                        discrepancy μ L sigma a c eps delta data f S →
                      tree.nodeRank f ≤ tree.nodeRank g} := by
                have hEq : {data : ObsSample p chi n |
                    ∀ g ∈ S,
                      discrepancy μ L sigma a c eps delta data g S =
                          discrepancy μ L sigma a c eps delta data f S →
                        tree.nodeRank f ≤ tree.nodeRank g} =
                    ⋂ g ∈ (S : Set (Func p chi)),
                      {data : ObsSample p chi n |
                        discrepancy μ L sigma a c eps delta data g S =
                            discrepancy μ L sigma a c eps delta data f S →
                          tree.nodeRank f ≤ tree.nodeRank g} := by
                  ext data
                  simp
                rw [hEq]
                apply Finset.measurableSet_biInter
                intro g hgS
                by_cases hrank : tree.nodeRank f ≤ tree.nodeRank g
                · simp [hrank]
                · have hEqg : {data : ObsSample p chi n |
                      discrepancy μ L sigma a c eps delta data g S =
                          discrepancy μ L sigma a c eps delta data f S →
                        tree.nodeRank f ≤ tree.nodeRank g} =
                      {data : ObsSample p chi n |
                        discrepancy μ L sigma a c eps delta data g S =
                          discrepancy μ L sigma a c eps delta data f S}ᶜ := by
                    ext data
                    simp [hrank]
                  rw [hEqg]
                  have heqMeas : MeasurableSet {data : ObsSample p chi n |
                      discrepancy μ L sigma a c eps delta data g S =
                        discrepancy μ L sigma a c eps delta data f S} := by
                    have : {data : ObsSample p chi n |
                        discrepancy μ L sigma a c eps delta data g S =
                          discrepancy μ L sigma a c eps delta data f S} =
                        {data : ObsSample p chi n |
                          discrepancy μ L sigma a c eps delta data g S ≤
                            discrepancy μ L sigma a c eps delta data f S} ∩
                        {data : ObsSample p chi n |
                          discrepancy μ L sigma a c eps delta data f S ≤
                            discrepancy μ L sigma a c eps delta data g S} := by
                      ext data
                      constructor
                      · intro h; exact ⟨le_of_eq h, le_of_eq h.symm⟩
                      · rintro ⟨h1, h2⟩; exact le_antisymm h1 h2
                    rw [this]
                    exact (measurableSet_le (hDiscMeas g hgS) hDiscF).inter
                      (measurableSet_le hDiscF (hDiscMeas g hgS))
                  exact heqMeas.compl
              have hfiberEq : {data : ObsSample p chi n | selCan data = f} =
                  {data : ObsSample p chi n |
                    (∀ g ∈ S,
                      discrepancy μ L sigma a c eps delta data f S ≤
                        discrepancy μ L sigma a c eps delta data g S) ∧
                    (∀ g ∈ S,
                      discrepancy μ L sigma a c eps delta data g S =
                          discrepancy μ L sigma a c eps delta data f S →
                        tree.nodeRank f ≤ tree.nodeRank g)} := by
                ext data
                constructor
                · intro hsel
                  subst f
                  exact ⟨hselCanMin data, hselCanTie data⟩
                · rintro ⟨hmin, htie⟩
                  have hcS := hselCanMem data
                  have hle1 := hmin (selCan data) hcS
                  have hle2 := hselCanMin data f hfS
                  have hEqD : discrepancy μ L sigma a c eps delta data (selCan data) S =
                      discrepancy μ L sigma a c eps delta data f S := le_antisymm hle2 hle1
                  have hrank1 := hselCanTie data f hfS hEqD.symm
                  have hrank2 := htie (selCan data) hcS hEqD
                  exact (hrankS f hfS (selCan data) hcS
                    (le_antisymm hrank2 hrank1)).symm
              rw [hfiberEq]
              exact hdiscLE1.inter hdiscLE2
            have hCanBoundQ := hCanBound hmeasFibers PxiX hPxiX Q hQ
            let highSet : Set (ObsSample p chi n × ObsSample p chi n) :=
              {q | (c / 2 - 1 + 1) * delta ≤
                l2Dist μ (selCan q.2) fstar}
            have hselEqCan : ∀ data : ObsSample p chi n,
                sel data (j - 1) = u → sel data j = selCan data := by
              intro data hpar
              have halgEq : algScale d c (j - 1) = delta := by
                unfold algScale
                dsimp [delta]
                have hjpow : j - 1 = (j - 2) + 1 := by omega
                rw [hjpow, pow_succ]
                field_simp
              have hstepk := (hsel data).2 (j - 1) (by omega) (by omega)
              rw [hpar] at hstepk
              dsimp only at hstepk
              rcases hstepk with ⟨_, hselIn, hselMin, hselTie⟩
              have hjsub : j - 1 + 1 = j := by omega
              simp only [hjsub, halgEq] at hselIn hselMin hselTie
              have hselIn' : sel data j ∈ S := by simpa [S] using hselIn
              have hCanIn : selCan data ∈ S := hselCanMem data
              have hselInOff : sel data j ∈ tree.offspring (j - 1) u := by
                simpa [S] using hselIn'
              have hCanInOff : selCan data ∈ tree.offspring (j - 1) u := by
                simpa [S] using hCanIn
              have hle1 :
                  discrepancy μ L sigma a c eps delta data (sel data j)
                      (tree.offspring (j - 1) u) ≤
                    discrepancy μ L sigma a c eps delta data (selCan data)
                      (tree.offspring (j - 1) u) :=
                hselMin (selCan data) hCanInOff
              have hle2 :
                  discrepancy μ L sigma a c eps delta data (selCan data) S ≤
                    discrepancy μ L sigma a c eps delta data (sel data j) S :=
                hselCanMin data (sel data j) hselIn'
              have hSeq :
                  discrepancy μ L sigma a c eps delta data (sel data j) S =
                    discrepancy μ L sigma a c eps delta data (selCan data) S := by
                exact le_antisymm hle1 hle2
              have hRank1 :
                  tree.nodeRank (sel data j) ≤ tree.nodeRank (selCan data) := by
                exact hselTie (selCan data) hCanInOff hSeq.symm
              have hRank2 :
                  tree.nodeRank (selCan data) ≤ tree.nodeRank (sel data j) := by
                exact hselCanTie data (sel data j) hselIn' hSeq
              exact hrankS (sel data j) hselIn' (selCan data) hCanIn
                (le_antisymm hRank1 hRank2)
            have hEventSubset :
                {q : ObsSample p chi n × ObsSample p chi n |
                    sel q.2 (j - 1) = u ∧
                      failureEvent μ sel fstar d j q.2} ⊆ highSet := by
              intro q hq
              rcases hq with ⟨hpar, hfail⟩
              have hEq := hselEqCan q.2 hpar
              have hdist : d / (2 : ℝ) ^ (j - 1) ≤
                  l2Dist μ (selCan q.2) fstar := by
                rw [← hEq]
                have hgt : d / (2 : ℝ) ^ (j - 1) <
                    l2Dist μ (sel q.2 j) fstar := by
                  cases j with
                  | zero => omega
                  | succ m => simpa [failureEvent] using hfail
                exact le_of_lt hgt
              dsimp [highSet]
              rw [show c / 2 - 1 + 1 = c / 2 by ring, hthreshold]
              exact hdist
            have hExpEq2 :
                Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2) =
                  Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2))) := by
              rw [hetaSq]
              congr 1
              ring
            have hQset_ne_top : Q highSet ≠ ⊤ := by
              haveI : IsProbabilityMeasure Q := hQ.1
              exact ne_top_of_le_ne_top (by simp)
                (measure_mono (Set.subset_univ _))
            have hQhigh :
                Q highSet ≤
                  ENNReal.ofReal
                    (4 * (S.card : ℝ) *
                      Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2)))) := by
              rw [← ENNReal.ofReal_toReal hQset_ne_top]
              apply ENNReal.ofReal_le_ofReal
              have hQhighReal := hCanBoundQ
              simpa [highSet] using hQhighReal
            have hOfactor :
                ENNReal.ofReal
                    (4 * (S.card : ℝ) *
                      Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2)))) =
                  (4 : ENNReal) * (S.card : ENNReal) *
                    ENNReal.ofReal
                      (Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2)))) := by
              have h4non : (0 : ℝ) ≤ 4 := by norm_num
              have hcardnon : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
              have hexpnon :
                  0 ≤ Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2))) :=
                le_of_lt (Real.exp_pos _)
              rw [show (4 : ENNReal) = ENNReal.ofReal (4 : ℝ) by norm_num,
                show (S.card : ENNReal) = ENNReal.ofReal (S.card : ℝ) by simp]
              rw [← ENNReal.ofReal_mul h4non]
              rw [← ENNReal.ofReal_mul (mul_nonneg h4non hcardnon)]
            have hBoundFactor :
                (4 : ENNReal) * (S.card : ENNReal) *
                    ENNReal.ofReal
                      (Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2)))) ≤
                  (4 : ENNReal) * M *
                    ENNReal.ofReal
                      (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2)) := by
              rw [hExpEq2]
              have h4card : (4 : ENNReal) * (S.card : ENNReal) ≤
                  (4 : ENNReal) * M :=
                mul_le_mul_of_nonneg_left hScard (zero_le _)
              have hmul := mul_le_mul_of_nonneg_right h4card
                (zero_le (ENNReal.ofReal
                  (Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2))))))
              simpa [mul_assoc] using hmul
            calc
              Q {q : ObsSample p chi n × ObsSample p chi n |
                    sel q.2 (j - 1) = u ∧
                      failureEvent μ sel fstar d j q.2}
                  ≤ Q highSet := measure_mono hEventSubset
              _ ≤ ENNReal.ofReal
                    (4 * (S.card : ℝ) *
                      Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2)))) := hQhigh
              _ = (4 : ENNReal) * (S.card : ENNReal) *
                    ENNReal.ofReal
                      (Real.exp (-(a * (n : ℝ) * delta ^ 2 / (L + sigma ^ 2)))) := hOfactor
              _ ≤ (4 : ENNReal) * M *
                    ENNReal.ofReal
                      (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2)) := hBoundFactor
          have hEventSubsetAll :
              {q : ObsSample p chi n × ObsSample p chi n |
                ¬ failureEvent μ sel fstar d (j - 1) q.2 ∧
                  failureEvent μ sel fstar d j q.2} ⊆
                ⋃ u ∈ Pj,
                  {q : ObsSample p chi n × ObsSample p chi n |
                    sel q.2 (j - 1) = u ∧
                      failureEvent μ sel fstar d j q.2} := by
            intro q hq
            rcases hq with ⟨hnotprev, hfail⟩
            let parent : Func p chi := sel q.2 (j - 1)
            have hparentLevel : parent ∈ tree.level (j - 1) :=
              hselLevelMain q.2 (j - 1) (by omega) (by omega)
            have hprevNot :
                ¬ l2Dist μ (sel q.2 (j - 1)) fstar > d / (2 : ℝ) ^ (j - 2) := by
              have hjm : j - 1 = (j - 2) + 1 := by omega
              simpa [failureEvent, hjm] using hnotprev
            have hparentInside : parent ∈ Pj := by
              simp only [Pj, Finset.mem_filter]
              refine ⟨hparentLevel, ?_⟩
              dsimp [parent, r]
              rw [hl2symm]
              exact le_of_not_gt hprevNot
            simp only [Set.mem_iUnion, Set.mem_setOf_eq]
            refine ⟨parent, hparentInside, rfl, hfail⟩
          have hUnionBound :
              Q (⋃ u ∈ Pj,
                  {q : ObsSample p chi n × ObsSample p chi n |
                    sel q.2 (j - 1) = u ∧
                      failureEvent μ sel fstar d j q.2}) ≤
                ∑ u ∈ Pj,
                  Q {q : ObsSample p chi n × ObsSample p chi n |
                    sel q.2 (j - 1) = u ∧
                      failureEvent μ sel fstar d j q.2} :=
            MeasureTheory.measure_biUnion_finset_le Pj
              (fun u => {q : ObsSample p chi n × ObsSample p chi n |
                sel q.2 (j - 1) = u ∧
                  failureEvent μ sel fstar d j q.2})
          have hSumBound :
              ∑ u ∈ Pj,
                  Q {q : ObsSample p chi n × ObsSample p chi n |
                    sel q.2 (j - 1) = u ∧
                      failureEvent μ sel fstar d j q.2} ≤
                (Pj.card : ENNReal) *
                  ((4 : ENNReal) * M *
                    ENNReal.ofReal
                      (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2))) := by
            calc
              ∑ u ∈ Pj,
                  Q {q : ObsSample p chi n × ObsSample p chi n |
                    sel q.2 (j - 1) = u ∧
                      failureEvent μ sel fstar d j q.2}
                  ≤ ∑ _u ∈ Pj,
                      ((4 : ENNReal) * M *
                        ENNReal.ofReal
                          (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2))) :=
                    Finset.sum_le_sum (fun u hu => hEventBound u hu)
              _ = (Pj.card : ENNReal) *
                    ((4 : ENNReal) * M *
                      ENNReal.ofReal
                        (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2))) := by
                    simp
          have hCardProd : (Pj.card : ENNReal) * M ≤ M ^ 2 := by
            have hmul := mul_le_mul_of_nonneg_right hPcard_M (zero_le M)
            simpa [pow_two] using hmul
          have hFinalBound :
              (Pj.card : ENNReal) *
                  ((4 : ENNReal) * M *
                    ENNReal.ofReal
                      (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2))) ≤
                4 * M ^ 2 *
                  ENNReal.ofReal
                    (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2)) := by
            have hmul := mul_le_mul_of_nonneg_left hCardProd
              (zero_le ((4 : ENNReal) *
                ENNReal.ofReal
                  (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2))))
            simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
          rw [hMlocal]
          calc
            Q {q : ObsSample p chi n × ObsSample p chi n |
                ¬ failureEvent μ sel fstar d (j - 1) q.2 ∧
                  failureEvent μ sel fstar d j q.2}
                ≤ Q (⋃ u ∈ Pj,
                    {q : ObsSample p chi n × ObsSample p chi n |
                      sel q.2 (j - 1) = u ∧
                        failureEvent μ sel fstar d j q.2}) :=
                  measure_mono hEventSubsetAll
            _ ≤ ∑ u ∈ Pj,
                  Q {q : ObsSample p chi n × ObsSample p chi n |
                    sel q.2 (j - 1) = u ∧
                      failureEvent μ sel fstar d j q.2} := hUnionBound
            _ ≤ (Pj.card : ENNReal) *
                  ((4 : ENNReal) * M *
                    ENNReal.ofReal
                      (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2))) := hSumBound
            _ ≤ 4 * M ^ 2 *
                  ENNReal.ofReal
                    (Real.exp (-(n : ℝ) * (etaSeq L sigma a c d j) ^ 2)) := hFinalBound
  /- @proof-region region.root.1fa958006af5 end -/

end

end Statlib.Imported

