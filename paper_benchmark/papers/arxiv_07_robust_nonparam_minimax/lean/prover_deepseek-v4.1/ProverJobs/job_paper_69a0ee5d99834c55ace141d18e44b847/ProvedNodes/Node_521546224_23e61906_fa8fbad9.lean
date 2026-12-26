import Lean
import ProverJobs.job_paper_69a0ee5d99834c55ace141d18e44b847.Vocabulary
import ProverJobs.job_paper_69a0ee5d99834c55ace141d18e44b847.Base

import Mathlib.Topology.MetricSpace.CoveringNumbers

namespace PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_69a0ee5d99834c55ace141d18e44b847.Statlib.Imported
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology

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

set_option autoImplicit false in
theorem statopia_math_node_521546224_23e61906 : ∀ (p : ℕ) (chi : Set (Fin p → ℝ)) (hchi : MeasurableSet chi)
    (μ : Measure (Covariate p chi)) (hμ : IsProbabilityMeasure μ)
    (F : Set (Func p chi))
    (hF : ∀ f ∈ F, Measurable f ∧ MemLp f 2 μ)
    (hstar : IsStarShaped F)
    (d c : ℝ) (hd : 0 < d) (hc : 0 < c)
    (hdiam : IsFiniteL2Diameter μ F d)
    (J : ℕ) (hJ : 3 ≤ J)
    (tree : PackingTree (Func p chi))
    (htree : IsPackingTreeUpTo μ F d c J tree)
    (u : Func p chi) (hu : u ∈ tree.level (J - 1)),
    (∀ g : Func p chi,
      g ∈ (closedBallL2 μ u (d / (2 : ℝ) ^ (J - 2)) ∩ F) →
        ∃ v ∈ tree.offspring (J - 1) u,
          l2Dist μ g v ≤ d / ((2 : ℝ) ^ (J - 2) * c)) ∧
      ((tree.offspring (J - 1) u).card : ENNReal) ≤
        LocalPackingNumber μ F (d / (2 : ℝ) ^ (J - 2)) (2 * c) := by
  /- @proof-region region.external.72241c8e6810eb7af2ea5db2cf6d635e begin -/
  intro p chi hchi μ hμ F hF hstar d c hd hc hdiam J hJ tree htree u hu
  obtain ⟨hJ1, hroot, hlev1, hnonempty, hrank, hlev2, hstep, hoffNon⟩ := htree
  let R : ℝ := d / (2 : ℝ) ^ (J - 2)
  let r : ℝ := d / ((2 : ℝ) ^ (J - 1) * c)
  obtain ⟨prelim, hprelim, hlevelJ, hoffspringEq⟩ := hstep J hJ le_rfl
  obtain ⟨hprelimNodup, hprelimPair, hprelimMax⟩ := hprelim
  let P : Finset (Func p chi) :=
    ((prelim.filter (fun pair => decide (pair.1 = u))).map (fun pair => pair.2)).toFinset
  have hmaxu : IsMaximalPacking μ {g | g ∈ F ∧ l2Dist μ u g ≤ R} r P := by
    simpa [P, R, r] using hprelimMax u hu
  have hTri :
      ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F,
        l2Dist μ x z ≤ l2Dist μ x y + l2Dist μ y z := by
    intro x hx y hy z hz
    have hxMem : MemLp x 2 μ := (hF x hx).2
    have hyMem : MemLp y 2 μ := (hF y hy).2
    have hzMem : MemLp z 2 μ := (hF z hz).2
    have hxyMem : MemLp (fun t => x t - y t) 2 μ := hxMem.sub hyMem
    have hyzMem : MemLp (fun t => y t - z t) 2 μ := hyMem.sub hzMem
    have hxzMem : MemLp (fun t => x t - z t) 2 μ := hxMem.sub hzMem
    have hl2xz : l2Dist μ x z = ‖MemLp.toLp (fun t => x t - z t) hxzMem‖ := by
      rw [MeasureTheory.Lp.norm_toLp,
        MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm
          (by norm_num : (2 : ENNReal) ≠ 0)
          (by norm_num : (2 : ENNReal) ≠ ⊤)]
      have htwo : ENNReal.toReal (2 : ENNReal) = 2 := by norm_num
      simp only [htwo]
      have hpt : ∀ t : Covariate p chi,
          ‖x t - z t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((x t - z t) ^ 2) := by
        intro t
        rw [Real.enorm_eq_ofReal_abs]
        have hnon : 0 ≤ |x t - z t| := abs_nonneg _
        have h2nat : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [h2nat, ENNReal.rpow_natCast]
        rw [← ENNReal.ofReal_pow hnon]
        congr 1
        exact sq_abs _
      have hInt : (∫⁻ t, ‖x t - z t‖ₑ ^ (2 : ℝ) ∂μ) =
          ∫⁻ t, ENNReal.ofReal ((x t - z t) ^ 2) ∂μ := by
        congr 1 with t
        exact hpt t
      rw [hInt]
      have hto :
          ((∫⁻ t, ENNReal.ofReal ((x t - z t) ^ 2) ∂μ) ^ (1 / (2 : ℝ))).toReal =
            ((∫⁻ t, ENNReal.ofReal ((x t - z t) ^ 2) ∂μ).toReal) ^ (1 / (2 : ℝ)) :=
        (ENNReal.toReal_rpow _ _).symm
      rw [hto]
      simp [l2Dist, Real.sqrt_eq_rpow]
    have hl2xy : l2Dist μ x y = ‖MemLp.toLp (fun t => x t - y t) hxyMem‖ := by
      rw [MeasureTheory.Lp.norm_toLp,
        MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm
          (by norm_num : (2 : ENNReal) ≠ 0)
          (by norm_num : (2 : ENNReal) ≠ ⊤)]
      have htwo : ENNReal.toReal (2 : ENNReal) = 2 := by norm_num
      simp only [htwo]
      have hpt : ∀ t : Covariate p chi,
          ‖x t - y t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((x t - y t) ^ 2) := by
        intro t
        rw [Real.enorm_eq_ofReal_abs]
        have hnon : 0 ≤ |x t - y t| := abs_nonneg _
        have h2nat : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [h2nat, ENNReal.rpow_natCast]
        rw [← ENNReal.ofReal_pow hnon]
        congr 1
        exact sq_abs _
      have hInt : (∫⁻ t, ‖x t - y t‖ₑ ^ (2 : ℝ) ∂μ) =
          ∫⁻ t, ENNReal.ofReal ((x t - y t) ^ 2) ∂μ := by
        congr 1 with t
        exact hpt t
      rw [hInt]
      have hto :
          ((∫⁻ t, ENNReal.ofReal ((x t - y t) ^ 2) ∂μ) ^ (1 / (2 : ℝ))).toReal =
            ((∫⁻ t, ENNReal.ofReal ((x t - y t) ^ 2) ∂μ).toReal) ^ (1 / (2 : ℝ)) :=
        (ENNReal.toReal_rpow _ _).symm
      rw [hto]
      simp [l2Dist, Real.sqrt_eq_rpow]
    have hl2yz : l2Dist μ y z = ‖MemLp.toLp (fun t => y t - z t) hyzMem‖ := by
      rw [MeasureTheory.Lp.norm_toLp,
        MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm
          (by norm_num : (2 : ENNReal) ≠ 0)
          (by norm_num : (2 : ENNReal) ≠ ⊤)]
      have htwo : ENNReal.toReal (2 : ENNReal) = 2 := by norm_num
      simp only [htwo]
      have hpt : ∀ t : Covariate p chi,
          ‖y t - z t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((y t - z t) ^ 2) := by
        intro t
        rw [Real.enorm_eq_ofReal_abs]
        have hnon : 0 ≤ |y t - z t| := abs_nonneg _
        have h2nat : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [h2nat, ENNReal.rpow_natCast]
        rw [← ENNReal.ofReal_pow hnon]
        congr 1
        exact sq_abs _
      have hInt : (∫⁻ t, ‖y t - z t‖ₑ ^ (2 : ℝ) ∂μ) =
          ∫⁻ t, ENNReal.ofReal ((y t - z t) ^ 2) ∂μ := by
        congr 1 with t
        exact hpt t
      rw [hInt]
      have hto :
          ((∫⁻ t, ENNReal.ofReal ((y t - z t) ^ 2) ∂μ) ^ (1 / (2 : ℝ))).toReal =
            ((∫⁻ t, ENNReal.ofReal ((y t - z t) ^ 2) ∂μ).toReal) ^ (1 / (2 : ℝ)) :=
        (ENNReal.toReal_rpow _ _).symm
      rw [hto]
      simp [l2Dist, Real.sqrt_eq_rpow]
    rw [hl2xz, hl2xy, hl2yz]
    change ‖MemLp.toLp (x - z) hxzMem‖ ≤
      ‖MemLp.toLp (x - y) hxyMem‖ + ‖MemLp.toLp (y - z) hyzMem‖
    rw [MemLp.toLp_sub hxMem hzMem, MemLp.toLp_sub hxMem hyMem,
      MemLp.toLp_sub hyMem hzMem]
    simpa [dist_eq_norm] using
      dist_triangle (MemLp.toLp x hxMem) (MemLp.toLp y hyMem)
        (MemLp.toLp z hzMem)
  let pruneStep : ∀ (ρ : ℝ),
      (List (Func p chi × Func p chi) × List (Func p chi)) →
      (Func p chi × Func p chi) →
      (List (Func p chi × Func p chi) × List (Func p chi)) :=
    fun ρ state pair =>
      match state.2.find? (fun v => decide (l2Dist μ pair.2 v ≤ ρ)) with
      | some v => (state.1 ++ [(pair.1, v)], state.2)
      | none => (state.1 ++ [pair], state.2 ++ [pair.2])
  have hSec : ∀ (ρ : ℝ) (L : List (Func p chi × Func p chi)) (a b : Func p chi),
      (a, b) ∈ prunedEdges μ ρ L → ∃ pair ∈ L, pair.2 = b := by
    intro ρ L a b hab
    have hgen : ∀ (l : List (Func p chi × Func p chi))
        (E : List (Func p chi × Func p chi)) (R0 : List (Func p chi)),
        ∀ e ∈ (List.foldl (pruneStep ρ) (E, R0) l).1,
          e.2 ∈ E.map Prod.snd ∨ e.2 ∈ R0 ∨ e.2 ∈ l.map Prod.snd := by
      intro l
      induction l with
      | nil =>
          intro E R0 e he
          simp only [List.foldl_nil] at he
          exact Or.inl (List.mem_map.mpr ⟨e, he, rfl⟩)
      | cons pair rest ih =>
          intro E R0 e he
          rw [List.foldl_cons] at he
          have hprev := ih (pruneStep ρ (E, R0) pair).1
            (pruneStep ρ (E, R0) pair).2 e he
          cases hfind : R0.find?
              (fun v => decide (l2Dist μ pair.2 v ≤ ρ)) with
          | none =>
              simp [pruneStep, hfind] at hprev ⊢
              rcases hprev with hE | hR | hrest
              · rcases hE with hE | hpair
                · exact Or.inl hE
                · exact Or.inr (Or.inr (Or.inl hpair))
              · rcases hR with hR | hpair
                · exact Or.inr (Or.inl hR)
                · exact Or.inr (Or.inr (Or.inl hpair))
              · rcases hrest with ⟨a, ha⟩
                exact Or.inr (Or.inr (Or.inr ⟨a, ha⟩))
          | some v =>
              have hvR : v ∈ R0 := List.mem_of_find?_eq_some hfind
              simp [pruneStep, hfind] at hprev ⊢
              rcases hprev with hE | hR | hrest
              · rcases hE with hE | hv
                · exact Or.inl hE
                · have hveq : e.2 = v := hv
                  exact Or.inr (Or.inl (by simpa [hveq] using hvR))
              · exact Or.inr (Or.inl hR)
              · rcases hrest with ⟨a, ha⟩
                exact Or.inr (Or.inr (Or.inr ⟨a, ha⟩))
    have h0 := hgen L [] [] (a, b) hab
    simp only [List.map_nil, List.not_mem_nil, false_or] at h0
    rw [List.mem_map] at h0
    rcases h0 with ⟨pair, hpair, hpairb⟩
    exact ⟨pair, hpair, hpairb⟩
  have hWit : ∀ (ρ : ℝ) (L : List (Func p chi × Func p chi))
      (pair : Func p chi × Func p chi), pair ∈ L →
        ∃ v : Func p chi,
          (pair.1, v) ∈ prunedEdges μ ρ L ∧
          (pair.2 = v ∨ l2Dist μ pair.2 v ≤ ρ) ∧
          ∃ pair' ∈ L, pair'.2 = v := by
    intro ρ L pair hpair
    have hgen : ∀ (l : List (Func p chi × Func p chi))
        (E : List (Func p chi × Func p chi)) (R0 : List (Func p chi)),
        (∀ e ∈ E, e ∈ (List.foldl (pruneStep ρ) (E, R0) l).1) ∧
        (∀ q ∈ l, ∃ e ∈ (List.foldl (pruneStep ρ) (E, R0) l).1,
          e.1 = q.1 ∧ (q.2 = e.2 ∨ l2Dist μ q.2 e.2 ≤ ρ)) := by
      intro l
      induction l with
      | nil =>
          intro E R0
          constructor
          · intro e he
            simpa using he
          · intro q hq
            simp at hq
      | cons q rest ih =>
          intro E R0
          obtain ⟨hpersRest, hwitRest⟩ :=
            ih (pruneStep ρ (E, R0) q).1 (pruneStep ρ (E, R0) q).2
          have hE1 : ∀ e ∈ E, e ∈ (pruneStep ρ (E, R0) q).1 := by
            intro e he
            cases hfind : R0.find?
                (fun v => decide (l2Dist μ q.2 v ≤ ρ)) with
            | none =>
                simp only [pruneStep, hfind, List.mem_append]
                exact Or.inl he
            | some v =>
                simp only [pruneStep, hfind, List.mem_append]
                exact Or.inl he
          constructor
          · intro e he
            exact hpersRest e (hE1 e he)
          · intro q' hq'
            rcases List.mem_cons.mp hq' with rfl | hq'Rest
            · cases hfind : R0.find?
                  (fun v => decide (l2Dist μ q'.2 v ≤ ρ)) with
              | none =>
                  have he0 : q' ∈ (pruneStep ρ (E, R0) q').1 := by
                    simp [pruneStep, hfind]
                  refine ⟨q', hpersRest q' he0, rfl, Or.inl ?_⟩
                  rfl
              | some v =>
                  have hdist : l2Dist μ q'.2 v ≤ ρ := by
                    simpa using List.find?_some hfind
                  have he0 : (q'.1, v) ∈ (pruneStep ρ (E, R0) q').1 := by
                    simp [pruneStep, hfind]
                  refine ⟨(q'.1, v), hpersRest (q'.1, v) he0, rfl, Or.inr hdist⟩
            · exact hwitRest q' hq'Rest
    obtain ⟨_, hwitFinal⟩ := hgen L [] []
    obtain ⟨e, heF, heFirst, heClose⟩ := hwitFinal pair hpair
    rcases e with ⟨a, b⟩
    simp only at heFirst
    subst a
    have heVal : (pair.1, b) ∈ prunedEdges μ ρ L := by
      simpa [prunedEdges, pruneStep] using heF
    obtain ⟨pair', hpair'Mem, hpair'b⟩ := hSec ρ L pair.1 b heVal
    exact ⟨b, heVal, heClose, ⟨pair', hpair'Mem, hpair'b⟩⟩
  have hFirst : ∀ (ρ : ℝ) (L : List (Func p chi × Func p chi)),
      (prunedEdges μ ρ L).map Prod.fst = L.map Prod.fst := by
    intro ρ L
    have hgen : ∀ (l : List (Func p chi × Func p chi))
        (E : List (Func p chi × Func p chi)) (R0 : List (Func p chi)),
        (List.foldl (pruneStep ρ) (E, R0) l).1.map Prod.fst =
          E.map Prod.fst ++ l.map Prod.fst := by
      intro l
      induction l with
      | nil =>
          intro E R0
          simp
      | cons pair rest ih =>
          intro E R0
          rw [List.foldl_cons]
          rw [ih (pruneStep ρ (E, R0) pair).1 (pruneStep ρ (E, R0) pair).2]
          have hstep : (pruneStep ρ (E, R0) pair).1.map Prod.fst =
              E.map Prod.fst ++ [pair.1] := by
            cases hfind : R0.find?
                (fun v => decide (l2Dist μ pair.2 v ≤ ρ)) with
            | none => simp [pruneStep, hfind]
            | some v => simp [pruneStep, hfind]
          rw [hstep]
          simp [List.append_assoc]
    have h0 := hgen L [] []
    simpa [prunedEdges, pruneStep] using h0
  have huF : u ∈ F := by
    by_cases hJe : J = 3
    · subst J
      have hu2 : u ∈ tree.level 2 := by simpa using hu
      exact (((hlev2 (by norm_num)).1).1).1 hu2
    · have hJ4 : 4 ≤ J := by omega
      obtain ⟨prelim0, hprelim0, hlevel0, _⟩ :=
        hstep (J - 1) (by omega) (by omega)
      obtain ⟨_, hprelim0Pair, _⟩ := hprelim0
      have huSurv :
          u ∈ survivingLevel
            (prunedEdges μ (d / ((2 : ℝ) ^ ((J - 1) - 1) * c)) prelim0) := by
        simpa [hlevel0] using hu
      have huList : u ∈ (prunedEdges μ (d / ((2 : ℝ) ^ ((J - 1) - 1) * c)) prelim0).map Prod.snd := by
        simpa [survivingLevel] using huSurv
      rw [List.mem_map] at huList
      obtain ⟨⟨a, b⟩, hmem, hb⟩ := huList
      have hbEq : b = u := by simpa using hb
      obtain ⟨pair0, hpair0Mem, hp0b⟩ :=
        hSec (d / ((2 : ℝ) ^ ((J - 1) - 1) * c)) prelim0 a b hmem
      have hp0F : pair0.2 ∈ F := (hprelim0Pair pair0 hpair0Mem).2.1
      simpa [hp0b, hbEq] using hp0F
  have hrPos : 0 < r := by
    dsimp [r]
    positivity
  constructor
  · intro g hg
    have hgF : g ∈ F := hg.2
    have hgTarget : g ∈ {g | g ∈ F ∧ l2Dist μ u g ≤ R} := by
      refine ⟨hgF, ?_⟩
      simpa [closedBallL2, R] using hg.1
    have hcov := hmaxu.2
    rw [maximalCoverage, if_pos hrPos] at hcov
    obtain ⟨w, hwP, hgw⟩ := hcov g hgTarget
    have hwList :
        w ∈ (prelim.filter (fun pair => decide (pair.1 = u))).map
          (fun pair => pair.2) := by
      simpa [P] using hwP
    rw [List.mem_map] at hwList
    obtain ⟨pair, hpairFilter, hpairw⟩ := hwList
    rw [List.mem_filter] at hpairFilter
    obtain ⟨hpairMem, hpairPred⟩ := hpairFilter
    have hpairFirst : pair.1 = u := by simpa using hpairPred
    have hpairSecond : pair.2 = w := hpairw
    have hwF : w ∈ F := by
      have hpwF : pair.2 ∈ F := (hprelimPair pair hpairMem).2.1
      simpa [hpairSecond] using hpwF
    obtain ⟨v, hEdgePair, hClose, ⟨pair', hpair'Mem, hpair'v⟩⟩ :=
      hWit r prelim pair hpairMem
    have hEdge : (u, v) ∈ prunedEdges μ r prelim := by
      simpa [hpairFirst] using hEdgePair
    have hwv : l2Dist μ w v ≤ r := by
      rcases hClose with hEq | hle
      · have hwvEq : w = v := hpairSecond.symm.trans hEq
        rw [hwvEq]
        have hself : l2Dist μ v v = 0 := by simp [l2Dist]
        rw [hself]
        exact hrPos.le
      · simpa [hpairSecond] using hle
    have hvF : v ∈ F := by
      have hpvF : pair'.2 ∈ F := (hprelimPair pair' hpair'Mem).2.1
      simpa [hpair'v] using hpvF
    have hvS : v ∈ tree.offspring (J - 1) u := by
      rw [hoffspringEq u]
      have hvList :
          v ∈ ((prunedEdges μ r prelim).filter
            (fun pair => decide (pair.1 = u))).map (fun pair => pair.2) := by
        rw [List.mem_map]
        refine ⟨(u, v), ?_, rfl⟩
        rw [List.mem_filter]
        exact ⟨hEdge, by simp⟩
      simpa [edgesChildren] using hvList
    have htri := hTri g hgF w hwF v hvF
    have h2r : 2 * r = d / ((2 : ℝ) ^ (J - 2) * c) := by
      dsimp [r]
      have hpow : (2 : ℝ) ^ (J - 1) = 2 * (2 : ℝ) ^ (J - 2) := by
        rw [show J - 1 = (J - 2) + 1 by omega, pow_succ]
        ring
      rw [hpow]
      have hp2 : (2 : ℝ) ^ (J - 2) ≠ 0 := by positivity
      field_simp [hc.ne', hp2]
    have hdist : l2Dist μ g v ≤ 2 * r := by
      linarith
    refine ⟨v, hvS, ?_⟩
    simpa [h2r] using hdist
  · have hS_card_nat : (tree.offspring (J - 1) u).card ≤ P.card := by
      rw [hoffspringEq u]
      dsimp [edgesChildren]
      let pred : Func p chi × Func p chi → Bool := fun pair => decide (pair.1 = u)
      let Lfin : List (Func p chi × Func p chi) := (prunedEdges μ r prelim).filter pred
      let Lpre : List (Func p chi × Func p chi) := prelim.filter pred
      have hfilterMap : ∀ (l : List (Func p chi × Func p chi)),
          ((l.map Prod.fst).filter (fun a => decide (a = u))).length =
            (l.filter pred).length := by
        intro l
        induction l with
        | nil => simp
        | cons pair rest ih =>
            by_cases h : pair.1 = u <;> simp [pred, h, ih]
      have hlenFiltered : Lfin.length = Lpre.length := by
        have hcong := congrArg
          (fun xs : List (Func p chi) =>
            (xs.filter (fun a => decide (a = u))).length)
          (hFirst r prelim)
        simp only at hcong
        rw [hfilterMap (prunedEdges μ r prelim), hfilterMap prelim] at hcong
        exact hcong
      have hnodupMap : ∀ (l : List (Func p chi × Func p chi)),
          l.Nodup → (∀ p ∈ l, p.1 = u) → (l.map Prod.snd).Nodup := by
        intro l hnd hall
        induction l with
        | nil => simp
        | cons pair rest ih =>
            rw [List.nodup_cons] at hnd
            obtain ⟨hnotmem, hndRest⟩ := hnd
            change (pair.2 :: rest.map Prod.snd).Nodup
            rw [List.nodup_cons]
            constructor
            · intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨q, hq, hq2⟩
              have hpfirst : pair.1 = u :=
                hall pair List.mem_cons_self
              have hqfirst : q.1 = u :=
                hall q (List.mem_cons_of_mem pair hq)
              have hpairq : pair = q :=
                Prod.ext (hpfirst.trans hqfirst.symm) hq2.symm
              have hqrest : pair ∈ rest := by
                rw [hpairq]
                exact hq
              exact hnotmem hqrest
            · exact ih hndRest
                (fun p hp => hall p (List.mem_cons_of_mem pair hp))
      have hall : ∀ p ∈ Lpre, p.1 = u := by
        intro p hp
        simp only [Lpre, pred, List.mem_filter, decide_eq_true_eq] at hp
        exact hp.2
      have hnodupFiltered : Lpre.Nodup := by
        dsimp [Lpre]
        exact hprelimNodup.filter pred
      have hnodupM : (Lpre.map Prod.snd).Nodup :=
        hnodupMap Lpre hnodupFiltered hall
      have hPcard : P.card = (Lpre.map Prod.snd).length := by
        simpa [P, Lpre, pred] using List.toFinset_card_of_nodup hnodupM
      change ((Lfin.map Prod.snd).toFinset).card ≤ P.card
      calc
        ((Lfin.map Prod.snd).toFinset).card ≤ (Lfin.map Prod.snd).length :=
          List.toFinset_card_le _
        _ = Lfin.length := by simp
        _ = Lpre.length := hlenFiltered
        _ = (Lpre.map Prod.snd).length := by simp
        _ = P.card := hPcard.symm
    have hS_le_P :
        ((tree.offspring (J - 1) u).card : ENNReal) ≤ (P.card : ENNReal) := by
      exact_mod_cast hS_card_nat
    have hP_pack : (P.card : ENNReal) ≤
        packingNumberL2 μ {g | g ∈ F ∧ l2Dist μ u g ≤ R} r := by
      have hsup := le_iSup
        (fun S : Finset (Func p chi) =>
          if IsPackingIn μ {g | g ∈ F ∧ l2Dist μ u g ≤ R} r S then
            (S.card : ENNReal) else 0) P
      have hpIn : IsPackingIn μ {g | g ∈ F ∧ l2Dist μ u g ≤ R} r P := hmaxu.1
      simpa [packingNumberL2, hpIn] using hsup
    have hP_local :
        packingNumberL2 μ {g | g ∈ F ∧ l2Dist μ u g ≤ R} r ≤
          LocalPackingNumber μ F R (2 * c) := by
      let fw : {f : Func p chi // f ∈ F} := ⟨u, huF⟩
      have hsup := le_iSup
        (fun f : {f : Func p chi // f ∈ F} =>
          packingNumberL2 μ {g | g ∈ F ∧ l2Dist μ f.1 g ≤ R} (R / (2 * c))) fw
      have hReq : R / (2 * c) = r := by
        dsimp [R, r]
        have hpow : (2 : ℝ) ^ (J - 1) = 2 * (2 : ℝ) ^ (J - 2) := by
          rw [show J - 1 = (J - 2) + 1 by omega, pow_succ]
          ring
        rw [hpow]
        have hp2 : (2 : ℝ) ^ (J - 2) ≠ 0 := by positivity
        field_simp [hc.ne', hp2]
      simpa [LocalPackingNumber, fw, hReq] using hsup
    exact le_trans hS_le_P (le_trans hP_pack hP_local)
  /- @proof-region region.external.72241c8e6810eb7af2ea5db2cf6d635e end -/

end

end Statlib.Imported

