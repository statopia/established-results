import Lean
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.Vocabulary
import ProverJobs.job_099925c1_5dbe_4a98_9581_06e544a15ec2.Base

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
theorem finite_path_l2_bound_655ecd73 : ∀ (p : ℕ) (chi : Set (Fin p → ℝ))
    (μ : Measure (Covariate p chi)) (hμ : IsProbabilityMeasure μ)
    (F : Set (Func p chi))
    (hF_meas : ∀ f ∈ F, Measurable f ∧ MemLp f 2 μ)
    (d : ℝ) (hd : 0 < d) (hdiam : IsFiniteL2Diameter μ F d)
    (c : ℝ) (hc : 0 < c)
    (N : ℕ) (hN : 2 ≤ N)
    (T : PackingTree (Func p chi))
    (hT : IsPackingTreeUpTo μ F d c N T)
    (f : ℕ → Func p chi)
    (hfmem : ∀ k : ℕ, 1 ≤ k → k ≤ N → f k ∈ F)
    (hfroot : f 1 = T.root)
    (hfstep : ∀ k : ℕ, 1 ≤ k → k < N → f (k + 1) ∈ T.offspring k (f k)),
    ∀ J : ℕ, 2 ≤ J → J ≤ N →
      l2Dist μ (f J) (f N) ≤ d * ((2 : ℝ) + 4 * c) / (c * (2 : ℝ) ^ J) ∧
        (J < N →
          l2Dist μ (f J) (f N) < d * ((2 : ℝ) + 4 * c) / (c * (2 : ℝ) ^ J)) := by
  /- @proof-region region.target-node.session.78b3253873c92d3c begin -/
  intro p chi μ hμ F hF_meas d hd hdiam c hc N hN T hT f hfmem hfroot hfstep J hJ2 hJN
  let D : Func p chi → Func p chi → ℝ := fun g h => l2Dist μ g h
  have hDself : ∀ g : Func p chi, D g g = 0 := by
    intro g
    simp [D, l2Dist]
  have hDistEq : ∀ g h : Func p chi, g ∈ F → h ∈ F →
      D g h = (eLpNorm (g - h) (2 : ENNReal) μ).toReal := by
    intro g h hg hh
    dsimp only [D, l2Dist]
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
    simp only [eLpNorm']
    have hInt : (∫⁻ x : Covariate p chi, ENNReal.ofReal ((g x - h x) ^ 2) ∂μ)
        = ∫⁻ x : Covariate p chi, ‖g x - h x‖ₑ ^ (2 : ℝ) ∂μ := by
      apply lintegral_congr
      intro x
      rw [Real.enorm_eq_ofReal_abs (g x - h x), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg (g x - h x)), sq_abs]
    rw [hInt, Real.sqrt_eq_rpow, ← ENNReal.toReal_rpow]
    norm_num
  have htri : ∀ g₁ ∈ F, ∀ g₂ ∈ F, ∀ g₃ ∈ F,
      D g₁ g₃ ≤ D g₁ g₂ + D g₂ g₃ := by
    intro g₁ hg₁ g₂ hg₂ g₃ hg₃
    have hm₁ : MemLp g₁ 2 μ := (hF_meas g₁ hg₁).2
    have hm₂ : MemLp g₂ 2 μ := (hF_meas g₂ hg₂).2
    have hm₃ : MemLp g₃ 2 μ := (hF_meas g₃ hg₃).2
    have hm₁₂ : MemLp (g₁ - g₂) 2 μ := hm₁.sub hm₂
    have hm₂₃ : MemLp (g₂ - g₃) 2 μ := hm₂.sub hm₃
    have hsum : (g₁ - g₂) + (g₂ - g₃) = g₁ - g₃ := by
      ext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hadd := eLpNorm_add_le (f := g₁ - g₂) (g := g₂ - g₃)
      hm₁₂.aestronglyMeasurable hm₂₃.aestronglyMeasurable
      (by norm_num : (1 : ENNReal) ≤ 2)
    rw [hsum] at hadd
    have hfin₁₂ : eLpNorm (g₁ - g₂) (2 : ENNReal) μ ≠ ⊤ :=
      hm₁₂.eLpNorm_ne_top
    have hfin₂₃ : eLpNorm (g₂ - g₃) (2 : ENNReal) μ ≠ ⊤ :=
      hm₂₃.eLpNorm_ne_top
    have hfinAdd : eLpNorm (g₁ - g₂) (2 : ENNReal) μ +
        eLpNorm (g₂ - g₃) (2 : ENNReal) μ ≠ ⊤ := by
      simp [hfin₁₂, hfin₂₃]
    have hreal := ENNReal.toReal_mono hfinAdd hadd
    rw [ENNReal.toReal_add hfin₁₂ hfin₂₃] at hreal
    rw [hDistEq g₁ g₃ hg₁ hg₃, hDistEq g₁ g₂ hg₁ hg₂, hDistEq g₂ g₃ hg₂ hg₃]
    exact hreal
  let cap : ℕ → ℝ := fun m =>
    2 * (d * ((2 : ℝ) + 4 * c) / (c * (2 : ℝ) ^ m))
  have hcap_pos : ∀ m : ℕ, 0 < cap m := by
    intro m
    have h2c : 0 < (2 : ℝ) + 4 * c := by linarith
    exact mul_pos (by norm_num)
      (div_pos (mul_pos hd h2c)
        (mul_pos hc (pow_pos (by norm_num) m)))
  have hcap_target :
      cap (J + 1) = d * ((2 : ℝ) + 4 * c) / (c * (2 : ℝ) ^ J) := by
    dsimp [cap]
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have hc0 : c ≠ 0 := ne_of_gt hc
    have hpow0 : (2 : ℝ) ^ J ≠ 0 := pow_ne_zero _ h2
    rw [pow_succ]
    field_simp [h2, hc0, hpow0]
  have hcap_sub : ∀ m : ℕ, 2 ≤ m →
      d / (2 : ℝ) ^ (m - 2) + d / ((2 : ℝ) ^ (m - 1) * c)
        = cap m - cap (m + 1) := by
    intro m hm
    have hpow_m : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
      rw [← Nat.sub_add_cancel hm, pow_add]
      norm_num
      ring
    have hpow_m1 : (2 : ℝ) ^ (m - 1) = 2 * (2 : ℝ) ^ (m - 2) := by
      have h : m - 1 = (m - 2) + 1 := by omega
      rw [h, pow_add]
      norm_num
      ring
    have hpow_mp1 : (2 : ℝ) ^ (m + 1) = 8 * (2 : ℝ) ^ (m - 2) := by
      have h : m + 1 = (m - 2) + 3 := by omega
      rw [h, pow_add]
      norm_num
      ring
    dsimp [cap]
    rw [hpow_m, hpow_m1, hpow_mp1]
    have hpow0 : (2 : ℝ) ^ (m - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp [hpow0, hc0]
    ring
  have hfind_pred : ∀ {l : List (Func p chi)} {u : Func p chi}
      {q : Func p chi → Bool}, l.find? q = some u → q u = true := by
    intro l
    induction l with
    | nil =>
        intro u q h
        simp [List.find?] at h
    | cons a as ih =>
        intro u q h
        simp [List.find?] at h
        split at h
        · rename_i hq
          cases h
          exact hq
        · exact ih h
  have hpruned_witness :
      ∀ (L : List (Func p chi × Func p chi)) (r : ℝ),
        ∀ pair ∈ prunedEdges μ r L, ∃ w : Func p chi,
          (pair.1, w) ∈ L ∧ (pair.2 = w ∨ l2Dist μ w pair.2 ≤ r) := by
    intro L r
    let step : List (Func p chi × Func p chi) × List (Func p chi) →
        Func p chi × Func p chi →
        List (Func p chi × Func p chi) × List (Func p chi) :=
      fun state pair =>
        match state.2.find? (fun u => decide (l2Dist μ pair.2 u ≤ r)) with
        | some u => (state.1 ++ [(pair.1, u)], state.2)
        | none => (state.1 ++ [pair], state.2 ++ [pair.2])
    have hstep : ∀ (pair : Func p chi × Func p chi)
        (edges : List (Func p chi × Func p chi))
        (seen : List (Func p chi)),
        pair ∈ L →
        (∀ e ∈ edges, ∃ w : Func p chi,
          (e.1, w) ∈ L ∧ (e.2 = w ∨ l2Dist μ w e.2 ≤ r)) →
        ∀ e ∈ (step (edges, seen) pair).1, ∃ w : Func p chi,
          (e.1, w) ∈ L ∧ (e.2 = w ∨ l2Dist μ w e.2 ≤ r) := by
      intro pair edges seen hpair hedges e he
      dsimp only [step] at he
      cases hfind : seen.find? (fun u => decide (l2Dist μ pair.2 u ≤ r)) with
      | none =>
          rw [hfind] at he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with heOld | heNew
          · exact hedges e heOld
          · subst e
            exact ⟨pair.2, hpair, Or.inl rfl⟩
      | some u =>
          rw [hfind] at he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with heOld | heNew
          · exact hedges e heOld
          · subst e
            have hpred : decide (l2Dist μ pair.2 u ≤ r) = true :=
              hfind_pred hfind
            have hle : l2Dist μ pair.2 u ≤ r := of_decide_eq_true hpred
            exact ⟨pair.2, hpair, Or.inr hle⟩
    have hfold : ∀ (xs : List (Func p chi × Func p chi))
        (edges : List (Func p chi × Func p chi))
        (seen : List (Func p chi)),
        (∀ a ∈ xs, a ∈ L) →
        (∀ e ∈ edges, ∃ w : Func p chi,
          (e.1, w) ∈ L ∧ (e.2 = w ∨ l2Dist μ w e.2 ≤ r)) →
        ∀ e ∈ (xs.foldl step (edges, seen)).1, ∃ w : Func p chi,
          (e.1, w) ∈ L ∧ (e.2 = w ∨ l2Dist μ w e.2 ≤ r) := by
      intro xs
      induction xs with
      | nil =>
          intro edges seen hsub hedges e he
          simpa using hedges e he
      | cons a as ih =>
          intro edges seen hsub hedges e he
          have ha : a ∈ L := hsub a (by simp)
          have hedges₁ := hstep a edges seen ha hedges
          have hsubAs : ∀ b ∈ as, b ∈ L := by
            intro b hb
            exact hsub b (by simp [hb])
          have he' : e ∈ (List.foldl step (step (edges, seen) a) as).1 := by
            simpa [List.foldl] using he
          exact ih (step (edges, seen) a).1
            (step (edges, seen) a).2 hsubAs hedges₁ e he'
    intro pair hpair
    have hres := hfold L [] [] (fun a ha => ha) (by simp) pair hpair
    simpa [prunedEdges, step] using hres
  have hEdgesChildrenMem : ∀ (E : List (Func p chi × Func p chi))
      (u x : Func p chi), x ∈ edgesChildren E u ↔
        ∃ pair, pair ∈ E ∧ pair.1 = u ∧ pair.2 = x := by
    intro E u x
    simp [edgesChildren, and_assoc]
  have hpreAll := hT.2.2.2.2.2.2.1
  have hedge : ∀ m : ℕ, 3 ≤ m → m ≤ N →
      D (f (m - 1)) (f m) ≤
        d / (2 : ℝ) ^ (m - 2) + d / ((2 : ℝ) ^ (m - 1) * c) := by
    intro m hm3 hmN
    have hm1 : 1 ≤ m - 1 := by omega
    have hmLt : m - 1 < N := by omega
    have hm2 : 2 ≤ m := by omega
    obtain ⟨prelimList, hPF, _hlevel, hoff⟩ := hpreAll m hm3 hmN
    have hstepMem := hfstep (m - 1) hm1 hmLt
    have hstepMem' : f m ∈ T.offspring (m - 1) (f (m - 1)) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hstepMem
    have hmemChildren : f m ∈ edgesChildren
        (prunedEdges μ (d / ((2 : ℝ) ^ (m - 1) * c)) prelimList)
        (f (m - 1)) := by
      simpa [hoff] using hstepMem'
    obtain ⟨pair, hpairE, hp1, hp2⟩ :=
      (hEdgesChildrenMem _ _ _).mp hmemChildren
    obtain ⟨w, hpairW, hcase⟩ := hpruned_witness prelimList
      (d / ((2 : ℝ) ^ (m - 1) * c)) pair hpairE
    have hprePair : (f (m - 1), w) ∈ prelimList := by
      simpa [hp1] using hpairW
    have hprePairProp := hPF.2.1 (f (m - 1), w) hprePair
    obtain ⟨_, hwF, hDpw⟩ := hprePairProp
    have hDpw' : D (f (m - 1)) w ≤ d / (2 : ℝ) ^ (m - 2) := by
      simpa [D] using hDpw
    have hpackPos : 0 < d / ((2 : ℝ) ^ (m - 1) * c) := by
      exact div_pos hd (mul_pos (pow_pos (by norm_num) _) hc)
    have hwchild : D w (f m) ≤ d / ((2 : ℝ) ^ (m - 1) * c) := by
      rcases hcase with hEq | hle
      · have hEq' : w = f m := by
          rw [← hEq, hp2]
        rw [hEq', hDself]
        exact le_of_lt hpackPos
      · simpa [D, hp2] using hle
    have hparentF : f (m - 1) ∈ F := hfmem (m - 1) (by omega) (by omega)
    have hchildF : f m ∈ F := hfmem m (by omega) hmN
    have htriStep := htri (f (m - 1)) hparentF w hwF (f m) hchildF
    exact le_trans htriStep (add_le_add hDpw' hwchild)
  have hbound : ∀ M : ℕ, J ≤ M → M ≤ N →
      D (f J) (f M) ≤ cap (J + 1) - cap (M + 1) := by
    intro M hJM
    induction M, hJM using Nat.le_induction with
    | base =>
        intro _hMN
        rw [hDself]
        simp
    | succ M hJM ih =>
        intro hM1N
        have ihApp := ih (by omega : M ≤ N)
        have hedgeApp := hedge (M + 1) (by omega) hM1N
        have hedge' : D (f M) (f (M + 1)) ≤ cap (M + 1) - cap (M + 2) := by
          have hsub' :
              d / (2 : ℝ) ^ (M + 1 - 2) +
                  d / ((2 : ℝ) ^ (M + 1 - 1) * c) =
                cap (M + 1) - cap (M + 2) :=
            hcap_sub (M + 1) (by omega)
          rw [hsub'] at hedgeApp
          have hMsub : M + 1 - 1 = M := by omega
          simpa [hMsub] using hedgeApp
        have hJF : f J ∈ F := hfmem J (by omega) hJN
        have hMF : f M ∈ F := hfmem M (by omega) (by omega)
        have hM1F : f (M + 1) ∈ F := hfmem (M + 1) (by omega) hM1N
        have htriM := htri (f J) hJF (f M) hMF (f (M + 1)) hM1F
        have hcombined := le_trans htriM (add_le_add ihApp hedge')
        have hsumEq :
            (cap (J + 1) - cap (M + 1)) +
              (cap (M + 1) - cap (M + 2)) =
            cap (J + 1) - cap (M + 2) := by
          ring
        simpa [hsumEq] using hcombined
  have hboundN := hbound N hJN le_rfl
  have hcapdiffLt : cap (J + 1) - cap (N + 1) < cap (J + 1) := by
    linarith [hcap_pos (N + 1)]
  have hstrict : D (f J) (f N) < cap (J + 1) :=
    lt_of_le_of_lt hboundN hcapdiffLt
  have hstrictTarget :
      l2Dist μ (f J) (f N) < d * ((2 : ℝ) + 4 * c) / (c * (2 : ℝ) ^ J) := by
    simpa [D, hcap_target] using hstrict
  constructor
  · exact le_of_lt hstrictTarget
  · intro _hJltN
    exact hstrictTarget
  /- @proof-region region.target-node.session.78b3253873c92d3c end -/

end

end Statlib.Imported

