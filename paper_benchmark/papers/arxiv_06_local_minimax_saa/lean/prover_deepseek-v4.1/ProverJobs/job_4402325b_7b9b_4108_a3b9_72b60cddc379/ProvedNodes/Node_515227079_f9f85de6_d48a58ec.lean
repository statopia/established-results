import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4094185586_bf0e19b8_e48645dd
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_454590184_c672a638_94fdd4b4

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379


open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem finite_net_policy_bound_by_prior_sup_f9f85de6 : ∀ {T : Type*} [MetricSpace T] [CompactSpace T] [Nonempty T]
    [MeasurableSpace T] [BorelSpace T]
    (d N : ℕ)
    (Ω : Set (Vec d))
    (hΩ_nonempty : Ω.Nonempty)
    (hΩ_compact : IsCompact Ω)
    (hΩ_convex : Convex ℝ Ω)
    (θ : T → Vec d) (hθ : Continuous θ)
    (ν : T → Measure (Vec N))
    (hν_prob : ∀ t : T, IsProbabilityMeasure (ν t))
    (hν_cont : ∀ t : T,
      Tendsto
        (fun s : T =>
          sSup { y : ℝ |
            ∃ A : Set (Vec N), MeasurableSet A ∧
              y = |(ν s).real A - (ν t).real A| })
        (𝓝 t) (𝓝 (0 : ℝ)))
    (F : Finset T) (hF : F.Nonempty),
    sInf { r : ℝ | ∃ π : Vec N → Vec d,
        Measurable π ∧ (∀ x : Vec N, π x ∈ Ω) ∧
        r = F.sup' hF (fun s =>
          supportFunction Ω (θ s) -
            ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s)) }
      ≤
    sSup { r : ℝ | ∃ τ : Measure T,
        IsProbabilityMeasure τ ∧
        r = sInf { a : ℝ | ∃ π : Vec N → Vec d,
          Measurable π ∧ (∀ x : Vec N, π x ∈ Ω) ∧
          a = ∫ t : T,
            (supportFunction Ω (θ t) -
              ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)) ∂τ } } := by
  /- @proof-region region.target-node.session.6884f9ee6a948a61 begin -/
  intro T _ _ _ _ _ d N Ω hΩ_nonempty hΩ_compact hΩ_convex θ hθ ν hν_prob hν_cont F hF
  let m : ℕ := F.card
  have hm : 0 < m := F.card_pos.mpr hF
  let e : Fin m ≃ ↥F := F.equivFin.symm
  let idx : Fin m → T := fun i => (e i).1
  let q : (Vec N → Vec d) → T → ℝ := fun π t =>
    supportFunction Ω (θ t) -
      ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)
  have hUnif := uniform_policy_net_approximation_bf0e19b8
    d N Ω hΩ_nonempty hΩ_compact hΩ_convex θ hθ ν hν_prob hν_cont
  have hAdmIntegrable : ∀ (π : Vec N → Vec d), Measurable π →
      (∀ x : Vec N, π x ∈ Ω) →
      ∀ t : T, Integrable (fun x : Vec N => eucDot (π x) (θ t)) (ν t) :=
    fun π hπ hπΩ => (hUnif.1 π hπ hπΩ).1
  have hAdmBound : ∀ (π : Vec N → Vec d), Measurable π →
      (∀ x : Vec N, π x ∈ Ω) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : T, |q π t| ≤ C :=
    fun π hπ hπΩ => (hUnif.1 π hπ hπΩ).2
  have hUniformEquicont : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s t : T, dist s t < ρ →
        ∀ (π : Vec N → Vec d), Measurable π → (∀ x : Vec N, π x ∈ Ω) →
          |q π s - q π t| ≤ ε := hUnif.2.1
  let z : Fin m → Vec d := fun i => θ (idx i)
  let c : Fin m → ℝ := fun i => supportFunction Ω (θ (idx i))
  let aTuple : (Vec N → Vec d) → Fin m → Vec d :=
    fun π i => ∫ x : Vec N, π x ∂(ν (idx i))
  let S : Set (Fin m → Vec d) :=
    {a | ∃ π : Vec N → Vec d,
      Measurable π ∧ (∀ x : Vec N, π x ∈ Ω) ∧ a = aTuple π}
  let C : Set (Fin m → Vec d) := closure S
  let gmax : (Fin m → Vec d) → ℝ :=
    fun a => ⨆ i : Fin m, (c i - eucDot (a i) (z i))
  let gweighted : (Fin m → ℝ) → (Fin m → Vec d) → ℝ :=
    fun lam a => ∑ i : Fin m, lam i * (c i - eucDot (a i) (z i))
  have hCardPosI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hEnumEq : ∀ (π : Vec N → Vec d),
      F.sup' hF (fun s => q π s) = ⨆ i : Fin m, q π (idx i) := by
    intro π
    apply le_antisymm
    · refine Finset.sup'_le hF (fun s => q π s) ?_
      intro s hs
      let i : Fin m := e.symm (⟨s, hs⟩ : ↥F)
      have hi : idx i = s := by simp [idx, i]
      have hle : q π (idx i) ≤ ⨆ j : Fin m, q π (idx j) :=
        le_ciSup (Set.finite_range (fun j : Fin m => q π (idx j))).bddAbove i
      simpa [hi] using hle
    · refine ciSup_le ?_
      intro i
      exact Finset.le_sup' (fun s => q π s) (e i).2
  obtain ⟨RΩ, hRΩ⟩ := hΩ_compact.isBounded.subset_closedBall (0 : Vec d)
  have hNormΩ : ∀ w : Vec d, w ∈ Ω → ‖w‖ ≤ RΩ := by
    intro w hw
    have hw' := hRΩ hw
    simpa [Metric.mem_closedBall, dist_zero_right] using hw'
  have hπ_integrable : ∀ (π : Vec N → Vec d), Measurable π →
      (∀ x : Vec N, π x ∈ Ω) →
      ∀ t : T, Integrable π (ν t) := by
    intro π hπ hπΩ t
    haveI : IsProbabilityMeasure (ν t) := hν_prob t
    refine Integrable.of_bound hπ.aestronglyMeasurable RΩ ?_
    filter_upwards with x
    exact hNormΩ (π x) (hπΩ x)
  have hTuple_mem : ∀ (π : Vec N → Vec d), Measurable π →
      (∀ x : Vec N, π x ∈ Ω) →
      ∀ i : Fin m, aTuple π i ∈ Ω := by
    intro π hπ hπΩ i
    haveI : IsProbabilityMeasure (ν (idx i)) := hν_prob (idx i)
    exact hΩ_convex.integral_mem hΩ_compact.isClosed
      (Filter.Eventually.of_forall (fun x => hπΩ x))
      (hπ_integrable π hπ hπΩ (idx i))
  have hDotTuple : ∀ (π : Vec N → Vec d), Measurable π →
      (∀ x : Vec N, π x ∈ Ω) →
      ∀ i : Fin m,
        eucDot (aTuple π i) (z i) =
          ∫ x : Vec N, eucDot (π x) (θ (idx i)) ∂(ν (idx i)) := by
    intro π hπ hπΩ i
    let Lz : Vec d →L[ℝ] ℝ :=
      { toFun := fun v => eucDot v (z i)
        map_add' := by
          intro u v
          simpa only [eucDot, Pi.add_apply, add_mul] using
            (Finset.sum_add_distrib (s := Finset.univ)
              (f := fun j : Fin d => u j * z i j)
              (g := fun j : Fin d => v j * z i j))
        map_smul' := by
          intro r v
          calc
            (∑ j : Fin d, (r • v) j * z i j)
                = ∑ j : Fin d, r * (v j * z i j) := by
                    refine Finset.sum_congr rfl ?_
                    intro j _
                    simp [smul_eq_mul, mul_assoc]
            _ = r * ∑ j : Fin d, v j * z i j := by
                    rw [Finset.mul_sum]
        cont := by
          simp only [eucDot]
          continuity }
    have hcomm := ContinuousLinearMap.integral_comp_comm Lz
      (hπ_integrable π hπ hπΩ (idx i))
    exact hcomm.symm
  have hS_nonempty : S.Nonempty := by
    rcases hΩ_nonempty with ⟨w, hw⟩
    refine ⟨aTuple (fun _ : Vec N => w), ?_⟩
    refine ⟨fun _ : Vec N => w, measurable_const, fun _ => hw, rfl⟩
  have hS_convex : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨πx, hπx, hπxΩ, rfl⟩
    rcases hy with ⟨πy, hπy, hπyΩ, rfl⟩
    let πxy : Vec N → Vec d := fun z => a • πx z + b • πy z
    refine ⟨πxy, ?_, ?_, ?_⟩
    · exact (hπx.const_smul a).add (hπy.const_smul b)
    · intro z
      exact hΩ_convex (hπxΩ z) (hπyΩ z) ha hb hab
    · funext i
      have hxint := hπ_integrable πx hπx hπxΩ (idx i)
      have hyint := hπ_integrable πy hπy hπyΩ (idx i)
      have hscale_x : Integrable (a • πx) (ν (idx i)) :=
        Integrable.smul a hxint
      have hscale_y : Integrable (b • πy) (ν (idx i)) :=
        Integrable.smul b hyint
      symm
      calc
        aTuple πxy i
            = ∫ z : Vec N, (a • πx z + b • πy z) ∂(ν (idx i)) := rfl
        _ = (∫ z : Vec N, a • πx z ∂(ν (idx i))) +
              ∫ z : Vec N, b • πy z ∂(ν (idx i)) := by
                simpa only [Pi.add_apply, Pi.smul_apply] using
                  (MeasureTheory.integral_add hscale_x hscale_y)
        _ = a • (∫ z : Vec N, πx z ∂(ν (idx i))) +
              b • (∫ z : Vec N, πy z ∂(ν (idx i))) := by
                rw [MeasureTheory.integral_smul, MeasureTheory.integral_smul]
        _ = (a • aTuple πx + b • aTuple πy) i := rfl
  have hS_sub : S ⊆ Set.univ.pi (fun _ : Fin m => Ω) := by
    intro a' ha'
    rcases ha' with ⟨π, hπ, hπΩ, rfl⟩
    intro i _
    exact hTuple_mem π hπ hπΩ i
  have hProdCompact : IsCompact (Set.univ.pi (fun _ : Fin m => Ω)) :=
    isCompact_univ_pi (fun _ => hΩ_compact)
  have hC_sub : C ⊆ Set.univ.pi (fun _ : Fin m => Ω) :=
    closure_minimal hS_sub hProdCompact.isClosed
  have hC_compact : IsCompact C :=
    hProdCompact.of_isClosed_subset isClosed_closure hC_sub
  have hC_convex : Convex ℝ C := hS_convex.closure
  have hC_nonempty : C.Nonempty := hS_nonempty.closure
  have hUnivNe : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hFinSupEq : ∀ a : Fin m → Vec d,
      (⨆ i : Fin m, (c i - eucDot (a i) (z i))) =
        Finset.univ.sup' hUnivNe (fun i : Fin m => c i - eucDot (a i) (z i)) := by
    intro a
    apply le_antisymm
    · refine ciSup_le ?_
      intro i
      exact Finset.le_sup' (fun j : Fin m => c j - eucDot (a j) (z j))
        (Finset.mem_univ i)
    · refine Finset.sup'_le hUnivNe _ ?_
      intro i _
      exact le_ciSup (Set.finite_range
        (fun j : Fin m => c j - eucDot (a j) (z j))).bddAbove i
  have hgmax_cont : Continuous gmax := by
    have hsupcont : Continuous
        (Finset.univ.sup' hUnivNe
          (fun i : Fin m => fun a : Fin m → Vec d =>
            c i - eucDot (a i) (z i))) := by
      refine Continuous.finset_sup' hUnivNe ?_
      intro i _
      have hdot : Continuous fun a : Fin m → Vec d => eucDot (a i) (z i) := by
        simp only [eucDot]
        continuity
      exact continuous_const.sub hdot
    convert hsupcont using 1
    funext a
    simp only [gmax]
    rw [Finset.sup'_apply]
    exact hFinSupEq a
  have hgweighted_cont : ∀ lam : Fin m → ℝ, Continuous (gweighted lam) := by
    intro lam
    simp only [gweighted, eucDot]
    continuity
  have hTuple_gmax : ∀ (π : Vec N → Vec d), Measurable π →
      (∀ x : Vec N, π x ∈ Ω) →
      gmax (aTuple π) = F.sup' hF (fun s => q π s) := by
    intro π hπ hπΩ
    have hterm : ∀ i : Fin m,
        c i - eucDot (aTuple π i) (z i) = q π (idx i) := by
      intro i
      simp only [c, z, q, hDotTuple π hπ hπΩ i]
    calc
      gmax (aTuple π)
          = ⨆ i : Fin m, q π (idx i) := by
              simp only [gmax]
              apply le_antisymm
              · refine ciSup_le ?_
                intro i
                rw [hterm i]
                exact le_ciSup (Set.finite_range (fun j : Fin m => q π (idx j))).bddAbove i
              · refine ciSup_le ?_
                intro i
                rw [← hterm i]
                exact le_ciSup (Set.finite_range
                  (fun j : Fin m => c j - eucDot (aTuple π j) (z j))).bddAbove i
      _ = F.sup' hF (fun s => q π s) := (hEnumEq π).symm
  have hTuple_weighted : ∀ (lam : Fin m → ℝ) (π : Vec N → Vec d), Measurable π →
      (∀ x : Vec N, π x ∈ Ω) →
      gweighted lam (aTuple π) = ∑ i : Fin m, lam i * q π (idx i) := by
    intro lam π hπ hπΩ
    simp only [gweighted]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hterm : c i - eucDot (aTuple π i) (z i) = q π (idx i) := by
      simp only [c, z, q, hDotTuple π hπ hπΩ i]
    rw [hterm]
  let tau : (Fin m → ℝ) → Measure T := fun lam =>
    ∑ i : Fin m, ENNReal.ofReal (lam i) • Measure.dirac (idx i)
  have hTau_prob : ∀ (lam : Fin m → ℝ),
      (∀ i : Fin m, 0 ≤ lam i) → (∑ i : Fin m, lam i) = 1 →
      IsProbabilityMeasure (tau lam) := by
    intro lam hlamnonneg hlamsum
    refine ⟨? _⟩
    calc
      (tau lam) Set.univ
          = ∑ i : Fin m, ENNReal.ofReal (lam i) := by
              simp [tau]
      _ = ENNReal.ofReal (∑ i : Fin m, lam i) := by
              rw [ENNReal.ofReal_sum_of_nonneg]
              intro i _
              exact hlamnonneg i
      _ = 1 := by simp [hlamsum]
  have hTauIntegral : ∀ (lam : Fin m → ℝ),
      (∀ i : Fin m, 0 ≤ lam i) →
      ∀ (π : Vec N → Vec d), Measurable π →
      (∀ x : Vec N, π x ∈ Ω) →
      ∫ t : T, q π t ∂(tau lam) = ∑ i : Fin m, lam i * q π (idx i) := by
    intro lam hlamnonneg π hπ hπΩ
    have hdirac : ∀ i : Fin m, Integrable (q π) (Measure.dirac (idx i)) := by
      intro i
      apply MeasureTheory.integrable_dirac
      simp
    calc
      ∫ t : T, q π t ∂(tau lam)
          = ∑ i : Fin m,
              ∫ t : T, q π t ∂(ENNReal.ofReal (lam i) • Measure.dirac (idx i)) := by
              simp only [tau]
              rw [MeasureTheory.integral_finset_sum_measure]
              intro i _
              exact (hdirac i).smul_measure (by simp)
      _ = ∑ i : Fin m, (ENNReal.ofReal (lam i)).toReal * q π (idx i) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac]
              simp [smul_eq_mul]
      _ = ∑ i : Fin m, lam i * q π (idx i) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [ENNReal.toReal_ofReal (hlamnonneg i)]
  let w0 : Vec d := Classical.choose hΩ_nonempty
  have hw0 : w0 ∈ Ω := Classical.choose_spec hΩ_nonempty
  haveI : Nonempty Ω := ⟨⟨w0, hw0⟩⟩
  have hEucBound : ∃ K : ℝ, 0 ≤ K ∧
      ∀ (w : Vec d), w ∈ Ω → ∀ t : T, |eucDot w (θ t)| ≤ K := by
    have hprod : IsCompact (Ω ×ˢ (Set.univ : Set T)) :=
      hΩ_compact.prod isCompact_univ
    have cont_finset_sum : ∀ (s : Finset (Fin d))
        (g : Fin d → Vec d × T → ℝ),
        (∀ j ∈ s, Continuous (g j)) →
        Continuous (fun p : Vec d × T => ∑ j ∈ s, g j p) := by
      intro s g hg
      classical
      induction s using Finset.induction_on with
      | empty =>
          simpa using (continuous_const : Continuous fun _ : Vec d × T => (0 : ℝ))
      | insert a s ha ih =>
          have hg_a : Continuous (g a) :=
            hg a (Finset.mem_insert_self a s)
          have hg_s : ∀ j ∈ s, Continuous (g j) := by
            intro j hj
            exact hg j (Finset.mem_insert_of_mem hj)
          have hsum : Continuous
              (fun p : Vec d × T => g a p + ∑ j ∈ s, g j p) :=
            hg_a.add (ih hg_s)
          simpa [Finset.sum_insert ha] using hsum
    have hfun_cont : Continuous fun p : Vec d × T => eucDot p.1 (θ p.2) := by
      have hsum := cont_finset_sum Finset.univ
        (fun (j : Fin d) (p : Vec d × T) => p.1 j * θ p.2 j) ?_
      · simpa only [eucDot] using hsum
      · intro j _
        have h1 : Continuous fun p : Vec d × T => p.1 j :=
          (continuous_apply j).comp continuous_fst
        have h2 : Continuous fun p : Vec d × T => θ p.2 j :=
          (continuous_apply j).comp (hθ.comp continuous_snd)
        exact h1.mul h2
    have hKcompact : IsCompact
        ((fun p : Vec d × T => eucDot p.1 (θ p.2)) '' (Ω ×ˢ (Set.univ : Set T))) :=
      hprod.image hfun_cont
    obtain ⟨K, hK⟩ := hKcompact.isBounded.subset_closedBall (0 : ℝ)
    have hbound : ∀ (w : Vec d), w ∈ Ω → ∀ t : T, |eucDot w (θ t)| ≤ K := by
      intro w hw t
      have hmem : eucDot w (θ t) ∈
          (fun p : Vec d × T => eucDot p.1 (θ p.2)) ''
            (Ω ×ˢ (Set.univ : Set T)) :=
        ⟨(w, t), ⟨hw, trivial⟩, rfl⟩
      have hdist := hK hmem
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hdist
    have hKnonneg : 0 ≤ K := by
      let t0 : T := Classical.arbitrary T
      have h := hbound w0 hw0 t0
      exact le_trans (abs_nonneg _) h
    exact ⟨K, hKnonneg, hbound⟩
  obtain ⟨K, hKnonneg, hAbsBound⟩ := hEucBound
  have hSupportAbs : ∀ t : T, |supportFunction Ω (θ t)| ≤ K := by
    intro t
    have hupper : supportFunction Ω (θ t) ≤ K := by
      refine ciSup_le ?_
      intro w
      exact (abs_le.mp (hAbsBound (w : Vec d) w.2 t)).2
    have hbddRange : BddAbove
        (Set.range (fun w : Ω => eucDot (w : Vec d) (θ t))) := by
      refine ⟨K, ?_⟩
      rintro y ⟨w, rfl⟩
      exact (abs_le.mp (hAbsBound (w : Vec d) w.2 t)).2
    have hw0le : eucDot w0 (θ t) ≤ supportFunction Ω (θ t) :=
      le_ciSup hbddRange (⟨w0, hw0⟩ : Ω)
    have hlower0 : -K ≤ eucDot w0 (θ t) :=
      (abs_le.mp (hAbsBound w0 hw0 t)).1
    exact abs_le.mpr ⟨le_trans hlower0 hw0le, hupper⟩
  have hIntegralAbsBound : ∀ (π : Vec N → Vec d), Measurable π →
      (∀ x : Vec N, π x ∈ Ω) → ∀ t : T,
      |∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)| ≤ K := by
    intro π hπ hπΩ t
    haveI : IsProbabilityMeasure (ν t) := hν_prob t
    have hint := hAdmIntegrable π hπ hπΩ t
    have hmono : ∫ x : Vec N, |eucDot (π x) (θ t)| ∂(ν t) ≤
        ∫ x : Vec N, K ∂(ν t) :=
      MeasureTheory.integral_mono hint.abs
        (MeasureTheory.integrable_const (μ := ν t) K)
        (fun x => hAbsBound (π x) (hπΩ x) t)
    have hconst : ∫ x : Vec N, K ∂(ν t) = K := by
      simp [MeasureTheory.integral_const]
    exact le_trans MeasureTheory.abs_integral_le_integral_abs
      (le_trans hmono (le_of_eq hconst))
  have hGlobalQBound : ∀ (π : Vec N → Vec d), Measurable π →
      (∀ x : Vec N, π x ∈ Ω) → ∀ t : T, |q π t| ≤ 2 * K := by
    intro π hπ hπΩ t
    have hsup := hSupportAbs t
    have hint := hIntegralAbsBound π hπ hπΩ t
    have htri : |supportFunction Ω (θ t) -
          ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)| ≤
        |supportFunction Ω (θ t)| +
          |∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)| := by
      have h := abs_add_le (supportFunction Ω (θ t))
        (-(∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)))
      simpa [sub_eq_add_neg, abs_neg] using h
    calc
      |q π t| = |supportFunction Ω (θ t) -
            ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)| := rfl
      _ ≤ |supportFunction Ω (θ t)| +
            |∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)| := htri
      _ ≤ K + K := add_le_add hsup hint
      _ = 2 * K := by ring
  have hq_cont : ∀ (π : Vec N → Vec d), Measurable π →
      (∀ x : Vec N, π x ∈ Ω) → Continuous (q π) := by
    intro π hπ hπΩ
    rw [Metric.continuous_iff]
    intro t ε hε
    obtain ⟨ρ, hρpos, hρeq⟩ := hUniformEquicont (ε / 2) (by linarith)
    refine ⟨ρ, hρpos, ?_⟩
    intro s hs
    have h := hρeq s t hs π hπ hπΩ
    rw [Real.dist_eq]
    linarith
  have hQIntegralBounds : ∀ (τ : Measure T), IsProbabilityMeasure τ →
      ∀ (π : Vec N → Vec d), Measurable π →
      (∀ x : Vec N, π x ∈ Ω) →
      -(2 * K) ≤ ∫ t : T, q π t ∂τ ∧
        ∫ t : T, q π t ∂τ ≤ 2 * K := by
    intro τ hτprob π hπ hπΩ
    haveI : IsProbabilityMeasure τ := hτprob
    have hint : Integrable (q π) τ := by
      refine Integrable.of_bound
        (hq_cont π hπ hπΩ).measurable.aestronglyMeasurable (2 * K) ?_
      filter_upwards with t
      simpa [Real.norm_eq_abs] using hGlobalQBound π hπ hπΩ t
    have hconst_pos : Integrable (fun _ : T => 2 * K) τ :=
      MeasureTheory.integrable_const (2 * K)
    have hconst_neg : Integrable (fun _ : T => -(2 * K)) τ :=
      MeasureTheory.integrable_const (-(2 * K))
    constructor
    · have hmono : ∫ t : T, (fun _ : T => -(2 * K)) t ∂τ ≤
          ∫ t : T, q π t ∂τ :=
        MeasureTheory.integral_mono hconst_neg hint
          (fun t => (abs_le.mp (hGlobalQBound π hπ hπΩ t)).1)
      have hval : ∫ t : T, (fun _ : T => -(2 * K)) t ∂τ = -(2 * K) := by
        simp [MeasureTheory.integral_const]
      linarith
    · have hmono : ∫ t : T, q π t ∂τ ≤
          ∫ t : T, (fun _ : T => 2 * K) t ∂τ :=
        MeasureTheory.integral_mono hint hconst_pos
          (fun t => (abs_le.mp (hGlobalQBound π hπ hπΩ t)).2)
      have hval : ∫ t : T, (fun _ : T => 2 * K) t ∂τ = 2 * K := by
        simp [MeasureTheory.integral_const]
      linarith
  have hContCompactBddBelow : ∀ (f : (Fin m → Vec d) → ℝ),
      Continuous f →
      BddBelow {y : ℝ | ∃ a ∈ closure S, y = f a} := by
    intro f hf
    have hC_compact' : IsCompact (closure S) := by
      simpa only [C] using hC_compact
    have hK : IsCompact (f '' closure S) := hC_compact'.image hf
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨-R, ?_⟩
    intro y hy
    rcases hy with ⟨a, ha, rfl⟩
    have hmem : f a ∈ f '' closure S := ⟨a, ha, rfl⟩
    have hdist := hR hmem
    have habs : |f a| ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hdist
    exact (abs_le.mp habs).1
  have hInfClosure : ∀ (S0 : Set (Fin m → Vec d))
      (f0 : (Fin m → Vec d) → ℝ),
      S0.Nonempty → Continuous f0 →
      BddBelow {y : ℝ | ∃ a ∈ closure S0, y = f0 a} →
      sInf {y : ℝ | ∃ a ∈ closure S0, y = f0 a} =
        sInf {y : ℝ | ∃ a ∈ S0, y = f0 a} := by
    intro S0 f0 hS0ne hf0 hbdd
    let A : Set ℝ := {y | ∃ a ∈ S0, y = f0 a}
    let B : Set ℝ := {y | ∃ a ∈ closure S0, y = f0 a}
    have hAne : A.Nonempty := by
      rcases hS0ne with ⟨a, ha⟩
      exact ⟨f0 a, a, ha, rfl⟩
    have hBne : B.Nonempty := by
      rcases hS0ne.closure with ⟨a, ha⟩
      exact ⟨f0 a, a, ha, rfl⟩
    have hbddA : BddBelow A := by
      rcases hbdd with ⟨L, hL⟩
      refine ⟨L, ?_⟩
      intro y hy
      rcases hy with ⟨a, ha, rfl⟩
      exact hL ⟨a, subset_closure ha, rfl⟩
    apply le_antisymm
    · refine le_csInf hAne ?_
      intro y hy
      rcases hy with ⟨a, ha, rfl⟩
      exact csInf_le hbdd ⟨a, subset_closure ha, rfl⟩
    · have hclosed : IsClosed {a : Fin m → Vec d | sInf A ≤ f0 a} := by
        have hpre := IsClosed.preimage hf0
          (t := Set.Ici (sInf A)) isClosed_Ici
        simpa only [Set.preimage, Set.mem_Ici] using hpre
      have hsub : S0 ⊆ {a : Fin m → Vec d | sInf A ≤ f0 a} := by
        intro a ha
        exact csInf_le hbddA ⟨a, ha, rfl⟩
      have hCsub := closure_minimal hsub hclosed
      refine le_csInf hBne ?_
      intro y hy
      rcases hy with ⟨a, haC, rfl⟩
      exact hCsub haC
  have hWeightedInfEq : ∀ (lam : Fin m → ℝ),
      (∀ i : Fin m, 0 ≤ lam i) → (∑ i : Fin m, lam i) = 1 →
      sInf {y : ℝ | ∃ a ∈ C, y = gweighted lam a} =
        sInf {t : ℝ | ∃ π : Vec N → Vec d,
          Measurable π ∧ (∀ x : Vec N, π x ∈ Ω) ∧
          t = ∫ u : T, q π u ∂(tau lam)} := by
    intro lam hlamnonneg hlamsum
    have hcw := hInfClosure S (gweighted lam) hS_nonempty
      (hgweighted_cont lam)
      (hContCompactBddBelow (gweighted lam) (hgweighted_cont lam))
    have hset : {y : ℝ | ∃ a ∈ S, y = gweighted lam a} =
        {t : ℝ | ∃ π : Vec N → Vec d,
          Measurable π ∧ (∀ x : Vec N, π x ∈ Ω) ∧
          t = ∫ u : T, q π u ∂(tau lam)} := by
      ext y
      constructor
      · rintro ⟨a, haS, hy⟩
        rcases haS with ⟨π, hπ, hπΩ, rfl⟩
        refine ⟨π, hπ, hπΩ, ?_⟩
        rw [hy, hTuple_weighted lam π hπ hπΩ,
          ← hTauIntegral lam hlamnonneg π hπ hπΩ]
      · rintro ⟨π, hπ, hπΩ, hy⟩
        refine ⟨aTuple π, ⟨π, hπ, hπΩ, rfl⟩, ?_⟩
        rw [hy, hTauIntegral lam hlamnonneg π hπ hπΩ,
          ← hTuple_weighted lam π hπ hπΩ]
    calc
      sInf {y : ℝ | ∃ a ∈ C, y = gweighted lam a}
          = sInf {y : ℝ | ∃ a ∈ closure S, y = gweighted lam a} := by
              simp only [C]
      _ = sInf {y : ℝ | ∃ a ∈ S, y = gweighted lam a} := hcw
      _ = sInf {t : ℝ | ∃ π : Vec N → Vec d,
            Measurable π ∧ (∀ x : Vec N, π x ∈ Ω) ∧
            t = ∫ u : T, q π u ∂(tau lam)} := by rw [hset]
  have hMaxSetEq : {y : ℝ | ∃ a ∈ S, y = gmax a} =
      {r : ℝ | ∃ π : Vec N → Vec d, Measurable π ∧
        (∀ x : Vec N, π x ∈ Ω) ∧
        r = F.sup' hF (fun s => q π s)} := by
    ext r
    constructor
    · rintro ⟨a, haS, hr⟩
      rcases haS with ⟨π, hπ, hπΩ, rfl⟩
      refine ⟨π, hπ, hπΩ, ?_⟩
      rw [hr, hTuple_gmax π hπ hπΩ]
    · rintro ⟨π, hπ, hπΩ, hr⟩
      refine ⟨aTuple π, ⟨π, hπ, hπΩ, rfl⟩, ?_⟩
      rw [hr, ← hTuple_gmax π hπ hπΩ]
  have hLeftEq :
      sInf {r : ℝ | ∃ π : Vec N → Vec d, Measurable π ∧
        (∀ x : Vec N, π x ∈ Ω) ∧
        r = F.sup' hF (fun s => q π s)} =
        sInf {y : ℝ | ∃ a ∈ C, y = gmax a} := by
    have hcw := hInfClosure S gmax hS_nonempty hgmax_cont
      (hContCompactBddBelow gmax hgmax_cont)
    calc
      sInf {r : ℝ | ∃ π : Vec N → Vec d, Measurable π ∧
            (∀ x : Vec N, π x ∈ Ω) ∧
            r = F.sup' hF (fun s => q π s)}
          = sInf {y : ℝ | ∃ a ∈ S, y = gmax a} := by rw [hMaxSetEq]
      _ = sInf {y : ℝ | ∃ a ∈ closure S, y = gmax a} := hcw.symm
      _ = sInf {y : ℝ | ∃ a ∈ C, y = gmax a} := by simp only [C]
  have hRsetBddAbove : BddAbove
      {r : ℝ | ∃ τ : Measure T, IsProbabilityMeasure τ ∧
        r = sInf {a : ℝ | ∃ π : Vec N → Vec d, Measurable π ∧
          (∀ x : Vec N, π x ∈ Ω) ∧
          a = ∫ t : T, q π t ∂τ}} := by
    refine ⟨2 * K, ?_⟩
    rintro r ⟨τ, hτprob, rfl⟩
    have hbddBelowInner : BddBelow
        {a : ℝ | ∃ π : Vec N → Vec d, Measurable π ∧
          (∀ x : Vec N, π x ∈ Ω) ∧
          a = ∫ t : T, q π t ∂τ} := by
      refine ⟨-(2 * K), ?_⟩
      intro a ha
      rcases ha with ⟨π, hπ, hπΩ, rfl⟩
      exact (hQIntegralBounds τ hτprob π hπ hπΩ).1
    let πw : Vec N → Vec d := fun _ : Vec N => w0
    have hπw_meas : Measurable πw := measurable_const
    have hπw_map : ∀ x : Vec N, πw x ∈ Ω := fun _ => hw0
    have hmem : ∫ t : T, q πw t ∂τ ∈
        {a : ℝ | ∃ π : Vec N → Vec d, Measurable π ∧
          (∀ x : Vec N, π x ∈ Ω) ∧
          a = ∫ t : T, q π t ∂τ} :=
      ⟨πw, hπw_meas, hπw_map, rfl⟩
    have hle := csInf_le hbddBelowInner hmem
    have hupper := (hQIntegralBounds τ hτprob πw hπw_meas hπw_map).2
    exact le_trans hle hupper
  have hMin := finite_compact_convex_minimax_c672a638 d m hm C
    hC_nonempty hC_compact hC_convex z c
  have hMinEq :
      sInf {y : ℝ | ∃ a ∈ C, y = gmax a} =
        sSup {r : ℝ | ∃ lam : Fin m → ℝ,
          (∀ i : Fin m, 0 ≤ lam i) ∧
          (∑ i : Fin m, lam i) = 1 ∧
          r = sInf {t : ℝ | ∃ a ∈ C, t = gweighted lam a}} := by
    simpa only [gmax, gweighted] using hMin.1
  have hMinSetNonempty :
      {r : ℝ | ∃ lam : Fin m → ℝ,
        (∀ i : Fin m, 0 ≤ lam i) ∧
        (∑ i : Fin m, lam i) = 1 ∧
        r = sInf {t : ℝ | ∃ a ∈ C, t = gweighted lam a}}.Nonempty := by
    rcases hMin.2.2 with ⟨lam0, hlam0nonneg, hlam0sum, _⟩
    refine ⟨sInf {t : ℝ | ∃ a ∈ C, t = gweighted lam0 a}, ?_⟩
    exact ⟨lam0, hlam0nonneg, hlam0sum, rfl⟩
  rw [hLeftEq, hMinEq]
  refine csSup_le hMinSetNonempty ?_
  intro r hr
  rcases hr with ⟨lam, hlamnonneg, hlamsum, rfl⟩
  rw [hWeightedInfEq lam hlamnonneg hlamsum]
  have hmemR : sInf {a : ℝ | ∃ π : Vec N → Vec d, Measurable π ∧
      (∀ x : Vec N, π x ∈ Ω) ∧
      a = ∫ t : T, q π t ∂(tau lam)} ∈
      {r : ℝ | ∃ τ : Measure T, IsProbabilityMeasure τ ∧
        r = sInf {a : ℝ | ∃ π : Vec N → Vec d, Measurable π ∧
          (∀ x : Vec N, π x ∈ Ω) ∧
          a = ∫ t : T, q π t ∂τ}} := by
    refine ⟨tau lam, hTau_prob lam hlamnonneg hlamsum, rfl⟩
  exact le_csSup hRsetBddAbove hmemR
  /- @proof-region region.target-node.session.6884f9ee6a948a61 end -/

end Statlib.Imported

