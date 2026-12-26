import Lean
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Vocabulary
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Base
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ExternalNodes.Node_db4d645b77957b8d955d
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ExternalNodes.Node_4e38c0b212aeaf238af1

namespace PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem permutation_clique_overlap_moment_bound_8cf8ef2f : ∀ (m k d : ℕ) (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ m) (hd : 1 ≤ d),
    (1 : ℝ) / ((m.factorial : ℝ) ^ 2) *
      ∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
        (((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d)
    ≤ (2 : ℝ) ^ d *
      ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2))) ^ (2 * d) := by
  /- @proof-region region.target-node.session.3c998802a268dfb8 begin -/
  intro m k d hm hk1 hk2 hd
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk1
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
  have harg_gt_one :
      (1 : ℝ) < 1 + 2 * (d : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2) := by
    have hpos : 0 < 2 * (d : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2) := by positivity
    linarith
  have hlog_pos :
      0 < Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2)) :=
    Real.log_pos harg_gt_one
  let V : Equiv.Perm (Fin m) → Finset (Fin m) :=
    fun π => Finset.univ.filter (fun i => (π i).val < k)
  have hV_card : ∀ π, (V π).card = k := by
    intro π
    have himage : V π =
        Finset.univ.image (fun j : Fin k => π.symm (Fin.castLE hk2 j)) := by
      ext i
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro hi
        refine ⟨⟨(π i).val, hi⟩, ?_⟩
        have hX : Fin.castLE hk2 (⟨(π i).val, hi⟩ : Fin k) = π i := by
          ext
          simp
        rw [hX, Equiv.symm_apply_apply]
      · rintro ⟨j, hj⟩
        subst i
        simp
    rw [himage, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hab' : Fin.castLE hk2 a = Fin.castLE hk2 b :=
        π.symm.injective hab
      exact Fin.ext (by simpa using congrArg Fin.val hab')
  have hEdgeSetBound : ∀ S : Finset (Fin m),
      ((Finset.univ.filter (fun e : Edge m =>
        e.val.1 ∈ S ∧ e.val.2 ∈ S)).card : ℝ) ≤ (S.card : ℝ) ^ 2 / 2 := by
    intro S
    let T := (S.product S).filter (fun p : Fin m × Fin m => p.1 < p.2)
    let F := Finset.univ.filter (fun e : Edge m =>
      e.val.1 ∈ S ∧ e.val.2 ∈ S)
    have hFT : F.card = T.card := by
      have hbij : T.card = F.card := by
        refine Finset.card_bij
          (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_
        · intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hpS := Finset.mem_product.mp hp'.1
          simp [F, hpS.1, hpS.2]
        · intro p hp q hq heq
          exact congrArg Subtype.val heq
        · intro e he
          have he' := Finset.mem_filter.mp he
          refine ⟨e.val, ?_, ?_⟩
          · simp [T, he'.1, he'.2, e.property]
          · exact Subtype.ext rfl
      exact hbij.symm
    let A := ∑ x ∈ S, ∑ y ∈ S, if x < y then (1 : ℕ) else 0
    let B := ∑ x ∈ S, ∑ y ∈ S, if y < x then (1 : ℕ) else 0
    have hTcard : T.card = A := by
      simp only [T, A, Finset.card_filter]
      exact Finset.sum_product S S (fun p : Fin m × Fin m =>
        if p.1 < p.2 then (1 : ℕ) else 0)
    have hBA : B = A := by
      simpa [A, B] using
        (Finset.sum_comm (s := S) (t := S)
          (f := fun x y : Fin m => if y < x then (1 : ℕ) else 0))
    have hbin : ∀ x y : Fin m,
        (if x < y then (1 : ℕ) else 0) + (if y < x then (1 : ℕ) else 0) =
          if x = y then 0 else 1 := by
      intro x y
      by_cases hxy : x = y
      · subst y; simp
      · rcases lt_or_gt_of_ne hxy with h | h
        · simp [h, ne_of_lt h, not_lt.mpr (le_of_lt h)]
        · simp [h, ne_of_gt h, not_lt.mpr (le_of_lt h)]
    have hinner : ∀ x ∈ S,
        ∑ y ∈ S, (if x = y then (0 : ℕ) else 1) = S.card - 1 := by
      intro x hx
      have hfun : (fun y : Fin m => (if x = y then (0 : ℕ) else 1)) =
          (fun y : Fin m => if x ≠ y then 1 else 0) := by
        funext y
        by_cases h : x = y <;> simp [h]
      rw [hfun, ← Finset.card_filter (p := fun y : Fin m => x ≠ y) (s := S)]
      have hs : S.filter (fun y : Fin m => x ≠ y) = S.erase x := by
        ext y
        simp [Finset.mem_erase, ne_comm, and_comm]
      rw [hs, Finset.card_erase_of_mem hx]
    have hdiag : ∑ x ∈ S, ∑ y ∈ S, (if x = y then (0 : ℕ) else 1) =
        S.card * (S.card - 1) := by
      calc
        ∑ x ∈ S, ∑ y ∈ S, (if x = y then (0 : ℕ) else 1)
            = ∑ x ∈ S, (S.card - 1) := by
                exact Finset.sum_congr rfl fun x hx => hinner x hx
        _ = S.card * (S.card - 1) := by simp
    have hAB : A + B = S.card * (S.card - 1) := by
      calc
        A + B = ∑ x ∈ S, ((∑ y ∈ S, if x < y then (1 : ℕ) else 0) +
            (∑ y ∈ S, if y < x then (1 : ℕ) else 0)) := by
              rw [Finset.sum_add_distrib]
        _ = ∑ x ∈ S, ∑ y ∈ S,
            ((if x < y then (1 : ℕ) else 0) +
              (if y < x then (1 : ℕ) else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              exact (Finset.sum_add_distrib).symm
        _ = ∑ x ∈ S, ∑ y ∈ S, (if x = y then (0 : ℕ) else 1) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              exact Finset.sum_congr rfl fun y hy => hbin x y
        _ = S.card * (S.card - 1) := hdiag
    have h2A : 2 * A = S.card * (S.card - 1) := by
      have hAA : A + A = S.card * (S.card - 1) := by
        simpa [hBA] using hAB
      simpa [two_mul] using hAA
    have h2Ale : 2 * A ≤ S.card * S.card := by
      rw [h2A]
      exact Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
    have hAle : (A : ℝ) ≤ (S.card : ℝ) ^ 2 / 2 := by
      have h2AleR : (2 : ℝ) * (A : ℝ) ≤
          (S.card : ℝ) * (S.card : ℝ) := by
        exact_mod_cast h2Ale
      have hAle' : (A : ℝ) ≤
          (S.card : ℝ) * (S.card : ℝ) / 2 := by linarith
      simpa [pow_two] using hAle'
    rw [hFT, hTcard]
    exact hAle
  have hEdgeNcard : ∀ π σ : Equiv.Perm (Fin m),
      ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ≤
        (((V π ∩ V σ).card : ℝ) ^ 2) / 2 := by
    intro π σ
    have hset : cliqueEdges m k π ∩ cliqueEdges m k σ =
        {e : Edge m | e.val.1 ∈ V π ∩ V σ ∧ e.val.2 ∈ V π ∩ V σ} := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, cliqueEdges,
        cliqueVertices, V, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    rw [hset, Set.ncard_eq_toFinset_card', Set.toFinset_setOf]
    exact hEdgeSetBound (V π ∩ V σ)
  have hEdgePowBound : ∀ π σ : Equiv.Perm (Fin m),
      ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d ≤
        (1 / 2 : ℝ) ^ d * ((V π ∩ V σ).card : ℝ) ^ (2 * d) := by
    intro π σ
    have hHnonneg : 0 ≤ ((V π ∩ V σ).card : ℝ) := by positivity
    have hpow : (((V π ∩ V σ).card : ℝ) ^ 2 / 2) ^ d =
        (1 / 2 : ℝ) ^ d * ((V π ∩ V σ).card : ℝ) ^ (2 * d) := by
      calc
        (((V π ∩ V σ).card : ℝ) ^ 2 / 2) ^ d
            = ((1 / 2 : ℝ) * ((V π ∩ V σ).card : ℝ) ^ 2) ^ d := by
                ring_nf
        _ = (1 / 2 : ℝ) ^ d * (((V π ∩ V σ).card : ℝ) ^ 2) ^ d := by
                rw [mul_pow]
        _ = (1 / 2 : ℝ) ^ d * ((V π ∩ V σ).card : ℝ) ^ (2 * d) := by
                rw [pow_mul]
    calc
      ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d
          ≤ ((((V π ∩ V σ).card : ℝ) ^ 2) / 2) ^ d :=
            pow_le_pow_left₀ (by positivity) (hEdgeNcard π σ) d
      _ = (1 / 2 : ℝ) ^ d * ((V π ∩ V σ).card : ℝ) ^ (2 * d) := hpow
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hcast_inj : Function.Injective (Fin.castLE hk2 : Fin k → Fin m) := by
    intro a b h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  let Inj := {g : Fin k → Fin m // Function.Injective g}
  haveI : Nonempty Inj :=
    ⟨⟨fun j : Fin k => Fin.castLE hk2 j, hcast_inj⟩⟩
  let μ0 : Measure (Fin m) := (PMF.uniformOfFintype (Fin m)).toMeasure
  let iidLaw : Measure (Fin k → Fin m) := Measure.pi (fun _ : Fin k => μ0)
  let worLaw : Measure (Fin k → Fin m) :=
    Measure.map (fun g : Inj => (g.1 : Fin k → Fin m))
      ((PMF.uniformOfFintype Inj).toMeasure)
  have hSubtypeCard :
      Fintype.card Inj = m.descFactorial k := by
    let e : Inj ≃ (Fin k ↪ Fin m) :=
      { toFun := fun g => ⟨g.1, g.2⟩
        invFun := fun e => ⟨e.1, e.2⟩
        left_inv := by intro g; rfl
        right_inv := by intro e; cases e; rfl }
    rw [Fintype.card_congr e, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin]
  have hIidIndep :
      ProbabilityTheory.iIndepFun
        (fun (i : Fin k) (g : Fin k → Fin m) => g i) iidLaw := by
    dsimp [iidLaw]
    refine ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin k => μ0)
      (X := fun _ : Fin k => (id : Fin m → Fin m)) ?_
    intro i
    exact aemeasurable_id
  have hμ0_single : ∀ j : Fin m, μ0 {j} = (m : NNReal)⁻¹ := by
    intro j
    dsimp [μ0]
    rw [PMF.toMeasure_uniformOfFintype_apply {j} (measurableSet_singleton j)]
    simp
    rw [ENNReal.coe_inv (r := (m : NNReal))
      (by exact_mod_cast (by omega : m ≠ 0)), ENNReal.coe_natCast]
  have hIidUniform : ∀ (i : Fin k) (j : Fin m),
      iidLaw {g : Fin k → Fin m | g i = j} = (m : NNReal)⁻¹ := by
    intro i j
    have hmap := Measure.pi_map_eval (fun _ : Fin k => μ0) i
    have hmap_i : Measure.map (Function.eval i) iidLaw = μ0 := by
      simpa [iidLaw] using hmap
    have hmeas : Measurable
        (Function.eval i : (Fin k → Fin m) → Fin m) := by
      measurability
    have hset : {g : Fin k → Fin m | g i = j} =
        (Function.eval i : (Fin k → Fin m) → Fin m) ⁻¹' ({j} : Set (Fin m)) :=
      rfl
    rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton j),
      hmap_i, hμ0_single j]
  have hWorSupport : ∀ᵐ g ∂worLaw, Function.Injective (g : Fin k → Fin m) := by
    rw [MeasureTheory.ae_iff]
    have hmeas : Measurable
        (fun g : Inj => (g.1 : Fin k → Fin m)) := by
      measurability
    change (Measure.map (fun g : Inj => (g.1 : Fin k → Fin m))
      ((PMF.uniformOfFintype Inj).toMeasure))
        {g : Fin k → Fin m | ¬ Function.Injective g} = 0
    rw [Measure.map_apply hmeas]
    · have hpre :
          (fun g : Inj => (g.1 : Fin k → Fin m)) ⁻¹'
            {g : Fin k → Fin m | ¬ Function.Injective g} = ∅ := by
        ext g
        simp [g.2]
      rw [hpre]
      simp
    · measurability
  have hWorUniform : ∀ (v : Fin k → Fin m), Function.Injective v →
      worLaw {g : Fin k → Fin m | g = v} =
        (Fintype.card Inj : NNReal)⁻¹ := by
    intro v hv
    let ev : Inj := ⟨v, hv⟩
    have hmeas : Measurable
        (fun g : Inj => (g.1 : Fin k → Fin m)) := by
      measurability
    have hpre :
        (fun g : Inj => (g.1 : Fin k → Fin m)) ⁻¹'
          {g : Fin k → Fin m | g = v} = {ev} := by
      ext g
      simp [ev]
      constructor
      · intro h
        exact Subtype.ext h
      · intro h
        subst g
        rfl
    change (Measure.map (fun g : Inj => (g.1 : Fin k → Fin m))
      ((PMF.uniformOfFintype Inj).toMeasure))
        {g : Fin k → Fin m | g = v} = _
    rw [Measure.map_apply hmeas, hpre]
    · rw [PMF.toMeasure_uniformOfFintype_apply {ev}
        (measurableSet_singleton ev)]
      simp
    · measurability
  have hWorCard :
      Fintype.card Inj = m.descFactorial k := hSubtypeCard
  haveI : IsProbabilityMeasure iidLaw := by
    dsimp [iidLaw]
    infer_instance
  haveI : IsProbabilityMeasure worLaw := by
    constructor
    dsimp [worLaw]
    rw [Measure.map_apply (by measurability) MeasurableSet.univ]
    simp
  let C : Equiv.Perm (Fin m) → Fin m → ℝ :=
    fun π x => if x ∈ V π then (1 : ℝ) else 0
  let Y : Equiv.Perm (Fin m) → (Fin k → Fin m) → ℝ :=
    fun π g => ∑ i : Fin k, C π (g i)
  have hEven : Even (2 * d) := ⟨d, by ring⟩
  have hf_cont : Continuous (fun x : ℝ => x ^ (2 * d)) := by fun_prop
  have hf_convex : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ (2 * d)) :=
    hEven.convexOn_pow
  have hHoeff : ∀ π : Equiv.Perm (Fin m),
      ∫ g, (Y π g) ^ (2 * d) ∂worLaw ≤
        ∫ g, (Y π g) ^ (2 * d) ∂iidLaw := by
    intro π
    exact ext_hoeffding_1963_theorem_4_4e38c0b2 m k (by omega) hk2 (C π)
      iidLaw worLaw hIidIndep hIidUniform hWorSupport hWorUniform hWorCard
      (fun x : ℝ => x ^ (2 * d)) hf_cont hf_convex
  have hμ0_real_single : ∀ j : Fin m, μ0.real {j} = (m : ℝ)⁻¹ := by
    intro j
    change (μ0 {j}).toReal = (m : ℝ)⁻¹
    rw [hμ0_single j, ENNReal.coe_toReal]
    norm_cast
  have hμ0_int : ∀ f : Fin m → ℝ,
      ∫ x, f x ∂μ0 = (1 / (m : ℝ)) * ∑ x : Fin m, f x := by
    intro f
    rw [MeasureTheory.integral_fintype f MeasureTheory.Integrable.of_finite]
    have hsimp : (∑ x : Fin m, μ0.real {x} • f x) =
        ∑ x : Fin m, (m : ℝ)⁻¹ * f x := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      rw [hμ0_real_single x, smul_eq_mul]
    rw [hsimp, ← Finset.mul_sum, one_div]
  have hsumC : ∀ π : Equiv.Perm (Fin m),
      ∑ x : Fin m, C π x = (k : ℝ) := by
    intro π
    have hnat : (∑ x : Fin m, if x ∈ V π then (1 : ℕ) else 0) = k := by
      rw [← Finset.card_filter (p := fun x : Fin m => x ∈ V π)
        (s := Finset.univ)]
      have hfilt :
          Finset.filter (fun x : Fin m => x ∈ V π) Finset.univ = V π := by
        ext x
        simp
      rw [hfilt, hV_card]
    have hreal :
        (∑ x : Fin m, (if x ∈ V π then (1 : ℝ) else 0)) = (k : ℝ) := by
      exact_mod_cast hnat
    simpa [C] using hreal
  have hcoordInt : ∀ (π : Equiv.Perm (Fin m)) (i : Fin k),
      ∫ g, C π (g i) ∂iidLaw = (k : ℝ) / (m : ℝ) := by
    intro π i
    have hpi : ∫ g, C π (g i) ∂iidLaw = ∫ x, C π x ∂μ0 := by
      dsimp [iidLaw]
      exact MeasureTheory.integral_comp_eval (μ := fun _ : Fin k => μ0)
        (i := i) (f := C π) (by measurability)
    rw [hpi, hμ0_int (C π), hsumC π, div_eq_mul_inv]
    ring
  have hYint : ∀ π : Equiv.Perm (Fin m),
      ∫ g, Y π g ∂iidLaw = (k : ℝ) ^ 2 / (m : ℝ) := by
    intro π
    dsimp [Y]
    rw [MeasureTheory.integral_finset_sum Finset.univ]
    · simp_rw [hcoordInt π]
      simp [div_eq_mul_inv]
      ring
    · intro i hi
      exact MeasureTheory.Integrable.of_finite
  have hsumExp : ∀ (π : Equiv.Perm (Fin m)) (t : ℝ),
      ∑ x : Fin m, Real.exp (t * C π x) =
        (m : ℝ) + (k : ℝ) * (Real.exp t - 1) := by
    intro π t
    have hpt : ∀ x : Fin m,
        Real.exp (t * C π x) = 1 + C π x * (Real.exp t - 1) := by
      intro x
      by_cases hx : x ∈ V π <;> simp [C, hx]
    calc
      ∑ x : Fin m, Real.exp (t * C π x)
          = ∑ x : Fin m, (1 + C π x * (Real.exp t - 1)) := by
              exact Finset.sum_congr rfl fun x hx => hpt x
      _ = (∑ x : Fin m, (1 : ℝ)) +
            ∑ x : Fin m, C π x * (Real.exp t - 1) := by
              rw [Finset.sum_add_distrib]
      _ = (m : ℝ) + (k : ℝ) * (Real.exp t - 1) := by
              rw [show (∑ x : Fin m, (1 : ℝ)) = (m : ℝ) by simp,
                show (∑ x : Fin m, C π x * (Real.exp t - 1)) =
                  (∑ x : Fin m, C π x) * (Real.exp t - 1) by
                    rw [Finset.sum_mul],
                hsumC π]
  have hμ0_exp : ∀ (π : Equiv.Perm (Fin m)) (t : ℝ),
      ∫ x, Real.exp (t * C π x) ∂μ0 =
        1 + ((k : ℝ) / (m : ℝ)) * (Real.exp t - 1) := by
    intro π t
    rw [hμ0_int (fun x => Real.exp (t * C π x)), hsumExp π t]
    field_simp [hm_pos.ne']
  have hExpIntegral : ∀ (π : Equiv.Perm (Fin m)) (t : ℝ),
      ∫ g, Real.exp (t * Y π g) ∂iidLaw =
        (1 + ((k : ℝ) / (m : ℝ)) * (Real.exp t - 1)) ^ k := by
    intro π t
    have hfun : (fun g : Fin k → Fin m => Real.exp (t * Y π g)) =
        (fun g : Fin k → Fin m =>
          ∏ i : Fin k, Real.exp (t * C π (g i))) := by
      funext g
      dsimp [Y]
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hfun]
    dsimp [iidLaw]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (_ : Fin k) (x : Fin m) => Real.exp (t * C π x))]
    simp [hμ0_exp π t]
  have hMGF : ∀ (π : Equiv.Perm (Fin m)) (t : ℝ), 0 < t →
      ∫ g, Real.exp (t * Y π g) ∂iidLaw ≤
        Real.exp (((k : ℝ) ^ 2 / (m : ℝ)) * (Real.exp t - 1)) := by
    intro π t ht
    rw [hExpIntegral π t]
    let x : ℝ := ((k : ℝ) / (m : ℝ)) * (Real.exp t - 1)
    have hx_nonneg : 0 ≤ x := by
      dsimp [x]
      apply mul_nonneg
      · positivity
      · have hexp : 1 ≤ Real.exp t := by
          have h := Real.exp_monotone (le_of_lt ht)
          simpa using h
        linarith
    have hbase_nonneg : 0 ≤ 1 + x := by linarith
    have hstep : (1 + x) ^ k ≤ (Real.exp x) ^ k := by
      exact pow_le_pow_left₀ hbase_nonneg
        (by linarith [Real.add_one_le_exp x]) k
    calc
      (1 + x) ^ k ≤ (Real.exp x) ^ k := hstep
      _ = Real.exp ((k : ℝ) * x) := by
            rw [← Real.exp_nat_mul]
      _ = Real.exp (((k : ℝ) ^ 2 / (m : ℝ)) * (Real.exp t - 1)) := by
            congr 1
            dsimp [x]
            field_simp [hm_pos.ne']
  have hY_nonneg : ∀ (π : Equiv.Perm (Fin m)) (g : Fin k → Fin m),
      0 ≤ Y π g := by
    intro π g
    dsimp [Y]
    refine Finset.sum_nonneg ?_
    intro i hi
    dsimp [C]
    split_ifs <;> norm_num
  have hY_exp_integrable : ∀ (π : Equiv.Perm (Fin m)) (t : ℝ), 0 ≤ t →
      MeasureTheory.Integrable (fun g => Real.exp (t * Y π g)) iidLaw := by
    intro π t ht
    exact MeasureTheory.Integrable.of_finite
  have hLamPos : 0 < (k : ℝ) ^ 2 / (m : ℝ) := by positivity
  have hIidMoment : ∀ π : Equiv.Perm (Fin m),
      ∫ g, (Y π g) ^ (2 * d) ∂iidLaw ≤
        ((2 * (d : ℝ)) /
          Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2))) ^ (2 * d) := by
    intro π
    let lam : ℝ := (k : ℝ) ^ 2 / (m : ℝ)
    have hLamPos' : 0 < lam := by
      dsimp [lam]
      exact hLamPos
    have hAhle := ext_ahle_2022_corollary_1_db4d645b
      (Fin k → Fin m) (inferInstance : MeasurableSpace (Fin k → Fin m))
      iidLaw (inferInstance : IsProbabilityMeasure iidLaw) (Y π)
      lam hLamPos' (hY_nonneg π) (hY_exp_integrable π)
      (hYint π) (hMGF π) (((2 * d : ℕ) : ℝ)) (by positivity)
    have hLeft :
        (∫ g, (Y π g / lam) ^ (((2 * d : ℕ) : ℝ)) ∂iidLaw) =
          (lam ^ (2 * d))⁻¹ * ∫ g, (Y π g) ^ (2 * d) ∂iidLaw := by
      have hfun : (fun g : Fin k → Fin m =>
          (Y π g / lam) ^ (((2 * d : ℕ) : ℝ))) =
          (fun g : Fin k → Fin m =>
            (lam ^ (2 * d))⁻¹ * (Y π g) ^ (2 * d)) := by
        funext g
        rw [Real.rpow_natCast, div_pow, div_eq_mul_inv]
        ring
      rw [hfun, MeasureTheory.integral_const_mul]
    rw [hLeft] at hAhle
    have h2d : (((2 * d : ℕ) : ℝ)) = 2 * (d : ℝ) := by norm_cast
    let A : ℝ := (((2 * d : ℕ) : ℝ) / lam)
    have hA : A = (((2 * d : ℕ) : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2)) := by
      dsimp [A, lam]
      field_simp [hm_pos.ne', hk_pos.ne']
    have hRhsCalc :
        (lam ^ (2 * d)) * ((A / Real.log (1 + A)) ^ (((2 * d : ℕ) : ℝ))) =
          ((2 * (d : ℝ)) /
            Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2))) ^
            (2 * d) := by
      rw [Real.rpow_natCast, hA, ← mul_pow]
      congr 1
      rw [h2d]
      dsimp [lam]
      field_simp [hm_pos.ne', hk_pos.ne', hlog_pos.ne']
    have hLamPowPos : 0 < lam ^ (2 * d) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hAhle hLamPowPos.le
    have hleftsimpl :
        (lam ^ (2 * d)) * ((lam ^ (2 * d))⁻¹ *
          ∫ g, (Y π g) ^ (2 * d) ∂iidLaw) =
          ∫ g, (Y π g) ^ (2 * d) ∂iidLaw := by
      rw [← mul_assoc, mul_inv_cancel₀ hLamPowPos.ne', one_mul]
    rw [hleftsimpl] at hmul
    simpa [A] using hmul.trans_eq hRhsCalc
  have hWorBound : ∀ π : Equiv.Perm (Fin m),
      ∫ g, (Y π g) ^ (2 * d) ∂worLaw ≤
        ((2 * (d : ℝ)) /
          Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2))) ^ (2 * d) := by
    intro π
    exact (hHoeff π).trans (hIidMoment π)
  have hInjMeasure_single : ∀ e : Inj,
      (PMF.uniformOfFintype Inj).toMeasure {e} =
        (Fintype.card Inj : NNReal)⁻¹ := by
    intro e
    rw [PMF.toMeasure_uniformOfFintype_apply {e} (measurableSet_singleton e)]
    simp
  have hInj_real_single : ∀ e : Inj,
      ((PMF.uniformOfFintype Inj).toMeasure).real {e} =
        (Fintype.card Inj : ℝ)⁻¹ := by
    intro e
    change (((PMF.uniformOfFintype Inj).toMeasure) {e}).toReal = _
    rw [hInjMeasure_single e, ENNReal.coe_toReal]
    norm_cast
  have hInj_int : ∀ f : Inj → ℝ,
      ∫ e, f e ∂((PMF.uniformOfFintype Inj).toMeasure) =
        (1 / (Fintype.card Inj : ℝ)) * ∑ e : Inj, f e := by
    intro f
    rw [MeasureTheory.integral_fintype f MeasureTheory.Integrable.of_finite]
    have hsimp : (∑ e : Inj,
        ((PMF.uniformOfFintype Inj).toMeasure).real {e} • f e) =
        ∑ e : Inj, (Fintype.card Inj : ℝ)⁻¹ * f e := by
      refine Finset.sum_congr rfl ?_
      intro e he
      rw [hInj_real_single e, smul_eq_mul]
    rw [hsimp, ← Finset.mul_sum, one_div]
  have hWorIntegral : ∀ F : (Fin k → Fin m) → ℝ,
      ∫ g, F g ∂worLaw =
        (1 / (Fintype.card Inj : ℝ)) *
          ∑ e : Inj, F (e.1 : Fin k → Fin m) := by
    intro F
    have hmapInt : ∫ g, F g ∂worLaw =
        ∫ e : Inj, F (e.1 : Fin k → Fin m)
          ∂((PMF.uniformOfFintype Inj).toMeasure) := by
      dsimp [worLaw]
      exact MeasureTheory.integral_map
        (μ := (PMF.uniformOfFintype Inj).toMeasure)
        (φ := fun e : Inj => (e.1 : Fin k → Fin m))
        (f := F) (by measurability) (by measurability)
    rw [hmapInt, hInj_int]
  have hInjAvgBound : ∀ π : Equiv.Perm (Fin m),
      (1 / (Fintype.card Inj : ℝ)) *
        ∑ e : Inj, (Y π (e.1 : Fin k → Fin m)) ^ (2 * d) ≤
        ((2 * (d : ℝ)) /
          Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2))) ^ (2 * d) := by
    intro π
    rw [← hWorIntegral (fun g => (Y π g) ^ (2 * d))]
    exact hWorBound π
  have hExtend : ∀ e f : Inj, ∃ ρ : Equiv.Perm (Fin m),
      ∀ j : Fin k, ρ (e.1 j) = f.1 j := by
    intro e f
    let pe : Fin m → Prop := fun x => ∃ j : Fin k, e.1 j = x
    let pf : Fin m → Prop := fun x => ∃ j : Fin k, f.1 j = x
    let ee : Fin k ≃ {x : Fin m // pe x} :=
      { toFun := fun j => ⟨e.1 j, ⟨j, rfl⟩⟩
        invFun := fun x => Classical.choose x.2
        left_inv := by
          intro j
          exact e.2 (Classical.choose_spec
            (⟨j, rfl⟩ : ∃ j' : Fin k, e.1 j' = e.1 j))
        right_inv := by
          intro x
          exact Subtype.ext (Classical.choose_spec x.2) }
    let ff : Fin k ≃ {x : Fin m // pf x} :=
      { toFun := fun j => ⟨f.1 j, ⟨j, rfl⟩⟩
        invFun := fun x => Classical.choose x.2
        left_inv := by
          intro j
          exact f.2 (Classical.choose_spec
            (⟨j, rfl⟩ : ∃ j' : Fin k, f.1 j' = f.1 j))
        right_inv := by
          intro x
          exact Subtype.ext (Classical.choose_spec x.2) }
    let φ : {x : Fin m // pe x} ≃ {x : Fin m // pf x} :=
      ee.symm.trans ff
    let ρ : Equiv.Perm (Fin m) :=
      Equiv.extendSubtype (p := pe) (q := pf) φ
    refine ⟨ρ, ?_⟩
    intro j
    have hmem : pe (e.1 j) := ⟨j, rfl⟩
    rw [Equiv.extendSubtype_apply_of_mem φ (e.1 j) hmem]
    change ((φ ⟨e.1 j, hmem⟩ : {x : Fin m // pf x}) : Fin m) = f.1 j
    have hsub : (⟨e.1 j, hmem⟩ : {x : Fin m // pe x}) = ee j := rfl
    rw [hsub]
    change ((ff (ee.symm (ee j)) : {x : Fin m // pf x}) : Fin m) = f.1 j
    rw [Equiv.symm_apply_apply]
    rfl
  let e0 : Inj := ⟨fun j : Fin k => Fin.castLE hk2 j, hcast_inj⟩
  let gmap : Equiv.Perm (Fin m) → Inj := fun σ =>
    ⟨fun j : Fin k => σ.symm (Fin.castLE hk2 j),
      fun a b h => hcast_inj (σ.symm.injective h)⟩
  let fiber : Inj → Finset (Equiv.Perm (Fin m)) :=
    fun e => Finset.univ.filter (fun σ => gmap σ = e)
  have hFiberNonempty : ∀ e : Inj, (fiber e).Nonempty := by
    intro e
    obtain ⟨ρ, hρ⟩ := hExtend e e0
    refine ⟨ρ, ?_⟩
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Subtype.ext
    funext j
    change ρ.symm (Fin.castLE hk2 j) = e.1 j
    have hρj : ρ (e.1 j) = Fin.castLE hk2 j := hρ j
    rw [← hρj]
    exact Equiv.symm_apply_apply ρ (e.1 j)
  have hFiberEqCard : ∀ e1 e2 : Inj, (fiber e1).card = (fiber e2).card := by
    intro e1 e2
    obtain ⟨ρ, hρ⟩ := hExtend e2 e1
    refine Finset.card_bij
      (s := fiber e1) (t := fiber e2)
      (fun σ hσ => ρ.trans σ) ?_ ?_ ?_
    · intro σ hσ
      have hσ' := Finset.mem_filter.mp hσ
      have hg : gmap σ = e1 := hσ'.2
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      apply Subtype.ext
      funext j
      change (ρ.trans σ).symm (Fin.castLE hk2 j) = e2.1 j
      rw [Equiv.symm_trans_apply]
      change ρ.symm (σ.symm (Fin.castLE hk2 j)) = e2.1 j
      have hσj : σ.symm (Fin.castLE hk2 j) = e1.1 j :=
        congrArg (fun e : Inj => e.1 j) hg
      rw [hσj, ← hρ j]
      exact Equiv.symm_apply_apply ρ (e2.1 j)
    · intro σ1 hσ1 σ2 hσ2 heq
      apply Equiv.ext
      intro y
      have hval := congrArg
        (fun f : Equiv.Perm (Fin m) => f (ρ.symm y)) heq
      simpa [Equiv.trans_apply] using hval
    · intro τ hτ
      have hτ' := Finset.mem_filter.mp hτ
      have hgτ : gmap τ = e2 := hτ'.2
      refine ⟨ρ.symm.trans τ, ?_, ?_⟩
      · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        apply Subtype.ext
        funext j
        change (ρ.symm.trans τ).symm (Fin.castLE hk2 j) = e1.1 j
        rw [Equiv.symm_trans_apply]
        change ρ (τ.symm (Fin.castLE hk2 j)) = e1.1 j
        have hτj : τ.symm (Fin.castLE hk2 j) = e2.1 j :=
          congrArg (fun e : Inj => e.1 j) hgτ
        rw [hτj, hρ j]
      · apply Equiv.ext
        intro x
        change (ρ.trans (ρ.symm.trans τ)) x = τ x
        rw [Equiv.trans_apply, Equiv.trans_apply]
        simp
  have hY_gmap : ∀ (π σ : Equiv.Perm (Fin m)),
      Y π (gmap σ).1 = ((V π ∩ V σ).card : ℝ) := by
    intro π σ
    have hV_image : V σ = Finset.univ.image (gmap σ).1 := by
      ext x
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro hx
        refine ⟨⟨(σ x).val, hx⟩, ?_⟩
        dsimp [gmap]
        exact Equiv.symm_apply_apply σ x
      · rintro ⟨i, rfl⟩
        dsimp [gmap]
        simp
    have hfilter_card :
        (Finset.univ.filter (fun i : Fin k =>
          (gmap σ).1 i ∈ V π)).card = (V π ∩ V σ).card := by
      have himg :
          (Finset.univ.filter (fun i : Fin k =>
            (gmap σ).1 i ∈ V π)).image (gmap σ).1 =
            (V σ).filter (fun x => x ∈ V π) := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hpi := (Finset.mem_filter.mp hi).2
          have hxVσ : (gmap σ).1 i ∈ V σ := by
            rw [hV_image]
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          exact Finset.mem_filter.mpr ⟨hxVσ, hpi⟩
        · intro hx
          have hmemf := Finset.mem_filter.mp hx
          rw [hV_image] at hmemf
          rcases Finset.mem_image.mp hmemf.1 with ⟨i, hi, rfl⟩
          exact Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemf.2⟩, rfl⟩
      have hcardimg := Finset.card_image_of_injective
        (Finset.univ.filter (fun i : Fin k =>
          (gmap σ).1 i ∈ V π)) (gmap σ).2
      rw [← hcardimg, himg]
      have hinter : (V σ).filter (fun x => x ∈ V π) = V π ∩ V σ := by
        ext x
        simp [and_comm]
      rw [hinter]
    have hsum_eq_card :
        Y π (gmap σ).1 =
          ((Finset.univ.filter (fun i : Fin k =>
            (gmap σ).1 i ∈ V π)).card : ℝ) := by
      have hnat : (∑ i : Fin k,
          if (gmap σ).1 i ∈ V π then (1 : ℕ) else 0) =
          (Finset.univ.filter (fun i : Fin k =>
            (gmap σ).1 i ∈ V π)).card := by
        rw [Finset.card_filter]
      have hreal : (∑ i : Fin k,
          (if (gmap σ).1 i ∈ V π then (1 : ℝ) else 0)) =
          ((Finset.univ.filter (fun i : Fin k =>
            (gmap σ).1 i ∈ V π)).card : ℝ) := by
        exact_mod_cast hnat
      simpa [Y, C] using hreal
    rw [hsum_eq_card, hfilter_card]
  have hFiberSum :
      (∑ e : Inj, (fiber e).card) =
        Fintype.card (Equiv.Perm (Fin m)) := by
    have h := Finset.sum_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (g := gmap)
      (f := fun _ : Equiv.Perm (Fin m) => (1 : ℕ))
    simpa [fiber] using h
  have hCardMul :
      Fintype.card (Equiv.Perm (Fin m)) =
        Fintype.card Inj * (fiber e0).card := by
    rw [← hFiberSum]
    calc
      ∑ e : Inj, (fiber e).card
          = ∑ e : Inj, (fiber e0).card := by
              refine Finset.sum_congr rfl ?_
              intro e he
              exact hFiberEqCard e e0
      _ = Fintype.card Inj * (fiber e0).card := by simp
  have hPermSum : ∀ π : Equiv.Perm (Fin m),
      ∑ σ : Equiv.Perm (Fin m), (Y π (gmap σ).1) ^ (2 * d) =
        ((fiber e0).card : ℝ) *
          ∑ e : Inj, (Y π (e.1 : Fin k → Fin m)) ^ (2 * d) := by
    intro π
    have hfib := Finset.sum_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (g := gmap)
      (f := fun σ : Equiv.Perm (Fin m) =>
        (Y π (gmap σ).1) ^ (2 * d))
    rw [← hfib]
    calc
      ∑ e : Inj, ∑ σ ∈ (Finset.univ.filter
          (fun σ : Equiv.Perm (Fin m) => gmap σ = e)),
          (Y π (gmap σ).1) ^ (2 * d)
          = ∑ e : Inj, ∑ σ ∈ fiber e,
              (Y π (e.1 : Fin k → Fin m)) ^ (2 * d) := by
              refine Finset.sum_congr rfl ?_
              intro e he
              simp only [fiber]
              refine Finset.sum_congr rfl ?_
              intro σ hσ
              have hg : gmap σ = e := (Finset.mem_filter.mp hσ).2
              rw [hg]
      _ = ∑ e : Inj, ((fiber e).card : ℝ) *
            (Y π (e.1 : Fin k → Fin m)) ^ (2 * d) := by
              refine Finset.sum_congr rfl ?_
              intro e he
              rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ e : Inj, ((fiber e0).card : ℝ) *
            (Y π (e.1 : Fin k → Fin m)) ^ (2 * d) := by
              refine Finset.sum_congr rfl ?_
              intro e he
              rw [hFiberEqCard e e0]
      _ = ((fiber e0).card : ℝ) *
            ∑ e : Inj, (Y π (e.1 : Fin k → Fin m)) ^ (2 * d) := by
              rw [Finset.mul_sum]
  have hInjCardPosNat : 0 < Fintype.card Inj :=
    Fintype.card_pos_iff.mpr ⟨e0⟩
  have hFiberCardPosNat : 0 < (fiber e0).card :=
    Finset.card_pos.mpr (hFiberNonempty e0)
  have hAvgEq : ∀ π : Equiv.Perm (Fin m),
      (1 / (Fintype.card (Equiv.Perm (Fin m)) : ℝ)) *
          ∑ σ : Equiv.Perm (Fin m), (Y π (gmap σ).1) ^ (2 * d) =
        (1 / (Fintype.card Inj : ℝ)) *
          ∑ e : Inj, (Y π (e.1 : Fin k → Fin m)) ^ (2 * d) := by
    intro π
    rw [hPermSum π]
    have hcardPermR :
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) =
          (Fintype.card Inj : ℝ) * ((fiber e0).card : ℝ) := by
      exact_mod_cast hCardMul
    have hc : ((fiber e0).card : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hFiberCardPosNat)
    have hi : (Fintype.card Inj : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hInjCardPosNat)
    rw [hcardPermR]
    field_simp [hc, hi]
  have hPermAvgBound : ∀ π : Equiv.Perm (Fin m),
      (1 / (Fintype.card (Equiv.Perm (Fin m)) : ℝ)) *
        ∑ σ : Equiv.Perm (Fin m),
          ((V π ∩ V σ).card : ℝ) ^ (2 * d) ≤
        ((2 * (d : ℝ)) /
          Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2))) ^ (2 * d) := by
    intro π
    have hsumeq :
        (∑ σ : Equiv.Perm (Fin m),
          ((V π ∩ V σ).card : ℝ) ^ (2 * d)) =
        ∑ σ : Equiv.Perm (Fin m), (Y π (gmap σ).1) ^ (2 * d) := by
      refine Finset.sum_congr rfl ?_
      intro σ hσ
      rw [hY_gmap π σ]
    rw [hsumeq, hAvgEq π]
    exact hInjAvgBound π
  let Ccard : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  let halfpow : ℝ := (1 / 2 : ℝ) ^ d
  let M : ℝ :=
    ((2 * (d : ℝ)) /
      Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2))) ^ (2 * d)
  have hCpos : 0 < Ccard := by
    dsimp [Ccard]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin m)⟩)
  have hInnerCard : ∀ π : Equiv.Perm (Fin m),
      ∑ σ : Equiv.Perm (Fin m),
        ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d ≤
        Ccard * (halfpow * M) := by
    intro π
    have hsumE_le_half :
        (∑ σ : Equiv.Perm (Fin m),
          ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d) ≤
          halfpow * ∑ σ : Equiv.Perm (Fin m),
            ((V π ∩ V σ).card : ℝ) ^ (2 * d) := by
      calc
        ∑ σ : Equiv.Perm (Fin m),
            ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d
            ≤ ∑ σ : Equiv.Perm (Fin m),
                halfpow * ((V π ∩ V σ).card : ℝ) ^ (2 * d) := by
                refine Finset.sum_le_sum ?_
                intro σ hσ
                simpa [halfpow] using hEdgePowBound π σ
        _ = halfpow * ∑ σ : Equiv.Perm (Fin m),
              ((V π ∩ V σ).card : ℝ) ^ (2 * d) := by
                rw [Finset.mul_sum]
    have hAvg : (1 / Ccard) *
        ∑ σ : Equiv.Perm (Fin m),
          ((V π ∩ V σ).card : ℝ) ^ (2 * d) ≤ M := by
      simpa [Ccard, M] using hPermAvgBound π
    have hHle :
        (∑ σ : Equiv.Perm (Fin m),
          ((V π ∩ V σ).card : ℝ) ^ (2 * d)) ≤ Ccard * M := by
      have hmul := mul_le_mul_of_nonneg_left hAvg hCpos.le
      have hleft : Ccard * ((1 / Ccard) *
          ∑ σ : Equiv.Perm (Fin m),
            ((V π ∩ V σ).card : ℝ) ^ (2 * d)) =
          ∑ σ : Equiv.Perm (Fin m),
            ((V π ∩ V σ).card : ℝ) ^ (2 * d) := by
        rw [← mul_assoc, one_div, mul_inv_cancel₀ hCpos.ne', one_mul]
      rwa [hleft] at hmul
    calc
      ∑ σ : Equiv.Perm (Fin m),
          ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d
          ≤ halfpow * ∑ σ : Equiv.Perm (Fin m),
              ((V π ∩ V σ).card : ℝ) ^ (2 * d) := hsumE_le_half
      _ ≤ halfpow * (Ccard * M) :=
            mul_le_mul_of_nonneg_left hHle (by positivity)
      _ = Ccard * (halfpow * M) := by ring
  have hDoubleLe :
      (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
        ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d) ≤
        Ccard * (Ccard * (halfpow * M)) := by
    calc
      (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
        ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d)
          ≤ ∑ _π : Equiv.Perm (Fin m), Ccard * (halfpow * M) := by
              refine Finset.sum_le_sum ?_
              intro π hπ
              exact hInnerCard π
      _ = Ccard * (Ccard * (halfpow * M)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              simp [Ccard]
  have hCcard_fact : Ccard = (m.factorial : ℝ) := by
    dsimp [Ccard]
    rw [Fintype.card_perm, Fintype.card_fin]
  have hfactposNat : 0 < m.factorial := Nat.factorial_pos m
  have hfactpos : 0 < (m.factorial : ℝ) := by exact_mod_cast hfactposNat
  have hfinalLe :
      (1 : ℝ) / ((m.factorial : ℝ) ^ 2) *
        (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d) ≤
        halfpow * M := by
    have hmul := mul_le_mul_of_nonneg_left hDoubleLe
      (by positivity : 0 ≤ (1 : ℝ) / ((m.factorial : ℝ) ^ 2))
    have hright :
        (1 : ℝ) / ((m.factorial : ℝ) ^ 2) *
          (Ccard * (Ccard * (halfpow * M))) = halfpow * M := by
      rw [hCcard_fact]
      field_simp [hfactpos.ne']
    rwa [hright] at hmul
  have hFinalAlg :
      halfpow * M =
        (2 : ℝ) ^ d *
          ((d : ℝ) /
            Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2))) ^
            (2 * d) := by
    have hhalf : (1 / 2 : ℝ) ^ d = ((2 : ℝ) ^ d)⁻¹ := by
      rw [one_div, inv_pow]
    have h2pow : (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
      rw [show 2 * d = d + d by omega, pow_add]
    dsimp [halfpow, M]
    rw [hhalf, div_pow, mul_pow, h2pow, div_pow]
    have h2ne : ((2 : ℝ) ^ d) ≠ 0 := by positivity
    have hLne :
        (Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2))) ≠ 0 :=
      hlog_pos.ne'
    have hLpne :
        (Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / ((k : ℝ) ^ 2))) ^
          (2 * d) ≠ 0 := pow_ne_zero _ hLne
    field_simp [h2ne, hLpne]
  exact hfinalLe.trans_eq hFinalAlg
  /- @proof-region region.target-node.session.3c998802a268dfb8 end -/

end Statlib.Imported

