import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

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
theorem countable_measurable_policy_l1_approx_67568419 : ∀ (d n : ℕ) (Ω : Set (Vec d))
    (hΩ_compact : IsCompact Ω) (hΩ_zero : (0 : Vec d) ∈ Ω),
    ∃ pis : ℕ → Policy d n Ω,
      (∀ (η : Measure (Fin n → Vec d)), IsFiniteMeasure η →
        ∀ (pol : Policy d n Ω) (ε : ℝ), 0 < ε →
          ∃ i : ℕ,
            ∫ x, eucNorm (((pis i).1 x : Vec d) - (pol.1 x : Vec d)) ∂η < ε) ∧
      (∀ (m : ℕ) (ηs : Fin m → Measure (Fin n → Vec d)),
        (∀ r : Fin m, IsFiniteMeasure (ηs r)) →
        ∀ (pol : Policy d n Ω) (ε : ℝ), 0 < ε →
          ∃ i : ℕ, ∀ r : Fin m,
            ∫ x, eucNorm (((pis i).1 x : Vec d) - (pol.1 x : Vec d)) ∂(ηs r) < ε) := by
  /- @proof-region region.target-node.session.7507e2e42286ce63 begin -/
  intro d n Ω hΩ_compact hΩ_zero
  classical
  let X := Fin n → Vec d
  have hX_nonempty : Nonempty X := ⟨fun _ => 0⟩
  haveI : MeasurableSpace.CountablyGenerated X := BorelSpace.countablyGenerated
  let Aset : Set (Set X) :=
    MeasureTheory.generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)
  have hAset_countable : Aset.Countable :=
    MeasureTheory.countable_generateSetAlgebra
      (MeasurableSpace.countable_countableGeneratingSet (α := X))
  have hAset_algebra : MeasureTheory.IsSetAlgebra Aset :=
    MeasureTheory.isSetAlgebra_generateSetAlgebra
  have hAset_generate : (inferInstance : MeasurableSpace X) =
      MeasurableSpace.generateFrom Aset := by
    rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := X)]
    rw [MeasureTheory.generateFrom_generateSetAlgebra_eq]
  have hAset_measurable : ∀ s ∈ Aset, MeasurableSet s := by
    intro s hs
    have hs' : @MeasurableSet X (MeasurableSpace.generateFrom Aset) s :=
      MeasurableSpace.measurableSet_generateFrom hs
    rwa [← hAset_generate] at hs'
  have hΩ_sep : TopologicalSpace.IsSeparable Ω := hΩ_compact.isSeparable
  haveI : TopologicalSpace.SeparableSpace Ω :=
    TopologicalSpace.IsSeparable.separableSpace hΩ_sep
  obtain ⟨s, hs_count, hs_dense⟩ :=
    TopologicalSpace.SeparableSpace.exists_countable_dense (α := Ω)
  have hs_ne : s.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hsempty
    have hw : (⟨0, hΩ_zero⟩ : Ω) ∈ closure s := hs_dense ⟨0, hΩ_zero⟩
    simpa [hsempty] using hw
  obtain ⟨e, he_surj⟩ :=
    (Set.countable_iff_exists_surjective hs_ne).mp hs_count
  let z : ℕ → Ω := fun i => (e i : Ω)
  have hz_range : Set.range z = s := by
    ext u
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).2
    · intro hu
      obtain ⟨i, hi⟩ := he_surj ⟨u, hu⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have hz_dense : DenseRange z := by
    simpa [DenseRange, hz_range] using hs_dense
  let A := {s : Set X // s ∈ Aset}
  let Y := Sigma fun k : ℕ => (Fin k → ℕ) × (Fin k → A)
  haveI : Countable A := hAset_countable
  haveI : Countable Y := inferInstance
  let piece : (p : Y) → Fin p.1 → Set X := fun p j => (p.2.2 j).1
  let B : (p : Y) → Fin p.1 → Set X := fun p j =>
    piece p j \ ⋃ l : {l : Fin p.1 // l < j}, piece p l.1
  let candVec : Y → X → Vec d := fun p x =>
    ∑ j : Fin p.1,
      if x ∈ B p j then (z (p.2.1 j) : Vec d) else (0 : Vec d)
  have hpiece_meas : ∀ (p : Y) (j : Fin p.1), MeasurableSet (piece p j) := by
    intro p j
    exact hAset_measurable _ (p.2.2 j).2
  have hB_meas : ∀ (p : Y) (j : Fin p.1), MeasurableSet (B p j) := by
    intro p j
    dsimp [B]
    refine MeasurableSet.diff (hpiece_meas p j) ?_
    exact MeasurableSet.iUnion (fun l : {l : Fin p.1 // l < j} =>
      hpiece_meas p l.1)
  have hcand_mem : ∀ (p : Y) (x : X), candVec p x ∈ Ω := by
    intro p x
    by_cases hx : ∃ j : Fin p.1, x ∈ B p j
    · obtain ⟨j, hj⟩ := hx
      have hjB : x ∈ piece p j ∧
          ∀ l : Fin p.1, l < j → x ∉ piece p l := by
        simpa [B, piece, Y] using hj
      have hnot : ∀ l : Fin p.1, l ≠ j → x ∉ B p l := by
        intro l hne hxl
        have hlB : x ∈ piece p l ∧
            ∀ m : Fin p.1, m < l → x ∉ piece p m := by
          simpa [B, piece, Y] using hxl
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hjB.2 l hlt hlB.1
        · exact hlB.2 j hgt hjB.1
      have hsum : candVec p x = (z (p.2.1 j) : Vec d) := by
        dsimp [candVec]
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro l _ hne
          simp [hnot l hne]
        · intro hjnot
          exact (hjnot (Finset.mem_univ j)).elim
      rw [hsum]
      exact (z (p.2.1 j)).2
    · have hzero : ∀ j : Fin p.1, x ∉ B p j := by
        intro j hj
        exact hx ⟨j, hj⟩
      have hsum : candVec p x = (0 : Vec d) := by
        dsimp [candVec]
        refine Finset.sum_eq_zero ?_
        intro j _
        simp [hzero j]
      rw [hsum]
      exact hΩ_zero
  have hcand_meas_vec : ∀ p : Y, Measurable (candVec p) := by
    intro p
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin p.1)),
        Measurable (fun x : X =>
          if x ∈ B p j then (z (p.2.1 j) : Vec d) else (0 : Vec d)) := by
      intro j _
      exact Measurable.ite (hB_meas p j) measurable_const measurable_const
    have hsum := Finset.measurable_sum (s := (Finset.univ : Finset (Fin p.1))) hterm
    simpa [candVec] using hsum
  let cand : Y → Policy d n Ω := fun p =>
    ⟨fun x => ⟨candVec p x, hcand_mem p x⟩,
      (hcand_meas_vec p).subtype_mk (h := fun x => hcand_mem p x)⟩
  have hY_nonempty : Nonempty Y :=
    ⟨⟨0, ((fun i : Fin 0 => Fin.elim0 i),
        (fun i : Fin 0 => Fin.elim0 i))⟩⟩
  have huniv_ne : (Set.univ : Set Y).Nonempty :=
    ⟨Classical.choice hY_nonempty, Set.mem_univ _⟩
  obtain ⟨enumSub, henumSub⟩ :=
    (Set.countable_iff_exists_surjective huniv_ne).mp
      Set.countable_univ
  let enum : ℕ → Y := fun i => (enumSub i : Y)
  have henum : Function.Surjective enum := by
    intro y
    obtain ⟨i, hi⟩ := henumSub ⟨y, Set.mem_univ y⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  let pis : ℕ → Policy d n Ω := fun i => cand (enum i)
  have heuc_nonneg : ∀ x : Vec d, 0 ≤ eucNorm x := fun x => Real.sqrt_nonneg _
  have heuc_zero : eucNorm (0 : Vec d) = 0 := by
    simp [eucNorm, eucDot]
  have heuc_cont : Continuous (eucNorm : Vec d → ℝ) := by
    unfold eucNorm eucDot
    exact Continuous.sqrt (by continuity)
  let F : Vec d × Vec d → ℝ := fun p => eucNorm (p.1 - p.2)
  have hF_cont : Continuous F :=
    heuc_cont.comp (continuous_fst.sub continuous_snd)
  have hΩΩ_compact : IsCompact (Ω ×ˢ Ω) := hΩ_compact.prod hΩ_compact
  have hF_image_compact : IsCompact (F '' (Ω ×ˢ Ω)) :=
    hΩΩ_compact.image hF_cont
  have hbdd : BddAbove (F '' (Ω ×ˢ Ω)) := hF_image_compact.bddAbove
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ u ∈ Ω, ∀ v ∈ Ω, eucNorm (u - v) ≤ M := by
    intro u hu v hv
    have hmem : F (u, v) ∈ F '' (Ω ×ˢ Ω) := by
      refine ⟨(u, v), ?_, rfl⟩
      exact ⟨hu, hv⟩
    exact le_trans (hM₀ hmem) (le_max_left _ _)
  have hcandVec_eq_of_memB : ∀ (p : Y) (j : Fin p.1) (x : X),
      x ∈ B p j → candVec p x = (z (p.2.1 j) : Vec d) := by
    intro p j x hj
    have hjB : x ∈ piece p j ∧
        ∀ l : Fin p.1, l < j → x ∉ piece p l := by
      simpa [B, piece, Y] using hj
    have hnot : ∀ l : Fin p.1, l ≠ j → x ∉ B p l := by
      intro l hne hxl
      have hlB : x ∈ piece p l ∧
          ∀ m : Fin p.1, m < l → x ∉ piece p m := by
        simpa [B, piece, Y] using hxl
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hjB.2 l hlt hlB.1
      · exact hlB.2 j hgt hjB.1
    dsimp [candVec]
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro l _ hne
      simp [hnot l hne]
    · intro hjnot
      exact (hjnot (Finset.mem_univ j)).elim
  have hfinite_cover : ∀ {δ : ℝ}, 0 < δ →
      ∃ (k : ℕ) (c : Fin k → ℕ),
        ∀ u : Ω, ∃ j : Fin k,
          eucNorm ((z (c j) : Vec d) - (u : Vec d)) < δ := by
    intro δ hδ
    let U : ℕ → Set (Vec d) := fun i =>
      {v : Vec d | eucNorm ((z i : Vec d) - v) < δ}
    have hUopen : ∀ i, IsOpen (U i) := by
      intro i
      exact isOpen_lt (heuc_cont.comp (continuous_const.sub continuous_id))
        continuous_const
    have hsubcover : Ω ⊆ ⋃ i, U i := by
      intro u hu
      let uΩ : Ω := ⟨u, hu⟩
      let V : Set Ω := {v : Ω | eucNorm ((v : Vec d) - u) < δ}
      have hVopen : IsOpen V := by
        exact isOpen_lt
          (heuc_cont.comp (continuous_subtype_val.sub continuous_const))
          continuous_const
      have huV : uΩ ∈ V := by
        simp [V, uΩ, heuc_zero, hδ]
      have hmem := hz_dense uΩ
      rw [mem_closure_iff] at hmem
      obtain ⟨v, hvV, i, rfl⟩ := hmem V hVopen huV
      exact Set.mem_iUnion.mpr ⟨i, hvV⟩
    obtain ⟨t, ht⟩ := hΩ_compact.elim_finite_subcover U hUopen hsubcover
    refine ⟨t.card, fun j => ((t.equivFin.symm j : t) : ℕ), ?_⟩
    intro u
    have hu : (u : Vec d) ∈ ⋃ i ∈ t, U i := ht u.2
    simp only [Set.mem_iUnion] at hu
    obtain ⟨i, hit, hiU⟩ := hu
    let si : t := ⟨i, hit⟩
    refine ⟨t.equivFin si, ?_⟩
    change eucNorm ((z ((t.equivFin.symm (t.equivFin si) : t) : ℕ) : Vec d) -
      (u : Vec d)) < δ
    simpa [si] using hiU
  have hdense :
      ∀ (η : Measure X), IsFiniteMeasure η →
        ∀ (pol : Policy d n Ω) (ε : ℝ), 0 < ε →
          ∃ i : ℕ,
            ∫ x, eucNorm (((pis i).1 x : Vec d) - (pol.1 x : Vec d)) ∂η < ε := by
    intro η hη pol ε hε
    haveI : IsFiniteMeasure η := hη
    let H : ℝ := η.real Set.univ
    have hH_nonneg : 0 ≤ H := MeasureTheory.measureReal_nonneg
    let δ : ℝ := min (1 / 2) (ε / (2 * (H + 1)))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      refine lt_min (by norm_num) ?_
      exact div_pos hε (by linarith)
    have hδH : δ * H < ε / 2 := by
      have hδle : δ ≤ ε / (2 * (H + 1)) := min_le_right _ _
      have hH1 : 0 < H + 1 := by linarith
      have hmul : δ * H ≤ (ε / (2 * (H + 1))) * H :=
        mul_le_mul_of_nonneg_right hδle hH_nonneg
      have hlt : (ε / (2 * (H + 1))) * H < ε / 2 := by
        have hratio : H / (H + 1) < 1 := by
          rw [div_lt_one hH1]
          linarith
        have heq : (ε / (2 * (H + 1))) * H = (ε / 2) * (H / (H + 1)) := by
          field_simp [hH1.ne']
        rw [heq]
        have hhalf_pos : 0 < ε / 2 := by linarith
        nlinarith
      exact lt_of_le_of_lt hmul hlt
    obtain ⟨k, coverIdx, hcover⟩ := hfinite_cover hδ_pos
    have hk_pos : 0 < k := by
      obtain ⟨j, _⟩ := hcover ⟨0, hΩ_zero⟩
      exact Nat.pos_of_ne_zero (fun hk => by
        have := j.2
        omega)
    let gVec : X → Vec d := fun x => (pol.1 x : Vec d)
    have hgVec_meas : Measurable gVec := measurable_subtype_coe.comp pol.2
    let Fset : Fin k → Set X := fun j =>
      {x : X | eucNorm ((z (coverIdx j) : Vec d) - gVec x) < δ}
    have hF_meas : ∀ j : Fin k, MeasurableSet (Fset j) := by
      intro j
      have hfm : Measurable (fun x : X =>
          eucNorm ((z (coverIdx j) : Vec d) - gVec x)) :=
        heuc_cont.measurable.comp (measurable_const.sub hgVec_meas)
      exact hfm measurableSet_Iio
    let Eset : Fin k → Set X := fun j =>
      Fset j \ ⋃ l : {l : Fin k // l < j}, Fset l.1
    have hE_meas : ∀ j : Fin k, MeasurableSet (Eset j) := by
      intro j
      dsimp [Eset]
      refine MeasurableSet.diff (hF_meas j) ?_
      exact MeasurableSet.iUnion (fun l : {l : Fin k // l < j} =>
        hF_meas l.1)
    have hE_exists : ∀ x : X, ∃ j : Fin k, x ∈ Eset j := by
      intro x
      have hxcover : ∃ j : Fin k, x ∈ Fset j := by
        obtain ⟨j, hj⟩ := hcover (pol.1 x)
        exact ⟨j, hj⟩
      obtain ⟨j, hj⟩ := hxcover
      let P : ℕ → Prop := fun n => ∃ hn : n < k, x ∈ Fset ⟨n, hn⟩
      have hP : ∃ n : ℕ, P n := ⟨j.1, j.2, hj⟩
      let n0 := Nat.find hP
      have hn0 : P n0 := Nat.find_spec hP
      rcases hn0 with ⟨hn0lt, hn0F⟩
      let j0 : Fin k := ⟨n0, hn0lt⟩
      refine ⟨j0, ?_⟩
      refine ⟨hn0F, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro l hlF
      exact (Nat.find_min hP l.2) ⟨l.1.2, hlF⟩
    let β : ℝ := ε / (4 * (M + 1) * (k + 1))
    have hM1_pos : 0 < M + 1 := by linarith
    have hβ_pos : 0 < β := by
      dsimp [β]
      positivity
    have hηDense : η.MeasureDense Aset :=
      MeasureTheory.Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite
        η hAset_algebra hAset_generate
    have hpiece_choose : ∀ j : Fin k,
        ∃ t : A, η (symmDiff (Eset j) t.1) < ENNReal.ofReal β := by
      intro j
      have hEnonTop : η (Eset j) ≠ ⊤ := MeasureTheory.measure_ne_top η _
      obtain ⟨t, htA, _, htdiff⟩ :=
        hηDense.fin_meas_approx (hE_meas j) hEnonTop β hβ_pos
      exact ⟨⟨t, htA⟩, htdiff⟩
    let Apiece : Fin k → A := fun j => Classical.choose (hpiece_choose j)
    have hApiece_diff : ∀ j : Fin k,
        η (symmDiff (Eset j) (Apiece j).1) < ENNReal.ofReal β :=
      fun j => Classical.choose_spec (hpiece_choose j)
    let p : Y := ⟨k, (coverIdx, Apiece)⟩
    let Bad : Set X := ⋃ j : Fin k, symmDiff (Eset j) (Apiece j).1
    have hBad_meas : MeasurableSet Bad := by
      dsimp [Bad]
      exact MeasurableSet.iUnion (fun j : Fin k =>
        (hE_meas j).symmDiff (hAset_measurable _ (Apiece j).2))
    have hBad_real_le_sum : η.real Bad ≤
        ∑ j : Fin k, η.real (symmDiff (Eset j) (Apiece j).1) := by
      have hBad_eq : Bad = ⋃ j ∈ (Finset.univ : Finset (Fin k)),
          symmDiff (Eset j) (Apiece j).1 := by
        ext x
        simp [Bad]
      rw [hBad_eq]
      exact MeasureTheory.measureReal_biUnion_finset_le Finset.univ _
    have hApiece_diff_real : ∀ j : Fin k,
        η.real (symmDiff (Eset j) (Apiece j).1) < β := by
      intro j
      have hfin : η (symmDiff (Eset j) (Apiece j).1) ≠ ⊤ :=
        MeasureTheory.measure_ne_top η _
      have hof : (ENNReal.ofReal β) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hto := (ENNReal.toReal_lt_toReal hfin hof).mpr (hApiece_diff j)
      simpa [MeasureTheory.Measure.real,
        ENNReal.toReal_ofReal (le_of_lt hβ_pos)] using hto
    have hBad_real : η.real Bad ≤ (k : ℝ) * β := by
      refine le_trans hBad_real_le_sum ?_
      calc
        ∑ j : Fin k, η.real (symmDiff (Eset j) (Apiece j).1)
            ≤ ∑ _j : Fin k, β := by
              refine Finset.sum_le_sum ?_
              intro j _
              exact le_of_lt (hApiece_diff_real j)
        _ = (k : ℝ) * β := by simp
    have hkβ_lt : (k : ℝ) * β < ε / (4 * (M + 1)) := by
      have hk1 : 0 < (k : ℝ) + 1 := by positivity
      have hratio : (k : ℝ) / ((k : ℝ) + 1) < 1 := by
        rw [div_lt_one hk1]
        linarith
      have hcpos : 0 < ε / (4 * (M + 1)) := by positivity
      have heqβ : (k : ℝ) * β =
          (ε / (4 * (M + 1))) * ((k : ℝ) / ((k : ℝ) + 1)) := by
        dsimp [β]
        field_simp [hk1.ne', hM1_pos.ne']
      rw [heqβ]
      have hlt := mul_lt_mul_of_pos_left hratio hcpos
      simpa using hlt
    have hMterm_lt : M * (ε / (4 * (M + 1))) < ε / 2 := by
      have hratio : M / (M + 1) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      have heqM : M * (ε / (4 * (M + 1))) =
          (ε / 4) * (M / (M + 1)) := by
        field_simp [hM1_pos.ne']
      rw [heqM]
      have h4pos : 0 < ε / 4 := by linarith
      have hlt := mul_lt_mul_of_pos_left hratio h4pos
      nlinarith
    have hBadM_lt : η.real Bad * M < ε / 2 := by
      calc
        η.real Bad * M ≤ ((k : ℝ) * β) * M :=
          mul_le_mul_of_nonneg_right hBad_real hM_nonneg
        _ = M * ((k : ℝ) * β) := by ring
        _ ≤ M * (ε / (4 * (M + 1))) :=
          mul_le_mul_of_nonneg_left (le_of_lt hkβ_lt) hM_nonneg
        _ < ε / 2 := hMterm_lt
    let diffFun : X → ℝ := fun x =>
      eucNorm (((cand p).1 x : Vec d) - gVec x)
    have hdiff_bound : ∀ x : X,
        diffFun x ≤ δ + Bad.indicator (fun _ : X => M) x := by
      intro x
      by_cases hxBad : x ∈ Bad
      · have hind : Bad.indicator (fun _ : X => M) x = M := by
          simp [hxBad]
        rw [hind]
        have hdiffM : diffFun x ≤ M :=
          hM_bound ((cand p).1 x : Vec d) ((cand p).1 x).2
            (gVec x) (pol.1 x).2
        linarith
      · have hxNot : ∀ j : Fin k,
            x ∉ symmDiff (Eset j) (Apiece j).1 := by
          intro j hj
          exact hxBad (Set.mem_iUnion.mpr ⟨j, hj⟩)
        obtain ⟨j, hjE⟩ := hE_exists x
        have hjEp : x ∈ Fset j ∧
            ∀ m : {m : Fin k // m < j}, x ∉ Fset m.1 := by
          simpa [Eset] using hjE
        have hxAj : x ∈ (Apiece j).1 := by
          by_contra hxnot
          exact hxNot j (by simp [symmDiff, hjE, hxnot])
        have hxNotAl : ∀ l : Fin k, l < j → x ∉ (Apiece l).1 := by
          intro l hlj hxAl
          have hlx : x ∉ Fset l := by
            simpa using hjEp.2 ⟨l, hlj⟩
          have hxEnot : x ∉ Eset l := fun hxl => hlx hxl.1
          exact hxNot l (by simp [symmDiff, hxEnot, hxAl])
        have hBj : x ∈ B p j := by
          change x ∈ (Apiece j).1 \
            ⋃ l : {l : Fin k // l < j}, (Apiece l.1).1
          refine ⟨hxAj, ?_⟩
          simp only [Set.mem_iUnion, not_exists]
          intro l hxl
          exact hxNotAl l.1 l.2 hxl
        have hcandEq := hcandVec_eq_of_memB p j x hBj
        have hval : ((cand p).1 x : Vec d) = (z (coverIdx j) : Vec d) := by
          simpa [cand] using hcandEq
        have hdiff_lt : diffFun x < δ := by
          dsimp [diffFun]
          rw [hval]
          exact hjEp.1
        have hind : Bad.indicator (fun _ : X => M) x = 0 := by
          simp [hxBad]
        rw [hind]
        simpa using le_of_lt hdiff_lt
    have hdiff_meas : Measurable diffFun := by
      dsimp [diffFun]
      have hcand_meas_subtype : Measurable
          (fun x : X => ((cand p).1 x : Vec d)) :=
        measurable_subtype_coe.comp (cand p).2
      exact heuc_cont.measurable.comp (hcand_meas_subtype.sub hgVec_meas)
    have hdiff_integrable : Integrable diffFun η := by
      refine MeasureTheory.Integrable.of_bound
        hdiff_meas.aestronglyMeasurable M ?_
      filter_upwards with x
      simpa [diffFun, Real.norm_eq_abs,
        abs_of_nonneg (heuc_nonneg
          (((cand p).1 x : Vec d) - gVec x))] using
        hM_bound ((cand p).1 x : Vec d) ((cand p).1 x).2
          (gVec x) (pol.1 x).2
    let phi : X → ℝ := fun x =>
      δ + Bad.indicator (fun _ : X => M) x
    have hconst_integrable : Integrable (fun _ : X => δ) η :=
      MeasureTheory.integrable_const δ
    have hind_integrable : Integrable
        (Bad.indicator (fun _ : X => M)) η :=
      (MeasureTheory.integrable_const M).indicator hBad_meas
    have hphi_integrable : Integrable phi η := by
      dsimp [phi]
      exact hconst_integrable.add hind_integrable
    have hphi_integral : ∫ x, phi x ∂η =
        δ * H + η.real Bad * M := by
      dsimp [phi]
      rw [MeasureTheory.integral_add hconst_integrable hind_integrable]
      rw [MeasureTheory.integral_const]
      rw [MeasureTheory.integral_indicator_const (μ := η) (e := M) hBad_meas]
      simp [H]
      ring
    have hint_le_phi : ∫ x, diffFun x ∂η ≤ ∫ x, phi x ∂η :=
      MeasureTheory.integral_mono_ae hdiff_integrable hphi_integrable
        (Filter.Eventually.of_forall hdiff_bound)
    have hint_lt : ∫ x, diffFun x ∂η < ε := by
      calc
        ∫ x, diffFun x ∂η ≤ ∫ x, phi x ∂η := hint_le_phi
        _ = δ * H + η.real Bad * M := hphi_integral
        _ < ε / 2 + ε / 2 := add_lt_add hδH hBadM_lt
        _ = ε := by ring
    obtain ⟨i, hi⟩ := henum p
    refine ⟨i, ?_⟩
    have hpi : pis i = cand p := by
      dsimp [pis]
      rw [hi]
    simpa [diffFun, gVec, hpi] using hint_lt
  refine ⟨pis, hdense, ?_⟩
  intro m ηs hηs pol ε hε
  let ηsum : Measure X := ∑ r : Fin m, ηs r
  have hηsum_fin : IsFiniteMeasure ηsum := by
    dsimp [ηsum]
    infer_instance
  obtain ⟨i, hi⟩ := hdense ηsum hηsum_fin pol ε hε
  let f : X → ℝ := fun x =>
    eucNorm (((pis i).1 x : Vec d) - (pol.1 x : Vec d))
  have hf_meas : Measurable f := by
    dsimp [f]
    have hpi_meas_subtype : Measurable
        (fun x : X => ((pis i).1 x : Vec d)) :=
      measurable_subtype_coe.comp (pis i).2
    have hpol_meas_subtype : Measurable
        (fun x : X => ((pol.1 x : Vec d))) :=
      measurable_subtype_coe.comp pol.2
    exact heuc_cont.measurable.comp (hpi_meas_subtype.sub hpol_meas_subtype)
  have hf_integrable : ∀ r : Fin m, Integrable f (ηs r) := by
    intro r
    haveI : IsFiniteMeasure (ηs r) := hηs r
    refine MeasureTheory.Integrable.of_bound
      hf_meas.aestronglyMeasurable M ?_
    filter_upwards with x
    simpa [f, Real.norm_eq_abs,
      abs_of_nonneg (heuc_nonneg
        (((pis i).1 x : Vec d) - (pol.1 x : Vec d)))] using
      hM_bound ((pis i).1 x : Vec d) ((pis i).1 x).2
        (pol.1 x : Vec d) (pol.1 x).2
  have hint_eq : ∫ x, f x ∂ηsum =
      ∑ r : Fin m, ∫ x, f x ∂(ηs r) := by
    have h := MeasureTheory.integral_finset_sum_measure
      (s := (Finset.univ : Finset (Fin m))) (μ := ηs) (f := f)
      (by intro r _; exact hf_integrable r)
    simpa [ηsum] using h
  have hi_f : ∫ x, f x ∂ηsum < ε := by
    simpa [f] using hi
  have hsum_lt : ∑ r : Fin m, ∫ x, f x ∂(ηs r) < ε := by
    rwa [← hint_eq]
  refine ⟨i, ?_⟩
  intro r
  have hnonneg : ∀ s : Fin m, 0 ≤ ∫ x, f x ∂(ηs s) := by
    intro s
    exact MeasureTheory.integral_nonneg
      (fun x => heuc_nonneg
        (((pis i).1 x : Vec d) - (pol.1 x : Vec d)))
  have hsingle : ∫ x, f x ∂(ηs r) ≤
      ∑ s : Fin m, ∫ x, f x ∂(ηs s) :=
    Finset.single_le_sum (fun s _ => hnonneg s) (Finset.mem_univ r)
  exact lt_of_le_of_lt hsingle hsum_lt
  /- @proof-region region.target-node.session.7507e2e42286ce63 end -/

end Statlib.Imported

