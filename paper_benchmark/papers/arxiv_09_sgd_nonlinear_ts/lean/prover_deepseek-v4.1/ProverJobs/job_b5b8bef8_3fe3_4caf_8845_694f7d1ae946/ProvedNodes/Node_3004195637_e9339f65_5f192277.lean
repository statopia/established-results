import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_2680833096_5a3fd45f_df7370e4

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem existence_stationary_law_and_weak_convergence_e9339f65 : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
    (dataDist : Measure 𝒳) [IsProbabilityMeasure dataDist]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (X : ℕ → Ω → 𝒳)
    (hX_indep : iIndepFun X μΩ)
    (hX_meas : ∀ k, AEMeasurable (X k) μΩ)
    (hX_law : ∀ k, Measure.map (X k) μΩ = dataDist)
    (G : Vec d → 𝒳 → Vec d)
    (hG_meas : Measurable (fun q : Vec d × 𝒳 => G q.1 q.2))
    (θs : Vec d)
    (p : ℝ) (hp : 1 < p)
    (hp_moment : eLpNorm (fun x => G θs x) (ENNReal.ofReal p) dataDist < ⊤)
    (γ : ℝ) (hγ : 0 < γ)
    (r : ℝ) (hr_nonneg : 0 ≤ r) (hr_lt : r < 1)
    (hcontract : ∀ θ θ' : Vec d,
      eLpNorm (fun x => sgdUpdate G γ x θ - sgdUpdate G γ x θ')
          (ENNReal.ofReal p) dataDist
        ≤ ENNReal.ofReal (r * ‖θ - θ'‖)),
    ∃ π : Measure (Vec d),
      IsStationary dataDist G γ π ∧
      pMoment π p < ⊤ ∧
      (∀ θ0 : Vec d,
        WeakConvergesToMeasure μΩ (fun k => sgdIter G γ X θ0 k) π) := by
  /- @proof-region region.target-node.session.2cca298f1e65757e begin -/
  intro d hd 𝒳 _ Ω _ dataDist _ μΩ _ X hX_indep hX_meas hX_law
    G hG_meas θs p hp hp_moment γ hγ r hr_nonneg hr_lt hcontract
  classical
  let F : 𝒳 → Vec d → Vec d := fun x θ => sgdUpdate G γ x θ
  have hF_meas : Measurable (fun q : Vec d × 𝒳 => F q.2 q.1) := by
    dsimp [F, sgdUpdate]
    exact measurable_fst.sub (measurable_const.smul hG_meas)
  let comp : List 𝒳 → Vec d → Vec d :=
    fun xs => xs.foldr (fun x (g : Vec d → Vec d) => F x ∘ g) id
  have comp_nil : ∀ θ : Vec d, comp [] θ = θ := by
    intro θ; rfl
  have comp_append : ∀ (xs : List 𝒳) (x : 𝒳) (θ : Vec d),
      comp (xs ++ [x]) θ = comp xs (F x θ) := by
    intro xs
    induction xs with
    | nil => intro x θ; rfl
    | cons a xs ih =>
        intro x θ
        change F a (comp (xs ++ [x]) θ) = F a (comp xs (F x θ))
        exact congrArg (F a) (ih x θ)
  let C : (n : ℕ) → (Fin n → 𝒳) → Vec d → Vec d :=
    fun n z => comp (List.ofFn z)
  have C_succ_last : ∀ (n : ℕ) (z : Fin (n + 1) → 𝒳) (θ : Vec d),
      C (n + 1) z θ = C n (fun i => z i.castSucc) (F (z (Fin.last n)) θ) := by
    intro n z θ
    dsimp [C]
    rw [List.ofFn_succ_last, comp_append]
  let T : (n : ℕ) → Ω → Fin n → 𝒳 := fun n ω i => X i.val ω
  let Bfun : (n : ℕ) → (Ω → Vec d) → Ω → Vec d :=
    fun n U ω => C n (T n ω) (U ω)
  let B : ℕ → Vec d → Ω → Vec d := fun n θ => Bfun n (fun _ => θ)
  have Bfun_zero : ∀ (U : Ω → Vec d) (ω : Ω), Bfun 0 U ω = U ω := by
    intro U ω
    dsimp [Bfun, C]
    exact comp_nil (U ω)
  have Bfun_succ : ∀ (n : ℕ) (U : Ω → Vec d) (ω : Ω),
      Bfun (n + 1) U ω = Bfun n (fun ω => F (X n ω) (U ω)) ω := by
    intro n U ω
    dsimp [Bfun, T]
    rw [C_succ_last]
    simp
  let pE : ENNReal := ENNReal.ofReal p
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hpE_pos : pE ≠ 0 := by
    change ENNReal.ofReal p ≠ 0
    exact (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpE_ne_top : pE ≠ ⊤ := by
    change ENNReal.ofReal p ≠ ⊤
    exact ENNReal.ofReal_ne_top
  have hpE_one_le : 1 ≤ pE := by
    change (1 : ENNReal) ≤ ENNReal.ofReal p
    simpa using (ENNReal.ofReal_le_ofReal hp.le : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal p)
  have hpE_toReal : pE.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hF_single : ∀ x : 𝒳, Measurable (F x) := by
    intro x
    have hGx : Measurable (fun θ : Vec d => G θ x) := by
      fun_prop
    dsimp [F, sgdUpdate]
    exact measurable_id.sub (measurable_const.smul hGx)
  have hF_anchor_norm : ∀ x : 𝒳, ‖F x θs - θs‖ = γ * ‖G θs x‖ := by
    intro x
    dsimp [F, sgdUpdate]
    rw [show θs - γ • G θs x - θs = -(γ • G θs x) by abel]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hγ.le]
  have hF_anchor_eLpNorm :
      eLpNorm (fun x => F x θs - θs) pE dataDist
        = ENNReal.ofReal γ * eLpNorm (fun x => G θs x) pE dataDist := by
    have hfun : (fun x : 𝒳 => F x θs - θs) = fun x => (-γ) • G θs x := by
      funext x
      dsimp [F, sgdUpdate]
      rw [show θs - γ • G θs x - θs = -(γ • G θs x) by abel, neg_smul]
    rw [hfun]
    change eLpNorm ((-γ) • (fun x => G θs x)) pE dataDist
      = ENNReal.ofReal γ * eLpNorm (fun x => G θs x) pE dataDist
    rw [MeasureTheory.eLpNorm_const_smul]
    congr 1
    rw [Real.enorm_eq_ofReal_abs, abs_neg, abs_of_pos hγ]
  have hc_anchor_lt_top : eLpNorm (fun x => F x θs - θs) pE dataDist < ⊤ := by
    rw [hF_anchor_eLpNorm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp_moment
  have one_step_prod :
      ∀ (n : ℕ) (ν : Measure (Fin n → 𝒳)) [SFinite ν] (U V : (Fin n → 𝒳) → Vec d),
        AEMeasurable U ν → AEMeasurable V ν →
        eLpNorm (fun q : 𝒳 × (Fin n → 𝒳) => F q.1 (U q.2) - F q.1 (V q.2))
            pE (dataDist.prod ν)
          ≤ ENNReal.ofReal r * eLpNorm (fun s => U s - V s) pE ν := by
    intro n ν _ U V hU hV
    rw [eLpNorm_eq_lintegral_rpow_enorm hpE_pos hpE_ne_top]
    rw [eLpNorm_eq_lintegral_rpow_enorm hpE_pos hpE_ne_top]
    rw [hpE_toReal]
    have hmap_snd : Measure.map Prod.snd (dataDist.prod ν) = ν := by
      rw [MeasureTheory.Measure.map_snd_prod]
      simp
    have hUsnd : AEMeasurable (fun q : 𝒳 × (Fin n → 𝒳) => U q.2) (dataDist.prod ν) := by
      have hU' : AEMeasurable U (Measure.map Prod.snd (dataDist.prod ν)) := by
        rwa [hmap_snd]
      exact hU'.comp_measurable measurable_snd
    have hVsnd : AEMeasurable (fun q : 𝒳 × (Fin n → 𝒳) => V q.2) (dataDist.prod ν) := by
      have hV' : AEMeasurable V (Measure.map Prod.snd (dataDist.prod ν)) := by
        rwa [hmap_snd]
      exact hV'.comp_measurable measurable_snd
    have hpairU : AEMeasurable (fun q : 𝒳 × (Fin n → 𝒳) => (U q.2, q.1)) (dataDist.prod ν) :=
      hUsnd.prodMk measurable_fst.aemeasurable
    have hpairV : AEMeasurable (fun q : 𝒳 × (Fin n → 𝒳) => (V q.2, q.1)) (dataDist.prod ν) :=
      hVsnd.prodMk measurable_fst.aemeasurable
    have hFU : AEMeasurable (fun q : 𝒳 × (Fin n → 𝒳) => F q.1 (U q.2)) (dataDist.prod ν) :=
      hF_meas.comp_aemeasurable hpairU
    have hFV : AEMeasurable (fun q : 𝒳 × (Fin n → 𝒳) => F q.1 (V q.2)) (dataDist.prod ν) :=
      hF_meas.comp_aemeasurable hpairV
    have hsub_enorm : Measurable (fun z : Vec d => ‖z‖ₑ) := measurable_id.enorm
    have hpow_meas : Measurable (fun a : ENNReal => a ^ p) := measurable_id.pow_const p
    have hint : AEMeasurable
        (fun q : 𝒳 × (Fin n → 𝒳) => ‖F q.1 (U q.2) - F q.1 (V q.2)‖ₑ ^ p)
        (dataDist.prod ν) :=
      hpow_meas.comp_aemeasurable (hsub_enorm.comp_aemeasurable (hFU.sub hFV))
    rw [MeasureTheory.lintegral_prod_symm
      (fun q : 𝒳 × (Fin n → 𝒳) => ‖F q.1 (U q.2) - F q.1 (V q.2)‖ₑ ^ p) hint]
    have hInner : ∀ s : Fin n → 𝒳,
        ∫⁻ x : 𝒳, ‖F x (U s) - F x (V s)‖ₑ ^ p ∂dataDist
          ≤ (ENNReal.ofReal r) ^ p * ‖U s - V s‖ₑ ^ p := by
      intro s
      have hc := hcontract (U s) (V s)
      rw [eLpNorm_eq_lintegral_rpow_enorm hpE_pos hpE_ne_top] at hc
      rw [hpE_toReal] at hc
      have hc2 := ENNReal.rpow_le_rpow hc hp0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hc2
      have h_ofReal : ENNReal.ofReal (r * ‖U s - V s‖)
          = ENNReal.ofReal r * ‖U s - V s‖ₑ := by
        rw [ENNReal.ofReal_mul hr_nonneg, ← ofReal_norm_eq_enorm]
      rw [h_ofReal,
        ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal r) (‖U s - V s‖ₑ) hp0.le] at hc2
      exact hc2
    have hA_le :
        ∫⁻ s : Fin n → 𝒳,
            ∫⁻ x : 𝒳, ‖F x (U s) - F x (V s)‖ₑ ^ p ∂dataDist ∂ν
          ≤ (ENNReal.ofReal r) ^ p * ∫⁻ s : Fin n → 𝒳, ‖U s - V s‖ₑ ^ p ∂ν := by
      calc
        ∫⁻ s : Fin n → 𝒳,
            ∫⁻ x : 𝒳, ‖F x (U s) - F x (V s)‖ₑ ^ p ∂dataDist ∂ν
            ≤ ∫⁻ s : Fin n → 𝒳,
                (ENNReal.ofReal r) ^ p * ‖U s - V s‖ₑ ^ p ∂ν :=
              lintegral_mono (fun s => hInner s)
        _ = (ENNReal.ofReal r) ^ p * ∫⁻ s : Fin n → 𝒳, ‖U s - V s‖ₑ ^ p ∂ν := by
              have hUVpow : AEMeasurable (fun s : Fin n → 𝒳 => ‖U s - V s‖ₑ ^ p) ν :=
                hpow_meas.comp_aemeasurable
                  (hsub_enorm.comp_aemeasurable (hU.sub hV))
              rw [MeasureTheory.lintegral_const_mul'' ((ENNReal.ofReal r) ^ p) hUVpow]
    calc
      (∫⁻ s : Fin n → 𝒳,
          ∫⁻ x : 𝒳, ‖F x (U s) - F x (V s)‖ₑ ^ p ∂dataDist ∂ν) ^ (1 / p)
          ≤ ((ENNReal.ofReal r) ^ p * ∫⁻ s : Fin n → 𝒳, ‖U s - V s‖ₑ ^ p ∂ν) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hA_le (one_div_pos.mpr hp0).le
      _ = ENNReal.ofReal r * (∫⁻ s : Fin n → 𝒳, ‖U s - V s‖ₑ ^ p ∂ν) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg ((ENNReal.ofReal r) ^ p)
          (∫⁻ s : Fin n → 𝒳, ‖U s - V s‖ₑ ^ p ∂ν) (one_div_pos.mpr hp0).le]
        have hpow : ((ENNReal.ofReal r) ^ p) ^ (1 / p) = ENNReal.ofReal r := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
        rw [hpow]
  let P : (n : ℕ) → Measure (Fin n → 𝒳) :=
    fun n => Measure.pi (fun _ : Fin n => dataDist)
  have C_zero_eq : ∀ (z : Fin 0 → 𝒳) (θ : Vec d), C 0 z θ = θ := by
    intro z θ
    dsimp [C]
    exact comp_nil θ
  have C_succ_head : ∀ (n : ℕ) (z : Fin (n + 1) → 𝒳) (θ : Vec d),
      C (n + 1) z θ = F (z 0) (C n (fun i => z i.succ) θ) := by
    intro n z θ
    dsimp [C]
    rw [List.ofFn_succ]
    rfl
  have hC_meas : ∀ (n : ℕ) (θ : Vec d),
      Measurable (fun z : Fin n → 𝒳 => C n z θ) := by
    intro n
    induction n with
    | zero =>
        intro θ
        have hconst : (fun z : Fin 0 → 𝒳 => C 0 z θ) = fun _ => θ := by
          funext z
          exact C_zero_eq z θ
        rw [hconst]
        exact measurable_const
    | succ n ih =>
        intro θ
        have htail : Measurable
            (fun z : Fin (n + 1) → 𝒳 => fun i : Fin n => z i.succ) := by
          fun_prop
        have hz0 : Measurable (fun z : Fin (n + 1) → 𝒳 => z 0) := by
          fun_prop
        have hpair : Measurable
            (fun z : Fin (n + 1) → 𝒳 => (C n (fun i => z i.succ) θ, z 0)) :=
          Measurable.prodMk ((ih θ).comp htail) hz0
        have hcomp : Measurable
            (fun z : Fin (n + 1) → 𝒳 => F (z 0) (C n (fun i => z i.succ) θ)) :=
          hF_meas.comp hpair
        convert hcomp using 1
        funext z
        exact C_succ_head n z θ
  have C_contract_dist : ∀ (n : ℕ) (θ θ' : Vec d),
      eLpNorm (fun z : Fin n → 𝒳 => C n z θ - C n z θ') pE (P n)
        ≤ (ENNReal.ofReal r) ^ n * ENNReal.ofReal ‖θ - θ'‖ := by
    intro n
    induction n with
    | zero =>
        intro θ θ'
        have hP0_univ : P 0 Set.univ = 1 := by
          dsimp [P]
          exact Measure.pi_empty_univ _
        have hP0_ne : P 0 ≠ 0 := by
          intro hzero
          rw [hzero] at hP0_univ
          simp at hP0_univ
        have hconst : (fun z : Fin 0 → 𝒳 => C 0 z θ - C 0 z θ') = fun _ => θ - θ' := by
          funext z
          rw [C_zero_eq z θ, C_zero_eq z θ']
        rw [hconst, eLpNorm_const _ hpE_pos hP0_ne, hP0_univ]
        simp [ofReal_norm_eq_enorm]
    | succ n ih =>
        intro θ θ'
        let g : 𝒳 × (Fin n → 𝒳) → Vec d :=
          fun q => F q.1 (C n q.2 θ) - F q.1 (C n q.2 θ')
        have hg_meas : Measurable g := by
          have hU : Measurable (fun q : 𝒳 × (Fin n → 𝒳) => C n q.2 θ) :=
            (hC_meas n θ).comp measurable_snd
          have hV : Measurable (fun q : 𝒳 × (Fin n → 𝒳) => C n q.2 θ') :=
            (hC_meas n θ').comp measurable_snd
          have h1 : Measurable (fun q : 𝒳 × (Fin n → 𝒳) => F q.1 (C n q.2 θ)) :=
            hF_meas.comp (Measurable.prodMk hU measurable_fst)
          have h2 : Measurable (fun q : 𝒳 × (Fin n → 𝒳) => F q.1 (C n q.2 θ')) :=
            hF_meas.comp (Measurable.prodMk hV measurable_fst)
          exact h1.sub h2
        have hsplit : MeasurePreserving
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => 𝒳) 0)
            (P (n + 1)) (dataDist.prod (P n)) := by
          dsimp [P]
          simpa using
            (measurePreserving_piFinSuccAbove
              (fun _ : Fin (n + 1) => dataDist) (0 : Fin (n + 1)))
        have hrewrite :
            eLpNorm (fun z : Fin (n + 1) → 𝒳 => C (n + 1) z θ - C (n + 1) z θ')
                pE (P (n + 1))
              = eLpNorm g pE (dataDist.prod (P n)) := by
          have h0 := eLpNorm_comp_measurePreserving (p := pE)
            hg_meas.aestronglyMeasurable hsplit
          simpa [g, Function.comp_def, C_succ_head] using h0
        have hstep := one_step_prod n (P n)
          (fun s : Fin n → 𝒳 => C n s θ)
          (fun s : Fin n → 𝒳 => C n s θ')
          (hC_meas n θ).aemeasurable (hC_meas n θ').aemeasurable
        rw [hrewrite]
        calc
          eLpNorm g pE (dataDist.prod (P n))
              ≤ ENNReal.ofReal r *
                  eLpNorm (fun s : Fin n → 𝒳 => C n s θ - C n s θ') pE (P n) :=
                hstep
          _ ≤ ENNReal.ofReal r *
                ((ENNReal.ofReal r) ^ n * ENNReal.ofReal ‖θ - θ'‖) := by
                exact mul_le_mul_left' (ih θ θ') _
          _ = (ENNReal.ofReal r) ^ (n + 1) * ENNReal.ofReal ‖θ - θ'‖ := by
                rw [pow_succ']
                ring
  have hX_indep_fin : ∀ n : ℕ,
      iIndepFun (fun i : Fin n => X i.val) μΩ := by
    intro n
    rw [ProbabilityTheory.iIndepFun_iff] at hX_indep ⊢
    intro s f' hf'
    let g : Fin n ↪ ℕ :=
      ⟨fun i => i.val, by
        intro a b hab
        exact Fin.ext hab⟩
    let s' : Finset ℕ := s.map g
    let f'' : ℕ → Set Ω := fun j =>
      if h : ∃ i : Fin n, g i = j then f' (Classical.choose h) else Set.univ
    have hf'' : ∀ j ∈ s',
        @MeasurableSet Ω
          (MeasurableSpace.comap (X j) (inferInstance : MeasurableSpace 𝒳))
          (f'' j) := by
      intro j hj
      rw [Finset.mem_map] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      have hex : ∃ i' : Fin n, g i' = g i := ⟨i, rfl⟩
      dsimp [f'']
      rw [dif_pos hex]
      have hchoose : Classical.choose hex = i :=
        g.injective (Classical.choose_spec hex)
      rw [hchoose]
      exact hf' i hi
    have hhind := hX_indep s' hf''
    have hinter : (⋂ j ∈ s', f'' j) = ⋂ i ∈ s, f' i := by
      ext ω
      simp only [Set.mem_iInter]
      constructor
      · intro h i hi
        have hgi : g i ∈ s' := by
          dsimp [s']
          exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
        have := h (g i) hgi
        have hex : ∃ i' : Fin n, g i' = g i := ⟨i, rfl⟩
        simpa [f'', dif_pos hex, g.injective (Classical.choose_spec hex)] using this
      · intro h j hj
        rw [Finset.mem_map] at hj
        obtain ⟨i, hi, rfl⟩ := hj
        have hex : ∃ i' : Fin n, g i' = g i := ⟨i, rfl⟩
        have hc : Classical.choose hex = i :=
          g.injective (Classical.choose_spec hex)
        simpa [f'', dif_pos hex, hc] using h i hi
    have hprod : (∏ j ∈ s', μΩ (f'' j)) = ∏ i ∈ s, μΩ (f' i) := by
      dsimp [s']
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro i hi
      have hex : ∃ i' : Fin n, g i' = g i := ⟨i, rfl⟩
      have hc : Classical.choose hex = i :=
        g.injective (Classical.choose_spec hex)
      simp [f'', dif_pos hex, hc]
    rw [hinter, hprod] at hhind
    exact hhind
  have hT_map : ∀ n : ℕ, Measure.map (T n) μΩ = P n := by
    intro n
    have hmap0 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (μ := μΩ) (f := fun i : Fin n => X i.val)
      (fun i => hX_meas i.val)).mp (hX_indep_fin n)
    simpa [T, P, hX_law] using hmap0
  have hT_ae : ∀ n : ℕ, AEMeasurable (T n) μΩ := by
    intro n
    rw [aemeasurable_pi_iff]
    intro i
    exact hX_meas i.val
  have B_contract_dist : ∀ (n : ℕ) (θ θ' : Vec d),
      eLpNorm (fun ω => B n θ ω - B n θ' ω) pE μΩ
        ≤ (ENNReal.ofReal r) ^ n * ENNReal.ofReal ‖θ - θ'‖ := by
    intro n θ θ'
    let gdiff : (Fin n → 𝒳) → Vec d := fun z => C n z θ - C n z θ'
    have hgmeas : Measurable gdiff := (hC_meas n θ).sub (hC_meas n θ')
    have hmap_eq :
        eLpNorm (fun ω => B n θ ω - B n θ' ω) pE μΩ
          = eLpNorm gdiff pE (P n) := by
      have hg_ae_map : AEStronglyMeasurable gdiff (Measure.map (T n) μΩ) :=
        hgmeas.aestronglyMeasurable
      have h0 := eLpNorm_map_measure (p := pE) (g := gdiff) (f := T n) (μ := μΩ)
        hg_ae_map (hT_ae n)
      rw [hT_map n] at h0
      simpa [gdiff, B, Bfun] using h0.symm
    rw [hmap_eq]
    exact C_contract_dist n θ θ'
  have hF_fixedθs : Measurable (fun x : 𝒳 => F x θs) := by
    exact hF_meas.comp (Measurable.prodMk measurable_const measurable_id)
  have C_anchor : ∀ n : ℕ,
      eLpNorm (fun z : Fin (n + 1) → 𝒳 =>
          C (n + 1) z θs - C n (fun i : Fin n => z i.castSucc) θs)
        pE (P (n + 1))
        ≤ (ENNReal.ofReal r) ^ n *
            eLpNorm (fun x => F x θs - θs) pE dataDist := by
    intro n
    induction n with
    | zero =>
        let gprod : 𝒳 × (Fin 0 → 𝒳) → Vec d := fun q => F q.1 θs - θs
        have hgprod_meas : Measurable gprod :=
          (hF_fixedθs.comp measurable_fst).sub measurable_const
        have hsplit1 : MeasurePreserving
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => 𝒳) 0)
            (P 1) (dataDist.prod (P 0)) := by
          dsimp [P]
          simpa using
            (measurePreserving_piFinSuccAbove
              (fun _ : Fin 1 => dataDist) (0 : Fin 1))
        have hleft : (fun z : Fin 1 → 𝒳 =>
              C 1 z θs - C 0 (fun i : Fin 0 => z i.castSucc) θs)
            = gprod ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => 𝒳) 0) := by
          funext z
          simp [gprod, C_succ_head, C_zero_eq]
        have hcomp := eLpNorm_comp_measurePreserving (p := pE)
          hgprod_meas.aestronglyMeasurable hsplit1
        have hleft_eq :
            eLpNorm (fun z : Fin 1 → 𝒳 =>
                C 1 z θs - C 0 (fun i : Fin 0 => z i.castSucc) θs) pE (P 1)
              = eLpNorm gprod pE (dataDist.prod (P 0)) := by
          rw [hleft]
          exact hcomp
        have hP0_univ : P 0 Set.univ = 1 := by
          dsimp [P]
          exact Measure.pi_empty_univ _
        have hmap_fst0 : Measure.map Prod.fst (dataDist.prod (P 0)) = dataDist := by
          rw [Measure.map_fst_prod]
          simp [hP0_univ]
        have hprod_eq :
            eLpNorm gprod pE (dataDist.prod (P 0))
              = eLpNorm (fun x => F x θs - θs) pE dataDist := by
          have hg_ae_map : AEStronglyMeasurable (fun x : 𝒳 => F x θs - θs)
              (Measure.map Prod.fst (dataDist.prod (P 0))) := by
            rw [hmap_fst0]
            exact (hF_fixedθs.sub measurable_const).aestronglyMeasurable
          have h0 := eLpNorm_map_measure (p := pE)
            (g := fun x : 𝒳 => F x θs - θs) (f := Prod.fst)
            (μ := dataDist.prod (P 0)) hg_ae_map measurable_fst.aemeasurable
          rw [hmap_fst0] at h0
          simpa [gprod] using h0.symm
        rw [hleft_eq, hprod_eq]
        simp
    | succ n ih =>
        let g : 𝒳 × (Fin (n + 1) → 𝒳) → Vec d :=
          fun q => F q.1 (C (n + 1) q.2 θs)
            - F q.1 (C n (fun i : Fin n => q.2 i.castSucc) θs)
        have hg_meas : Measurable g := by
          have hU : Measurable (fun q : 𝒳 × (Fin (n + 1) → 𝒳) => C (n + 1) q.2 θs) :=
            (hC_meas (n + 1) θs).comp measurable_snd
          have hcast : Measurable
              (fun q : 𝒳 × (Fin (n + 1) → 𝒳) => fun i : Fin n => q.2 i.castSucc) := by
            fun_prop
          have hV : Measurable
              (fun q : 𝒳 × (Fin (n + 1) → 𝒳) =>
                C n (fun i : Fin n => q.2 i.castSucc) θs) :=
            (hC_meas n θs).comp hcast
          have h1 : Measurable
              (fun q : 𝒳 × (Fin (n + 1) → 𝒳) =>
                F q.1 (C (n + 1) q.2 θs)) :=
            hF_meas.comp (Measurable.prodMk hU measurable_fst)
          have h2 : Measurable
              (fun q : 𝒳 × (Fin (n + 1) → 𝒳) =>
                F q.1 (C n (fun i : Fin n => q.2 i.castSucc) θs)) :=
            hF_meas.comp (Measurable.prodMk hV measurable_fst)
          exact h1.sub h2
        have hsplit : MeasurePreserving
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => 𝒳) 0)
            (P (n + 2)) (dataDist.prod (P (n + 1))) := by
          dsimp [P]
          simpa using
            (measurePreserving_piFinSuccAbove
              (fun _ : Fin (n + 2) => dataDist) (0 : Fin (n + 2)))
        have hrewrite :
            eLpNorm (fun z : Fin (n + 2) → 𝒳 =>
                C (n + 2) z θs - C (n + 1) (fun i : Fin (n + 1) => z i.castSucc) θs)
                pE (P (n + 2))
              = eLpNorm g pE (dataDist.prod (P (n + 1))) := by
          have h0 := eLpNorm_comp_measurePreserving (p := pE)
            hg_meas.aestronglyMeasurable hsplit
          simpa [g, Function.comp_def, C_succ_head] using h0
        have hcastMeas : Measurable
            (fun s : Fin (n + 1) → 𝒳 => fun i : Fin n => s i.castSucc) := by
          fun_prop
        have hU : AEMeasurable
            (fun s : Fin (n + 1) → 𝒳 => C (n + 1) s θs) (P (n + 1)) :=
          (hC_meas (n + 1) θs).aemeasurable
        have hV : AEMeasurable
            (fun s : Fin (n + 1) → 𝒳 =>
              C n (fun i : Fin n => s i.castSucc) θs) (P (n + 1)) :=
          ((hC_meas n θs).comp hcastMeas).aemeasurable
        have hstep := one_step_prod (n + 1) (P (n + 1))
          (fun s : Fin (n + 1) → 𝒳 => C (n + 1) s θs)
          (fun s : Fin (n + 1) → 𝒳 =>
            C n (fun i : Fin n => s i.castSucc) θs) hU hV
        rw [hrewrite]
        calc
          eLpNorm g pE (dataDist.prod (P (n + 1)))
              ≤ ENNReal.ofReal r *
                  eLpNorm (fun s : Fin (n + 1) → 𝒳 =>
                    C (n + 1) s θs - C n (fun i : Fin n => s i.castSucc) θs)
                    pE (P (n + 1)) :=
                hstep
          _ ≤ ENNReal.ofReal r *
                ((ENNReal.ofReal r) ^ n *
                  eLpNorm (fun x => F x θs - θs) pE dataDist) := by
                exact mul_le_mul_left' ih _
          _ = (ENNReal.ofReal r) ^ (n + 1) *
                eLpNorm (fun x => F x θs - θs) pE dataDist := by
                rw [pow_succ']
                ring
  have B_anchor : ∀ n : ℕ,
      eLpNorm (fun ω => B (n + 1) θs ω - B n θs ω) pE μΩ
        ≤ (ENNReal.ofReal r) ^ n *
            eLpNorm (fun x => F x θs - θs) pE dataDist := by
    intro n
    let gA : (Fin (n + 1) → 𝒳) → Vec d :=
      fun z => C (n + 1) z θs - C n (fun i : Fin n => z i.castSucc) θs
    have hcastMeas : Measurable
        (fun z : Fin (n + 1) → 𝒳 => fun i : Fin n => z i.castSucc) := by
      fun_prop
    have hgA_meas : Measurable gA :=
      (hC_meas (n + 1) θs).sub ((hC_meas n θs).comp hcastMeas)
    have hmap_eq :
        eLpNorm (fun ω => B (n + 1) θs ω - B n θs ω) pE μΩ
          = eLpNorm gA pE (P (n + 1)) := by
      have hg_ae_map : AEStronglyMeasurable gA (Measure.map (T (n + 1)) μΩ) :=
        hgA_meas.aestronglyMeasurable
      have h0 := eLpNorm_map_measure (p := pE) (g := gA) (f := T (n + 1)) (μ := μΩ)
        hg_ae_map (hT_ae (n + 1))
      rw [hT_map (n + 1)] at h0
      simpa [gA, B, Bfun, T] using h0.symm
    rw [hmap_eq]
    exact C_anchor n
  have B_ae : ∀ (n : ℕ) (θ : Vec d), AEStronglyMeasurable (B n θ) μΩ := by
    intro n θ
    have h1 : AEMeasurable (fun ω => C n (T n ω) θ) μΩ :=
      (hC_meas n θ).comp_aemeasurable (hT_ae n)
    exact h1.aestronglyMeasurable
  have tail_step : ∀ (d n : ℕ),
      eLpNorm (fun ω => B (n + d) θs ω - B n θs ω) pE μΩ
        ≤ ∑ k ∈ Finset.range d,
            (ENNReal.ofReal r) ^ (n + k) *
              eLpNorm (fun x => F x θs - θs) pE dataDist := by
    intro d
    induction d with
    | zero =>
        intro n
        have hz : (fun ω => B (n + 0) θs ω - B n θs ω) = fun _ => (0 : Vec d) := by
          funext ω
          simp
        rw [hz]
        simp
    | succ d ih =>
        intro n
        have hfun :
            (fun ω => B (n + (d + 1)) θs ω - B n θs ω)
              = (fun ω => B (n + (d + 1)) θs ω - B (n + d) θs ω)
                + (fun ω => B (n + d) θs ω - B n θs ω) := by
          funext ω
          simp only [Pi.add_apply]
          abel
        have h1ae : AEStronglyMeasurable
            (fun ω => B (n + (d + 1)) θs ω - B (n + d) θs ω) μΩ :=
          (B_ae (n + (d + 1)) θs).sub (B_ae (n + d) θs)
        have h2ae : AEStronglyMeasurable
            (fun ω => B (n + d) θs ω - B n θs ω) μΩ :=
          (B_ae (n + d) θs).sub (B_ae n θs)
        have htri := eLpNorm_add_le (μ := μΩ) (p := pE)
          (f := fun ω => B (n + (d + 1)) θs ω - B (n + d) θs ω)
          (g := fun ω => B (n + d) θs ω - B n θs ω)
          h1ae h2ae hpE_one_le
        have hfirst :
            eLpNorm (fun ω => B (n + (d + 1)) θs ω - B (n + d) θs ω) pE μΩ
              ≤ ENNReal.ofReal r ^ (n + d) *
                  eLpNorm (fun x => F x θs - θs) pE dataDist := by
          have hn : n + (d + 1) = (n + d) + 1 := by omega
          rw [hn]
          exact B_anchor (n + d)
        have hsecond := ih n
        have hsum :
            ENNReal.ofReal r ^ (n + d) *
                eLpNorm (fun x => F x θs - θs) pE dataDist
              + ∑ k ∈ Finset.range d,
                  ENNReal.ofReal r ^ (n + k) *
                    eLpNorm (fun x => F x θs - θs) pE dataDist
              ≤ ∑ k ∈ Finset.range (d + 1),
                  ENNReal.ofReal r ^ (n + k) *
                    eLpNorm (fun x => F x θs - θs) pE dataDist := by
          rw [Finset.sum_range_succ]
          exact le_of_eq (add_comm _ _)
        rw [hfun]
        exact (htri.trans (add_le_add hfirst hsecond)).trans hsum
  let A : ENNReal := ENNReal.ofReal r
  let cA : ENNReal := eLpNorm (fun x => F x θs - θs) pE dataDist
  let D : ENNReal := ENNReal.ofReal (1 / 2 : ℝ)
  let invA : ENNReal := (1 - A)⁻¹
  have hA_le_one : A ≤ 1 := by
    dsimp [A]
    simpa using ENNReal.ofReal_le_ofReal hr_lt.le
  have hA_ne_one : A ≠ 1 := by
    intro h
    have h2 := congrArg ENNReal.toReal h
    dsimp [A] at h2
    simp [ENNReal.toReal_ofReal hr_nonneg] at h2
    linarith
  have hA_lt_one : A < 1 := lt_of_le_of_ne hA_le_one hA_ne_one
  have hcA_lt_top : cA < ⊤ := hc_anchor_lt_top
  have hD_pos : 0 < D := by
    dsimp [D]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hD_ne_zero : D ≠ 0 := hD_pos.ne'
  have hD_le_one : D ≤ 1 := by
    dsimp [D]
    simpa using ENNReal.ofReal_le_ofReal (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hD_ne_one : D ≠ 1 := by
    intro h
    have h2 := congrArg ENNReal.toReal h
    dsimp [D] at h2
    norm_num at h2
  have hD_lt_one : D < 1 := lt_of_le_of_ne hD_le_one hD_ne_one
  have hD_lt_top : D < ⊤ := by
    dsimp [D]
    exact ENNReal.ofReal_lt_top
  have hsub_pos : 0 < 1 - A := (tsub_pos_iff_lt).mpr hA_lt_one
  have hinvA_lt_top : invA < ⊤ := by
    dsimp [invA]
    rw [ENNReal.inv_lt_top]
    exact hsub_pos
  have hA_lt_top : A < ⊤ := lt_of_le_of_lt hA_le_one (by simp)
  let Bseq : ℕ → ENNReal := fun N => cA * A ^ N * invA + D ^ N
  have hterm_lt_top : ∀ N : ℕ, cA * A ^ N * invA < ⊤ := by
    intro N
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hcA_lt_top (ENNReal.pow_lt_top hA_lt_top)) hinvA_lt_top
  have hDpow_lt_top : ∀ N : ℕ, D ^ N < ⊤ := fun N =>
    ENNReal.pow_lt_top hD_lt_top
  have htsum_B_ne_top : (∑' N : ℕ, Bseq N) ≠ ⊤ := by
    have hfirst :
        (∑' N : ℕ, cA * A ^ N * invA) = (cA * invA) * invA := by
      have hfun : (fun N : ℕ => cA * A ^ N * invA)
          = fun N : ℕ => (cA * invA) * A ^ N := by
        funext N
        ring
      rw [hfun, ENNReal.tsum_mul_left]
      congr 1
      exact ENNReal.tsum_geometric A
    have hsecond : (∑' N : ℕ, D ^ N) = (1 - D)⁻¹ := ENNReal.tsum_geometric D
    have hDinv_lt_top : (1 - D)⁻¹ < ⊤ := by
      rw [ENNReal.inv_lt_top]
      exact (tsub_pos_iff_lt).mpr hD_lt_one
    have hprod_lt_top : (cA * invA) * invA < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.mul_lt_top hcA_lt_top hinvA_lt_top) hinvA_lt_top
    have hsum_lt_top :
        (∑' N : ℕ, Bseq N) < ⊤ := by
      dsimp [Bseq]
      rw [ENNReal.tsum_add, hfirst, hsecond]
      exact ENNReal.add_lt_top.mpr ⟨hprod_lt_top, hDinv_lt_top⟩
    exact hsum_lt_top.ne
  have hB_bound : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm (fun ω => B n θs ω - B m θs ω) pE μΩ < Bseq N := by
    intro N n m hNn hNm
    rcases le_total n m with hnm | hmn
    · let d : ℕ := m - n
      have hmd : m = n + d := by
        dsimp [d]
        omega
      have hstep := tail_step d n
      have hsw : (fun ω => B n θs ω - B m θs ω)
          = -(fun ω => B m θs ω - B n θs ω) := by
        funext ω
        rw [hmd]
        simp
      have hstep' :
          eLpNorm (fun ω => B n θs ω - B m θs ω) pE μΩ
            ≤ ∑ k ∈ Finset.range d,
                A ^ (n + k) * cA := by
        rw [hsw, hmd]
        have hneg : eLpNorm (-(fun ω => B (n + d) θs ω - B n θs ω)) pE μΩ
            = eLpNorm (fun ω => B (n + d) θs ω - B n θs ω) pE μΩ := by
          rw [eLpNorm_neg]
        rw [hneg]
        exact hstep
      have hsum_le_tsum :
          (∑ k ∈ Finset.range d, A ^ (n + k) * cA)
            ≤ ∑' k : ℕ, A ^ (n + k) * cA :=
        ENNReal.sum_le_tsum _
      have htsum_eq :
          (∑' k : ℕ, A ^ (n + k) * cA) = cA * A ^ n * invA := by
        have hfun : (fun k : ℕ => A ^ (n + k) * cA)
            = fun k : ℕ => (cA * A ^ n) * A ^ k := by
          funext k
          rw [pow_add]
          ring
        rw [hfun, ENNReal.tsum_mul_left]
        congr 1
        exact ENNReal.tsum_geometric A
      have hpow_le : A ^ n ≤ A ^ N :=
        pow_le_pow_of_le_one (zero_le A) hA_le_one hNn
      have hmono : cA * A ^ n * invA ≤ cA * A ^ N * invA := by
        calc
          cA * A ^ n * invA = invA * (cA * A ^ n) := by ring
          _ ≤ invA * (cA * A ^ N) := mul_le_mul_left' (by gcongr) invA
          _ = cA * A ^ N * invA := by ring
      have hle : eLpNorm (fun ω => B n θs ω - B m θs ω) pE μΩ
          ≤ cA * A ^ N * invA := by
        exact hstep'.trans (hsum_le_tsum.trans (le_of_eq htsum_eq |> fun h => h.trans hmono))
      have hstrict : cA * A ^ N * invA < Bseq N := by
        dsimp [Bseq]
        exact ENNReal.lt_add_right (hterm_lt_top N).ne (pow_ne_zero N hD_ne_zero)
      exact lt_of_le_of_lt hle hstrict
    · let d : ℕ := n - m
      have hnd : n = m + d := by
        dsimp [d]
        omega
      have hstep := tail_step d m
      have hstep' :
          eLpNorm (fun ω => B n θs ω - B m θs ω) pE μΩ
            ≤ ∑ k ∈ Finset.range d,
                A ^ (m + k) * cA := by
        rw [hnd]
        exact hstep
      have hsum_le_tsum :
          (∑ k ∈ Finset.range d, A ^ (m + k) * cA)
            ≤ ∑' k : ℕ, A ^ (m + k) * cA :=
        ENNReal.sum_le_tsum _
      have htsum_eq :
          (∑' k : ℕ, A ^ (m + k) * cA) = cA * A ^ m * invA := by
        have hfun : (fun k : ℕ => A ^ (m + k) * cA)
            = fun k : ℕ => (cA * A ^ m) * A ^ k := by
          funext k
          rw [pow_add]
          ring
        rw [hfun, ENNReal.tsum_mul_left]
        congr 1
        exact ENNReal.tsum_geometric A
      have hpow_le : A ^ m ≤ A ^ N :=
        pow_le_pow_of_le_one (zero_le A) hA_le_one hNm
      have hmono : cA * A ^ m * invA ≤ cA * A ^ N * invA := by
        calc
          cA * A ^ m * invA = invA * (cA * A ^ m) := by ring
          _ ≤ invA * (cA * A ^ N) := mul_le_mul_left' (by gcongr) invA
          _ = cA * A ^ N * invA := by ring
      have hle : eLpNorm (fun ω => B n θs ω - B m θs ω) pE μΩ
          ≤ cA * A ^ N * invA := by
        exact hstep'.trans (hsum_le_tsum.trans (le_of_eq htsum_eq |> fun h => h.trans hmono))
      have hstrict : cA * A ^ N * invA < Bseq N := by
        dsimp [Bseq]
        exact ENNReal.lt_add_right (hterm_lt_top N).ne (pow_ne_zero N hD_ne_zero)
      exact lt_of_le_of_lt hle hstrict
  have B_memLp : ∀ n : ℕ, MemLp (B n θs) pE μΩ := by
    intro n
    induction n with
    | zero =>
        have hconst : B 0 θs = fun _ => θs := by
          funext ω
          exact Bfun_zero (fun _ => θs) ω
        rw [hconst]
        exact memLp_const θs
    | succ n ih =>
        have hfun : B (n + 1) θs
            = (fun ω => B (n + 1) θs ω - B n θs ω) + B n θs := by
          funext ω
          simp
        have h1ae : AEStronglyMeasurable
            (fun ω => B (n + 1) θs ω - B n θs ω) μΩ :=
          (B_ae (n + 1) θs).sub (B_ae n θs)
        have htri := eLpNorm_add_le (μ := μΩ) (p := pE)
          (f := fun ω => B (n + 1) θs ω - B n θs ω)
          (g := B n θs) h1ae (B_ae n θs) hpE_one_le
        have h1fin : eLpNorm
            (fun ω => B (n + 1) θs ω - B n θs ω) pE μΩ < ⊤ := by
          exact lt_of_le_of_lt (B_anchor n)
            (ENNReal.mul_lt_top (ENNReal.pow_lt_top hA_lt_top) hcA_lt_top)
        have hfin : eLpNorm (B (n + 1) θs) pE μΩ < ⊤ := by
          rw [hfun]
          exact lt_of_le_of_lt htri
            (ENNReal.add_lt_top.mpr ⟨h1fin, ih.eLpNorm_lt_top⟩)
        exact ⟨B_ae (n + 1) θs, hfin⟩
  obtain ⟨Blim, hBlim_mem, hBlim_tendsto⟩ :=
    MeasureTheory.Lp.cauchy_complete_eLpNorm (μ := μΩ) (p := pE)
      (E := Vec d) hpE_one_le (f := fun n => B n θs) B_memLp
      htsum_B_ne_top hB_bound
  have hBlim_θ0 : ∀ θ0 : Vec d,
      Tendsto (fun n => eLpNorm (fun ω => B n θ0 ω - Blim ω) pE μΩ)
        atTop (nhds 0) := by
    intro θ0
    have hpow : Tendsto
        (fun n : ℕ => A ^ n * ENNReal.ofReal ‖θ0 - θs‖) atTop (nhds 0) := by
      have hfinseq : ∀ n : ℕ, A ^ n * ENNReal.ofReal ‖θ0 - θs‖ ≠ ⊤ := fun n =>
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top hA_lt_top) ENNReal.ofReal_lt_top).ne
      have hreal : Tendsto (fun n : ℕ => r ^ n * ‖θ0 - θs‖) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).mul_const
          ‖θ0 - θs‖
      have hto : Tendsto
          (fun n : ℕ => (A ^ n * ENNReal.ofReal ‖θ0 - θs‖).toReal) atTop (nhds 0) := by
        convert hreal using 1
        funext n
        simp [A, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_nonneg]
      exact (ENNReal.tendsto_toReal_zero_iff (f := fun n : ℕ =>
        A ^ n * ENNReal.ofReal ‖θ0 - θs‖) hfinseq).mp hto
    have hconv :
        Tendsto (fun n : ℕ =>
            (A ^ n * ENNReal.ofReal ‖θ0 - θs‖)
              + eLpNorm (fun ω => B n θs ω - Blim ω) pE μΩ)
          atTop (nhds 0) := by
      simpa using hpow.add hBlim_tendsto
    rw [ENNReal.tendsto_nhds_zero] at hconv
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [hconv ε hε] with n hn
    have htri :
        eLpNorm (fun ω => B n θ0 ω - Blim ω) pE μΩ
          ≤ (A ^ n * ENNReal.ofReal ‖θ0 - θs‖)
            + eLpNorm (fun ω => B n θs ω - Blim ω) pE μΩ := by
      have hfun :
          (fun ω => B n θ0 ω - Blim ω)
            = (fun ω => B n θ0 ω - B n θs ω)
              + (fun ω => B n θs ω - Blim ω) := by
        funext ω
        simp only [Pi.add_apply]
        abel
      have h1ae : AEStronglyMeasurable
          (fun ω => B n θ0 ω - B n θs ω) μΩ :=
        (B_ae n θ0).sub (B_ae n θs)
      have h2ae : AEStronglyMeasurable
          (fun ω => B n θs ω - Blim ω) μΩ :=
        (B_ae n θs).sub hBlim_mem.aestronglyMeasurable
      rw [hfun]
      have htri0 := eLpNorm_add_le (μ := μΩ) (p := pE)
        (f := fun ω => B n θ0 ω - B n θs ω)
        (g := fun ω => B n θs ω - Blim ω)
        h1ae h2ae hpE_one_le
      have hfirst : eLpNorm (fun ω => B n θ0 ω - B n θs ω) pE μΩ
          ≤ A ^ n * ENNReal.ofReal ‖θ0 - θs‖ := by
        dsimp [A]
        exact B_contract_dist n θ0 θs
      exact htri0.trans (add_le_add hfirst le_rfl)
    exact htri.trans hn
  have hB_aemeas : ∀ (n : ℕ) (θ : Vec d), AEMeasurable (B n θ) μΩ := by
    intro n θ
    exact aestronglyMeasurable_iff_aemeasurable.mp (B_ae n θ)
  have hBlim_aemeas : AEMeasurable Blim μΩ :=
    aestronglyMeasurable_iff_aemeasurable.mp hBlim_mem.aestronglyMeasurable
  have hTID_B : ∀ θ0 : Vec d,
      TendstoInDistribution (fun n ω => B n θ0 ω) atTop Blim μΩ := by
    intro θ0
    have htim := MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm (μ := μΩ) (p := pE)
      (f := fun n => B n θ0) (g := Blim) hpE_pos
      (fun n => B_ae n θ0) hBlim_mem.aestronglyMeasurable (hBlim_θ0 θ0)
    exact htim.tendstoInDistribution (fun n => hB_aemeas n θ0)
  let π : Measure (Vec d) := Measure.map Blim μΩ
  have hπ_prob : IsProbabilityMeasure π := by
    dsimp [π]
    exact Measure.isProbabilityMeasure_map hBlim_aemeas
  have hWeakB : ∀ θ0 : Vec d,
      WeakConvergesToMeasure μΩ (fun n => B n θ0) π := by
    intro θ0
    have hprob := MeasureTheory.TendstoInDistribution.tendsto (hTID_B θ0)
    have hint := MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprob
    intro f
    have hf := hint f
    have heq : (fun k : ℕ => ∫ ω, f (B k θ0 ω) ∂μΩ)
        = fun k : ℕ => ∫ x, f x ∂Measure.map (B k θ0) μΩ := by
      funext k
      exact (MeasureTheory.integral_map (μ := μΩ) (φ := B k θ0)
        (hB_aemeas k θ0) f.continuous.measurable.aestronglyMeasurable).symm
    rw [heq]
    simpa [π] using hf
  have hpm_finite : pMoment π p < ⊤ := by
    dsimp [pMoment, π]
    have htarget_meas : Measurable (fun y : Vec d => ENNReal.ofReal (‖y‖ ^ p)) := by
      measurability
    have hpt : ∀ y : Vec d, ENNReal.ofReal (‖y‖ ^ p) = ‖y‖ₑ ^ p := by
      intro y
      rw [← ofReal_norm_eq_enorm y]
      exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg y) hp0.le).symm
    have hmap_int :
        ∫⁻ y : Vec d, ENNReal.ofReal (‖y‖ ^ p) ∂Measure.map Blim μΩ
          = ∫⁻ ω : Ω, ENNReal.ofReal (‖Blim ω‖ ^ p) ∂μΩ := by
      exact MeasureTheory.lintegral_map' (μ := μΩ) (g := Blim)
        (f := fun y : Vec d => ENNReal.ofReal (‖y‖ ^ p))
        htarget_meas.aemeasurable hBlim_aemeas
    have hmap_enorm :
        ∫⁻ ω : Ω, ENNReal.ofReal (‖Blim ω‖ ^ p) ∂μΩ
          = ∫⁻ ω : Ω, ‖Blim ω‖ₑ ^ p ∂μΩ := by
      apply lintegral_congr
      intro ω
      exact hpt (Blim ω)
    rw [hmap_int, hmap_enorm]
    have hval := hBlim_mem.eLpNorm_lt_top
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm hpE_pos hpE_ne_top,
      hpE_toReal] at hval
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp0)).mp hval
  have hsgdIter_congr : ∀ (n : ℕ) (Y Z : ℕ → Ω → 𝒳),
      (∀ k ≤ n, Y k = Z k) →
      ∀ θ : Vec d, sgdIter G γ Y θ n = sgdIter G γ Z θ n := by
    intro n
    induction n with
    | zero =>
        intro Y Z _ θ
        rfl
    | succ n ih =>
        intro Y Z h θ
        funext ω
        change F (Y (n + 1) ω) (sgdIter G γ Y θ n ω)
          = F (Z (n + 1) ω) (sgdIter G γ Z θ n ω)
        rw [h (n + 1) (le_refl _)]
        rw [congrFun (ih Y Z (fun k hk => h k (Nat.le_succ_of_le hk)) θ) ω]
  have hsgd_rev : ∀ (n s : ℕ) (θ : Vec d) (ω : Ω),
      sgdIter G γ (fun k ω' => X (s + (n - k)) ω') θ n ω
        = C n (fun i : Fin n => X (s + i.val) ω) θ := by
    intro n
    induction n with
    | zero =>
        intro s θ ω
        dsimp [sgdIter, sgdIterFrom, C]
        exact (comp_nil θ).symm
    | succ n ih =>
        intro s θ ω
        let Y : ℕ → Ω → 𝒳 := fun k ω' => X (s + (n + 1 - k)) ω'
        let Z : ℕ → Ω → 𝒳 := fun k ω' => X ((s + 1) + (n - k)) ω'
        have hYZ : ∀ k ≤ n, Y k = Z k := by
          intro k hk
          funext ω'
          dsimp [Y, Z]
          congr 1
          omega
        have hinner := congrFun (hsgdIter_congr n Y Z hYZ θ) ω
        change F (Y (n + 1) ω) (sgdIter G γ Y θ n ω)
          = C (n + 1) (fun i : Fin (n + 1) => X (s + i.val) ω) θ
        rw [hinner]
        dsimp [Z]
        rw [ih (s + 1) θ ω]
        rw [C_succ_head]
        have harg : Y (n + 1) ω = (fun i : Fin (n + 1) => X (s + i.val) ω) 0 := by
          dsimp [Y]
          congr 1
          omega
        have hC : C n (fun i : Fin n => X ((s + 1) + i.val) ω) θ
            = C n (fun i : Fin n => X (s + i.succ.val) ω) θ := by
          apply congrArg (fun z : Fin n → 𝒳 => C n z θ)
          funext i
          congr 1
          have hi := i.isLt
          simp
          omega
        rw [harg, hC]
  have hB_conv : ∀ θ : Vec d,
      Tendsto (fun n : ℕ => eLpNorm (fun ω =>
        sgdIter G γ (fun k ω' => X (n - k) ω') θ n ω - Blim ω)
        pE μΩ) atTop (𝓝 (0 : ℝ≥0∞)) := by
    intro θ
    have hfun : ∀ n : ℕ, (fun ω : Ω =>
        sgdIter G γ (fun k ω' => X (n - k) ω') θ n ω - Blim ω)
        = fun ω => B n θ ω - Blim ω := by
      intro n
      funext ω
      have hrev := hsgd_rev n 0 θ ω
      simp only [Nat.zero_add] at hrev
      rw [hrev]
    simp_rw [hfun]
    exact hBlim_θ0 θ
  have hchild := stationary_and_forward_weak_from_reversed_limit_5a3fd45f
    hd dataDist μΩ X hX_indep hX_meas hX_law G hG_meas θs p hp hp_moment
    γ hγ r hr_nonneg hr_lt hcontract Blim hBlim_aemeas hB_conv
  rcases hchild with ⟨_, hstationary, hforward⟩
  exact ⟨π, hstationary, hpm_finite, hforward⟩
  /- @proof-region region.target-node.session.2cca298f1e65757e end -/

end Statlib.Imported

