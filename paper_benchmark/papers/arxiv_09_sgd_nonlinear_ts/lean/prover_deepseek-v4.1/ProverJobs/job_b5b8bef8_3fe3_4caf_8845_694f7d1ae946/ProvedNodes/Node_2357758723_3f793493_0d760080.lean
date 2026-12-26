import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_1649220949_b0c8dd9e_4747d18a
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_2244970318_f723b289_e4f1bfe1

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
theorem sgd_law_fixed_point_from_reversed_lp_limit_3f793493 : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} [MeasurableSpace Ω]
    (dataDist : Measure 𝒳) [IsProbabilityMeasure dataDist]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (X : ℕ → Ω → 𝒳)
    (hX_indep : iIndepFun X μΩ)
    (hX_meas : ∀ k, AEMeasurable (X k) μΩ)
    (hX_law : ∀ k, Measure.map (X k) μΩ = dataDist)
    (gradG : Vec d → 𝒳 → Vec d)
    (hG_meas : Measurable (fun q : Vec d × 𝒳 => gradG q.1 q.2))
    (θs : Vec d)
    (p : ℝ) (hp : 1 < p)
    (hp_moment : eLpNorm (fun x => gradG θs x) (ENNReal.ofReal p) dataDist < ⊤)
    (γ : ℝ) (hγ : 0 < γ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontract : ∀ θ θ' : Vec d,
      eLpNorm (fun x => sgdUpdate gradG γ x θ - sgdUpdate gradG γ x θ')
        (ENNReal.ofReal p) dataDist ≤ ENNReal.ofReal (r * ‖θ - θ'‖))
    (Blim : Ω → Vec d)
    (hBlim_meas : AEMeasurable Blim μΩ)
    (hB_conv : ∀ θ : Vec d,
      Tendsto
        (fun n : ℕ =>
          eLpNorm
            (fun ω : Ω =>
              (Nat.rec (motive := fun _ => Vec d → Vec d) id
                (fun k acc => fun θ' => acc (sgdUpdate gradG γ (X k ω) θ')) n) θ
                - Blim ω)
            (ENNReal.ofReal p) μΩ)
        atTop (𝓝 0)),
    pushForwardStep dataDist gradG γ (Measure.map Blim μΩ) = Measure.map Blim μΩ := by
  /- @proof-region region.target-node.session.43c6d212a07f1d65 begin -/
  intro d hd 𝒳 h𝒳 Ω hΩ dataDist hDataProb μΩ hΩProb X hX_indep hX_meas hX_law
    gradG hG_meas θs p hp hp_moment γ hγ r hr0 hr1 hcontract Blim hBlim_meas hB_conv
  let B : ℕ → Ω → Vec d := fun n ω =>
    (Nat.rec (motive := fun _ => Vec d → Vec d) id
      (fun k acc => fun θ' => acc (sgdUpdate gradG γ (X k ω) θ')) n) θs
  have hB_convθ :
      Tendsto (fun n : ℕ =>
        eLpNorm (fun ω : Ω => B n ω - Blim ω) (ENNReal.ofReal p) μΩ)
        atTop (𝓝 0) := by
    simpa [B] using hB_conv θs
  let Fstep : Vec d × 𝒳 → Vec d := fun q => sgdUpdate gradG γ q.2 q.1
  have hFstep : Measurable Fstep := by
    unfold Fstep sgdUpdate
    exact measurable_fst.sub (((continuous_const_smul γ).measurable).comp hG_meas)
  let Xm : ℕ → Ω → 𝒳 := fun k => Classical.choose (hX_meas k)
  have hXm_meas : ∀ k : ℕ, Measurable (Xm k) :=
    fun k => (Classical.choose_spec (hX_meas k)).1
  have hXm_ae : ∀ k : ℕ, X k =ᵐ[μΩ] Xm k :=
    fun k => (Classical.choose_spec (hX_meas k)).2
  let Cx : ℕ → Ω × Vec d → Vec d :=
    fun n => Nat.rec (motive := fun _ => Ω × Vec d → Vec d)
      (fun q => q.2)
      (fun k acc => fun q => acc (q.1, sgdUpdate gradG γ (X k q.1) q.2)) n
  let Cm : ℕ → Ω × Vec d → Vec d :=
    fun n => Nat.rec (motive := fun _ => Ω × Vec d → Vec d)
      (fun q => q.2)
      (fun k acc => fun q => acc (q.1, sgdUpdate gradG γ (Xm k q.1) q.2)) n
  have hCm_meas : ∀ n : ℕ, Measurable (Cm n) := by
    intro n
    induction n with
    | zero => simpa [Cm] using measurable_snd
    | succ n ih =>
        have hstepn :
            Measurable (fun q : Ω × Vec d =>
              (q.1, sgdUpdate gradG γ (Xm n q.1) q.2)) := by
          exact measurable_fst.prodMk
            (hFstep.comp (measurable_snd.prodMk ((hXm_meas n).comp measurable_fst)))
        simpa [Cm] using ih.comp hstepn
  have hBCx : ∀ (n : ℕ) (ω : Ω) (θ : Vec d),
      Cx n (ω, θ) =
        (Nat.rec (motive := fun _ => Vec d → Vec d) id
          (fun k acc θ' => acc (sgdUpdate gradG γ (X k ω) θ')) n) θ := by
    intro n
    induction n with
    | zero => intro ω θ; simp [Cx]
    | succ n ih =>
        intro ω θ
        simp [Cx]
        exact ih ω (sgdUpdate gradG γ (X n ω) θ)
  have hQ : ∀ n ω, (∀ k < n, X k ω = Xm k ω) →
      ∀ θ : Vec d, Cx n (ω, θ) = Cm n (ω, θ) := by
    intro n
    induction n with
    | zero => intro ω _ θ; simp [Cx, Cm]
    | succ n ih =>
        intro ω hk θ
        have hkn : X n ω = Xm n ω := hk n (Nat.lt_succ_self n)
        have hprev : ∀ k < n, X k ω = Xm k ω :=
          fun k hklt => hk k (Nat.lt_trans hklt (Nat.lt_succ_self n))
        simp only [Cx, Cm]
        rw [hkn]
        exact ih ω hprev (sgdUpdate gradG γ (Xm n ω) θ)
  have hfin : ∀ n : ℕ, ∀ᵐ ω ∂μΩ, ∀ k < n, X k ω = Xm k ω := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        filter_upwards [ih, hXm_ae n] with ω hprev hnow
        intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hprev k hlt
        · exact hnow
  have hB_meas : ∀ n : ℕ, AEMeasurable (B n) μΩ := by
    intro n
    have hmeasCmθ :
        Measurable (fun ω : Ω => Cm n (ω, θs)) :=
      (hCm_meas n).comp (measurable_id.prodMk measurable_const)
    have hEqB : B n =ᵐ[μΩ] (fun ω : Ω => Cm n (ω, θs)) := by
      filter_upwards [hfin n] with ω hk
      exact (hBCx n ω θs).symm.trans (hQ n ω hk θs)
    exact hmeasCmθ.aemeasurable.congr hEqB.symm
  have hTuple_law : ∀ s : Finset ℕ,
      Measure.map (fun ω (i : ↥s) => X i.1 ω) μΩ =
        Measure.pi (fun _ : ↥s => dataDist) := by
    intro s
    have hindep_s : iIndepFun (s.restrict X) μΩ :=
      (iIndepFun_iff_finset.mp hX_indep) s
    have hmap := (iIndepFun_iff_map_fun_eq_pi_map
      (fun i : ↥s => hX_meas i.1)).mp hindep_s
    simpa [Finset.restrict, hX_law] using hmap
  have hTupleFin_law : ∀ m : ℕ,
      Measure.map (fun ω (i : Fin m) => X i.1 ω) μΩ =
        Measure.pi (fun _ : Fin m => dataDist) := by
    intro m
    have hmeasRange :
        Measurable (fun ω (j : ↥(Finset.range m)) => Xm j.1 ω) := by
      exact measurable_pi_iff.mpr (fun j => hXm_meas j.1)
    have hEqRange :
        (fun ω (j : ↥(Finset.range m)) => X j.1 ω)
          =ᵐ[μΩ]
        (fun ω (j : ↥(Finset.range m)) => Xm j.1 ω) := by
      filter_upwards [hfin m] with ω hk
      funext j
      exact hk j.1 (Finset.mem_range.mp j.2)
    have hRangeXm_law :
        Measure.map (fun ω (j : ↥(Finset.range m)) => Xm j.1 ω) μΩ =
          Measure.pi (fun _ : ↥(Finset.range m) => dataDist) := by
      rw [← Measure.map_congr hEqRange]
      exact hTuple_law (Finset.range m)
    let e : ↥(Finset.range m) ≃ Fin m :=
    { toFun := fun i => ⟨i.1, Finset.mem_range.mp i.2⟩
      invFun := fun i => ⟨i.1, Finset.mem_range.mpr i.2⟩
      left_inv := by intro i; ext; rfl
      right_inv := by intro i; ext; rfl }
    let g := MeasurableEquiv.piCongrLeft (fun _ : Fin m => 𝒳) e
    have hgfun :
        (fun ω (i : Fin m) => Xm i.1 ω) =
          g ∘ (fun ω (j : ↥(Finset.range m)) => Xm j.1 ω) := by
      funext ω i
      change Xm i.1 ω =
        (fun j : ↥(Finset.range m) => Xm j.1 ω) (e.symm i)
      rfl
    have hcomp :
        Measure.map g
            (Measure.map (fun ω (j : ↥(Finset.range m)) => Xm j.1 ω) μΩ)
          = Measure.map (fun ω (i : Fin m) => Xm i.1 ω) μΩ := by
      rw [Measure.map_map g.measurable hmeasRange]
      exact congrArg (fun h => Measure.map h μΩ) hgfun.symm
    have hFinXm_law :
        Measure.map (fun ω (i : Fin m) => Xm i.1 ω) μΩ =
          Measure.pi (fun _ : Fin m => dataDist) := by
      rw [← hcomp, hRangeXm_law]
      exact Measure.pi_map_piCongrLeft e (fun _ : Fin m => dataDist)
    have hEqFin :
        (fun ω (i : Fin m) => X i.1 ω)
          =ᵐ[μΩ]
        (fun ω (i : Fin m) => Xm i.1 ω) := by
      filter_upwards [hfin m] with ω hk
      funext i
      exact hk i.1 i.2
    rw [Measure.map_congr hEqFin]
    exact hFinXm_law
  let comp : (m : ℕ) → (Fin m → 𝒳) → Vec d → Vec d :=
    fun m => Nat.rec (motive := fun m => (Fin m → 𝒳) → Vec d → Vec d)
      (fun _ θ => θ)
      (fun k acc x θ =>
        sgdUpdate gradG γ (x 0) (acc (fun i : Fin k => x i.succ) θ)) m
  have hComp_meas : ∀ m : ℕ,
      Measurable (fun p : (Fin m → 𝒳) × Vec d => comp m p.1 p.2) := by
    intro m
    induction m with
    | zero =>
        simpa [comp] using measurable_snd
    | succ m ih =>
        have htail :
            Measurable (fun p : (Fin (m + 1) → 𝒳) × Vec d =>
              Prod.mk (fun i : Fin m => p.1 i.succ) p.2) := by
          exact ((measurable_pi_iff.mpr
            (fun i : Fin m => measurable_pi_apply i.succ)).comp measurable_fst).prodMk
              measurable_snd
        have hfirst :
            Measurable (fun p : (Fin (m + 1) → 𝒳) × Vec d => p.1 0) :=
          (measurable_pi_apply (0 : Fin (m + 1))).comp measurable_fst
        have hpair :
            Measurable (fun p : (Fin (m + 1) → 𝒳) × Vec d =>
              (comp m ((fun i : Fin m => p.1 i.succ)) p.2, p.1 0)) := by
          exact (ih.comp htail).prodMk hfirst
        have hres := hFstep.comp hpair
        simpa [comp] using hres
  have hD_succ : ∀ (m : ℕ) (a : ℕ → 𝒳) (θ : Vec d),
      (Nat.rec (motive := fun _ => Vec d → Vec d) id
        (fun k acc θ' => acc (sgdUpdate gradG γ (a k) θ')) (m + 1)) θ
        = sgdUpdate gradG γ (a 0)
            ((Nat.rec (motive := fun _ => Vec d → Vec d) id
              (fun k acc θ' => acc (sgdUpdate gradG γ (a (k + 1)) θ')) m) θ) := by
    intro m
    induction m with
    | zero =>
        intro a θ
        simp
    | succ m ih =>
        intro a θ
        change (Nat.rec (motive := fun _ => Vec d → Vec d) id
          (fun k acc θ' => acc (sgdUpdate gradG γ (a k) θ')) (m + 1))
            (sgdUpdate gradG γ (a (m + 1)) θ)
          = sgdUpdate gradG γ (a 0)
            ((Nat.rec (motive := fun _ => Vec d → Vec d) id
              (fun k acc θ' => acc (sgdUpdate gradG γ (a (k + 1)) θ')) (m + 1)) θ)
        rw [ih a (sgdUpdate gradG γ (a (m + 1)) θ)]
  have hComp_Nat : ∀ (m : ℕ) (a : ℕ → 𝒳) (θ : Vec d),
      comp m (fun i : Fin m => a i.1) θ =
        (Nat.rec (motive := fun _ => Vec d → Vec d) id
          (fun k acc θ' => acc (sgdUpdate gradG γ (a k) θ')) m) θ := by
    intro m
    induction m with
    | zero =>
        intro a θ
        simp [comp]
    | succ m ih =>
        intro a θ
        rw [hD_succ]
        simp only [comp, Fin.val_succ]
        change sgdUpdate gradG γ (a 0)
            (comp m (fun i : Fin m => a (i.1 + 1)) θ)
          = sgdUpdate gradG γ (a 0)
            ((Nat.rec (motive := fun _ => Vec d → Vec d) id
              (fun k acc θ' => acc (sgdUpdate gradG γ (a (k + 1)) θ')) m) θ)
        rw [ih (fun k : ℕ => a (k + 1)) θ]
  have hCm_Nat : ∀ (n : ℕ) (ω : Ω) (θ : Vec d),
      Cm n (ω, θ) =
        (Nat.rec (motive := fun _ => Vec d → Vec d) id
          (fun k acc θ' => acc (sgdUpdate gradG γ (Xm k ω) θ')) n) θ := by
    intro n
    induction n with
    | zero => intro ω θ; simp [Cm]
    | succ n ih =>
        intro ω θ
        simp only [Cm]
        exact ih ω (sgdUpdate gradG γ (Xm n ω) θ)
  have hLaw_step : ∀ n : ℕ,
      Measure.map
        (fun q : Ω × 𝒳 => sgdUpdate gradG γ q.2 (B n q.1))
        (μΩ.prod dataDist)
        = Measure.map (B (n + 1)) μΩ := by
    intro n
    let N := n + 1
    let TZ : Ω × 𝒳 → (Fin N → 𝒳) := fun q i =>
      if i.1 = 0 then q.2 else Xm (i.1 - 1) q.1
    have hTZ_meas : Measurable TZ := by
      refine measurable_pi_iff.mpr ?_
      intro i
      by_cases hi : i.1 = 0
      · have hfun : (fun q : Ω × 𝒳 => TZ q i) = Prod.snd := by
          funext q
          unfold TZ
          rw [if_pos hi]
        rw [hfun]
        exact measurable_snd
      · have hfun : (fun q : Ω × 𝒳 => TZ q i) = fun q => Xm (i.1 - 1) q.1 := by
          funext q
          unfold TZ
          rw [if_neg hi]
        rw [hfun]
        exact (hXm_meas (i.1 - 1)).comp measurable_fst
    have hmeasFinXm :
        Measurable (fun ω (k : Fin n) => Xm k.1 ω) := by
      exact measurable_pi_iff.mpr (fun k => hXm_meas k.1)
    have hEqFinXm :
        (fun ω (k : Fin n) => X k.1 ω)
          =ᵐ[μΩ]
        (fun ω (k : Fin n) => Xm k.1 ω) := by
      filter_upwards [hfin n] with ω hk
      funext k
      exact hk k.1 k.2
    have hXmTuple_law_n :
        Measure.map (fun ω (k : Fin n) => Xm k.1 ω) μΩ =
          Measure.pi (fun _ : Fin n => dataDist) := by
      rw [← Measure.map_congr hEqFinXm]
      exact hTupleFin_law n
    have hZ_law :
        Measure.map TZ (μΩ.prod dataDist) =
          Measure.pi (fun _ : Fin N => dataDist) := by
      symm
      refine Measure.pi_eq ?_
      intro t ht
      have hpi_meas : MeasurableSet (Set.univ.pi t) := by
        exact MeasurableSet.univ_pi ht
      rw [Measure.map_apply hTZ_meas hpi_meas]
      let A : Set Ω := {ω | ∀ k : Fin n, Xm k.1 ω ∈ t k.succ}
      have hpre : TZ ⁻¹' Set.univ.pi t = A ×ˢ t (0 : Fin N) := by
        ext q
        constructor
        · intro hq
          refine ⟨?_, ?_⟩
          · intro k
            simpa [TZ] using hq k.succ
          · simpa [TZ] using hq (0 : Fin N)
        · rintro ⟨hA, h0⟩ i
          by_cases hi : i.1 = 0
          · have hi0 : i = (0 : Fin N) := Fin.ext (by simpa using hi)
            have ht : t i = t (0 : Fin N) := congrArg t hi0
            rw [ht]
            have hTZi : TZ q i = q.2 := by
              unfold TZ
              exact if_pos hi
            rw [hTZi]
            intro _
            exact h0
          · let k : Fin n := ⟨i.1 - 1, by omega⟩
            have hik : i = k.succ := Fin.ext (by
              simp [k]
              omega)
            have ht : t i = t k.succ := congrArg t hik
            rw [ht]
            have hTZi : TZ q i = Xm (i.1 - 1) q.1 := by
              unfold TZ
              exact if_neg hi
            rw [hTZi]
            intro _
            exact hA k
      rw [hpre, Measure.prod_prod]
      have hset : MeasurableSet (Set.univ.pi fun k : Fin n => t k.succ) := by
        exact MeasurableSet.univ_pi (fun k => ht k.succ)
      have hApre : A = (fun ω (k : Fin n) => Xm k.1 ω) ⁻¹'
          Set.univ.pi (fun k : Fin n => t k.succ) := by
        ext ω
        simp [A]
      rw [hApre, ← Measure.map_apply hmeasFinXm hset, hXmTuple_law_n, Measure.pi_pi]
      rw [Fin.prod_univ_succ]
      exact mul_comm _ _
    let compN : (Fin N → 𝒳) → Vec d := fun x => comp N x θs
    have hcompN_meas : Measurable compN :=
      (hComp_meas N).comp (measurable_id.prodMk measurable_const)
    have hB_Cm_ae : (fun ω : Ω => B n ω) =ᵐ[μΩ]
        (fun ω : Ω => Cm n (ω, θs)) := by
      filter_upwards [hfin n] with ω hk
      exact (hBCx n ω θs).symm.trans (hQ n ω hk θs)
    have hB_Cm_prod :
        (fun q : Ω × 𝒳 => B n q.1) =ᵐ[μΩ.prod dataDist]
          (fun q : Ω × 𝒳 => Cm n (q.1, θs)) := by
      simpa [Function.comp_def] using
        (Measure.quasiMeasurePreserving_fst (μ := μΩ) (ν := dataDist)).ae_eq hB_Cm_ae
    have hAEfun :
        (fun q : Ω × 𝒳 => sgdUpdate gradG γ q.2 (B n q.1))
          =ᵐ[μΩ.prod dataDist]
        (fun q : Ω × 𝒳 => sgdUpdate gradG γ q.2 (Cm n (q.1, θs))) := by
      filter_upwards [hB_Cm_prod] with q hq
      rw [hq]
    have hZ_comp : ∀ q : Ω × 𝒳,
        compN (TZ q) = sgdUpdate gradG γ q.2 (Cm n (q.1, θs)) := by
      intro q
      change comp N (TZ q) θs = _
      simp only [comp]
      change sgdUpdate gradG γ (TZ q 0)
          (comp n (fun i : Fin n => TZ q i.succ) θs)
        = sgdUpdate gradG γ q.2 (Cm n (q.1, θs))
      have h0 : TZ q (0 : Fin N) = q.2 := by
        unfold TZ
        exact if_pos rfl
      have htail : (fun i : Fin n => TZ q i.succ) =
          (fun i : Fin n => Xm i.1 q.1) := by
        funext i
        unfold TZ
        have hne : (i.succ).1 ≠ 0 := by simp
        rw [if_neg hne]
      rw [h0, htail, hComp_Nat n (fun k => Xm k q.1) θs]
      rw [hCm_Nat n q.1 θs]
    have hLeft :
        Measure.map
            (fun q : Ω × 𝒳 => sgdUpdate gradG γ q.2 (B n q.1))
            (μΩ.prod dataDist)
          = Measure.map compN (Measure.pi (fun _ : Fin N => dataDist)) := by
      calc
        Measure.map (fun q : Ω × 𝒳 => sgdUpdate gradG γ q.2 (B n q.1))
            (μΩ.prod dataDist)
          = Measure.map
              (fun q : Ω × 𝒳 => sgdUpdate gradG γ q.2 (Cm n (q.1, θs)))
              (μΩ.prod dataDist) := Measure.map_congr hAEfun
        _ = Measure.map (fun q : Ω × 𝒳 => compN (TZ q)) (μΩ.prod dataDist) := by
              apply Measure.map_congr
              filter_upwards with q
              exact (hZ_comp q).symm
        _ = Measure.map compN (Measure.map TZ (μΩ.prod dataDist)) :=
              (Measure.map_map hcompN_meas hTZ_meas).symm
        _ = Measure.map compN (Measure.pi (fun _ : Fin N => dataDist)) := by
              rw [hZ_law]
    have hmeasTupleXmN :
        Measurable (fun ω (i : Fin N) => Xm i.1 ω) := by
      exact measurable_pi_iff.mpr (fun i => hXm_meas i.1)
    have hEqFinXmN :
        (fun ω (i : Fin N) => X i.1 ω)
          =ᵐ[μΩ]
        (fun ω (i : Fin N) => Xm i.1 ω) := by
      filter_upwards [hfin N] with ω hk
      funext i
      exact hk i.1 i.2
    have hXmTuple_law_N :
        Measure.map (fun ω (i : Fin N) => Xm i.1 ω) μΩ =
          Measure.pi (fun _ : Fin N => dataDist) := by
      rw [← Measure.map_congr hEqFinXmN]
      exact hTupleFin_law N
    have hX_comp : ∀ ω : Ω,
        B (n + 1) ω = compN (fun i : Fin N => X i.1 ω) := by
      intro ω
      exact (hComp_Nat N (fun k => X k ω) θs).symm
    have hRight :
        Measure.map (B (n + 1)) μΩ
          = Measure.map compN (Measure.pi (fun _ : Fin N => dataDist)) := by
      calc
        Measure.map (B (n + 1)) μΩ
          = Measure.map (fun ω => compN (fun i : Fin N => X i.1 ω)) μΩ := by
              apply Measure.map_congr
              filter_upwards with ω
              exact hX_comp ω
        _ = Measure.map (fun ω => compN (fun i : Fin N => Xm i.1 ω)) μΩ := by
              apply Measure.map_congr
              filter_upwards [hEqFinXmN] with ω hω
              exact congrArg compN hω
        _ = Measure.map compN
              (Measure.map (fun ω (i : Fin N) => Xm i.1 ω) μΩ) :=
              (Measure.map_map hcompN_meas hmeasTupleXmN).symm
        _ = Measure.map compN (Measure.pi (fun _ : Fin N => dataDist)) := by
              rw [hXmTuple_law_N]
    exact hLeft.trans hRight.symm
  let Blimm : Ω → Vec d := Classical.choose hBlim_meas
  have hBlimm_meas : Measurable Blimm := (Classical.choose_spec hBlim_meas).1
  have hBlim_eq : Blim =ᵐ[μΩ] Blimm := (Classical.choose_spec hBlim_meas).2
  let Yseq : ℕ → Ω × 𝒳 → Vec d :=
    fun n q => sgdUpdate gradG γ q.2 (B n q.1)
  let Ylim : Ω × 𝒳 → Vec d :=
    fun q => sgdUpdate gradG γ q.2 (Blim q.1)
  have hcontr_all : ∀ n : ℕ,
      AEMeasurable (Yseq n) (μΩ.prod dataDist) ∧
      AEMeasurable Ylim (μΩ.prod dataDist) ∧
      eLpNorm (fun q : Ω × 𝒳 => Yseq n q - Ylim q)
          (ENNReal.ofReal p) (μΩ.prod dataDist)
        ≤ ENNReal.ofReal r *
            eLpNorm (fun ω => B n ω - Blim ω) (ENNReal.ofReal p) μΩ := by
    intro n
    exact random_input_e_lp_norm_contraction_b0c8dd9e hd dataDist μΩ p r γ
      hp hr0 gradG hG_meas hcontract (B n) Blim (hB_meas n) hBlim_meas
  have hY_meas : ∀ n : ℕ, AEMeasurable (Yseq n) (μΩ.prod dataDist) :=
    fun n => (hcontr_all n).1
  have hYlim_meas : AEMeasurable Ylim (μΩ.prod dataDist) :=
    (hcontr_all 0).2.1
  have hc_le_one : ENNReal.ofReal r ≤ 1 := ENNReal.ofReal_le_one.mpr hr1.le
  have hconv_prod :
      Tendsto
        (fun n : ℕ =>
          eLpNorm (fun q : Ω × 𝒳 => Yseq n q - Ylim q)
            (ENNReal.ofReal p) (μΩ.prod dataDist))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hB_convθ ?_ ?_
    · intro n
      exact zero_le _
    · intro n
      calc
        eLpNorm (fun q : Ω × 𝒳 => Yseq n q - Ylim q)
            (ENNReal.ofReal p) (μΩ.prod dataDist)
          ≤ ENNReal.ofReal r *
              eLpNorm (fun ω => B n ω - Blim ω)
                (ENNReal.ofReal p) μΩ := (hcontr_all n).2.2
        _ ≤ (1 : ℝ≥0∞) * eLpNorm (fun ω => B n ω - Blim ω)
                (ENNReal.ofReal p) μΩ := by gcongr
        _ = _ := one_mul _
  haveI : IsFiniteMeasure
      (pushForwardStep dataDist gradG γ (Measure.map Blim μΩ)) := by
    rw [pushForwardStep]
    infer_instance
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hp0 : 0 < p := by linarith [hp]
  have hμ_int :
      Tendsto (fun n : ℕ => ∫ ω : Ω, f (B n ω) ∂μΩ) atTop
        (𝓝 (∫ ω : Ω, f (Blim ω) ∂μΩ)) :=
    e_lp_norm_tendsto_integral_bounded_continuous_f723b289
      hd μΩ p hp0 B Blim hB_meas hBlim_meas hB_convθ f
  have hprod_int :
      Tendsto
        (fun n : ℕ =>
          ∫ q : Ω × 𝒳, f (Yseq n q) ∂(μΩ.prod dataDist))
        atTop (𝓝 (∫ q : Ω × 𝒳, f (Ylim q) ∂(μΩ.prod dataDist))) :=
    e_lp_norm_tendsto_integral_bounded_continuous_f723b289
      hd (μΩ.prod dataDist) p hp0 Yseq Ylim hY_meas hYlim_meas hconv_prod f
  have hInt_eq : ∀ n : ℕ,
      ∫ q : Ω × 𝒳, f (Yseq n q) ∂(μΩ.prod dataDist)
        = ∫ ω : Ω, f (B (n + 1) ω) ∂μΩ := by
    intro n
    calc
      ∫ q : Ω × 𝒳, f (Yseq n q) ∂(μΩ.prod dataDist)
        = ∫ y : Vec d, f y ∂Measure.map (Yseq n) (μΩ.prod dataDist) :=
            (MeasureTheory.integral_map (hY_meas n)
              (f.continuous.aestronglyMeasurable)).symm
      _ = ∫ y : Vec d, f y ∂Measure.map (B (n + 1)) μΩ := by
            rw [hLaw_step n]
      _ = ∫ ω : Ω, f (B (n + 1) ω) ∂μΩ :=
            MeasureTheory.integral_map (hB_meas (n + 1))
              (f.continuous.aestronglyMeasurable)
  have hfun_eq :
      (fun n : ℕ => ∫ q : Ω × 𝒳, f (Yseq n q) ∂(μΩ.prod dataDist))
        = (fun n : ℕ => ∫ ω : Ω, f (B (n + 1) ω) ∂μΩ) :=
    funext hInt_eq
  rw [hfun_eq] at hprod_int
  have hμ_shift :
      Tendsto (fun n : ℕ => ∫ ω : Ω, f (B (n + 1) ω) ∂μΩ) atTop
        (𝓝 (∫ ω : Ω, f (Blim ω) ∂μΩ)) :=
    hμ_int.comp (tendsto_add_atTop_nat 1)
  have hlimits_eq :
      (∫ q : Ω × 𝒳, f (Ylim q) ∂(μΩ.prod dataDist))
        = ∫ ω : Ω, f (Blim ω) ∂μΩ :=
    tendsto_nhds_unique hprod_int hμ_shift
  have hRHS :
      ∫ y : Vec d, f y ∂Measure.map Blim μΩ
        = ∫ ω : Ω, f (Blim ω) ∂μΩ :=
    MeasureTheory.integral_map hBlim_meas f.continuous.aestronglyMeasurable
  have hprod_AE :
      (fun q : Ω × 𝒳 => Blim q.1) =ᵐ[μΩ.prod dataDist]
        (fun q : Ω × 𝒳 => Blimm q.1) := by
    simpa [Function.comp_def] using
      (Measure.quasiMeasurePreserving_fst (μ := μΩ) (ν := dataDist)).ae_eq hBlim_eq
  have hLHS :
      ∫ y : Vec d, f y ∂pushForwardStep dataDist gradG γ (Measure.map Blim μΩ)
        = ∫ q : Ω × 𝒳, f (Ylim q) ∂(μΩ.prod dataDist) := by
    change
      ∫ y : Vec d, f y ∂Measure.map
        (fun z : Vec d × 𝒳 => sgdUpdate gradG γ z.2 z.1)
        ((Measure.map Blim μΩ).prod dataDist)
        = ∫ q : Ω × 𝒳, f (Ylim q) ∂(μΩ.prod dataDist)
    calc
      ∫ y : Vec d, f y ∂Measure.map
          (fun z : Vec d × 𝒳 => sgdUpdate gradG γ z.2 z.1)
          ((Measure.map Blim μΩ).prod dataDist)
        = ∫ z : Vec d × 𝒳, f (sgdUpdate gradG γ z.2 z.1)
            ∂((Measure.map Blim μΩ).prod dataDist) :=
          MeasureTheory.integral_map hFstep.aemeasurable f.continuous.aestronglyMeasurable
      _ = ∫ z : Vec d × 𝒳, f (sgdUpdate gradG γ z.2 z.1)
            ∂((Measure.map Blimm μΩ).prod dataDist) := by
          rw [Measure.map_congr hBlim_eq]
      _ = ∫ z : Vec d × 𝒳, f (sgdUpdate gradG γ z.2 z.1)
            ∂Measure.map (Prod.map Blimm (fun x : 𝒳 => x))
              (μΩ.prod dataDist) := by
          rw [show (Measure.map Blimm μΩ).prod dataDist =
              Measure.map (Prod.map Blimm (fun x : 𝒳 => x)) (μΩ.prod dataDist) by
                simpa using
                  (Measure.map_prod_map μΩ dataDist hBlimm_meas measurable_id)]
      _ = ∫ q : Ω × 𝒳, f (sgdUpdate gradG γ q.2 (Blimm q.1))
            ∂(μΩ.prod dataDist) := by
          apply MeasureTheory.integral_map
          · exact (hBlimm_meas.prodMap measurable_id).aemeasurable
          · exact (f.continuous.measurable.comp hFstep).aestronglyMeasurable
      _ = ∫ q : Ω × 𝒳, f (sgdUpdate gradG γ q.2 (Blim q.1))
            ∂(μΩ.prod dataDist) := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [hprod_AE] with q hq
          rw [← hq]
      _ = ∫ q : Ω × 𝒳, f (Ylim q) ∂(μΩ.prod dataDist) := by
          rfl
  rw [hLHS, hRHS]
  exact hlimits_eq
  /- @proof-region region.target-node.session.43c6d212a07f1d65 end -/

end Statlib.Imported

