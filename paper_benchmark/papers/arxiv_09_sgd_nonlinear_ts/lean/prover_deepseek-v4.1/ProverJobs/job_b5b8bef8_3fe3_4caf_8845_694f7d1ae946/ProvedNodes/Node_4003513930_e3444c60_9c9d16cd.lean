import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_1235189610_1c750baa_d3333001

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
theorem backward_anchor_increment_bound_e3444c60 : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (T : 𝒳 → Vec d → Vec d)
    (hT_meas : Measurable (fun q : 𝒳 × Vec d => T q.1 q.2))
    (Y : ℕ → Ω → 𝒳)
    (hY_indep : iIndepFun Y μΩ)
    (hY_meas : ∀ k : ℕ, AEMeasurable (Y k) μΩ)
    (hY_law : ∀ k : ℕ, Measure.map (Y k) μΩ = ν)
    (p : ℝ) (hp : 1 < p)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h_contract : ∀ θ θ' : Vec d,
      eLpNorm (fun x : 𝒳 => T x θ - T x θ') (ENNReal.ofReal p) ν
        ≤ ENNReal.ofReal (r * ‖θ - θ'‖))
    (θbar : Vec d)
    (hanchor : eLpNorm (fun ω : Ω => T (Y 0 ω) θbar - θbar) (ENNReal.ofReal p) μΩ < ⊤),
    let B : ℕ → Ω → Vec d :=
      fun m ω =>
        (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
          (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) m) θbar;
    ∀ n : ℕ,
      MemLp (fun ω : Ω => B (n + 1) ω - B n ω) (ENNReal.ofReal p) μΩ ∧
      eLpNorm (fun ω : Ω => B (n + 1) ω - B n ω) (ENNReal.ofReal p) μΩ
        ≤ ENNReal.ofReal (r ^ n) *
          eLpNorm (fun ω : Ω => T (Y n ω) θbar - θbar) (ENNReal.ofReal p) μΩ ∧
      eLpNorm (fun ω : Ω => T (Y n ω) θbar - θbar) (ENNReal.ofReal p) μΩ
        = eLpNorm (fun ω : Ω => T (Y 0 ω) θbar - θbar) (ENNReal.ofReal p) μΩ ∧
      eLpNorm (fun ω : Ω => T (Y n ω) θbar - θbar) (ENNReal.ofReal p) μΩ < ⊤ := by
  /- @proof-region region.target-node.session.8ebec8d491834ee6 begin -/
  intro d hd 𝒳 hX Ω hΩ ν hν μΩ hμΩ T hT_meas Y hY_indep hY_meas hY_law
    p hp r hr0 hr1 h_contract θbar hanchor
  dsimp only
  intro n
  have hp_pos : 0 < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr (lt_trans zero_lt_one hp)
  have hp_zero : ENNReal.ofReal p ≠ 0 := hp_pos.ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpair_meas : Measurable (fun x : 𝒳 => (x, θbar)) := by
    measurability
  have hTθbar_meas : Measurable (fun x : 𝒳 => T x θbar) :=
    hT_meas.comp hpair_meas
  have hf_meas : Measurable (fun x : 𝒳 => T x θbar - θbar) :=
    hTθbar_meas.sub measurable_const
  have hnorm_eq (k : ℕ) :
      eLpNorm (fun ω : Ω => T (Y k ω) θbar - θbar) (ENNReal.ofReal p) μΩ
        = eLpNorm (fun x : 𝒳 => T x θbar - θbar) (ENNReal.ofReal p) ν := by
    have hmap := eLpNorm_map_measure (μ := μΩ) (p := ENNReal.ofReal p)
      (f := Y k) (g := fun x : 𝒳 => T x θbar - θbar)
      hf_meas.aestronglyMeasurable (hY_meas k)
    rw [hY_law k] at hmap
    exact hmap.symm
  let G : ℕ → ℕ → Ω → Vec d → Vec d :=
    fun j m ω =>
      (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
        (fun k ih => fun θ : Vec d => ih (T (Y (j + k) ω) θ)) m)
  have hG_prepend : ∀ (m j : ℕ) (ω : Ω) (θ : Vec d),
      T (Y j ω) (G (j + 1) m ω θ) = G j (m + 1) ω θ := by
    intro m
    induction m with
    | zero =>
      intro j ω θ
      rfl
    | succ m ih =>
      intro j ω θ
      change T (Y j ω) (G (j + 1) m ω (T (Y ((j + 1) + m) ω) θ))
        = G j (m + 1) ω (T (Y (j + (m + 1)) ω) θ)
      rw [ih j ω (T (Y ((j + 1) + m) ω) θ)]
      have hadd : (j + 1) + m = j + (m + 1) := by omega
      rw [hadd]
  let σ : ℕ → ℕ := fun k => if k < n then n - 1 - k else k
  have hσ_invol : Function.Involutive σ := by
    intro k
    by_cases hk : k < n
    · have hσk : σ k = n - 1 - k := by dsimp [σ]; rw [if_pos hk]
      have hlt : n - 1 - k < n := by omega
      rw [hσk]
      dsimp [σ]
      rw [if_pos hlt]
      omega
    · have hσk : σ k = k := by dsimp [σ]; rw [if_neg hk]
      rw [hσk]
      dsimp [σ]
      rw [if_neg hk]
  have hσ_bij : Function.Bijective σ := hσ_invol.bijective
  let Z : ℕ → Ω → 𝒳 := fun k => Y (σ k)
  have hZ_indep : iIndepFun Z μΩ :=
    (iIndepFun_precomp_of_bijective hσ_bij).mpr hY_indep
  have hZ_meas : ∀ k : ℕ, AEMeasurable (Z k) μΩ := fun k => hY_meas (σ k)
  have hZ_law : ∀ k : ℕ, Measure.map (Z k) μΩ = ν := fun k => hY_law (σ k)
  have hU_eq : ∀ (m : ℕ), m ≤ n → ∀ (ω : Ω) (z : Vec d),
      Nat.rec (motive := fun _ => Vec d) z (fun k ih => T (Z k ω) ih) m
        = G (n - m) m ω z := by
    intro m
    induction m with
    | zero =>
      intro hm ω z
      rfl
    | succ m ih =>
      intro hm ω z
      have hm_lt : m < n := by omega
      have hm_le : m ≤ n := by omega
      change T (Z m ω)
          (Nat.rec (motive := fun _ => Vec d) z (fun k ih => T (Z k ω) ih) m)
        = G (n - (m + 1)) (m + 1) ω z
      rw [ih hm_le ω z]
      have hZm : Z m = Y (n - (m + 1)) := by
        change Y (σ m) = Y (n - (m + 1))
        have hσm : σ m = n - (m + 1) := by
          dsimp [σ]
          rw [if_pos hm_lt]
          omega
        rw [hσm]
      have hnm : n - m = n - (m + 1) + 1 := by omega
      rw [hZm, hnm]
      exact hG_prepend m (n - (m + 1)) ω z
  have hdet : ∀ z : Vec d,
      eLpNorm (fun ω : Ω => G 0 n ω z - G 0 n ω θbar)
          (ENNReal.ofReal p) μΩ
        ≤ ENNReal.ofReal (r ^ n * ‖z - θbar‖) := by
    intro z
    have hiter := iterated_contraction_1c750baa hd ν μΩ T hT_meas Z
      hZ_indep hZ_meas hZ_law p hp r hr0 h_contract n z θbar
    simpa [hU_eq n le_rfl] using hiter
  let s : Finset ℕ := Finset.range (n + 1)
  let e : Option (Fin n) → ↥s
    | none => ⟨n, by simp [s]⟩
    | some i => ⟨i.1, by simp [s]⟩
  have he_inj : Function.Injective e := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some i =>
        have hval : n = i.1 := congrArg Subtype.val hxy
        omega
    | some i =>
      cases y with
      | none =>
        have hval : i.1 = n := congrArg Subtype.val hxy
        omega
      | some j =>
        have hij : i.1 = j.1 := congrArg Subtype.val hxy
        congr 1
        exact Fin.ext hij
  have he_surj : Function.Surjective e := by
    intro i
    have hi_lt : (i : ℕ) < n + 1 := Finset.mem_range.mp i.2
    have hi_le : (i : ℕ) ≤ n := by omega
    rcases Nat.lt_or_eq_of_le hi_le with hlt | heq
    · refine ⟨some ⟨i.1, hlt⟩, ?_⟩
      apply Subtype.ext
      rfl
    · refine ⟨none, ?_⟩
      apply Subtype.ext
      simpa [e] using heq.symm
  have he_bij : Function.Bijective e := ⟨he_inj, he_surj⟩
  let Zc : Option (Fin n) → Ω → 𝒳
    | none => Y n
    | some i => Y i.1
  have hZc_indep : iIndepFun Zc μΩ := by
    have h_sub := (iIndepFun_iff_finset.mp hY_indep) s
    have h_pre := (iIndepFun_precomp_of_bijective
      (f := fun i : ↥s => Y (i : ℕ)) he_bij).mpr h_sub
    have hfun : (fun o : Option (Fin n) => Y (e o : ℕ)) = Zc := by
      funext o
      cases o <;> rfl
    rw [hfun] at h_pre
    exact h_pre
  let Q : Ω → (Option (Fin n) → 𝒳) := fun ω o => Zc o ω
  have hQ_map : Measure.map Q μΩ
      = Measure.pi (fun _ : Option (Fin n) => ν) := by
    have h_eq := (iIndepFun_iff_map_fun_eq_pi_map
      (μ := μΩ) (f := Zc)
      (fun o : Option (Fin n) => by
        cases o with
        | none => exact hY_meas n
        | some i => exact hY_meas i.1)).mp hZc_indep
    have hlaw : ∀ o : Option (Fin n), Measure.map (Zc o) μΩ = ν := by
      intro o
      cases o with
      | none => exact hY_law n
      | some i => exact hY_law i.1
    simpa [Q, hlaw] using h_eq
  let coord : (Option (Fin n) → 𝒳) → ℕ → 𝒳 :=
    fun v k => if h : k < n then v (some ⟨k, h⟩) else v none
  let Cpart : ℕ → (Option (Fin n) → 𝒳) → Vec d → Vec d :=
    fun m v =>
      Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
        (fun k ih => fun θ : Vec d => ih (T (coord v k) θ)) m
  let Copt : (Option (Fin n) → 𝒳) → Vec d → Vec d := Cpart n
  have hCopt_iter : ∀ (v : Option (Fin n) → 𝒳) (ω : Ω) (m : ℕ), m ≤ n →
      (∀ k : ℕ, k < m → coord v k = Y k ω) →
      (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
        (fun k ih => fun θ : Vec d => ih (T (coord v k) θ)) m)
      = (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
        (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) m) := by
    intro v ω m
    induction m with
    | zero =>
      intro hm hv
      rfl
    | succ m ih =>
      intro hm hv
      have hm_lt : m < n := by omega
      have hm_le : m ≤ n := by omega
      have hcoord : coord v m = Y m ω := hv m (Nat.lt_succ_self m)
      have hv' : ∀ k : ℕ, k < m → coord v k = Y k ω := by
        intro k hk
        exact hv k (by omega)
      calc
        (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
            (fun k ih => fun θ : Vec d => ih (T (coord v k) θ)) (m + 1))
            = (fun θ : Vec d =>
                (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
                  (fun k ih => fun θ : Vec d => ih (T (coord v k) θ)) m)
                  (T (coord v m) θ)) := rfl
        _ = (fun θ : Vec d =>
                (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
                  (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) m)
                  (T (Y m ω) θ)) := by
              rw [ih hm_le hv', hcoord]
        _ = (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
            (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) (m + 1)) := rfl
  have hCopt_eq : ∀ (ω : Ω) (θ : Vec d), Copt (Q ω) θ = G 0 n ω θ := by
    intro ω θ
    have hv : ∀ k : ℕ, k < n → coord (Q ω) k = Y k ω := by
      intro k hk
      dsimp [coord]
      rw [dif_pos hk]
    simpa [Copt, G, Nat.zero_add] using
      congrFun (hCopt_iter (Q ω) ω n le_rfl hv) θ
  let F : (Option (Fin n) → 𝒳) → Vec d :=
    fun v => Copt v (T (v none) θbar) - Copt v θbar
  have hF_Q : ∀ ω : Ω,
      F (Q ω) = G 0 n ω (T (Y n ω) θbar) - G 0 n ω θbar := by
    intro ω
    dsimp [F, Q, Zc]
    rw [hCopt_eq ω (T (Y n ω) θbar), hCopt_eq ω θbar]
  have hQ_aemeas : AEMeasurable Q μΩ := by
    rw [aemeasurable_pi_iff]
    intro o
    cases o with
    | none => simpa [Q, Zc] using hY_meas n
    | some i => simpa [Q, Zc] using hY_meas i.1
  have hcoord_meas : ∀ k : ℕ,
      Measurable (fun v : Option (Fin n) → 𝒳 => coord v k) := by
    intro k
    dsimp [coord]
    split_ifs with hk
    · exact measurable_pi_apply (some (⟨k, hk⟩ : Fin n))
    · exact measurable_pi_apply none
  have hCpart_meas : ∀ m : ℕ,
      Measurable (fun p : (Option (Fin n) → 𝒳) × Vec d => Cpart m p.1 p.2) := by
    intro m
    induction m with
    | zero =>
      simpa [Cpart] using measurable_snd
    | succ m ih =>
      have hcoord_pair : Measurable
          (fun p : (Option (Fin n) → 𝒳) × Vec d => coord p.1 m) :=
        (hcoord_meas m).comp measurable_fst
      have harg : Measurable
          (fun p : (Option (Fin n) → 𝒳) × Vec d => (coord p.1 m, p.2)) := by
        measurability
      have hstep : Measurable
          (fun p : (Option (Fin n) → 𝒳) × Vec d => T (coord p.1 m) p.2) :=
        hT_meas.comp harg
      have hmk : Measurable
          (fun p : (Option (Fin n) → 𝒳) × Vec d =>
            (p.1, T (coord p.1 m) p.2)) := by
        measurability
      simpa [Cpart] using ih.comp hmk
  have hCopt_meas :
      Measurable (fun p : (Option (Fin n) → 𝒳) × Vec d => Copt p.1 p.2) := by
    simpa [Copt] using hCpart_meas n
  have hevalnone : Measurable (fun v : Option (Fin n) → 𝒳 => v none) :=
    measurable_pi_apply none
  have hTnone : Measurable
      (fun v : Option (Fin n) → 𝒳 => T (v none) θbar) := by
    have hpairv : Measurable
        (fun v : Option (Fin n) → 𝒳 => (v none, θbar)) := by
      measurability
    exact hT_meas.comp hpairv
  have hF_meas : Measurable F := by
    dsimp [F]
    have hmk1 : Measurable
        (fun v : Option (Fin n) → 𝒳 => (v, T (v none) θbar)) := by
      measurability
    have hmk2 : Measurable
        (fun v : Option (Fin n) → 𝒳 => (v, θbar)) := by
      measurability
    exact (hCopt_meas.comp hmk1).sub (hCopt_meas.comp hmk2)
  let spast : Finset ℕ := Finset.range n
  let efin : Fin n → ↥spast := fun i => ⟨i.1, by simp [spast]⟩
  have hefin_bij : Function.Bijective efin := by
    constructor
    · intro i j hij
      exact Fin.ext (congrArg Subtype.val hij)
    · intro i
      exact ⟨⟨i.1, Finset.mem_range.mp i.2⟩, by apply Subtype.ext; rfl⟩
  let Pseq : Fin n → Ω → 𝒳 := fun i ω => Y i.1 ω
  let Ppast : Ω → (Fin n → 𝒳) := fun ω i => Pseq i ω
  have hPpast_map : Measure.map Ppast μΩ = Measure.pi (fun _ : Fin n => ν) := by
    have h_sub := (iIndepFun_iff_finset.mp hY_indep) spast
    have h_indep : iIndepFun Pseq μΩ := by
      have h_pre := (iIndepFun_precomp_of_bijective
        (f := fun i : ↥spast => Y (i : ℕ)) hefin_bij).mpr h_sub
      have hfun : (fun i : Fin n => Y (efin i : ℕ)) = Pseq := by
        funext i ω
        rfl
      rw [hfun] at h_pre
      exact h_pre
    have h_eq := (iIndepFun_iff_map_fun_eq_pi_map
      (μ := μΩ) (f := Pseq)
      (fun i : Fin n => hY_meas i.1)).mp h_indep
    have hlaw : ∀ i : Fin n, Measure.map (Pseq i) μΩ = ν := by
      intro i
      exact hY_law i.1
    simpa [Ppast, hlaw] using h_eq
  have hp_pos_real : 0 < p := lt_trans zero_lt_one hp
  have hp_nonneg_real : 0 ≤ p := le_of_lt hp_pos_real
  have hraw : ∀ z : Vec d,
      ∫⁻ ω : Ω, ‖G 0 n ω z - G 0 n ω θbar‖ₑ ^ p ∂μΩ
        ≤ ENNReal.ofReal ((r ^ n * ‖z - θbar‖) ^ p) := by
    intro z
    have hdet' : eLpNorm' (fun ω : Ω => G 0 n ω z - G 0 n ω θbar) p μΩ
        ≤ ENNReal.ofReal (r ^ n * ‖z - θbar‖) := by
      have hEL := eLpNorm_eq_eLpNorm'
        (f := fun ω : Ω => G 0 n ω z - G 0 n ω θbar)
        (μ := μΩ) hp_zero hp_top
      rw [ENNReal.toReal_ofReal hp_nonneg_real] at hEL
      rw [← hEL]
      exact hdet z
    have hpow := ENNReal.rpow_le_rpow hdet' hp_nonneg_real
    have hA : 0 ≤ r ^ n * ‖z - θbar‖ :=
      mul_nonneg (pow_nonneg hr0 n) (norm_nonneg _)
    calc
      ∫⁻ ω : Ω, ‖G 0 n ω z - G 0 n ω θbar‖ₑ ^ p ∂μΩ
          = eLpNorm' (fun ω : Ω => G 0 n ω z - G 0 n ω θbar) p μΩ ^ p := by
            exact lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := μΩ)
              (f := fun ω : Ω => G 0 n ω z - G 0 n ω θbar) hp_pos_real
      _ ≤ ENNReal.ofReal (r ^ n * ‖z - θbar‖) ^ p := hpow
      _ = ENNReal.ofReal ((r ^ n * ‖z - θbar‖) ^ p) :=
            ENNReal.ofReal_rpow_of_nonneg hA hp_nonneg_real
  let E := MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin n) => 𝒳)
  have hE_none : ∀ (past : Fin n → 𝒳) (x : 𝒳),
      (E.symm (past, x)) none = x := by
    intro past x
    exact congrArg Prod.snd (E.apply_symm_apply (past, x))
  have hE_some : ∀ (past : Fin n → 𝒳) (x : 𝒳) (i : Fin n),
      (E.symm (past, x)) (some i) = past i := by
    intro past x i
    exact congrFun (congrArg Prod.fst (E.apply_symm_apply (past, x))) i
  have hF_E : ∀ (x : 𝒳) (ω : Ω),
      F (E.symm (Ppast ω, x)) = G 0 n ω (T x θbar) - G 0 n ω θbar := by
    intro x ω
    have hv : ∀ k : ℕ, k < n → coord (E.symm (Ppast ω, x)) k = Y k ω := by
      intro k hk
      dsimp [coord]
      rw [dif_pos hk]
      have hsome := hE_some (Ppast ω) x ⟨k, hk⟩
      simpa [Ppast, Pseq] using hsome
    have hC : Copt (E.symm (Ppast ω, x)) = G 0 n ω := by
      funext θ
      simpa [Copt, G, Nat.zero_add] using
        congrFun (hCopt_iter (E.symm (Ppast ω, x)) ω n le_rfl hv) θ
    dsimp [F]
    rw [hE_none, hC]
  have hPpast_aemeas : AEMeasurable Ppast μΩ := by
    rw [aemeasurable_pi_iff]
    intro i
    simpa [Ppast, Pseq] using hY_meas i.1
  have hFpow_meas : Measurable (fun v : Option (Fin n) → 𝒳 => ‖F v‖ₑ ^ p) := by
    dsimp [F]
    measurability
  let H : (Fin n → 𝒳) → 𝒳 → ENNReal :=
    fun past x => ‖F (E.symm (past, x))‖ₑ ^ p
  have hH_pair_meas :
      Measurable (fun pair : (Fin n → 𝒳) × 𝒳 => H pair.1 pair.2) := by
    dsimp [H]
    exact hFpow_meas.comp E.symm.measurable
  have hHfixed_meas : ∀ x : 𝒳,
      Measurable (fun past : Fin n → 𝒳 => H past x) := by
    intro x
    have hpairx : Measurable (fun past : Fin n → 𝒳 => (past, x)) := by
      measurability
    dsimp [H]
    exact hFpow_meas.comp (E.symm.measurable.comp hpairx)
  have hinner : ∀ x : 𝒳,
      ∫⁻ past : Fin n → 𝒳, H past x ∂(Measure.pi (fun _ : Fin n => ν))
        = ∫⁻ ω : Ω,
            ‖G 0 n ω (T x θbar) - G 0 n ω θbar‖ₑ ^ p ∂μΩ := by
    intro x
    have hmapint := lintegral_map' (μ := μΩ) (g := Ppast)
      (f := fun past : Fin n → 𝒳 => H past x)
      (hHfixed_meas x).aemeasurable hPpast_aemeas
    rw [hPpast_map] at hmapint
    have hfun : (fun ω : Ω => H (Ppast ω) x)
        = (fun ω : Ω => ‖G 0 n ω (T x θbar) - G 0 n ω θbar‖ₑ ^ p) := by
      funext ω
      dsimp [H]
      rw [hF_E x ω]
    rw [hfun] at hmapint
    exact hmapint
  have hpi : Measure.map E.symm
        ((Measure.pi (fun _ : Fin n => ν)).prod ν)
      = Measure.pi (fun _ : Option (Fin n) => ν) := by
    simpa [E] using
      (Measure.pi_map_piOptionEquivProd
        (μ := fun _ : Option (Fin n) => ν))
  have hI_D_eq :
      ∫⁻ ω : Ω,
          ‖G 0 n ω (T (Y n ω) θbar) - G 0 n ω θbar‖ₑ ^ p ∂μΩ
        = ∫⁻ x : 𝒳, ∫⁻ ω : Ω,
            ‖G 0 n ω (T x θbar) - G 0 n ω θbar‖ₑ ^ p ∂μΩ ∂ν := by
    have h1 := lintegral_map' (μ := μΩ) (g := Q)
      (f := fun v : Option (Fin n) → 𝒳 => ‖F v‖ₑ ^ p)
      hFpow_meas.aemeasurable hQ_aemeas
    have hleft : (fun ω : Ω => ‖F (Q ω)‖ₑ ^ p)
        = (fun ω : Ω =>
            ‖G 0 n ω (T (Y n ω) θbar) - G 0 n ω θbar‖ₑ ^ p) := by
      funext ω
      rw [hF_Q ω]
    rw [← hleft]
    rw [← h1]
    rw [hQ_map]
    rw [← hpi]
    rw [lintegral_map' (μ := (Measure.pi (fun _ : Fin n => ν)).prod ν)
      (g := E.symm) (f := fun v : Option (Fin n) → 𝒳 => ‖F v‖ₑ ^ p)
      hFpow_meas.aemeasurable E.symm.measurable.aemeasurable]
    change ∫⁻ pair : (Fin n → 𝒳) × 𝒳, H pair.1 pair.2
        ∂(Measure.pi (fun _ : Fin n => ν)).prod ν = _
    rw [lintegral_prod
      (fun pair : (Fin n → 𝒳) × 𝒳 => H pair.1 pair.2)
      hH_pair_meas.aemeasurable]
    rw [lintegral_lintegral_swap
      (f := fun past : Fin n → 𝒳 => fun x : 𝒳 => H past x)
      hH_pair_meas.aemeasurable]
    congr 1
    funext x
    exact hinner x
  have hscalarA_meas :
      Measurable (fun x : 𝒳 => ‖T x θbar - θbar‖ₑ ^ p) := by
    measurability
  have hA_raw_eq :
      ∫⁻ x : 𝒳, ‖T x θbar - θbar‖ₑ ^ p ∂ν
        = ∫⁻ ω : Ω, ‖T (Y n ω) θbar - θbar‖ₑ ^ p ∂μΩ := by
    have hmap := lintegral_map' (μ := μΩ) (g := Y n)
      (f := fun x : 𝒳 => ‖T x θbar - θbar‖ₑ ^ p)
      hscalarA_meas.aemeasurable (hY_meas n)
    rw [hY_law n] at hmap
    exact hmap
  have hra : 0 ≤ r ^ n := pow_nonneg hr0 n
  have hintegrand : ∀ x : 𝒳,
      ENNReal.ofReal ((r ^ n * ‖T x θbar - θbar‖) ^ p)
        = ENNReal.ofReal (r ^ n) ^ p * ‖T x θbar - θbar‖ₑ ^ p := by
    intro x
    have ha0 : 0 ≤ ‖T x θbar - θbar‖ := norm_nonneg _
    calc
      ENNReal.ofReal ((r ^ n * ‖T x θbar - θbar‖) ^ p)
          = ENNReal.ofReal ((r ^ n) ^ p * ‖T x θbar - θbar‖ ^ p) := by
              rw [Real.mul_rpow hra ha0]
      _ = ENNReal.ofReal ((r ^ n) ^ p) *
            ENNReal.ofReal (‖T x θbar - θbar‖ ^ p) :=
              ENNReal.ofReal_mul (Real.rpow_nonneg hra p)
      _ = ENNReal.ofReal (r ^ n) ^ p * ENNReal.ofReal ‖T x θbar - θbar‖ ^ p := by
              rw [ENNReal.ofReal_rpow_of_nonneg hra hp_nonneg_real,
                ENNReal.ofReal_rpow_of_nonneg ha0 hp_nonneg_real]
      _ = ENNReal.ofReal (r ^ n) ^ p * ‖T x θbar - θbar‖ₑ ^ p := by
            rw [ofReal_norm]
  have hD_raw_le :
      ∫⁻ ω : Ω,
          ‖G 0 n ω (T (Y n ω) θbar) - G 0 n ω θbar‖ₑ ^ p ∂μΩ
        ≤ ENNReal.ofReal (r ^ n) ^ p *
            ∫⁻ ω : Ω, ‖T (Y n ω) θbar - θbar‖ₑ ^ p ∂μΩ := by
    calc
      ∫⁻ ω : Ω,
          ‖G 0 n ω (T (Y n ω) θbar) - G 0 n ω θbar‖ₑ ^ p ∂μΩ
          = ∫⁻ x : 𝒳, ∫⁻ ω : Ω,
              ‖G 0 n ω (T x θbar) - G 0 n ω θbar‖ₑ ^ p ∂μΩ ∂ν := hI_D_eq
      _ ≤ ∫⁻ x : 𝒳,
            ENNReal.ofReal ((r ^ n * ‖T x θbar - θbar‖) ^ p) ∂ν := by
            apply lintegral_mono
            intro x
            exact hraw (T x θbar)
      _ = ∫⁻ x : 𝒳,
            ENNReal.ofReal (r ^ n) ^ p * ‖T x θbar - θbar‖ₑ ^ p ∂ν := by
            apply lintegral_congr
            intro x
            exact hintegrand x
      _ = ENNReal.ofReal (r ^ n) ^ p *
            ∫⁻ x : 𝒳, ‖T x θbar - θbar‖ₑ ^ p ∂ν := by
            rw [lintegral_const_mul _ hscalarA_meas]
      _ = ENNReal.ofReal (r ^ n) ^ p *
            ∫⁻ ω : Ω, ‖T (Y n ω) θbar - θbar‖ₑ ^ p ∂μΩ := by
            rw [hA_raw_eq]
  have hG_zero_add : ∀ (ω : Ω) (m : ℕ),
      (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
        (fun k ih => fun θ : Vec d => ih (T (Y (0 + k) ω) θ)) m)
      = (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
        (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) m) := by
    intro ω m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hY0m : Y (0 + m) = Y m := by rw [Nat.zero_add]
      calc
        (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
            (fun k ih => fun θ : Vec d => ih (T (Y (0 + k) ω) θ)) (m + 1))
            = (fun θ : Vec d =>
                (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
                  (fun k ih => fun θ : Vec d => ih (T (Y (0 + k) ω) θ)) m)
                  (T (Y (0 + m) ω) θ)) := rfl
        _ = (fun θ : Vec d =>
                (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
                  (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) m)
                  (T (Y m ω) θ)) := by
              rw [ih, hY0m]
        _ = (Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
            (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) (m + 1)) := rfl
  have hD_repr :
      (fun ω : Ω =>
        Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
            (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) n
            (T (Y n ω) θbar) -
          Nat.rec (motive := fun _ => Vec d → Vec d) (fun θ : Vec d => θ)
            (fun k ih => fun θ : Vec d => ih (T (Y k ω) θ)) n θbar)
      = (fun ω : Ω => G 0 n ω (T (Y n ω) θbar) - G 0 n ω θbar) := by
    funext ω
    rw [← hG_zero_add ω n]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hD_repr]
    have hAE_FQ : AEMeasurable (fun ω : Ω => F (Q ω)) μΩ :=
      hF_meas.comp_aemeasurable hQ_aemeas
    have hAE : AEStronglyMeasurable
        (fun ω : Ω => G 0 n ω (T (Y n ω) θbar) - G 0 n ω θbar) μΩ := by
      have hfun : (fun ω : Ω => F (Q ω))
          = (fun ω : Ω => G 0 n ω (T (Y n ω) θbar) - G 0 n ω θbar) := by
        funext ω
        exact hF_Q ω
      rw [← hfun]
      exact hAE_FQ.aestronglyMeasurable
    have hA_eLp_fin :
        eLpNorm (fun ω : Ω => T (Y n ω) θbar - θbar)
          (ENNReal.ofReal p) μΩ < ⊤ := by
      rw [hnorm_eq n, ← hnorm_eq 0]
      exact hanchor
    have hA_raw_fin :
        ∫⁻ ω : Ω, ‖T (Y n ω) θbar - θbar‖ₑ ^ p ∂μΩ < ⊤ := by
      have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (μ := μΩ)
        (f := fun ω : Ω => T (Y n ω) θbar - θbar)
        hp_zero hp_top hA_eLp_fin
      simpa [ENNReal.toReal_ofReal hp_nonneg_real] using hfin
    have hc_fin : ENNReal.ofReal (r ^ n) ^ p < ⊤ := by
      rw [ENNReal.ofReal_rpow_of_nonneg hra hp_nonneg_real]
      exact ENNReal.ofReal_lt_top
    have hD_raw_fin :
        ∫⁻ ω : Ω,
          ‖G 0 n ω (T (Y n ω) θbar) - G 0 n ω θbar‖ₑ ^ p ∂μΩ < ⊤ := by
      exact lt_of_le_of_lt hD_raw_le (ENNReal.mul_lt_top hc_fin hA_raw_fin)
    refine ⟨hAE, ?_⟩
    exact (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp_zero hp_top).mpr (by
      simpa [ENNReal.toReal_ofReal hp_nonneg_real] using hD_raw_fin)
  · rw [hD_repr]
    have hEL_D :
        eLpNorm (fun ω : Ω =>
            G 0 n ω (T (Y n ω) θbar) - G 0 n ω θbar)
          (ENNReal.ofReal p) μΩ
          = (∫⁻ ω : Ω,
              ‖G 0 n ω (T (Y n ω) θbar) - G 0 n ω θbar‖ₑ ^ p ∂μΩ) ^
                (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm hp_zero hp_top]
      rw [ENNReal.toReal_ofReal hp_nonneg_real]
    have hEL_A :
        eLpNorm (fun ω : Ω => T (Y n ω) θbar - θbar)
          (ENNReal.ofReal p) μΩ
          = (∫⁻ ω : Ω,
              ‖T (Y n ω) θbar - θbar‖ₑ ^ p ∂μΩ) ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm hp_zero hp_top]
      rw [ENNReal.toReal_ofReal hp_nonneg_real]
    rw [hEL_D, hEL_A]
    have hinv_nonneg : 0 ≤ 1 / p := one_div_nonneg.mpr hp_nonneg_real
    calc
      (∫⁻ ω : Ω,
          ‖G 0 n ω (T (Y n ω) θbar) - G 0 n ω θbar‖ₑ ^ p ∂μΩ) ^ (1 / p)
          ≤ (ENNReal.ofReal (r ^ n) ^ p *
              ∫⁻ ω : Ω, ‖T (Y n ω) θbar - θbar‖ₑ ^ p ∂μΩ) ^ (1 / p) :=
                ENNReal.rpow_le_rpow hD_raw_le hinv_nonneg
      _ = ENNReal.ofReal (r ^ n) *
            (∫⁻ ω : Ω, ‖T (Y n ω) θbar - θbar‖ₑ ^ p ∂μΩ) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hinv_nonneg]
            have hc : (ENNReal.ofReal (r ^ n) ^ p) ^ (1 / p)
                = ENNReal.ofReal (r ^ n) := by
              rw [← ENNReal.rpow_mul]
              have hp_ne : p ≠ 0 := ne_of_gt hp_pos_real
              have h1 : p * (1 / p) = 1 := by field_simp
              rw [h1, ENNReal.rpow_one]
            rw [hc]
  · exact (hnorm_eq n).trans (hnorm_eq 0).symm
  · rw [hnorm_eq n, ← hnorm_eq 0]
    exact hanchor
  /- @proof-region region.target-node.session.8ebec8d491834ee6 end -/

end Statlib.Imported

