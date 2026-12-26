import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base

namespace PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem transposition_excluded_vector_integral_b320265b : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (X Y : Fin n → Ω → Fin d → ℝ)
    (hX : ∀ s : Fin n, Measurable (X s))
    (hY : ∀ s : Fin n, Measurable (Y s))
    (π : Fin n → Fin n → Ω → Equiv.Perm (Fin n))
    (hπ_meas : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n)),
      MeasurableSet {ω : Ω | π r i ω = τ})
    (hπ_unif : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n)),
      μ {ω : Ω | π r i ω = τ} =
        if τ r = i then ((Nat.factorial (n - 1) : ℝ≥0∞))⁻¹ else 0)
    (hπ_indep : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n))
      (B : Set (Fin n → (Fin d → ℝ) × (Fin d → ℝ))),
      MeasurableSet B →
      μ ({ω : Ω | π r i ω = τ} ∩
          {ω : Ω | (fun s : Fin n => (X s ω, Y s ω)) ∈ B}) =
        μ {ω : Ω | π r i ω = τ} *
          μ {ω : Ω | (fun s : Fin n => (X s ω, Y s ω)) ∈ B})
    (r i j : Fin n)
    (F : (Fin d → ℝ) → ℝ) (hF_meas : Measurable F)
    (hF_bdd : ∃ C : ℝ, ∀ x : Fin d → ℝ, |F x| ≤ C),
    (∫ ω : Ω,
      F (∑ s : Fin n,
        if s < r then X (π r j ω s) ω
        else if r < s then Y (π r j ω s) ω
        else 0) ∂μ)
      =
    (∫ ω : Ω,
      F (∑ s : Fin n,
        if s < r then X (Equiv.swap i j (π r i ω s)) ω
        else if r < s then Y (Equiv.swap i j (π r i ω s)) ω
        else 0) ∂μ) := by
  /- @proof-region region.target-node.session.4d70ec5217988a86 begin -/
  intro Ω _ μ _ n d hn hd X Y hX hY π hπ_meas hπ_unif hπ_indep r i j F hF_meas hF_bdd
  let Wvec : Ω → (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) :=
    fun ω s => (X s ω, Y s ω)
  let Zbar : Equiv.Perm (Fin n) →
      (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) → Fin d → ℝ :=
    fun τ w =>
      ∑ s : Fin n,
        if s < r then (w (τ s)).1
        else if r < s then (w (τ s)).2
        else 0
  let Z : Equiv.Perm (Fin n) → Ω → Fin d → ℝ := fun τ ω => Zbar τ (Wvec ω)
  have hWvec_meas : Measurable Wvec := by
    rw [measurable_pi_iff]
    intro s
    exact Measurable.prod (f := fun ω : Ω => (X s ω, Y s ω)) (hX s) (hY s)
  have hZbar_meas : ∀ τ : Equiv.Perm (Fin n), Measurable (Zbar τ) := by
    intro τ
    rw [measurable_pi_iff]
    intro k
    let term : Fin n → (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) → ℝ :=
      fun s w =>
        if s < r then (w (τ s)).1 k
        else if r < s then (w (τ s)).2 k
        else 0
    have hterm : ∀ s : Fin n, Measurable (term s) := by
      intro s
      by_cases hsr : s < r
      · simp only [term, if_pos hsr]
        have hfst : Measurable
            (fun w : Fin n → (Fin d → ℝ) × (Fin d → ℝ) => (w (τ s)).1) :=
          measurable_fst.comp (measurable_pi_apply (τ s))
        exact (measurable_pi_iff.mp hfst) k
      · by_cases hrs : r < s
        · simp only [term, if_neg hsr, if_pos hrs]
          have hsnd : Measurable
              (fun w : Fin n → (Fin d → ℝ) × (Fin d → ℝ) => (w (τ s)).2) :=
            measurable_snd.comp (measurable_pi_apply (τ s))
          exact (measurable_pi_iff.mp hsnd) k
        · simp only [term, if_neg hsr, if_neg hrs]
          exact measurable_const
    have hsum : Measurable
        (fun w : Fin n → (Fin d → ℝ) × (Fin d → ℝ) => ∑ s : Fin n, term s w) := by
      classical
      have hall : ∀ t : Finset (Fin n),
          Measurable (fun w : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
            t.sum (fun s => term s w)) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa using measurable_const
        | insert a t ha ih =>
            simpa [Finset.sum_insert ha] using (hterm a).add ih
      simpa using hall Finset.univ
    have heq : (fun w : Fin n → (Fin d → ℝ) × (Fin d → ℝ) => Zbar τ w k) =
        (fun w => ∑ s : Fin n, term s w) := by
      funext w
      change (∑ s : Fin n,
        if s < r then (w (τ s)).1
        else if r < s then (w (τ s)).2
        else 0) k = ∑ s : Fin n, term s w
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl ?_
      intro s _
      by_cases hs : s < r
      · simp [term, hs]
      · by_cases hr : r < s
        · simp [term, hs, hr]
        · simp [term, hs, hr]
    rw [heq]
    exact hsum
  have hZ_meas : ∀ τ : Equiv.Perm (Fin n), Measurable (Z τ) := by
    intro τ
    exact (hZbar_meas τ).comp hWvec_meas
  obtain ⟨C, hC⟩ := hF_bdd
  have hFτ_int : ∀ τ : Equiv.Perm (Fin n),
      Integrable (fun ω => F (Z τ ω)) μ := by
    intro τ
    refine MeasureTheory.Integrable.of_bound ?_ C ?_
    · exact (hF_meas.comp (hZ_meas τ)).aestronglyMeasurable
    · filter_upwards with ω
      simpa [Real.norm_eq_abs] using hC (Z τ ω)
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let c : ℝ := ((Nat.factorial (n - 1) : ℝ))⁻¹
  have hreal_unif : ∀ (p q : Fin n) (τ : Equiv.Perm (Fin n)),
      μ.real {ω : Ω | π p q ω = τ} = if τ p = q then c else 0 := by
    intro p q τ
    change (μ {ω : Ω | π p q ω = τ}).toReal = _
    rw [hπ_unif p q τ]
    split_ifs
    · rw [ENNReal.toReal_inv]
      simp [c]
    · simp
  have hπW_indep : ∀ p q : Fin n,
      (fun ω : Ω => π p q ω) ⟂ᵢ[μ] Wvec := by
    intro p q
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro S B hS hB
    classical
    let Sfin : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter (fun τ => τ ∈ S)
    let Fib : Equiv.Perm (Fin n) → Set Ω := fun τ => {ω : Ω | π p q ω = τ}
    have hWB : MeasurableSet (Wvec ⁻¹' B) := hWvec_meas hB
    have hset : (fun ω : Ω => π p q ω) ⁻¹' S ∩ Wvec ⁻¹' B =
        ⋃ τ ∈ Sfin, (Fib τ ∩ Wvec ⁻¹' B) := by
      ext ω
      simp [Sfin, Fib]
    have hdisj : (↑Sfin : Set (Equiv.Perm (Fin n))).PairwiseDisjoint
        (fun τ => Fib τ ∩ Wvec ⁻¹' B) := by
      intro τ _ σ _ hne
      exact Set.disjoint_left.mpr
        (fun ω hτ hσ => hne (hτ.1.symm.trans hσ.1))
    have hmeas_union : ∀ τ ∈ Sfin,
        MeasurableSet (Fib τ ∩ Wvec ⁻¹' B) := by
      intro τ _
      exact (hπ_meas p q τ).inter hWB
    have hSset : (fun ω : Ω => π p q ω) ⁻¹' S =
        ⋃ τ ∈ Sfin, Fib τ := by
      ext ω
      simp [Sfin, Fib]
    have hSdisj : (↑Sfin : Set (Equiv.Perm (Fin n))).PairwiseDisjoint Fib := by
      intro τ _ σ _ hne
      exact Set.disjoint_left.mpr
        (fun ω hτ hσ => hne (hτ.symm.trans hσ))
    have hSsum : μ ((fun ω : Ω => π p q ω) ⁻¹' S) =
        ∑ τ ∈ Sfin, μ (Fib τ) := by
      rw [hSset, measure_biUnion_finset hSdisj
        (fun τ _ => hπ_meas p q τ)]
    calc
      μ ((fun ω : Ω => π p q ω) ⁻¹' S ∩ Wvec ⁻¹' B)
          = ∑ τ ∈ Sfin, μ (Fib τ ∩ Wvec ⁻¹' B) := by
            rw [hset, measure_biUnion_finset hdisj hmeas_union]
      _ = ∑ τ ∈ Sfin, (μ (Fib τ) * μ (Wvec ⁻¹' B)) := by
            refine Finset.sum_congr rfl ?_
            intro τ _
            simpa [Fib, Wvec] using hπ_indep p q τ B hB
      _ = (∑ τ ∈ Sfin, μ (Fib τ)) * μ (Wvec ⁻¹' B) := by
            rw [Finset.sum_mul]
      _ = μ ((fun ω : Ω => π p q ω) ⁻¹' S) * μ (Wvec ⁻¹' B) := by
            rw [hSsum]
  have hcond : ∀ (p q : Fin n) (τ0 σ : Equiv.Perm (Fin n)),
      ∫ ω in {ω : Ω | π p q ω = τ0}, F (Z σ ω) ∂μ =
        μ.real {ω : Ω | π p q ω = τ0} *
          ∫ ω : Ω, F (Z σ ω) ∂μ := by
    intro p q τ0 σ
    let s : Set Ω := {ω : Ω | π p q ω = τ0}
    have hs : MeasurableSet s := hπ_meas p q τ0
    let u : Equiv.Perm (Fin n) → ℝ :=
      fun τ => if τ = τ0 then (1 : ℝ) else 0
    have hu : Measurable u := fun _ _ => trivial
    let G : (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) → ℝ :=
      fun w => F (Zbar σ w)
    have hG : Measurable G := hF_meas.comp (hZbar_meas σ)
    have hcomp := (hπW_indep p q).comp hu hG
    let φ : Ω → ℝ := s.indicator (fun _ => (1 : ℝ))
    let ψ : Ω → ℝ := fun ω => F (Z σ ω)
    have hφ_eq : (u ∘ fun ω : Ω => π p q ω) = φ := by
      funext ω
      by_cases h : π p q ω = τ0 <;> simp [u, φ, s, h]
    have hψ_eq : (G ∘ Wvec) = ψ := by
      funext ω
      rfl
    rw [hφ_eq, hψ_eq] at hcomp
    have hφ_meas : Measurable φ := by
      exact (measurable_indicator_const_iff (1 : ℝ)).2 hs
    have hψ_meas : Measurable ψ := hF_meas.comp (hZ_meas σ)
    have hint := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
      hcomp hφ_meas.aestronglyMeasurable hψ_meas.aestronglyMeasurable
    have hmul_ind : (fun ω : Ω => (φ * ψ) ω) = s.indicator ψ := by
      funext ω
      by_cases h : ω ∈ s <;> simp [φ, h]
    rw [hmul_ind, MeasureTheory.integral_indicator hs] at hint
    have hφint : ∫ ω : Ω, φ ω ∂μ = μ.real s := by
      simpa [φ] using MeasureTheory.integral_indicator_const (1 : ℝ) hs
    rw [hφint] at hint
    exact hint
  have hpart : ∀ (p q : Fin n) (H : Equiv.Perm (Fin n) → Ω → ℝ),
      (∀ τ : Equiv.Perm (Fin n), Integrable (H τ) μ) →
      (∫ ω : Ω, H (π p q ω) ω ∂μ) =
        ∑ τ : Equiv.Perm (Fin n),
          ∫ ω in {ω : Ω | π p q ω = τ}, H τ ω ∂μ := by
    intro p q H hH
    classical
    let Fib : Equiv.Perm (Fin n) → Set Ω :=
      fun τ => {ω : Ω | π p q ω = τ}
    have huniv : (⋃ τ : Equiv.Perm (Fin n), Fib τ) = Set.univ := by
      ext ω
      simp [Fib]
    have hdisj : Pairwise (Function.onFun Disjoint Fib) := by
      intro τ σ hne
      exact Set.disjoint_left.mpr
        (fun ω hτ hσ => hne (hτ.symm.trans hσ))
    have hint_on : ∀ τ : Equiv.Perm (Fin n),
        IntegrableOn (fun ω : Ω => H (π p q ω) ω) (Fib τ) μ := by
      intro τ
      refine (hH τ).integrableOn.congr_fun ?_ (hπ_meas p q τ)
      intro ω hω
      have hπeq : π p q ω = τ := by simpa [Fib] using hω
      change H τ ω = H (π p q ω) ω
      rw [hπeq]
    have hiu := MeasureTheory.integral_iUnion_fintype
      (f := fun ω : Ω => H (π p q ω) ω) (μ := μ) (s := Fib)
      (fun τ => hπ_meas p q τ) hdisj hint_on
    calc
      ∫ ω : Ω, H (π p q ω) ω ∂μ
          = ∫ ω in (⋃ τ : Equiv.Perm (Fin n), Fib τ),
              H (π p q ω) ω ∂μ := by
                rw [huniv, MeasureTheory.setIntegral_univ]
      _ = ∑ τ : Equiv.Perm (Fin n),
              ∫ ω in Fib τ, H (π p q ω) ω ∂μ := hiu
      _ = ∑ τ : Equiv.Perm (Fin n),
              ∫ ω in Fib τ, H τ ω ∂μ := by
            refine Finset.sum_congr rfl ?_
            intro τ _
            exact MeasureTheory.setIntegral_congr_fun (hπ_meas p q τ) (by
              intro ω hω
              have hπeq : π p q ω = τ := by simpa [Fib] using hω
              change H (π p q ω) ω = H τ ω
              rw [hπeq])
  let T : Equiv.Perm (Fin n) := Equiv.swap i j
  let I : Equiv.Perm (Fin n) → ℝ :=
    fun τ => ∫ ω : Ω, F (Z τ ω) ∂μ
  let f : Equiv.Perm (Fin n) → ℝ :=
    fun τ => (if τ r = i then c else 0) * I (τ.trans T)
  let g : Equiv.Perm (Fin n) → ℝ :=
    fun τ => (if τ r = j then c else 0) * I τ
  have hleft_sum :
      (∫ ω : Ω, F (Z (π r j ω) ω) ∂μ) =
        ∑ τ : Equiv.Perm (Fin n), g τ := by
    rw [hpart r j (fun τ ω => F (Z τ ω)) hFτ_int]
    refine Finset.sum_congr rfl ?_
    intro τ _
    rw [hcond r j τ τ]
    rw [hreal_unif r j τ]
  have hright_sum :
      (∫ ω : Ω, F (Z ((π r i ω).trans T) ω) ∂μ) =
        ∑ τ : Equiv.Perm (Fin n), f τ := by
    rw [hpart r i (fun τ ω => F (Z (τ.trans T) ω))
      (fun τ => hFτ_int (τ.trans T))]
    refine Finset.sum_congr rfl ?_
    intro τ _
    rw [hcond r i τ (τ.trans T)]
    rw [hreal_unif r i τ]
  let et : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
  { toFun := fun τ => τ.trans T
    invFun := fun τ => τ.trans T
    left_inv := by
      intro τ
      ext s
      simp [T, Equiv.trans_apply, Equiv.swap_apply_self]
    right_inv := by
      intro τ
      ext s
      simp [T, Equiv.trans_apply, Equiv.swap_apply_self] }
  have hiff : ∀ τ : Equiv.Perm (Fin n),
      ((et τ) r = j) ↔ (τ r = i) := by
    intro τ
    have hetr : (et τ) r = T (τ r) := by
      simp [et, T, Equiv.trans_apply]
    rw [hetr]
    constructor
    · intro h
      have hT := congrArg T h
      simpa [T, Equiv.swap_apply_self, Equiv.swap_apply_right] using hT
    · intro h
      rw [h]
      exact Equiv.swap_apply_left i j
  have hfg : ∀ τ : Equiv.Perm (Fin n), f τ = g (et τ) := by
    intro τ
    by_cases ht : τ r = i
    · have htj : (et τ) r = j := (hiff τ).mpr ht
      dsimp [f, g]
      rw [if_pos ht, if_pos htj]
      simp [et]
    · have htj : (et τ) r ≠ j := fun hj => ht ((hiff τ).mp hj)
      dsimp [f, g]
      rw [if_neg ht, if_neg htj]
      simp [et]
  have hsum_eq : (∑ τ : Equiv.Perm (Fin n), f τ) =
      ∑ τ : Equiv.Perm (Fin n), g τ :=
    Fintype.sum_equiv et f g hfg
  calc
    (∫ ω : Ω, F (∑ s : Fin n,
      if s < r then X (π r j ω s) ω
      else if r < s then Y (π r j ω s) ω
      else 0) ∂μ)
        = ∫ ω : Ω, F (Z (π r j ω) ω) ∂μ := rfl
    _ = ∑ τ : Equiv.Perm (Fin n), g τ := hleft_sum
    _ = ∑ τ : Equiv.Perm (Fin n), f τ := hsum_eq.symm
    _ = ∫ ω : Ω, F (Z ((π r i ω).trans T) ω) ∂μ := hright_sum.symm
    _ = (∫ ω : Ω, F (∑ s : Fin n,
      if s < r then X (Equiv.swap i j (π r i ω s)) ω
      else if r < s then Y (Equiv.swap i j (π r i ω s)) ω
      else 0) ∂μ) := rfl
  /- @proof-region region.target-node.session.4d70ec5217988a86 end -/

end Statlib.Imported

