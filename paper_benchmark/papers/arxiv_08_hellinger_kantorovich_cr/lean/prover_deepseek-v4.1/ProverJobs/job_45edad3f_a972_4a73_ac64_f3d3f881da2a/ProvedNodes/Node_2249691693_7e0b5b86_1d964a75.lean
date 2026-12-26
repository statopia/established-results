import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem locally_lipschitz_slice_deriv_ae_measurable_7e0b5b86 : ∀ {d n : ℕ} (hn : 0 < n)
    (ν : Measure (Fin n → DataSpace d))
    (hν : ν ≪ (volume : Measure (Fin n → DataSpace d)))
    (F : (Fin n → DataSpace d) → ℝ) (hF : LocallyLipschitz F)
    (i : Fin n) (a : Fin d),
    AEMeasurable (fun x : Fin n → DataSpace d =>
      pderiv (fun y : DataSpace d => F (Function.update x i y)) (x i) a) ν := by
  /- @proof-region region.target-node.session.dc1dce5fa61dca5e begin -/
  intro d n hn ν hν F hF i a
  have hF_cont : Continuous F := hF.continuous
  have hdiff : ∀ᵐ x ∂(volume : Measure (Fin n → DataSpace d)), DifferentiableAt ℝ F x := by
    classical
    have hlocal : ∀ x : Fin n → DataSpace d,
        ∃ (K : NNReal) (V : Set (Fin n → DataSpace d)),
          IsOpen V ∧ x ∈ V ∧ LipschitzOnWith K F V := by
      intro x
      rcases hF x with ⟨K, U, hU, hKU⟩
      rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
      exact ⟨K, V, hVo, hxV, hKU.mono hVU⟩
    choose K V hVo hxV hLip using hlocal
    have hext : ∀ x : Fin n → DataSpace d,
        ∃ g : (Fin n → DataSpace d) → ℝ,
          LipschitzWith (K x) g ∧ ∀ y ∈ V x, g y = F y := by
      intro x
      let z0 : V x := ⟨x, hxV x⟩
      haveI : Nonempty (V x) := ⟨z0⟩
      have hK : (0 : ℝ) ≤ (K x : ℝ) := (K x).coe_nonneg
      have hA_bdd : ∀ y : Fin n → DataSpace d,
          BddBelow (Set.range (fun z : V x =>
            F (z : Fin n → DataSpace d) +
              (K x : ℝ) * dist y (z : Fin n → DataSpace d))) := by
        intro y
        refine ⟨F (z0 : Fin n → DataSpace d) -
            (K x : ℝ) * dist y (z0 : Fin n → DataSpace d), ?_⟩
        rintro _ ⟨z, rfl⟩
        have hd := (hLip x).dist_le_mul
          (z0 : Fin n → DataSpace d) z0.2 (z : Fin n → DataSpace d) z.2
        rw [Real.dist_eq] at hd
        have hFlower : F (z0 : Fin n → DataSpace d) -
            F (z : Fin n → DataSpace d) ≤
            (K x : ℝ) * dist (z0 : Fin n → DataSpace d) (z : Fin n → DataSpace d) :=
          (abs_le.mp hd).2
        have htri : dist (z0 : Fin n → DataSpace d) (z : Fin n → DataSpace d) ≤
            dist y (z0 : Fin n → DataSpace d) +
              dist y (z : Fin n → DataSpace d) := by
          linarith [dist_triangle (z0 : Fin n → DataSpace d) y
            (z : Fin n → DataSpace d), dist_comm (z0 : Fin n → DataSpace d) y]
        have hmul := mul_le_mul_of_nonneg_left htri hK
        nlinarith
      let g0 : (Fin n → DataSpace d) → ℝ := fun y =>
        ⨅ z : V x, (F (z : Fin n → DataSpace d) +
          (K x : ℝ) * dist y (z : Fin n → DataSpace d))
      have heq : ∀ y ∈ V x, g0 y = F y := by
        intro y hy
        refine le_antisymm ?_ ?_
        · have hle := ciInf_le (hA_bdd y) ⟨y, hy⟩
          simpa [g0] using hle
        · refine le_ciInf ?_
          intro z
          have hd := (hLip x).dist_le_mul y hy (z : Fin n → DataSpace d) z.2
          rw [Real.dist_eq] at hd
          have := (abs_le.mp hd).2
          linarith
      have hdist : ∀ y₁ y₂ : Fin n → DataSpace d,
          dist (g0 y₁) (g0 y₂) ≤ (K x : ℝ) * dist y₁ y₂ := by
        intro y₁ y₂
        let c : ℝ := (K x : ℝ) * dist y₁ y₂
        have h1 : g0 y₁ ≤ g0 y₂ + c := by
          have hsub : g0 y₁ - c ≤ g0 y₂ := by
            refine le_ciInf ?_
            intro z
            have hle : g0 y₁ ≤ F (z : Fin n → DataSpace d) +
                (K x : ℝ) * dist y₁ (z : Fin n → DataSpace d) := by
              simpa [g0] using ciInf_le (hA_bdd y₁) z
            have htri : dist y₁ (z : Fin n → DataSpace d) ≤
                dist y₂ (z : Fin n → DataSpace d) + dist y₁ y₂ := by
              linarith [dist_triangle y₁ y₂ (z : Fin n → DataSpace d)]
            have hmul : (K x : ℝ) * dist y₁ (z : Fin n → DataSpace d) ≤
                (K x : ℝ) * dist y₂ (z : Fin n → DataSpace d) + c := by
              have := mul_le_mul_of_nonneg_left htri hK
              dsimp [c]
              nlinarith
            linarith
          linarith
        have h2 : g0 y₂ ≤ g0 y₁ + c := by
          have hsub : g0 y₂ - c ≤ g0 y₁ := by
            refine le_ciInf ?_
            intro z
            have hle : g0 y₂ ≤ F (z : Fin n → DataSpace d) +
                (K x : ℝ) * dist y₂ (z : Fin n → DataSpace d) := by
              simpa [g0] using ciInf_le (hA_bdd y₂) z
            have htri : dist y₂ (z : Fin n → DataSpace d) ≤
                dist y₁ (z : Fin n → DataSpace d) + dist y₂ y₁ := by
              linarith [dist_triangle y₂ y₁ (z : Fin n → DataSpace d)]
            have hmul : (K x : ℝ) * dist y₂ (z : Fin n → DataSpace d) ≤
                (K x : ℝ) * dist y₁ (z : Fin n → DataSpace d) + c := by
              have := mul_le_mul_of_nonneg_left htri hK
              have hdist_eq : dist y₂ y₁ = dist y₁ y₂ := dist_comm y₂ y₁
              dsimp [c]
              nlinarith
            linarith
          linarith
        rw [Real.dist_eq]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨g0, LipschitzWith.of_dist_le_mul hdist, heq⟩
    choose g hg_lip hg_eq using hext
    have hV_nhds : ∀ x : Fin n → DataSpace d, V x ∈ nhds x :=
      fun x => (hVo x).mem_nhds (hxV x)
    obtain ⟨t, ht_count, ht_cover⟩ :=
      TopologicalSpace.countable_cover_nhds (f := V) hV_nhds
    haveI : Countable t := ht_count
    have hg_all : ∀ᵐ y ∂(volume : Measure (Fin n → DataSpace d)),
        ∀ x : t, y ∈ V (x : Fin n → DataSpace d) → DifferentiableAt ℝ F y := by
      rw [MeasureTheory.ae_all_iff]
      intro x
      have hgx : ∀ᵐ y ∂(volume : Measure (Fin n → DataSpace d)),
          DifferentiableAt ℝ (g (x : Fin n → DataSpace d)) y :=
        LipschitzWith.ae_differentiableAt
          (μ := (volume : Measure (Fin n → DataSpace d)))
          (hg_lip (x : Fin n → DataSpace d))
      filter_upwards [hgx] with y hdy hyV
      have hEq : F =ᶠ[nhds y] g (x : Fin n → DataSpace d) := by
        filter_upwards [(hVo (x : Fin n → DataSpace d)).mem_nhds hyV] with z hz
        exact (hg_eq (x : Fin n → DataSpace d) z hz).symm
      exact DifferentiableAt.congr_of_eventuallyEq hdy hEq
    filter_upwards [hg_all] with y hy
    have hycover : y ∈ ⋃ x ∈ t, V x := by
      rw [ht_cover]
      exact Set.mem_univ y
    rw [Set.mem_iUnion] at hycover
    obtain ⟨x, hycover⟩ := hycover
    rw [Set.mem_iUnion] at hycover
    obtain ⟨hx, hyV⟩ := hycover
    exact hy ⟨x, hx⟩ hyV
  have hdiffν : ∀ᵐ x ∂ν, DifferentiableAt ℝ F x := hν.ae_le hdiff
  let b : DataSpace d := (Pi.single a (1 : ℝ) : DataSpace d)
  let v : Fin n → DataSpace d := (Pi.single i b : Fin n → DataSpace d)
  let q : ℝ → (Fin n → DataSpace d) → ℝ := fun t x =>
    (F (x + t • v) - F x) / t
  have hq_cont : ∀ t : ℝ, Continuous (q t) := by
    intro t
    dsimp [q]
    have h1 : Continuous (fun x : Fin n → DataSpace d => F (x + t • v)) :=
      hF_cont.comp (continuous_id.add continuous_const)
    exact (h1.sub hF_cont).div_const t
  have hae_deriv : AEMeasurable
      (fun x : Fin n → DataSpace d => fderiv ℝ F x v) ν := by
    refine aemeasurable_of_tendsto_metrizable_ae
      (ι := ℝ) (μ := ν) (f := q) (g := fun x : Fin n → DataSpace d => fderiv ℝ F x v)
      (nhdsWithin (0 : ℝ) {0}ᶜ) ?_ ?_
    · intro t
      exact (hq_cont t).aemeasurable
    · filter_upwards [hdiffν] with x hx
      have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        have h := (hasDerivAt_const (0 : ℝ) x).add
          ((hasDerivAt_id (0 : ℝ)).smul_const v)
        simpa only [Pi.add_apply, zero_add, one_smul] using h
      have hderiv : HasDerivAt (fun t : ℝ => F (x + t • v))
          (fderiv ℝ F x v) 0 := by
        have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
          simpa using hx.hasFDerivAt
        exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hF0 hline
      have ht := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
      simpa [q, div_eq_mul_inv, smul_eq_mul, mul_comm] using ht
  have htarget_eq : (fun x : Fin n → DataSpace d =>
      pderiv (fun y : DataSpace d => F (Function.update x i y)) (x i) a)
      =ᵐ[ν] fun x : Fin n → DataSpace d => fderiv ℝ F x v := by
    filter_upwards [hdiffν] with x hx
    let s : DataSpace d → ℝ := fun y => F (Function.update x i y)
    have hupd : DifferentiableAt ℝ (fun y : DataSpace d => Function.update x i y) (x i) := by
      rw [differentiableAt_pi]
      intro k
      by_cases hk : k = i
      · subst hk
        have hid : DifferentiableAt ℝ (id : DataSpace d → DataSpace d) (x k) :=
          differentiableAt_id
        simpa [Function.update_apply] using hid
      · have hconst : (fun y : DataSpace d => Function.update x i y k) =
            fun _ => x k := by
          ext y
          simp [Function.update_apply, hk]
        rw [hconst]
        exact differentiableAt_const (x k)
    have hx' : DifferentiableAt ℝ F (Function.update x i (x i)) := by
      simpa [Function.update_eq_self] using hx
    have hs : DifferentiableAt ℝ s (x i) := by
      exact DifferentiableAt.comp (x i) hx' hupd
    have hbline : HasDerivAt (fun t : ℝ => x i + t • b) b 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (x i)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const b)
      simpa only [Pi.add_apply, zero_add, one_smul] using h
    have hsline : HasDerivAt (fun t : ℝ => s (x i + t • b))
        (fderiv ℝ s (x i) b) 0 := by
      have hs0 : HasFDerivAt s (fderiv ℝ s (x i)) ((x i) + (0 : ℝ) • b) := by
        simpa using hs.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hs0 hbline
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      have h := (hasDerivAt_const (0 : ℝ) x).add
        ((hasDerivAt_id (0 : ℝ)).smul_const v)
      simpa only [Pi.add_apply, zero_add, one_smul] using h
    have hFline : HasDerivAt (fun t : ℝ => F (x + t • v))
        (fderiv ℝ F x v) 0 := by
      have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
        simpa using hx.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hF0 hline
    have hfun_eq : (fun t : ℝ => F (x + t • v)) =
        fun t : ℝ => s (x i + t • b) := by
      ext t
      dsimp [s]
      congr 1
      ext k
      by_cases hk : k = i
      · subst hk
        simp [v, Pi.single, Function.update_apply]
      · simp [v, Pi.single, Function.update_apply, hk]
    have hsline' : HasDerivAt (fun t : ℝ => F (x + t • v))
        (fderiv ℝ s (x i) b) 0 := by
      rw [hfun_eq]
      exact hsline
    have heq_deriv : fderiv ℝ F x v = fderiv ℝ s (x i) b :=
      HasDerivAt.unique hFline hsline'
    dsimp [s, pderiv]
    exact heq_deriv.symm
  exact hae_deriv.congr htarget_eq.symm
  /- @proof-region region.target-node.session.dc1dce5fa61dca5e end -/

end Statlib.Imported

