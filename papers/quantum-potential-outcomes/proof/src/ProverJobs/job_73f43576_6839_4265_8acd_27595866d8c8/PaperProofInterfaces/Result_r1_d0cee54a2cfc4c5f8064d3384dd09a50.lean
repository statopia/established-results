import Lean
import ProverJobs.job_paper_2644e03e3d494fbd91d13f36e229fc49.Vocabulary
import ProverJobs.job_paper_2644e03e3d494fbd91d13f36e229fc49.ProvedNodes
import ProverJobs.job_paper_2644e03e3d494fbd91d13f36e229fc49.Base

namespace PaperProofTasks.job_paper_2644e03e3d494fbd91d13f36e229fc49

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder

theorem paper_2644e03e3d494fbd91d13f36e229fc49
    {d n : ℕ} {S R : Type*} [Fintype S] [Fintype R] {Outcome : R → Type*}
    [∀ r : R, Fintype (Outcome r)]
    (D : ATEIdentificationDesign d n S R Outcome) (s : S)
    (B : ATEMeasurementBasis D s) (F : ATEHermitian d)
    (p : Fin B.m → ℝ) (hp : p ∈ B.probabilities '' ATEDensitySet d) :
    let C := B.compatible {p}
    let L := ATELowerEndpoint F C
    let U := ATEUpperEndpoint F C
    IsLeast (ATETracePair F.val '' C) L ∧
    IsGreatest (ATETracePair F.val '' C) U ∧
    ATESharpIdentifiedSet B F p = Set.Icc L U ∧
    (∀ x : ℝ, x ∈ Set.Icc L U →
      ∃ rho : ATEMatrix d, rho ∈ C ∧ ATETracePair F.val rho = x ∧
        ∃ Q : ATEPopulation D, ATEAverageState Q s = rho ∧ B.observedVector Q = p)
:= by
  /- @proof-region region.root.f8497980cafd begin -/
  · classical
    let C := B.compatible {p}
    let L := ATELowerEndpoint F C
    let U := ATEUpperEndpoint F C
    change IsLeast (ATETracePair F.val '' C) L ∧
      IsGreatest (ATETracePair F.val '' C) U ∧
      ATESharpIdentifiedSet B F p = Set.Icc L U ∧
      ∀ x ∈ Set.Icc L U, ∃ rho ∈ C, ATETracePair F.val rho = x ∧
        ∃ Q : ATEPopulation D, ATEAverageState Q s = rho ∧ B.observedVector Q = p
    let pair (A : ATEMatrix d) : ATEMatrix d →ₗ[ℝ] ℝ :=
      { toFun := ATETracePair A
        map_add' := by
          intro X Y
          simp only [ATETracePair, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        map_smul' := by
          intro r X
          change ATETracePair A (r • X) = r * ATETracePair A X
          simp only [ATETracePair, Matrix.mul_smul, Matrix.trace_smul,
            Complex.real_smul, Complex.re_ofReal_mul] }
    have pairContinuous (A : ATEMatrix d) : Continuous (ATETracePair A) := by
      unfold ATETracePair Matrix.trace Matrix.diag
      fun_prop
    have probContinuous : Continuous B.probabilities :=
      continuous_pi fun j => pairContinuous (B.coordinate j)
    have fiber (rho : ATEMatrix d) :
        rho ∈ C ↔ rho ∈ ATEDensitySet d ∧ B.probabilities rho = p := by
      rfl
    obtain ⟨hDensityCompact, hDensityConvex⟩ := density_compact_convex_5df71086 d D.dim_pos
    have hNonempty : C.Nonempty := by
      obtain ⟨rho, hrho, hprob⟩ := hp
      exact ⟨rho, (fiber rho).2 ⟨hrho, hprob⟩⟩
    have hCompact : IsCompact C := by
      change IsCompact (ATEDensitySet d ∩ B.probabilities ⁻¹' {p})
      exact hDensityCompact.inter_right (isClosed_singleton.preimage probContinuous)
    have hConvex : Convex ℝ C := by
      intro X hX Y hY a b ha hb hab
      obtain ⟨hXd, hXp⟩ := (fiber X).1 hX
      obtain ⟨hYd, hYp⟩ := (fiber Y).1 hY
      refine (fiber _).2 ⟨hDensityConvex hXd hYd ha hb hab, ?_⟩
      funext j
      have hx : pair (B.coordinate j) X = p j := congrFun hXp j
      have hy : pair (B.coordinate j) Y = p j := congrFun hYp j
      change pair (B.coordinate j) (a • X + b • Y) = p j
      rw [map_add, map_smul, map_smul, hx, hy]
      change a * p j + b * p j = p j
      rw [← add_mul, hab, one_mul]
    have hVCompact : IsCompact (ATETracePair F.val '' C) :=
      hCompact.image (pairContinuous F.val)
    have hVNonempty : (ATETracePair F.val '' C).Nonempty := hNonempty.image _
    have hVConvex : Convex ℝ (ATETracePair F.val '' C) := hConvex.linear_image (pair F.val)
    have hL : IsLeast (ATETracePair F.val '' C) L := hVCompact.isLeast_sInf hVNonempty
    have hU : IsGreatest (ATETracePair F.val '' C) U := hVCompact.isGreatest_sSup hVNonempty
    have hRange : ATETracePair F.val '' C = Set.Icc L U := by
      apply Set.Subset.antisymm
      · intro x hx
        exact ⟨hL.2 hx, hU.2 hx⟩
      · intro x hx
        obtain ⟨hlx, hxu⟩ := hx
        have hlu : L ≤ U := hL.2 hU.1
        rcases eq_or_lt_of_le hlu with he | hlt
        · have hxL : x = L := le_antisymm (he ▸ hxu) hlx
          exact hxL.symm ▸ hL.1
        · have hden : 0 < U - L := sub_pos.mpr hlt
          let t := (x - L) / (U - L)
          have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlx) hden.le
          have ht' : t ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
          have hm := hVConvex hL.1 hU.1 (sub_nonneg.mpr ht') ht
            (show (1 - t) + t = 1 by ring)
          have htx : t * (U - L) = x - L := by
            dsimp [t]
            field_simp
          have heval : (1 - t) • L + t • U = x := by
            change (1 - t) * L + t * U = x
            linarith only [htx]
          exact heval ▸ hm
    have hObserved (Q : ATEPopulation D) :
        B.observedVector Q = B.probabilities (ATEAverageState Q s) := by
      funext j
      have hj := observed_arm_born_average_63e1c19f D Q (B.arm j) (B.outcome j)
      rw [B.treatment j] at hj
      exact hj
    have hAvg (Q : ATEPopulation D) : ATEAverageState Q s ∈ ATEDensitySet d := by
      have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt D.pop_pos)
      have hweights : (∑ _i : Fin n, (n : ℝ)⁻¹) = 1 := by
        simp [Finset.sum_const, hn, nsmul_eq_mul]
      have havg := hDensityConvex.sum_mem
        (t := Finset.univ) (w := fun _ : Fin n => (n : ℝ)⁻¹)
        (z := fun i => (Q.potentialState i s).val)
        (fun _ _ => by positivity) hweights (fun i _ => (Q.potentialState i s).property)
      simpa only [ATEAverageState, Finset.smul_sum] using havg
    have hRealize (rho : ATEMatrix d) (hrho : rho ∈ C) :
        ∃ Q : ATEPopulation D, ATEAverageState Q s = rho ∧ B.observedVector Q = p := by
      obtain ⟨hd, hp'⟩ := (fiber rho).1 hrho
      obtain ⟨Q, hQ⟩ := density_population_realization_149d5387 D s rho hd
      exact ⟨Q, hQ, (hObserved Q).trans (by rw [hQ, hp'])⟩
    refine ⟨hL, hU, ?_, ?_⟩
    · rw [← hRange]
      ext x
      constructor
      · rintro ⟨Q, hQ, hx⟩
        exact ⟨ATEAverageState Q s, (fiber _).2 ⟨hAvg Q, (hObserved Q).symm.trans hQ⟩, hx⟩
      · rintro ⟨rho, hrho, hx⟩
        obtain ⟨Q, hQ, hQp⟩ := hRealize rho hrho
        exact ⟨Q, hQp, by change ATETracePair F.val (ATEAverageState Q s) = x; rw [hQ, hx]⟩
    · intro x hx
      obtain ⟨rho, hrho, heval⟩ := hRange.symm ▸ hx
      exact ⟨rho, hrho, heval, hRealize rho hrho⟩
  /- @proof-region region.root.f8497980cafd end -/

end Statlib.Imported

