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
theorem gaussian_vector_shift_tv_tendsto_961565fa : ∀ (d : ℕ) (u : Vec d),
    Tendsto
      (fun s : ℝ =>
        sSup { r : ℝ |
          ∃ A : Set (Vec d), MeasurableSet A ∧
            r = |(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                    (s • u) (1 : Matrix (Fin d) (Fin d) ℝ)).real A -
                 (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                    ((0 : ℝ) • u) (1 : Matrix (Fin d) (Fin d) ℝ)).real A| })
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.17586fbd150fd4e3 begin -/
  intro d u
  have hshift : ∀ s : ℝ,
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (s • u) (1 : Matrix (Fin d) (Fin d) ℝ) =
        Measure.map (fun x : Vec d => s • u + x)
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure ((0 : ℝ) • u) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    intro s
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    split_ifs with h
    · rw [Measure.map_map]
      · congr 1
        ext y
        simp
      · fun_prop
      · fun_prop
    · simp
  by_cases hd : d = 0
  · subst hd
    have hzero : ∀ s : ℝ,
        sSup { r : ℝ | ∃ A : Set (Vec 0), MeasurableSet A ∧
          r = |(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                  (s • u) (1 : Matrix (Fin 0) (Fin 0) ℝ)).real A -
               (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                  ((0 : ℝ) • u) (1 : Matrix (Fin 0) (Fin 0) ℝ)).real A| } = 0 := by
      intro s
      have hmean : s • u = (0 : ℝ) • u := by
        ext i
        exact Fin.elim0 i
      have hset : { r : ℝ | ∃ A : Set (Vec 0), MeasurableSet A ∧
          r = |(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                  (s • u) (1 : Matrix (Fin 0) (Fin 0) ℝ)).real A -
               (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                  ((0 : ℝ) • u) (1 : Matrix (Fin 0) (Fin 0) ℝ)).real A| } = {0} := by
        ext r
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨A, hA, rfl⟩
          rw [hmean]
          simp
        · rintro rfl
          refine ⟨∅, MeasurableSet.empty, ?_⟩
          simp
      rw [hset]
      simp
    have hconst : (fun s : ℝ =>
        sSup { r : ℝ | ∃ A : Set (Vec 0), MeasurableSet A ∧
          r = |(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                  (s • u) (1 : Matrix (Fin 0) (Fin 0) ℝ)).real A -
               (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                  ((0 : ℝ) • u) (1 : Matrix (Fin 0) (Fin 0) ℝ)).real A| }) = fun _ => 0 := by
      funext s
      exact hzero s
    rw [hconst]
    exact tendsto_const_nhds
  · have hsqrt_eq_one :
        ∀ h : (((1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) +
            (1 : Matrix (Fin d) (Fin d) ℝ).transpose))).PosSemidef,
          Matrix.PosSemidef.sqrt h = 1 := by
      intro h
      have hmat : ((1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) +
          (1 : Matrix (Fin d) (Fin d) ℝ).transpose)) = 1 := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          simp
          norm_num
        · have hji : j ≠ i := fun h' => hij h'.symm
          simp [hij, hji]
      let U : Matrix (Fin d) (Fin d) ℝ := ↑h.1.eigenvectorUnitary
      have hUright : U * star U = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp h.1.eigenvectorUnitary.2
      have hUleft : star U * U = 1 := by
        exact Matrix.mul_eq_one_comm.mp hUright
      have hspecA : (((1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) +
          (1 : Matrix (Fin d) (Fin d) ℝ).transpose))) =
          U * Matrix.diagonal (RCLike.ofReal ∘ h.1.eigenvalues) * star U := by
        simpa [U, Unitary.conjStarAlgAut] using h.1.spectral_theorem
      have hspec : (1 : Matrix (Fin d) (Fin d) ℝ) =
          U * Matrix.diagonal (RCLike.ofReal ∘ h.1.eigenvalues) * star U :=
        hmat.symm.trans hspecA
      have hD : Matrix.diagonal (RCLike.ofReal ∘ h.1.eigenvalues) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
        calc
          Matrix.diagonal (RCLike.ofReal ∘ h.1.eigenvalues)
              = (star U * U) * Matrix.diagonal (RCLike.ofReal ∘ h.1.eigenvalues) * (star U * U) := by
                rw [hUleft]
                simp
          _ = star U * (U * Matrix.diagonal (RCLike.ofReal ∘ h.1.eigenvalues) * star U) * U := by
                simp [Matrix.mul_assoc]
          _ = star U * 1 * U := by rw [← hspec]
          _ = 1 := by rw [mul_one, hUleft]
      have heig : ∀ i, h.1.eigenvalues i = 1 := by
        intro i
        have hi := congr_fun (congr_fun hD i) i
        simpa [Matrix.diagonal_apply] using hi
      unfold Matrix.PosSemidef.sqrt
      change U * Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ => √x) ∘ h.1.eigenvalues) * star U = 1
      have hdiag : Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ => √x) ∘ h.1.eigenvalues) =
          (1 : Matrix (Fin d) (Fin d) ℝ) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          have hsqrt : RCLike.ofReal (√(h.1.eigenvalues i)) = (1 : ℝ) := by
            rw [heig i]
            simp
          simpa [Matrix.one_apply] using hsqrt
        · simp [Matrix.one_apply, hij]
      rw [hdiag, mul_one, hUright]
    have hpos : (((1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 : Matrix (Fin d) (Fin d) ℝ).transpose))).PosSemidef := by
      have hmat : ((1 / 2 : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℝ) +
          (1 : Matrix (Fin d) (Fin d) ℝ).transpose)) = 1 := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          simp
          norm_num
        · have hji : j ≠ i := fun h' => hij h'.symm
          simp [hij, hji]
      rw [hmat]
      exact Matrix.PosSemidef.one
    have hγ0 :
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            ((0 : ℝ) • u) (1 : Matrix (Fin d) (Fin d) ℝ) =
          Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hpos]
      simp [hsqrt_eq_one hpos]
    have hγs (s : ℝ) :
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (s • u) (1 : Matrix (Fin d) (Fin d) ℝ) =
          Measure.pi (fun i : Fin d => ProbabilityTheory.gaussianReal (s * u i) 1) := by
      rw [hshift s, hγ0]
      have hfun : (fun x : Vec d => s • u + x) =
          fun x i => s * u i + x i := by
        funext x i
        rfl
      rw [hfun]
      rw [Measure.pi_map_pi]
      · congr 1
        funext i
        have hcomm : (fun x : ℝ => s * u i + x) = fun x => x + s * u i := by
          funext x
          ring
        change Measure.map (fun x : ℝ => s * u i + x) (gaussianReal 0 1) =
          gaussianReal (s * u i) 1
        rw [hcomm, ProbabilityTheory.gaussianReal_map_add_const]
        simp
      · intro i
        exact (measurable_const.add measurable_id).aemeasurable
    have hlin_prod :
        ∀ (n : ℕ) (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
          (g : (i : Fin n) → ℝ → ENNReal),
          (∀ i, Measurable (g i)) →
          ∫⁻ x, (∏ i, g i (x i)) ∂Measure.pi μ =
            ∏ i, ∫⁻ y, g i y ∂μ i := by
      intro n
      induction n with
      | zero =>
          intro μ _ g hg
          simp [Measure.pi_univ]
      | succ n ih =>
          intro μ instσ g hg
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))
          let rest : Fin n → Measure ℝ := fun j => μ j.succ
          let f : ℝ × (Fin n → ℝ) → ENNReal :=
            fun z => g 0 z.1 * ∏ j : Fin n, g j.succ (z.2 j)
          have hmp : MeasurePreserving (⇑e) (Measure.pi μ)
              ((μ 0).prod (Measure.pi rest)) := by
            simpa [e, rest] using
              (MeasureTheory.measurePreserving_piFinSuccAbove
                (α := fun _ : Fin (n + 1) => ℝ) μ 0)
          have htail_meas : Measurable (fun y : Fin n → ℝ => ∏ j : Fin n, g j.succ (y j)) := by
            have h := Finset.measurable_prod (Finset.univ : Finset (Fin n))
              (f := fun (j : Fin n) (y : Fin n → ℝ) => g j.succ (y j))
              (fun j hj => (hg j.succ).comp (measurable_pi_apply j))
            simpa using h
          have hf : Measurable f := by
            dsimp [f]
            have h1 : Measurable (fun z : ℝ × (Fin n → ℝ) => g 0 z.1) :=
              (hg 0).comp measurable_fst
            have h2 : Measurable (fun z : ℝ × (Fin n → ℝ) =>
                ∏ j : Fin n, g j.succ (z.2 j)) := htail_meas.comp measurable_snd
            exact h1.mul h2
          calc
            ∫⁻ x, (∏ i, g i (x i)) ∂Measure.pi μ
                = ∫⁻ x, f (e x) ∂Measure.pi μ := by
                  congr 1
                  funext x
                  simp [f, e, Fin.prod_univ_succ, Fin.tail]
            _ = ∫⁻ z, f z ∂((μ 0).prod (Measure.pi rest)) := by
                  exact hmp.lintegral_comp hf
            _ = ∫⁻ x, ∫⁻ y, f (x, y) ∂(Measure.pi rest) ∂(μ 0) := by
                  rw [MeasureTheory.lintegral_prod f hf.aemeasurable]
            _ = ∫⁻ x, g 0 x * (∏ j : Fin n, ∫⁻ y, g j.succ y ∂μ j.succ) ∂(μ 0) := by
                  congr 1
                  funext x
                  dsimp [f]
                  rw [MeasureTheory.lintegral_const_mul (g 0 x) htail_meas]
                  have hrest := ih rest (fun j : Fin n => g j.succ) (fun j : Fin n => hg j.succ)
                  simpa [rest] using congrArg (fun t => g 0 x * t) hrest
            _ = (∫⁻ x, g 0 x ∂μ 0) * (∏ j : Fin n, ∫⁻ y, g j.succ y ∂μ j.succ) := by
                  rw [MeasureTheory.lintegral_mul_const
                    (∏ j : Fin n, ∫⁻ y, g j.succ y ∂μ j.succ) (hg 0)]
            _ = ∏ i : Fin (n + 1), ∫⁻ y, g i y ∂μ i := by
                  rw [Fin.prod_univ_succ]
    have hprod_density :
        ∀ (n : ℕ) (μ ν : Fin n → Measure ℝ)
          [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
          (d : Fin n → ℝ → ENNReal),
          (∀ i, Measurable (d i)) →
          (∀ i, ν i = (μ i).withDensity (d i)) →
          Measure.pi ν =
            (Measure.pi μ).withDensity (fun x => ∏ i, d i (x i)) := by
      intro n μ ν instμ instν d hd hν
      refine MeasureTheory.Measure.pi_eq ?_
      intro s hs
      have hbox : MeasurableSet (Set.univ.pi s) := by
        have hset : Set.univ.pi s =
            ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' s i := by
          ext x
          simp [Set.mem_pi]
        rw [hset]
        exact MeasurableSet.iInter (fun i => (hs i).preimage (measurable_pi_apply i))
      calc
        ((Measure.pi μ).withDensity fun x => ∏ i, d i (x i)) (Set.univ.pi s)
            = ∫⁻ a in Set.univ.pi s, (∏ i, d i (a i)) ∂Measure.pi μ := by
              rw [MeasureTheory.withDensity_apply _ hbox]
        _ = ∫⁻ a, (Set.univ.pi s).indicator (fun x => ∏ i, d i (x i)) a ∂Measure.pi μ := by
              rw [← MeasureTheory.lintegral_indicator hbox]
        _ = ∫⁻ a, (∏ i, (s i).indicator (d i) (a i)) ∂Measure.pi μ := by
              congr 1
              funext a
              by_cases ha : a ∈ Set.univ.pi s
              · rw [Set.indicator_of_mem ha]
                have hai : ∀ i, a i ∈ s i := fun i => (Set.mem_pi.mp ha) i (Set.mem_univ i)
                exact Finset.prod_congr rfl (fun i hi => by
                  rw [Set.indicator_of_mem (hai i)])
              · rw [Set.indicator_of_notMem ha]
                have hnot : ∃ i, a i ∉ s i := by
                  by_contra hcon
                  push_neg at hcon
                  exact ha (by
                    rw [Set.mem_pi]
                    intro i hi
                    exact hcon i)
                obtain ⟨i, hi⟩ := hnot
                exact (Finset.prod_eq_zero (Finset.mem_univ i)
                  (Set.indicator_of_notMem hi (d i))).symm
        _ = ∏ i, ∫⁻ y, (s i).indicator (d i) y ∂μ i := by
              exact hlin_prod n μ (fun i => (s i).indicator (d i))
                (fun i => (hd i).indicator (hs i))
        _ = ∏ i, ν i (s i) := by
              refine Finset.prod_congr rfl ?_
              intro i hi
              rw [hν i, MeasureTheory.withDensity_apply _ (hs i)]
              exact MeasureTheory.lintegral_indicator (hs i) (d i)
    have hcoord :
        ∀ (s : ℝ) (i : Fin d),
          let δ := s * u i
          let dens : ℝ → ℝ := fun y => Real.exp (δ * y - 2⁻¹ * δ * δ)
          Measurable (fun y => ENNReal.ofReal (dens y)) ∧
          ProbabilityTheory.gaussianReal (s * u i) 1 =
            (ProbabilityTheory.gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal (dens y)) ∧
          ∫⁻ y, ENNReal.ofReal (dens y) ∂ProbabilityTheory.gaussianReal 0 1 = 1 ∧
          ∫⁻ y, (ENNReal.ofReal (dens y)) ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 =
            ENNReal.ofReal (Real.exp (δ ^ 2)) := by
      intro s i
      simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianReal_shift_density_moments
          (1 : ℝ) zero_lt_one 0 (s * u i))
    let μ0 : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let dens : ℝ → Fin d → ℝ → ℝ := fun s i y =>
      Real.exp ((s * u i) * y - 2⁻¹ * (s * u i) * (s * u i))
    let g : ℝ → Vec d → ℝ := fun s x => ∏ i : Fin d, dens s i (x i)
    let F : ℝ → Vec d → ENNReal := fun s x =>
      ∏ i : Fin d, ENNReal.ofReal (dens s i (x i))
    let Q : ℝ → ℝ := fun s => ∏ i : Fin d, Real.exp ((s * u i) ^ 2)
    let P0 : Measure (Vec d) := Measure.pi (fun _ : Fin d => μ0)
    have hdens_meas : ∀ s i, Measurable (dens s i) := by
      intro s i
      dsimp [dens]
      fun_prop
    have hg_meas : ∀ s, Measurable (g s) := by
      intro s
      have h := Finset.measurable_prod (Finset.univ : Finset (Fin d))
        (f := fun (i : Fin d) (x : Vec d) => dens s i (x i))
        (fun i hi => (hdens_meas s i).comp (measurable_pi_apply i))
      simpa [g] using h
    have hg_nonneg : ∀ s x, 0 ≤ g s x := by
      intro s x
      dsimp [g]
      exact Finset.prod_nonneg (fun i hi => (Real.exp_pos _).le)
    have hofReal_prod : ∀ (t : Finset (Fin d)) (f : Fin d → ℝ), (∀ i, 0 ≤ f i) →
        ENNReal.ofReal (∏ i ∈ t, f i) = ∏ i ∈ t, ENNReal.ofReal (f i) := by
      intro t f hf
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            ENNReal.ofReal_mul (hf a), ih]
    have hF_eq_g : ∀ s x, F s x = ENNReal.ofReal (g s x) := by
      intro s x
      dsimp [F, g]
      exact (hofReal_prod Finset.univ (fun i => dens s i (x i))
        (fun i => (Real.exp_pos _).le)).symm
    have hQ_eq : ∀ s, Q s = Real.exp (s ^ 2 * (∑ i : Fin d, (u i) ^ 2)) := by
      intro s
      dsimp [Q]
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    have hlin_F1 : ∀ s, ∫⁻ x, F s x ∂P0 = 1 := by
      intro s
      have hmeas : ∀ i, Measurable (fun y : ℝ => ENNReal.ofReal (dens s i y)) := by
        intro i
        simpa [dens] using (hcoord s i).1
      have h := hlin_prod d (fun _ : Fin d => μ0)
        (fun i y => ENNReal.ofReal (dens s i y)) hmeas
      rw [show Measure.pi (fun _ : Fin d => μ0) = P0 by rfl] at h
      rw [show F s = fun x => ∏ i : Fin d, ENNReal.ofReal (dens s i (x i)) by rfl, h]
      apply Finset.prod_eq_one
      intro i hi
      simpa [μ0, dens] using (hcoord s i).2.2.1
    have hlin_F2 : ∀ s, ∫⁻ x, (F s x) ^ 2 ∂P0 = ENNReal.ofReal (Q s) := by
      intro s
      have hmeas : ∀ i, Measurable (fun y : ℝ => (ENNReal.ofReal (dens s i y)) ^ 2) := by
        intro i
        have h1 : Measurable (fun y : ℝ => ENNReal.ofReal (dens s i y)) := by
          simpa [dens] using (hcoord s i).1
        simpa [pow_two] using h1.mul h1
      have h := hlin_prod d (fun _ : Fin d => μ0)
        (fun i y => (ENNReal.ofReal (dens s i y)) ^ 2) hmeas
      rw [show Measure.pi (fun _ : Fin d => μ0) = P0 by rfl] at h
      have hprod_pow : (fun x : Vec d =>
          (∏ i : Fin d, ENNReal.ofReal (dens s i (x i))) ^ 2) =
          fun x => ∏ i : Fin d, (ENNReal.ofReal (dens s i (x i))) ^ 2 := by
        funext x
        rw [Finset.prod_pow]
      rw [show F s = fun x => ∏ i : Fin d, ENNReal.ofReal (dens s i (x i)) by rfl]
      rw [hprod_pow, h]
      have hstep : ∀ i, ∫⁻ y, (ENNReal.ofReal (dens s i y)) ^ 2 ∂μ0 =
          ENNReal.ofReal (Real.exp ((s * u i) ^ 2)) := by
        intro i
        simpa [μ0, dens] using (hcoord s i).2.2.2
      rw [Finset.prod_congr rfl (fun i hi => hstep i)]
      rw [← hofReal_prod Finset.univ (fun i : Fin d => Real.exp ((s * u i) ^ 2))
        (fun i => (Real.exp_pos _).le)]
    have hF_meas : ∀ s, Measurable (F s) := by
      intro s
      have h := Finset.measurable_prod (Finset.univ : Finset (Fin d))
        (f := fun (i : Fin d) (x : Vec d) => ENNReal.ofReal (dens s i (x i)))
        (fun i hi => by
          have hi' : Measurable (fun y : ℝ => ENNReal.ofReal (dens s i y)) := by
            simpa [dens] using (hcoord s i).1
          exact hi'.comp (measurable_pi_apply i))
      simpa [F] using h
    have hQ_nonneg : ∀ s, 0 ≤ Q s := by
      intro s
      dsimp [Q]
      exact Finset.prod_nonneg (fun i hi => (Real.exp_pos _).le)
    have hint_g : ∀ s, Integrable (g s) P0 := by
      intro s
      have hlint : ∫⁻ x, F s x ∂P0 ≠ ⊤ := by
        rw [hlin_F1 s]
        exact ENNReal.one_ne_top
      have h := MeasureTheory.integrable_toReal_of_lintegral_ne_top
        (hF_meas s).aemeasurable hlint
      have hfun : (fun x => (F s x).toReal) = g s := by
        funext x
        rw [hF_eq_g s x]
        exact ENNReal.toReal_ofReal (hg_nonneg s x)
      rwa [hfun] at h
    have hint_g2 : ∀ s, Integrable (fun x => (g s x) ^ 2) P0 := by
      intro s
      have hF2m : Measurable (fun x => (F s x) ^ 2) := by
        simpa [pow_two] using (hF_meas s).mul (hF_meas s)
      have hpoint : (fun x => ENNReal.ofReal ((g s x) ^ 2)) =
          fun x => (F s x) ^ 2 := by
        funext x
        rw [ENNReal.ofReal_pow (hg_nonneg s x) 2, ← hF_eq_g s x]
      have hofme : Measurable (fun x => ENNReal.ofReal ((g s x) ^ 2)) := by
        rw [hpoint]
        exact hF2m
      have hlint : ∫⁻ x, ENNReal.ofReal ((g s x) ^ 2) ∂P0 ≠ ⊤ := by
        rw [hpoint, hlin_F2 s]
        exact ENNReal.ofReal_ne_top
      have h := MeasureTheory.integrable_toReal_of_lintegral_ne_top
        hofme.aemeasurable hlint
      have hfun : (fun x => (ENNReal.ofReal ((g s x) ^ 2)).toReal) =
          fun x => (g s x) ^ 2 := by
        funext x
        exact ENNReal.toReal_ofReal (sq_nonneg _)
      rwa [hfun] at h
    have hreal_g1 : ∀ s, ∫ x, g s x ∂P0 = 1 := by
      intro s
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (hg_nonneg s))
        (hg_meas s).aestronglyMeasurable]
      have hlint : ∫⁻ x, ENNReal.ofReal (g s x) ∂P0 = 1 := by
        have hfun : (fun x => ENNReal.ofReal (g s x)) = F s := by
          funext x
          exact (hF_eq_g s x).symm
        rw [hfun, hlin_F1 s]
      rw [hlint]
      simp
    have hreal_g2 : ∀ s, ∫ x, (g s x) ^ 2 ∂P0 = Q s := by
      intro s
      have hg2m : Measurable (fun x => (g s x) ^ 2) := by
        simpa [pow_two] using (hg_meas s).mul (hg_meas s)
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (fun x => sq_nonneg (g s x)))
        hg2m.aestronglyMeasurable]
      have hpoint : (fun x => ENNReal.ofReal ((g s x) ^ 2)) =
          fun x => (F s x) ^ 2 := by
        funext x
        rw [ENNReal.ofReal_pow (hg_nonneg s x) 2, ← hF_eq_g s x]
      rw [hpoint, hlin_F2 s, ENNReal.toReal_ofReal (hQ_nonneg s)]
    have hint_sq : ∀ s, Integrable (fun x => (g s x - 1) ^ 2) P0 := by
      intro s
      have h2g : Integrable (fun x => 2 * g s x) P0 := (hint_g s).const_mul 2
      have h := ((hint_g2 s).sub h2g).add (integrable_const (1 : ℝ))
      convert h using 1
      funext x
      dsimp
      ring
    have hint_abs : ∀ s, Integrable (fun x => |g s x - 1|) P0 := by
      intro s
      exact ((hint_g s).sub (integrable_const (1 : ℝ))).abs
    have hreal_E : ∀ s, ∫ x, (g s x - 1) ^ 2 ∂P0 = Q s - 1 := by
      intro s
      have h2g : Integrable (fun x => 2 * g s x) P0 := (hint_g s).const_mul 2
      have hsub : Integrable (fun x => (g s x) ^ 2 - 2 * g s x) P0 :=
        (hint_g2 s).sub h2g
      calc
        ∫ x, (g s x - 1) ^ 2 ∂P0
            = ∫ x, ((g s x) ^ 2 - 2 * g s x + 1) ∂P0 := by
                congr 1
                funext x
                ring
        _ = ∫ x, ((g s x) ^ 2 - 2 * g s x) ∂P0 + ∫ x, (1 : ℝ) ∂P0 := by
                rw [MeasureTheory.integral_add hsub (integrable_const (1 : ℝ))]
        _ = (∫ x, (g s x) ^ 2 ∂P0 - ∫ x, 2 * g s x ∂P0) + ∫ x, (1 : ℝ) ∂P0 := by
                rw [MeasureTheory.integral_sub (hint_g2 s) h2g]
        _ = (Q s - 2 * ∫ x, g s x ∂P0) + ∫ x, (1 : ℝ) ∂P0 := by
                rw [MeasureTheory.integral_const_mul, hreal_g2 s]
        _ = Q s - 1 := by
                rw [hreal_g1 s]
                have hprob : P0 Set.univ = 1 := by
                  dsimp [P0, μ0]
                  simp
                have honeint : ∫ x, (1 : ℝ) ∂P0 = 1 := by
                  simp [Measure.real, P0, μ0]
                rw [honeint]
                ring
    have hamgm : ∀ (x t : ℝ), 0 < t →
        |x| ≤ t * x ^ 2 / 2 + 1 / (2 * t) := by
      intro x t ht
      have hsq : 0 ≤ (t * |x| - 1) ^ 2 := sq_nonneg _
      have hmul : 2 * t * |x| ≤ t ^ 2 * x ^ 2 + 1 := by
        nlinarith [hsq, sq_abs x]
      have heq : t * x ^ 2 / 2 + 1 / (2 * t) = (t ^ 2 * x ^ 2 + 1) / (2 * t) := by
        field_simp
      rw [heq, le_div_iff₀ (by positivity)]
      nlinarith [hmul]
    let B : ℝ → ℝ := fun s => ∫ x, |g s x - 1| ∂P0
    have hB_bound : ∀ s, B s ≤ Real.sqrt (Q s - 1) + s ^ 2 / 2 := by
      intro s
      by_cases hs : s = 0
      · subst hs
        have hg0 : g 0 = fun _ : Vec d => (1 : ℝ) := by
          funext x
          dsimp [g, dens]
          simp
        simp [B, hg0]
      · have hE_nonneg : 0 ≤ Q s - 1 := by
          rw [← hreal_E s]
          exact MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
        have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
        let D : ℝ := Real.sqrt (Q s - 1) + s ^ 2
        have hDpos : 0 < D := by
          dsimp [D]
          nlinarith [Real.sqrt_nonneg (Q s - 1), hs2]
        let t : ℝ := 1 / D
        have ht : 0 < t := by positivity
        have hrhs_int : Integrable (fun x => (t / 2) * (g s x - 1) ^ 2 + 1 / (2 * t)) P0 :=
          ((hint_sq s).const_mul (t / 2)).add (integrable_const (1 / (2 * t)))
        have hpoint : ∀ x, |g s x - 1| ≤
            (t / 2) * (g s x - 1) ^ 2 + 1 / (2 * t) := by
          intro x
          have h := hamgm (g s x - 1) t ht
          field_simp [t] at h ⊢
          nlinarith [h]
        have hint_le := MeasureTheory.integral_mono_ae (hint_abs s) hrhs_int
          (Filter.Eventually.of_forall hpoint)
        have hrhs_eval :
            ∫ x, ((t / 2) * (g s x - 1) ^ 2 + 1 / (2 * t)) ∂P0 =
              (t / 2) * (Q s - 1) + 1 / (2 * t) := by
          rw [MeasureTheory.integral_add ((hint_sq s).const_mul (t / 2))
            (integrable_const (1 / (2 * t)))]
          rw [MeasureTheory.integral_const_mul, hreal_E s]
          have hprob : P0 Set.univ = 1 := by
            dsimp [P0, μ0]
            simp
          have hconst : ∫ x, (1 / (2 * t) : ℝ) ∂P0 = 1 / (2 * t) := by
            simp [Measure.real, P0, μ0]
          rw [hconst]
        have hsqrt_le : Real.sqrt (Q s - 1) ≤ D := by
          dsimp [D]
          nlinarith [sq_nonneg s]
        have hdiv_le : (Q s - 1) / (2 * D) ≤ Real.sqrt (Q s - 1) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hsq : (Real.sqrt (Q s - 1)) ^ 2 = Q s - 1 := Real.sq_sqrt hE_nonneg
          have hsn := Real.sqrt_nonneg (Q s - 1)
          nlinarith [hsq, hsqrt_le, hsn, hDpos]
        calc
          B s ≤ (t / 2) * (Q s - 1) + 1 / (2 * t) := by
                calc
                  B s ≤ ∫ x, ((t / 2) * (g s x - 1) ^ 2 + 1 / (2 * t)) ∂P0 := by
                        simpa [B] using hint_le
                  _ = (t / 2) * (Q s - 1) + 1 / (2 * t) := hrhs_eval
          _ = (Q s - 1) / (2 * D) + D / 2 := by
                dsimp [t]
                field_simp [ne_of_gt hDpos]
          _ ≤ Real.sqrt (Q s - 1) + s ^ 2 / 2 := by
                have hD_eq : D / 2 = Real.sqrt (Q s - 1) / 2 + s ^ 2 / 2 := by
                  dsimp [D]
                  ring
                rw [hD_eq]
                nlinarith [hdiv_le]
    have hγs_density : ∀ s : ℝ,
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (s • u) (1 : Matrix (Fin d) (Fin d) ℝ) =
          P0.withDensity (F s) := by
      intro s
      have hd : ∀ i : Fin d, Measurable (fun y : ℝ => ENNReal.ofReal (dens s i y)) := by
        intro i
        simpa [dens] using (hcoord s i).1
      have hν : ∀ i : Fin d,
          ProbabilityTheory.gaussianReal (s * u i) 1 =
            μ0.withDensity (fun y : ℝ => ENNReal.ofReal (dens s i y)) := by
        intro i
        simpa [μ0, dens] using (hcoord s i).2.1
      have h := hprod_density d (fun _ : Fin d => μ0)
        (fun i : Fin d => ProbabilityTheory.gaussianReal (s * u i) 1)
        (fun i y => ENNReal.ofReal (dens s i y)) hd hν
      rw [hγs s]
      simpa [P0, F] using h
    have hreal_sA : ∀ (s : ℝ) (A : Set (Vec d)), MeasurableSet A →
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (s • u) (1 : Matrix (Fin d) (Fin d) ℝ)).real A =
          ∫ x in A, g s x ∂P0 := by
      intro s A hA
      rw [hγs_density s]
      have hrew : (P0.withDensity (F s)).real A = (∫⁻ x in A, F s x ∂P0).toReal := by
        change ((P0.withDensity (F s)) A).toReal = _
        rw [MeasureTheory.withDensity_apply _ hA]
      rw [hrew]
      have hnonneg : 0 ≤ᶠ[ae (P0.restrict A)] g s :=
        Filter.Eventually.of_forall (hg_nonneg s)
      have hmeas : AEStronglyMeasurable (g s) (P0.restrict A) :=
        (hg_meas s).aestronglyMeasurable
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
      congr 1
      have hfun : (fun x => ENNReal.ofReal (g s x)) = F s := by
        funext x
        exact (hF_eq_g s x).symm
      rw [hfun]
    have hreal_0A : ∀ (A : Set (Vec d)), MeasurableSet A →
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            ((0 : ℝ) • u) (1 : Matrix (Fin d) (Fin d) ℝ)).real A =
          ∫ x in A, (1 : ℝ) ∂P0 := by
      intro A hA
      have h0 : Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          ((0 : ℝ) • u) (1 : Matrix (Fin d) (Fin d) ℝ) = P0 := by
        simpa [P0, μ0] using hγ0
      rw [h0]
      change (P0 A).toReal = _
      have h := MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (μ := P0.restrict A) (f := fun _ : Vec d => (1 : ℝ))
        (Filter.Eventually.of_forall (fun _ => zero_le_one))
        (aestronglyMeasurable_const :
          AEStronglyMeasurable (fun _ : Vec d => (1 : ℝ)) (P0.restrict A))
      rw [h]
      congr 1
      simp [Measure.restrict_apply, hA]
    have hdiff_bound : ∀ (s : ℝ) (A : Set (Vec d)), MeasurableSet A →
        |(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (s • u) (1 : Matrix (Fin d) (Fin d) ℝ)).real A -
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              ((0 : ℝ) • u) (1 : Matrix (Fin d) (Fin d) ℝ)).real A| ≤ B s := by
      intro s A hA
      rw [hreal_sA s A hA, hreal_0A A hA]
      have hint_gA : Integrable (g s) (P0.restrict A) :=
        (hint_g s).mono_measure Measure.restrict_le_self
      have hint_oneA : Integrable (fun _ : Vec d => (1 : ℝ)) (P0.restrict A) :=
        integrable_const (1 : ℝ)
      have hint_absA : Integrable (fun x => |g s x - 1|) (P0.restrict A) :=
        (hint_gA.sub hint_oneA).abs
      have hdiff : ∫ x in A, g s x ∂P0 - ∫ x in A, (1 : ℝ) ∂P0 =
          ∫ x in A, (g s x - 1) ∂P0 := by
        rw [MeasureTheory.integral_sub hint_gA hint_oneA]
      rw [hdiff]
      calc
        |∫ x in A, (g s x - 1) ∂P0|
            ≤ ∫ x in A, |g s x - 1| ∂P0 := MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ x, |g s x - 1| ∂P0 := MeasureTheory.setIntegral_le_integral
              (hint_abs s) (Filter.Eventually.of_forall (fun x => abs_nonneg _))
    let R : ℝ → ℝ := fun s => Real.sqrt (Q s - 1) + s ^ 2 / 2
    have hB_boundR : ∀ s, B s ≤ R s := by
      intro s
      simpa [R] using hB_bound s
    have hR_lim : Tendsto R (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hs : Tendsto (fun s : ℝ => s ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have hid : Tendsto (fun s : ℝ => s) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := tendsto_id
        simpa using hid.pow 2
      have harg : Tendsto (fun s : ℝ => s ^ 2 * (∑ i : Fin d, (u i) ^ 2))
          (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using hs.mul_const (∑ i : Fin d, (u i) ^ 2)
      have hexp := (Real.continuous_exp.tendsto (0 : ℝ)).comp harg
      have hQlim : Tendsto Q (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) := by
        have hQfun : (fun s : ℝ => Real.exp (s ^ 2 * (∑ i : Fin d, (u i) ^ 2))) = Q := by
          funext s
          exact (hQ_eq s).symm
        simpa [Function.comp_def, hQfun] using hexp
      have hsub : Tendsto (fun s : ℝ => Q s - 1) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 (1 : ℝ)) :=
          tendsto_const_nhds
        have := hQlim.sub h1
        simpa using this
      have hsqrt : Tendsto (fun s : ℝ => Real.sqrt (Q s - 1)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsub
        simpa using this
      have hs2 : Tendsto (fun s : ℝ => s ^ 2 / 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have := hs.mul_const (2⁻¹ : ℝ)
        simpa [div_eq_mul_inv] using this
      simpa [R] using hsqrt.add hs2
    let Sfun : ℝ → Set ℝ := fun s =>
      { r : ℝ | ∃ A : Set (Vec d), MeasurableSet A ∧
        r = |(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (s • u) (1 : Matrix (Fin d) (Fin d) ℝ)).real A -
             (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                ((0 : ℝ) • u) (1 : Matrix (Fin d) (Fin d) ℝ)).real A| }
    let Tf : ℝ → ℝ := fun s => sSup (Sfun s)
    have hT_between : ∀ s : ℝ, 0 ≤ Tf s ∧ Tf s ≤ R s := by
      intro s
      have h0S : (0 : ℝ) ∈ Sfun s := by
        refine ⟨∅, MeasurableSet.empty, ?_⟩
        simp
      have hupper : ∀ r ∈ Sfun s, r ≤ R s := by
        intro r hr
        rcases hr with ⟨A, hA, rfl⟩
        exact le_trans (hdiff_bound s A hA) (hB_boundR s)
      have hbdd : BddAbove (Sfun s) := ⟨R s, hupper⟩
      have hTnonneg : 0 ≤ sSup (Sfun s) := le_csSup hbdd h0S
      have hTle : sSup (Sfun s) ≤ R s := csSup_le ⟨0, h0S⟩ hupper
      exact ⟨hTnonneg, hTle⟩
    change Tendsto Tf (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hRevent : ∀ᶠ s in 𝓝 (0 : ℝ), dist (R s) 0 < ε :=
      (Metric.tendsto_nhds.mp hR_lim) ε hε
    filter_upwards [hRevent] with s hs
    have hT := hT_between s
    have hRnonneg : 0 ≤ R s := le_trans hT.1 hT.2
    rw [Real.dist_eq] at hs ⊢
    rw [sub_zero, abs_of_nonneg hRnonneg] at hs
    rw [sub_zero, abs_of_nonneg hT.1]
    exact lt_of_le_of_lt hT.2 hs
  /- @proof-region region.target-node.session.17586fbd150fd4e3 end -/

end Statlib.Imported

