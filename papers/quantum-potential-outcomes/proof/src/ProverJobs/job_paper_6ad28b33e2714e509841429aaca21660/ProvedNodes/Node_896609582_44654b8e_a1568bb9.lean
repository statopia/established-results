import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ProvedNodes.Node_1086127612_13858130_2bbe507f
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ProvedNodes.Node_336890878_0a586c8c_d5926fbe
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660



open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CLTTrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CLTTrial))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem assignment_gaussian_limit_44654b8e : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    (arms : Finset (S × R))
    (n : ℕ → ℕ) (hnTwo : ∀ k : ℕ, 2 ≤ n k) (hn : Tendsto n atTop atTop)
    (size : ℕ → CLTArm arms → ℕ)
    (hsizePos : ∀ (k : ℕ) (g : CLTArm arms), 0 < size k g)
    (hsizeSum : ∀ k : ℕ, (∑ g : CLTArm arms, size k g) = n k)
    {Ω : ℕ → Type*} [mΩ : ∀ k : ℕ, MeasurableSpace (Ω k)]
    (P : (k : ℕ) → ProbabilityMeasure (Ω k))
    (alloc : (k : ℕ) → Ω k → Fin (n k) → CLTArm arms)
    (halloc : ∀ k : ℕ, @Measurable (Ω k) (Fin (n k) → CLTArm arms) (mΩ k) ⊤ (alloc k))
    (hcomplete : by
      classical
      exact ∀ (k : ℕ) (gamma : Fin (n k) → CLTArm arms),
        let valid : (Fin (n k) → CLTArm arms) → Prop :=
          fun delta => ∀ g : CLTArm arms, (assigned delta g).card = size k g
        (P k).toMeasure.real {ω : Ω k | alloc k ω = gamma} =
          if valid gamma then ((Finset.univ.filter valid).card : ℝ)⁻¹ else 0)
    (pi : CLTArm arms → ℝ)
    (hpi : ∀ g : CLTArm arms, 0 < pi g ∧
      Tendsto (fun k : ℕ => (size k g : ℝ) / (n k : ℝ)) atTop (𝓝 (pi g)))
    (x : (k : ℕ) → CLTArm arms → Fin (n k) → ℝ)
    (hbounded : ∃ B : ℝ, 0 < B ∧
      ∀ (k : ℕ) (g : CLTArm arms) (i : Fin (n k)), |x k g i| ≤ B)
    (covLimit : CLTArm arms → CLTArm arms → ℝ)
    (hcov : ∀ g h : CLTArm arms,
      Tendsto (fun k : ℕ => cltPopCov (x k g) (x k h)) atTop (𝓝 (covLimit g h)))
    (c : CLTArm arms → ℝ) (a : ℝ) (ha : 0 ≤ a),
    let D : (k : ℕ) → Ω k → ℝ := fun k ω =>
      ∑ g : CLTArm arms, c g *
        ((∑ i ∈ assigned (alloc k ω) g, x k g i) / (size k g : ℝ) - cltPopMean (x k g))
    Tendsto (fun k : ℕ => (n k : ℝ) * ProbabilityTheory.variance (D k) (P k).toMeasure)
        atTop (𝓝 a) →
    ∀ t : ℝ, Tendsto
      (fun k : ℕ => ∫ ω : Ω k,
        Complex.exp (((t * (Real.sqrt (n k : ℝ) * D k ω) : ℝ) : ℂ) * Complex.I)
          ∂(P k).toMeasure)
      atTop (𝓝 (Complex.exp ((-(t ^ (2 : ℕ) * a) / 2 : ℝ) : ℂ))) := by
  /- @proof-region region.target-node.session.ecccc6cdfaf31c79 begin -/
  classical
  intro S R _ _ arms n hnTwo hn size hsizePos hsizeSum Ω mΩ P alloc halloc hcomplete
    pi hpi x hbounded covLimit hcov c a ha D hvar t
  let Q := Fintype.card (CLTArm arms)
  have hnpos (k : ℕ) : 0 < (n k : ℝ) := by exact_mod_cast (show 0 < n k by have := hnTwo k; omega)
  have hpiSum : ∑ g, pi g = 1 := by
    have hrow (k : ℕ) : ∑ g, (size k g : ℝ) / (n k : ℝ) = 1 := by
      rw [← Finset.sum_div]
      have hcast : (∑ g, (size k g : ℝ)) = (n k : ℝ) := by exact_mod_cast hsizeSum k
      rw [hcast, div_self (hnpos k).ne']
    have hlim : ∀ s : Finset (CLTArm arms), Tendsto
        (fun k => ∑ g ∈ s, (size k g : ℝ) / (n k : ℝ)) atTop (𝓝 (∑ g ∈ s, pi g)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      | @insert g s hg ih => simpa only [Finset.sum_insert hg] using (hpi g).2.add ih
    have H := hlim Finset.univ
    simp_rw [hrow] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  by_cases hQ : 2 ≤ Q
  · let e : CLTArm arms ≃ Fin Q := Fintype.equivFin _
    let L (k : ℕ) (ω : Ω k) (i : Fin (n k)) := e (alloc k ω i)
    let sz (k : ℕ) (q : Fin Q) := size k (e.symm q)
    let Y (k : ℕ) (i : Fin (n k)) (q : Fin Q) := x k (e.symm q) i
    let A (q : Fin Q) (_ : Fin 1) := c (e.symm q)
    have hsz (k : ℕ) : (∑ q, sz k q) = n k := by
      rw [← hsizeSum k]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    have hL (k : ℕ) : @Measurable (Ω k) (Fin (n k) → Fin Q) (mΩ k) ⊤ (L k) := by
      letI : MeasurableSpace (Fin (n k) → CLTArm arms) := ⊤
      letI : MeasurableSpace (Fin (n k) → Fin Q) := ⊤
      have h : Measurable (fun b : Fin (n k) → CLTArm arms => fun i => e (b i)) := by
        intro s hs
        trivial
      exact h.comp (halloc k)
    have hshare (q : Fin Q) : 0 < pi (e.symm q) ∧ pi (e.symm q) < 1 ∧
        Tendsto (fun k => (sz k q : ℝ) / (n k : ℝ)) atTop (𝓝 (pi (e.symm q))) := by
      refine ⟨(hpi _).1, ?_, (hpi _).2⟩
      have hcard : 2 ≤ Fintype.card (CLTArm arms) := hQ
      have hnot : ¬ Subsingleton (CLTArm arms) := by
        intro H
        have H' := Fintype.card_le_one_iff_subsingleton.mpr H
        omega
      let g := e.symm q
      have hex : ∃ h : CLTArm arms, h ≠ g := by
        by_contra! H
        exact hnot ⟨fun p r => (H p).trans (H r).symm⟩
      obtain ⟨j, hj⟩ := hex
      have hjmem : j ∈ (Finset.univ : Finset (CLTArm arms)).erase g := by simp [hj]
      have hlt : 0 < ∑ h ∈ (Finset.univ : Finset (CLTArm arms)).erase g, pi h := by
        have hle : pi j ≤ ∑ h ∈ (Finset.univ : Finset (CLTArm arms)).erase g, pi h := by
          exact Finset.single_le_sum (fun h _ => (hpi h).1.le) hjmem
        exact (hpi j).1.trans_le hle
      have hs := Finset.sum_erase_add Finset.univ pi (Finset.mem_univ g)
      rw [hpiSum] at hs
      change pi g < 1
      linarith
    let E (k : ℕ) : (Fin (n k) → CLTArm arms) ≃ (Fin (n k) → Fin Q) :=
      Equiv.piCongrRight (fun _ => e)
    have hfilter (k : ℕ) (b : Fin (n k) → CLTArm arms) (g : CLTArm arms) :
        (Finset.univ.filter (fun i : Fin (n k) => E k b i = e g)) = assigned b g := by
      ext i
      simp [E, assigned, e.injective.eq_iff]
    let va (k : ℕ) (b : Fin (n k) → CLTArm arms) := ∀ g, (assigned b g).card = size k g
    let vb (k : ℕ) (b : Fin (n k) → Fin Q) :=
      ∀ q, (Finset.univ.filter (fun i : Fin (n k) => b i = q)).card = sz k q
    have hvalid (k : ℕ) (b : Fin (n k) → CLTArm arms) : va k b ↔ vb k (E k b) := by
      constructor
      · intro hv q
        have hf := hfilter k b (e.symm q)
        rw [e.apply_symm_apply] at hf
        change (Finset.univ.filter (fun i : Fin (n k) => E k b i = q)).card = size k (e.symm q)
        rw [hf]
        exact hv (e.symm q)
      · intro hv g
        simpa only [vb, sz, e.symm_apply_apply, hfilter] using hv (e g)
    have hcards (k : ℕ) : (Finset.univ.filter (va k)).card = (Finset.univ.filter (vb k)).card := by
      refine Finset.card_bij' (fun b _ => E k b) (fun b _ => (E k).symm b) ?_ ?_ ?_ ?_
      · intro b hb
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (hvalid k b).mp (Finset.mem_filter.mp hb).2
      · intro b hb
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
          (hvalid k ((E k).symm b)).mpr (by rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hb).2)
      · intro b _
        exact (E k).symm_apply_apply b
      · intro b _
        exact (E k).apply_symm_apply b
    have hunif (k : ℕ) (b : Fin (n k) → Fin Q) :
        (P k).toMeasure.real {ω : Ω k | L k ω = b} =
          if vb k b then ((Finset.univ.filter (vb k)).card : ℝ)⁻¹ else 0 := by
      have hs : {ω : Ω k | L k ω = b} = {ω | alloc k ω = (E k).symm b} := by
        ext ω
        change E k (alloc k ω) = b ↔ alloc k ω = (E k).symm b
        rw [← (E k).apply_symm_apply b, (E k).injective.eq_iff, Equiv.symm_apply_apply]
      have hv : va k ((E k).symm b) ↔ vb k b := by simpa using hvalid k ((E k).symm b)
      have H : (P k).toMeasure.real {ω : Ω k | alloc k ω = (E k).symm b} =
          if va k ((E k).symm b) then ((Finset.univ.filter (va k)).card : ℝ)⁻¹ else 0 := by
        exact hcomplete k ((E k).symm b)
      rw [hs, H, hcards]
      by_cases h : vb k b
      · rw [if_pos h, if_pos (hv.mpr h)]
      · rw [if_neg h, if_neg (fun h' => h (hv.mp h'))]
    obtain ⟨B, hB, hb⟩ := hbounded
    have hmean (k : ℕ) (q : Fin Q) : |cltPopMean (fun i => Y k i q)| ≤ B := by
      have H : |∑ i : Fin (n k), Y k i q| ≤ (n k : ℝ) * B := by
        calc
          _ ≤ ∑ i : Fin (n k), |Y k i q| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin (n k), B := Finset.sum_le_sum (fun i _ => hb k (e.symm q) i)
          _ = _ := by simp
      rw [cltPopMean, abs_div, abs_of_pos (hnpos k)]
      exact (div_le_iff₀ (hnpos k)).mpr (by simpa only [mul_comm B] using H)
    let W (k : ℕ) (q : Fin Q) (i : Fin (n k)) :=
      (Y k i q - cltPopMean (fun j => Y k j q)) ^ (2 : ℕ)
    have hw (k : ℕ) (q : Fin Q) (i : Fin (n k)) : 0 ≤ W k q i ∧ W k q i ≤ 4 * B ^ 2 := by
      have H₁ := abs_le.mp (hb k (e.symm q) i)
      have H₂ := abs_le.mp (hmean k q)
      change -B ≤ Y k i q ∧ Y k i q ≤ B at H₁
      let z := Y k i q - cltPopMean (fun j => Y k j q)
      have hlo : -(2 * B) ≤ z := by dsimp [z]; linarith [H₁.1, H₂.2]
      have hhi : z ≤ 2 * B := by dsimp [z]; linarith [H₁.2, H₂.1]
      change 0 ≤ z ^ 2 ∧ z ^ 2 ≤ 4 * B ^ 2
      exact ⟨sq_nonneg z, by nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ z + 2 * B by linarith only [hlo])]⟩
    have hmax : Tendsto (fun k => (⨆ q : Fin Q, ⨆ i : Fin (n k), W k q i) / (n k : ℝ)) atTop (𝓝 0) := by
      have hN : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
      have hc : Tendsto (fun _ : ℕ => 4 * B ^ 2) atTop (𝓝 (4 * B ^ 2)) := tendsto_const_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc.div_atTop hN) ?_ ?_
      · intro k
        let i : Fin (n k) := ⟨0, by have := hnTwo k; omega⟩
        let q : Fin Q := ⟨0, by omega⟩
        letI : Nonempty (Fin (n k)) := ⟨i⟩
        letI : Nonempty (Fin Q) := ⟨q⟩
        have hinner (r : Fin Q) : (⨆ j, W k r j) ≤ 4 * B ^ 2 := ciSup_le (fun j => (hw k r j).2)
        have hbi : BddAbove (Set.range (W k q)) := by
          refine ⟨4 * B ^ 2, ?_⟩
          rintro u ⟨j, hj⟩
          rw [← hj]
          exact (hw k q j).2
        have hbq : BddAbove (Set.range (fun r : Fin Q => ⨆ j, W k r j)) := by
          refine ⟨4 * B ^ 2, ?_⟩
          rintro u ⟨r, hr⟩
          rw [← hr]
          exact hinner r
        exact div_nonneg ((hw k q i).1.trans ((le_ciSup hbi i).trans (le_ciSup hbq q))) (hnpos k).le
      · intro k
        letI : Nonempty (Fin (n k)) := ⟨⟨0, by have := hnTwo k; omega⟩⟩
        letI : Nonempty (Fin Q) := ⟨⟨0, by omega⟩⟩
        exact div_le_div_of_nonneg_right (ciSup_le (fun q => ciSup_le (fun i => (hw k q i).2))) (hnpos k).le
    obtain ⟨V, hV, ⟨G, hGmap, hGlim⟩, _⟩ :=
      ext_complete_randomization_central_limit_theorem_li_6515c10a Q 1 hQ (by decide)
        n hnTwo hn Y sz (fun k q => hsizePos k (e.symm q)) hsz P L hL hunif
        (fun q => pi (e.symm q)) hshare (fun q r => covLimit (e.symm q) (e.symm r))
        (fun q r => hcov (e.symm q) (e.symm r)) hmax A
    let unit (k : ℕ) (i : Fin (n k)) (j : Fin 1) := ∑ q, A q j * Y k i q
    let tau (k : ℕ) (j : Fin 1) := cltPopMean (fun i => unit k i j)
    let H (k : ℕ) (b : Fin (n k) → Fin Q) (j : Fin 1) :=
      ∑ q : Fin Q, A q j * ((∑ i ∈ Finset.univ.filter (fun i : Fin (n k) => b i = q), Y k i q) / (sz k q : ℝ))
    let X (k : ℕ) (ω : Ω k) (j : Fin 1) := Real.sqrt (n k : ℝ) * (H k (L k ω) j - tau k j)
    have hcenter (k : ℕ) (ω : Ω k) : H k (L k ω) 0 - tau k 0 = D k ω := by
      have ht : tau k 0 = ∑ q : Fin Q, A q 0 * cltPopMean (fun i => Y k i q) := by
        simp only [tau, cltPopMean, unit]
        rw [Finset.sum_comm, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro q _
        rw [← Finset.mul_sum]
        ring
      rw [ht]
      unfold H
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      exact Fintype.sum_equiv e.symm _ _ (by
        intro q
        have hf := hfilter k (alloc k ω) (e.symm q)
        rw [e.apply_symm_apply] at hf
        change (Finset.univ.filter (fun i : Fin (n k) => L k ω i = q)) = _ at hf
        simp only [hf, A, Y, sz])
    have hmeas (k : ℕ) (j : Fin 1) : Measurable (fun ω => H k (L k ω) j) := by
      letI : MeasurableSpace (Fin (n k) → Fin Q) := ⊤
      have h : Measurable (fun b => H k b j) := by intro s hs; trivial
      exact h.comp (hL k)
    have hVa : V 0 0 = a := by
      have hvlim : Tendsto (fun k => (n k : ℝ) * covariance
          (fun ω => H k (L k ω) 0) (fun ω => H k (L k ω) 0) (P k).toMeasure) atTop (𝓝 (V 0 0)) :=
        (hV 0 0).1
      have hc (k : ℕ) : covariance (fun ω => H k (L k ω) 0) (fun ω => H k (L k ω) 0) (P k).toMeasure =
          variance (D k) (P k).toMeasure := by
        rw [covariance_self (hmeas k 0).aemeasurable]
        erw [← variance_sub_const (hmeas k 0).aestronglyMeasurable (tau k 0)]
        exact congrArg (fun f => variance f (P k).toMeasure) (funext (hcenter k))
      simp_rw [hc] at hvlim
      exact tendsto_nhds_unique hvlim hvar
    have hg : Measure.map (fun z : Fin 1 → ℝ => z 0) G.toMeasure = gaussianReal 0 (Real.toNNReal a) := by
      simpa only [Fin.sum_univ_one, Pi.one_apply, one_mul, mul_one, hVa] using (hGmap (fun _ => 1)).2
    let f (z : ℝ) := Complex.exp (((t * z : ℝ) : ℂ) * Complex.I)
    have hf : Continuous f := by
      unfold f
      fun_prop
    have hfNorm (z : ℝ) : ‖f z‖ = 1 := by
      simp [f, Complex.norm_exp, Complex.mul_re]
    let F (z : Fin 1 → ℝ) := f (z 0)
    have hF : Continuous F := hf.comp (continuous_apply 0)
    have hX (k : ℕ) : Measurable (X k) := by
      apply measurable_pi_lambda
      intro j
      exact measurable_const.mul ((hmeas k j).sub_const (tau k j))
    have hi (k : ℕ) : Integrable (fun ω => F (X k ω)) (P k).toMeasure :=
      (integrable_const (1 : ℝ)).mono' (hF.measurable.comp (hX k)).aestronglyMeasurable
        (Eventually.of_forall (fun ω => (hfNorm (X k ω 0)).le))
    have hj : Integrable F G.toMeasure :=
      (integrable_const (1 : ℝ)).mono' hF.measurable.aestronglyMeasurable
        (Eventually.of_forall (fun z => (hfNorm (z 0)).le))
    let u (k : ℕ) := ∫ ω : Ω k, F (X k ω) ∂(P k).toMeasure
    let v := ∫ z : Fin 1 → ℝ, F z ∂G.toMeasure
    have hcomp (p : ℂ →L[ℝ] ℝ) (hp : ∀ z : ℂ, |p z| ≤ ‖z‖) :
        Tendsto (fun k => p (u k)) atTop (𝓝 (p v)) := by
      let b : BoundedContinuousFunction (Fin 1 → ℝ) ℝ :=
        BoundedContinuousFunction.mkOfBound ⟨fun z => p (F z), p.continuous.comp hF⟩ 2 (by
          intro z w
          change dist (p (F z)) (p (F w)) ≤ 2
          rw [dist_eq_norm]
          calc
            _ ≤ ‖p (F z)‖ + ‖p (F w)‖ := norm_sub_le _ _
            _ ≤ ‖F z‖ + ‖F w‖ := by simpa only [Real.norm_eq_abs] using add_le_add (hp (F z)) (hp (F w))
            _ = 2 := by change ‖f (z 0)‖ + ‖f (w 0)‖ = 2; rw [hfNorm, hfNorm]; norm_num)
      have H := hGlim b
      change Tendsto (fun k => ∫ ω : Ω k, p (F (X k ω)) ∂(P k).toMeasure)
        atTop (𝓝 (∫ z : Fin 1 → ℝ, p (F z) ∂G.toMeasure)) at H
      have hrow (k : ℕ) : (∫ ω : Ω k, p (F (X k ω)) ∂(P k).toMeasure) = p (u k) :=
        p.integral_comp_comm (hi k)
      rw [p.integral_comp_comm hj] at H
      simp_rw [hrow] at H
      exact H
    have hre : Tendsto (fun k => (u k).re) atTop (𝓝 v.re) := hcomp Complex.reCLM Complex.abs_re_le_norm
    have him : Tendsto (fun k => (u k).im) atTop (𝓝 v.im) := hcomp Complex.imCLM Complex.abs_im_le_norm
    have hlu : Tendsto u atTop (𝓝 v) := by
      have hr := (Complex.continuous_ofReal.tendsto v.re).comp hre
      have hi' := (Complex.continuous_ofReal.tendsto v.im).comp him
      have H := hr.add (hi'.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => Complex.I) atTop (𝓝 Complex.I)))
      simpa only [Function.comp_apply, Complex.re_add_im] using H
    have hu (k : ℕ) : u k = ∫ ω : Ω k,
        Complex.exp (((t * (Real.sqrt (n k : ℝ) * D k ω) : ℝ) : ℂ) * Complex.I) ∂(P k).toMeasure := by
      change (∫ ω : Ω k, f (Real.sqrt (n k : ℝ) * (H k (L k ω) 0 - tau k 0)) ∂(P k).toMeasure) = _
      simp only [hcenter, f]
    have hv : v = Complex.exp ((-(t ^ (2 : ℕ) * a) / 2 : ℝ) : ℂ) := by
      have hm : Measurable (fun z : Fin 1 → ℝ => z 0) := (continuous_apply 0).measurable
      have Hmap := integral_map (μ := G.toMeasure) hm.aemeasurable
        (hf.measurable.aestronglyMeasurable (μ := Measure.map (fun z : Fin 1 → ℝ => z 0) G.toMeasure))
      rw [hg] at Hmap
      change (∫ z : ℝ, f z ∂gaussianReal 0 (Real.toNNReal a)) = v at Hmap
      rw [← Hmap]
      have Hchar : charFun (gaussianReal 0 (Real.toNNReal a)) t = ∫ z : ℝ, f z ∂gaussianReal 0 (Real.toNNReal a) := by
        simp only [charFun_apply_real, f, Complex.ofReal_mul]
      rw [← Hchar, charFun_gaussianReal]
      congr 1
      rw [Real.toNNReal_of_nonneg ha]
      push_cast
      ring
    rw [hv] at hlu
    convert hlu using 1
    exact (funext hu).symm
  · have hsub : Subsingleton (CLTArm arms) := by
      apply Fintype.card_le_one_iff_subsingleton.mp
      change Q ≤ 1
      omega
    have hsz (k : ℕ) (g : CLTArm arms) : size k g = n k := by
      calc
        size k g = ∑ b : CLTArm arms, size k b := by
          symm
          apply Finset.sum_eq_single g
          · intro b hb hbg
            exact (hbg (hsub.elim b g)).elim
          · simp
        _ = n k := hsizeSum k
    have hD (k : ℕ) (ω : Ω k) : D k ω = 0 := by
      have hass : ∀ j : CLTArm arms, assigned (alloc k ω) j = Finset.univ := by
        intro j
        apply Finset.filter_true_of_mem
        intro i _
        exact hsub.elim _ _
      simp [D, hass, hsz, cltPopMean]
    have hzero (k : ℕ) : D k = 0 := funext (hD k)
    have haz : a = 0 := by
      simp_rw [hzero, variance_zero, mul_zero] at hvar
      exact tendsto_nhds_unique hvar tendsto_const_nhds
    simpa [hD, haz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
  /- @proof-region region.target-node.session.ecccc6cdfaf31c79 end -/

end

end Statlib.Imported

