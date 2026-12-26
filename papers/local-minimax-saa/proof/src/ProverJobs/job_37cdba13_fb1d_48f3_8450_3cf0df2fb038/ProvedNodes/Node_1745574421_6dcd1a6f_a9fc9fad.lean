import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base

open Filter MeasureTheory Topology
open scoped BigOperators
open Statlib.Imported
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

open Filter MeasureTheory Topology
open scoped BigOperators
namespace Statlib.Imported
open LocalGaussianRegret

set_option autoImplicit false in
theorem bounded_prior_posterior_quadratic_6dcd1a6f : ∀ (d : ℕ) (M : ℝ) (hM : 0 < M) (p : Prior d M)
    (lower upper : ℝ) (hLower : 0 < lower) (hBounds : lower ≤ upper)
    (A : Mat d) (hA : A ∈ covClass d lower upper),
    let ν : Measure (Vec d × Vec d) := shiftLaw p.val A
    let T : Vec d × Vec d → Vec d := Prod.fst
    let m : Vec d × Vec d → Vec d := posteriorMean p.val A
    (∀ᵐ q ∂ν, ‖T q‖ ≤ M ∧ ‖m q‖ ≤ M) ∧
    (∀ H : Mat d, H.transpose = H →
      (∫ q, (quadratic H (T q) - quadratic H (m q)) ∂ν) =
        (∫ q, quadratic H (T q - m q) ∂ν)) := by
  /- @proof-region region.target-node.session.63b3d7a18d64a718 begin -/
  intro d M hM p lower upper hLower hBounds A hA ν T m
  let G : Unit → MeasurableSpace (Vec d × Vec d) := fun _ =>
    MeasurableSpace.comap (fun q : Vec d × Vec d => q.1 + q.2)
      (inferInstance : MeasurableSpace (Vec d))
  have hY : Measurable (fun q : Vec d × Vec d => q.1 + q.2) :=
    measurable_fst.add measurable_snd
  have hG : G () ≤ (inferInstance : MeasurableSpace (Vec d × Vec d)) :=
    measurable_iff_comap_le.mp hY
  have hm : m = MeasureTheory.condExp (G ()) ν T := rfl
  have hTmeas : @Measurable (Vec d × Vec d) (Vec d) Prod.instMeasurableSpace _ T := measurable_fst
  haveI hnoise : IsFiniteMeasure (gaussianLaw (0 : Vec d) A) := by
    haveI hbase : IsFiniteMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d).ofLp A) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      split
      · exact Measure.isFiniteMeasure_map _ _
      · infer_instance
    unfold gaussianLaw
    exact Measure.isFiniteMeasure_map _ _
  haveI hν : IsFiniteMeasure ν := by
    change IsFiniteMeasure ((p.val : Measure (Vec d)).prod (gaussianLaw (0 : Vec d) A))
    infer_instance
  have hT : ∀ᵐ q ∂ν, ‖T q‖ ≤ M := by
    change ∀ᵐ q ∂((p.val : Measure (Vec d)).prod (gaussianLaw (0 : Vec d) A)), ‖q.1‖ ≤ M
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (measurable_fst.norm) measurable_const)).2
    have hp : ∀ᵐ t ∂(p.val : Measure (Vec d)), ‖t‖ ≤ M := p.property
    exact hp.mono (fun t ht => Filter.Eventually.of_forall (fun _ => ht))
  have hiT : Integrable T ν := Integrable.of_bound hTmeas.aestronglyMeasurable M hT
  have hms : @StronglyMeasurable (Vec d × Vec d) (Vec d) _ (G ()) m := by
    rw [hm]
    exact stronglyMeasurable_condExp
  have hmmeas : Measurable m := (hms.mono hG).measurable
  have htest (L : Vec d →L[ℝ] ℝ) : ∀ᵐ q ∂ν, L (m q) ≤ ‖L‖ * M := by
    let C := ‖L‖ * M
    have hc : (fun _ : Vec d × Vec d => C) = MeasureTheory.condExp (G ()) ν (fun _ => C) :=
      (condExp_const hG C).symm
    have ha : ∀ᵐ q ∂ν, L (T q) ≤ C := by
      filter_upwards [hT] with q hq
      calc
        L (T q) ≤ ‖L (T q)‖ := le_abs_self _
        _ ≤ ‖L‖ * ‖T q‖ := L.le_opNorm _
        _ ≤ C := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    rw [hm]
    have he := L.comp_condExp_comm (m := G ()) hiT
    have hle := condExp_mono (m := G ()) (L.integrable_comp hiT)
      (integrable_const (μ := ν) C) ha
    rw [← hc] at hle
    filter_upwards [he, hle] with q hq hq'
    exact hq.le.trans hq'
  have hmb : ∀ᵐ q ∂ν, ‖m q‖ ≤ M := by
    obtain ⟨s, hs, hd⟩ := TopologicalSpace.SeparableSpace.exists_countable_dense (α := Vec d)
    haveI := hs.to_subtype
    have ha : ∀ᵐ q ∂ν, ∀ a : s, inner ℝ (m q) a.val ≤ ‖a.val‖ * M := by
      apply ae_all_iff.mpr
      intro a
      simpa only [innerSL_apply_norm, innerSL_apply_apply, real_inner_comm a.val] using
        htest (innerSL ℝ a.val)
    filter_upwards [ha] with q hq
    have hc : IsClosed {a : Vec d | inner ℝ (m q) a ≤ ‖a‖ * M} := by
      apply isClosed_le _ (continuous_norm.mul continuous_const)
      simpa only [innerSL_apply_apply] using (innerSL ℝ (m q)).continuous
    have hsub : closure s ⊆ {a : Vec d | inner ℝ (m q) a ≤ ‖a‖ * M} :=
      hc.closure_subset_iff.mpr (fun a ha' => hq ⟨a, ha'⟩)
    have hself := hsub (show m q ∈ closure s by rw [hd.closure_eq]; exact Set.mem_univ _)
    change inner ℝ (m q) (m q) ≤ ‖m q‖ * M at hself
    rw [real_inner_self_eq_norm_sq] at hself
    by_contra! hn
    have hn' : 0 < ‖m q‖ := hM.trans hn
    nlinarith [mul_pos hn' (sub_pos.mpr hn)]
  refine ⟨hT.and hmb, ?_⟩
  intro H hH
  let R : Vec d × Vec d → Vec d := fun q => T q - m q
  have hRmeas : Measurable R := hTmeas.sub hmmeas
  have hRb : ∀ᵐ q ∂ν, ‖R q‖ ≤ M + M := by
    filter_upwards [hT, hmb] with q ht hmq
    exact (norm_sub_le _ _).trans (add_le_add ht hmq)
  let P (i : Fin d) : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hP (i : Fin d) (x : Vec d) : P i x = x.ofLp i := rfl
  have hiprod (f g : Vec d × Vec d → Vec d) (a b : ℝ)
      (hf : Measurable f) (hg : Measurable g)
      (ha : ∀ᵐ q ∂ν, ‖f q‖ ≤ a) (hb : ∀ᵐ q ∂ν, ‖g q‖ ≤ b)
      (i j : Fin d) : Integrable (fun q => P i (f q) * P j (g q)) ν := by
    apply Integrable.of_bound (((P i).continuous.measurable.comp hf).mul
      ((P j).continuous.measurable.comp hg)).aestronglyMeasurable (a * b)
    filter_upwards [ha, hb] with q hqa hqb
    change ‖P i (f q) * P j (g q)‖ ≤ a * b
    rw [norm_mul, hP, hP]
    exact mul_le_mul ((PiLp.norm_apply_le _ _).trans hqa)
      ((PiLp.norm_apply_le _ _).trans hqb) (norm_nonneg _) ((norm_nonneg _).trans hqa)
  have hcross (i j : Fin d) : (∫ q, P i (R q) * P j (m q) ∂ν) = 0 := by
    let f := fun q => P i (T q)
    let g := fun q => P j (m q)
    let u := fun q => P i (m q)
    have hgs : @StronglyMeasurable (Vec d × Vec d) ℝ _ (G ()) g :=
      (P j).continuous.comp_stronglyMeasurable hms
    have hf : Integrable f ν := (P i).integrable_comp hiT
    have hfg : Integrable (fun q => f q * g q) ν :=
      hiprod T m M M hTmeas hmmeas hT hmb i j
    have hug : Integrable (fun q => u q * g q) ν :=
      hiprod m m M M hmmeas hmmeas hmb hmb i j
    have he : u =ᵐ[ν] MeasureTheory.condExp (G ()) ν f := by
      dsimp only [u, f]
      rw [hm]
      exact (P i).comp_condExp_comm hiT
    have hpull := condExp_mul_of_stronglyMeasurable_right hgs hfg hf
    have hEq : MeasureTheory.condExp (G ()) ν (fun q => f q * g q) =ᵐ[ν]
        fun q => u q * g q := by
      filter_upwards [hpull, he] with q hq hq'
      change _ = MeasureTheory.condExp (G ()) ν f q * g q at hq
      rw [← hq'] at hq
      exact hq
    have hin : (∫ q, f q * g q ∂ν) = ∫ q, u q * g q ∂ν :=
      (integral_condExp (μ := ν) (f := fun q => f q * g q) hG).symm.trans (integral_congr_ae hEq)
    have hsplit : (fun q => P i (R q) * P j (m q)) = fun q => f q * g q - u q * g q := by
      funext q
      dsimp only [R, f, g, u]
      rw [map_sub, sub_mul]
    rw [hsplit, integral_sub hfg hug, hin, sub_self]
  let B (x y : Vec d) : ℝ := ∑ i : Fin d, ∑ j : Fin d, H i j * (P i x * P j y)
  have hQ (x : Vec d) : quadratic H x = B x x := by
    unfold quadratic B
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hP, hP]
    ring
  have hBa (x y z : Vec d) : B (x + y) z = B x z + B y z := by
    simp only [B, map_add, add_mul, mul_add, Finset.sum_add_distrib]
  have hBb (x y z : Vec d) : B x (y + z) = B x y + B x z := by
    simp only [B, map_add, mul_add, Finset.sum_add_distrib]
  have hBs (x y : Vec d) : B x y = B y x := by
    unfold B
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hij : H j i = H i j := congrArg (fun J : Mat d => J i j) hH
    rw [hij, mul_comm (P j x) (P i y)]
  have hiB (f g : Vec d × Vec d → Vec d) (a b : ℝ)
      (hf : Measurable f) (hg : Measurable g)
      (ha : ∀ᵐ q ∂ν, ‖f q‖ ≤ a) (hb : ∀ᵐ q ∂ν, ‖g q‖ ≤ b) :
      Integrable (fun q => B (f q) (g q)) ν := by
    apply integrable_finset_sum
    intro i _
    apply integrable_finset_sum
    intro j _
    exact (hiprod f g a b hf hg ha hb i j).const_mul (H i j)
  have hBC : (∫ q, B (R q) (m q) ∂ν) = 0 := by
    have hi (i j : Fin d) : Integrable (fun q => H i j * (P i (R q) * P j (m q))) ν :=
      (hiprod R m (M + M) M hRmeas hmmeas hRb hmb i j).const_mul (H i j)
    unfold B
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    apply Finset.sum_eq_zero
    intro j _
    rw [integral_const_mul, hcross, mul_zero]
  have hdecomp (q : Vec d × Vec d) :
      quadratic H (T q) - quadratic H (m q) =
        B (R q) (R q) + (B (R q) (m q) + B (R q) (m q)) := by
    have hsum : T q = R q + m q := by simp only [R, sub_add_cancel]
    rw [hQ, hQ, hsum, hBa, hBb, hBb, hBs (m q) (R q)]
    ring
  have hiRR := hiB R R (M + M) (M + M) hRmeas hRmeas hRb hRb
  have hiRm := hiB R m (M + M) M hRmeas hmmeas hRb hmb
  change (∫ q, (quadratic H (T q) - quadratic H (m q)) ∂ν) = ∫ q, quadratic H (R q) ∂ν
  simp_rw [hdecomp, hQ]
  have hiDouble : Integrable (fun q => B (R q) (m q) + B (R q) (m q)) ν :=
    hiRm.add hiRm
  rw [integral_add hiRR hiDouble, integral_add hiRm hiRm, hBC, add_zero, add_zero]
  /- @proof-region region.target-node.session.63b3d7a18d64a718 end -/

end Statlib.Imported
