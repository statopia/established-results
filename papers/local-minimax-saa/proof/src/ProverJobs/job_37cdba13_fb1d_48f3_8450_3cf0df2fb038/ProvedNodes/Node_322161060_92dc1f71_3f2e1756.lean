import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_3106655522_70def463_e6da2fdb
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_3247503478_a148e83f_35e0de88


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
theorem ambient_prior_bayes_regret_92dc1f71 : ∀ (d n : ℕ) (hn : 1 ≤ n) (M : ℝ) (hM : 0 < M)
    (mu : Vec d) (A : Mat d) (hA : A.PosDef)
    (Omega : Set (Vec d)) (hCompact : IsCompact Omega) (hZero : (0 : Vec d) ∈ Omega)
    (wStar : Vec d → Vec d) (hMeasurable : Measurable wStar)
    (hSelected : ∀ z : Vec d, wStar z ∈ LocalGaussianRegret.argmax Omega z)
    (p : Prior d M),
    let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
    let r (v : Vec d) : ℝ :=
      LocalGaussianRegret.support Omega (mu + v) - LocalGaussianRegret.support Omega mu -
        inner ℝ (wStar mu) v
    (⨅ a : Policy Omega n,
      ∫ t : Vec d, expectedRegret Omega n (localMean n mu t) A a.val
        ∂(p.val : Measure (Vec d))) =
      (∫ q : Vec d × Vec d, r (c • q.1) - r (c • posteriorMean p.val A q)
        ∂(shiftLaw p.val A)) := by
  /- @proof-region region.target-node.session.f33a850ad0465efe begin -/
  classical
  intro d n hn M hM mu A hA Omega hCompact hZero wStar hMeasurable hSelected p c r
  let V := Vec d
  let X := Fin n → V
  let P : Measure V := p.val
  let G : Measure V := gaussianLaw (0 : V) A
  let Q : Measure (V × V) := shiftLaw p.val A
  let L : V → V := localMean n mu
  let Y : V × V → V := fun q => q.1 + q.2
  let m : V × V → V := posteriorMean p.val A
  let S : V → ℝ := LocalGaussianRegret.support Omega
  have hY : Measurable Y := measurable_fst.add measurable_snd
  have hL : Measurable L := measurable_const.add (measurable_const.smul measurable_id)
  have hLbound (t : V) (ht : ‖t‖ ≤ M) : ‖L t‖ ≤ ‖mu‖ + |c| * M := by
    change ‖mu + c • t‖ ≤ _
    calc
      _ ≤ ‖mu‖ + ‖c • t‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_smul, Real.norm_eq_abs]; gcongr
  obtain ⟨K, hK⟩ := isBounded_iff_forall_norm_le.mp hCompact.isBounded
  have hK0 : 0 ≤ K := by simpa using hK 0 hZero
  have hw (z : V) : wStar z ∈ Omega ∧ inner ℝ (wStar z) z = S z := hSelected z
  have hS : Measurable S := by
    have he : S = fun z => inner ℝ (wStar z) z := funext fun z => (hw z).2.symm
    rw [he]
    fun_prop
  have hi (v z : V) (hv : v ∈ Omega) : |inner ℝ v z| ≤ K * ‖z‖ :=
    (norm_inner_le_norm (𝕜 := ℝ) v z).trans
      (mul_le_mul_of_nonneg_right (hK v hv) (norm_nonneg z))
  have hSb (z : V) : |S z| ≤ K * ‖z‖ := (hw z).2 ▸ hi _ _ (hw z).1
  have hle (v z : V) (hv : v ∈ Omega) : inner ℝ v z ≤ S z := by
    exact le_ciSup (f := fun w : {v : V // v ∈ Omega} => inner ℝ (w : V) z) (by
      exact ⟨K * ‖z‖, by rintro _ ⟨w, rfl⟩; exact (le_abs_self _).trans (hi _ _ w.2)⟩) ⟨v, hv⟩
  have hP : ∀ᵐ t ∂P, ‖t‖ ≤ M := p.property
  letI : IsProbabilityMeasure G := by
    constructor
    change (gaussianLaw (0 : V) A) Set.univ = 1
    unfold gaussianLaw
    have hTo : Measurable (fun u : Fin d → ℝ => (WithLp.toLp 2 u : Vec d)) :=
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
    rw [Measure.map_apply hTo MeasurableSet.univ]
    simp only [Set.preimage_univ]
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    have hAt : A.transpose = A := by
      ext i j
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.isHermitian.eq i) j
    have hSym : ((1 / 2 : ℝ) • (A + A.transpose)).PosSemidef := by
      rw [hAt]
      exact (hA.posSemidef.add hA.posSemidef).smul (by norm_num)
    rw [dif_pos hSym]
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ]
    exact IsProbabilityMeasure.measure_univ
  letI : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure (P.prod G)
    infer_instance
  have hT : ∀ᵐ q : V × V ∂Q, ‖q.1‖ ≤ M := by
    change ∀ᵐ q : V × V ∂(P.prod G), ‖q.1‖ ≤ M
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_fst.norm measurable_const)).2
      (hP.mono fun _ ht => Eventually.of_forall fun _ => ht)
  have hT2 : MemLp (fun q : V × V => q.1) 2 Q :=
    MemLp.of_bound measurable_fst.aestronglyMeasurable M hT
  obtain ⟨hm2, hTower, _, hbex, hOrth, _⟩ := posterior_quadratic_projection_70def463 d Q hT2
  obtain ⟨b, hb, hmb, hbM⟩ := hbex M hM.le hT
  obtain ⟨nu, hLaw, hF, hInv⟩ := gaussian_sample_reduction_a148e83f d n hn mu A hA
  let N : Measure X := nu
  let Yx : X → V := fun x => Real.sqrt (n : ℝ) • (sampleMean x - mu)
  let U : X → X := fun x i => x i - sampleMean x
  let F : V × X → X := fun yu i => mu + c • yu.1 + yu.2 i
  have hSample : Measurable (sampleMean : X → V) := by unfold sampleMean; fun_prop
  have hYx : Measurable Yx := measurable_const.smul (hSample.sub measurable_const)
  have hU : Measurable U := by unfold U; fun_prop
  letI : IsProbabilityMeasure N := by change IsProbabilityMeasure (nu : Measure X); infer_instance
  let R (a : Policy Omega n) : ℝ := ∫ t, expectedRegret Omega n (L t) A a.val ∂P
  let action (a : Policy Omega n) (q : V × V) (u : X) : V := a.val (F (Y q, u))
  let loss (a : Policy Omega n) (s : V × V → V) (qu : (V × V) × X) : ℝ :=
    S (L qu.1.1) - inner ℝ (action a qu.1 qu.2) (L (s qu.1))
  let B : ℝ := ‖mu‖ + |c| * M
  have hLoss (a : Policy Omega n) (s : V × V → V) (hs : Measurable s)
      (hsb : ∀ᵐ q ∂Q, ‖s q‖ ≤ M) : Integrable (loss a s) (Q.prod N) := by
    have ha := a.property.1
    have hmeas : Measurable (loss a s) := by unfold loss action; fun_prop
    have hbound : ∀ᵐ q ∂Q, ‖q.1‖ ≤ M ∧ ‖s q‖ ≤ M := hT.and hsb
    have he : ∀ᵐ qu ∂(Q.prod N), ‖qu.1.1‖ ≤ M ∧ ‖s qu.1‖ ≤ M := by
      apply (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_fst.fst.norm measurable_const).inter
        (measurableSet_le (hs.comp measurable_fst).norm measurable_const))).2
      exact hbound.mono (fun _ hq => Eventually.of_forall fun _ => hq)
    apply MemLp.integrable (q := 1) le_rfl (MemLp.of_bound hmeas.aestronglyMeasurable (K * B + K * B) ?_)
    filter_upwards [he] with qu hqu
    change ‖S (L qu.1.1) - inner ℝ (action a qu.1 qu.2) (L (s qu.1))‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (hSb _).trans (mul_le_mul_of_nonneg_left (hLbound _ hqu.1) hK0)
    · exact (hi _ _ (a.property.2 _)).trans (mul_le_mul_of_nonneg_left (hLbound _ hqu.2) hK0)
  have hRed (a : Policy Omega n) : R a = ∫ qu, loss a Prod.fst qu ∂(Q.prod N) := by
    have ha := a.property.1
    have hPoint (t : V) : expectedRegret Omega n (L t) A a.val =
        ∫ z, ∫ u, loss a Prod.fst ((t, z), u) ∂N ∂G := by
      let g : V × X → ℝ := fun yu => S (L t) - inner ℝ (a.val (F yu)) (L t)
      let f : V → V := fun z => t + z
      have hg : Measurable g := by unfold g; fun_prop
      have hf : Measurable f := measurable_const.add measurable_id
      have hMap : (Measure.map f G).prod N = Measure.map (Prod.map f id) (G.prod N) := by
        simpa only [Measure.map_id] using Measure.map_prod_map G N hf measurable_id
      have hZ : Measurable (fun zu : V × X => g (Prod.map f id zu)) := hg.comp (hf.prodMap measurable_id)
      have hI : Integrable (fun zu : V × X => g (Prod.map f id zu)) (G.prod N) := by
        apply MemLp.integrable (q := 1) le_rfl (MemLp.of_bound hZ.aestronglyMeasurable (K * ‖L t‖ + K * ‖L t‖) ?_)
        exact Eventually.of_forall fun zu => (norm_sub_le _ _).trans
          (add_le_add (hSb _) (hi _ _ (a.property.2 _)))
      calc
        expectedRegret Omega n (L t) A a.val =
            ∫ x, g ((Yx x, U x)) ∂(sampleLaw n (L t) A) := by
              unfold expectedRegret
              congr 1
              funext x
              change regret Omega (L t) (a.val x) = S (L t) - inner ℝ (a.val (F (Yx x, U x))) (L t)
              rw [show F (Yx x, U x) = x from hInv x]
              rfl
        _ = ∫ yu, g yu ∂((Measure.map f G).prod N) := by
              rw [← show Measure.map (fun x => (Yx x, U x)) (sampleLaw n (L t) A) =
                (Measure.map f G).prod N from hLaw t]
              exact (integral_map (hYx.prodMk hU).aemeasurable hg.aestronglyMeasurable).symm
        _ = ∫ zu, g (Prod.map f id zu) ∂(G.prod N) := by
              rw [hMap, integral_map (hf.prodMap measurable_id).aemeasurable hg.aestronglyMeasurable]
        _ = _ := integral_prod _ hI
    unfold R
    simp_rw [hPoint]
    rw [integral_prod _ (hLoss a Prod.fst measurable_fst hT)]
    change (∫ t, ∫ z, ∫ u, loss a Prod.fst ((t, z), u) ∂N ∂G ∂P) =
      ∫ q, ∫ u, loss a Prod.fst (q, u) ∂N ∂(P.prod G)
    exact (integral_prod _ (hLoss a Prod.fst measurable_fst hT).integral_prod_left).symm
  let s : V × V → V := fun q => b (Y q)
  have hs : Measurable s := hb.comp hY
  have hsM : ∀ q, ‖s q‖ ≤ M := fun q => hbM (Y q)
  have hAff (v : V → V) (hv : Measurable v) (hvb : ∀ y, ‖v y‖ ≤ K) :
      (∫ q, inner ℝ (q.1 - s q) (v (Y q)) ∂Q) = 0 := by
    have hv2 : MemLp (fun q => v (Y q)) 2 Q :=
      MemLp.of_bound (hv.comp hY).aestronglyMeasurable K (Eventually.of_forall fun q => hvb (Y q))
    calc
      _ = ∫ q, inner ℝ (q.1 - m q) (v (Y q)) ∂Q := by
        apply integral_congr_ae
        filter_upwards [show m =ᵐ[Q] s from hmb] with q hq
        rw [hq]
      _ = 0 := hOrth v hv hv2
  have hReplace (a : Policy Omega n) : R a = ∫ qu, loss a s qu ∂(Q.prod N) := by
    have hI := hLoss a Prod.fst measurable_fst hT
    have hJ := hLoss a s hs (Eventually.of_forall hsM)
    have hE : (∫ qu, (loss a s qu - loss a Prod.fst qu) ∂(Q.prod N)) = 0 := by
      have hIJ : Integrable (fun qu => loss a s qu - loss a Prod.fst qu) (Q.prod N) := hJ.sub hI
      rw [integral_prod_symm _ hIJ]
      have hEach (u : X) : (∫ q, (loss a s (q, u) - loss a Prod.fst (q, u)) ∂Q) = 0 := by
        let v : V → V := fun y => a.val (F (y, u))
        have ha := a.property.1
        have hv : Measurable v := by unfold v; fun_prop
        have he (q : V × V) : loss a s (q, u) - loss a Prod.fst (q, u) =
            c * inner ℝ (q.1 - s q) (v (Y q)) := by
          change (S (L q.1) - inner ℝ (v (Y q)) (mu + c • s q)) -
            (S (L q.1) - inner ℝ (v (Y q)) (mu + c • q.1)) = _
          rw [real_inner_comm (v (Y q)) (q.1 - s q), inner_sub_right]
          simp only [inner_add_right, real_inner_smul_right]
          ring
        simp_rw [he]
        rw [integral_const_mul, hAff v hv (fun y => hK _ (a.property.2 _)), mul_zero]
      simp_rw [hEach]
      simp
    rw [integral_sub hJ hI] at hE
    rw [hRed]
    linarith
  let gap : V × V → ℝ := fun q => S (L q.1) - S (L (s q))
  let D : ℝ := ∫ q, gap q ∂Q
  have hGap : Integrable gap Q := by
    have hmeas : Measurable gap := by unfold gap; fun_prop
    apply MemLp.integrable (q := 1) le_rfl (MemLp.of_bound hmeas.aestronglyMeasurable (K * B + K * B) ?_)
    filter_upwards [hT] with q hq
    exact (norm_sub_le _ _).trans (add_le_add
      ((hSb _).trans (mul_le_mul_of_nonneg_left (hLbound _ hq) hK0))
      ((hSb _).trans (mul_le_mul_of_nonneg_left (hLbound _ (hsM q)) hK0)))
  have hGapProd : Integrable (fun qu : (V × V) × X => gap qu.1) (Q.prod N) := by
    have hmeas : Measurable gap := by unfold gap; fun_prop
    have hAE : ∀ᵐ qu : (V × V) × X ∂(Q.prod N), ‖qu.1.1‖ ≤ M :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_fst.fst.norm measurable_const)).2
        (hT.mono fun _ ht => Eventually.of_forall fun _ => ht)
    apply MemLp.integrable (q := 1) le_rfl (MemLp.of_bound (hmeas.comp measurable_fst).aestronglyMeasurable (K * B + K * B) ?_)
    filter_upwards [hAE] with qu hq
    exact (norm_sub_le _ _).trans (add_le_add
      ((hSb _).trans (mul_le_mul_of_nonneg_left (hLbound _ hq) hK0))
      ((hSb _).trans (mul_le_mul_of_nonneg_left (hLbound _ (hsM qu.1)) hK0)))
  have hD : (∫ qu : (V × V) × X, gap qu.1 ∂(Q.prod N)) = D := by
    rw [integral_prod _ hGapProd]
    simp [D, integral_const, measureReal_univ_eq_one]
  have hLower (a : Policy Omega n) : D ≤ R a := by
    rw [hReplace, ← hD]
    apply integral_mono hGapProd (hLoss a s hs (Eventually.of_forall hsM))
    intro qu
    exact sub_le_sub_left (hle _ _ (a.property.2 _)) _
  let aStar : Policy Omega n := ⟨fun x => wStar (L (b (Yx x))),
    hMeasurable.comp (hL.comp (hb.comp hYx)), fun x => (hw _).1⟩
  have hRecover : ∀ᵐ qu : (V × V) × X ∂(Q.prod N), Yx (F (Y qu.1, qu.2)) = Y qu.1 := by
    have hMeas : MeasurableSet {qu : (V × V) × X | Yx (F (Y qu.1, qu.2)) = Y qu.1} := by
      apply measurableSet_eq_fun <;> fun_prop
    have hMeas' : MeasurableSet {yu : V × X | Yx (F yu) = yu.1} := by
      apply measurableSet_eq_fun <;> fun_prop
    apply (Measure.ae_prod_iff_ae_ae hMeas).2
    change ∀ᵐ q : V × V ∂(P.prod G), ∀ᵐ u ∂N, Yx (F (Y q, u)) = Y q
    have hOuter : MeasurableSet {q : V × V | ∀ᵐ u ∂N, Yx (F (Y q, u)) = Y q} := by
      simp only [ae_iff]
      exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := N) hMeas.compl) measurable_const
    apply (Measure.ae_prod_iff_ae_ae hOuter).2
    refine Eventually.of_forall fun t => ?_
    let f : V → V := fun z => t + z
    have hf : Measurable f := measurable_const.add measurable_id
    have hMap : (Measure.map f G).prod N = Measure.map (Prod.map f id) (G.prod N) := by
      simpa only [Measure.map_id] using Measure.map_prod_map G N hf measurable_id
    have hAEm : ∀ᵐ yu : V × X ∂Measure.map (fun x => (Yx x, U x)) (sampleLaw n (L t) A),
        Yx (F yu) = yu.1 := by
      apply (ae_map_iff (hYx.prodMk hU).aemeasurable hMeas').2
      exact Eventually.of_forall fun x => congrArg Yx (hInv x)
    rw [show Measure.map (fun x => (Yx x, U x)) (sampleLaw n (L t) A) =
      (Measure.map f G).prod N from hLaw t, hMap] at hAEm
    have hAE := (ae_map_iff (hf.prodMap measurable_id).aemeasurable hMeas').1 hAEm
    have hMeas'' : MeasurableSet {zu : V × X | Yx (F (Prod.map f id zu)) = (Prod.map f id zu).1} :=
      (hf.prodMap measurable_id) hMeas'
    exact (Measure.ae_prod_iff_ae_ae hMeas'').1 hAE
  have hStar : R aStar = D := by
    rw [hReplace, ← hD]
    apply integral_congr_ae
    filter_upwards [hRecover] with qu hqu
    change S (L qu.1.1) - inner ℝ (wStar (L (b (Yx (F (Y qu.1, qu.2)))))) (L (s qu.1)) = gap qu.1
    rw [hqu, show b (Y qu.1) = s qu.1 from rfl, (hw _).2] <;> rfl
  have hInf : (⨅ a, R a) = D := by
    letI : Nonempty (Policy Omega n) := ⟨aStar⟩
    refine le_antisymm ?_ (le_ciInf hLower)
    rw [← hStar]
    exact ciInf_le ⟨D, by rintro _ ⟨a, rfl⟩; exact hLower a⟩ aStar
  change (⨅ a, R a) = ∫ q, r (c • q.1) - r (c • m q) ∂Q
  rw [hInf]
  have hC (q : V × V) : r (c • q.1) - r (c • s q) =
      gap q - c * inner ℝ (q.1 - s q) (wStar mu) := by
    change (S (L q.1) - S mu - inner ℝ (wStar mu) (c • q.1)) -
      (S (L (s q)) - S mu - inner ℝ (wStar mu) (c • s q)) = _
    rw [real_inner_comm (wStar mu) (q.1 - s q), inner_sub_right]
    simp only [gap, real_inner_smul_right]
    ring
  let err : V × V → ℝ := fun q => c * inner ℝ (q.1 - s q) (wStar mu)
  have hErr : Integrable err Q := by
    have hmeas : Measurable err := by unfold err; fun_prop
    apply MemLp.integrable (q := 1) le_rfl (MemLp.of_bound hmeas.aestronglyMeasurable (|c| * ((M + M) * ‖wStar mu‖)) ?_)
    filter_upwards [hT] with q hq
    change |c * inner ℝ (q.1 - s q) (wStar mu)| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hq (hsM q))) (norm_nonneg _))) (abs_nonneg _)
  have hErr0 : (∫ q, err q ∂Q) = 0 := by
    unfold err
    rw [integral_const_mul, hAff (fun _ => wStar mu) measurable_const (fun _ => hK _ (hw mu).1), mul_zero]
  calc
    D = ∫ q, (gap q - err q) ∂Q := by rw [integral_sub hGap hErr, hErr0, sub_zero] <;> rfl
    _ = ∫ q, r (c • q.1) - r (c • m q) ∂Q := by
      apply integral_congr_ae
      filter_upwards [show m =ᵐ[Q] s from hmb] with q hq
      rw [hq, hC q]
  /- @proof-region region.target-node.session.f33a850ad0465efe end -/

end Statlib.Imported
