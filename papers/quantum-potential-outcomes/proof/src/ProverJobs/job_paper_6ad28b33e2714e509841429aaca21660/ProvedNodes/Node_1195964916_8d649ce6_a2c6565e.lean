import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ProvedNodes.Node_3428965259_39bf3c1a_82cdb55d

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
theorem fixed_size_exact_contrast_variances_8d649ce6 : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    (arms : Finset (S × R)) (n : ℕ) (hnTwo : 2 ≤ n)
    (m : CLTArm arms → ℕ) (hmPos : ∀ g : CLTArm arms, 0 < m g)
    (hmSum : (∑ g : CLTArm arms, m g) = n)
    (c : CLTArm arms → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (A : Ω → Fin n → CLTArm arms)
    (hA : @Measurable Ω (Fin n → CLTArm arms) _ ⊤ A)
    (hcomplete : by
      classical
      let valid : (Fin n → CLTArm arms) → Prop :=
        fun alloc => ∀ g : CLTArm arms, (assigned alloc g).card = m g
      exact ∀ alloc : Fin n → CLTArm arms,
        P.toMeasure.real {ω : Ω | A ω = alloc} =
          if valid alloc then ((Finset.univ.filter valid).card : ℝ)⁻¹ else 0)
    (W : Ω → Fin n → ℝ) (hW : Measurable W)
    (L : Fin n → CLTArm arms → ProbabilityMeasure ℝ)
    (B : ℝ) (hB : 0 < B)
    (hLbound : ∀ (i : Fin n) (g : CLTArm arms), (L i g).toMeasure (Icc (-B) B) = 1)
    (hProd : ∀ alloc : Fin n → CLTArm arms,
      0 < P.toMeasure.real {ω : Ω | A ω = alloc} →
        Measure.map W (ProbabilityTheory.cond P.toMeasure {ω : Ω | A ω = alloc}) =
          Measure.pi (fun i : Fin n => (L i (alloc i)).toMeasure)),
    let x : CLTArm arms → Fin n → ℝ := fun g i => ∫ y : ℝ, y ∂((L i g).toMeasure)
    let w : CLTArm arms → ℝ := fun g =>
      cltPopMean (fun i : Fin n => ProbabilityTheory.variance id (L i g).toMeasure)
    let u : Fin n → ℝ := fun i => ∑ g : CLTArm arms, c g * x g i
    let D : Ω → ℝ := fun ω => ∑ g : CLTArm arms,
      c g * ((∑ i ∈ assigned (A ω) g, x g i) / (m g : ℝ) - cltPopMean (x g))
    let T : Ω → ℝ := fun ω => ∑ g : CLTArm arms,
      c g * ((∑ i ∈ assigned (A ω) g, W ω i) / (m g : ℝ))
    ProbabilityTheory.variance D P.toMeasure =
      (∑ g : CLTArm arms, (c g) ^ (2 : ℕ) * cltPopCov (x g) (x g) / (m g : ℝ)) -
        cltPopCov u u / (n : ℝ) ∧
    ProbabilityTheory.variance T P.toMeasure =
      ProbabilityTheory.variance D P.toMeasure +
        (∑ g : CLTArm arms, (c g) ^ (2 : ℕ) * w g / (m g : ℝ)) := by
  /- @proof-region region.target-node.session.4324bd0d436766d1 begin -/
  classical
  intro S R _ _ arms n hnTwo m hmPos hmSum c Ω _ P A hA hcomplete W hW L B hB hLbound hProd x w u D T
  let fiber (a : Fin n → CLTArm arms) : Set Ω := {ω | A ω = a}
  let p (a : Fin n → CLTArm arms) : ℝ := P.toMeasure.real (fiber a)
  have hfiber (a : Fin n → CLTArm arms) : MeasurableSet (fiber a) :=
    hA (show @MeasurableSet (Fin n → CLTArm arms) ⊤ {a} from trivial)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hm (g : CLTArm arms) : (m g : ℝ) ≠ 0 := by exact_mod_cast (hmPos g).ne'
  let aMean (a : Fin n → CLTArm arms) : ℝ :=
    ∑ g : CLTArm arms, c g * ((∑ i ∈ assigned a g, x g i) / (m g : ℝ))
  let tau : ℝ := ∑ g : CLTArm arms, c g * cltPopMean (x g)
  have hDform (ω : Ω) : D ω = aMean (A ω) - tau := by
    change (∑ g : CLTArm arms, c g * ((∑ i ∈ assigned (A ω) g, x g i) / (m g : ℝ) - cltPopMean (x g))) = _
    simp only [aMean, tau, mul_sub, Finset.sum_sub_distrib]
  have hdisj : Pairwise (Function.onFun Disjoint fiber) := by
    intro a b hab
    refine Set.disjoint_left.mpr ?_
    intro ω ha hb
    exact hab (ha.symm.trans hb)
  have hcover : (⋃ a, fiber a) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    exact Set.mem_iUnion.mpr ⟨A ω, rfl⟩
  have hdecomp : P.toMeasure = ∑ a, P.toMeasure.restrict (fiber a) := by
    have h := Measure.restrict_iUnion (μ := P.toMeasure) hdisj hfiber
    simpa only [hcover, Measure.restrict_univ, Measure.sum_fintype] using h
  have hpSum : ∑ a, p a = 1 := by
    have h := measureReal_iUnion_fintype (μ := P.toMeasure) hdisj hfiber
    simpa [hcover, p] using h.symm
  obtain ⟨hpOne, hpTwo⟩ := complete_randomization_inclusion_weights_39bf3c1a
    arms n hnTwo m hmPos hmSum p hpSum hcomplete
  have hconstFiber (a : Fin n → CLTArm arms) (f : Ω → ℝ) (k : ℝ)
      (h : ∀ ω ∈ fiber a, f ω = k) :
      (∫ ω, f ω ∂(P.toMeasure.restrict (fiber a))) = k * p a := by
    have he : f =ᶠ[ae (P.toMeasure.restrict (fiber a))] fun _ => k :=
      (ae_restrict_mem (hfiber a)).mono h
    rw [integral_congr_ae he, integral_const]
    simp [p, Measure.real, Measure.restrict_apply, smul_eq_mul, mul_comm]
  have hintFiber (a : Fin n → CLTArm arms) (f : Ω → ℝ) (k : ℝ)
      (h : ∀ ω ∈ fiber a, f ω = k) : Integrable f (P.toMeasure.restrict (fiber a)) :=
    (integrable_const k).congr ((ae_restrict_mem (hfiber a)).mono fun ω hω => (h ω hω).symm)
  have hintSplit (f : Ω → ℝ) (h : ∀ a, Integrable f (P.toMeasure.restrict (fiber a))) :
      (∫ ω, f ω ∂P.toMeasure) = ∑ a, ∫ ω, f ω ∂(P.toMeasure.restrict (fiber a)) :=
    calc
      _ = ∫ ω, f ω ∂(∑ a, P.toMeasure.restrict (fiber a)) := by rw [← hdecomp]
      _ = _ := integral_finset_sum_measure fun a _ => h a
  have hfA (f : (Fin n → CLTArm arms) → ℝ) :
      (∫ ω, f (A ω) ∂P.toMeasure) = ∑ a, f a * p a := by
    rw [hintSplit _ (fun a => hintFiber a _ (f a) (fun ω hω => congrArg f hω))]
    exact Finset.sum_congr rfl fun a _ => hconstFiber a _ _ (fun ω hω => congrArg f hω)
  have hDint : Integrable D P.toMeasure := by
    rw [hdecomp]
    apply integrable_finset_sum_measure.mpr
    intro a _
    apply hintFiber a D (aMean a - tau)
    intro ω hω
    rw [hDform, show A ω = a from hω]
  let ind (a : Fin n → CLTArm arms) (i : Fin n) (g : CLTArm arms) : ℝ :=
    if a i = g then 1 else 0
  have hgroup (a : Fin n → CLTArm arms) (f : CLTArm arms → Fin n → ℝ) :
      ∑ g : CLTArm arms, ∑ i ∈ assigned a g, f g i = ∑ i : Fin n, f (a i) i := by
    simp only [assigned, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hselected (f : CLTArm arms → Fin n → ℝ) (i : Fin n) :
      (∑ a, f (a i) i * p a) = ∑ g : CLTArm arms, f g i * ((m g : ℝ) / n) := by
    calc
      _ = ∑ a, ∑ g : CLTArm arms, f g i * (ind a i g * p a) := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [ind, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      _ = _ := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum, ind, hpOne]
  have haMean (a : Fin n → CLTArm arms) :
      aMean a = ∑ i : Fin n, (c (a i) / (m (a i) : ℝ)) * x (a i) i := by
    unfold aMean
    rw [← hgroup a (fun g i => (c g / (m g : ℝ)) * x g i)]
    apply Finset.sum_congr rfl
    intro g _
    rw [← Finset.mul_sum]
    ring
  have haMeanSum : ∑ a, aMean a * p a = tau := by
    simp only [haMean, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hselected (fun g i => (c g / (m g : ℝ)) * x g i)]
    rw [Finset.sum_comm]
    unfold tau cltPopMean
    apply Finset.sum_congr rfl
    intro g _
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hm g, hn]
  have hDmean : (∫ ω, D ω ∂P.toMeasure) = 0 := by
    simp_rw [hDform]
    rw [hfA (fun a => aMean a - tau)]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hpSum, haMeanSum, mul_one, sub_self]
  have hDvar : variance D P.toMeasure = ∑ a, (aMean a - tau) ^ 2 * p a := by
    rw [variance_eq_integral hDint.aestronglyMeasurable.aemeasurable, hDmean]
    simp only [sub_zero, hDform]
    exact hfA (fun a => (aMean a - tau) ^ 2)
  let z (g : CLTArm arms) (i : Fin n) : ℝ := x g i - cltPopMean (x g)
  let H (a : Fin n → CLTArm arms) (g : CLTArm arms) : ℝ := ∑ i, ind a i g * z g i
  let b (g : CLTArm arms) : ℝ := c g / (m g : ℝ)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hnTwo
    linarith
  have hz (g : CLTArm arms) : ∑ i, z g i = 0 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, cltPopMean]
    field_simp [hn] <;> ring
  have hzCov (g h : CLTArm arms) :
      ∑ i, z g i * z h i = ((n : ℝ) - 1) * cltPopCov (x g) (x h) := by
    unfold cltPopCov
    field_simp [hn1]
    ring
  have hDweighted : variance D P.toMeasure = ∑ a, (∑ g, b g * H a g) ^ 2 * p a := by
    rw [hDvar]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hvalid : ∀ g : CLTArm arms, (assigned a g).card = m g
    · congr 2
      simp only [aMean, tau, ← Finset.sum_sub_distrib, ← mul_sub]
      apply Finset.sum_congr rfl
      intro g _
      have hH : H a g = ∑ i ∈ assigned a g, z g i := by
        simp [H, ind, assigned, Finset.sum_filter, ite_mul]
      rw [hH]
      simp only [z, Finset.sum_sub_distrib, Finset.sum_const, hvalid g, nsmul_eq_mul, b]
      field_simp [hm g]
      <;> ring
    · have hp : p a = 0 := by
        change P.toMeasure.real {ω : Ω | A ω = a} = 0
        rw [hcomplete a, if_neg hvalid]
      simp [hp]
  have hind (i : Fin n) (g h : CLTArm arms) :
      (∑ a, ind a i g * ind a i h * p a) = if g = h then (m g : ℝ) / n else 0 := by
    by_cases e : g = h
    · subst h
      rw [if_pos rfl, ← hpOne i g]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a i = g <;> simp [ind, ha]
    · rw [if_neg e]
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : a i = g <;> simp [ind, ha, e]
  have hind₂ (i j : Fin n) (hij : i ≠ j) (g h : CLTArm arms) :
      (∑ a, ind a i g * ind a j h * p a) =
      (m g : ℝ) * ((m h : ℝ) - (if g = h then 1 else 0)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [← hpTwo i j hij g h]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a i = g <;> by_cases hb : a j = h <;> simp [ind, ha, hb]
  have hHH (g h : CLTArm arms) :
      (∑ a, H a g * H a h * p a) =
        (if g = h then (m g : ℝ) * cltPopCov (x g) (x h) else 0) -
          ((m g : ℝ) * (m h : ℝ) / n) * cltPopCov (x g) (x h) := by
    let s : ℝ := if g = h then (m g : ℝ) / n else 0
    let t : ℝ := (m g : ℝ) * ((m h : ℝ) - (if g = h then 1 else 0)) / ((n : ℝ) * ((n : ℝ) - 1))
    have hk (i j : Fin n) : (∑ a, ind a i g * ind a j h * p a) =
        (if j = i then s - t else 0) + t := by
      by_cases e : j = i
      · subst j
        rw [hind, if_pos rfl]
        change s = s - t + t
        ring
      · rw [hind₂ i j (fun hij => e hij.symm), if_neg e, zero_add]
    calc
      _ = ∑ a, ∑ i, ∑ j, (z g i * z h j) * (ind a i g * ind a j h * p a) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        dsimp only [H]
        rw [mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, (z g i * z h j) * ((if j = i then s - t else 0) + t) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hk]
      _ = ∑ i, (z g i * z h i) * (s - t) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, ← Finset.sum_mul, ← Finset.mul_sum, hz, mul_zero, zero_mul, add_zero]
      _ = _ := by
        rw [← Finset.sum_mul, hzCov]
        by_cases e : g = h
        · simp only [s, t, e, if_true]
          field_simp [hn, hn1]
          <;> ring
        · simp only [s, t, if_neg e, sub_zero, zero_sub]
          field_simp [hn, hn1]
          <;> ring
  have huMean : cltPopMean u = tau := by
    unfold u tau
    simp only [cltPopMean, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
    exact Finset.sum_comm
  have huCov : cltPopCov u u = ∑ g, ∑ h, (c g * c h) * cltPopCov (x g) (x h) := by
    have hu (i : Fin n) : u i - cltPopMean u = ∑ g, c g * z g i := by
      rw [huMean]
      simp only [u, tau, z, mul_sub, Finset.sum_sub_distrib]
    simp only [cltPopCov, hu]
    apply mul_left_cancel₀ hn1
    have hdist (k : ℝ) : ((n : ℝ) - 1) * (k / ((n : ℝ) - 1)) = k := by
      field_simp [hn1]
    simp only [hdist, Finset.mul_sum]
    calc
      _ = ∑ i : Fin n, ∑ g : CLTArm arms, ∑ h : CLTArm arms,
          (c g * c h) * ((x g i - cltPopMean (x g)) * (x h i - cltPopMean (x h))) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro h _
        dsimp only [z]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro h _
        rw [← Finset.mul_sum]
        generalize (∑ i : Fin n, (x g i - cltPopMean (x g)) * (x h i - cltPopMean (x h))) = k
        field_simp [hn1]
  constructor
  · rw [hDweighted]
    calc
      _ = ∑ a, ∑ g : CLTArm arms, ∑ h : CLTArm arms,
          (b g * b h) * (H a g * H a h * p a) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [pow_two, mul_assoc, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        ring
      _ = ∑ g : CLTArm arms, ∑ h : CLTArm arms, (b g * b h) *
          ((if g = h then (m g : ℝ) * cltPopCov (x g) (x h) else 0) -
          ((m g : ℝ) * (m h : ℝ) / n) * cltPopCov (x g) (x h)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro g _
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hHH]
      _ = _ := by
        rw [huCov]
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_div]
        congr 1
        · apply Finset.sum_congr rfl
          intro g _
          dsimp only [b]
          field_simp [hm g]
          <;> ring
        · apply Finset.sum_congr rfl
          intro g _
          apply Finset.sum_congr rfl
          intro h _
          dsimp only [b]
          field_simp [hm g, hm h, hn]
          <;> ring
  · let F (a : Fin n → CLTArm arms) (v : Fin n → ℝ) : ℝ := ∑ i, b (a i) * v i
    let ν (a : Fin n → CLTArm arms) : Measure (Fin n → ℝ) :=
      Measure.pi (fun i => (L i (a i)).toMeasure)
    let vNoise (a : Fin n → CLTArm arms) : ℝ :=
      ∑ i, b (a i) ^ 2 * variance id (L i (a i)).toMeasure
    have hTF (a : Fin n → CLTArm arms) (ω : Ω) (hω : ω ∈ fiber a) :
        T ω = F a (W ω) := by
      change A ω = a at hω
      unfold T F
      rw [hω, ← hgroup a (fun g i => b g * W ω i)]
      apply Finset.sum_congr rfl
      intro g _
      rw [← Finset.mul_sum]
      dsimp only [b]
      ring
    have hmarg (i : Fin n) (g : CLTArm arms) : MemLp (id : ℝ → ℝ) 2 (L i g).toMeasure := by
      apply MemLp.of_bound measurable_id.aestronglyMeasurable B
      have hmem : ∀ᵐ y ∂(L i g).toMeasure, y ∈ Icc (-B) B := by
        rw [ae_iff]
        change (L i g).toMeasure (Icc (-B) B)ᶜ = 0
        rw [measure_compl measurableSet_Icc (by rw [hLbound]; norm_num), hLbound]
        simp
      exact hmem.mono fun y hy => (Real.norm_eq_abs y).symm ▸ abs_le.mpr hy
    have hprodMoments (a : Fin n → CLTArm arms) :
        MemLp (F a) 2 (ν a) ∧ (∫ y, F a y ∂(ν a)) = aMean a ∧
          variance (F a) (ν a) = vNoise a := by
      let Y (i : Fin n) (y : Fin n → ℝ) : ℝ := b (a i) * y i
      have hev (i : Fin n) : MeasurePreserving (Function.eval i) (ν a) (L i (a i)).toMeasure :=
        measurePreserving_eval (fun i => (L i (a i)).toMeasure) i
      have hY (i : Fin n) : MemLp (Y i) 2 (ν a) := by
        have hid : MemLp (id : ℝ → ℝ) 2 (Measure.map (Function.eval i) (ν a)) :=
          (hev i).map_eq ▸ hmarg i (a i)
        have hh := (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hev i).measurable.aemeasurable).mp hid
        exact hh.const_mul (b (a i))
      have hYind : iIndepFun Y (ν a) := by
        apply iIndepFun_pi
        intro i
        exact (measurable_const.mul measurable_id).aemeasurable
      refine ⟨memLp_finset_sum Finset.univ (fun i _ => hY i), ?_, ?_⟩
      · change (∫ y, ∑ i, Y i y ∂(ν a)) = _
        rw [integral_finset_sum _ (fun i _ => (hY i).integrable (by norm_num)), haMean]
        apply Finset.sum_congr rfl
        intro i _
        have he := integral_map (μ := ν a) (hev i).measurable.aemeasurable
          (f := fun r : ℝ => b (a i) * r) (measurable_const.mul measurable_id).aestronglyMeasurable
        rw [(hev i).map_eq] at he
        rw [show (∫ y, Y i y ∂(ν a)) = (∫ y, b (a i) * y ∂((L i (a i)).toMeasure)) from he.symm]
        exact integral_const_mul _ _
      · rw [show F a = ∑ i, Y i by ext y; simp only [Finset.sum_apply, F, Y]]
        rw [IndepFun.variance_sum (fun i _ => hY i) (fun i _ j _ hij => hYind.indepFun hij)]
        unfold vNoise
        apply Finset.sum_congr rfl
        intro i _
        change variance (fun y : Fin n → ℝ => b (a i) * y i) (ν a) = _
        rw [variance_const_mul]
        have he := variance_map (μ := ν a) (X := (id : ℝ → ℝ)) measurable_id.aemeasurable (hev i).measurable.aemeasurable
        rw [(hev i).map_eq] at he
        exact congrArg (fun r : ℝ => b (a i) ^ 2 * r) he.symm
    have hFm (a : Fin n → CLTArm arms) : Measurable (F a) := by
      unfold F
      fun_prop
    have hpiece (k : ℝ → ℝ) (hk : Measurable k)
        (hi : ∀ a, Integrable (fun y => k (F a y)) (ν a)) (a : Fin n → CLTArm arms) :
        Integrable (fun ω => k (T ω)) (P.toMeasure.restrict (fiber a)) ∧
          (∫ ω, k (T ω) ∂(P.toMeasure.restrict (fiber a))) =
            (∫ y, k (F a y) ∂(ν a)) * p a := by
      by_cases ha : p a = 0
      · have hz' : P.toMeasure.restrict (fiber a) = 0 :=
          Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp ha)
        simp only [hz', ha, mul_zero, integral_zero_measure, and_true]
        exact integrable_zero_measure
      · have ha' : P.toMeasure (fiber a) ≠ 0 := by
          intro hh
          apply ha
          simp [p, Measure.real, hh]
        let Q := ProbabilityTheory.cond P.toMeasure (fiber a)
        have hQ : P.toMeasure.restrict (fiber a) = P.toMeasure (fiber a) • Q := by
          change _ = P.toMeasure (fiber a) • ((P.toMeasure (fiber a))⁻¹ • _)
          rw [smul_smul, ENNReal.mul_inv_cancel ha' (measure_ne_top _ _), one_smul]
        have hMap : Measure.map W Q = ν a :=
          hProd a (lt_of_le_of_ne measureReal_nonneg (Ne.symm ha))
        have heq : (fun ω => k (T ω)) =ᶠ[ae (P.toMeasure.restrict (fiber a))]
            fun ω => k (F a (W ω)) :=
          (ae_restrict_mem (hfiber a)).mono fun ω hω => congrArg k (hTF a ω hω)
        have hip : Integrable (fun y => k (F a y)) (Measure.map W Q) := hMap ▸ hi a
        have hic : Integrable (fun ω => k (F a (W ω))) Q := by
          exact (integrable_map_measure (hk.comp (hFm a)).aestronglyMeasurable hW.aemeasurable).mp hip
        constructor
        · refine (Integrable.congr ?_ heq.symm)
          rw [hQ]
          exact hic.smul_measure (measure_ne_top _ _)
        · rw [integral_congr_ae heq, hQ, integral_smul_measure]
          have hh := integral_map (μ := Q) hW.aemeasurable
            (f := fun y => k (F a y)) (hk.comp (hFm a)).aestronglyMeasurable
          rw [hMap] at hh
          rw [← hh]
          exact mul_comm _ _
    have hfirst := hpiece id measurable_id
      (fun a => (hprodMoments a).1.integrable (by norm_num))
    have hTint : Integrable T P.toMeasure := by
      rw [hdecomp]
      exact integrable_finset_sum_measure.mpr fun a _ => (hfirst a).1
    have hTmean : (∫ ω, T ω ∂P.toMeasure) = tau := by
      calc
        _ = ∑ a, ∫ ω, T ω ∂(P.toMeasure.restrict (fiber a)) :=
          hintSplit T fun a => (hfirst a).1
        _ = ∑ a, aMean a * p a := by
          apply Finset.sum_congr rfl
          intro a _
          exact (hfirst a).2.trans (congrArg (fun r : ℝ => r * p a) (hprodMoments a).2.1)
        _ = tau := haMeanSum
    have hshiftLp (a : Fin n → CLTArm arms) : MemLp (fun y => F a y - tau) 2 (ν a) := by
      letI : IsProbabilityMeasure (ν a) := by dsimp only [ν]; infer_instance
      exact (hprodMoments a).1.sub (memLp_const tau)
    have hcenter (a : Fin n → CLTArm arms) :
        (∫ y, (F a y - tau) ^ 2 ∂(ν a)) = vNoise a + (aMean a - tau) ^ 2 := by
      letI : IsProbabilityMeasure (ν a) := by dsimp only [ν]; infer_instance
      have hs : (∫ y, F a y - tau ∂(ν a)) = aMean a - tau := by
        rw [integral_sub ((hprodMoments a).1.integrable (by norm_num)) (integrable_const tau)]
        simp [(hprodMoments a).2.1, integral_const]
      have hv := variance_eq_sub (hshiftLp a)
      change variance (fun y => F a y - tau) (ν a) =
        (∫ y, (F a y - tau) ^ 2 ∂(ν a)) - (∫ y, F a y - tau ∂(ν a)) ^ 2 at hv
      rw [variance_sub_const (hFm a).aestronglyMeasurable, (hprodMoments a).2.2, hs] at hv
      linarith
    have hNoise : (∑ a, vNoise a * p a) =
        ∑ g : CLTArm arms, (c g) ^ (2 : ℕ) * w g / (m g : ℝ) := by
      dsimp only [vNoise]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [hselected (fun g i => b g ^ 2 * variance id (L i g).toMeasure)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      simp only [w, cltPopMean, b, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hm g, hn]
      <;> ring
    have hsecond := hpiece (fun r : ℝ => (r - tau) ^ 2) (by fun_prop)
      (fun a => (hshiftLp a).integrable_sq)
    rw [variance_eq_integral hTint.aestronglyMeasurable.aemeasurable, hTmean, hDvar, ← hNoise]
    calc
      _ = ∑ a, (vNoise a + (aMean a - tau) ^ 2) * p a := by
        rw [hintSplit _ (fun a => (hsecond a).1)]
        apply Finset.sum_congr rfl
        intro a _
        exact (hsecond a).2.trans (congrArg (fun r : ℝ => r * p a) (hcenter a))
      _ = _ := by simp only [add_mul, Finset.sum_add_distrib]; exact add_comm _ _
  /- @proof-region region.target-node.session.4324bd0d436766d1 end -/

end

end Statlib.Imported

