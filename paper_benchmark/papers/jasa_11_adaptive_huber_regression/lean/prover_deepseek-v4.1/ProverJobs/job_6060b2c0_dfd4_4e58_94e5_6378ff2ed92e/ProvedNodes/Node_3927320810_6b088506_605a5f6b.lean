import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Vocabulary
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base

namespace PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem indep_pairs_cond_exp_product_factorization_6b088506 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → Fin d → ℝ)
    (hY : ∀ i : Fin n, Measurable (Y i))
    (hX : ∀ i : Fin n, Measurable (X i))
    (hiid : iIndepFun (fun i ω => (Y i ω, X i ω)) μ)
    (F : Fin n → (Fin n → Fin d → ℝ) × ℝ → ℝ)
    (hF_meas : ∀ i : Fin n, Measurable (F i))
    (C : ℝ) (hC : 0 ≤ C)
    (hF_bound : ∀ i : Fin n, ∀ (x : Fin n → Fin d → ℝ) (y : ℝ), |F i (x, y)| ≤ C),
    (∀ i : Fin n, Integrable (fun ω => F i ((fun j k => X j ω k), Y i ω)) μ) ∧
    Integrable (fun ω => ∏ i : Fin n, F i ((fun j k => X j ω k), Y i ω)) μ ∧
    condExp (MeasurableSpace.comap (fun ω (j : Fin n) (k : Fin d) => X j ω k)
      (inferInstance : MeasurableSpace (Fin n → Fin d → ℝ))) μ
      (fun ω => ∏ i : Fin n, F i ((fun j k => X j ω k), Y i ω))
      =ᵐ[μ]
      (fun ω => ∏ i : Fin n,
        condExp (MeasurableSpace.comap (fun ω (j : Fin n) (k : Fin d) => X j ω k)
          (inferInstance : MeasurableSpace (Fin n → Fin d → ℝ))) μ
          (fun ω => F i ((fun j k => X j ω k), Y i ω)) ω) := by
  /- @proof-region region.target-node.session.729ddbeffc037810 begin -/
  intro Ω _ μ _ n d Y X hY hX hiid F hF_meas C hC hF_bound
  let Z : Ω → (Fin n → Fin d → ℝ) := fun ω j k => X j ω k
  have hZ : Measurable Z := by
    exact measurable_pi_iff.mpr (fun j => hX j)
  have hr_meas : ∀ i : Fin n, Measurable (fun ω => F i (Z ω, Y i ω)) := fun i =>
    (hF_meas i).comp (hZ.prodMk (hY i))
  have hr_int : ∀ i : Fin n, Integrable (fun ω => F i (Z ω, Y i ω)) μ := by
    intro i
    refine Integrable.of_bound (hr_meas i).aestronglyMeasurable C ?_
    filter_upwards with ω
    simpa [Real.norm_eq_abs] using hF_bound i (Z ω) (Y i ω)
  have hprod_meas : Measurable (fun ω => ∏ i : Fin n, F i (Z ω, Y i ω)) := by
    simpa using Finset.measurable_prod (Finset.univ : Finset (Fin n)) (fun i _ => hr_meas i)
  have hprod_int : Integrable (fun ω => ∏ i : Fin n, F i (Z ω, Y i ω)) μ := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable (C ^ n) ?_
    filter_upwards with ω
    have hle : (∏ i : Fin n, |F i (Z ω, Y i ω)|) ≤ ∏ _i : Fin n, C :=
      Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hF_bound i (Z ω) (Y i ω))
    calc
      ‖∏ i : Fin n, F i (Z ω, Y i ω)‖
          = |∏ i : Fin n, F i (Z ω, Y i ω)| := Real.norm_eq_abs _
      _ = ∏ i : Fin n, |F i (Z ω, Y i ω)| := by
            simpa using Finset.abs_prod (Finset.univ : Finset (Fin n))
              (fun i => F i (Z ω, Y i ω))
      _ ≤ ∏ _i : Fin n, C := hle
      _ = C ^ n := by simp [Finset.prod_const]
  let Yvec : Ω → (Fin n → ℝ) := fun ω i => Y i ω
  have hYvec : Measurable Yvec := measurable_pi_iff.mpr hY
  have hX_ind : iIndepFun (fun i ω => X i ω) μ := by
    simpa using hiid.comp
      (fun _ : Fin n => fun p : ℝ × (Fin d → ℝ) => p.2) (fun _ => measurable_snd)
  have hZ_map : Measure.map Z μ = Measure.pi (fun i : Fin n => Measure.map (X i) μ) := by
    refine (Measure.pi_eq ?_).symm
    intro s hs
    rw [Measure.map_apply hZ (MeasurableSet.univ_pi hs)]
    have hpre : Z ⁻¹' Set.univ.pi s =
        ⋂ i ∈ (Finset.univ : Finset (Fin n)), (fun ω => X i ω) ⁻¹' s i := by
      ext ω
      simp [Z, Set.mem_pi]
    rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX_ind)
      Finset.univ (sets := s) (fun i _ => hs i)]
    apply Finset.prod_congr rfl
    intro i _
    rw [Measure.map_apply (hX i) (hs i)]
  let fProd : (Fin n → Fin d → ℝ) × (Fin n → ℝ) → ℝ :=
    fun p => ∏ i : Fin n, F i (p.1, p.2 i)
  have hfProd_meas : Measurable fProd := by
    dsimp [fProd]
    refine Finset.measurable_prod (Finset.univ : Finset (Fin n)) (fun i _ => ?_)
    exact (hF_meas i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hJointCond : condExp (MeasurableSpace.comap Z inferInstance) μ
      (fun ω => fProd (Z ω, Yvec ω))
      =ᵐ[μ]
      (fun ω => ∫ y : Fin n → ℝ, fProd (Z ω, y)
        ∂(condDistrib Yvec Z μ) (Z ω)) := by
    refine condExp_prod_ae_eq_integral_condDistrib hZ hYvec.aemeasurable
      hfProd_meas.stronglyMeasurable ?_
    simpa [fProd, Yvec, Z] using hprod_int
  have hIndCond : ∀ i : Fin n,
      condExp (MeasurableSpace.comap Z inferInstance) μ
        (fun ω => F i (Z ω, Y i ω))
        =ᵐ[μ]
        (fun ω => ∫ y : ℝ, F i (Z ω, y)
          ∂(condDistrib (Y i) Z μ) (Z ω)) := by
    intro i
    refine condExp_prod_ae_eq_integral_condDistrib hZ (hY i).aemeasurable
      (hF_meas i).stronglyMeasurable ?_
    simpa [Z] using hr_int i
  let Vfull := Fin n → Fin d → ℝ
  let κcoord : Fin n → Kernel Vfull ℝ := fun i =>
    (condDistrib (Y i) (X i) μ).comap (fun x : Vfull => x i) (measurable_pi_apply i)
  let κ0 : Kernel Vfull (Fin 0 → ℝ) :=
    Kernel.const Vfull (Measure.dirac (fun i : Fin 0 => i.elim0))
  let κstep (m : ℕ) (hm : m + 1 ≤ n) (κ : Kernel Vfull (Fin m → ℝ)) :
      Kernel Vfull (Fin (m + 1) → ℝ) :=
    Kernel.map ((κcoord ⟨m, Nat.lt_of_succ_le hm⟩).prod κ)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm)
  let κprefix : (m : ℕ) → m ≤ n → Kernel Vfull (Fin m → ℝ) :=
    Nat.rec (motive := fun m => m ≤ n → Kernel Vfull (Fin m → ℝ))
      (fun _ => κ0)
      (fun m ih hm => κstep m hm (ih (Nat.le_of_succ_le hm)))
  let κprod : Kernel Vfull (Fin n → ℝ) := κprefix n le_rfl
  have hκsfinite : ∀ (m : ℕ) (hm : m ≤ n), IsSFiniteKernel (κprefix m hm) := by
    intro m
    induction m with
    | zero =>
        intro hm
        change IsSFiniteKernel κ0
        infer_instance
    | succ m ih =>
        intro hm
        haveI := ih (Nat.le_of_succ_le hm)
        dsimp only [κprefix, κstep]
        infer_instance
  have hκfinite : ∀ (m : ℕ) (hm : m ≤ n), IsFiniteKernel (κprefix m hm) := by
    intro m
    induction m with
    | zero =>
        intro hm
        change IsFiniteKernel κ0
        infer_instance
    | succ m ih =>
        intro hm
        haveI := ih (Nat.le_of_succ_le hm)
        dsimp only [κprefix, κstep]
        infer_instance
  have hκprefix_eval : ∀ (m : ℕ) (hm : m ≤ n) (x : Vfull),
      κprefix m hm x = Measure.pi (fun i : Fin m => κcoord (Fin.castLE hm i) x) := by
    intro m
    induction m with
    | zero =>
        intro hm x
        have hpi : Measure.pi (fun i : Fin 0 => κcoord (Fin.castLE hm i) x) = κprefix 0 hm x := by
          refine Measure.pi_eq ?_
          intro s hs
          change (κ0 x) (Set.univ.pi s) = 1
          simp [κ0, Kernel.const]
        exact hpi.symm
    | succ m ih =>
        intro hm x
        let e := (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (m + 1) => ℝ) (Fin.last m)).symm
        have heval : κprefix (m + 1) hm x =
            Measure.map e
              ((κcoord ⟨m, Nat.lt_of_succ_le hm⟩ x).prod
                (Measure.pi (fun i : Fin m =>
                  κcoord (Fin.castLE (Nat.le_of_succ_le hm) i) x))) := by
          change (κstep m hm (κprefix m (Nat.le_of_succ_le hm))) x = _
          dsimp only [κstep]
          haveI := hκsfinite m (Nat.le_of_succ_le hm)
          rw [Kernel.map_apply _ e.measurable, Kernel.prod_apply,
            ih (Nat.le_of_succ_le hm) x]
        rw [heval]
        refine (Measure.pi_eq ?_).symm
        intro s hs
        rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
        have hpre : e ⁻¹' Set.univ.pi s =
            s (Fin.last m) ×ˢ (Set.univ.pi fun i : Fin m => s i.castSucc) := by
          ext p
          simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
          constructor
          · intro hp
            refine ⟨?_, ?_⟩
            · simpa [e, MeasurableEquiv.piFinSuccAbove] using hp (Fin.last m)
            · intro i
              simpa [e, MeasurableEquiv.piFinSuccAbove] using hp i.castSucc
          · rintro ⟨hlast, hrest⟩ i
            refine Fin.lastCases ?_ ?_ i
            · simpa [e, MeasurableEquiv.piFinSuccAbove] using hlast
            · intro i
              simpa [e, MeasurableEquiv.piFinSuccAbove] using hrest i
        rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
        simp [Fin.castLE]
        exact mul_comm _ _
  have hJointLaw : Measure.map (fun ω => (Z ω, Yvec ω)) μ
      = Measure.map Z μ ⊗ₘ κprod := by
    let Pspace := (i : Fin n) → (ℝ × (Fin d → ℝ))
    let pairLaw : Fin n → Measure (ℝ × (Fin d → ℝ)) := fun i =>
      Measure.map (fun ω => (Y i ω, X i ω)) μ
    let Pvec : Ω → Pspace := fun ω i => (Y i ω, X i ω)
    have hPvec : Measurable Pvec :=
      measurable_pi_iff.mpr (fun i => (hY i).prodMk (hX i))
    have hPairMap : Measure.map Pvec μ = Measure.pi pairLaw := by
      refine (Measure.pi_eq ?_).symm
      intro s hs
      rw [Measure.map_apply hPvec (MeasurableSet.univ_pi hs)]
      have hpre : Pvec ⁻¹' Set.univ.pi s =
          ⋂ i : Fin n, (fun ω => (Y i ω, X i ω)) ⁻¹' s i := by
        ext ω
        dsimp [Pvec]
        rw [Set.mem_preimage, Set.mem_iInter, Set.mem_univ_pi]
        simp only [Set.mem_preimage]
      rw [hpre]
      have hsimple : μ (⋂ i : Fin n, (fun ω => (Y i ω, X i ω)) ⁻¹' s i)
          = ∏ i : Fin n, μ ((fun ω => (Y i ω, X i ω)) ⁻¹' s i) := by
        simpa using (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hiid)
          Finset.univ (sets := s) (fun i _ => hs i)
      rw [hsimple]
      apply Finset.prod_congr rfl
      intro i _
      change μ ((fun ω => (Y i ω, X i ω)) ⁻¹' s i) =
        (Measure.map (fun ω => (Y i ω, X i ω)) μ) (s i)
      rw [Measure.map_apply ((hY i).prodMk (hX i)) (hs i)]
    let toXYe : Pspace ≃ᵐ (Vfull × (Fin n → ℝ)) :=
      { toFun := fun p => (fun i => (p i).2, fun i => (p i).1)
        invFun := fun q i => (q.2 i, q.1 i)
        left_inv := by
          intro p
          ext i <;> rfl
        right_inv := by
          rintro ⟨x, y⟩
          simp
        measurable_toFun := by fun_prop
        measurable_invFun := by
          refine measurable_pi_iff.mpr (fun i => ?_)
          exact ((measurable_pi_apply i).comp measurable_snd).prodMk
            ((measurable_pi_apply i).comp measurable_fst) }
    have hjoint1 : Measure.map (fun ω => (Z ω, Yvec ω)) μ =
        Measure.map toXYe (Measure.pi pairLaw) := by
      rw [← hPairMap, Measure.map_map toXYe.measurable hPvec]
      congr 1
    let ρ : Measure Pspace :=
      Measure.map toXYe.symm (Measure.map Z μ ⊗ₘ κprod)
    have hρ : Measure.pi pairLaw = ρ := by
      refine Measure.pi_eq ?_
      intro s hs
      dsimp only [ρ, κprod]
      rw [Measure.map_apply toXYe.symm.measurable (MeasurableSet.univ_pi hs)]
      let C : Set (Vfull × (Fin n → ℝ)) := {q | ∀ i, (q.2 i, q.1 i) ∈ s i}
      have hpreC : (toXYe.symm : Vfull × (Fin n → ℝ) → Pspace) ⁻¹' Set.univ.pi s = C := by
        ext q
        dsimp [C]
        rw [Set.mem_preimage, Set.mem_univ_pi]
        simp [toXYe]
      have hCmeas : MeasurableSet C := by
        rw [← hpreC]
        exact toXYe.symm.measurable (MeasurableSet.univ_pi hs)
      haveI : IsSFiniteKernel (κprefix n le_rfl) := hκsfinite n le_rfl
      rw [hpreC, Measure.compProd_apply (μ := Measure.map Z μ) (κ := κprefix n le_rfl) hCmeas, hZ_map]
      let s' : Fin n → Set ((Fin d → ℝ) × ℝ) := fun i => Prod.swap ⁻¹' s i
      have hs' : ∀ i, MeasurableSet (s' i) := fun i => measurable_swap (hs i)
      let μi : Fin n → Measure (Fin d → ℝ) := fun i => Measure.map (X i) μ
      let q : ∀ i, (Fin d → ℝ) → ENNReal := fun i t =>
        (condDistrib (Y i) (X i) μ) t {y : ℝ | (y, t) ∈ s i}
      have hq_meas : ∀ i, Measurable (q i) := by
        intro i
        have h := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
          (κ := condDistrib (Y i) (X i) μ) (t := s' i) (hs' i)
        simpa [q, s'] using h
      have hq_le : ∀ i (t : Fin d → ℝ), q i t ≤ 1 := by
        intro i t
        haveI : IsMarkovKernel (condDistrib (Y i) (X i) μ) := inferInstance
        calc
          q i t ≤ (condDistrib (Y i) (X i) μ) t Set.univ :=
            measure_mono (Set.subset_univ _)
          _ = 1 := by simp
      have hκsec : ∀ x : Vfull,
          κprod x (Prod.mk x ⁻¹' C) = ∏ i : Fin n, q i (x i) := by
        intro x
        have hprod_eval : κprod x = Measure.pi (fun i => κcoord i x) := by
          exact hκprefix_eval n le_rfl x
        have hsec : Prod.mk x ⁻¹' C =
            Set.univ.pi (fun i : Fin n => {y : ℝ | (y, x i) ∈ s i}) := by
          ext y
          dsimp [C]
          rw [Set.mem_univ_pi]
          rfl
        rw [hprod_eval, hsec, Measure.pi_pi]
        apply Finset.prod_congr rfl
        intro i _
        dsimp [q, κcoord]
      have hmain_int :
          (∫⁻ x : Vfull, κprod x (Prod.mk x ⁻¹' C) ∂Measure.pi μi)
            = ∫⁻ x : Vfull, (∏ i : Fin n, q i (x i)) ∂Measure.pi μi := by
        apply lintegral_congr
        intro x
        exact hκsec x
      rw [hmain_int]
      let F : Vfull → ENNReal := fun x => ∏ i : Fin n, q i (x i)
      have hF_meas : Measurable F := by
        dsimp [F]
        refine Finset.measurable_prod (Finset.univ : Finset (Fin n)) (fun i _ => ?_)
        exact (hq_meas i).comp (measurable_pi_apply i)
      have hF_le_one : ∀ x, F x ≤ 1 := by
        intro x
        dsimp [F]
        calc
          (∏ i : Fin n, q i (x i)) ≤ ∏ _i : Fin n, (1 : ENNReal) :=
            Finset.prod_le_prod (fun _ _ => zero_le _) (fun i _ => hq_le i (x i))
          _ = 1 := by simp
      have hF_ne_top : ∀ x, F x ≠ ⊤ := by
        intro x
        exact ENNReal.prod_ne_top (fun i _ =>
          ne_of_lt (lt_of_le_of_lt (hq_le i (x i)) ENNReal.one_lt_top))
      have hμi_univ : ∀ i, μi i Set.univ = 1 := by
        intro i
        dsimp [μi]
        rw [Measure.map_apply (hX i) MeasurableSet.univ]
        simp
      have hpi_univ : (Measure.pi μi) Set.univ = 1 := by
        simpa [hμi_univ] using Measure.pi_pi μi (fun _ : Fin n => Set.univ)
      have hL_le_one : (∫⁻ x, F x ∂Measure.pi μi) ≤ 1 := by
        calc
          (∫⁻ x, F x ∂Measure.pi μi) ≤ ∫⁻ _x : Vfull, (1 : ENNReal) ∂Measure.pi μi :=
            lintegral_mono hF_le_one
          _ = (Measure.pi μi) Set.univ := by
            rw [MeasureTheory.lintegral_const]
            simp
          _ = 1 := hpi_univ
      have hL_ne_top : (∫⁻ x, F x ∂Measure.pi μi) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top hL_le_one
      have hAi_le_one : ∀ i, (∫⁻ t, q i t ∂μi i) ≤ 1 := by
        intro i
        calc
          (∫⁻ t, q i t ∂μi i) ≤ ∫⁻ _t : Fin d → ℝ, (1 : ENNReal) ∂μi i :=
            lintegral_mono (hq_le i)
          _ = (μi i) Set.univ := by
            rw [MeasureTheory.lintegral_const]
            simp
          _ = 1 := hμi_univ i
      have hA_ne_top : ∀ i, (∫⁻ t, q i t ∂μi i) ≠ ⊤ := fun i =>
        ne_top_of_le_ne_top ENNReal.one_ne_top (hAi_le_one i)
      have hprodA_ne_top : (∏ i : Fin n, ∫⁻ t, q i t ∂μi i) ≠ ⊤ :=
        ENNReal.prod_ne_top (fun i _ => hA_ne_top i)
      have hlinprod : (∫⁻ x, F x ∂Measure.pi μi)
          = ∏ i : Fin n, ∫⁻ t, q i t ∂μi i := by
        have hL_toReal : (∫⁻ x, F x ∂Measure.pi μi).toReal
            = ∫ x, (F x).toReal ∂Measure.pi μi :=
          (MeasureTheory.integral_toReal hF_meas.aemeasurable
            (Filter.Eventually.of_forall (fun x => lt_top_iff_ne_top.mpr (hF_ne_top x)))).symm
        have hF_toReal : ∀ x, (F x).toReal = ∏ i : Fin n, (q i (x i)).toReal := by
          intro x
          dsimp [F]
          rw [ENNReal.toReal_prod]
        have hIntegral_eq : (∫ x, (F x).toReal ∂Measure.pi μi)
            = ∏ i : Fin n, ∫ t, (q i t).toReal ∂μi i := by
          simp_rw [hF_toReal]
          rw [MeasureTheory.integral_fintype_prod_eq_prod
            (f := fun i t => (q i t).toReal) (μ := μi)]
        have hcoord_real : ∀ i : Fin n,
            (∫ t, (q i t).toReal ∂μi i) = (∫⁻ t, q i t ∂μi i).toReal := by
          intro i
          exact MeasureTheory.integral_toReal (hq_meas i).aemeasurable
            (Filter.Eventually.of_forall (fun t => lt_top_iff_ne_top.mpr
              (ne_of_lt (lt_of_le_of_lt (hq_le i t) ENNReal.one_lt_top))))
        have hL_toReal_prod : (∫⁻ x, F x ∂Measure.pi μi).toReal
            = (∏ i : Fin n, ∫⁻ t, q i t ∂μi i).toReal := by
          rw [hL_toReal, hIntegral_eq, ENNReal.toReal_prod]
          apply Finset.prod_congr rfl
          intro i _
          exact hcoord_real i
        calc
          (∫⁻ x, F x ∂Measure.pi μi)
              = ENNReal.ofReal (∫⁻ x, F x ∂Measure.pi μi).toReal :=
                (ENNReal.ofReal_toReal hL_ne_top).symm
          _ = ENNReal.ofReal (∏ i : Fin n, ∫⁻ t, q i t ∂μi i).toReal := by
                rw [hL_toReal_prod]
          _ = ∏ i : Fin n, ∫⁻ t, q i t ∂μi i :=
                ENNReal.ofReal_toReal hprodA_ne_top
      rw [hlinprod]
      apply Finset.prod_congr rfl
      intro i _
      have hpair_swap : pairLaw i (s i) =
          Measure.map (fun ω => (X i ω, Y i ω)) μ (s' i) := by
        dsimp [pairLaw, s']
        rw [Measure.map_apply ((hY i).prodMk (hX i)) (hs i)]
        rw [Measure.map_apply ((hX i).prodMk (hY i)) (measurable_swap (hs i))]
        congr 1
      rw [hpair_swap]
      rw [← compProd_map_condDistrib (Y := Y i) (X := X i) (hY i).aemeasurable]
      rw [Measure.compProd_apply (hs' i)]
      congr 1
    have hmap : Measure.map toXYe (Measure.pi pairLaw) =
        Measure.map Z μ ⊗ₘ κprod := by
      rw [hρ]
      dsimp only [ρ]
      rw [Measure.map_map toXYe.measurable toXYe.symm.measurable]
      have hid : (toXYe : Pspace → Vfull × (Fin n → ℝ)) ∘ toXYe.symm = id := by
        funext q
        simp
      rw [hid, Measure.map_id]
    exact hjoint1.trans hmap
  have hKernelFactor : ∀ᵐ x ∂(Measure.map Z μ),
      (∫ y : Fin n → ℝ, fProd (x, y) ∂(condDistrib Yvec Z μ) x)
        = ∏ i : Fin n,
          (∫ y : ℝ, F i (x, y) ∂(condDistrib (Y i) Z μ) x) := by
    haveI : IsFiniteKernel (κprefix n le_rfl) := hκfinite n le_rfl
    have hJointKernel : condDistrib Yvec Z μ =ᶠ[ae (Measure.map Z μ)] κprod := by
      refine condDistrib_ae_eq_of_measure_eq_compProd
        (κ := κprefix n le_rfl) Z hYvec.aemeasurable ?_
      simpa [κprod] using hJointLaw
    have hScalarRaw : ∀ i : Fin n,
        condDistrib (Y i) Z μ =ᶠ[ae (Measure.map Z μ)]
          (condDistrib Yvec Z μ).map (fun y : Fin n → ℝ => y i) := by
      intro i
      have h := condDistrib_comp (μ := μ) (Y := Yvec) (X := Z)
        (mβ := (inferInstance : MeasurableSpace (Fin n → Fin d → ℝ)))
        hYvec.aemeasurable (f := fun y : Fin n → ℝ => y i) (measurable_pi_apply i)
      simpa [Function.comp, Yvec] using h
    have hκmap : ∀ i : Fin n, ∀ x : Vfull,
        (κprod.map (fun y : Fin n → ℝ => y i)) x = κcoord i x := by
      intro i x
      have hκcoord_univ : ∀ j : Fin n, κcoord j x Set.univ = 1 := by
        intro j
        dsimp [κcoord]
        haveI : IsMarkovKernel (condDistrib (Y j) (X j) μ) := inferInstance
        simp
      rw [Kernel.map_apply _ (measurable_pi_apply i)]
      have hprod_eval : κprod x = Measure.pi (fun j : Fin n => κcoord j x) := by
        exact hκprefix_eval n le_rfl x
      rw [hprod_eval, Measure.pi_map_eval]
      simp [hκcoord_univ]
    have hScalarKernel : ∀ i : Fin n,
        condDistrib (Y i) Z μ =ᶠ[ae (Measure.map Z μ)] κcoord i := by
      intro i
      filter_upwards [hScalarRaw i, hJointKernel] with x hx hJ
      calc
        condDistrib (Y i) Z μ x
            = ((condDistrib Yvec Z μ).map (fun y : Fin n → ℝ => y i)) x := hx
        _ = Measure.map (fun y : Fin n → ℝ => y i) (condDistrib Yvec Z μ x) := by
              rw [Kernel.map_apply _ (measurable_pi_apply i)]
        _ = Measure.map (fun y : Fin n → ℝ => y i) (κprod x) := by
              rw [hJ]
        _ = (κprod.map (fun y : Fin n → ℝ => y i)) x := by
              rw [Kernel.map_apply _ (measurable_pi_apply i)]
        _ = κcoord i x := hκmap i x
    have hAll : ∀ᵐ x ∂(Measure.map Z μ),
        condDistrib Yvec Z μ x = κprod x ∧
          ∀ i ∈ (Finset.univ : Finset (Fin n)),
            condDistrib (Y i) Z μ x = κcoord i x := by
      have hFin : ∀ᵐ x ∂(Measure.map Z μ),
          ∀ i ∈ (Finset.univ : Finset (Fin n)),
            condDistrib (Y i) Z μ x = κcoord i x := by
        classical
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            filter_upwards [hScalarKernel a, ih] with x hxa hxs
            intro i hi
            rw [Finset.mem_insert] at hi
            rcases hi with rfl | hi
            · exact hxa
            · exact hxs i hi
      filter_upwards [hJointKernel, hFin] with x hx hxi
      exact ⟨hx, hxi⟩
    filter_upwards [hAll] with x hx
    rw [hx.1]
    have hκeval : κprod x = Measure.pi (fun i : Fin n => κcoord i x) := by
      exact hκprefix_eval n le_rfl x
    rw [hκeval]
    change (∫ y : Fin n → ℝ, (∏ i : Fin n, F i (x, y i))
        ∂Measure.pi (fun i : Fin n => κcoord i x))
      = ∏ i : Fin n,
        (∫ y : ℝ, F i (x, y) ∂(condDistrib (Y i) Z μ) x)
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun i y => F i (x, y)) (μ := fun i : Fin n => κcoord i x)]
    apply Finset.prod_congr rfl
    intro i _
    rw [← hx.2 i (Finset.mem_univ i)]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change Integrable (fun ω => F i (Z ω, Y i ω)) μ
    exact hr_int i
  · change Integrable (fun ω => ∏ i : Fin n, F i (Z ω, Y i ω)) μ
    exact hprod_int
  · change condExp (MeasurableSpace.comap Z inferInstance) μ
      (fun ω => fProd (Z ω, Yvec ω))
      =ᵐ[μ]
      (fun ω => ∏ i : Fin n,
        condExp (MeasurableSpace.comap Z inferInstance) μ
          (fun ω => F i (Z ω, Y i ω)) ω)
    have hKernelFactor' : ∀ᵐ ω ∂μ,
        (∫ y : Fin n → ℝ, fProd (Z ω, y) ∂(condDistrib Yvec Z μ) (Z ω))
          = ∏ i : Fin n,
            (∫ y : ℝ, F i (Z ω, y) ∂(condDistrib (Y i) Z μ) (Z ω)) :=
      MeasureTheory.ae_of_ae_map hZ.aemeasurable hKernelFactor
    have hStep1 : condExp (MeasurableSpace.comap Z inferInstance) μ
        (fun ω => fProd (Z ω, Yvec ω))
        =ᵐ[μ]
        (fun ω => ∏ i : Fin n,
          (∫ y : ℝ, F i (Z ω, y) ∂(condDistrib (Y i) Z μ) (Z ω))) := by
      filter_upwards [hJointCond, hKernelFactor'] with ω h1 h2
      exact h1.trans h2
    have hIndAll : ∀ᵐ ω ∂μ,
        ∀ i ∈ (Finset.univ : Finset (Fin n)),
          condExp (MeasurableSpace.comap Z inferInstance) μ
            (fun ω => F i (Z ω, Y i ω)) ω
            = (∫ y : ℝ, F i (Z ω, y) ∂(condDistrib (Y i) Z μ) (Z ω)) := by
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          filter_upwards [hIndCond a, ih] with ω hωa hωs
          intro i hi
          rw [Finset.mem_insert] at hi
          rcases hi with rfl | hi
          · exact hωa
          · exact hωs i hi
    filter_upwards [hStep1, hIndAll] with ω h1 h2
    rw [h1]
    apply Finset.prod_congr rfl
    intro i _
    exact (h2 i (Finset.mem_univ i)).symm
  /- @proof-region region.target-node.session.729ddbeffc037810 end -/

end Statlib.Imported

