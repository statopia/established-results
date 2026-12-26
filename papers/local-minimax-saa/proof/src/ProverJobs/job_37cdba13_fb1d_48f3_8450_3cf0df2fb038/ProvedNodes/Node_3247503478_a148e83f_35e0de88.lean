import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_2016718267_bb87e3cf_66a6a697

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
theorem gaussian_sample_reduction_a148e83f : ∀ (d n : ℕ) (hn : 1 ≤ n) (mu : Vec d) (A : Mat d) (hA : A.PosDef),
    let Y (x : Fin n → Vec d) : Vec d := Real.sqrt (n : ℝ) • (sampleMean x - mu)
    let U (x : Fin n → Vec d) (i : Fin n) : Vec d := x i - sampleMean x
    let reconstruct (yu : Vec d × (Fin n → Vec d)) (i : Fin n) : Vec d :=
      mu + (Real.sqrt (n : ℝ))⁻¹ • yu.1 + yu.2 i
    ∃ nu : ProbabilityMeasure (Fin n → Vec d),
      (∀ t : Vec d,
        Measure.map (fun x : Fin n → Vec d => (Y x, U x))
            (sampleLaw n (localMean n mu t) A) =
          (Measure.map (fun z : Vec d => t + z) (gaussianLaw (0 : Vec d) A)).prod
            (nu : Measure (Fin n → Vec d))) ∧
      Measurable reconstruct ∧
      (∀ x : Fin n → Vec d, reconstruct (Y x, U x) = x) := by
  /- @proof-region region.target-node.session.0a3fc69c464cac58 begin -/
  intro d n hn mu A hA Y U reconstruct
  let r := Real.sqrt (n : ℝ)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (lt_of_le_of_ne (Nat.cast_nonneg n) hn0.symm))
  have hm : Measurable (sampleMean : (Fin n → Vec d) → Vec d) := by
    unfold sampleMean
    fun_prop
  have hU : Measurable U := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply i).sub hm
  have hrec : Measurable reconstruct := by
    apply measurable_pi_lambda
    intro i
    change Measurable (fun yu : Vec d × (Fin n → Vec d) => mu + r⁻¹ • yu.1 + yu.2 i)
    fun_prop
  have hback (x : Fin n → Vec d) : reconstruct (Y x, U x) = x := by
    funext i
    change mu + r⁻¹ • (r • (sampleMean x - mu)) + (x i - sampleMean x) = x i
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    abel
  obtain ⟨nu, hnu⟩ : ∃ nu : ProbabilityMeasure (Fin n → Vec d),
      ∀ t : Vec d, Measure.map (fun x => (Y x, U x)) (sampleLaw n (localMean n mu t) A) =
        (Measure.map (fun z : Vec d => t + z) (gaussianLaw 0 A)).prod (nu : Measure _) := by
    have hsym : ((1 / 2 : ℝ) • (A + A.transpose)).PosSemidef := by
      have ht : A.transpose = A := by simpa using hA.posSemidef.isHermitian.eq
      rw [ht, ← two_smul ℝ A, smul_smul]
      norm_num
      exact hA.posSemidef
    let Q := Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)
    letI : IsProbabilityMeasure Q := by unfold Q; infer_instance
    let F (m : Vec d) (y : Fin d → ℝ) : Fin d → ℝ := m.ofLp + hsym.sqrt.mulVec y
    have hF (m : Vec d) : Measurable (F m) := by
      apply measurable_pi_lambda
      intro j
      simp only [F, Pi.add_apply, Matrix.mulVec, dotProduct]
      fun_prop
    have hGdef (m : Vec d) : gaussianLaw m A =
        Measure.map (WithLp.toLp 2 ∘ F m) Q := by
      unfold gaussianLaw Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hsym, Measure.map_map (WithLp.measurable_toLp 2 _) (hF m)]
    letI (m : Vec d) : IsProbabilityMeasure (gaussianLaw m A) := by
      rw [hGdef m]
      exact Measure.isProbabilityMeasure_map ((WithLp.measurable_toLp 2 _).comp (hF m)).aemeasurable
    have hshift (m : Vec d) : Measure.map (fun z : Vec d => m + z) (gaussianLaw 0 A) =
        gaussianLaw m A := by
      rw [hGdef 0, hGdef m, Measure.map_map (by fun_prop)
        ((WithLp.measurable_toLp 2 _).comp (hF 0))]
      congr 1
      funext y
      change m + WithLp.toLp 2 (0 + hsym.sqrt.mulVec y) =
        WithLp.toLp 2 (m.ofLp + hsym.sqrt.mulVec y)
      rw [zero_add, WithLp.toLp_add]
    let P := sampleLaw n (0 : Vec d) A
    letI : IsProbabilityMeasure P := by
      unfold P sampleLaw
      infer_instance
    have hcoords (i : Fin n) : ProbabilityTheory.HasLaw (fun x : Fin n → Vec d => x i)
        (gaussianLaw 0 A) P := by
      have hi := measurePreserving_eval (fun _ : Fin n => gaussianLaw (0 : Vec d) A) i
      exact ⟨hi.measurable.aemeasurable, hi.map_eq⟩
    have hind : ProbabilityTheory.iIndepFun (fun (i : Fin n) (x : Fin n → Vec d) => x i) P :=
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => gaussianLaw (0 : Vec d) A)
        (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
    have hact (a : ℝ) (x : Vec d) :
        (WithLp.toLp 2 ((a • (1 : Mat d)).mulVec x.ofLp) : Vec d) = a • x := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    have hmat (a b : ℝ) :
        (a • (1 : Mat d)) * A * (b • (1 : Mat d)).transpose = (a * b) • A := by
      simp [Matrix.transpose_smul, smul_smul, mul_comm b a]
    have hrr : r * r = (n : ℝ) := by
      simpa [r, pow_two] using Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    let Z (x : Fin n → Vec d) : Vec d := r⁻¹ • ∑ i : Fin n, x i
    have hZ : Measurable Z := by
      unfold Z
      fun_prop
    let c : Option (Fin n) → Fin n → ℝ :=
      fun j i => match j with
        | none => r⁻¹
        | some k => (if i = k then 1 else 0) - (n : ℝ)⁻¹
    have hG := gaussian_linear_blocks_bb87e3cf.{0, 0, 0, 0} d (Fin n) (Option (Fin n)) P
      (fun i x => x i) (fun _ => 0) (fun _ => A) (fun _ => hA.posSemidef) hcoords hind
      (fun j i => c j i • (1 : Mat d)) (fun _ => 0)
    dsimp only at hG
    simp only [hact, smul_zero, Finset.sum_const_zero, add_zero, zero_add, hmat] at hG
    have hc (k : Fin n) : ∑ i : Fin n, c (some k) i = 0 := by
      simp [c, Finset.sum_sub_distrib, hn0]
    have hcross (k : Fin n) : (∑ i : Fin n, (c none i * c (some k) i) • A) = 0 := by
      simp only [c] at hc ⊢
      rw [← Finset.sum_smul, ← Finset.mul_sum, hc, mul_zero, zero_smul]
    have hvar : (∑ i : Fin n, (c none i * c none i) • A) = A := by
      have hcoef : (n : ℝ) * (r⁻¹ * r⁻¹) = 1 := by
        rw [← hrr]
        field_simp
      rw [← Finset.sum_smul]
      simp [c, nsmul_eq_mul, hcoef]
    have hZlaw : Measure.map Z P = gaussianLaw 0 A := by
      have h := (hG.2.1 none).map_eq
      rw [hvar] at h
      simpa [c, Z, Finset.smul_sum] using h
    have hres (x : Fin n → Vec d) (k : Fin n) : (∑ i, c (some k) i • x i) = U x k := by
      simp [c, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sampleMean, U]
    let s : Set (Option (Fin n)) := {none}
    let q : Set (Option (Fin n)) := Set.range some
    have hdis : Disjoint s q := by
      simp [s, q]
    have hblocks := hG.2.2.1 s q hdis (by
      intro j k
      have hj : (j : Option (Fin n)) = none := Set.mem_singleton_iff.mp j.property
      obtain ⟨l, hl⟩ := k.property
      rw [hj, ← hl]
      exact hcross l)
    let f (v : s → Vec d) := v ⟨none, by simp [s]⟩
    let g (v : q → Vec d) (k : Fin n) := v ⟨some k, ⟨k, rfl⟩⟩
    have hf : Measurable f := measurable_pi_apply _
    have hg : Measurable g := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
    have hzu : ProbabilityTheory.IndepFun Z U P := by
      simpa [f, g, Function.comp_def, hres, Z, c, ← Finset.smul_sum] using hblocks.comp hf hg
    have hprod : Measure.map (fun x => (Z x, U x)) P =
        (gaussianLaw 0 A).prod (Measure.map U P) := by
      rw [← hZlaw]
      exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hU.aemeasurable).1 hzu
    letI : IsProbabilityMeasure (Measure.map U P) := Measure.isProbabilityMeasure_map hU.aemeasurable
    refine ⟨⟨Measure.map U P, inferInstance⟩, ?_⟩
    intro t
    let m := localMean n mu t
    let T (x : Fin n → Vec d) (i : Fin n) : Vec d := m + x i
    have hmadd : Measurable (fun z : Vec d => m + z) := by fun_prop
    have hT : MeasurePreserving T P (sampleLaw n m A) :=
      measurePreserving_pi (fun _ : Fin n => gaussianLaw (0 : Vec d) A)
        (fun _ : Fin n => gaussianLaw m A) (fun _ => ⟨hmadd, hshift m⟩)
    have hmean (x : Fin n → Vec d) : sampleMean (T x) = m + sampleMean x := by
      unfold sampleMean
      simp only [T, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [smul_add, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    have hUT (x : Fin n → Vec d) : U (T x) = U x := by
      funext i
      change m + x i - sampleMean (T x) = x i - sampleMean x
      rw [hmean]
      abel
    have hYT (x : Fin n → Vec d) : Y (T x) = t + Z x := by
      have hrn : r * (n : ℝ)⁻¹ = r⁻¹ := by
        rw [← hrr]
        field_simp
      have hx : m + sampleMean x - mu = r⁻¹ • t + sampleMean x := by
        change mu + r⁻¹ • t + sampleMean x - mu = r⁻¹ • t + sampleMean x
        abel
      change r • (sampleMean (T x) - mu) = t + r⁻¹ • ∑ i, x i
      rw [hmean, hx, smul_add, smul_smul, mul_inv_cancel₀ hr, one_smul,
        sampleMean, smul_smul, hrn]
    have hY : Measurable Y := by
      change Measurable (fun x : Fin n → Vec d => r • (sampleMean x - mu))
      fun_prop
    let L (z : Vec d) : Vec d := t + z
    have hL : Measurable L := by unfold L; fun_prop
    have hLprod : Measurable (Prod.map L (id : (Fin n → Vec d) → (Fin n → Vec d))) :=
      (hL.comp measurable_fst).prodMk measurable_snd
    have hcomp : (fun x => (Y x, U x)) ∘ T =
        Prod.map L id ∘ (fun x => (Z x, U x)) := by
      funext x
      exact Prod.ext (hYT x) (hUT x)
    change Measure.map (fun x => (Y x, U x)) (sampleLaw n m A) =
      (Measure.map L (gaussianLaw 0 A)).prod (Measure.map U P)
    rw [← hT.map_eq, Measure.map_map (hY.prodMk hU) hT.measurable, hcomp,
      ← Measure.map_map hLprod (hZ.prodMk hU), hprod]
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (gaussianLaw (0 : Vec d) A) (Measure.map U P) hL measurable_id).symm
  exact ⟨nu, hnu, hrec, hback⟩
  /- @proof-region region.target-node.session.0a3fc69c464cac58 end -/

end Statlib.Imported
