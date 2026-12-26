import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_offdiagonal_quadratic_sixth_e7e3ab5b : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : ℕ) (hd : 0 < d) (z : Ω → Fin d → ℝ) (hz : Measurable z)
    (hzind : iIndepFun (fun (j : Fin d) (ω : Ω) => z ω j) μ)
    (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hcoord : ∀ j : Fin d,
      Integrable (fun ω => |z ω j| ^ (6 : ℕ)) μ ∧
        (∫ ω, |z ω j| ^ (6 : ℕ) ∂μ) ≤ L)
    (hlinear : ∀ c : Fin d → ℝ,
      Integrable (fun ω => |(∑ j : Fin d, c j * z ω j)| ^ (6 : ℕ)) μ ∧
        (∫ ω, |(∑ j : Fin d, c j * z ω j)| ^ (6 : ℕ) ∂μ) ≤
          K * (∑ j : Fin d, c j ^ (2 : ℕ)) ^ (3 : ℕ))
    (A : Matrix (Fin d) (Fin d) ℝ),
    let O : Ω → ℝ := fun ω =>
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, z ω i * A i j * z ω j
    Integrable (fun ω => |O ω| ^ (6 : ℕ)) μ ∧
      (∫ ω, |O ω| ^ (6 : ℕ) ∂μ) ≤
        (4 : ℝ) ^ (6 : ℕ) * K * L * (d : ℝ) ^ (3 : ℕ) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A‖ ^ (6 : ℕ) := by
  /- @proof-region region.target-node.session.a26dc339b7e3891c begin -/
  classical
  intro Ω _ μ _ d hd z hz hzind K L hK hL hcoord hlinear A
  dsimp only
  let N := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A‖
  let mask (S : Finset (Fin d)) (v : Fin d → ℝ) : Fin d → ℝ :=
    fun j => if j ∈ S then v j else 0
  have hm_sq (S : Finset (Fin d)) (v : Fin d → ℝ) :
      (∑ j, (mask S v j) ^ 2) ≤ ∑ j, v j ^ 2 := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ S <;> simp [mask, hj, sq_nonneg]
  have hn_sq (v : Fin d → ℝ) :
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ j, v j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hop (v : Fin d → ℝ) :
      (∑ j, (A.mulVec v j) ^ 2) ≤ N ^ 2 * ∑ j, v j ^ 2 := by
    have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d) A).le_opNorm
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))
    have he : Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 v) =
        WithLp.toLp 2 (A.mulVec v) := by
      calc
        _ = Matrix.toEuclideanLin A (WithLp.toLp 2 v) :=
          congrArg (fun f : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) =>
            f (WithLp.toLp 2 v)) (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A)
        _ = _ := Matrix.toEuclideanLin_apply A _
    rw [he] at h
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [mul_pow, hn_sq, hn_sq] at h'
  have havg {ι : Type} (s : Finset ι) (hs : 0 < s.card) {D : Set ℝ}
      {f : ℝ → ℝ} (hf : ConvexOn ℝ D f) (p : ι → ℝ) (hp : ∀ i ∈ s, p i ∈ D) :
      f ((s.card : ℝ)⁻¹ * ∑ i ∈ s, p i) ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, f (p i) := by
    simp only [Finset.mul_sum]
    apply hf.map_sum_le (w := fun _ => (s.card : ℝ)⁻¹)
    · intro i hi
      positivity
    · have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
      simp [Finset.sum_const, nsmul_eq_mul, hc]
    · exact hp
  have habs (r : ℝ) : |r| ^ (6 : ℕ) = r ^ (6 : ℕ) := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  have hcube (v : Fin d → ℝ) :
      (∑ j, v j ^ 2) ^ 3 ≤ (d : ℝ) ^ 2 * ∑ j, |v j| ^ (6 : ℕ) := by
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    have hs : 0 < (Finset.univ : Finset (Fin d)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hd
    have h := havg Finset.univ hs (convexOn_pow (𝕜 := ℝ) 3)
      (fun j : Fin d => v j ^ 2) (fun j _ => show 0 ≤ v j ^ 2 from sq_nonneg _)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (d : ℝ)^3 by positivity)
    have he : (d : ℝ) * (d : ℝ)⁻¹ = 1 := by field_simp
    calc
      _ = (d : ℝ)^3 * ((d : ℝ)⁻¹ * ∑ j, v j ^ 2)^3 := by rw [← mul_pow, ← mul_assoc, he, one_mul]
      _ ≤ (d : ℝ)^3 * ((d : ℝ)⁻¹ * ∑ j, (v j ^ 2)^3) := h'
      _ = _ := by
        have hf : (d : ℝ)^3 * (d : ℝ)⁻¹ = (d : ℝ)^2 := by field_simp
        rw [← mul_assoc, hf]
        simp only [habs, ← pow_mul]
  have hzm (j : Fin d) : Measurable (fun ω => z ω j) :=
    (measurable_pi_apply j).comp hz
  let x (S : Finset (Fin d)) (ω : Ω) : S → ℝ := fun j => z ω j
  let ext (S : Finset (Fin d)) (v : S → ℝ) : Fin d → ℝ :=
    fun j => if hj : j ∈ S then v ⟨j, hj⟩ else 0
  have hx (S : Finset (Fin d)) : Measurable (x S) :=
    measurable_pi_iff.mpr (fun j => hzm j)
  have hex (S : Finset (Fin d)) (j : Fin d) : Measurable (fun v => ext S v j) := by
    by_cases hj : j ∈ S
    · simpa [ext, hj] using (measurable_pi_apply (X := fun _ : S => ℝ) ⟨j, hj⟩)
    · simp [ext, hj, measurable_const]
  have hext (S : Finset (Fin d)) (ω : Ω) : ext S (x S ω) = mask S (z ω) := by
    funext j
    by_cases hj : j ∈ S <;> simp [ext, x, mask, hj]
  let T (S : Finset (Fin d)) := Finset.univ \ S
  let U (S : Finset (Fin d)) (ω : Ω) : ℝ :=
    ∑ i, (mask S (A.mulVec (mask (T S) (z ω))) i) * z ω i
  let C := K * N ^ 6 * ((d : ℝ) ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdom (v : Fin d → ℝ) (S : Finset (Fin d)) :
      K * (∑ j, (mask S (A.mulVec v) j) ^ 2)^3 ≤ C * ∑ j, |v j| ^ (6 : ℕ) := by
    have h1 := (hm_sq S (A.mulVec v)).trans (hop v)
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => sq_nonneg _) ) h1 3) hK
    calc
      _ ≤ K * (N ^ 2 * ∑ j, v j ^ 2)^3 := h2
      _ = (K * N ^ 6) * (∑ j, v j ^ 2)^3 := by ring
      _ ≤ (K * N ^ 6) * ((d : ℝ)^2 * ∑ j, |v j| ^ (6 : ℕ)) :=
        mul_le_mul_of_nonneg_left (hcube v) (by positivity)
      _ = _ := by simp only [C, mul_assoc]
  have hiC : Integrable (fun ω => C * ∑ j, |z ω j| ^ (6 : ℕ)) μ :=
    (integrable_finset_sum Finset.univ (fun j _ => (hcoord j).1)).const_mul C
  have hIC : (∫ ω, C * ∑ j, |z ω j| ^ (6 : ℕ) ∂μ) ≤ K * L * (d : ℝ)^3 * N^6 := by
    rw [integral_const_mul, integral_finset_sum Finset.univ (fun j _ => (hcoord j).1)]
    calc
      _ ≤ C * ∑ _j : Fin d, L :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => (hcoord j).2)) hC
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, C]; ring
  have hpart (S : Finset (Fin d)) : Integrable (fun ω => |U S ω| ^ (6 : ℕ)) μ ∧
      (∫ ω, |U S ω| ^ (6 : ℕ) ∂μ) ≤ K * L * (d : ℝ)^3 * N^6 := by
    let ν := Measure.map (x S) μ
    let ρ := Measure.map (x (T S)) μ
    letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hx S).aemeasurable
    letI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map (hx (T S)).aemeasurable
    let c (v : T S → ℝ) := mask S (A.mulVec (ext (T S) v))
    let F (p : (S → ℝ) × (T S → ℝ)) := |∑ j, A.mulVec (ext (T S) p.2) j * ext S p.1 j| ^ (6 : ℕ)
    have hF : Measurable F := by
      apply Measurable.pow_const _ _
      apply Measurable.abs
      apply Finset.measurable_sum
      intro j _
      apply Measurable.mul _ ((hex S j).comp measurable_fst)
      change Measurable (fun p : (S → ℝ) × (T S → ℝ) => ∑ k, A j k * ext (T S) p.2 k)
      exact Finset.measurable_sum _ (fun k _ => measurable_const.mul ((hex (T S) k).comp measurable_snd))
    have hslice (v : T S → ℝ) (ω : Ω) : F (x S ω, v) = |∑ j, c v j * z ω j| ^ (6 : ℕ) := by
      simp only [F, hext]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ S <;> simp [c, mask, hj]
    have hsliceM (v : T S → ℝ) : Measurable (fun u => F (u, v)) :=
      hF.comp (measurable_id.prodMk measurable_const)
    have hsliceI (v : T S → ℝ) : Integrable (fun u => F (u, v)) ν := by
      refine (integrable_map_measure (hsliceM v).aestronglyMeasurable (hx S).aemeasurable).2 ?_
      change Integrable (fun ω => F (x S ω, v)) μ
      simpa only [hslice] using (hlinear (c v)).1
    let G (v : T S → ℝ) := ∫ u, F (u, v) ∂ν
    have hG : StronglyMeasurable G :=
      StronglyMeasurable.integral_prod_left (f := fun u v => F (u, v)) hF.stronglyMeasurable
    have hGnon (v : T S → ℝ) : 0 ≤ G v := integral_nonneg (fun _ => by dsimp [F]; positivity)
    have hGle (v : T S → ℝ) : G v ≤ C * ∑ j, |ext (T S) v j| ^ (6 : ℕ) := by
      dsimp only [G, ν]
      rw [integral_map (hx S).aemeasurable (hsliceM v).aestronglyMeasurable]
      simp only [hslice]
      exact (hlinear (c v)).2.trans (hdom (ext (T S) v) S)
    have hGle' (ω : Ω) : G (x (T S) ω) ≤ C * ∑ j, |z ω j| ^ (6 : ℕ) := by
      refine (hGle _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hC)
      intro j _
      rw [hext]
      by_cases hj : j ∈ T S <;> simp [mask, hj]
    have hGi : Integrable (fun ω => G (x (T S) ω)) μ := by
      apply hiC.mono' (hG.measurable.comp (hx (T S))).aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun ω => by
        change ‖G (x (T S) ω)‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (hGnon _)]
        exact hGle' ω)
    have hGρ : Integrable G ρ :=
      (integrable_map_measure hG.aestronglyMeasurable (hx (T S)).aemeasurable).2 hGi
    have hFi : Integrable F (ν.prod ρ) := by
      apply (integrable_prod_iff' hF.aestronglyMeasurable).2
      refine ⟨Filter.Eventually.of_forall hsliceI, ?_⟩
      have he : (fun v => ∫ u, ‖F (u, v)‖ ∂ν) = G := by
        funext v
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun u => by
          change ‖F (u, v)‖ = F (u, v)
          rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; positivity)])
      rwa [he]
    have hprod : Measure.map (fun ω => (x S ω, x (T S) ω)) μ = ν.prod ρ :=
      (indepFun_iff_map_prod_eq_prod_map_map (hx S).aemeasurable (hx (T S)).aemeasurable).1
        (hzind.indepFun_finset S (T S) Finset.disjoint_sdiff hzm)
    have hcomp (ω : Ω) : F (x S ω, x (T S) ω) = |U S ω| ^ (6 : ℕ) := by
      rw [hslice]
      simp only [c, U, hext]
    have hpair := (hx S).prodMk (hx (T S))
    constructor
    · have hi := (integrable_map_measure hF.aestronglyMeasurable hpair.aemeasurable).1
          (hprod ▸ hFi)
      change Integrable (fun ω => F (x S ω, x (T S) ω)) μ at hi
      simpa only [hcomp] using hi
    · calc
        _ = ∫ p, F p ∂Measure.map (fun ω => (x S ω, x (T S) ω)) μ := by
          rw [integral_map hpair.aemeasurable hF.aestronglyMeasurable]
          simp only [hcomp]
        _ = ∫ v, G v ∂ρ := by rw [hprod, integral_prod_symm F hFi]
        _ = ∫ ω, G (x (T S) ω) ∂μ :=
          integral_map (hx (T S)).aemeasurable hG.aestronglyMeasurable
        _ ≤ _ := (integral_mono hGi hiC hGle').trans hIC
  let P := (Finset.univ : Finset (Fin d)).powerset
  let q : ℝ := P.card
  have hP : 0 < P.card := Finset.card_pos.mpr
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hq : 0 < q := by
    change (0 : ℝ) < (P.card : ℝ)
    exact_mod_cast hP
  have hsplit (R : Finset (Fin d)) (a : Fin d) (ha : a ∉ R)
      (f : Finset (Fin d) → ℝ) :
      (∑ S ∈ (insert a R).powerset, f S) =
        (∑ S ∈ R.powerset, f S) + ∑ S ∈ R.powerset, f (insert a S) := by
    have hnot (S : Finset (Fin d)) (hS : S ∈ R.powerset) : a ∉ S :=
      fun h => ha (Finset.mem_powerset.mp hS h)
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · intro S hS W hW h
      have he := congrArg (fun B : Finset (Fin d) => B.erase a) h
      simpa only [Finset.erase_insert (hnot S hS), Finset.erase_insert (hnot W hW)] using he
    · apply Finset.disjoint_left.mpr
      intro S hS hI
      obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hI
      exact hnot _ hS (Finset.mem_insert.mpr (Or.inl rfl))
  have hcount (i j : Fin d) (r : ℝ) :
      4 * (∑ S ∈ P, if i ∈ S ∧ j ∉ S then r else 0) = q * (if j = i then 0 else r) := by
    by_cases hji : j = i
    · subst j
      simp
    let B := (Finset.univ : Finset (Fin d)).erase j
    let R := B.erase i
    have hjB : j ∉ B := Finset.notMem_erase _ _
    have hiR : i ∉ R := Finset.notMem_erase _ _
    have hjR : j ∉ R := fun h => hjB (Finset.mem_erase.mp h).2
    have hB : insert j B = Finset.univ := Finset.insert_erase (Finset.mem_univ j)
    have hR : insert i R = B := Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩)
    have hqB := hsplit B j hjB (fun _ => (1 : ℝ))
    have hqR := hsplit R i hiR (fun _ => (1 : ℝ))
    rw [hB] at hqB
    rw [hR] at hqR
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hqB hqR
    have hqr : q = 4 * (R.powerset.card : ℝ) := by
      change ((Finset.univ : Finset (Fin d)).powerset.card : ℝ) = _
      linarith
    let f : Finset (Fin d) → ℝ := fun S => if i ∈ S ∧ j ∉ S then r else 0
    change 4 * (∑ S ∈ P, f S) = _
    have h1 := hsplit B j hjB f
    rw [hB] at h1
    have h2 := hsplit R i hiR f
    rw [hR] at h2
    have hzj : (∑ S ∈ B.powerset, f (insert j S)) = 0 := by simp [f]
    have hzi : (∑ S ∈ R.powerset, f S) = 0 := by
      apply Finset.sum_eq_zero
      intro S hS
      have hn : i ∉ S := fun h => hiR (Finset.mem_powerset.mp hS h)
      simp [f, hn]
    have hyi : (∑ S ∈ R.powerset, f (insert i S)) = (R.powerset.card : ℝ) * r := by
      calc
        _ = ∑ _S ∈ R.powerset, r := by
          apply Finset.sum_congr rfl
          intro S hS
          have hn : j ∉ S := fun h => hjR (Finset.mem_powerset.mp hS h)
          simp [f, Finset.mem_insert, hji, hn]
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    change (∑ S ∈ P, f S) = _ at h1
    rw [h1, hzj, add_zero, h2, hzi, zero_add, hyi, hqr, if_neg hji]
    ring
  let O (ω : Ω) : ℝ := ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, z ω i * A i j * z ω j
  let b (ω : Ω) (i j : Fin d) := z ω i * A i j * z ω j
  let e (ω : Ω) (S : Finset (Fin d)) (i j : Fin d) :=
    if i ∈ S ∧ j ∉ S then b ω i j else 0
  have hU (ω : Ω) (S : Finset (Fin d)) : U S ω = ∑ i, ∑ j, e ω S i j := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · change mask S (A.mulVec (mask (T S) (z ω))) i * z ω i = _
      simp only [mask, if_pos hi, Matrix.mulVec, dotProduct, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ S <;> simp [e, hi, hj, T, b] <;> ring
    · change mask S (A.mulVec (mask (T S) (z ω))) i * z ω i = _
      simp [mask, e, hi]
  have hO (ω : Ω) : 4 * (∑ S ∈ P, U S ω) = q * O ω := by
    simp only [hU]
    have hswap : (∑ S ∈ P, ∑ i, ∑ j, e ω S i j) = ∑ i, ∑ j, ∑ S ∈ P, e ω S i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    rw [hswap]
    simp only [Finset.mul_sum, e, hcount, O]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    let g : Fin d → ℝ := fun j => if j = i then 0 else b ω i j
    calc
      (∑ j, g j) = (∑ j ∈ Finset.univ.erase i, g j) + g i :=
        (Finset.sum_erase_add Finset.univ g (Finset.mem_univ i)).symm
      _ = _ := by
        simp only [g, if_pos rfl, add_zero]
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_neg (Finset.mem_erase.mp hj).1]
  have hscale (ω : Ω) : O ω = 4 * (q⁻¹ * ∑ S ∈ P, U S ω) := by
    have h := hO ω
    field_simp [hq.ne']
    linarith
  let W (ω : Ω) := ((4 : ℝ)^6 * q⁻¹) * ∑ S ∈ P, |U S ω| ^ (6 : ℕ)
  have hpoint (ω : Ω) : |O ω| ^ (6 : ℕ) ≤ W ω := by
    have h := havg P hP ((show Even (6 : ℕ) by decide).convexOn_pow (𝕜 := ℝ))
      (fun S => U S ω) (fun _ _ => Set.mem_univ _)
    change (q⁻¹ * ∑ S ∈ P, U S ω)^6 ≤ q⁻¹ * ∑ S ∈ P, U S ω ^ 6 at h
    rw [habs, hscale, mul_pow]
    simpa only [W, habs, mul_assoc] using
      (mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 4^6 by positivity))
  have hWi : Integrable W μ :=
    (integrable_finset_sum P (fun S _ => (hpart S).1)).const_mul _
  have hOm : Measurable O := by
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    exact ((hzm i).mul measurable_const).mul (hzm j)
  have hOi : Integrable (fun ω => |O ω| ^ (6 : ℕ)) μ := by
    apply hWi.mono' (hOm.abs.pow_const (6 : ℕ)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      change ‖|O ω| ^ (6 : ℕ)‖ ≤ W ω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpoint ω)
  refine ⟨hOi, (integral_mono hOi hWi hpoint).trans ?_⟩
  dsimp only [W]
  rw [integral_const_mul, integral_finset_sum P (fun S _ => (hpart S).1)]
  calc
    _ ≤ ((4 : ℝ)^6 * q⁻¹) * ∑ _S ∈ P, (K * L * (d : ℝ)^3 * N^6) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun S _ => (hpart S).2)) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      change ((4 : ℝ)^6 * q⁻¹) * (q * (K * L * (d : ℝ)^3 * N^6)) =
        (4 : ℝ)^6 * K * L * (d : ℝ)^3 * N^6
      field_simp
      <;> ring
  /- @proof-region region.target-node.session.a26dc339b7e3891c end -/

end Statlib.Imported

