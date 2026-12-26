import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base

namespace PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem logistic_weight_uniform_iterated_derivatives_d250b56d : ∀ (m : ℕ) (ell : ℝ) (hm : 0 < m) (hell : 0 < ell),
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (U : Fin m → g2Space r) (b : Fin m → ℝ),
        0 < r → (∀ j : Fin m, ‖U j‖ = 1) →
        let f := g2Smoother U b ell
        let p := g2Pi U b ell
        (∀ (q : ℕ), q ≤ 3 → ∀ (x : g2Space r) (j : Fin m),
          ‖iteratedFDeriv ℝ q (fun y => f y * p j y) x‖ ≤ C) ∧
        (∀ (q : ℕ), q ≤ 3 → ∀ (x : g2Space r) (j k : Fin m),
          ‖iteratedFDeriv ℝ q (fun y => f y * p j y * p k y) x‖ ≤ C) := by
  /- @proof-region region.target-node.session.957b46310a301169 begin -/
  classical
  intro m ell hm hell
  let A := Fin m → ℝ
  let V := (ℝ × A) × A
  let D : V → ℝ := fun z => 1 + ∑ i : Fin m, z.1.2 i * (Real.exp (z.2 i) - 1)
  let W : Fin m → V → ℝ := fun i z => (D z)⁻¹ * (z.1.2 i * Real.exp (z.2 i))
  let G : Fin m → Option (Fin m) → V → ℝ := fun j k z =>
    ((D z)⁻¹ * z.1.1) * W j z * (k.elim 1 fun i => W i z)
  let S : Set V := {z | D z ≠ 0}
  let K : Set V := (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : A) 1)) ×ˢ {0}
  have hD : ContDiff ℝ ⊤ D := by
    dsimp [D, V, A]
    fun_prop
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton
  have hKS : K ⊆ S := by
    rintro ⟨⟨c, w⟩, t⟩ ht
    have ht0 : t = 0 := ht.2
    subst t
    change D ((c, w), 0) ≠ 0
    have hzero (i : Fin m) : (0 : A) i = 0 := rfl
    simp [D, hzero]
  have hGs : ∀ j k, ContDiffOn ℝ ⊤ (G j k) S := by
    intro j k
    have hi : ContDiffOn ℝ ⊤ (fun z => (D z)⁻¹) S := by
      apply hD.contDiffOn.inv
      exact fun z hz => hz
    have hW : ∀ i, ContDiffOn ℝ ⊤ (W i) S := by
      intro i
      have hw : ContDiff ℝ ⊤ (fun z : V => z.1.2 i * Real.exp (z.2 i)) := by
        dsimp [V, A]
        fun_prop
      exact hi.mul hw.contDiffOn
    have hc : ContDiff ℝ ⊤ (fun z : V => z.1.1) := by fun_prop
    have hfirst := (hi.mul hc.contDiffOn).mul (hW j)
    cases k with
    | none => simpa only [G, Option.elim_none, mul_one] using hfirst
    | some i => simpa only [G, Option.elim_some] using hfirst.mul (hW i)
  have hB : ∃ B : ℝ, 0 < B ∧ ∀ (q : ℕ), q ≤ 3 → ∀ j k z, z ∈ K →
      ‖iteratedFDeriv ℝ q (G j k) z‖ ≤ B := by
    have hs : IsOpen S := isOpen_ne_fun hD.continuous continuous_const
    have hb : ∀ a : Fin 4 × Fin m × Option (Fin m), ∃ B : ℝ, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ a.1.val (G a.2.1 a.2.2) z‖ ≤ B := by
      intro a
      apply hK.exists_bound_of_continuousOn
      have hc := (hGs a.2.1 a.2.2).continuousOn_iteratedFDerivWithin
        (m := a.1.val) le_top (hs.uniqueDiffOn (𝕜 := ℝ))
      exact (hc.congr (fun z hz => (iteratedFDerivWithin_of_isOpen a.1.val hs hz).symm)).mono hKS
    choose B hB using hb
    refine ⟨1 + ∑ a, max 0 (B a), by positivity, ?_⟩
    intro q hq j k z hz
    let a : Fin 4 × Fin m × Option (Fin m) := (⟨q, by omega⟩, j, k)
    calc
      ‖iteratedFDeriv ℝ q (G j k) z‖ ≤ B a := hB a z hz
      _ ≤ max 0 (B a) := le_max_right _ _
      _ ≤ ∑ a', max 0 (B a') := Finset.single_le_sum (fun a' _ => le_max_left 0 (B a')) (Finset.mem_univ a)
      _ ≤ 1 + ∑ a', max 0 (B a') := by linarith
  obtain ⟨B, hB0, hB⟩ := hB
  refine ⟨B * max 1 (ell⁻¹ ^ 3), by positivity, ?_⟩
  intro r U b hr hU
  dsimp only
  let L : Fin m → g2Space r →L[ℝ] ℝ := fun i =>
    ell⁻¹ • InnerProductSpace.toDualMap ℝ (g2Space r) (U i)
  have hL (i : Fin m) (v : g2Space r) : L i v = g2Dot (U i) v / ell := by
    change ell⁻¹ * (InnerProductSpace.toDualMap ℝ (g2Space r) (U i)) v = _
    rw [InnerProductSpace.toDualMap_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [g2Dot, dotProduct, div_eq_mul_inv, mul_comm]
  have hLn (i : Fin m) : ‖L i‖ ≤ ell⁻¹ := by
    change ‖ell⁻¹ • InnerProductSpace.toDualMap ℝ (g2Space r) (U i)‖ ≤ _
    rw [norm_smul, LinearIsometry.norm_map, hU, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hell)]
  let M : g2Space r →L[ℝ] V := (0 : g2Space r →L[ℝ] ℝ × A).prod (ContinuousLinearMap.pi L)
  have hM (v : g2Space r) : M v = (0, fun i => L i v) := rfl
  have hMn : ‖M‖ ≤ ell⁻¹ := by
    have he : 0 ≤ ell⁻¹ := by positivity
    apply M.opNorm_le_bound he
    intro v
    rw [hM, Prod.norm_def, norm_zero, max_le_iff]
    refine ⟨by positivity, (pi_norm_le_iff_of_nonneg (mul_nonneg he (norm_nonneg v))).2 ?_⟩
    intro i
    exact ((L i).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hLn i) (norm_nonneg v))
  have hcomp (q : ℕ) (hq : q ≤ 3) (j : Fin m) (k : Option (Fin m)) (z : V) (hz : z ∈ K) :
      ‖iteratedFDeriv ℝ q (fun v : g2Space r => G j k (z + M v)) 0‖ ≤ B * max 1 (ell⁻¹ ^ 3) := by
    let H : V → ℝ := fun a => G j k (z + a)
    let T : Set V := (fun a : V => z + a) ⁻¹' S
    have hs : IsOpen S := isOpen_ne_fun hD.continuous continuous_const
    have ht : IsOpen T := hs.preimage (by fun_prop)
    have hmopen : IsOpen (M ⁻¹' T) := ht.preimage M.continuous
    have h0 : (0 : V) ∈ T := by
      change z + 0 ∈ S
      simpa only [add_zero] using hKS hz
    have hm0 : M 0 ∈ T := by simpa only [map_zero] using h0
    have hH : ContDiffOn ℝ ⊤ H T := by
      have ha : ContDiff ℝ ⊤ (fun a : V => z + a) := by fun_prop
      exact (hGs j k).comp ha.contDiffOn (fun _ ha' => ha')
    have heq := M.iteratedFDerivWithin_comp_right hH (ht.uniqueDiffOn (𝕜 := ℝ))
      (hmopen.uniqueDiffOn (𝕜 := ℝ)) hm0 (i := q) le_top
    rw [iteratedFDerivWithin_of_isOpen q hmopen (show (0 : g2Space r) ∈ M ⁻¹' T from hm0),
      iteratedFDerivWithin_of_isOpen q ht hm0, map_zero,
      iteratedFDeriv_comp_add_left, add_zero] at heq
    change ‖iteratedFDeriv ℝ q (H ∘ M) 0‖ ≤ _
    rw [heq]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply mul_le_mul (hB q hq j k z hz) _ (by positivity) hB0.le
    refine (pow_le_pow_left₀ (norm_nonneg M) hMn q).trans ?_
    by_cases he : ell⁻¹ ≤ 1
    · exact (pow_le_one₀ (by positivity) he).trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ (le_of_lt (lt_of_not_ge he)) hq).trans (le_max_right _ _)
  let E := g2FaceExp U b ell
  let f := g2Smoother U b ell
  let p := g2Pi U b ell
  let Z : g2Space r → ℝ := fun x => 1 + ∑ i, E i x
  have hE (i : Fin m) (x : g2Space r) : 0 < E i x := Real.exp_pos _
  have hZ (x : g2Space r) : 0 < Z x := by
    dsimp [Z]
    have hs : 0 ≤ ∑ i : Fin m, E i x := Finset.sum_nonneg (fun i _ => (hE i x).le)
    linarith
  have hf (x : g2Space r) : f x = (Z x)⁻¹ := rfl
  have hp (i : Fin m) (x : g2Space r) : p i x = f x * E i x := rfl
  have hf0 (x : g2Space r) : 0 < f x := by rw [hf]; exact inv_pos.mpr (hZ x)
  have htotal (x : g2Space r) : f x + ∑ i, p i x = 1 := by
    simp only [hp, ← Finset.mul_sum]
    calc
      f x + f x * (∑ i, E i x) = f x * Z x := by simp [Z, mul_add]
      _ = 1 := by rw [hf]; exact inv_mul_cancel₀ (hZ x).ne'
  have hp0 (i : Fin m) (x : g2Space r) : 0 ≤ p i x := by
    rw [hp]
    exact mul_nonneg (hf0 x).le (hE i x).le
  let z : g2Space r → V := fun x => ((f x, fun i => p i x), 0)
  have hz (x : g2Space r) : z x ∈ K := by
    have hs : 0 ≤ ∑ i : Fin m, p i x := Finset.sum_nonneg (fun i _ => hp0 i x)
    have hsl (i : Fin m) : p i x ≤ ∑ l : Fin m, p l x :=
      Finset.single_le_sum (fun l _ => hp0 l x) (Finset.mem_univ i)
    have hf1 : f x ≤ 1 := by linarith [htotal x]
    have hp1 (i : Fin m) : p i x ≤ 1 := by linarith [hsl i, htotal x, hf0 x]
    exact ⟨⟨⟨(hf0 x).le, hf1⟩, ⟨fun i => hp0 i x, hp1⟩⟩, rfl⟩
  have hshift (i : Fin m) (x v : g2Space r) : E i (x + v) = E i x * Real.exp (L i v) := by
    change Real.exp ((g2Dot (U i) (x + v) - b i) / ell) =
      Real.exp ((g2Dot (U i) x - b i) / ell) * Real.exp (L i v)
    rw [hL, ← Real.exp_add]
    congr 1
    have hdot : g2Dot (U i) (x + v) = g2Dot (U i) x + g2Dot (U i) v := by
      unfold g2Dot
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      change U i d * (x d + v d) = U i d * x d + U i d * v d
      exact mul_add _ _ _
    rw [hdot]
    ring
  have hzx (x v : g2Space r) : z x + M v = ((f x, fun i => p i x), fun i => L i v) := by
    rw [hM]
    change ((f x + 0, (fun i => p i x) + 0), 0 + (fun i => L i v)) = _
    rw [add_zero, add_zero, zero_add]
  have hDZ (x v : g2Space r) : D (z x + M v) = f x * Z (x + v) := by
    have hsum : (∑ i, p i x * Real.exp (L i v)) = f x * ∑ i, E i (x + v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hp, hshift, mul_assoc]
    rw [hzx]
    change 1 + (∑ i, p i x * (Real.exp (L i v) - 1)) = _
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, Z, mul_add]
    linarith [htotal x]
  have hbase (x v : g2Space r) : (D (z x + M v))⁻¹ * (z x + M v).1.1 = f (x + v) := by
    have hza : (z x + M v).1.1 = f x := by rw [hzx]
    rw [hza, hDZ, hf (x + v)]
    field_simp [(hf0 x).ne', (hZ (x + v)).ne']
  have hwgt (i : Fin m) (x v : g2Space r) : W i (z x + M v) = p i (x + v) := by
    have ha : (z x + M v).1.2 i = p i x := by rw [hzx]
    have hb : (z x + M v).2 i = L i v := by rw [hzx]
    have hc : (z x + M v).1.1 = f x := by rw [hzx]
    have hd := hbase x v
    rw [hc] at hd
    simp only [W, ha, hb, hp, hshift]
    rw [← hd]
    ring
  have hfin (q : ℕ) (hq : q ≤ 3) (x : g2Space r) (j : Fin m) (k : Option (Fin m)) :
      ‖iteratedFDeriv ℝ q (fun y => f y * p j y * (k.elim 1 fun i => p i y)) x‖ ≤ B * max 1 (ell⁻¹ ^ 3) := by
    have heq : (fun v => G j k (z x + M v)) =
        fun v => f (x + v) * p j (x + v) * (k.elim 1 fun i => p i (x + v)) := by
      funext v
      cases k <;> simp only [G, Option.elim_none, Option.elim_some, hbase, hwgt]
    have hh := hcomp q hq j k (z x) (hz x)
    rw [heq] at hh
    let F : g2Space r → ℝ := fun y => f y * p j y * (k.elim 1 fun i => p i y)
    change ‖iteratedFDeriv ℝ q (fun v => F (x + v)) 0‖ ≤ _ at hh
    rw [iteratedFDeriv_comp_add_left, add_zero] at hh
    exact hh
  constructor
  · intro q hq x j
    simpa only [Option.elim_none, mul_one] using hfin q hq x j none
  · intro q hq x j k
    exact hfin q hq x j (some k)
  /- @proof-region region.target-node.session.957b46310a301169 end -/

end Statlib.Imported

