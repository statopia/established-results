import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_1069030486_8be4657e_11b2ad88
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_2053342955_2cf7bdef_21c3fbdd
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_4095921530_eb2c68de_334469f0

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff



open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem randomized_lindeberg_expansion_2ee53dab : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (X Y : Fin n → Ω → Fin d → ℝ)
    (hXmeas : ∀ i : Fin n, Measurable (X i))
    (hYmeas : ∀ i : Fin n, Measurable (Y i))
    (hIndep : iIndepFun (fun (i : Fin n) (ω : Ω) => (X i ω, Y i ω)) μ)
    (k : ℕ) (gamma : ℝ) (hgammaPos : 0 < gamma) (hgammaLe : gamma ≤ 1)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (eta sigma : ℝ) (heta : 0 < eta) (hsigma : 0 < sigma)
    (hMonomial : ∀ (i : Fin n) (a : Fin d → ℕ), yurinskiiDegree a ≤ k →
      Integrable (fun ω => yurinskiiMonomial a (X i ω)) μ ∧
      Integrable (fun ω => yurinskiiMonomial a (Y i ω)) μ)
    (hMixed : ∀ i : Fin n,
      Integrable (fun ω => yurinskiiNormTwo (X i ω) ^ k *
        Real.rpow (yurinskiiNormP p (X i ω)) gamma) μ ∧
      Integrable (fun ω => yurinskiiNormTwo (Y i ω) ^ k *
        Real.rpow (yurinskiiNormP p (Y i ω)) gamma) μ),
    let f := yurinskiiSmooth A p eta sigma
    let axis : Fin d → (Fin d → ℝ) := fun j => Pi.single j (1 : ℝ)
    let coordLine : (Fin d → ℝ) → Fin d → ℝ → (Fin d → ℝ) :=
      fun x j t => x + t • axis j
    let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun a =>
      (List.ofFn (fun j : Fin d => j)).foldr
        (fun (j : Fin d) (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) =>
          iteratedDeriv (a j) (fun t : ℝ => F (coordLine x j t)) 0) f
    let P (r i : Fin n) : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter (fun perm : Equiv.Perm (Fin n) => perm r = i)
    let W (r : Fin n) (perm : Equiv.Perm (Fin n)) (ω : Ω) : Fin d → ℝ :=
      (∑ s ∈ Finset.Iio r, X (perm s) ω) + (∑ s ∈ Finset.Ioi r, Y (perm s) ω)
    let M (r i : Fin n) (h : (Fin d → ℝ) → ℝ) : ℝ :=
      (∑ perm ∈ P r i, ∫ ω, h (W r perm ω) ∂μ) / ((P r i).card : ℝ)
    |(∫ ω, f (∑ i : Fin n, X i ω) - f (∑ i : Fin n, Y i ω) ∂μ) -
      (1 / (n : ℝ)) * (∑ r : Fin n, ∑ i : Fin n,
        ∑ ell ∈ Finset.Icc 1 k, ∑ a ∈ yurinskiiMultiIndices d ell,
          (yurinskiiDeltaMoment μ X Y a i / (yurinskiiMultiFactorial a : ℝ)) * M r i (D a))| ≤
      (n : ℝ) * yurinskiiBetaBar μ X Y p k gamma / (sigma ^ k * Real.rpow eta gamma) := by
  /- @proof-region region.target-node.session.81338c7a20169c4e begin -/
  classical
  intro Ω _ μ _ n d hn hd X Y hXmeas hYmeas hIndep k gamma hgammaPos hgammaLe A hA p hp eta sigma heta hsigma hMonomial hMixed f axis coordLine D P W M
  obtain ⟨_, _, hSmooth, hZero, hLine, hEq, hBound⟩ :=
    gaussian_cutoff_jet_eb2c68de d hd A hA p hp eta sigma heta hsigma
  change ∀ a, _ = D a at hEq
  have hD (a : Fin d → ℕ) : ContDiff ℝ 1 (D a) := by
    rw [← hEq a]
    exact (hSmooth a).of_le (by decide)
  have hD0 : D 0 = f := (hEq 0).symm.trans hZero
  have hDb (a : Fin d → ℕ) (x : Fin d → ℝ) :
      |D a x| ≤ (sigma ^ yurinskiiDegree a)⁻¹ * Real.sqrt (yurinskiiMultiFactorial a : ℝ) := by
    rw [← hEq a]
    exact hBound a x
  have hCoord (a : Fin d → ℕ) (j : Fin d) (x : Fin d → ℝ) :
      fderiv ℝ (D a) x (Pi.single j (1 : ℝ) : Fin d → ℝ) =
        D (a + Pi.single j (1 : ℕ)) x := by
    have hl : HasDerivAt (coordLine x j) (axis j) 0 := by
      simpa [coordLine] using (((hasDerivAt_id (0 : ℝ)).smul_const (axis j)).const_add x)
    have hx : coordLine x j 0 = x := by simp [coordLine]
    have hF : HasFDerivAt (D a) (fderiv ℝ (D a) x) (coordLine x j 0) := by
      rw [hx]
      exact ((hD a).differentiable (by decide) x).hasFDerivAt
    have hL : HasDerivAt (fun t : ℝ => D a (coordLine x j t))
        (D (a + Pi.single j (1 : ℕ)) x) 0 := by
      rw [← hEq a]
      convert hLine a j x using 1
      exact (congrFun (hEq (a + Pi.single j (1 : ℕ))) x).symm
    exact (hF.comp_hasDerivAt 0 hl).deriv.symm.trans hL.deriv
  have hdeg {v : ℕ} {a : Fin d → ℕ} (ha : a ∈ yurinskiiMultiIndices d v) :
      yurinskiiDegree a = v := (Finset.mem_filter.mp ha).2
  have hindices0 : yurinskiiMultiIndices d 0 = {0} := by
    ext a
    constructor
    · intro ha
      apply Finset.mem_singleton.mpr
      funext j
      have hj : a j ≤ ∑ z : Fin d, a z :=
        Finset.single_le_sum (f := a) (fun b _ => Nat.zero_le (a b)) (Finset.mem_univ j)
      change a j ≤ yurinskiiDegree a at hj
      rw [hdeg ha] at hj
      exact Nat.eq_zero_of_le_zero hj
    · intro ha
      rcases Finset.mem_singleton.mp ha with rfl
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, rfl⟩, ?_⟩
      simp [yurinskiiDegree]
  have hfact0 : (yurinskiiMultiFactorial (0 : Fin d → ℕ) : ℝ) = 1 := by
    simp [yurinskiiMultiFactorial]
  have hmono0 (q : Fin d → ℝ) : yurinskiiMonomial 0 q = 1 := by
    simp [yurinskiiMonomial]
  let L (v : ℕ) (x q : Fin d → ℝ) : ℝ :=
    ∑ a ∈ yurinskiiMultiIndices d v,
      yurinskiiMonomial a q * D a x / (yurinskiiMultiFactorial a : ℝ)
  let T (x q : Fin d → ℝ) : ℝ := ∑ v ∈ Finset.Icc 1 k, L v x q
  let B (q : Fin d → ℝ) : ℝ := yurinskiiNormTwo q ^ k * Real.rpow (yurinskiiNormP p q) gamma
  let C : ℝ := Real.sqrt (k.factorial : ℝ) * (sigma ^ k * Real.rpow eta gamma)
  have hC : 0 < C := by dsimp [C]; positivity
  have hL0 (x q : Fin d → ℝ) : L 0 x q = f x := by
    simp [L, hindices0, hmono0, hfact0, hD0]
  have hCollapse (v : ℕ) (x q : Fin d → ℝ) :
      (∑ a ∈ (yurinskiiMultiIndices d 0).attach, ∑ u ∈ yurinskiiMultiIndices d v,
        (1 : ℝ) * yurinskiiMonomial u q * D (a.val + u) x /
          ((yurinskiiMultiFactorial a.val : ℝ) * (yurinskiiMultiFactorial u : ℝ))) = L v x q := by
    let F (a : Fin d → ℕ) : ℝ := ∑ u ∈ yurinskiiMultiIndices d v,
      (1 : ℝ) * yurinskiiMonomial u q * D (a + u) x /
        ((yurinskiiMultiFactorial a : ℝ) * (yurinskiiMultiFactorial u : ℝ))
    change (∑ a ∈ (yurinskiiMultiIndices d 0).attach, F a.val) = L v x q
    rw [Finset.sum_attach]
    simp [hindices0, hfact0, L, F]
  have hTaylor (x q : Fin d → ℝ) : |f (x + q) - f x - T x q| ≤ B q / C := by
    obtain ⟨s, _, hs⟩ := shared_taylor_segment_2cf7bdef d hd D hD hCoord 0 k (fun _ => 1)
    have hs' := hs x q
    dsimp only at hs'
    simp only [hCollapse, hL0] at hs'
    change f (x + q) - f x = T x q + (L k (x + (s (x, q)).val • q) q - L k x q) at hs'
    rw [hs', add_sub_cancel_left]
    let t : ℝ := (s (x, q)).val
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := (s (x, q)).property
    have h := hermite_increment_bound_8be4657e d hd A hA p hp eta sigma heta hsigma
      gamma hgammaPos hgammaLe 0 k (fun _ => 1) x q t ht
    dsimp only at h
    let F (a : Fin d → ℕ) : ℝ := ∑ u ∈ yurinskiiMultiIndices d k,
      (1 : ℝ) * yurinskiiMonomial u q /
        ((yurinskiiMultiFactorial a : ℝ) * (yurinskiiMultiFactorial u : ℝ)) *
        (D (a + u) (x + t • q) - D (a + u) x)
    let G (a : Fin d → ℕ) : ℝ := (1 : ℝ) ^ 2 / (yurinskiiMultiFactorial a : ℝ)
    change |∑ a ∈ (yurinskiiMultiIndices d 0).attach, F a.val| ≤
      (if (0 : ℕ) = 0 then 1 else (2 : ℝ) ^ (0 + k)) /
        (sigma ^ (0 + k) * Real.rpow eta gamma) *
        (B q / Real.sqrt (k.factorial : ℝ)) *
        Real.sqrt (∑ a ∈ (yurinskiiMultiIndices d 0).attach, G a.val) at h
    rw [Finset.sum_attach, Finset.sum_attach] at h
    simp [hindices0, F, G, hfact0] at h
    have hF : (∑ u ∈ yurinskiiMultiIndices d k, yurinskiiMonomial u q /
        (yurinskiiMultiFactorial u : ℝ) * (D u (x + t • q) - D u x)) =
          L k (x + t • q) q - L k x q := by
      simp only [L, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro u _
      ring
    rw [hF] at h
    calc
      _ ≤ _ := h
      _ = B q / C := by dsimp [C]; ring
  clear hSmooth hZero hLine hEq hBound hCollapse hL0
  have hDm (a : Fin d → ℕ) : Measurable (D a) := (hD a).continuous.measurable
  have hf (Z : Ω → Fin d → ℝ) (hZ : Measurable Z) : Integrable (f ∘ Z) μ := by
    rw [← hD0]
    exact Integrable.of_bound ((hDm 0).comp hZ).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hDb 0 (Z ω))
  have hW (r : Fin n) (π : Equiv.Perm (Fin n)) : Measurable (W r π) :=
    (Finset.measurable_sum _ fun s _ => hXmeas (π s)).add
      (Finset.measurable_sum _ fun s _ => hYmeas (π s))
  have hMon (a : Fin d → ℕ) : Measurable (yurinskiiMonomial a) := by
    exact Finset.measurable_prod _ fun j _ => (measurable_pi_apply j).pow_const (a j)
  let J (a : Fin d → ℕ) (Z Q : Ω → Fin d → ℝ) (ω : Ω) : ℝ :=
    yurinskiiMonomial a (Q ω) * D a (Z ω) / (yurinskiiMultiFactorial a : ℝ)
  have hJ (Z Q : Ω → Fin d → ℝ) (hZ : Measurable Z) (a : Fin d → ℕ)
      (ha : Integrable (yurinskiiMonomial a ∘ Q) μ) : Integrable (J a Z Q) μ := by
    have h := ha.bdd_mul ((hDm a).comp hZ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hDb a (Z ω))
    simpa only [J, Function.comp_apply, mul_comm] using h.div_const (yurinskiiMultiFactorial a : ℝ)
  let R (Z Q : Ω → Fin d → ℝ) (ω : Ω) : ℝ := f (Z ω + Q ω) - f (Z ω) - T (Z ω) (Q ω)
  have hR (Z Q : Ω → Fin d → ℝ) (hZ : Measurable Z) (hQ : Measurable Q)
      (hm : ∀ a, yurinskiiDegree a ≤ k → Integrable (yurinskiiMonomial a ∘ Q) μ) :
      Integrable (R Z Q) μ := by
    refine ((hf _ (hZ.add hQ)).sub (hf Z hZ)).sub ?_
    exact integrable_finset_sum _ fun v hv => integrable_finset_sum _ fun a ha =>
      hJ Z Q hZ a (hm a ((hdeg ha).trans_le (Finset.mem_Icc.mp hv).2))
  have hRbound (Z Q : Ω → Fin d → ℝ) (hRint : Integrable (R Z Q) μ)
      (hb : Integrable (B ∘ Q) μ) :
      |∫ ω, R Z Q ω ∂μ| ≤ (∫ ω, B (Q ω) ∂μ) / C := by
    rw [← integral_div]
    exact abs_integral_le_integral_abs.trans
      (integral_mono hRint.abs (hb.div_const C) (fun ω => hTaylor (Z ω) (Q ω)))
  have hIndW (r : Fin n) (π : Equiv.Perm (Fin n)) :
      (fun ω => (X (π r) ω, Y (π r) ω)) ⟂ᵢ[μ] W r π := by
    let S : Finset (Fin n) := {π r}
    let U : Finset (Fin n) := Finset.univ.erase (π r)
    have hSU : Disjoint S U := by
      rw [Finset.disjoint_left]
      intro s hs hu
      exact (Finset.mem_erase.mp hu).1 (Finset.mem_singleton.mp hs)
    let e (s : Fin n) (hs : s ≠ r) : U :=
      ⟨π s, Finset.mem_erase.mpr ⟨fun h => hs (π.injective h), Finset.mem_univ _⟩⟩
    let w (z : U → (Fin d → ℝ) × (Fin d → ℝ)) : Fin d → ℝ :=
      (∑ s ∈ (Finset.Iio r).attach, (z (e s.val (ne_of_lt (Finset.mem_Iio.mp s.property)))).1) +
      (∑ s ∈ (Finset.Ioi r).attach, (z (e s.val (ne_of_gt (Finset.mem_Ioi.mp s.property)))).2)
    have hw : Measurable w :=
      (Finset.measurable_sum _ fun s _ => measurable_fst.comp (measurable_pi_apply _)).add
        (Finset.measurable_sum _ fun s _ => measurable_snd.comp (measurable_pi_apply _))
    have hi := (hIndep.indepFun_finset S U hSU (fun i => (hXmeas i).prodMk (hYmeas i))).comp
      (measurable_pi_apply (⟨π r, Finset.mem_singleton.mpr rfl⟩ : S)) hw
    have heq : (fun ω => w (fun i => (X (i : Fin n) ω, Y (i : Fin n) ω))) = W r π := by
      funext ω
      change (∑ s ∈ (Finset.Iio r).attach, X (π s.val) ω) +
        (∑ s ∈ (Finset.Ioi r).attach, Y (π s.val) ω) = _
      rw [Finset.sum_attach (Finset.Iio r) (fun s => X (π s) ω),
        Finset.sum_attach (Finset.Ioi r) (fun s => Y (π s) ω)]
    rw [← heq]
    exact hi
  let U (r : Fin n) (π : Equiv.Perm (Fin n)) : ℝ :=
    ∫ ω, f (W r π ω + X (π r) ω) - f (W r π ω + Y (π r) ω) ∂μ
  let V (r : Fin n) (π : Equiv.Perm (Fin n)) : ℝ :=
    ∑ v ∈ Finset.Icc 1 k, ∑ a ∈ yurinskiiMultiIndices d v,
      (yurinskiiDeltaMoment μ X Y a (π r) / (yurinskiiMultiFactorial a : ℝ)) *
        (∫ ω, D a (W r π ω) ∂μ)
  let b (i : Fin n) : ℝ :=
    (∫ ω, B (X i ω) ∂μ) / C + (∫ ω, B (Y i ω) ∂μ) / C
  have hSlot (r : Fin n) (π : Equiv.Perm (Fin n)) : |U r π - V r π| ≤ b (π r) := by
    let Z := W r π
    let Qx := X (π r)
    let Qy := Y (π r)
    have hZ : Measurable Z := hW r π
    have hx : Measurable Qx := hXmeas _
    have hy : Measurable Qy := hYmeas _
    have hmx (a : Fin d → ℕ) (ha : yurinskiiDegree a ≤ k) :
        Integrable (yurinskiiMonomial a ∘ Qx) μ := (hMonomial _ _ ha).1
    have hmy (a : Fin d → ℕ) (ha : yurinskiiDegree a ≤ k) :
        Integrable (yurinskiiMonomial a ∘ Qy) μ := (hMonomial _ _ ha).2
    have hjx {v : ℕ} (hv : v ∈ Finset.Icc 1 k) (a : Fin d → ℕ) (ha : a ∈ yurinskiiMultiIndices d v) :=
      hJ Z Qx hZ a (hmx a ((hdeg ha).trans_le (Finset.mem_Icc.mp hv).2))
    have hjy {v : ℕ} (hv : v ∈ Finset.Icc 1 k) (a : Fin d → ℕ) (ha : a ∈ yurinskiiMultiIndices d v) :=
      hJ Z Qy hZ a (hmy a ((hdeg ha).trans_le (Finset.mem_Icc.mp hv).2))
    have hTx : Integrable (fun ω => T (Z ω) (Qx ω)) μ :=
      integrable_finset_sum _ fun _ hv => integrable_finset_sum _ (hjx hv)
    have hTy : Integrable (fun ω => T (Z ω) (Qy ω)) μ :=
      integrable_finset_sum _ fun _ hv => integrable_finset_sum _ (hjy hv)
    have hxR := hR Z Qx hZ hx hmx
    have hyR := hR Z Qy hZ hy hmy
    have hIntJ (a : Fin d → ℕ) (Q : Ω → Fin d → ℝ) (hQ : Measurable Q)
        (hI : (yurinskiiMonomial a ∘ Q) ⟂ᵢ[μ] (D a ∘ Z)) :
        (∫ ω, J a Z Q ω ∂μ) = (yurinskiiMoment μ Q a / (yurinskiiMultiFactorial a : ℝ)) *
          (∫ ω, D a (Z ω) ∂μ) := by
      unfold J
      rw [integral_div]
      have h := hI.integral_mul_eq_mul_integral ((hMon a).comp hQ).aestronglyMeasurable
        ((hDm a).comp hZ).aestronglyMeasurable
      change (∫ ω, yurinskiiMonomial a (Q ω) * D a (Z ω) ∂μ) = _ at h
      rw [h]
      change (yurinskiiMoment μ Q a * (∫ ω, D a (Z ω) ∂μ)) / _ = _
      ring
    have hV : (∫ ω, T (Z ω) (Qx ω) ∂μ) - (∫ ω, T (Z ω) (Qy ω) ∂μ) = V r π := by
      unfold T
      rw [integral_finset_sum _ (fun _ hv => integrable_finset_sum _ (hjx hv)),
        integral_finset_sum _ (fun _ hv => integrable_finset_sum _ (hjy hv)), ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      change (∫ ω, ∑ a ∈ yurinskiiMultiIndices d v, J a Z Qx ω ∂μ) -
        (∫ ω, ∑ a ∈ yurinskiiMultiIndices d v, J a Z Qy ω ∂μ) = _
      rw [integral_finset_sum _ (hjx hv), integral_finset_sum _ (hjy hv), ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      have hix := (hIndW r π).comp ((hMon a).comp measurable_fst) (hDm a)
      have hiy := (hIndW r π).comp ((hMon a).comp measurable_snd) (hDm a)
      rw [hIntJ a Qx hx hix, hIntJ a Qy hy hiy]
      dsimp only [yurinskiiDeltaMoment]
      ring
    have hUV : U r π - V r π = (∫ ω, R Z Qx ω ∂μ) - (∫ ω, R Z Qy ω ∂μ) := by
      rw [← hV, ← integral_sub hxR hyR, ← integral_sub hTx hTy]
      change (∫ ω, f (Z ω + Qx ω) - f (Z ω + Qy ω) ∂μ) - _ = _
      have hxy : Integrable (fun ω => f (Z ω + Qx ω) - f (Z ω + Qy ω)) μ :=
        (hf _ (hZ.add hx)).sub (hf _ (hZ.add hy))
      have htxy : Integrable (fun ω => T (Z ω) (Qx ω) - T (Z ω) (Qy ω)) μ := hTx.sub hTy
      calc
        _ = ∫ ω, (f (Z ω + Qx ω) - f (Z ω + Qy ω)) -
            (T (Z ω) (Qx ω) - T (Z ω) (Qy ω)) ∂μ := (integral_sub hxy htxy).symm
        _ = _ := by
          congr 1
          funext ω
          dsimp only [R]
          ring
    rw [hUV]
    exact (abs_sub _ _).trans (add_le_add (hRbound Z Qx hxR (hMixed _).1)
      (hRbound Z Qy hyR (hMixed _).2))
  let F (t : ℕ) (π : Equiv.Perm (Fin n)) (ω : Ω) : ℝ :=
    f ((∑ s ∈ Finset.univ.filter (fun s : Fin n => s.val < t), X (π s) ω) +
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => t ≤ s.val), Y (π s) ω))
  have hFt (r : Fin n) (π : Equiv.Perm (Fin n)) (ω : Ω) :
      F (r.val + 1) π ω - F r.val π ω =
        f (W r π ω + X (π r) ω) - f (W r π ω + Y (π r) ω) := by
    have h1 : Finset.univ.filter (fun s : Fin n => s.val < r.val + 1) = insert r (Finset.Iio r) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_Iio]
      constructor
      · intro h
        by_cases he : s.val = r.val
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (show s.val < r.val by omega)
      · rintro (rfl | h)
        · omega
        · exact Nat.lt_succ_of_lt h
    have h2 : Finset.univ.filter (fun s : Fin n => r.val + 1 ≤ s.val) = Finset.Ioi r := by
      ext s
      simp [Finset.mem_Ioi]
    have h3 : Finset.univ.filter (fun s : Fin n => s.val < r.val) = Finset.Iio r := by
      ext s
      simp [Finset.mem_Iio]
    have h4 : Finset.univ.filter (fun s : Fin n => r.val ≤ s.val) = insert r (Finset.Ioi r) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_Ioi]
      constructor
      · intro h
        by_cases he : s.val = r.val
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (show r.val < s.val by omega)
      · rintro (rfl | h)
        · exact le_rfl
        · exact Nat.le_of_lt h
    simp only [F, W, h1, h2, h3, h4, Finset.sum_insert (by simp : r ∉ Finset.Iio r),
      Finset.sum_insert (by simp : r ∉ Finset.Ioi r)]
    ac_rfl
  let E : ℝ := ∫ ω, f (∑ i : Fin n, X i ω) - f (∑ i : Fin n, Y i ω) ∂μ
  have hTel (π : Equiv.Perm (Fin n)) : (∑ r : Fin n, U r π) = E := by
    have hi (r : Fin n) (_ : r ∈ Finset.univ) : Integrable
        (fun ω => f (W r π ω + X (π r) ω) - f (W r π ω + Y (π r) ω)) μ :=
      (hf _ ((hW r π).add (hXmeas (π r)))).sub (hf _ ((hW r π).add (hYmeas (π r))))
    unfold U E
    rw [← integral_finset_sum Finset.univ hi]
    congr 1
    funext ω
    simp_rw [← hFt]
    rw [Fin.sum_univ_eq_sum_range (fun t => F (t + 1) π ω - F t π ω),
      Finset.sum_range_sub (fun t => F t π ω) n]
    have hlt (s : Fin n) : s.val < n := s.isLt
    have hge (s : Fin n) : ¬ n ≤ s.val := by have := s.isLt; omega
    simp [F, hlt, hge, Equiv.sum_comp π (fun j => X j ω), Equiv.sum_comp π (fun j => Y j ω)]
  have hP (r i : Fin n) (π : Equiv.Perm (Fin n)) : π ∈ P r i ↔ π r = i := by simp [P]
  have hCard (r i j : Fin n) : (P r i).card = (P r j).card := by
    let e := Equiv.swap i j
    refine Finset.card_bij (fun π _ => π.trans e) ?_ ?_ ?_
    · intro π hπ
      exact (hP r j _).2 (by rw [Equiv.trans_apply, (hP r i _).1 hπ]; exact Equiv.swap_apply_left i j)
    · intro π _ τ _ h
      ext s
      have heq : (π.trans e) s = (τ.trans e) s := congrArg (fun σ : Equiv.Perm (Fin n) => σ s) h
      exact congrArg Fin.val (e.injective heq)
    · intro τ hτ
      refine ⟨τ.trans e.symm, (hP r i _).2 ?_, ?_⟩
      · rw [Equiv.trans_apply, (hP r j _).1 hτ]
        apply e.injective
        rw [e.apply_symm_apply]
        exact (Equiv.swap_apply_left i j).symm
      · ext s
        exact congrArg Fin.val (e.apply_symm_apply (τ s))
  have hFib (r : Fin n) (g : Equiv.Perm (Fin n) → ℝ) :
      (∑ i : Fin n, ∑ π ∈ P r i, g π) = ∑ π : Equiv.Perm (Fin n), g π :=
    Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) => π r)
      (fun _ _ => Finset.mem_univ _) g
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hN : 0 < N := by
    dsimp [N]
    have h : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    exact_mod_cast h
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hWeight (r i : Fin n) : (n : ℝ) * ((P r i).card : ℝ) = N := by
    have h := hFib r (fun _ => 1)
    simpa [Finset.sum_const, hCard r _ i, Fintype.card_fin, N, nsmul_eq_mul] using h
  let S (r i : Fin n) : ℝ := ∑ v ∈ Finset.Icc 1 k, ∑ a ∈ yurinskiiMultiIndices d v,
    (yurinskiiDeltaMoment μ X Y a i / (yurinskiiMultiFactorial a : ℝ)) * M r i (D a)
  have hInv (r i : Fin n) : (1 / (n : ℝ)) / ((P r i).card : ℝ) = 1 / N := by
    rw [div_div, hWeight r i]
  have hSV (r i : Fin n) : (1 / (n : ℝ)) * S r i = (∑ π ∈ P r i, V r π) / N := by
    let g (v : ℕ) (a : Fin d → ℕ) (π : Equiv.Perm (Fin n)) : ℝ :=
      (yurinskiiDeltaMoment μ X Y a i / (yurinskiiMultiFactorial a : ℝ)) * (∫ ω, D a (W r π ω) ∂μ)
    have hV' (π : Equiv.Perm (Fin n)) (hπ : π ∈ P r i) :
        V r π = ∑ v ∈ Finset.Icc 1 k, ∑ a ∈ yurinskiiMultiIndices d v, g v a π := by
      have he := (hP r i π).1 hπ
      simp only [V, g, he]
    have hs : (∑ π ∈ P r i, V r π) =
        ∑ v ∈ Finset.Icc 1 k, ∑ a ∈ yurinskiiMultiIndices d v, ∑ π ∈ P r i, g v a π := by
      calc
        _ = ∑ π ∈ P r i, ∑ v ∈ Finset.Icc 1 k, ∑ a ∈ yurinskiiMultiIndices d v, g v a π :=
          Finset.sum_congr rfl hV'
        _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun v _ => Finset.sum_comm)
    rw [hs]
    simp only [S, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro a _
    simp only [g, ← Finset.sum_div, ← Finset.mul_sum, M]
    calc
      _ = ((1 / (n : ℝ)) / ((P r i).card : ℝ)) *
          ((yurinskiiDeltaMoment μ X Y a i / (yurinskiiMultiFactorial a : ℝ)) *
            (∑ π ∈ P r i, ∫ ω, D a (W r π ω) ∂μ)) := by ring
      _ = _ := by rw [hInv]; ring
  have hVavg : (1 / (n : ℝ)) * (∑ r : Fin n, ∑ i : Fin n, S r i) =
      (∑ π : Equiv.Perm (Fin n), ∑ r : Fin n, V r π) / N := by
    simp only [Finset.mul_sum, hSV, ← Finset.sum_div, hFib]
    rw [Finset.sum_comm]
  have hUavg : E = (∑ π : Equiv.Perm (Fin n), ∑ r : Fin n, U r π) / N := by
    simp only [hTel, Finset.sum_const, nsmul_eq_mul]
    change E = (N * E) / N
    field_simp
  have hbSum : (∑ i : Fin n, b i) =
      (n : ℝ) * yurinskiiBetaBar μ X Y p k gamma / (sigma ^ k * Real.rpow eta gamma) := by
    have hb (i : Fin n) : b i = yurinskiiBeta μ X Y p k gamma i / (sigma ^ k * Real.rpow eta gamma) := by
      unfold b yurinskiiBeta
      rw [integral_add (hMixed i).1 (hMixed i).2]
      dsimp only [B, C]
      ring
    simp only [hb, ← Finset.sum_div, yurinskiiBetaBar]
    field_simp
  change |E - (1 / (n : ℝ)) * (∑ r : Fin n, ∑ i : Fin n, S r i)| ≤ _
  rw [hVavg, hUavg, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hN, ← hbSum]
  have hSum (π : Equiv.Perm (Fin n)) : |∑ r : Fin n, (U r π - V r π)| ≤ ∑ i : Fin n, b i := by
    calc
      _ ≤ ∑ r : Fin n, |U r π - V r π| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin n, b (π r) := Finset.sum_le_sum (fun r _ => hSlot r π)
      _ = _ := Equiv.sum_comp π b
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ (∑ π : Equiv.Perm (Fin n), |∑ r : Fin n, (U r π - V r π)|) / N :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN.le
    _ ≤ (∑ _π : Equiv.Perm (Fin n), ∑ i : Fin n, b i) / N :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun π _ => hSum π)) hN.le
    _ = (∑ i : Fin n, b i) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      change (N * (∑ i : Fin n, b i)) / N = (∑ i : Fin n, b i)
      field_simp
  /- @proof-region region.target-node.session.81338c7a20169c4e end -/

end Statlib.Imported

