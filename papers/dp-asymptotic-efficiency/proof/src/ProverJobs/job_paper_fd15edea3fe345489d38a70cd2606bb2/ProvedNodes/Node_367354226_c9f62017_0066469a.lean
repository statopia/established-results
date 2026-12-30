import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ProvedNodes.Node_1859332745_b39eaf41_e1a88441
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ProvedNodes.Node_214896958_279bc79e_dce117d6

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

set_option autoImplicit false in
theorem score_partition_approximation_c9f62017 : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p : ℕ}
    (P0 : Measure X) [IsProbabilityMeasure P0]
    (s : X → Vec p) (hs : Measurable s) (hsL2 : MemLp s 2 P0)
    (hFisher : (fisher P0 s).PosDef),
    let partitionScore (part : PositivePartition P0) (x : X) : Vec p :=
      (cellProb part (part.label x))⁻¹ •
        (∫ y in part.label ⁻¹' {part.label x}, s y ∂P0)
    let partitionInfo (part : PositivePartition P0) : Matrix (Fin p) (Fin p) ℝ :=
      let B : Matrix (Fin part.size) (Fin p) ℝ :=
        fun i j => ∫ y in part.label ⁻¹' {i}, s y j ∂P0
      B.transpose * (Matrix.diagonal (cellProb part))⁻¹ * B
    ∃ parts : ℕ → PositivePartition P0,
      Tendsto (fun n : ℕ => eLpNorm (fun x : X => partitionScore (parts n) x - s x) 2 P0)
        atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n : ℕ => partitionInfo (parts n)) atTop (𝓝 (fisher P0 s)) ∧
      (∀ᶠ n : ℕ in atTop, (partitionInfo (parts n)).PosDef) := by
  /- @proof-region region.target-node.session.d4d79e2865fa3d9c begin -/
  intro X ambient _ p P0 _ s hs hsL2 hFisher
  classical
  dsimp only
  let A := MeasurableSpace.natGeneratingSequence X
  let G : ℕ → MeasurableSpace X := fun n =>
    MeasurableSpace.generateFrom {t | ∃ k < n, A k = t}
  have hA : MeasurableSpace.generateFrom (Set.range A) = ambient :=
    MeasurableSpace.generateFrom_natGeneratingSequence X
  have hG : ∀ n, G n ≤ ambient := by
    intro n
    apply MeasurableSpace.generateFrom_le
    rintro t ⟨k, hk, rfl⟩
    rw [← hA]
    exact MeasurableSpace.measurableSet_generateFrom ⟨k, rfl⟩
  have hmono : Monotone G := by
    intro n m hnm
    apply MeasurableSpace.generateFrom_le
    rintro t ⟨k, hk, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨k, lt_of_lt_of_le hk hnm, rfl⟩
  have hsup : (⨆ n, G n) = ambient := by
    apply le_antisymm (iSup_le hG)
    rw [← hA]
    apply MeasurableSpace.generateFrom_le
    rintro t ⟨k, rfl⟩
    exact (le_iSup G (k + 1)) _
      (MeasurableSpace.measurableSet_generateFrom ⟨k, Nat.lt_succ_self k, rfl⟩)
  have hlim := (statopia_math_node_214896958_279bc79e P0 G hG hmono).2 p s hs hsL2
  let L (n : ℕ) (x : X) : Fin n → Bool := fun k => (A k).boolIndicator x
  have hpull (n : ℕ) : MeasurableSpace.comap (L n) ⊤ = G n := by
    apply le_antisymm
    · intro t ht
      obtain ⟨u, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp ht
      have hfiber (v : Fin n → Bool) : @MeasurableSet X (G n) ((L n) ⁻¹' {v}) := by
        have heq : (L n) ⁻¹' {v} = ⋂ k : Fin n, (if v k = true then A k else (A k)ᶜ) := by
          ext x
          change L n x = v ↔ x ∈ ⋂ k : Fin n, (if v k = true then A k else (A k)ᶜ)
          rw [Set.mem_iInter, funext_iff]
          apply forall_congr'
          intro k
          change (A k).boolIndicator x = v k ↔ x ∈ if v k = true then A k else (A k)ᶜ
          cases hv : v k
          · simpa using (Set.notMem_iff_boolIndicator (A k) x).symm
          · simpa using (Set.mem_iff_boolIndicator (A k) x).symm
        rw [heq]
        apply MeasurableSet.iInter
        intro k
        have hk : @MeasurableSet X (G n) (A k) :=
          MeasurableSpace.measurableSet_generateFrom ⟨k, k.isLt, rfl⟩
        split_ifs
        · exact hk
        · exact hk.compl
      have hu : (L n) ⁻¹' u = ⋃ v : u, (L n) ⁻¹' {(v : Fin n → Bool)} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
        exact ⟨fun hx => ⟨⟨L n x, hx⟩, rfl⟩, fun ⟨v, hv⟩ => hv ▸ v.property⟩
      rw [hu]
      exact MeasurableSet.iUnion fun v => hfiber v
    · apply MeasurableSpace.generateFrom_le
      rintro t ⟨k, hk, rfl⟩
      apply MeasurableSpace.measurableSet_comap.mpr
      refine ⟨{v | v ⟨k, hk⟩ = true}, MeasurableSpace.measurableSet_top, ?_⟩
      ext x
      exact (Set.mem_iff_boolIndicator (A k) x).symm
  have hL (n : ℕ) : @Measurable X (Fin n → Bool) ambient ⊤ (L n) := by
    intro t ht
    apply hG n
    rw [← hpull n]
    exact MeasurableSpace.measurableSet_comap.mpr ⟨t, ht, rfl⟩
  let q (part : PositivePartition P0) (x : X) : Vec p :=
    (cellProb part (part.label x))⁻¹ • ∫ y in part.label ⁻¹' {part.label x}, s y ∂P0
  let F (n : ℕ) : Lp (Vec p) 2 P0 := (condExpL2 (Vec p) ℝ (hG n) (hsL2.toLp s)).val
  have hpart (n : ℕ) : ∃ part : PositivePartition P0, q part =ᵐ[P0] F n := by
    obtain ⟨part, hp⟩ := positive_partition_of_finite_label_condexp_b39eaf41 P0 (L n) (hL n) s hs hsL2
    refine ⟨part, hp.trans ?_⟩
    have he : (condExpL2 (Vec p) ℝ (hL n).comap_le (hsL2.toLp s)).val = F n := by
      unfold F
      generalize (hL n).comap_le = h
      revert h
      rw [hpull n]
      intro h
      rfl
    rw [he]
  choose parts hparts using hpart
  have hself : (condExpL2 (Vec p) ℝ (μ := P0) (iSup_le hG) (hsL2.toLp s)).val = hsL2.toLp s := by
    generalize iSup_le hG = h
    revert h
    rw [hsup]
    intro h
    apply Lp.ext
    have hc := hsL2.condExpL2_ae_eq_condExp (𝕜 := ℝ) h
    rw [condExp_of_stronglyMeasurable h hs.stronglyMeasurable (hsL2.integrable (by norm_num))] at hc
    exact hc.trans hsL2.coeFn_toLp.symm
  rw [hself] at hlim
  have hlim' : Tendsto F atTop (𝓝 (hsL2.toLp s)) := hlim
  let D (i : Fin p) : Vec p →L[ℝ] ℝ := EuclideanSpace.proj i
  let C (i : Fin p) : Lp (Vec p) 2 P0 →L[ℝ] Lp ℝ 2 P0 := (D i).compLpL 2 P0
  have hC (i : Fin p) (z : Lp (Vec p) 2 P0) :
      (C i z : X → ℝ) =ᵐ[P0] fun x => z x i := by
    change ((D i).compLp z : X → ℝ) =ᵐ[P0] fun x => D i (z x)
    exact (D i).coeFn_compLp z
  have hgram (z : Lp (Vec p) 2 P0) (f : X → Vec p)
      (hz : (z : X → Vec p) =ᵐ[P0] f) (i j : Fin p) :
      inner ℝ (C i z) (C j z) = fisher P0 f i j := by
    rw [L2.inner_def]
    change (∫ x, inner ℝ (C i z x) (C j z x) ∂P0) = ∫ x, f x i * f x j ∂P0
    have he : (fun x : X => inner ℝ (C i z x) (C j z x)) =ᵐ[P0]
        (fun x => f x i * f x j) := by
      filter_upwards [hC i z, hC j z, hz] with x hi hj hx
      change C i z x = z x i at hi
      change C j z x = z x j at hj
      change z x = f x at hx
      change inner ℝ (C i z x) (C j z x) = f x i * f x j
      rw [hi, hj, hx, RCLike.inner_apply]
      change f x j * f x i = f x i * f x j
      exact mul_comm _ _
    exact integral_congr_ae he
  have hentries (i j : Fin p) : Tendsto (fun n => fisher P0 (q (parts n)) i j)
      atTop (𝓝 (fisher P0 s i j)) := by
    have hcoord (k : Fin p) : Tendsto (fun n => C k (F n)) atTop
        (𝓝 (C k (hsL2.toLp s))) :=
      ((C k).continuous.tendsto (hsL2.toLp s)).comp hlim'
    have hij : Tendsto (fun n => inner ℝ (C i (F n)) (C j (F n))) atTop
        (𝓝 (inner ℝ (C i (hsL2.toLp s)) (C j (hsL2.toLp s)))) :=
      (hcoord i).inner (hcoord j)
    have hn (n : ℕ) : inner ℝ (C i (F n)) (C j (F n)) = fisher P0 (q (parts n)) i j :=
      hgram (F n) (q (parts n)) (hparts n).symm i j
    have h0 := hgram (hsL2.toLp s) s hsL2.coeFn_toLp i j
    simpa only [hn, h0] using hij
  let B (part : PositivePartition P0) : Matrix (Fin part.size) (Fin p) ℝ :=
    fun a i => ∫ y in part.label ⁻¹' {a}, s y i ∂P0
  let M (part : PositivePartition P0) : Matrix (Fin p) (Fin p) ℝ :=
    (B part).transpose * (Matrix.diagonal (cellProb part))⁻¹ * B part
  have hdiag (part : PositivePartition P0) : (Matrix.diagonal (cellProb part))⁻¹ =
      Matrix.diagonal (fun a => (cellProb part a)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (ne_of_gt (part.positive a))
  have hmat (part : PositivePartition P0) (i j : Fin p) : M part i j =
      ∑ a, B part a i * (cellProb part a)⁻¹ * B part a j := by
    unfold M
    rw [hdiag, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hfisher (n : ℕ) : fisher P0 (q (parts n)) = M (parts n) := by
    let part := parts n
    let K (a : Fin part.size) : Set X := part.label ⁻¹' {a}
    have hmeas (a : Fin part.size) : MeasurableSet (K a) :=
      part.measurable_label (measurableSet_singleton a)
    have hcover : (⋃ a, K a) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨part.label x, rfl⟩
    have hdisj : Pairwise (Function.onFun Disjoint K) := by
      intro a b hab
      apply Set.disjoint_left.mpr
      intro x hxa hxb
      change part.label x = a at hxa
      change part.label x = b at hxb
      exact hab (hxa.symm.trans hxb)
    ext i j
    change (∫ x, q part x i * q part x j ∂P0) = M part i j
    let f (x : X) := q part x i * q part x j
    have hf : Integrable f P0 := by
      refine (L2.integrable_inner (𝕜 := ℝ) (C i (F n)) (C j (F n))).congr ?_
      filter_upwards [hC i (F n), hC j (F n), hparts n] with x hi hj hx
      change C i (F n) x = F n x i at hi
      change C j (F n) x = F n x j at hj
      change q part x = F n x at hx
      change inner ℝ (C i (F n) x) (C j (F n) x) = f x
      rw [hi, hj, ← hx, RCLike.inner_apply]
      exact mul_comm _ _
    have hsum : (∫ x in ⋃ a, K a, f x ∂P0) = ∑ a, ∫ x in K a, f x ∂P0 := by
      rw [integral_iUnion hmeas hdisj hf.integrableOn, tsum_fintype]
    rw [hcover, Measure.restrict_univ] at hsum
    change (∫ x, f x ∂P0) = M part i j
    rw [hsum, hmat]
    apply Finset.sum_congr rfl
    intro a _
    have hcoord (k : Fin p) : D k (∫ y in K a, s y ∂P0) = B part a k := by
      symm
      exact (D k).integral_comp_comm (hsL2.integrable (by norm_num)).integrableOn
    have hval (x : X) (hx : x ∈ K a) (k : Fin p) :
        q part x k = (cellProb part a)⁻¹ * B part a k := by
      change part.label x = a at hx
      have he : q part x = (cellProb part a)⁻¹ • ∫ y in K a, s y ∂P0 := by
        unfold q
        rw [hx]
      rw [he]
      change (cellProb part a)⁻¹ * D k (∫ y in K a, s y ∂P0) = _
      rw [hcoord]
    calc
      (∫ x in K a, f x ∂P0) = ∫ _ in K a,
          ((cellProb part a)⁻¹ * B part a i) * ((cellProb part a)⁻¹ * B part a j) ∂P0 := by
        apply setIntegral_congr_fun (hmeas a)
        intro x hx
        change q part x i * q part x j = _
        rw [hval x hx i, hval x hx j]
      _ = _ := by
        rw [setIntegral_const]
        change cellProb part a * (((cellProb part a)⁻¹ * B part a i) *
          ((cellProb part a)⁻¹ * B part a j)) = _
        have ha : cellProb part a ≠ 0 := ne_of_gt (part.positive a)
        field_simp [ha]
        <;> ring
  have hM : Tendsto (fun n => M (parts n)) atTop (𝓝 (fisher P0 s)) := by
    change Tendsto (fun (n : ℕ) (i j : Fin p) => M (parts n) i j) atTop
      (𝓝 (fun (i j : Fin p) => fisher P0 s i j))
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simpa only [hfisher] using hentries i j
  refine ⟨parts, ?_, hM, ?_⟩
  · have hdist := tendsto_iff_edist_tendsto_0.mp hlim'
    have heq (n : ℕ) : edist (F n) (hsL2.toLp s) =
        eLpNorm (fun x => q (parts n) x - s x) 2 P0 := by
      rw [Lp.edist_def]
      apply eLpNorm_congr_ae
      filter_upwards [hparts n, hsL2.coeFn_toLp] with x hx hy
      change F n x - hsL2.toLp s x = q (parts n) x - s x
      rw [← hx, hy]
    simpa only [heq] using hdist
  · change ∀ᶠ n in atTop, (M (parts n)).PosDef
    have hpsd (part : PositivePartition P0) : (M part).PosSemidef := by
      have hpd : (Matrix.diagonal (fun a => (cellProb part a)⁻¹)).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr (fun a => inv_nonneg.mpr (part.positive a).le)
      unfold M
      rw [hdiag, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hpd.conjTranspose_mul_mul_same (B part)
    have hc : Continuous (Matrix.det : Matrix (Fin p) (Fin p) ℝ → ℝ) := by
      change Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => A.det)
      simp only [Matrix.det_apply]
      fun_prop
    have hdet := (hc.tendsto (fisher P0 s)).comp hM
    have hne : (fisher P0 s).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hFisher.isUnit)
    filter_upwards [hdet.eventually_ne hne] with n hn
    exact (hpsd (parts n)).posDef_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  /- @proof-region region.target-node.session.d4d79e2865fa3d9c end -/

end Statlib.Imported

