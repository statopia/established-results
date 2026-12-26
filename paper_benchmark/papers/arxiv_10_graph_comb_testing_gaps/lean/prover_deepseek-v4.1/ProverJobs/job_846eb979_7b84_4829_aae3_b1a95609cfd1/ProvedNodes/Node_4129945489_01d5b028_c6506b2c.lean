import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_791034694_146f2b35_f0d14e85

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem exists_orthogonal_polynomial_projection_01d5b028 : ∀ (m k : ℕ) (hkm : k ≤ m) (μ : ℝ) (D : ℕ),
    ∃ g : (Edge m → ℝ) → ℝ, IsOrthogonalPolynomialProjection m k μ D g := by
  /- @proof-region region.target-node.session.a284bc3a07465933 begin -/
  intro m k hkm μ D
  classical
  let Q : Measure (Edge m → ℝ) := nullMeasure m
  haveI hQfinite : IsFiniteMeasure Q := by
    dsimp [Q, nullMeasure]
    infer_instance
  let L : (Edge m → ℝ) → ℝ := likelihoodRatio m k μ
  have hL : MemLp L (2 : ENNReal) Q := by
    simpa [Q, L] using (clique_likelihood_kernel_146f2b35 m k hkm μ).2.2.2.2.2.1
  have hcoord_memLp :
      ∀ (e : Edge m) (n : ℕ) (q : ENNReal), q ≠ ⊤ →
        MemLp (fun y : Edge m → ℝ => y e ^ n) q Q := by
    intro e n q hq
    have hpres : MeasurePreserving (Function.eval e : (Edge m → ℝ) → ℝ)
        Q (gaussianReal 0 (1 : NNReal)) := by
      simpa [Q, nullMeasure] using
        (measurePreserving_eval (μ := fun _ : Edge m => gaussianReal (0 : ℝ) (1 : NNReal)) e)
    have hbase : MemLp (fun x : ℝ => x ^ n) q (gaussianReal 0 (1 : NNReal)) :=
      Statlib.StatFoundation.RandomVariable.Gaussian.memLp_pow_id_gaussianReal n q hq
    exact hbase.comp_measurePreserving hpres
  have hmono_memLp : ∀ s : Edge m →₀ ℕ,
      MemLp (fun y : Edge m → ℝ => ∏ e : Edge m, y e ^ s e) (2 : ENNReal) Q := by
    intro s
    by_cases hT : s.sum (fun _ n => n) = 0
    · have hs0 : s = 0 := by
        ext e
        by_cases he : e ∈ s.support
        · have hsum : ∑ i ∈ s.support, s i = 0 := by
            simpa [Finsupp.sum] using hT
          have hall := (Finset.sum_eq_zero_iff).mp hsum
          exact hall e he
        · simpa using he
      have hconst : (fun y : Edge m → ℝ => ∏ e : Edge m, y e ^ s e) =
          fun _ => (1 : ℝ) := by
        funext y
        simp [hs0]
      rw [hconst]
      exact memLp_const (1 : ℝ)
    · let T := s.sum (fun _ n => n)
      have hTpos : 0 < T := Nat.pos_of_ne_zero hT
      have hsupport : s.support.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        apply hT
        simp [Finsupp.sum, hne]
      let B : (Edge m → ℝ) → ℝ := fun y => ∑ e : Edge m, |y e| ^ T
      have habs_memLp : ∀ e : Edge m,
          MemLp (fun y : Edge m → ℝ => |y e| ^ T) (2 : ENNReal) Q := by
        intro e
        have hp : MemLp (fun y : Edge m → ℝ => y e ^ T) (2 : ENNReal) Q :=
          hcoord_memLp e T 2 (by norm_num)
        refine MemLp.mono
          (f := fun y : Edge m → ℝ => |y e| ^ T)
          (g := fun y : Edge m → ℝ => y e ^ T) hp ?_ ?_
        · exact ((continuous_apply e).abs.pow T).aestronglyMeasurable
        · filter_upwards with y
          simp [Real.norm_eq_abs, abs_pow]
      have hB : MemLp B (2 : ENNReal) Q := by
        simpa [B] using
          (memLp_finset_sum (Finset.univ : Finset (Edge m))
            (fun e _ => habs_memLp e))
      have hmono_cont : Continuous
          (fun y : Edge m → ℝ => ∏ e : Edge m, y e ^ s e) := by
        exact continuous_finset_prod Finset.univ
          (fun e _ => (continuous_apply e).pow (s e))
      refine MemLp.mono
        (f := fun y : Edge m → ℝ => ∏ e : Edge m, y e ^ s e)
        (g := B) hB hmono_cont.aestronglyMeasurable ?_
      filter_upwards with y
      have hnonnegB : 0 ≤ B y := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonnegB]
      have hprod_support :
          (∏ e : Edge m, y e ^ s e) = ∏ e ∈ s.support, y e ^ s e := by
        rw [← Finset.prod_subset (f := fun e : Edge m => y e ^ s e)
          (Finset.subset_univ s.support)]
        intro e _ he
        have hzero : s e = 0 := by simpa using he
        simp [hzero]
      have hprod_abs :
          |∏ e ∈ s.support, y e ^ s e| = ∏ e ∈ s.support, |y e| ^ s e := by
        rw [Finset.abs_prod]
        refine Finset.prod_congr rfl ?_
        intro e _
        rw [abs_pow]
      let u : Finset ℝ := s.support.image (fun e => |y e|)
      have hu : u.Nonempty := hsupport.image _
      let M := u.max' hu
      have hMmem : M ∈ u := Finset.max'_mem u hu
      have hleM : ∀ e ∈ s.support, |y e| ≤ M := by
        intro e he
        exact Finset.le_max' u (|y e|) (Finset.mem_image.mpr ⟨e, he, rfl⟩)
      calc
        |∏ e : Edge m, y e ^ s e|
            = |∏ e ∈ s.support, y e ^ s e| := by rw [hprod_support]
        _ = ∏ e ∈ s.support, |y e| ^ s e := hprod_abs
        _ ≤ ∏ e ∈ s.support, M ^ s e := by
          refine Finset.prod_le_prod ?_ ?_
          · intro e _
            positivity
          · intro e he
            exact pow_le_pow_left₀ (abs_nonneg (y e)) (hleM e he) (s e)
        _ = M ^ T := by
          rw [Finset.prod_pow_eq_pow_sum]
          simp [T, Finsupp.sum]
        _ ≤ ∑ e : Edge m, |y e| ^ T := by
          rcases Finset.mem_image.mp hMmem with ⟨e0, he0, hMe0⟩
          rw [← hMe0]
          exact Finset.single_le_sum (s := Finset.univ)
            (f := fun e : Edge m => |y e| ^ T)
            (fun e _ => by positivity) (Finset.mem_univ e0)
  have hpoly_memLp :
      ∀ f : (Edge m → ℝ) → ℝ, IsPolynomialDegreeLE m D f → MemLp f (2 : ENNReal) Q := by
    rintro f ⟨p, _hpdeg, rfl⟩
    have hmono_support : ∀ d : Edge m →₀ ℕ,
        MemLp (fun y : Edge m → ℝ => ∏ i ∈ d.support, y i ^ d i) (2 : ENNReal) Q := by
      intro d
      have hfun_eq :
          (fun y : Edge m → ℝ => ∏ i ∈ d.support, y i ^ d i) =
            fun y : Edge m → ℝ => ∏ i : Edge m, y i ^ d i := by
        funext y
        exact Finset.prod_subset (f := fun i : Edge m => y i ^ d i)
          (Finset.subset_univ d.support) (by
            intro i _ hi
            have hzero : d i = 0 := by simpa using hi
            simp [hzero])
      rw [hfun_eq]
      exact hmono_memLp d
    have hsum : MemLp
        (fun y : Edge m → ℝ => ∑ d ∈ p.support,
          MvPolynomial.coeff d p * (∏ i ∈ d.support, y i ^ d i))
        (2 : ENNReal) Q := by
      refine memLp_finset_sum p.support ?_
      intro d _
      exact (hmono_support d).const_mul (MvPolynomial.coeff d p)
    simpa [MvPolynomial.eval_eq] using hsum
  have hfinI : {s : Edge m →₀ ℕ | Finsupp.degree s ≤ D}.Finite :=
    Finsupp.finite_of_degree_le (σ := Edge m) D
  let ι := {s : Edge m →₀ ℕ // Finsupp.degree s ≤ D}
  haveI : Finite ι := hfinI.to_subtype
  letI : Fintype ι := Fintype.ofFinite ι
  let v : ι → Lp ℝ 2 Q := fun s =>
    (hmono_memLp s.1).toLp
      (fun y : Edge m → ℝ => ∏ e : Edge m, y e ^ s.1 e)
  let φ : (ι → ℝ) →ₗ[ℝ] Lp ℝ 2 Q :=
    { toFun := fun c => ∑ s : ι, c s • v s
      map_add' := by
        intro a b
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        simp [Finset.smul_sum, smul_smul] }
  let K : Submodule ℝ (Lp ℝ 2 Q) := LinearMap.range φ
  haveI : FiniteDimensional ℝ K := by
    dsimp [K]
    infer_instance
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  haveI : K.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let Llp : Lp ℝ 2 Q := hL.toLp L
  let projE : Lp ℝ 2 Q := K.orthogonalProjectionFn Llp
  have hprojE_mem : projE ∈ K :=
    Submodule.orthogonalProjectionFn_mem (K := K) (v := Llp)
  have hprojE_range : projE ∈ LinearMap.range φ := by
    simpa [K] using hprojE_mem
  obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hprojE_range
  let p : MvPolynomial (Edge m) ℝ :=
    ∑ s : ι, MvPolynomial.monomial s.1 (c s)
  have hterm : ∀ s : ι, (MvPolynomial.monomial s.1 (c s)).totalDegree ≤ D := by
    intro s
    by_cases hzero : c s = 0
    · simp [hzero]
    · rw [MvPolynomial.totalDegree_monomial _ hzero]
      simpa [Finsupp.sum, Finsupp.degree_apply] using s.2
  have hpdeg : p.totalDegree ≤ D := by
    dsimp [p]
    refine (MvPolynomial.totalDegree_finset_sum (Finset.univ : Finset ι)
      (fun s : ι => MvPolynomial.monomial s.1 (c s))).trans ?_
    rw [Finset.sup_le_iff]
    exact fun s _ => hterm s
  let g : (Edge m → ℝ) → ℝ := fun y => MvPolynomial.eval y p
  have hgpoly : IsPolynomialDegreeLE m D g := ⟨p, hpdeg, rfl⟩
  have hg_memLp : MemLp g (2 : ENNReal) Q := hpoly_memLp g hgpoly
  have hprodeq : ∀ (d : Edge m →₀ ℕ) (y : Edge m → ℝ),
      d.prod (fun e n => y e ^ n) = ∏ e : Edge m, y e ^ d e := by
    intro d y
    rw [Finsupp.prod]
    exact Finset.prod_subset (f := fun e : Edge m => y e ^ d e)
      (Finset.subset_univ d.support) (by
        intro e _ he
        have hzero : d e = 0 := by simpa using he
        simp [hzero])
  have heval_p : ∀ y : Edge m → ℝ,
      g y = ∑ s : ι, c s * ∏ e : Edge m, y e ^ s.1 e := by
    intro y
    dsimp [g, p]
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [MvPolynomial.eval_monomial, hprodeq s.1 y]
  have htoLp_eq_of_pointwise :
      ∀ {f₁ f₂ : (Edge m → ℝ) → ℝ}
        (hf₁ : MemLp f₁ (2 : ENNReal) Q) (hf₂ : MemLp f₂ (2 : ENNReal) Q),
        f₁ = f₂ → hf₁.toLp f₁ = hf₂.toLp f₂ := by
    intro f₁ f₂ hf₁ hf₂ h
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp hf₁, MemLp.coeFn_toLp hf₂]
    intro y hy₁ hy₂
    rw [hy₁, hy₂, h]
  have htoLp_finset_sum :
      ∀ {β : Type} (S : Finset β) (f : β → (Edge m → ℝ) → ℝ)
        (hf : ∀ i, MemLp (f i) (2 : ENNReal) Q),
        (memLp_finset_sum S (fun i _ => hf i)).toLp
            (fun y : Edge m → ℝ => ∑ i ∈ S, f i y) =
          ∑ i ∈ S, (hf i).toLp (f i) := by
    intro β S f hf
    induction S using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact MemLp.toLp_zero _
    | insert a S ha ih =>
        have hfun : (fun y : Edge m → ℝ => ∑ i ∈ insert a S, f i y) =
            f a + (fun y : Edge m → ℝ => ∑ i ∈ S, f i y) := by
          funext y
          simp [Finset.sum_insert ha]
        have hadd_mem : MemLp
            (f a + (fun y : Edge m → ℝ => ∑ i ∈ S, f i y)) (2 : ENNReal) Q :=
          (hf a).add (memLp_finset_sum S (fun i _ => hf i))
        calc
          (memLp_finset_sum (insert a S) (fun i _ => hf i)).toLp
              (fun y : Edge m → ℝ => ∑ i ∈ insert a S, f i y)
              = hadd_mem.toLp (f a + (fun y : Edge m → ℝ => ∑ i ∈ S, f i y)) :=
            htoLp_eq_of_pointwise _ _ hfun
          _ = (hf a).toLp (f a) +
              (memLp_finset_sum S (fun i _ => hf i)).toLp
                (fun y : Edge m → ℝ => ∑ i ∈ S, f i y) :=
            MemLp.toLp_add (hf a) (memLp_finset_sum S (fun i _ => hf i))
          _ = (hf a).toLp (f a) + ∑ i ∈ S, (hf i).toLp (f i) := by
            rw [ih]
          _ = ∑ i ∈ insert a S, (hf i).toLp (f i) := by
            rw [Finset.sum_insert ha]
  let fg : ι → (Edge m → ℝ) → ℝ :=
    fun s y => c s * ∏ e : Edge m, y e ^ s.1 e
  have hfg : ∀ s : ι, MemLp (fg s) (2 : ENNReal) Q :=
    fun s => (hmono_memLp s.1).const_mul (c s)
  have hg_sum_mem : MemLp
      (fun y : Edge m → ℝ => ∑ s : ι, c s * ∏ e : Edge m, y e ^ s.1 e)
      (2 : ENNReal) Q :=
    memLp_finset_sum Finset.univ (fun s _ => hfg s)
  have hg_class_sum :
      hg_memLp.toLp g =
        (memLp_finset_sum Finset.univ (fun s _ => hfg s)).toLp
          (fun y : Edge m → ℝ => ∑ s : ι, fg s y) := by
    refine htoLp_eq_of_pointwise hg_memLp _ ?_
    funext y
    exact heval_p y
  have hterm_class : ∀ s : ι,
      (hfg s).toLp (fg s) = c s • v s := by
    intro s
    simpa [fg, v] using
      (MemLp.toLp_const_smul (c s) (hmono_memLp s.1))
  have hclass : hg_memLp.toLp g = projE := by
    calc
      hg_memLp.toLp g
          = (memLp_finset_sum Finset.univ (fun s _ => hfg s)).toLp
              (fun y : Edge m → ℝ => ∑ s : ι, fg s y) := hg_class_sum
      _ = ∑ s ∈ (Finset.univ : Finset ι), (hfg s).toLp (fg s) :=
        htoLp_finset_sum Finset.univ fg hfg
      _ = ∑ s : ι, c s • v s := by
        refine Finset.sum_congr rfl ?_
        intro s _
        exact hterm_class s
      _ = projE := hc
  have hspanK : K = Submodule.span ℝ (Set.range v) := by
    ext x
    change x ∈ LinearMap.range φ ↔ x ∈ Submodule.span ℝ (Set.range v)
    rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by simpa [φ] using ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by simpa [φ] using ha⟩
  have hprod_support_mem : ∀ d : Edge m →₀ ℕ,
      MemLp (fun y : Edge m → ℝ => ∏ i ∈ d.support, y i ^ d i)
        (2 : ENNReal) Q := by
    intro d
    have hfun : (fun y : Edge m → ℝ => ∏ i ∈ d.support, y i ^ d i) =
        fun y : Edge m → ℝ => ∏ e : Edge m, y e ^ d e := by
      funext y
      exact Finset.prod_subset (f := fun i : Edge m => y i ^ d i)
        (Finset.subset_univ d.support) (by
          intro i _ hi
          have hzero : d i = 0 := by simpa using hi
          simp [hzero])
    rw [hfun]
    exact hmono_memLp d
  have hpoly_class_mem_span : ∀ (h : (Edge m → ℝ) → ℝ)
      (hh : MemLp h (2 : ENNReal) Q), IsPolynomialDegreeLE m D h →
      hh.toLp h ∈ Submodule.span ℝ (Set.range v) := by
    intro h hh hdeg
    obtain ⟨q, hqdeg, rfl⟩ := hdeg
    let ff : (Edge m →₀ ℕ) → (Edge m → ℝ) → ℝ :=
      fun d y => MvPolynomial.coeff d q * (∏ i ∈ d.support, y i ^ d i)
    have hff : ∀ d : Edge m →₀ ℕ, MemLp (ff d) (2 : ENNReal) Q :=
      fun d => (hprod_support_mem d).const_mul (MvPolynomial.coeff d q)
    have hsum_mem : MemLp
        (fun y : Edge m → ℝ => ∑ d ∈ q.support, ff d y) (2 : ENNReal) Q :=
      memLp_finset_sum q.support (fun d _ => hff d)
    have hfun_eval :
        (fun y : Edge m → ℝ => MvPolynomial.eval y q) =
          fun y : Edge m → ℝ => ∑ d ∈ q.support, ff d y := by
      funext y
      rw [MvPolynomial.eval_eq]
    have hclass_eval :
        hh.toLp (fun y : Edge m → ℝ => MvPolynomial.eval y q) =
          hsum_mem.toLp (fun y : Edge m → ℝ => ∑ d ∈ q.support, ff d y) :=
      htoLp_eq_of_pointwise hh hsum_mem hfun_eval
    rw [hclass_eval]
    rw [htoLp_finset_sum q.support ff hff]
    refine Submodule.sum_mem _ ?_
    intro d hd
    have hddeg : Finsupp.degree d ≤ D := by
      have hle₁ : (d.sum fun _ e => e) ≤ q.totalDegree :=
        MvPolynomial.le_totalDegree hd
      have hle₂ : (d.sum fun _ e => e) ≤ D := le_trans hle₁ hqdeg
      simpa [Finsupp.sum, Finsupp.degree_apply] using hle₂
    let sd : ι := ⟨d, hddeg⟩
    have hff_fun : ff d =
        fun y : Edge m → ℝ =>
          MvPolynomial.coeff d q * (∏ e : Edge m, y e ^ d e) := by
      funext y
      dsimp [ff]
      have hprod_eq : (∏ i ∈ d.support, y i ^ d i) =
          ∏ e : Edge m, y e ^ d e := by
        exact Finset.prod_subset (f := fun i : Edge m => y i ^ d i)
          (Finset.subset_univ d.support) (by
            intro i _ hi
            have hzero : d i = 0 := by simpa using hi
            simp [hzero])
      rw [hprod_eq]
    have hff_class :
        (hff d).toLp (ff d) = MvPolynomial.coeff d q • v sd := by
      calc
        (hff d).toLp (ff d)
            = ((hmono_memLp d).const_mul (MvPolynomial.coeff d q)).toLp
                (fun y : Edge m → ℝ =>
                  MvPolynomial.coeff d q * (∏ e : Edge m, y e ^ d e)) :=
          htoLp_eq_of_pointwise _ _ hff_fun
        _ = MvPolynomial.coeff d q • v sd := by
          simpa [v, sd] using
            (MemLp.toLp_const_smul (MvPolynomial.coeff d q) (hmono_memLp d))
    rw [hff_class]
    exact Submodule.smul_mem (Submodule.span ℝ (Set.range v))
      (MvPolynomial.coeff d q)
      (Submodule.subset_span (Set.mem_range.mpr ⟨sd, rfl⟩))
  have hres_memLp : MemLp (fun y : Edge m → ℝ => L y - g y) (2 : ENNReal) Q :=
    hL.sub hg_memLp
  have hres_toLp :
      hres_memLp.toLp (fun y : Edge m → ℝ => L y - g y) = Llp - projE := by
    calc
      hres_memLp.toLp (fun y : Edge m → ℝ => L y - g y)
          = Llp - hg_memLp.toLp g := by
        simpa [hres_memLp] using MemLp.toLp_sub hL hg_memLp
      _ = Llp - projE := by rw [hclass]
  have hproj_coe : ↑↑projE =ᵐ[Q] g := by
    rw [← hclass]
    exact MemLp.coeFn_toLp hg_memLp
  have hsub_coe : ↑↑(Llp - projE) =ᵐ[Q]
      (fun y : Edge m → ℝ => L y - g y) := by
    filter_upwards [Lp.coeFn_sub Llp projE, MemLp.coeFn_toLp hL, hproj_coe]
      with y hsub hLcoe hprojcoe
    rw [hsub]
    dsimp [Llp]
    rw [hLcoe, hprojcoe]
  have horth : ∀ h : (Edge m → ℝ) → ℝ,
      IsPolynomialDegreeLE m D h →
      MemLp h (2 : ENNReal) Q →
      ∫ y, (L y - g y) * h y ∂Q = 0 := by
    intro h hdeg hh
    have hmem_span : hh.toLp h ∈ Submodule.span ℝ (Set.range v) :=
      hpoly_class_mem_span h hh hdeg
    have hmemK : hh.toLp h ∈ K := by
      rwa [hspanK]
    have hinner_zero : inner ℝ (Llp - projE) (hh.toLp h) = 0 :=
      Submodule.orthogonalProjectionFn_inner_eq_zero (K := K)
        (v := Llp) (w := hh.toLp h) hmemK
    let hA : (Edge m → ℝ) → ℝ := ↑↑(Llp - projE : Lp ℝ 2 Q)
    let hB : (Edge m → ℝ) → ℝ := ↑↑(hh.toLp h : Lp ℝ 2 Q)
    have hinner_integral :
        inner ℝ (Llp - projE) (hh.toLp h) =
          ∫ y : Edge m → ℝ, inner ℝ (hA y) (hB y) ∂Q := by
      simpa [hA, hB] using
        (L2.inner_def (𝕜 := ℝ) (μ := Q) (Llp - projE) (hh.toLp h))
    have hintegrand_ae :
        (fun y : Edge m → ℝ => inner ℝ (hA y) (hB y))
          =ᵐ[Q] fun y : Edge m → ℝ => (L y - g y) * h y := by
      filter_upwards [hsub_coe, MemLp.coeFn_toLp hh] with y hsub hhcoe
      have h1 : hA y = L y - g y := by
        simpa [hA] using hsub
      have h2 : hB y = h y := by
        simpa [hB] using hhcoe
      rw [h1, h2, RCLike.inner_apply]
      simp [mul_comm]
    have hint_eq :
        (∫ y : Edge m → ℝ, inner ℝ (hA y) (hB y) ∂Q) =
          ∫ y : Edge m → ℝ, (L y - g y) * h y ∂Q :=
      integral_congr_ae hintegrand_ae
    calc
      ∫ y, (L y - g y) * h y ∂Q
          = ∫ y, inner ℝ (hA y) (hB y) ∂Q :=
        hint_eq.symm
      _ = inner ℝ (Llp - projE) (hh.toLp h) := hinner_integral.symm
      _ = 0 := hinner_zero
  refine ⟨g, ?_⟩
  exact ⟨hgpoly, hg_memLp, hL, hres_memLp, horth⟩
  /- @proof-region region.target-node.session.a284bc3a07465933 end -/

end Statlib.Imported

