import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_2103747221_41ff78d5_3fa6df85
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_3305535903_4c48f2f9_ad6f6779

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
theorem clique_likelihood_kernel_146f2b35 : ∀ (m k : ℕ) (hkm : k ≤ m) (μ : ℝ),
    let L : Equiv.Perm (Fin m) → (Edge m → ℝ) → ℝ :=
      fun π y => by
        classical
        exact Real.exp (μ * (∑ e : Edge m, if e ∈ cliqueEdges m k π then y e else 0) -
          μ ^ 2 * ((cliqueEdges m k π).ncard : ℝ) / 2);
    (∀ π : Equiv.Perm (Fin m),
        (cliqueEdges m k π).ncard = Nat.choose k 2) ∧
    (∀ π : Equiv.Perm (Fin m),
        ∀ᵐ y ∂(nullMeasure m),
          (Measure.rnDeriv (conditionalMeasure m k μ π) (nullMeasure m) y).toReal =
            L π y) ∧
    (∀ᵐ y ∂(nullMeasure m),
        likelihoodRatio m k μ y =
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m), L π y) ∧
    (∀ π π' : Equiv.Perm (Fin m),
        (∫ y : Edge m → ℝ, L π y * L π' y ∂(nullMeasure m)) =
          Real.exp (μ ^ 2 *
            ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ))) ∧
    (∫ y : Edge m → ℝ, likelihoodRatio m k μ y ∂(nullMeasure m)) = 1 ∧
    MemLp (likelihoodRatio m k μ) (2 : ENNReal) (nullMeasure m) ∧
    (∫ y : Edge m → ℝ, (likelihoodRatio m k μ y) ^ 2 ∂(nullMeasure m)) =
      ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
        ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
          Real.exp (μ ^ 2 *
            ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ)) := by
  /- @proof-region region.target-node.session.0d22414f6b0f3ff3 begin -/
  intro m k hkm μ
  classical
  let L : Equiv.Perm (Fin m) → (Edge m → ℝ) → ℝ :=
    fun π y => Real.exp (μ * (∑ e : Edge m, if e ∈ cliqueEdges m k π then y e else 0) -
      μ ^ 2 * ((cliqueEdges m k π).ncard : ℝ) / 2)
  change
    (∀ π : Equiv.Perm (Fin m),
        (cliqueEdges m k π).ncard = Nat.choose k 2) ∧
    (∀ π : Equiv.Perm (Fin m),
        ∀ᵐ y ∂(nullMeasure m),
          (Measure.rnDeriv (conditionalMeasure m k μ π) (nullMeasure m) y).toReal =
            L π y) ∧
    (∀ᵐ y ∂(nullMeasure m),
        likelihoodRatio m k μ y =
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m), L π y) ∧
    (∀ π π' : Equiv.Perm (Fin m),
        (∫ y : Edge m → ℝ, L π y * L π' y ∂(nullMeasure m)) =
          Real.exp (μ ^ 2 *
            ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ))) ∧
    (∫ y : Edge m → ℝ, likelihoodRatio m k μ y ∂(nullMeasure m)) = 1 ∧
    MemLp (likelihoodRatio m k μ) (2 : ENNReal) (nullMeasure m) ∧
    (∫ y : Edge m → ℝ, (likelihoodRatio m k μ y) ^ 2 ∂(nullMeasure m)) =
      ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
        ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
          Real.exp (μ ^ 2 *
            ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ))
  have hcross : ∀ π π' : Equiv.Perm (Fin m),
      (∫ y : Edge m → ℝ, L π y * L π' y ∂(nullMeasure m)) =
        Real.exp (μ ^ 2 *
          ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ)) := by
    intro π π'
    have hLfac : ∀ (ρ : Equiv.Perm (Fin m)) (y : Edge m → ℝ),
        L ρ y = ∏ e : Edge m,
          (if e ∈ cliqueEdges m k ρ then Real.exp (μ * y e - μ ^ 2 / 2) else 1) := by
      intro ρ y
      let S := cliqueEdges m k ρ
      let T : Finset (Edge m) := Finset.univ.filter (fun e => e ∈ S)
      have hfinS : S.Finite := Set.toFinite _
      have htf : hfinS.toFinset = T := by
        ext e
        simp [T, S, cliqueEdges, Set.Finite.coe_toFinset]
      have hTcard : T.card = S.ncard := by
        rw [← htf, ← Set.ncard_eq_toFinset_card S hfinS]
      have hsum1 : ∑ e ∈ T, μ * y e =
          μ * (∑ e : Edge m, if e ∈ S then y e else 0) := by
        simp only [T, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        by_cases he : e ∈ S <;> simp [he]
      have hsum2 : ∑ e ∈ T, μ ^ 2 / 2 = (S.ncard : ℝ) * (μ ^ 2 / 2) := by
        rw [Finset.sum_const, hTcard]
        simp [nsmul_eq_mul]
      have hsum : ∑ e ∈ T, (μ * y e - μ ^ 2 / 2) =
          μ * (∑ e : Edge m, if e ∈ S then y e else 0) -
            μ ^ 2 * (S.ncard : ℝ) / 2 := by
        rw [Finset.sum_sub_distrib, hsum1, hsum2]
        ring
      dsimp only [L]
      calc
        Real.exp (μ * (∑ e : Edge m, if e ∈ cliqueEdges m k ρ then y e else 0) -
            μ ^ 2 * ((cliqueEdges m k ρ).ncard : ℝ) / 2)
            = Real.exp (∑ e ∈ T, (μ * y e - μ ^ 2 / 2)) := by
              rw [hsum]
        _ = ∏ e ∈ T, Real.exp (μ * y e - μ ^ 2 / 2) := by
              rw [Real.exp_sum]
        _ = ∏ e : Edge m,
              (if e ∈ cliqueEdges m k ρ then Real.exp (μ * y e - μ ^ 2 / 2) else 1) := by
              symm
              simpa [T] using (Finset.prod_ite_mem (s := (Finset.univ : Finset (Edge m)))
                (t := T) (f := fun e => Real.exp (μ * y e - μ ^ 2 / 2)))
    let f : (e : Edge m) → ℝ → ℝ := fun e x =>
      (if e ∈ cliqueEdges m k π then Real.exp (μ * x - μ ^ 2 / 2) else 1) *
      (if e ∈ cliqueEdges m k π' then Real.exp (μ * x - μ ^ 2 / 2) else 1)
    have hint : (∫ y : Edge m → ℝ, L π y * L π' y ∂(nullMeasure m)) =
        ∏ e : Edge m, ∫ x : ℝ, f e x ∂(gaussianReal 0 (1 : NNReal)) := by
      rw [show nullMeasure m = Measure.pi (fun _ : Edge m => gaussianReal 0 (1 : NNReal))
        from rfl]
      have hfun : (fun y : Edge m → ℝ => L π y * L π' y) =
          fun y : Edge m → ℝ => ∏ e : Edge m, f e (y e) := by
        funext y
        rw [hLfac π y, hLfac π' y]
        symm
        exact Finset.prod_mul_distrib
      rw [hfun]
      exact MeasureTheory.integral_fintype_prod_eq_prod f
    have hcoord : ∀ e : Edge m,
        (∫ x : ℝ, f e x ∂(gaussianReal 0 (1 : NNReal))) =
          if e ∈ cliqueEdges m k π ∩ cliqueEdges m k π' then Real.exp (μ ^ 2) else 1 := by
      intro e
      by_cases h1 : e ∈ cliqueEdges m k π <;>
      by_cases h2 : e ∈ cliqueEdges m k π'
      · have hmem : e ∈ cliqueEdges m k π ∩ cliqueEdges m k π' := ⟨h1, h2⟩
        rw [if_pos hmem]
        have hEq : (fun x : ℝ => f e x) =
            fun x : ℝ => Real.exp (-(μ ^ 2)) * Real.exp ((2 * μ) * x) := by
          funext x
          dsimp [f]
          rw [if_pos h1, if_pos h2]
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [hEq, MeasureTheory.integral_const_mul]
        have hmgf : (∫ x : ℝ, Real.exp ((2 * μ) * x) ∂(gaussianReal 0 (1 : NNReal))) =
            Real.exp ((2 * μ) ^ 2 * 1 / 2) := by
          simpa using Statlib.StatFoundation.Statistics.Asymptotic.gaussianReal_integral_exp
            (2 * μ) 1 zero_le_one
        rw [hmgf, ← Real.exp_add]
        congr 1
        ring
      · rw [if_neg (by simp [h1, h2])]
        have hEq : (fun x : ℝ => f e x) =
            fun x : ℝ => Real.exp (-(μ ^ 2 / 2)) * Real.exp (μ * x) := by
          funext x
          dsimp [f]
          rw [if_pos h1, if_neg h2, mul_one, ← Real.exp_add]
          congr 1
          ring
        rw [hEq, MeasureTheory.integral_const_mul]
        have hmgf : (∫ x : ℝ, Real.exp (μ * x) ∂(gaussianReal 0 (1 : NNReal))) =
            Real.exp (μ ^ 2 * 1 / 2) := by
          simpa using Statlib.StatFoundation.Statistics.Asymptotic.gaussianReal_integral_exp
            μ 1 zero_le_one
        rw [hmgf, ← Real.exp_add]
        have hzero : -(μ ^ 2 / 2) + μ ^ 2 * 1 / 2 = 0 := by ring
        rw [hzero, Real.exp_zero]
      · rw [if_neg (by simp [h1, h2])]
        have hEq : (fun x : ℝ => f e x) =
            fun x : ℝ => Real.exp (-(μ ^ 2 / 2)) * Real.exp (μ * x) := by
          funext x
          dsimp [f]
          rw [if_neg h1, if_pos h2, one_mul, ← Real.exp_add]
          congr 1
          ring
        rw [hEq, MeasureTheory.integral_const_mul]
        have hmgf : (∫ x : ℝ, Real.exp (μ * x) ∂(gaussianReal 0 (1 : NNReal))) =
            Real.exp (μ ^ 2 * 1 / 2) := by
          simpa using Statlib.StatFoundation.Statistics.Asymptotic.gaussianReal_integral_exp
            μ 1 zero_le_one
        rw [hmgf, ← Real.exp_add]
        have hzero : -(μ ^ 2 / 2) + μ ^ 2 * 1 / 2 = 0 := by ring
        rw [hzero, Real.exp_zero]
      · rw [if_neg (by simp [h1, h2])]
        have hEq : (fun x : ℝ => f e x) = fun _ : ℝ => (1 : ℝ) := by
          funext x
          simp [f, h1, h2]
        rw [hEq, MeasureTheory.integral_const]
        simp
    have hprodEval : (∏ e : Edge m,
        ∫ x : ℝ, f e x ∂(gaussianReal 0 (1 : NNReal))) =
          Real.exp (μ ^ 2 *
            ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ)) := by
      let I := cliqueEdges m k π ∩ cliqueEdges m k π'
      let W : Finset (Edge m) := Finset.univ.filter (fun e => e ∈ I)
      have hfinI : I.Finite := Set.toFinite _
      have htfI : hfinI.toFinset = W := by
        ext e
        simp [W, I, cliqueEdges, Set.Finite.coe_toFinset, Set.mem_inter_iff]
        rfl
      have hWcard : W.card = I.ncard := by
        rw [← htfI, ← Set.ncard_eq_toFinset_card I hfinI]
      calc
        (∏ e : Edge m, ∫ x : ℝ, f e x ∂(gaussianReal 0 (1 : NNReal)))
            = ∏ e : Edge m, (if e ∈ I then Real.exp (μ ^ 2) else 1) := by
              refine Finset.prod_congr rfl (fun e _ => ?_)
              exact hcoord e
        _ = ∏ e ∈ W, Real.exp (μ ^ 2) := by
              have hmemW : ∀ e : Edge m, e ∈ I ↔ e ∈ W := by
                intro e
                simp [W]
              calc
                (∏ e : Edge m, (if e ∈ I then Real.exp (μ ^ 2) else 1))
                    = ∏ e : Edge m, (if e ∈ W then Real.exp (μ ^ 2) else 1) := by
                      refine Finset.prod_congr rfl (fun e _ => ?_)
                      by_cases he : e ∈ I
                      · have heW : e ∈ W := (hmemW e).mp he
                        simp [he, heW]
                      · have heW : e ∉ W := fun hw => he ((hmemW e).mpr hw)
                        simp [he, heW]
                _ = ∏ e ∈ (Finset.univ : Finset (Edge m)) ∩ W, Real.exp (μ ^ 2) := by
                      rw [Finset.prod_ite_mem]
                _ = ∏ e ∈ W, Real.exp (μ ^ 2) := by
                      simp
        _ = (Real.exp (μ ^ 2)) ^ W.card := by
              rw [Finset.prod_const]
        _ = Real.exp ((W.card : ℝ) * μ ^ 2) := by
              rw [← Real.exp_nat_mul]
        _ = Real.exp (μ ^ 2 * (I.ncard : ℝ)) := by
              rw [hWcard]
              congr 1
              ring
    rw [hint, hprodEval]
  have hInt_pair : ∀ π π' : Equiv.Perm (Fin m),
      Integrable (fun y : Edge m → ℝ => L π y * L π' y) (nullMeasure m) := by
    intro π π'
    by_contra hnot
    have hzero : (∫ y : Edge m → ℝ, L π y * L π' y ∂(nullMeasure m)) = 0 :=
      MeasureTheory.integral_undef hnot
    rw [hcross π π'] at hzero
    exact (ne_of_gt (Real.exp_pos _)) hzero

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π
    have hV : (cliqueVertices m k π).ncard = k := by
      have hpre : cliqueVertices m k π = ⇑π ⁻¹' {i : Fin m | i.val < k} := rfl
      rw [hpre, Set.ncard_preimage_of_injective_subset_range π.injective]
      · have hfin : ({i : Fin m | i.val < k}).Finite := Set.toFinite _
        rw [Set.ncard_eq_toFinset_card _ hfin]
        have hcoe : hfin.toFinset = (Set.toFinset ({i : Fin m | i.val < k})) := by
          ext i
          simp [Set.Finite.coe_toFinset, Set.coe_toFinset]
        rw [hcoe, Set.toFinset_card]
        exact Fintype.card_fin_lt_of_le hkm
      · intro x _
        exact ⟨π.symm x, by simp⟩
    let V : Finset (Fin m) := Finset.univ.filter (fun i => (π i).val < k)
    have hVcard : V.card = k := by
      have hfin : (cliqueVertices m k π).Finite := Set.toFinite _
      have htf : hfin.toFinset = V := by
        ext i
        simp [V, cliqueVertices, Set.Finite.coe_toFinset]
      rw [← htf, ← Set.ncard_eq_toFinset_card _ hfin, hV]
    have hfilter : (V.sym2.filter (fun z : Sym2 (Fin m) => ¬ z.IsDiag)) =
        Finset.image Sym2.mk V.offDiag := by
      ext z
      refine Sym2.ind (fun a b => ?_) z
      constructor
      · intro hz
        rw [Finset.mem_filter] at hz
        have hmem : a ∈ V ∧ b ∈ V := Finset.mk_mem_sym2_iff.mp hz.1
        have hne : a ≠ b := by
          intro hab
          subst hab
          apply hz.2
          rw [Sym2.isDiag_iff_mem_range_diag]
          exact ⟨a, rfl⟩
        refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
        simp [Finset.mem_offDiag, hmem, hne]
      · intro hz
        rcases Finset.mem_image.mp hz with ⟨p, hp, hpz⟩
        have hoff_mem := Finset.mem_offDiag.mp hp
        have hmem : p.1 ∈ V ∧ p.2 ∈ V := ⟨hoff_mem.1, hoff_mem.2.1⟩
        have hne : p.1 ≠ p.2 := hoff_mem.2.2
        rw [Finset.mem_filter]
        constructor
        · rw [← hpz, Finset.mk_mem_sym2_iff]
          exact hmem
        · intro hdiag
          rw [← hpz] at hdiag
          rw [Sym2.isDiag_iff_mem_range_diag] at hdiag
          rcases hdiag with ⟨c, hc⟩
          have hc' : Sym2.mk (c, c) = Sym2.mk p := by
            simpa [Sym2.diag] using hc
          have hEq := Sym2.eq_iff.mp hc'
          rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne (h1.symm.trans h2)
          · exact hne (h2.symm.trans h1)
    have hsum := Finset.sum_sym2_filter_not_isDiag V
      (fun _ : Sym2 (Fin m) => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    have hoff : (V.offDiag.filter (fun p => p.1 < p.2)).card = V.card.choose 2 := by
      rw [← hsum, hfilter, Sym2.card_image_offDiag]
    have hF : (cliqueEdges m k π).ncard = (V.offDiag.filter (fun p => p.1 < p.2)).card := by
      let f : Edge m → Fin m × Fin m := fun e => e.val
      have hf : Function.Injective f := fun _ _ h => Subtype.ext h
      rw [← Set.ncard_image_of_injective (cliqueEdges m k π) hf]
      have himage : f '' cliqueEdges m k π =
          (V.offDiag.filter (fun p => p.1 < p.2) : Set (Fin m × Fin m)) := by
        ext p
        constructor
        · rintro ⟨e, he, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag]
          have hlt : e.val.1 < e.val.2 := e.property
          have hv1 : e.val.1 ∈ V := by
            have h : e.val.1 ∈ cliqueVertices m k π := he.1
            simpa [V, cliqueVertices] using h
          have hv2 : e.val.2 ∈ V := by
            have h : e.val.2 ∈ cliqueVertices m k π := he.2
            simpa [V, cliqueVertices] using h
          have hne : e.val.1 ≠ e.val.2 := ne_of_lt hlt
          exact ⟨⟨hv1, hv2, hne⟩, hlt⟩
        · intro hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hp
          let e : Edge m := ⟨p, hp.2⟩
          refine ⟨e, ?_, rfl⟩
          constructor
          · change p.1 ∈ cliqueVertices m k π
            simpa [V, cliqueVertices] using hp.1.1
          · change p.2 ∈ cliqueVertices m k π
            simpa [V, cliqueVertices] using hp.1.2.1
      rw [himage]
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1
      ext p
      simp [Set.Finite.coe_toFinset]
    rw [hF, hoff, hVcard]
  · intro π
    have h := conditional_clique_density_rn_deriv_4c48f2f9 m k μ π
    filter_upwards [h.2] with y hy
    rw [hy]
    dsimp only [L]
    congr 1
    have hsum : (∑ e : Edge m, (cliqueEdges m k π).indicator y e) =
        ∑ e : Edge m, if e ∈ cliqueEdges m k π then y e else 0 := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp [Set.indicator]
    rw [hsum]
    ring
  · filter_upwards [mixture_clique_density_rn_deriv_41ff78d5 m k μ] with y hy
    rw [hy]
    have hsum : (∑ π : Equiv.Perm (Fin m),
        Real.exp (μ * (∑ e : Edge m, (cliqueEdges m k π).indicator y e) -
          (μ ^ 2 / 2) * ((cliqueEdges m k π).ncard : ℝ))) =
        ∑ π : Equiv.Perm (Fin m), L π y := by
      refine Finset.sum_congr rfl (fun π _ => ?_)
      dsimp only [L]
      congr 1
      have hind : (∑ e : Edge m, (cliqueEdges m k π).indicator y e) =
          ∑ e : Edge m, if e ∈ cliqueEdges m k π then y e else 0 := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        simp [Set.indicator]
      rw [hind]
      ring
    rw [hsum, one_div]
  · intro π π'
    exact hcross π π'
  · haveI hQprob : IsProbabilityMeasure (nullMeasure m) := by
      rw [nullMeasure]
      infer_instance
    have hcondProb : ∀ π : Equiv.Perm (Fin m),
        IsProbabilityMeasure (conditionalMeasure m k μ π) := by
      intro π
      haveI hν : ∀ e : Edge m, IsProbabilityMeasure
          (by
            classical
            exact if e ∈ cliqueEdges m k π then gaussianReal μ (1 : NNReal)
              else gaussianReal 0 (1 : NNReal)) := by
        intro e
        split_ifs <;> infer_instance
      rw [conditionalMeasure]
      infer_instance
    have hchildL : ∀ π : Equiv.Perm (Fin m),
        (fun y : Edge m → ℝ =>
          (Measure.rnDeriv (conditionalMeasure m k μ π) (nullMeasure m) y).toReal)
          =ᵐ[nullMeasure m] L π := by
      intro π
      filter_upwards [conditional_clique_density_rn_deriv_4c48f2f9 m k μ π |>.2] with y hy
      rw [hy]
      dsimp only [L]
      congr 1
      have hsum : (∑ e : Edge m, (cliqueEdges m k π).indicator y e) =
          ∑ e : Edge m, if e ∈ cliqueEdges m k π then y e else 0 := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        simp [Set.indicator]
      rw [hsum]
      ring
    have hintL : ∀ π : Equiv.Perm (Fin m),
        Integrable (fun y : Edge m → ℝ => L π y) (nullMeasure m) := by
      intro π
      haveI : IsProbabilityMeasure (conditionalMeasure m k μ π) := hcondProb π
      have hint_rn : Integrable (fun y : Edge m → ℝ =>
          (Measure.rnDeriv (conditionalMeasure m k μ π) (nullMeasure m) y).toReal)
          (nullMeasure m) := Measure.integrable_toReal_rnDeriv
      exact hint_rn.congr (hchildL π)
    have hIntL_one : ∀ π : Equiv.Perm (Fin m),
        (∫ y : Edge m → ℝ, L π y ∂(nullMeasure m)) = 1 := by
      intro π
      haveI : IsProbabilityMeasure (conditionalMeasure m k μ π) := hcondProb π
      calc
        (∫ y : Edge m → ℝ, L π y ∂(nullMeasure m))
            = ∫ y : Edge m → ℝ,
                (Measure.rnDeriv (conditionalMeasure m k μ π) (nullMeasure m) y).toReal
                  ∂(nullMeasure m) := by
              exact (MeasureTheory.integral_congr_ae (hchildL π)).symm
        _ = (conditionalMeasure m k μ π).real Set.univ := by
              rw [Measure.integral_toReal_rnDeriv
                (conditional_clique_density_rn_deriv_4c48f2f9 m k μ π).1]
        _ = 1 := by
              rw [Measure.real, measure_univ]
              simp
    have hmixL : likelihoodRatio m k μ =ᵐ[nullMeasure m]
        fun y : Edge m → ℝ =>
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m), L π y := by
      filter_upwards [mixture_clique_density_rn_deriv_41ff78d5 m k μ] with y hy
      rw [hy]
      have hsum : (∑ π : Equiv.Perm (Fin m),
          Real.exp (μ * (∑ e : Edge m, (cliqueEdges m k π).indicator y e) -
            (μ ^ 2 / 2) * ((cliqueEdges m k π).ncard : ℝ))) =
          ∑ π : Equiv.Perm (Fin m), L π y := by
        refine Finset.sum_congr rfl (fun π _ => ?_)
        dsimp only [L]
        congr 1
        have hind : (∑ e : Edge m, (cliqueEdges m k π).indicator y e) =
            ∑ e : Edge m, if e ∈ cliqueEdges m k π then y e else 0 := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          simp [Set.indicator]
        rw [hind]
        ring
      rw [hsum, one_div]
    have hcne : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≠ 0 := by
      have hpos : 0 < Fintype.card (Equiv.Perm (Fin m)) :=
        Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin m)⟩
      exact_mod_cast (ne_of_gt hpos)
    calc
      (∫ y : Edge m → ℝ, likelihoodRatio m k μ y ∂(nullMeasure m))
          = ∫ y : Edge m → ℝ,
              ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
                ∑ π : Equiv.Perm (Fin m), L π y) ∂(nullMeasure m) := by
            exact MeasureTheory.integral_congr_ae hmixL
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∫ y : Edge m → ℝ,
              (∑ π : Equiv.Perm (Fin m), L π y) ∂(nullMeasure m) := by
            rw [MeasureTheory.integral_const_mul]
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m),
              ∫ y : Edge m → ℝ, L π y ∂(nullMeasure m) := by
            congr 1
            rw [MeasureTheory.integral_finset_sum]
            intro π _
            exact hintL π
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m), (1 : ℝ) := by
            simp [hIntL_one]
      _ = 1 := by
            simpa using inv_mul_cancel₀ hcne
  · haveI hQprob : IsProbabilityMeasure (nullMeasure m) := by
      rw [nullMeasure]
      infer_instance
    have hcondProb : ∀ π : Equiv.Perm (Fin m),
        IsProbabilityMeasure (conditionalMeasure m k μ π) := by
      intro π
      haveI hν : ∀ e : Edge m, IsProbabilityMeasure
          (by
            classical
            exact if e ∈ cliqueEdges m k π then gaussianReal μ (1 : NNReal)
              else gaussianReal 0 (1 : NNReal)) := by
        intro e
        split_ifs <;> infer_instance
      rw [conditionalMeasure]
      infer_instance
    have hchildL : ∀ π : Equiv.Perm (Fin m),
        (fun y : Edge m → ℝ =>
          (Measure.rnDeriv (conditionalMeasure m k μ π) (nullMeasure m) y).toReal)
          =ᵐ[nullMeasure m] L π := by
      intro π
      filter_upwards [conditional_clique_density_rn_deriv_4c48f2f9 m k μ π |>.2] with y hy
      rw [hy]
      dsimp only [L]
      congr 1
      have hsum : (∑ e : Edge m, (cliqueEdges m k π).indicator y e) =
          ∑ e : Edge m, if e ∈ cliqueEdges m k π then y e else 0 := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        simp [Set.indicator]
      rw [hsum]
      ring
    have hIntL : ∀ π : Equiv.Perm (Fin m),
        Integrable (fun y : Edge m → ℝ => L π y) (nullMeasure m) := by
      intro π
      haveI : IsProbabilityMeasure (conditionalMeasure m k μ π) := hcondProb π
      have hint_rn : Integrable (fun y : Edge m → ℝ =>
          (Measure.rnDeriv (conditionalMeasure m k μ π) (nullMeasure m) y).toReal)
          (nullMeasure m) := Measure.integrable_toReal_rnDeriv
      exact hint_rn.congr (hchildL π)
    have hMemL : ∀ π : Equiv.Perm (Fin m),
        MemLp (L π) (2 : ENNReal) (nullMeasure m) := by
      intro π
      refine (MeasureTheory.memLp_two_iff_integrable_sq (hIntL π).aestronglyMeasurable).2 ?_
      have hsq : (fun y : Edge m → ℝ => L π y ^ 2) =
          fun y : Edge m → ℝ => L π y * L π y := by
        funext y
        rw [pow_two]
      rw [hsq]
      exact hInt_pair π π
    have hMemSum : MemLp (fun y : (Edge m → ℝ) =>
        ∑ π : Equiv.Perm (Fin m), L π y) (2 : ENNReal) (nullMeasure m) := by
      simpa using (MeasureTheory.memLp_finset_sum
        (Finset.univ : Finset (Equiv.Perm (Fin m))) (fun π _ => hMemL π))
    have hMemAvg : MemLp (fun y : Edge m → ℝ =>
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin m), L π y) (2 : ENNReal) (nullMeasure m) := by
      exact hMemSum.const_mul _
    have hmixL : likelihoodRatio m k μ =ᵐ[nullMeasure m]
        fun y : Edge m → ℝ =>
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m), L π y := by
      filter_upwards [mixture_clique_density_rn_deriv_41ff78d5 m k μ] with y hy
      rw [hy]
      have hsum : (∑ π : Equiv.Perm (Fin m),
          Real.exp (μ * (∑ e : Edge m, (cliqueEdges m k π).indicator y e) -
            (μ ^ 2 / 2) * ((cliqueEdges m k π).ncard : ℝ))) =
          ∑ π : Equiv.Perm (Fin m), L π y := by
        refine Finset.sum_congr rfl (fun π _ => ?_)
        dsimp only [L]
        congr 1
        have hind : (∑ e : Edge m, (cliqueEdges m k π).indicator y e) =
            ∑ e : Edge m, if e ∈ cliqueEdges m k π then y e else 0 := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          simp [Set.indicator]
        rw [hind]
        ring
      rw [hsum, one_div]
    exact MeasureTheory.MemLp.ae_eq hmixL.symm hMemAvg
  · have hmixL : likelihoodRatio m k μ =ᵐ[nullMeasure m]
        fun y : Edge m → ℝ =>
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m), L π y := by
      filter_upwards [mixture_clique_density_rn_deriv_41ff78d5 m k μ] with y hy
      rw [hy]
      have hsum : (∑ π : Equiv.Perm (Fin m),
          Real.exp (μ * (∑ e : Edge m, (cliqueEdges m k π).indicator y e) -
            (μ ^ 2 / 2) * ((cliqueEdges m k π).ncard : ℝ))) =
          ∑ π : Equiv.Perm (Fin m), L π y := by
        refine Finset.sum_congr rfl (fun π _ => ?_)
        dsimp only [L]
        congr 1
        have hind : (∑ e : Edge m, (cliqueEdges m k π).indicator y e) =
            ∑ e : Edge m, if e ∈ cliqueEdges m k π then y e else 0 := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          simp [Set.indicator]
        rw [hind]
        ring
      rw [hsum, one_div]
    have hA2 : (fun y : Edge m → ℝ => (likelihoodRatio m k μ y) ^ 2)
        =ᵐ[nullMeasure m]
        fun y : Edge m → ℝ =>
          ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹) ^ 2 *
            ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
              L π y * L π' y := by
      filter_upwards [hmixL] with y hy
      rw [hy]
      rw [mul_pow]
      congr 1
      rw [pow_two, Finset.sum_mul_sum]
    have hInt_inner : ∀ π : Equiv.Perm (Fin m),
        Integrable (fun y : Edge m → ℝ =>
          ∑ π' : Equiv.Perm (Fin m), L π y * L π' y) (nullMeasure m) := by
      intro π
      simpa using (MeasureTheory.integrable_finset_sum
        (Finset.univ : Finset (Equiv.Perm (Fin m)))
        (fun π' _ => hInt_pair π π'))
    calc
      (∫ y : Edge m → ℝ, (likelihoodRatio m k μ y) ^ 2 ∂(nullMeasure m))
          = ∫ y : Edge m → ℝ,
              (((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹) ^ 2 *
                ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
                  L π y * L π' y) ∂(nullMeasure m) := by
            exact MeasureTheory.integral_congr_ae hA2
      _ = ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹) ^ 2 *
            ∫ y : Edge m → ℝ,
              (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
                L π y * L π' y) ∂(nullMeasure m) := by
            rw [MeasureTheory.integral_const_mul]
      _ = ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹) ^ 2 *
            ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
              ∫ y : Edge m → ℝ, L π y * L π' y ∂(nullMeasure m) := by
            congr 1
            rw [MeasureTheory.integral_finset_sum]
            · refine Finset.sum_congr rfl (fun π _ => ?_)
              rw [MeasureTheory.integral_finset_sum]
              intro π' _
              exact hInt_pair π π'
            · intro π _
              exact hInt_inner π
      _ = ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹) ^ 2 *
            ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
              Real.exp (μ ^ 2 *
                ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ)) := by
            congr 1
            refine Finset.sum_congr rfl (fun π _ => ?_)
            refine Finset.sum_congr rfl (fun π' _ => ?_)
            exact hcross π π'
      _ = ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)⁻¹ *
            ∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
              Real.exp (μ ^ 2 *
                ((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℝ)) := by
            rw [inv_pow]
  /- @proof-region region.target-node.session.0d22414f6b0f3ff3 end -/

end Statlib.Imported

