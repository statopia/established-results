import Lean
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Vocabulary
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Base

namespace PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9

open MeasureTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported

open MeasureTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem ac_interval_integral_of_ae_derivative_e31afbd8 : ∀ (G h : ℝ → ℝ)
    (hG : AbsolutelyContinuousOnInterval G 0 1)
    (hh : IntegrableOn h (Set.Icc (0 : ℝ) 1) volume)
    (hderiv : ∀ᵐ (r : ℝ) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivWithinAt G (h r) (Set.Icc (0 : ℝ) 1) r),
    ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → G t - G 0 = ∫ r in (0 : ℝ)..t, h r := by
  /- @proof-region region.target-node.session.875e136ff3460899 begin -/
  intro G h hG hh hderiv t ht
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le h01
  have hhi : IntervalIntegrable h volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h01).2 hh
  have hz : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [hu]
    exact ⟨le_rfl, h01⟩
  let P : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, h r
  let D : ℝ → ℝ := fun x => G x - P x
  have hD : AbsolutelyContinuousOnInterval D 0 1 :=
    hG.fun_sub (hhi.absolutelyContinuousOnInterval_intervalIntegral hz)
  have hDa : ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivWithinAt D 0 (Set.Icc (0 : ℝ) 1) r := by
    have hp : ∀ᵐ r ∂volume, r ∈ Set.uIcc (0 : ℝ) 1 →
        HasDerivAt P (h r) r := by
      filter_upwards [hhi.ae_hasDerivAt_integral] with r hr hrI
      exact hr hrI 0 hz
    filter_upwards [hderiv, ae_restrict_of_ae hp,
      ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with r hg hp' hr
    have hr' : r ∈ Set.uIcc (0 : ℝ) 1 := hu.symm ▸ hr
    simpa only [D, sub_self, Pi.sub_apply] using hg.sub (hp' hr').hasDerivWithinAt
  have hconst : D t = D 0 := by
    let N := {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬ HasDerivWithinAt D 0 (Set.Icc (0 : ℝ) 1) x}
    have hN : volume N = 0 := by
      have ha := (ae_restrict_iff' measurableSet_Icc).1 hDa
      rw [ae_iff] at ha
      have heq : N = {x : ℝ | ¬ (x ∈ Set.Icc (0 : ℝ) 1 →
          HasDerivWithinAt D 0 (Set.Icc (0 : ℝ) 1) x)} := by
        ext x
        change (_ ∧ ¬ _) ↔ ¬ (_ → _)
        tauto
      rw [heq]
      exact ha
    have hbound : ∀ ε : ℝ, 0 < ε → dist (D t) (D 0) ≤ ε := by
      intro ε hε
      classical
      have hε2 : 0 < ε / 2 := by linarith
      have hev := (Metric.tendsto_nhds.mp hD) (ε / 2) hε2
      have hb := (AbsolutelyContinuousOnInterval.hasBasis_totalLengthFilter (X := ℝ)).inf_principal
        (AbsolutelyContinuousOnInterval.disjWithin 0 1)
      obtain ⟨δ, hδ, hAC⟩ := hb.eventually_iff.mp hev
      obtain ⟨U, hNU, hUo, hUvol⟩ := N.exists_isOpen_lt_of_lt (ENNReal.ofReal δ)
        (by rw [hN]; exact ENNReal.ofReal_pos.mpr hδ)
      let J : ℝ × ℝ → Set ℝ := fun p => Set.Ioc p.1 p.2
      let W : ℝ × ℝ → ℝ := fun p => dist (D p.2) (D p.1)
      let P' (a b : ℝ) : Prop := ∃ S : Finset (ℝ × ℝ),
        (∀ p ∈ S, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧ J p ⊆ U) ∧
        (↑S : Set (ℝ × ℝ)).PairwiseDisjoint J ∧
        dist (D b) (D a) ≤ (ε / 2) * (b - a) + ∑ p ∈ S, W p
      have hrefl (a : ℝ) : P' a a := by
        refine ⟨∅, ?_, ?_, ?_⟩
        · simp
        · intro p hp
          simp at hp
        · simp
      have hlocal (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : ∃ r > 0,
          ∀ y ∈ Set.Icc (0 : ℝ) 1, dist y x < r →
            (y ≤ x → P' y x) ∧ (x ≤ y → P' x y) := by
        by_cases hxN : x ∈ N
        · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x (hNU hxN)
          refine ⟨r, hr, ?_⟩
          intro y hy hyr
          have hsingle (a b : ℝ) (hab : a ≤ b) (hsub : J (a,b) ⊆ U) : P' a b := by
            rcases hab.eq_or_lt with rfl | hab'
            · exact hrefl a
            refine ⟨{(a,b)}, ?_, ?_, ?_⟩
            · intro p hp
              have h : p = (a,b) := by simpa using hp
              subst p
              exact ⟨le_rfl, hab', le_rfl, hsub⟩
            · intro p hp q hq hpq
              have h1 : p = (a,b) := by simpa using hp
              have h2 : q = (a,b) := by simpa using hq
              exact (hpq (h1.trans h2.symm)).elim
            · simpa [W] using
                (le_add_of_nonneg_left (a := dist (D b) (D a)) (mul_nonneg hε2.le (sub_nonneg.mpr hab)))
          constructor
          · intro hyx
            apply hsingle y x hyx
            intro z hz
            apply hball
            change dist z x < r
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz.2)]
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hyx)] at hyr
            linarith [hz.1]
          · intro hxy
            apply hsingle x y hxy
            intro z hz
            apply hball
            change dist z x < r
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)] at hyr
            linarith [hz.2]
        · have hdx : HasDerivWithinAt D 0 (Set.Icc (0 : ℝ) 1) x := by
            by_contra h
            exact hxN ⟨hx, h⟩
          have hhx := (hasDerivWithinAt_iff_isLittleO.mp hdx).bound hε2
          have hev' : ∀ᶠ y in nhdsWithin x (Set.Icc (0 : ℝ) 1),
              dist (D y) (D x) ≤ (ε / 2) * dist y x := by
            simpa only [smul_zero, sub_zero, Real.dist_eq, Real.norm_eq_abs] using hhx
          obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp hev'
          refine ⟨r, hr, ?_⟩
          intro y hy hyr
          have hdy : dist (D y) (D x) ≤ (ε / 2) * dist y x := hr' ⟨hyr, hy⟩
          constructor
          · intro hyx
            refine ⟨∅, by simp, ?_, ?_⟩
            · intro p hp
              simp at hp
            · rw [dist_comm (D x) (D y)]
              rw [Real.dist_eq y x, abs_of_nonpos (sub_nonpos.mpr hyx)] at hdy
              simpa only [Finset.sum_empty, add_zero, neg_sub] using hdy
          · intro hxy
            refine ⟨∅, by simp, ?_, ?_⟩
            · intro p hp
              simp at hp
            · rw [Real.dist_eq y x, abs_of_nonneg (sub_nonneg.mpr hxy)] at hdy
              simpa only [Finset.sum_empty, add_zero] using hdy
      have hglue (a b c : ℝ) (hab : P' a b) (hbc : P' b c) : P' a c := by
        obtain ⟨S, hS, hSd, hSW⟩ := hab
        obtain ⟨T, hT, hTd, hTW⟩ := hbc
        have hST : Disjoint S T := Finset.disjoint_left.mpr (by
          intro p hp hq
          have hs := hS p hp
          have ht' := hT p hq
          linarith [hs.2.1, hs.2.2.1, ht'.1])
        have hcross : ∀ p ∈ S, ∀ q ∈ T, Disjoint (J p) (J q) := by
          intro p hp q hq
          apply Set.disjoint_left.mpr
          intro z hz hz'
          exact (not_lt_of_ge (hz.2.trans ((hS p hp).2.2.1.trans (hT q hq).1))) hz'.1
        refine ⟨S ∪ T, ?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_union.mp hp with hp | hp
          · obtain ⟨hap, hpp, hpb, hpU⟩ := hS p hp
            have hbc' : b ≤ c := by
              by_contra! hn
              have hTE : T = ∅ := by
                ext q
                simp only [Finset.notMem_empty, iff_false]
                intro hq
                obtain ⟨h1, h2, h3, _⟩ := hT q hq
                linarith
              rw [hTE, Finset.sum_empty, add_zero] at hTW
              have hh' := mul_neg_of_pos_of_neg hε2 (sub_neg.mpr hn)
              linarith [dist_nonneg (x := D c) (y := D b)]
            exact ⟨hap, hpp, hpb.trans hbc', hpU⟩
          · obtain ⟨hbp, hpp, hpc, hpU⟩ := hT p hp
            have hab' : a ≤ b := by
              by_contra! hn
              have hSE : S = ∅ := by
                ext q
                simp only [Finset.notMem_empty, iff_false]
                intro hq
                obtain ⟨h1, h2, h3, _⟩ := hS q hq
                linarith
              rw [hSE, Finset.sum_empty, add_zero] at hSW
              have hh' := mul_neg_of_pos_of_neg hε2 (sub_neg.mpr hn)
              linarith [dist_nonneg (x := D b) (y := D a)]
            exact ⟨hab'.trans hbp, hpp, hpc, hpU⟩
        · intro p hp q hq hpq
          rcases Finset.mem_union.mp hp with hp | hp <;>
            rcases Finset.mem_union.mp hq with hq | hq
          · exact hSd hp hq hpq
          · exact hcross p hp q hq
          · exact (hcross q hq p hp).symm
          · exact hTd hp hq hpq
        · rw [Finset.sum_union hST]
          linarith [dist_triangle (D c) (D b) (D a)]
      have hreach : P' 0 t := by
        let A := {x : ℝ | x ∈ Set.Icc (0 : ℝ) t ∧ P' 0 x}
        let s := sSup A
        have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, ht.1⟩, hrefl 0⟩
        have hAb : BddAbove A := ⟨t, fun _ hx => hx.1.2⟩
        have hs0 : 0 ≤ s := le_csSup hAb h0A
        have hst : s ≤ t := csSup_le ⟨0, h0A⟩ (fun _ hx => hx.1.2)
        have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, hst.trans ht.2⟩
        obtain ⟨r, hr, hrad⟩ := hlocal s hsI
        obtain ⟨x, hxA, hxnear⟩ := exists_lt_of_lt_csSup (s := A) ⟨0, h0A⟩
          (show s - r < s by linarith)
        have hxle : x ≤ s := le_csSup hAb hxA
        have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hxA.1.1, hxA.1.2.trans ht.2⟩
        have hxd : dist x s < r := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxle)]
          linarith
        have hsA : s ∈ A := ⟨⟨hs0, hst⟩, hglue 0 x s hxA.2 ((hrad x hxI hxd).1 hxle)⟩
        have hts : t ≤ s := by
          by_contra! hlt
          let y := min t (s + r / 2)
          have hsy : s < y := lt_min hlt (by linarith)
          have hyt : y ≤ t := min_le_left _ _
          have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.trans hsy.le, hyt.trans ht.2⟩
          have hyd : dist y s < r := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsy.le)]
            have hyl : y ≤ s + r / 2 := min_le_right _ _
            linarith
          have hyA : y ∈ A := ⟨⟨hyI.1, hyt⟩, hglue 0 s y hsA.2 ((hrad y hyI hyd).2 hsy.le)⟩
          exact hsy.not_ge (le_csSup hAb hyA)
        exact (le_antisymm hst hts) ▸ hsA.2
      obtain ⟨S, hS, hSd, hSW⟩ := hreach
      have hlen : (∑ p ∈ S, (p.2 - p.1)) < δ := by
        have hsub : (⋃ p ∈ S, J p) ⊆ U := by
          intro z hz'
          simp only [Set.mem_iUnion] at hz'
          obtain ⟨p, hp, hzp⟩ := hz'
          exact (hS p hp).2.2.2 hzp
        have hmeas : volume (⋃ p ∈ S, J p) = ENNReal.ofReal (∑ p ∈ S, (p.2 - p.1)) := by
          rw [measure_biUnion_finset hSd (fun _ _ => measurableSet_Ioc),
            ENNReal.ofReal_sum_of_nonneg (fun p hp => sub_nonneg.mpr (hS p hp).2.1.le)]
          simp only [J, Real.volume_Ioc]
        apply (ENNReal.ofReal_lt_ofReal_iff hδ).mp
        rw [← hmeas]
        exact (measure_mono hsub).trans_lt hUvol
      let e := S.equivFin
      let I : ℕ → ℝ × ℝ := fun i =>
        if hi : i < S.card then (e.symm ⟨i, hi⟩ : ℝ × ℝ) else (0, 0)
      have hI (i : Fin S.card) : I i = (e.symm i : ℝ × ℝ) := dif_pos i.isLt
      have hIs {i : ℕ} (hi : i < S.card) : I i ∈ S := by
        rw [hI ⟨i, hi⟩]
        exact Finset.coe_mem _
      have hsum (f : ℝ × ℝ → ℝ) : (∑ i ∈ Finset.range S.card, f (I i)) = ∑ p ∈ S, f p := by
        calc
          _ = ∑ i : Fin S.card, f (I i) := (Fin.sum_univ_eq_sum_range (fun i => f (I i)) _).symm
          _ = ∑ i : Fin S.card, f (e.symm i : ℝ × ℝ) := by
            exact Finset.sum_congr rfl (fun i _ => congrArg f (hI i))
          _ = ∑ p : ↥S, f p := e.symm.sum_comp (fun p : ↥S => f p)
          _ = _ := (Finset.sum_subtype S (fun _ => Iff.rfl) f).symm
      have hIlen : (∑ i ∈ Finset.range S.card, dist (I i).1 (I i).2) < δ := by
        rw [hsum (fun p => dist p.1 p.2)]
        convert hlen using 1
        apply Finset.sum_congr rfl
        intro p hp
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hS p hp).2.1.le)]
      have hId : (S.card, I) ∈ AbsolutelyContinuousOnInterval.disjWithin 0 1 := by
        simp only [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_setOf_eq]
        constructor
        · intro i hi
          have hh' := hS (I i) (hIs (Finset.mem_range.mp hi))
          change (I i).1 ∈ Set.uIcc (0 : ℝ) 1 ∧ (I i).2 ∈ Set.uIcc (0 : ℝ) 1
          rw [hu]
          exact ⟨⟨hh'.1, hh'.2.1.le.trans (hh'.2.2.1.trans ht.2)⟩,
            ⟨hh'.1.trans hh'.2.1.le, hh'.2.2.1.trans ht.2⟩⟩
        · intro i hi j hj hij
          have hi' : i < S.card := Finset.mem_range.mp hi
          have hj' : j < S.card := Finset.mem_range.mp hj
          have hp := hS (I i) (hIs hi')
          have hq := hS (I j) (hIs hj')
          change Disjoint (Set.uIoc (I i).1 (I i).2) (Set.uIoc (I j).1 (I j).2)
          rw [Set.uIoc_of_le hp.2.1.le, Set.uIoc_of_le hq.2.1.le]
          apply hSd (hIs hi') (hIs hj')
          intro heq
          apply hij
          have heq' : e.symm ⟨i, hi'⟩ = e.symm ⟨j, hj'⟩ := by
            apply Subtype.ext
            simpa only [← hI ⟨i, hi'⟩, ← hI ⟨j, hj'⟩] using heq
          exact congrArg Fin.val (e.symm.injective heq')
      have hdist := hAC (x := (S.card, I)) ⟨hIlen, hId⟩
      change dist (∑ i ∈ Finset.range S.card, dist (D (I i).1) (D (I i).2)) 0 < ε / 2 at hdist
      rw [hsum (fun p => dist (D p.1) (D p.2))] at hdist
      have hsumW : (∑ p ∈ S, dist (D p.1) (D p.2)) = ∑ p ∈ S, W p :=
        Finset.sum_congr rfl (fun p _ => dist_comm _ _)
      rw [hsumW, Real.dist_0_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => dist_nonneg))] at hdist
      have htbound : (ε / 2) * (t - 0) ≤ ε / 2 := by
        simpa using mul_le_mul_of_nonneg_left ht.2 hε2.le
      linarith
    by_contra hne
    have hp : 0 < dist (D t) (D 0) := dist_pos.mpr hne
    linarith [hbound (dist (D t) (D 0) / 2) (by linarith)]
  have hP0 : P 0 = 0 := intervalIntegral.integral_same
  change G t - P t = G 0 - P 0 at hconst
  rw [hP0] at hconst
  change G t - G 0 = P t
  linarith
  /- @proof-region region.target-node.session.875e136ff3460899 end -/

end

end Statlib.Imported

