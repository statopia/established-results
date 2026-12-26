import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1086004960_0cfcf84f_371c78d7

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem lasso_generic_design_path_b85b9082 : ∀ (n p : ℕ)
    (hn : 0 < n) (hp : 0 < p) (F : LassoPath n p),
    let mu : Measure (LassoDesign n p) :=
      Measure.pi (fun _ : Fin n =>
        Measure.pi (fun _ : Fin p => gaussianReal 0 ((n : ℝ≥0)⁻¹)))
    ∃ G : Set (LassoDesign n p),
      MeasurableSet G ∧ mu G = 1 ∧
      (∀ (X : LassoDesign n p), X ∈ G →
        ∀ (y : LassoVec n) (lam : ℝ), 0 < lam → ∀ (b : LassoVec p),
          (∀ c : LassoVec p, lassoObjective X y lam b ≤ lassoObjective X y lam c) ↔
            b = F.fit X y lam) ∧
      ContinuousOn
        (fun data : LassoDesign n p × (LassoVec n × ℝ) =>
          F.fit data.1 data.2.1 data.2.2)
        (G ×ˢ ((Set.univ : Set (LassoVec n)) ×ˢ Set.Ioi (0 : ℝ))) := by
  /- @proof-region region.target-node.session.4756609124931ade begin -/
  classical
  intro n p hn hp F μ
  let fitLin (X : LassoDesign n p) (b : LassoVec p) : LassoVec n :=
    fun i => ∑ j : Fin p, X i j * b j
  have hDesign : ∃ G : Set (LassoDesign n p), MeasurableSet G ∧ μ G = 1 ∧
      ∀ X ∈ G, ∀ (r : LassoVec n) (lam : ℝ), 0 < lam →
        ∀ d : LassoVec p,
          (∀ j, d j ≠ 0 → |∑ i : Fin n, X i j * r i| = lam) →
          fitLin X d = 0 → d = 0 := by
    obtain ⟨G, hG, hμ, hker⟩ := gaussian_lasso_active_columns_injective_0cfcf84f n p hn hp
    exact ⟨G, hG, hμ, fun X hX r lam hlam d hs hz =>
      hker X hX r lam hlam d hs (fun i => congrFun hz i)⟩
  obtain ⟨G, hG, hμ, hInject⟩ := hDesign
  have hUnique : ∀ (X : LassoDesign n p), X ∈ G →
      ∀ (y : LassoVec n) (lam : ℝ), 0 < lam → ∀ (b : LassoVec p),
        (∀ c : LassoVec p, lassoObjective X y lam b ≤ lassoObjective X y lam c) ↔
          b = F.fit X y lam := by
    intro X hX y lam hlam b
    constructor
    · intro hb
      let a := F.fit X y lam
      have ha : ∀ c : LassoVec p, lassoObjective X y lam a ≤ lassoObjective X y lam c :=
        F.minimizes X y lam hlam.le
      have hfit : fitLin X b = fitLin X a := by
        let m : LassoVec p := fun j => (b j + a j) / 2
        have hm (i : Fin n) : fitLin X m i = (fitLin X b i + fitLin X a i) / 2 := by
          change (∑ j, X i j * ((b j + a j) / 2)) = _
          simp only [fitLin, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
        have hsq : (∑ i, (y i - fitLin X m i)^2) =
            (∑ i, (y i - fitLin X b i)^2) / 2 +
            (∑ i, (y i - fitLin X a i)^2) / 2 -
            (∑ i, (fitLin X b i - fitLin X a i)^2) / 4 := by
          calc
            _ = ∑ i, ((y i - fitLin X b i)^2 / 2 + (y i - fitLin X a i)^2 / 2 -
                (fitLin X b i - fitLin X a i)^2 / 4) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hm]
              ring
            _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_div]
        have hpen : (∑ j, |m j|) ≤ ((∑ j, |b j|) + ∑ j, |a j|) / 2 := by
          calc
            _ ≤ ∑ j, ((|b j| + |a j|) / 2) := by
              apply Finset.sum_le_sum
              intro j _
              change |(b j + a j) / 2| ≤ _
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              linarith [abs_add_le (b j) (a j)]
            (∑ j : Fin p, ((|b j| + |a j|) / 2)) = _ := by
              rw [← Finset.sum_div, Finset.sum_add_distrib]
        have hbm := hb m
        have ham := ha m
        change (1 / 2 : ℝ) * (∑ i, (y i - fitLin X b i)^2) + lam * (∑ j, |b j|) ≤
          (1 / 2 : ℝ) * (∑ i, (y i - fitLin X m i)^2) + lam * (∑ j, |m j|) at hbm
        change (1 / 2 : ℝ) * (∑ i, (y i - fitLin X a i)^2) + lam * (∑ j, |a j|) ≤
          (1 / 2 : ℝ) * (∑ i, (y i - fitLin X m i)^2) + lam * (∑ j, |m j|) at ham
        rw [hsq] at hbm ham
        have hpen' := mul_le_mul_of_nonneg_left hpen hlam.le
        have hsum : (∑ i, (fitLin X b i - fitLin X a i)^2) ≤ 0 := by
          linarith
        funext i
        have hi : (fitLin X b i - fitLin X a i)^2 ≤ ∑ k, (fitLin X b k - fitLin X a k)^2 := by
          exact Finset.single_le_sum (fun k _ => sq_nonneg (fitLin X b k - fitLin X a k)) (Finset.mem_univ i)
        nlinarith
      have hActive (v : LassoVec p)
          (hv : ∀ c : LassoVec p, lassoObjective X y lam v ≤ lassoObjective X y lam c)
          (j : Fin p) (hj : v j ≠ 0) :
          |∑ i : Fin n, X i j * (y i - fitLin X v i)| = lam := by
        let w (t : ℝ) : LassoVec p := fun k => if k = j then v k + t else v k
        have hw0 : w 0 = v := by
          funext k
          by_cases hk : k = j <;> simp [w, hk]
        have hlin (t : ℝ) (i : Fin n) : fitLin X (w t) i = fitLin X v i + X i j * t := by
          have hrest : (∑ k ∈ Finset.univ.erase j, X i k * w t k) =
              ∑ k ∈ Finset.univ.erase j, X i k * v k := by
            apply Finset.sum_congr rfl
            intro k hk
            simp [w, (Finset.mem_erase.mp hk).1]
          change (∑ k, X i k * w t k) = (∑ k, X i k * v k) + X i j * t
          rw [← Finset.sum_erase_add Finset.univ (fun k => X i k * w t k) (Finset.mem_univ j),
            ← Finset.sum_erase_add Finset.univ (fun k => X i k * v k) (Finset.mem_univ j), hrest]
          simp only [w, if_pos rfl]
          ring
        have hnorm (t : ℝ) : (∑ k, |w t k|) = (∑ k ∈ Finset.univ.erase j, |v k|) + |v j + t| := by
          rw [← Finset.sum_erase_add Finset.univ (fun k => |w t k|) (Finset.mem_univ j)]
          congr 1
          · apply Finset.sum_congr rfl
            intro k hk
            simp [w, (Finset.mem_erase.mp hk).1]
          · simp [w]
        let r (i : Fin n) := y i - fitLin X v i
        let Q (t : ℝ) := lassoObjective X y lam (w t)
        have hmin : IsLocalMin Q 0 := by
          apply Filter.Eventually.of_forall
          intro t
          simpa only [Q, hw0] using hv (w t)
        have hloss : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ∑ i, (r i - X i j * t)^2)
            (-(∑ i, X i j * r i)) 0 := by
          have hrow (i : Fin n) : HasDerivAt (fun t : ℝ => (r i - X i j * t)^2)
              (-(2 * (X i j * r i))) 0 := by
            have hsub : HasDerivAt (fun t : ℝ => r i - X i j * t) (-X i j) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (X i j)).const_sub (r i)
            convert hsub.fun_pow 2 using 1 <;> simp <;> ring
          have hs := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hrow i)).const_mul (1 / 2 : ℝ)
          convert hs using 1
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
          ring
        let s : ℝ := if 0 < v j then 1 else -1
        have hslope : ∀ᶠ t : ℝ in nhds 0, |v j + t| = s * (v j + t) := by
          have hct : ContinuousAt (fun t : ℝ => v j + t) 0 := by fun_prop
          by_cases hpos : 0 < v j
          · have he := ContinuousAt.eventually_lt (f := fun _ : ℝ => (0 : ℝ))
                continuousAt_const hct (by simpa using hpos)
            filter_upwards [he] with t ht
            simp [s, hpos, abs_of_pos ht]
          · have hneg : v j < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hj
            have he := hct.eventually_lt (g := fun _ : ℝ => (0 : ℝ))
                continuousAt_const (by simpa using hneg)
            filter_upwards [he] with t ht
            simp [s, hpos, abs_of_neg ht]
        have hpen : HasDerivAt (fun t : ℝ => lam *
            ((∑ k ∈ Finset.univ.erase j, |v k|) + s * (v j + t))) (lam * s) 0 := by
          simpa using ((hasDerivAt_const (0 : ℝ) (∑ k ∈ Finset.univ.erase j, |v k|)).add
            (((hasDerivAt_const (0 : ℝ) (v j)).add (hasDerivAt_id (0 : ℝ))).const_mul s)).const_mul lam
        have hq := (hloss.add hpen).congr_of_eventuallyEq (f₁ := Q) (by
          filter_upwards [hslope] with t ht
          change (1 / 2 : ℝ) * (∑ i, (y i - fitLin X (w t) i)^2) + lam * (∑ k, |w t k|) =
            (1 / 2 : ℝ) * (∑ i, (r i - X i j * t)^2) +
              lam * ((∑ k ∈ Finset.univ.erase j, |v k|) + s * (v j + t))
          simp only [hlin, hnorm, ht]
          congr 2
          apply Finset.sum_congr rfl
          intro i _
          dsimp [r]
          ring)
        have hz := hmin.hasDerivAt_eq_zero hq
        have hcorr : (∑ i : Fin n, X i j * r i) = lam * s := by linarith
        change |∑ i : Fin n, X i j * r i| = lam
        rw [hcorr, abs_mul, abs_of_pos hlam]
        by_cases hpos : 0 < v j <;> simp [s, hpos]
      have hd : fitLin X (b - a) = 0 := by
        funext i
        have hi := congrFun hfit i
        change (∑ j, X i j * b j) = ∑ j, X i j * a j at hi
        change (∑ j, X i j * (b j - a j)) = 0
        simp only [mul_sub, Finset.sum_sub_distrib, hi, sub_self]
      have hd0 := hInject X hX (fun i => y i - fitLin X b i) lam hlam (b - a)
        (fun j hj => by
          by_cases hbj : b j = 0
          · have haj : a j ≠ 0 := by
              intro haj
              apply hj
              change b j - a j = 0
              simp [hbj, haj]
            rw [hfit]
            exact hActive a ha j haj
          · exact hActive b hb j hbj) hd
      funext j
      exact sub_eq_zero.mp (congrFun hd0 j)
    · rintro rfl
      exact F.minimizes X y lam hlam.le
  refine ⟨G, hG, hμ, hUnique, ?_⟩
  let D := LassoDesign n p × (LassoVec n × ℝ)
  let S : Set D := G ×ˢ ((Set.univ : Set (LassoVec n)) ×ˢ Set.Ioi (0 : ℝ))
  let f (z : D) := F.fit z.1 z.2.1 z.2.2
  let Q (z : D × LassoVec p) := lassoObjective z.1.1 z.1.2.1 z.1.2.2 z.2
  have hQ : Continuous Q := by
    dsimp [Q, lassoObjective, D]
    fun_prop
  have hbound (z : D) (hz : 0 ≤ z.2.2) (j : Fin p) :
      z.2.2 * |f z j| ≤ (1 / 2 : ℝ) * ∑ i, (z.2.1 i)^2 := by
    have hnorm : |f z j| ≤ ∑ k, |f z k| :=
      Finset.single_le_sum (fun k _ => abs_nonneg (f z k)) (Finset.mem_univ j)
    have hmin := F.minimizes z.1 z.2.1 z.2.2 hz (0 : LassoVec p)
    have hloss : 0 ≤ (1 / 2 : ℝ) * ∑ i, (z.2.1 i - (∑ k, z.1 i k * f z k))^2 := by
      positivity
    have hpen := mul_le_mul_of_nonneg_left hnorm hz
    change (1 / 2 : ℝ) * (∑ i, (z.2.1 i - (∑ k, z.1 i k * f z k))^2) +
      z.2.2 * (∑ k, |f z k|) ≤ lassoObjective z.1 z.2.1 z.2.2 0 at hmin
    simp [lassoObjective] at hmin
    linarith
  show ContinuousOn f S
  intro z hz
  have hzpos : 0 < z.2.2 := hz.2.2
  let E (z' : D) : ℝ := (1 / 2 : ℝ) * ∑ i, (z'.2.1 i)^2
  have hE : Continuous E := by dsimp [E, D]; fun_prop
  have hLam : Continuous (fun z' : D => z'.2.2) := by dsimp [D]; fun_prop
  let δ := z.2.2 / 2
  let M := E z + 1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlamEvent : ∀ᶠ z' in nhdsWithin z S, δ < z'.2.2 := by
    have h := ContinuousAt.eventually_lt (f := fun _ : D => δ) continuousAt_const
      (hLam.continuousAt (x := z)) (show δ < z.2.2 by dsimp [δ]; linarith)
    exact h.filter_mono nhdsWithin_le_nhds
  have hEevent : ∀ᶠ z' in nhdsWithin z S, E z' < M := by
    have h := (hE.continuousAt (x := z)).eventually_lt (g := fun _ : D => M)
      continuousAt_const (show E z < M by dsimp [M]; linarith)
    exact h.filter_mono nhdsWithin_le_nhds
  let K : Set (LassoVec p) := {b | ∀ j, b j ∈ Set.Icc (-(M / δ)) (M / δ)}
  have hK : IsCompact K := isCompact_pi_infinite (fun _ => CompactIccSpace.isCompact_Icc)
  have hmem : ∀ᶠ z' in nhdsWithin z S, f z' ∈ K := by
    filter_upwards [hlamEvent, hEevent] with z' hl he
    intro j
    have hb := hbound z' (le_of_lt (hδ.trans hl)) j
    have hm := mul_le_mul_of_nonneg_right hl.le (abs_nonneg (f z' j))
    have hle : |f z' j| ≤ M / δ := (le_div_iff₀ hδ).2 (by change _ ≤ _; dsimp [E] at he; linarith)
    exact abs_le.mp hle
  change Tendsto f (nhdsWithin z S) (nhds (f z))
  apply hK.tendsto_nhds_of_unique_mapClusterPt hmem
  intro b hb hbcl
  apply (hUnique z.1 hz.1 z.2.1 z.2.2 hzpos b).mp
  intro c
  let L := nhdsWithin z S ⊓ Filter.comap f (nhds b)
  haveI : L.NeBot := by
    apply Filter.neBot_inf_comap_iff_map.mpr
    have hh : (nhds b ⊓ Filter.map f (nhdsWithin z S)).NeBot := hbcl
    simpa only [inf_comm] using hh
  have hleft : L ≤ nhdsWithin z S := inf_le_left
  have hzlim : Tendsto (fun z' : D => z') L (nhds z) :=
    (continuous_id.tendsto z).mono_left (hleft.trans nhdsWithin_le_nhds)
  have hblim : Tendsto f L (nhds b) := Filter.tendsto_iff_comap.mpr inf_le_right
  have hclim : Tendsto (fun _ : D => c) L (nhds c) := tendsto_const_nhds
  have hineq : (fun z' : D => Q (z', f z')) ≤ᶠ[L] (fun z' : D => Q (z', c)) := by
    have he : ∀ᶠ z' in L, z' ∈ S := Filter.Eventually.filter_mono hleft self_mem_nhdsWithin
    filter_upwards [he] with z' hz'
    exact F.minimizes z'.1 z'.2.1 z'.2.2 (le_of_lt hz'.2.2) c
  exact le_of_tendsto_of_tendsto ((hQ.tendsto (z, b)).comp (hzlim.prodMk_nhds hblim))
    ((hQ.tendsto (z, c)).comp (hzlim.prodMk_nhds hclim)) hineq
  /- @proof-region region.target-node.session.4756609124931ade end -/

end

end Statlib.Imported

