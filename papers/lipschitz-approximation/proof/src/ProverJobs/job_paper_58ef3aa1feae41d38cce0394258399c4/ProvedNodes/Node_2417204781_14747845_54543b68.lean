import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3094474978_f20dcc72_87ecd3bc

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2417204781_14747845 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (F : (Fin d → ℝ) → ℝ) (j k : Fin d) (hjk : j ≠ k)
    (hF : ∀ x ∈ unitCube d, DifferentiableWithinAt ℝ F (unitCube d) x)
    (hj : ∀ x ∈ unitCube d,
      DifferentiableWithinAt ℝ (coordDerivWithin j F) (unitCube d) x)
    (hk : ∀ x ∈ unitCube d,
      DifferentiableWithinAt ℝ (coordDerivWithin k F) (unitCube d) x)
    (hcont : ∀ x ∈ unitCube d,
      ContinuousWithinAt (coordDerivWithin k (coordDerivWithin j F)) (unitCube d) x),
    ∀ x ∈ unitCube d,
      coordDerivWithin j (coordDerivWithin k F) x
        = coordDerivWithin k (coordDerivWithin j F) x := by
  /- @proof-region region.target-node.session.2d1dc76a98206f4c begin -/
  intro d hd F j k hjk hF hj hk hcont x hx
  set ej : Fin d → ℝ := Pi.single j (1 : ℝ) with hej
  set S : Set ℝ := Set.Icc (-(x j)) (1 - (x j)) with hS
  have hxj : (0 : ℝ) ≤ x j ∧ x j ≤ 1 := Set.mem_Icc.mp (hx j)
  have hSconv : Convex ℝ S := by rw [hS]; exact convex_Icc _ _
  have hSlt : -(x j) < 1 - (x j) := by linarith [hxj.1]
  have hS0 : (0 : ℝ) ∈ S := by
    rw [hS, Set.mem_Icc]; constructor <;> linarith [hxj.1, hxj.2]
  have hSint : (interior S).Nonempty := by
    rw [hS, interior_Icc]
    exact ⟨(-(x j) + (1 - (x j))) / 2, Set.mem_Ioo.mpr ⟨by linarith [hSlt], by linarith [hSlt]⟩⟩
  have hSuniq : UniqueDiffWithinAt ℝ S (0 : ℝ) := (uniqueDiffOn_convex hSconv hSint).uniqueDiffWithinAt hS0
  have hwA : HasDerivWithinAt (fun s : ℝ => coordDerivWithin k F (x + s • ej)) (fderivWithin ℝ (coordDerivWithin k F) (unitCube d) x ej) S 0 := by
    have hcomp : HasFDerivWithinAt (coordDerivWithin k F) (fderivWithin ℝ (coordDerivWithin k F) (unitCube d) x) (unitCube d) x := (hk x hx).hasFDerivWithinAt
    have hmaps : Set.MapsTo (fun s : ℝ => x + s • ej) S (unitCube d) := by
      intro s hs
      rw [hS, Set.mem_Icc] at hs
      show x + s • ej ∈ unitCube d
      simp only [unitCube, Set.mem_setOf_eq]
      intro i
      simp only [hej, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · rw [hij, Pi.single_eq_same, mul_one, Set.mem_Icc]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [Pi.single_eq_of_ne hij, mul_zero, add_zero]
        exact hx i
    have hline : HasDerivWithinAt (fun s : ℝ => x + s • ej) ej S 0 := by
      have h2 : HasDerivAt (fun s : ℝ => s • ej) ej 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const ej
      have h1 : HasDerivAt (fun s : ℝ => x + s • ej) ej 0 :=
        (hasDerivAt_const_add_iff (f := fun s : ℝ => s • ej) (x := (0 : ℝ)) (c := x)).mpr h2
      exact h1.hasDerivWithinAt
    have hcomp' : HasFDerivWithinAt (coordDerivWithin k F) (fderivWithin ℝ (coordDerivWithin k F) (unitCube d) x) (unitCube d) ((fun s : ℝ => x + s • ej) 0) := by simpa using hcomp
    have hmain := hcomp'.comp_hasDerivWithinAt (0 : ℝ) hline hmaps
    simpa [Function.comp] using hmain
  have hwL : HasDerivWithinAt (fun s : ℝ => coordDerivWithin k F (x + s • ej)) (coordDerivWithin k (coordDerivWithin j F) x) S 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    set Lc : ℝ := coordDerivWithin k (coordDerivWithin j F) x with hLc
    set f : ℝ → ℝ := fun s => slope (fun s => coordDerivWithin k F (x + s • ej)) 0 s with hf
    set T : Set ℝ := Set.Icc (-(x k)) (1 - (x k)) with hT
    set Φ : ℝ → ℝ → ℝ := fun s t => (F (x + s • ej + t • (Pi.single k (1 : ℝ) : Fin d → ℝ)) - F (x + s • ej) - F (x + t • (Pi.single k (1 : ℝ) : Fin d → ℝ)) + F x) / (s * t) with hΦ
    change Filter.Tendsto f (nhdsWithin (0 : ℝ) (S \ {0})) (nhds Lc)
    have hA : Filter.Tendsto (fun p : ℝ × ℝ => Φ p.1 p.2) ((nhdsWithin (0 : ℝ) (S \ {0})) ×ˢ (nhdsWithin (0 : ℝ) (T \ {0}))) (nhds Lc) := by
      simpa [hΦ, hLc, hS, hT, hej] using statopia_math_node_3094474978_f20dcc72 d F j k hjk hF hj hcont x hx
    have hB : ∀ s ∈ S \ {0}, Filter.Tendsto (Φ s) (nhdsWithin (0 : ℝ) (T \ {0})) (nhds (f s)) := by
      intro s hs
      have hsS : s ∈ S := hs.1
      have hs0 : s ≠ 0 := by simpa using hs.2
      have hsI := hsS
      rw [hS, Set.mem_Icc] at hsI
      have hcub : x + s • ej ∈ unitCube d := by
        show x + s • ej ∈ unitCube d
        simp only [unitCube, Set.mem_setOf_eq]
        intro i
        simp only [hej, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · rw [hij, Pi.single_eq_same, mul_one, Set.mem_Icc]
          exact ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
        · rw [Pi.single_eq_of_ne hij, mul_zero, add_zero]
          exact hx i
      have hline1 : HasDerivWithinAt (fun u : ℝ => x + s • ej + u • (Pi.single k (1:ℝ) : Fin d → ℝ)) (Pi.single k (1:ℝ)) T 0 := by
        have h2 : HasDerivAt (fun u : ℝ => u • (Pi.single k (1:ℝ) : Fin d → ℝ)) (Pi.single k (1:ℝ)) 0 := by
          simpa using (hasDerivAt_id (0:ℝ)).smul_const (Pi.single k (1 : ℝ) : Fin d → ℝ)
        have h1 : HasDerivAt (fun u : ℝ => x + s • ej + u • (Pi.single k (1:ℝ) : Fin d → ℝ)) (Pi.single k (1:ℝ)) 0 :=
          (hasDerivAt_const_add_iff (f := fun u : ℝ => u • (Pi.single k (1:ℝ) : Fin d → ℝ)) (x := (0:ℝ)) (c := x + s • ej)).mpr h2
        exact h1.hasDerivWithinAt
      have hline2 : HasDerivWithinAt (fun u : ℝ => x + u • (Pi.single k (1:ℝ) : Fin d → ℝ)) (Pi.single k (1:ℝ)) T 0 := by
        have h2 : HasDerivAt (fun u : ℝ => u • (Pi.single k (1:ℝ) : Fin d → ℝ)) (Pi.single k (1:ℝ)) 0 := by
          simpa using (hasDerivAt_id (0:ℝ)).smul_const (Pi.single k (1 : ℝ) : Fin d → ℝ)
        have h1 : HasDerivAt (fun u : ℝ => x + u • (Pi.single k (1:ℝ) : Fin d → ℝ)) (Pi.single k (1:ℝ)) 0 :=
          (hasDerivAt_const_add_iff (f := fun u : ℝ => u • (Pi.single k (1:ℝ) : Fin d → ℝ)) (x := (0:ℝ)) (c := x)).mpr h2
        exact h1.hasDerivWithinAt
      have hmem1 : Set.MapsTo (fun u : ℝ => x + s • ej + u • (Pi.single k (1:ℝ) : Fin d → ℝ)) T (unitCube d) := by
        intro u hu
        show x + s • ej + u • (Pi.single k (1:ℝ) : Fin d → ℝ) ∈ unitCube d
        simp only [unitCube, Set.mem_setOf_eq]
        intro i
        simp only [hej, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · rw [hij, Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hjk, mul_zero]
          rw [add_zero, Set.mem_Icc]
          exact ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
        · by_cases hik : i = k
          · rw [hik, Pi.single_eq_of_ne (Ne.symm hjk), mul_zero, Pi.single_eq_same, mul_one]
            rw [add_zero, Set.mem_Icc]
            exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          · rw [Pi.single_eq_of_ne hij, mul_zero, Pi.single_eq_of_ne hik, mul_zero]
            rw [add_zero, add_zero]
            exact hx i
      have hmem2 : Set.MapsTo (fun u : ℝ => x + u • (Pi.single k (1:ℝ) : Fin d → ℝ)) T (unitCube d) := by
        intro u hu
        show x + u • (Pi.single k (1:ℝ) : Fin d → ℝ) ∈ unitCube d
        simp only [unitCube, Set.mem_setOf_eq]
        intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hik : i = k
        · rw [hik, Pi.single_eq_same, mul_one]
          rw [Set.mem_Icc]
          exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · rw [Pi.single_eq_of_ne hik, mul_zero, add_zero]
          exact hx i
      have ht1 : HasDerivWithinAt (fun u : ℝ => F (x + s • ej + u • (Pi.single k (1:ℝ) : Fin d → ℝ))) (coordDerivWithin k F (x + s • ej)) T 0 := by
        have hF1 : HasFDerivWithinAt F (fderivWithin ℝ F (unitCube d) (x + s • ej)) (unitCube d) (x + s • ej) := (hF (x + s • ej) hcub).hasFDerivWithinAt
        have hF1' : HasFDerivWithinAt F (fderivWithin ℝ F (unitCube d) (x + s • ej)) (unitCube d) ((fun u : ℝ => x + s • ej + u • (Pi.single k (1:ℝ) : Fin d → ℝ)) 0) := by
          simpa using hF1
        have h := hF1'.comp_hasDerivWithinAt (0:ℝ) hline1 hmem1
        simpa [Function.comp, coordDerivWithin] using h
      have ht2 : HasDerivWithinAt (fun u : ℝ => F (x + u • (Pi.single k (1:ℝ) : Fin d → ℝ))) (coordDerivWithin k F x) T 0 := by
        have hF2 : HasFDerivWithinAt F (fderivWithin ℝ F (unitCube d) x) (unitCube d) x := (hF x hx).hasFDerivWithinAt
        have hF2' : HasFDerivWithinAt F (fderivWithin ℝ F (unitCube d) x) (unitCube d) ((fun u : ℝ => x + u • (Pi.single k (1:ℝ) : Fin d → ℝ)) 0) := by
          simpa using hF2
        have h := hF2'.comp_hasDerivWithinAt (0:ℝ) hline2 hmem2
        simpa [Function.comp, coordDerivWithin] using h
      have hderiv : HasDerivWithinAt (fun u : ℝ => F (x + s • ej + u • (Pi.single k (1:ℝ) : Fin d → ℝ)) - F (x + u • (Pi.single k (1:ℝ) : Fin d → ℝ))) (coordDerivWithin k F (x + s • ej) - coordDerivWithin k F x) T 0 := ht1.sub ht2
      have hslope : Filter.Tendsto (slope (fun u : ℝ => F (x + s • ej + u • (Pi.single k (1:ℝ) : Fin d → ℝ)) - F (x + u • (Pi.single k (1:ℝ) : Fin d → ℝ))) 0) (nhdsWithin (0 : ℝ) (T \ {0})) (nhds (coordDerivWithin k F (x + s • ej) - coordDerivWithin k F x)) :=
        hasDerivWithinAt_iff_tendsto_slope.mp hderiv
      have hscaled : Filter.Tendsto (fun t : ℝ => (1/s) * slope (fun u : ℝ => F (x + s • ej + u • (Pi.single k (1:ℝ) : Fin d → ℝ)) - F (x + u • (Pi.single k (1:ℝ) : Fin d → ℝ))) 0 t) (nhdsWithin (0 : ℝ) (T \ {0})) (nhds ((1/s) * (coordDerivWithin k F (x + s • ej) - coordDerivWithin k F x))) :=
        hslope.const_mul (1/s)
      have hfun : (Φ s) = (fun t : ℝ => (1/s) * slope (fun u : ℝ => F (x + s • ej + u • (Pi.single k (1:ℝ) : Fin d → ℝ)) - F (x + u • (Pi.single k (1:ℝ) : Fin d → ℝ))) 0 t) := by
        funext t
        simp only [hΦ, slope, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_inv_rev, zero_smul, add_zero, vsub_eq_sub]
        ring
      have hval : f s = (1/s) * (coordDerivWithin k F (x + s • ej) - coordDerivWithin k F x) := by
        simp only [hf, slope, sub_zero, smul_eq_mul, div_eq_mul_inv, zero_smul, add_zero, vsub_eq_sub]
        ring
      rw [hfun, hval]
      exact hscaled
    have key : Filter.Tendsto f (nhdsWithin (0 : ℝ) (S \ {0})) (nhds Lc) := by
      have hTneBot : (nhdsWithin (0 : ℝ) (T \ {0})).NeBot := by
        rw [hT, nhdsWithin_neBot]
        intro t ht
        have hxk : (0 : ℝ) ≤ x k ∧ x k ≤ 1 := Set.mem_Icc.mp (hx k)
        by_cases hb : (0 : ℝ) < 1 - (x k)
        · have hsub : Set.Ioo (0 : ℝ) (1 - (x k)) ⊆ (Set.Icc (-(x k)) (1 - (x k)) \ {0}) := by
            intro y hy
            refine ⟨Set.mem_Icc.mpr ⟨by linarith [hxk.1, hy.1], le_of_lt hy.2⟩, ?_⟩
            simp only [Set.mem_singleton_iff]
            exact ne_of_gt hy.1
          obtain ⟨y, hy⟩ := nhdsWithin_neBot.mp (left_nhdsWithin_Ioo_neBot hb) ht
          exact ⟨y, hy.1, hsub hy.2⟩
        · have hb0 : 1 - (x k) ≤ 0 := not_lt.mp hb
          have hbnn : (0 : ℝ) ≤ 1 - (x k) := by linarith [hxk.2]
          have hbeq : 1 - (x k) = 0 := le_antisymm hb0 hbnn
          have ha : -(x k) < 0 := by linarith [hbeq]
          have hsub : Set.Ioo (-(x k)) (0 : ℝ) ⊆ (Set.Icc (-(x k)) (1 - (x k)) \ {0}) := by
            intro y hy
            refine ⟨Set.mem_Icc.mpr ⟨le_of_lt hy.1, by linarith [hbeq, hy.2]⟩, ?_⟩
            simp only [Set.mem_singleton_iff]
            exact ne_of_lt hy.2
          obtain ⟨y, hy⟩ := nhdsWithin_neBot.mp (right_nhdsWithin_Ioo_neBot ha) ht
          exact ⟨y, hy.1, hsub hy.2⟩
      haveI : (nhdsWithin (0 : ℝ) (T \ {0})).NeBot := hTneBot
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε2 : (0 : ℝ) < ε / 2 := by linarith
      have hcl : ∀ᶠ p in ((nhdsWithin (0 : ℝ) (S \ {0})) ×ˢ (nhdsWithin (0 : ℝ) (T \ {0}))), dist (Φ p.1 p.2) Lc < ε / 2 :=
        Metric.tendsto_nhds.mp hA (ε / 2) hε2
      obtain ⟨pa, hpa, pb, hpb, hrect⟩ := Filter.eventually_prod_iff.mp hcl
      have hrect' : ∀ a, pa a → ∀ b, pb b → dist (Φ a b) Lc < ε / 2 := fun a ha b hb => hrect ha hb
      filter_upwards [hpa, self_mem_nhdsWithin] with s hpas hsS0
      have hBs : Filter.Tendsto (Φ s) (nhdsWithin (0 : ℝ) (T \ {0})) (nhds (f s)) := hB s hsS0
      have hev : ∀ᶠ t in (nhdsWithin (0 : ℝ) (T \ {0})), Φ s t ∈ Metric.closedBall Lc (ε / 2) := by
        refine Filter.mem_of_superset hpb ?_
        intro t ht
        exact Metric.mem_closedBall.mpr (le_of_lt (hrect' s hpas t ht))
      have hmem := IsClosed.mem_of_tendsto Metric.isClosed_closedBall hBs hev
      rw [Metric.mem_closedBall] at hmem
      linarith [hmem]
    exact key
  have hval : fderivWithin ℝ (coordDerivWithin k F) (unitCube d) x ej = coordDerivWithin k (coordDerivWithin j F) x := by
    have h := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (UniqueDiffWithinAt.eq hSuniq hwA hwL)
    simpa [ContinuousLinearMap.smulRight_apply] using h
  rw [show coordDerivWithin j (coordDerivWithin k F) x = fderivWithin ℝ (coordDerivWithin k F) (unitCube d) x ej by simp [coordDerivWithin, hej]]
  exact hval
  /- @proof-region region.target-node.session.2d1dc76a98206f4c end -/

end
end Statlib.Imported

