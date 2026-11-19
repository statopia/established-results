import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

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
theorem statopia_math_node_3094474978_f20dcc72 : ∀ (d : ℕ) (F : (Fin d → ℝ) → ℝ) (j k : Fin d)
    (hjk : j ≠ k)
    (hF : ∀ y ∈ unitCube d, DifferentiableWithinAt ℝ F (unitCube d) y)
    (hj : ∀ y ∈ unitCube d, DifferentiableWithinAt ℝ (coordDerivWithin j F) (unitCube d) y)
    (hcont : ∀ y ∈ unitCube d,
      ContinuousWithinAt (coordDerivWithin k (coordDerivWithin j F)) (unitCube d) y)
    (x : Fin d → ℝ) (hx : x ∈ unitCube d),
    Filter.Tendsto
      (fun p : ℝ × ℝ =>
          (F (x + p.1 • (Pi.single j (1:ℝ) : Fin d → ℝ)
                + p.2 • (Pi.single k (1:ℝ) : Fin d → ℝ))
            - F (x + p.1 • (Pi.single j (1:ℝ) : Fin d → ℝ))
            - F (x + p.2 • (Pi.single k (1:ℝ) : Fin d → ℝ))
            + F x) / (p.1 * p.2))
      ((nhdsWithin (0:ℝ) (Set.Icc (-(x j)) (1 - (x j)) \ {0}))
          ×ˢ (nhdsWithin (0:ℝ) (Set.Icc (-(x k)) (1 - (x k)) \ {0})))
      (nhds (coordDerivWithin k (coordDerivWithin j F) x)) := by
  /- @proof-region region.target-node.session.ae8fc1aa01de32f3 begin -/
  intro d F j k hjk hF hj hcont x hx
  set ej : Fin d → ℝ := Pi.single j (1 : ℝ) with hej
  set ek : Fin d → ℝ := Pi.single k (1 : ℝ) with hek
  set Sj : Set ℝ := Set.Icc (-(x j)) (1 - (x j)) with hSj
  set Sk : Set ℝ := Set.Icc (-(x k)) (1 - (x k)) with hSk
  set D : (Fin d → ℝ) → ℝ := coordDerivWithin k (coordDerivWithin j F) with hD
  have hkj : k ≠ j := fun h => hjk h.symm
  have cube_intro : ∀ u v : ℝ, u ∈ Sj → v ∈ Sk → x + u • ej + v • ek ∈ unitCube d := by
    intro u v hu hv i
    rw [hSj] at hu
    rw [hSk] at hv
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨hv1, hv2⟩ := hv
    by_cases hij : i = j
    · have hci : (x + u • ej + v • ek) i = x j + u := by
        rw [hij]
        simp [ej, ek, hjk, hkj]
      rw [hci]
      refine ⟨?_, ?_⟩ <;> linarith
    · by_cases hik : i = k
      · have hci : (x + u • ej + v • ek) i = x k + v := by
          rw [hik]
          simp [ej, ek, hjk, hkj]
        rw [hci]
        refine ⟨?_, ?_⟩ <;> linarith

      · have hji : j ≠ i := fun h => hij h.symm
        have hki : k ≠ i := fun h => hik h.symm
        have hci : (x + u • ej + v • ek) i = x i := by
          simp [ej, ek, hij, hik, hji, hki]
        rw [hci]
        exact hx i
  have sub_Sj : ∀ u : ℝ, u ∈ Sj → Set.Icc (min 0 u) (max 0 u) ⊆ Sj := by
    intro u hu a ha
    rw [hSj] at hu ⊢
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨ha1, ha2⟩ := ha
    constructor
    · have h0 : -(x j) ≤ (0:ℝ) := by linarith [(hx j).1]
      have hmin : -(x j) ≤ min 0 u := le_min h0 hu1
      linarith
    · have h1 : (0:ℝ) ≤ 1 - x j := by linarith [(hx j).2]
      have hmax : max 0 u ≤ 1 - x j := max_le h1 hu2
      linarith
  have sub_Sk : ∀ v : ℝ, v ∈ Sk → Set.Icc (min 0 v) (max 0 v) ⊆ Sk := by
    intro v hv a ha
    rw [hSk] at hv ⊢
    obtain ⟨hv1, hv2⟩ := hv
    obtain ⟨ha1, ha2⟩ := ha
    constructor
    · have h0 : -(x k) ≤ (0:ℝ) := by linarith [(hx k).1]
      have hmin : -(x k) ≤ min 0 v := le_min h0 hv1
      linarith
    · have h1 : (0:ℝ) ≤ 1 - x k := by linarith [(hx k).2]
      have hmax : max 0 v ≤ 1 - x k := max_le h1 hv2
      linarith
  have abs_bd : ∀ u c : ℝ, c ∈ Set.Ioo (min 0 u) (max 0 u) → |c| ≤ |u| := by
    intro u c hc
    obtain ⟨hc1, hc2⟩ := hc
    rw [abs_le]
    constructor
    · have h4 : -|u| ≤ min 0 u := le_min (by have := abs_nonneg u; linarith) (neg_abs_le u)
      linarith
    · have h4 : max 0 u ≤ |u| := max_le (abs_nonneg u) (le_abs_self u)
      linarith
  have line_cont : ∀ (G : (Fin d → ℝ) → ℝ) (i : Fin d) (p : Fin d → ℝ) (s : ℝ),
      ContinuousOn G (unitCube d) →
      Set.MapsTo (fun w : ℝ => p + w • (Pi.single i (1:ℝ) : Fin d → ℝ))
        (Set.Icc (min 0 s) (max 0 s)) (unitCube d) →
      ContinuousOn (fun w : ℝ => G (p + w • (Pi.single i (1:ℝ) : Fin d → ℝ)))
        (Set.Icc (min 0 s) (max 0 s)) := by
    intro G i p s hG hmaps
    have hline : Continuous (fun w : ℝ => p + w • (Pi.single i (1:ℝ) : Fin d → ℝ)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hG.comp hline.continuousOn hmaps
  have line_deriv : ∀ (G : (Fin d → ℝ) → ℝ) (i : Fin d) (p : Fin d → ℝ) (s : ℝ),
      (∀ y ∈ unitCube d, DifferentiableWithinAt ℝ G (unitCube d) y) →
      Set.MapsTo (fun w : ℝ => p + w • (Pi.single i (1:ℝ) : Fin d → ℝ))
        (Set.Ioo (min 0 s) (max 0 s)) (unitCube d) →
      ∀ w ∈ Set.Ioo (min 0 s) (max 0 s),
        HasDerivAt (fun w : ℝ => G (p + w • (Pi.single i (1:ℝ) : Fin d → ℝ)))
          (coordDerivWithin i G (p + w • (Pi.single i (1:ℝ) : Fin d → ℝ))) w := by
    intro G i p s hG hmaps w hw
    have hpw : p + w • (Pi.single i (1:ℝ) : Fin d → ℝ) ∈ unitCube d :=
      hmaps hw

    have hd : HasFDerivWithinAt G
        (fderivWithin ℝ G (unitCube d) (p + w • (Pi.single i (1:ℝ) : Fin d → ℝ)))
        (unitCube d) (p + w • (Pi.single i (1:ℝ) : Fin d → ℝ)) := (hG _ hpw).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun w : ℝ => p + w • (Pi.single i (1:ℝ) : Fin d → ℝ))
        ((Pi.single i (1:ℝ) : Fin d → ℝ)) (Set.Ioo (min 0 s) (max 0 s)) w := by
      have h1 : HasDerivAt (fun w : ℝ => w) (1:ℝ) w := hasDerivAt_id w
      have h2 : HasDerivWithinAt (fun w : ℝ => w) (1:ℝ) (Set.Ioo (min 0 s) (max 0 s)) w :=
        h1.hasDerivWithinAt
      have h3 : HasDerivWithinAt (fun y : ℝ => y • (Pi.single i (1:ℝ) : Fin d → ℝ))
          ((1:ℝ) • (Pi.single i (1:ℝ) : Fin d → ℝ)) (Set.Ioo (min 0 s) (max 0 s)) w :=
        h2.smul_const ((Pi.single i (1:ℝ) : Fin d → ℝ))
      have h4 := (hasDerivWithinAt_const_add_iff p).mpr h3
      simpa using h4
    have hcomp := hd.comp_hasDerivWithinAt w hline hmaps
    have hopen : Set.Ioo (min 0 s) (max 0 s) ∈ nhds w := isOpen_Ioo.mem_nhds hw
    exact hcomp.hasDerivAt hopen

  have mvt_line : ∀ (φ φ' : ℝ → ℝ) (s : ℝ), s ≠ 0 →
      ContinuousOn φ (Set.Icc (min 0 s) (max 0 s)) →
      (∀ w ∈ Set.Ioo (min 0 s) (max 0 s), HasDerivAt φ (φ' w) w) →
      ∃ c ∈ Set.Ioo (min 0 s) (max 0 s), φ s - φ 0 = s * φ' c := by
    intro φ φ' s hs hcont hderiv
    have hab : min 0 s < max 0 s := by
      rcases lt_or_gt_of_ne hs with h | h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hab hcont hderiv
    refine ⟨c, hc, ?_⟩
    rcases lt_or_gt_of_ne hs with h | h
    · have hmin : min 0 s = s := min_eq_right h.le
      have hmax : max 0 s = 0 := max_eq_left h.le
      have hsub : max 0 s - min 0 s = -s := by rw [hmax, hmin]; ring
      rw [hsub, hmax, hmin] at hslope
      have h2 : φ 0 - φ s = φ' c * (-s) := by
        have hh := hslope.symm
        rwa [div_eq_iff (neg_ne_zero.mpr hs)] at hh
      have h3 : φ s - φ 0 = s * φ' c := by
        have h5 : φ' c * (-s) = -(φ' c * s) := by ring
        linarith [h2, h5]
      exact h3
    · have hmin : min 0 s = 0 := min_eq_left h.le
      have hmax : max 0 s = s := max_eq_right h.le
      have hsub : max 0 s - min 0 s = s := by rw [hmax, hmin]; ring
      rw [hsub, hmax, hmin] at hslope
      have h2 : φ s - φ 0 = φ' c * s := by
        have hh := hslope.symm
        rwa [div_eq_iff hs] at hh
      rw [h2, mul_comm]
  have hzeroSk : (0:ℝ) ∈ Sk := by
    rw [hSk]
    constructor <;> linarith [(hx k).1, (hx k).2]
  have hswap : ∀ a b : ℝ, (x + b • ek) + a • ej = x + a • ej + b • ek := fun a b => by abel
  have hswap2 : ∀ a b : ℝ, (x + a • ej) + b • ek = x + b • ek + a • ej := fun a b => by abel
  have mvt2 : ∀ (u v : ℝ), u ∈ Sj → v ∈ Sk → u ≠ 0 → v ≠ 0 →
      ∃ c w : ℝ, c ∈ Set.Ioo (min 0 u) (max 0 u) ∧ w ∈ Set.Ioo (min 0 v) (max 0 v) ∧
        F (x + u • ej + v • ek) - F (x + u • ej) - F (x + v • ek) + F x
          = u * v * D (x + c • ej + w • ek) := by
    intro u v hu hv hu0 hv0
    have hFcont : ContinuousOn F (unitCube d) := fun y hy => (hF y hy).continuousWithinAt
    have hjcont : ContinuousOn (coordDerivWithin j F) (unitCube d) :=
      fun y hy => (hj y hy).continuousWithinAt
    have hmx : ∀ w ∈ Set.Icc (min 0 u) (max 0 u), x + w • ej ∈ unitCube d := by
      intro w hw
      have h := cube_intro w 0 (sub_Sj u hu hw) hzeroSk
      simpa using h
    have hmaps1 : ∀ w ∈ Set.Icc (min 0 u) (max 0 u), (x + v • ek) + w • ej ∈ unitCube d := by
      intro w hw
      rw [hswap w v]
      exact cube_intro w v (sub_Sj u hu hw) hv
    have hcont1 : ContinuousOn (fun w : ℝ => F ((x + v • ek) + w • ej) - F (x + w • ej))
        (Set.Icc (min 0 u) (max 0 u)) := by
      have h1 : ContinuousOn (fun w : ℝ => F ((x + v • ek) + w • ej)) (Set.Icc (min 0 u) (max 0 u)) :=
        line_cont F j (x + v • ek) u hFcont hmaps1
      have h2 : ContinuousOn (fun w : ℝ => F (x + w • ej)) (Set.Icc (min 0 u) (max 0 u)) :=
        line_cont F j x u hFcont hmx
      exact h1.sub h2
    have hderiv1 : ∀ w ∈ Set.Ioo (min 0 u) (max 0 u),
        HasDerivAt (fun w : ℝ => F ((x + v • ek) + w • ej) - F (x + w • ej))
          (coordDerivWithin j F (x + v • ek + w • ej) - coordDerivWithin j F (x + w • ej)) w := by
      intro w hw
      have hm1 : Set.MapsTo (fun w : ℝ => (x + v • ek) + w • ej) (Set.Ioo (min 0 u) (max 0 u)) (unitCube d) :=
        fun w hw' => hmaps1 w ⟨le_of_lt hw'.1, le_of_lt hw'.2⟩
      have hm2 : Set.MapsTo (fun w : ℝ => x + w • ej) (Set.Ioo (min 0 u) (max 0 u)) (unitCube d) :=
        fun w hw' => hmx w ⟨le_of_lt hw'.1, le_of_lt hw'.2⟩
      have h1 : HasDerivAt (fun w : ℝ => F ((x + v • ek) + w • ej))
          (coordDerivWithin j F ((x + v • ek) + w • ej)) w :=
        line_deriv F j (x + v • ek) u hF hm1 w hw
      have h2 : HasDerivAt (fun w : ℝ => F (x + w • ej)) (coordDerivWithin j F (x + w • ej)) w :=
        line_deriv F j x u hF hm2 w hw
      exact h1.sub h2
    obtain ⟨c, hc, hc1⟩ := mvt_line (fun w : ℝ => F ((x + v • ek) + w • ej) - F (x + w • ej))
      (fun w : ℝ => coordDerivWithin j F (x + v • ek + w • ej) - coordDerivWithin j F (x + w • ej))
      u hu0 hcont1 hderiv1
    have hcI : c ∈ Set.Icc (min 0 u) (max 0 u) := ⟨le_of_lt hc.1, le_of_lt hc.2⟩
    have hcSj : c ∈ Sj := sub_Sj u hu hcI
    have hc' : F ((x + v • ek) + u • ej) - F (x + u • ej) - (F (x + v • ek) - F x)
        = u * (coordDerivWithin j F (x + v • ek + c • ej) - coordDerivWithin j F (x + c • ej)) := by
      have h := hc1
      simp only [] at h
      simpa using h
    have hmaps2 : ∀ w ∈ Set.Icc (min 0 v) (max 0 v), (x + c • ej) + w • ek ∈ unitCube d := by
      intro w hw
      exact cube_intro c w hcSj (sub_Sk v hv hw)
    have hcont2 : ContinuousOn (fun w : ℝ => coordDerivWithin j F ((x + c • ej) + w • ek))
        (Set.Icc (min 0 v) (max 0 v)) :=
      line_cont (coordDerivWithin j F) k (x + c • ej) v hjcont hmaps2
    have hderiv2 : ∀ w ∈ Set.Ioo (min 0 v) (max 0 v),
        HasDerivAt (fun w : ℝ => coordDerivWithin j F ((x + c • ej) + w • ek))
          (D (x + c • ej + w • ek)) w := by
      intro w hw
      have hm2 : Set.MapsTo (fun w : ℝ => (x + c • ej) + w • ek)
          (Set.Ioo (min 0 v) (max 0 v)) (unitCube d) :=
        fun w hw' => hmaps2 w ⟨le_of_lt hw'.1, le_of_lt hw'.2⟩
      have h1 : HasDerivAt (fun w : ℝ => coordDerivWithin j F ((x + c • ej) + w • ek))
          (coordDerivWithin k (coordDerivWithin j F) ((x + c • ej) + w • ek)) w :=
        line_deriv (coordDerivWithin j F) k (x + c • ej) v hj hm2 w hw
      simpa [hD] using h1
    obtain ⟨w, hw, hw1⟩ := mvt_line
      (fun w : ℝ => coordDerivWithin j F ((x + c • ej) + w • ek))
      (fun w : ℝ => D (x + c • ej + w • ek)) v hv0 hcont2 hderiv2
    have hw' : coordDerivWithin j F (x + v • ek + c • ej) - coordDerivWithin j F (x + c • ej)
        = v * D (x + c • ej + w • ek) := by
      have h := hw1
      simp only [] at h
      rw [hswap2 c v] at h
      simpa using h
    refine ⟨c, w, hc, hw, ?_⟩
    have hA : F (x + u • ej + v • ek) - F (x + u • ej) - F (x + v • ek) + F x
        = u * (coordDerivWithin j F (x + v • ek + c • ej) - coordDerivWithin j F (x + c • ej)) := by
      have h1 : F (x + u • ej + v • ek) - F (x + u • ej) - F (x + v • ek) + F x
          = F ((x + v • ek) + u • ej) - F (x + u • ej) - (F (x + v • ek) - F x) := by
        rw [hswap u v]; ring
      rw [h1, hc']
    rw [hA, hw']
    ring
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hcontD : ContinuousWithinAt D (unitCube d) x := hcont x hx
  obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcontD ε hε
  have hbase : ∀ᶠ p : ℝ × ℝ in (nhdsWithin (0:ℝ) (Sj \ {0}) ×ˢ nhdsWithin (0:ℝ) (Sk \ {0})),
      p ∈ (Sj \ {0}) ×ˢ (Sk \ {0}) :=
    Filter.prod_mem_prod (self_mem_nhdsWithin : (Sj \ {0}) ∈ nhdsWithin (0:ℝ) (Sj \ {0}))
      (self_mem_nhdsWithin : (Sk \ {0}) ∈ nhdsWithin (0:ℝ) (Sk \ {0}))
  have hev1 : ∀ᶠ p : ℝ × ℝ in (nhdsWithin (0:ℝ) (Sj \ {0}) ×ˢ nhdsWithin (0:ℝ) (Sk \ {0})),
      |p.1| < δ / 2 := by
    have hb : Metric.ball (0:ℝ) (δ / 2) ∈ nhdsWithin (0:ℝ) (Sj \ {0}) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by linarith))
    have h : Metric.ball (0:ℝ) (δ / 2) ×ˢ (Set.univ : Set ℝ) ∈
        (nhdsWithin (0:ℝ) (Sj \ {0}) ×ˢ nhdsWithin (0:ℝ) (Sk \ {0})) :=
      Filter.prod_mem_prod hb Filter.univ_mem
    filter_upwards [h] with p hp
    simpa [Real.dist_eq] using hp.1
  have hev2 : ∀ᶠ p : ℝ × ℝ in (nhdsWithin (0:ℝ) (Sj \ {0}) ×ˢ nhdsWithin (0:ℝ) (Sk \ {0})),
      |p.2| < δ / 2 := by
    have hb : Metric.ball (0:ℝ) (δ / 2) ∈ nhdsWithin (0:ℝ) (Sk \ {0}) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by linarith))
    have h : (Set.univ : Set ℝ) ×ˢ Metric.ball (0:ℝ) (δ / 2) ∈
        (nhdsWithin (0:ℝ) (Sj \ {0}) ×ˢ nhdsWithin (0:ℝ) (Sk \ {0})) :=
      Filter.prod_mem_prod Filter.univ_mem hb
    filter_upwards [h] with p hp
    simpa [Real.dist_eq] using hp.2
  refine (hbase.and (hev1.and hev2)).mono ?_
  intro p hp
  obtain ⟨hpmem, hp1lt, hp2lt⟩ := hp
  have hp1mem : p.1 ∈ Sj \ {0} := hpmem.1
  have hp2mem : p.2 ∈ Sk \ {0} := hpmem.2
  have hp1Sj : p.1 ∈ Sj := hp1mem.1
  have hp2Sk : p.2 ∈ Sk := hp2mem.1
  have hp1ne : p.1 ≠ 0 := by
    have h : p.1 ∉ ({0} : Set ℝ) := hp1mem.2
    simpa using h
  have hp2ne : p.2 ≠ 0 := by
    have h : p.2 ∉ ({0} : Set ℝ) := hp2mem.2
    simpa using h
  obtain ⟨c, w, hc, hw, hEq⟩ := mvt2 p.1 p.2 hp1Sj hp2Sk hp1ne hp2ne
  have hcSj : c ∈ Sj := sub_Sj p.1 hp1Sj ⟨le_of_lt hc.1, le_of_lt hc.2⟩
  have hwSk : w ∈ Sk := sub_Sk p.2 hp2Sk ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  have hξcube : x + c • ej + w • ek ∈ unitCube d := cube_intro c w hcSj hwSk
  have habs_c : |c| ≤ |p.1| := abs_bd p.1 c hc
  have habs_w : |w| ≤ |p.2| := abs_bd p.2 w hw
  have hcoord : ∀ i : Fin d, dist ((x + c • ej + w • ek) i) (x i) ≤ |p.1| + |p.2| := by
    intro i
    have h1 : |c| ≤ |p.1| := habs_c
    have h2 : |w| ≤ |p.2| := habs_w
    have h3 : (0:ℝ) ≤ |p.1| := abs_nonneg _
    have h4 : (0:ℝ) ≤ |p.2| := abs_nonneg _
    by_cases hij : i = j
    · have hci : (x + c • ej + w • ek) j = x j + c := by simp [ej, ek, hjk, hkj]
      rw [hij, hci, Real.dist_eq]
      have h5 : x j + c - x j = c := by ring
      rw [h5]
      linarith
    · by_cases hik : i = k
      · have hci : (x + c • ej + w • ek) k = x k + w := by simp [ej, ek, hjk, hkj]
        rw [hik, hci, Real.dist_eq]
        have h5 : x k + w - x k = w := by ring
        rw [h5]
        linarith

      · have hji : j ≠ i := fun h => hij h.symm
        have hki : k ≠ i := fun h => hik h.symm
        have hci : (x + c • ej + w • ek) i = x i := by simp [ej, ek, hij, hik, hji, hki]
        rw [hci, Real.dist_eq]
        simp only [sub_self, abs_zero]
        linarith
  have hdist : dist (x + c • ej + w • ek) x ≤ |p.1| + |p.2| :=
    (dist_pi_le_iff (by have a1 := abs_nonneg p.1; have a2 := abs_nonneg p.2; linarith :
      (0:ℝ) ≤ |p.1| + |p.2|)).mpr hcoord
  have hdist' : dist (x + c • ej + w • ek) x < δ := by linarith
  have hDx : dist (D (x + c • ej + w • ek)) (D x) < ε := hδ hξcube hdist'

  have hdiv : (F (x + p.1 • ej + p.2 • ek) - F (x + p.1 • ej) - F (x + p.2 • ek) + F x) / (p.1 * p.2)
      = D (x + c • ej + w • ek) := by
    have hne : p.1 * p.2 ≠ 0 := mul_ne_zero hp1ne hp2ne
    rw [hEq]
    field_simp
  rw [hdiv]
  exact hDx
  /- @proof-region region.target-node.session.ae8fc1aa01de32f3 end -/

end
end Statlib.Imported

