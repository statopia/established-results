import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_2596262298_191d55aa_dbfbc5ee
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_4228438019_0a001e36_a1d729ee
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2456598134_3fe877b6 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s),
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ B : ℝ, 0 ≤ B →
        ∀ f : (Fin d → ℝ) → ℝ, LNN.holderClass d s B f →
          ∀ x0 : Fin d → ℝ, x0 ∈ LNN.cube d →
            ∀ x : Fin d → ℝ, x ∈ LNN.cube d →
              |f x - ∑ alpha ∈ (Fintype.piFinset
                    (fun _ : Fin d => Finset.range (Nat.ceil s - 1 + 1))).filter
                    (fun alpha => (∑ j, alpha j) ≤ Nat.ceil s - 1),
                  (LNN.multiDeriv alpha (LNN.cube d) f x0 /
                    ∏ j, (Nat.factorial (alpha j) : ℝ)) * ∏ j, (x j - x0 j) ^ (alpha j)|
                ≤ C1 * B * (LNN.euclidNorm (x - x0)) ^ s := by
  /- @proof-region region.target-node.session.af341d4d55efbb11 begin -/
  intro d hd s hs
  have hs0 : 0 < s := by
    have h : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  have hceil1 : 1 ≤ Nat.ceil s := by
    have h : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
    have h1 : (0 : ℝ) < (Nat.ceil s : ℝ) := by linarith
    exact Nat.succ_le_iff.mpr (by exact_mod_cast h1)
  have hcasts : ((Nat.ceil s - 1 : ℕ) : ℝ) = (Nat.ceil s : ℝ) - 1 := by
    rw [Nat.cast_sub hceil1]
    norm_num
  have hσ_pos : 0 < s - ((Nat.ceil s - 1 : ℕ) : ℝ) := by
    have h := Nat.ceil_lt_add_one hs0.le
    rw [hcasts]
    linarith
  have hσ_le : s - ((Nat.ceil s - 1 : ℕ) : ℝ) ≤ 1 := by
    have h : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
    rw [hcasts]
    linarith
  obtain ⟨C, hCpos, hC⟩ :=
    ext_model_1 s hs0 d (Nat.ceil s - 1) (s - ((Nat.ceil s - 1 : ℕ) : ℝ)) hσ_pos hσ_le (by ring)
  have mainpos : ∀ (B' : ℝ), 0 < B' → ∀ (f : (Fin d → ℝ) → ℝ), LNN.holderClass d s B' f →
      ∀ x0 : Fin d → ℝ, x0 ∈ LNN.cube d → ∀ x : Fin d → ℝ, x ∈ LNN.cube d →
        |f x - ∑ alpha ∈ (Fintype.piFinset
              (fun _ : Fin d => Finset.range (Nat.ceil s - 1 + 1))).filter
              (fun alpha => (∑ j, alpha j) ≤ Nat.ceil s - 1),
            (LNN.multiDeriv alpha (LNN.cube d) f x0 /
              ∏ j, (Nat.factorial (alpha j) : ℝ)) * ∏ j, (x j - x0 j) ^ (alpha j)|
          ≤ max 1 C * B' * (LNN.euclidNorm (x - x0)) ^ s := by
    intro B' hB' f hf x0 hx0 x hx
    have hconv : ∀ (l r : ℝ), Convex ℝ (Set.pi Set.univ (fun _ : Fin d => Set.Icc l r)) := by
      intro l r x hx y hy a b ha hb hab
      rw [Set.mem_pi] at hx hy ⊢
      intro j _
      simp only [Set.mem_Icc] at hx hy
      obtain ⟨hx1, hx2⟩ := hx j (Set.mem_univ j)
      obtain ⟨hy1, hy2⟩ := hy j (Set.mem_univ j)
      simp only [Set.mem_Icc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : a * l ≤ a * x j := mul_le_mul_of_nonneg_left hx1 ha
      have h2 : b * l ≤ b * y j := mul_le_mul_of_nonneg_left hy1 hb
      have h3 : a * x j ≤ a * r := mul_le_mul_of_nonneg_left hx2 ha
      have h4 : b * y j ≤ b * r := mul_le_mul_of_nonneg_left hy2 hb
      have h5 : a * l + b * l = l := by rw [← add_mul, hab, one_mul]
      have h6 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
      exact ⟨by linarith, by linarith⟩
    have hint : ∀ (l r : ℝ), l < r →
        (interior (Set.pi Set.univ (fun _ : Fin d => Set.Icc l r))).Nonempty := by
      intro l r hlr
      refine ⟨fun _ => (l + r) / 2, ?_⟩
      have hsub : Metric.ball (fun _ : Fin d => (l + r) / 2) ((r - l) / 2)
          ⊆ Set.pi Set.univ (fun _ : Fin d => Set.Icc l r) := by
        intro y hy
        rw [Set.mem_pi]
        intro j _
        rw [Set.mem_Icc]
        have hd : ‖y - fun _ : Fin d => (l + r) / 2‖ < (r - l) / 2 := by
          simpa [dist_eq_norm] using hy
        have h3 : ‖(y - fun _ : Fin d => (l + r) / 2) j‖ ≤
            ‖y - fun _ : Fin d => (l + r) / 2‖ := norm_le_pi_norm _ j
        have h4 : |y j - (l + r) / 2| < (r - l) / 2 := by
          have h5 : ‖(y - fun _ : Fin d => (l + r) / 2) j‖ < (r - l) / 2 :=
            lt_of_le_of_lt h3 hd
          rwa [Pi.sub_apply, Real.norm_eq_abs] at h5
        rw [abs_lt] at h4
        exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
      have hmem : (fun _ : Fin d => (l + r) / 2) ∈
          Metric.ball (fun _ : Fin d => (l + r) / 2) ((r - l) / 2) := by
        rw [Metric.mem_ball, dist_self]
        linarith
      exact interior_maximal hsub Metric.isOpen_ball hmem
    have huniq1 : UniqueDiffOn ℝ (LNN.cube d) := by
      have h : UniqueDiffOn ℝ (Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)) :=
        uniqueDiffOn_convex (hconv 0 1) (hint 0 1 zero_lt_one)
      simpa [LNN.cube] using h
    have huniq2 : UniqueDiffOn ℝ (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2))) :=
      uniqueDiffOn_convex (hconv _ _) (hint _ _ (by norm_num))
    have hf' := hf
    simp only [LNN.holderClass] at hf'
    obtain ⟨hf1, hf2, hf3⟩ := hf'
    set c : Fin d → ℝ := fun _ => (1 / 2 : ℝ) with hc
    set Cd : Set (Fin d → ℝ) :=
      Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)) with hCd
    have hmemA : ∀ z : Fin d → ℝ, z ∈ Cd → z + c ∈ LNN.cube d := by
      intro z hz
      rw [hCd, Set.mem_pi] at hz
      unfold LNN.cube
      rw [Set.mem_pi]
      intro j _
      rw [Set.mem_Icc]
      have hzj := hz j (Set.mem_univ j)
      rw [Set.mem_Icc] at hzj
      have hcj : c j = 1 / 2 := by simp [hc]
      constructor <;> simp only [Pi.add_apply, hcj] <;> linarith [hzj.1, hzj.2]
    have hmemB : ∀ z : Fin d → ℝ, z + c ∈ LNN.cube d → z ∈ Cd := by
      intro z hz
      rw [hCd, Set.mem_pi]
      intro j _
      rw [Set.mem_Icc]
      unfold LNN.cube at hz
      rw [Set.mem_pi] at hz
      have hzj := hz j (Set.mem_univ j)
      rw [Set.mem_Icc] at hzj
      have hcj : c j = 1 / 2 := by simp [hc]
      simp only [Pi.add_apply, hcj] at hzj
      constructor <;> linarith [hzj.1, hzj.2]
    have huniqCd : UniqueDiffOn ℝ Cd := by
      rw [hCd]
      exact uniqueDiffOn_convex (hconv _ _) (hint _ _ (by norm_num))
    have hFcd : ContDiffOn ℝ ((Nat.ceil s - 1 : ℕ∞) : WithTop ℕ∞)
        (fun z : Fin d → ℝ => f (z + c)) Cd := by
      have htrans : ContDiffOn ℝ ((Nat.ceil s - 1 : ℕ∞) : WithTop ℕ∞)
          (fun z : Fin d → ℝ => z + c) Cd :=
        (contDiff_id.add contDiff_const).contDiffOn
      exact hf1.comp htrans (fun z hz => hmemA z hz)
    have hdr : ∀ (alpha : Fin d → ℕ), (∑ k, alpha k) ≤ Nat.ceil s - 1 →
        ∀ z : Fin d → ℝ, z ∈ Cd →
          LNN.multiDeriv alpha Cd (fun w : Fin d → ℝ => f (w + c)) z
            = LNN.multiDeriv alpha (LNN.cube d) f (z + c) := by
      intro alpha halpha z hz
      simpa only [hCd, hc] using
        statopia_math_node_2596262298_191d55aa d (Nat.ceil s - 1) f hf1 alpha halpha z hz
    have hsup : ∀ w : Fin d → ℕ, (∑ k, w k) ≤ Nat.ceil s - 1 →
        LNN.supNormOn Cd (LNN.multiDeriv w Cd (fun z : Fin d → ℝ => f (z + c))) ≤ B' := by
      intro w hw
      have himg : (fun z : Fin d → ℝ =>
            |LNN.multiDeriv w Cd (fun z : Fin d → ℝ => f (z + c)) z|) '' Cd
          = (fun y : Fin d → ℝ => |LNN.multiDeriv w (LNN.cube d) f y|) '' LNN.cube d := by
        ext t
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨z + c, hmemA z hz, ?_⟩
          show |LNN.multiDeriv w (LNN.cube d) f (z + c)|
            = |LNN.multiDeriv w Cd (fun w : Fin d → ℝ => f (w + c)) z|
          rw [hdr w hw z hz]
        · rintro ⟨y, hy, rfl⟩
          have hz : y - c ∈ Cd := by
            refine hmemB (y - c) ?_
            rw [sub_add_cancel]
            exact hy
          refine ⟨y - c, hz, ?_⟩
          show |LNN.multiDeriv w Cd (fun w : Fin d → ℝ => f (w + c)) (y - c)|
            = |LNN.multiDeriv w (LNN.cube d) f y|
          rw [hdr w hw (y - c) hz, sub_add_cancel]
      have h1 : LNN.supNormOn Cd (LNN.multiDeriv w Cd (fun z : Fin d → ℝ => f (z + c)))
          = LNN.supNormOn (LNN.cube d) (LNN.multiDeriv w (LNN.cube d) f) := by
        simp only [LNN.supNormOn]
        rw [himg]
      rw [h1]
      exact hf2 w hw
    have hholder : ∀ w : Fin d → ℕ, (∑ k, w k) = Nat.ceil s - 1 → ∀ x ∈ Cd, ∀ y ∈ Cd, x ≠ y →
        |LNN.multiDeriv w Cd (fun z : Fin d → ℝ => f (z + c)) x
          - LNN.multiDeriv w Cd (fun z : Fin d → ℝ => f (z + c)) y|
          ≤ B' * (LNN.euclidNorm (x - y)) ^ (s - ((Nat.ceil s - 1 : ℕ) : ℝ)) := by
      intro w hw x hxmem y hym hne
      rw [hdr w (le_of_eq hw) x hxmem, hdr w (le_of_eq hw) y hym]
      have hne' : x + c ≠ y + c := fun h => hne (add_right_cancel h)
      have hnorm : LNN.euclidNorm ((x + c) - (y + c)) = LNN.euclidNorm (x - y) := by
        congr 1
        ext j
        simp only [Pi.sub_apply, Pi.add_apply]
        have hcj : c j = 1 / 2 := by simp [hc]
        rw [hcj]
        ring
      rw [← hnorm]
      exact hf3 w hw (x + c) (hmemA x hxmem) (y + c) (hmemA y hym) hne'
    have hFcd' : ContDiffOn ℝ ((Nat.ceil s - 1 : ℕ∞) : WithTop ℕ∞)
        (fun z : Fin d → ℝ => f (z + c))
        (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2))) := by
      simpa only [hCd] using hFcd
    have hsup' : ∀ alpha : Fin d → ℕ, (∑ j, alpha j) ≤ Nat.ceil s - 1 →
        LNN.supNormOn (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)))
          (LNN.multiDeriv alpha
            (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)))
            (fun z : Fin d → ℝ => f (z + c))) ≤ B' := by
      intro alpha halpha
      simpa only [hCd] using hsup alpha halpha
    have hholder' : ∀ alpha : Fin d → ℕ, (∑ j, alpha j) = Nat.ceil s - 1 →
        ∀ p : Fin d → ℝ,
          p ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)) →
        ∀ q : Fin d → ℝ,
          q ∈ Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)) →
        p ≠ q →
        |LNN.multiDeriv alpha
            (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)))
            (fun z : Fin d → ℝ => f (z + c)) p
          - LNN.multiDeriv alpha
            (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2)))
            (fun z : Fin d → ℝ => f (z + c)) q|
          ≤ B' * (LNN.euclidNorm (p - q)) ^ (s - ((Nat.ceil s - 1 : ℕ) : ℝ)) := by
      intro alpha halpha p hp q hq hne
      exact hholder alpha halpha p hp q hq hne
    have hinner : ∀ y : Fin d → ℝ,
        (∀ j, -(1 / 2 : ℝ) < (y - c) j ∧ (y - c) j < 1 / 2) →
        |f x - ∑ alpha ∈ (Fintype.piFinset
              (fun _ : Fin d => Finset.range (Nat.ceil s - 1 + 1))).filter
              (fun alpha => (∑ j, alpha j) ≤ Nat.ceil s - 1),
            (LNN.multiDeriv alpha (LNN.cube d) f y /
              ∏ j, (Nat.factorial (alpha j) : ℝ)) * ∏ j, (x j - y j) ^ (alpha j)|
          ≤ max 1 C * B' * (LNN.euclidNorm (x - y)) ^ s := by
      intro y hy
      have hz0mem : y - c ∈ Cd := by
        rw [hCd, Set.mem_pi]
        intro j _
        rw [Set.mem_Icc]
        exact ⟨le_of_lt (hy j).1, le_of_lt (hy j).2⟩
      have hxmemCd : x - c ∈ Cd := by
        refine hmemB (x - c) ?_
        rw [sub_add_cancel]
        exact hx
      obtain ⟨ccoef, -, hcoefv, hcoefbd⟩ :=
        hC B' hB' (fun z : Fin d → ℝ => f (z + c)) hFcd' hsup' hholder' (y - c) hy
      have hmain := hcoefbd (x - c) hxmemCd
      have hFx : f (x - c + c) = f x := by
        rw [sub_add_cancel]
      have hnormxy : LNN.euclidNorm ((x - c) - (y - c)) = LNN.euclidNorm (x - y) := by
        congr 1
        ext j
        simp only [Pi.sub_apply]
        have hcj : c j = 1 / 2 := by simp [hc]
        rw [hcj]
        ring
      have hprod : ∀ alpha : Fin d → ℕ,
          (∏ j, ((x - c) j - (y - c) j) ^ (alpha j)) = ∏ j, (x j - y j) ^ (alpha j) := by
        intro alpha
        apply Finset.prod_congr rfl
        intro j _
        have hcj : c j = 1 / 2 := by simp [hc]
        have hpt : (x - c) j - (y - c) j = x j - y j := by
          simp only [Pi.sub_apply, hcj]
          ring
        rw [hpt]
      have hsum : (∑ alpha ∈ (Fintype.piFinset
              (fun _ : Fin d => Finset.range (Nat.ceil s - 1 + 1))).filter
              (fun alpha => (∑ j, alpha j) ≤ Nat.ceil s - 1),
            ccoef alpha * ∏ j, (x j - y j) ^ (alpha j))
          = ∑ alpha ∈ (Fintype.piFinset
              (fun _ : Fin d => Finset.range (Nat.ceil s - 1 + 1))).filter
              (fun alpha => (∑ j, alpha j) ≤ Nat.ceil s - 1),
            (LNN.multiDeriv alpha (LNN.cube d) f y /
              ∏ j, (Nat.factorial (alpha j) : ℝ)) * ∏ j, (x j - y j) ^ (alpha j) := by
        apply Finset.sum_congr rfl
        intro alpha hmem
        rw [Finset.mem_filter] at hmem
        have halpha : (∑ j, alpha j) ≤ Nat.ceil s - 1 := hmem.2
        have h1 := hcoefv alpha halpha
        have h2 := hdr alpha halpha (y - c) hz0mem
        rw [h1, h2, sub_add_cancel]
      have hstep : |f x - ∑ alpha ∈ (Fintype.piFinset
              (fun _ : Fin d => Finset.range (Nat.ceil s - 1 + 1))).filter
              (fun alpha => (∑ j, alpha j) ≤ Nat.ceil s - 1),
            ccoef alpha * ∏ j, (x j - y j) ^ (alpha j)|
          ≤ C * B' * (LNN.euclidNorm (x - y)) ^ s := by
        rw [hFx, hnormxy] at hmain
        simpa only [hprod] using hmain
      rw [hsum] at hstep
      refine le_trans hstep ?_
      apply mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Real.sqrt_nonneg _) s)
      exact mul_le_mul_of_nonneg_right (le_max_right 1 C) hB'.le
    set Sf : Finset (Fin d → ℕ) := (Fintype.piFinset
        (fun _ : Fin d => Finset.range (Nat.ceil s - 1 + 1))).filter
        (fun alpha => (∑ j, alpha j) ≤ Nat.ceil s - 1) with hSf
    have hcubej : ∀ j : Fin d, 0 ≤ x0 j ∧ x0 j ≤ 1 := by
      intro j
      have h := hx0
      unfold LNN.cube at h
      rw [Set.mem_pi] at h
      have h2 := h j (Set.mem_univ j)
      rw [Set.mem_Icc] at h2
      exact h2
    set wr : Fin d → ℝ := fun j => (1 / 2 : ℝ) - x0 j with hwr
    set xm : ℕ → (Fin d → ℝ) := fun n => x0 + (1 / ((n : ℝ) + 1)) • wr with hxm
    have hxm_int : ∀ n : ℕ, ∀ j : Fin d,
        -(1 / 2 : ℝ) < (xm n - c) j ∧ (xm n - c) j < 1 / 2 := by
      intro n j
      have hj := hcubej j
      set t : ℝ := 1 / ((n : ℝ) + 1) with ht
      have ht0 : 0 < t := by rw [ht]; positivity
      have ht1 : t ≤ 1 := by
        rw [ht]
        have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by
          have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        calc (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 1 := by gcongr
          _ = 1 := by norm_num
      have hval : (xm n - c) j = (1 - t) * (x0 j - 1 / 2) := by
        simp only [hxm, hwr, ht, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hb : |x0 j - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      have h1 : (0 : ℝ) ≤ 1 - t := by linarith
      have habs : |(1 - t) * (x0 j - 1 / 2)| ≤ (1 - t) * (1 / 2) := by
        rw [abs_mul, abs_of_nonneg h1]
        exact mul_le_mul_of_nonneg_left hb h1
      have hb2 := abs_le.mp habs
      rw [hval]
      constructor
      · nlinarith [hb2.1, ht0]
      · nlinarith [hb2.2, ht0]
    have hxm_cube : ∀ n : ℕ, xm n ∈ LNN.cube d := by
      intro n
      have hint := hxm_int n
      unfold LNN.cube
      rw [Set.mem_pi]
      intro j _
      rw [Set.mem_Icc]
      have h1 := (hint j).1
      have h2 := (hint j).2
      have hcj : c j = 1 / 2 := by simp [hc]
      have hsplit : xm n j = (xm n - c) j + 1 / 2 := by
        rw [Pi.sub_apply, hcj]
        ring
      rw [hsplit]
      constructor <;> linarith
    have hxm_tend : Filter.Tendsto xm Filter.atTop (nhds x0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) * ‖wr‖)
          Filter.atTop (nhds (0 * ‖wr‖)) := h1.mul_const ‖wr‖
      have h3 : ∀ n : ℕ, ‖xm n - x0‖ = (1 : ℝ) / ((n : ℝ) + 1) * ‖wr‖ := by
        intro n
        have hsub : xm n - x0 = (1 / ((n : ℝ) + 1)) • wr := by
          simp only [hxm, add_sub_cancel_left]
        rw [hsub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
      simpa [h3] using h2
    have hwithin : Filter.Tendsto xm Filter.atTop (nhdsWithin x0 (LNN.cube d)) := by
      rw [nhdsWithin, Filter.tendsto_inf]
      exact ⟨hxm_tend, Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hxm_cube)⟩
    have heuclid : Continuous fun v : Fin d → ℝ => LNN.euclidNorm v := by
      unfold LNN.euclidNorm
      exact Real.continuous_sqrt.comp
        (continuous_finset_sum Finset.univ (fun i _ => (continuous_apply i).pow 2))
    have hcontR : ContinuousWithinAt (fun y : Fin d → ℝ =>
        max 1 C * B' * (LNN.euclidNorm (x - y)) ^ s) (LNN.cube d) x0 := by
      have h1 : Continuous fun y : Fin d → ℝ => LNN.euclidNorm (x - y) :=
        heuclid.comp ((continuous_const : Continuous fun _ : Fin d → ℝ => x).sub continuous_id)
      have h2 : Continuous fun y : Fin d → ℝ => (LNN.euclidNorm (x - y)) ^ s :=
        h1.rpow_const (fun _ => Or.inr hs0.le)
      have hcst : ContinuousWithinAt (fun _ : Fin d → ℝ => max 1 C * B') (LNN.cube d) x0 :=
        (continuous_const : Continuous fun _ : Fin d → ℝ => max 1 C * B').continuousAt.continuousWithinAt
      exact hcst.mul (h2.continuousAt.continuousWithinAt)
    have hcoef : ∀ alpha ∈ Sf, ContinuousWithinAt
        (fun y : Fin d → ℝ => LNN.multiDeriv alpha (LNN.cube d) f y) (LNN.cube d) x0 := by
      intro alpha hmem
      rw [hSf, Finset.mem_filter] at hmem
      exact statopia_math_node_4228438019_0a001e36 d (Nat.ceil s - 1) f hf1 huniq1 alpha hmem.2 x0 hx0
    have hpd : ∀ alpha ∈ Sf, ContinuousWithinAt
        (fun y : Fin d → ℝ => ∏ j, (x j - y j) ^ (alpha j)) (LNN.cube d) x0 := by
      intro alpha _
      have hc : Continuous fun y : Fin d → ℝ => ∏ j, (x j - y j) ^ (alpha j) :=
        continuous_finset_prod Finset.univ
          (fun j _ => ((continuous_const : Continuous fun _ : Fin d → ℝ => x j).sub
            (continuous_apply j)).pow (alpha j))
      exact hc.continuousAt.continuousWithinAt
    have hterm : ∀ alpha ∈ Sf, ContinuousWithinAt
        (fun y : Fin d → ℝ => (LNN.multiDeriv alpha (LNN.cube d) f y /
          ∏ j, (Nat.factorial (alpha j) : ℝ)) * ∏ j, (x j - y j) ^ (alpha j))
        (LNN.cube d) x0 := by
      intro alpha hmem
      exact (hcoef alpha hmem).div_const (∏ j, (Nat.factorial (alpha j) : ℝ)) |>.mul (hpd alpha hmem)
    have hcontL : ContinuousWithinAt (fun y : Fin d → ℝ => |f x - ∑ alpha ∈ Sf,
        (LNN.multiDeriv alpha (LNN.cube d) f y / ∏ j, (Nat.factorial (alpha j) : ℝ)) *
          ∏ j, (x j - y j) ^ (alpha j)|) (LNN.cube d) x0 := by
      have hsum_all : ∀ T : Finset (Fin d → ℕ), (∀ alpha ∈ T, ContinuousWithinAt
          (fun y : Fin d → ℝ => (LNN.multiDeriv alpha (LNN.cube d) f y /
            ∏ j, (Nat.factorial (alpha j) : ℝ)) * ∏ j, (x j - y j) ^ (alpha j))
          (LNN.cube d) x0) →
          ContinuousWithinAt (fun y : Fin d → ℝ => ∑ alpha ∈ T,
            (LNN.multiDeriv alpha (LNN.cube d) f y /
              ∏ j, (Nat.factorial (alpha j) : ℝ)) * ∏ j, (x j - y j) ^ (alpha j))
            (LNN.cube d) x0 := by
        intro T
        induction T using Finset.induction_on
        · intro _
          have hzero : (fun y : Fin d → ℝ => ∑ alpha ∈ (∅ : Finset (Fin d → ℕ)),
              (LNN.multiDeriv alpha (LNN.cube d) f y /
                ∏ j, (Nat.factorial (alpha j) : ℝ)) * ∏ j, (x j - y j) ^ (alpha j))
              = fun _ => (0 : ℝ) := by
            funext y
            simp
          rw [hzero]
          exact (continuous_const : Continuous fun _ : Fin d → ℝ => (0 : ℝ)).continuousAt.continuousWithinAt
        · rename_i a0 s0 ha ih
          intro hh
          have h1 : ContinuousWithinAt (fun y : Fin d → ℝ =>
              (LNN.multiDeriv a0 (LNN.cube d) f y / ∏ j, (Nat.factorial (a0 j) : ℝ)) *
                ∏ j, (x j - y j) ^ (a0 j)) (LNN.cube d) x0 :=
            hh a0 (Finset.mem_insert_self a0 s0)
          have h2 : ContinuousWithinAt (fun y : Fin d → ℝ => ∑ alpha ∈ s0,
              (LNN.multiDeriv alpha (LNN.cube d) f y /
                ∏ j, (Nat.factorial (alpha j) : ℝ)) * ∏ j, (x j - y j) ^ (alpha j))
              (LNN.cube d) x0 :=
            ih (fun alpha halpha => hh alpha (Finset.mem_insert_of_mem halpha))
          have hsplit : (fun y : Fin d → ℝ => ∑ alpha ∈ insert a0 s0,
              (LNN.multiDeriv alpha (LNN.cube d) f y /
                ∏ j, (Nat.factorial (alpha j) : ℝ)) * ∏ j, (x j - y j) ^ (alpha j))
              = fun y => (LNN.multiDeriv a0 (LNN.cube d) f y /
                  ∏ j, (Nat.factorial (a0 j) : ℝ)) * ∏ j, (x j - y j) ^ (a0 j)
                + ∑ alpha ∈ s0, (LNN.multiDeriv alpha (LNN.cube d) f y /
                  ∏ j, (Nat.factorial (alpha j) : ℝ)) * ∏ j, (x j - y j) ^ (alpha j) := by
            funext y
            exact Finset.sum_insert ha
          rw [hsplit]
          exact h1.add h2
      have hsum := hsum_all Sf hterm
      have hfx : ContinuousWithinAt (fun _ : Fin d → ℝ => f x) (LNN.cube d) x0 :=
        (continuous_const : Continuous fun _ : Fin d → ℝ => f x).continuousAt.continuousWithinAt
      exact (hfx.sub hsum).abs
    exact le_of_tendsto_of_tendsto' (Filter.Tendsto.comp hcontL hwithin)
      (Filter.Tendsto.comp hcontR hwithin) (fun n => hinner (xm n) (hxm_int n))
  refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro B hB f hf x0 hx0 x hx
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · set a : ℝ := |f x - ∑ alpha ∈ (Fintype.piFinset
          (fun _ : Fin d => Finset.range (Nat.ceil s - 1 + 1))).filter
          (fun alpha => (∑ j, alpha j) ≤ Nat.ceil s - 1),
        (LNN.multiDeriv alpha (LNN.cube d) f x0 /
          ∏ j, (Nat.factorial (alpha j) : ℝ)) * ∏ j, (x j - x0 j) ^ (alpha j)| with ha
    rw [← hB0]
    simp only [mul_zero, zero_mul]
    have hkey : ∀ ε : ℝ, 0 < ε → a ≤ max 1 C * ε * (LNN.euclidNorm (x - x0)) ^ s := by
      intro ε hε
      rw [ha]
      have hεf : LNN.holderClass d s ε f := by
        have h0 : LNN.holderClass d s 0 f := hB0.symm ▸ hf
        simp only [LNN.holderClass] at h0 ⊢
        obtain ⟨h1, h2, h3⟩ := h0
        exact ⟨h1, fun w hw => le_trans (h2 w hw) (le_of_lt hε),
          fun w hw y hy z hz hne => le_trans (h3 w hw y hy z hz hne)
            (mul_le_mul_of_nonneg_right (le_of_lt hε) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))⟩
      exact mainpos ε hε f hεf x0 hx0 x hx
    have hlim : Filter.Tendsto (fun n : ℕ =>
        max 1 C * (1 / ((n : ℝ) + 1)) * (LNN.euclidNorm (x - x0)) ^ s) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (h1.const_mul (max 1 C)).mul_const ((LNN.euclidNorm (x - x0)) ^ s)
      simpa using h2
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim ?_
    intro n
    exact hkey _ (by positivity)
  · exact mainpos B hBpos f hf x0 hx0 x hx
  /- @proof-region region.target-node.session.af341d4d55efbb11 end -/

end Statlib.Imported

