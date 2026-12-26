import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3990374534_658fef7a_5e78352f
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_826612841_74274c9e_5a903c0e

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a


open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem mv_polynomial_induction_step_fin_succ_f879a3ab : ∀ (n : ℕ),
    (∀ (A B : DataSpace n),
        (∀ i : Fin n, A i < B i) →
        ∀ (f : DataSpace n → ℝ) (D : Fin n → DataSpace n → ℝ),
          (∀ (i : Fin n) (x : DataSpace n),
            HasDerivAt
              (fun t : ℝ => f (x + t • (Pi.single i (1 : ℝ) : DataSpace n)))
              (D i x) 0) →
          (∀ i : Fin n, Continuous (D i)) →
          ∀ η : ℝ, 0 < η →
            ∃ P : MvPolynomial (Fin n) ℝ,
              ∀ x : DataSpace n,
                (∀ i : Fin n, A i ≤ x i ∧ x i ≤ B i) →
                  |MvPolynomial.eval x P - f x| ≤ η ∧
                    ∀ i : Fin n,
                      |pderiv (fun z : DataSpace n => MvPolynomial.eval z P) x i -
                        D i x| ≤ η) →
    (∀ (A B : DataSpace (n + 1)),
        (∀ i : Fin (n + 1), A i < B i) →
        ∀ (f : DataSpace (n + 1) → ℝ)
          (D : Fin (n + 1) → DataSpace (n + 1) → ℝ),
          (∀ (i : Fin (n + 1)) (x : DataSpace (n + 1)),
            HasDerivAt
              (fun t : ℝ => f (x + t • (Pi.single i (1 : ℝ) : DataSpace (n + 1))))
              (D i x) 0) →
          (∀ i : Fin (n + 1), Continuous (D i)) →
          ∀ η : ℝ, 0 < η →
            ∃ P : MvPolynomial (Fin (n + 1)) ℝ,
              ∀ x : DataSpace (n + 1),
                (∀ i : Fin (n + 1), A i ≤ x i ∧ x i ≤ B i) →
                  |MvPolynomial.eval x P - f x| ≤ η ∧
                    ∀ i : Fin (n + 1),
                      |pderiv (fun z : DataSpace (n + 1) => MvPolynomial.eval z P) x i -
                        D i x| ≤ η) := by
  /- @proof-region region.target-node.session.821eefb24a74766a begin -/
  intro n hH A B hAB f D hfD hDcont η hη
  let j : Fin (n + 1) := Fin.last n
  let a : ℝ := A j
  let b : ℝ := B j
  let L : ℝ := b - a
  have hL : 0 < L := by
    dsimp [L, b, a]
    exact sub_pos.mpr (hAB j)
  let A' : DataSpace n := fun i => A (Fin.castSucc i)
  let B' : DataSpace n := fun i => B (Fin.castSucc i)
  have hAB' : ∀ i : Fin n, A' i < B' i := by
    intro i
    exact hAB (Fin.castSucc i)
  let Box : Set (DataSpace n) := {x | ∀ i : Fin n, A' i ≤ x i ∧ x i ≤ B' i}
  have hcompact : IsCompact Box := by
    dsimp [Box]
    rw [show {x : DataSpace n | ∀ i : Fin n, A' i ≤ x i ∧ x i ≤ B' i} =
        Set.univ.pi (fun i : Fin n => Set.Icc (A' i) (B' i)) by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc]]
    exact isCompact_univ_pi (fun i : Fin n => isCompact_Icc)
  have hne : Box.Nonempty := by
    refine ⟨A', ?_⟩
    intro i
    exact ⟨le_rfl, le_of_lt (hAB' i)⟩
  haveI : CompactSpace ↥Box := isCompact_iff_compactSpace.mp hcompact
  haveI : Nonempty ↥Box := ⟨⟨hne.some, hne.some_mem⟩⟩
  let extend : DataSpace n → ℝ → DataSpace (n + 1) :=
    fun x y i => if h : i.val < n then x ⟨i.val, h⟩ else y
  have extend_castSucc : ∀ (x : DataSpace n) (y : ℝ) (i : Fin n),
      extend x y (Fin.castSucc i) = x i := by
    intro x y i
    simp [extend, i.isLt]
  have extend_last : ∀ (x : DataSpace n) (y : ℝ),
      extend x y (Fin.last n) = y := by
    intro x y
    simp [extend]
  have hf_cont : Continuous f :=
    continuous_of_continuous_coordinate_directional_658fef7a f D hfD hDcont
  let g0 : DataSpace n × ℝ → ℝ :=
    fun p => f (extend p.1 (a + L * p.2))
  have hextend_cont : Continuous (fun p : DataSpace n × ℝ => extend p.1 (a + L * p.2)) := by
    apply continuous_pi
    intro i
    dsimp [extend]
    split_ifs with hi
    · exact ((continuous_apply _).comp continuous_fst).congr (fun p => rfl)
    · exact (continuous_const.add (continuous_const.mul (continuous_snd))).congr (fun p => rfl)
  have hg0_cont : Continuous g0 := hf_cont.comp hextend_cont
  have poly_differentiable : ∀ {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : DataSpace d),
      DifferentiableAt ℝ (fun z : DataSpace d => MvPolynomial.eval z P) x := by
    intro d P
    let motive : MvPolynomial (Fin d) ℝ → Prop :=
      fun P => ∀ x : DataSpace d, DifferentiableAt ℝ (fun z : DataSpace d => MvPolynomial.eval z P) x
    change motive P
    refine MvPolynomial.induction_on P ?_ ?_ ?_
    · intro a x
      simpa [MvPolynomial.eval_C] using (differentiableAt_const (c := a))
    · intro p q hp hq x
      simpa [MvPolynomial.eval_add] using (hp x).add (hq x)
    · intro p j hp x
      have hcoord : DifferentiableAt ℝ (fun z : DataSpace d => z j) x := by
        fun_prop
      simpa [MvPolynomial.eval_mul, MvPolynomial.eval_X] using (hp x).mul hcoord
  have poly_pderiv_eq_line : ∀ {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : DataSpace d) (i : Fin d),
      pderiv (fun z : DataSpace d => MvPolynomial.eval z P) x i =
        deriv (fun t : ℝ => MvPolynomial.eval
          (x + t • (Pi.single i (1 : ℝ) : DataSpace d)) P) 0 := by
    intro d P x i
    have hF : HasFDerivAt (fun z : DataSpace d => MvPolynomial.eval z P)
        (fderiv ℝ (fun z : DataSpace d => MvPolynomial.eval z P) x) x :=
      (poly_differentiable P x).hasFDerivAt
    have hline := hF.hasLineDerivAt (Pi.single i (1 : ℝ) : DataSpace d)
    exact (hline.deriv).symm
  have extend_add_last : ∀ (x : DataSpace n) (y u : ℝ),
      extend x (y + u) =
        extend x y + u • (Pi.single (Fin.last n) (1 : ℝ) : DataSpace (n + 1)) := by
    intro x y u
    funext k
    refine Fin.lastCases ?_ ?_ k
    · simp [extend_last, Pi.single_apply]
    · intro i
      simp [extend_castSucc, Pi.single_apply]
  have extend_add_first : ∀ (x : DataSpace n) (y t : ℝ) (i : Fin n),
      extend (x + t • (Pi.single i (1 : ℝ) : DataSpace n)) y =
        extend x y + t • (Pi.single (Fin.castSucc i) (1 : ℝ) : DataSpace (n + 1)) := by
    intro x y t i
    funext k
    refine Fin.lastCases ?_ ?_ k
    · simp [extend_last, Pi.single_apply]
    · intro l
      simp [extend_castSucc, Pi.single_apply]
  let g : ↥Box × ℝ → ℝ := fun p => g0 (p.1.val, p.2)
  have hg_cont : Continuous g := by
    dsimp [g]
    fun_prop
  have hg_slice_hasDeriv : ∀ (x : ↥Box) (t : ℝ),
      HasDerivAt (fun s : ℝ => g (x, s))
        (L * D (Fin.last n) (extend x.val (a + L * t))) t := by
    intro x t
    let z : DataSpace (n + 1) := extend x.val (a + L * t)
    have hbase : HasDerivAt (fun u : ℝ => f (z + u • (Pi.single (Fin.last n) (1 : ℝ) : DataSpace (n + 1))))
        (D (Fin.last n) z) 0 := hfD (Fin.last n) z
    have hbase' : HasDerivAt (fun u : ℝ => f (z + u • (Pi.single (Fin.last n) (1 : ℝ) : DataSpace (n + 1))))
        (D (Fin.last n) z) (L * (t - t)) := by
      simpa using hbase
    have hlin : HasDerivAt (fun s : ℝ => L * (s - t)) L t := by
      have h1 : HasDerivAt (fun s : ℝ => s - t) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t
      simpa using h1.const_mul L
    have hcomp := hbase'.comp t hlin
    have harg : ∀ s : ℝ, z + (L * (s - t)) •
        (Pi.single (Fin.last n) (1 : ℝ) : DataSpace (n + 1)) =
        extend x.val (a + L * s) := by
      intro s
      dsimp [z]
      rw [← extend_add_last x.val (a + L * t) (L * (s - t))]
      congr 1
      ring
    have hfun : (fun s : ℝ => f (z + (L * (s - t)) •
        (Pi.single (Fin.last n) (1 : ℝ) : DataSpace (n + 1)))) =
        (fun s : ℝ => g (x, s)) := by
      funext s
      rw [harg s]
    change HasDerivAt (fun s : ℝ => f (z + (L * (s - t)) •
        (Pi.single (Fin.last n) (1 : ℝ) : DataSpace (n + 1))))
        (D (Fin.last n) z * L) t at hcomp
    rw [hfun] at hcomp
    simpa [z, mul_comm] using hcomp
  have hg_diff : ∀ (x : ↥Box) (t : ℝ),
      DifferentiableAt ℝ (fun s : ℝ => g (x, s)) t := by
    intro x t
    exact (hg_slice_hasDeriv x t).differentiableAt
  have hderiv_cont : Continuous (fun p : ↥Box × ℝ =>
      deriv (fun s : ℝ => g (p.1, s)) p.2) := by
    have hpair_cont : Continuous (fun p : ↥Box × ℝ =>
        (p.1.val, p.2)) := by
      fun_prop
    have hExtCont : Continuous (fun p : ↥Box × ℝ =>
        extend p.1.val (a + L * p.2)) := by
      simpa only [Function.comp_def] using hextend_cont.comp hpair_cont
    have hDcont' : Continuous (fun p : ↥Box × ℝ =>
        D (Fin.last n) (extend p.1.val (a + L * p.2))) := by
      simpa only [Function.comp_def] using (hDcont (Fin.last n)).comp hExtCont
    have hfun : (fun p : ↥Box × ℝ => deriv (fun s : ℝ => g (p.1, s)) p.2) =
        (fun p : ↥Box × ℝ => L * D (Fin.last n)
          (extend p.1.val (a + L * p.2))) := by
      funext p
      exact (hg_slice_hasDeriv p.1 p.2).deriv
    rw [hfun]
    exact continuous_const.mul hDcont'
  let τ : ℝ := min (η / 3) (L * η / 3)
  have hτpos : 0 < τ := by
    dsimp [τ]
    exact lt_min (div_pos hη (by norm_num)) (div_pos (mul_pos hL hη) (by norm_num))
  have hτ_left : τ ≤ η / 3 := min_le_left _ _
  have hτ_right : τ ≤ L * η / 3 := min_le_right _ _
  let w : ℕ → ℕ → ℝ → ℝ := fun m k t =>
    (Nat.choose m k : ℝ) * t ^ k * (1 - t) ^ (m - k)
  let hcoeff : Fin n → ↥Box × ℝ → ℝ := fun i p =>
    D (Fin.castSucc i) (extend p.1.val (a + L * p.2))
  have hcoeff_cont : ∀ i : Fin n, Continuous (hcoeff i) := by
    intro i
    dsimp [hcoeff]
    have hpair_cont : Continuous (fun p : ↥Box × ℝ => (p.1.val, p.2)) := by
      fun_prop
    have hExtCont : Continuous (fun p : ↥Box × ℝ =>
        extend p.1.val (a + L * p.2)) := by
      simpa only [Function.comp_def] using hextend_cont.comp hpair_cont
    simpa only [Function.comp_def] using (hDcont (Fin.castSucc i)).comp hExtCont
  have hw_nonneg : ∀ (m k : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ w m k t := by
    intro m k t ht0 ht1
    dsimp [w]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _))
      (pow_nonneg (by linarith) _)
  have hw_sum : ∀ (m : ℕ) (t : ℝ), ∑ k ∈ Finset.range (m + 1), w m k t = 1 := by
    intro m t
    have h := add_pow t (1 - t) m
    rw [show t + (1 - t) = 1 by ring, one_pow] at h
    calc
      ∑ k ∈ Finset.range (m + 1), w m k t =
          ∑ k ∈ Finset.range (m + 1), t ^ k * (1 - t) ^ (m - k) * (Nat.choose m k : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        dsimp [w]
        ring
      _ = 1 := h.symm
  have hw_second : ∀ m : ℕ, 0 < m → ∀ t : ℝ,
      ∑ k ∈ Finset.range (m + 1), w m k t * ((k : ℝ) / (m : ℝ) - t) ^ 2 =
        t * (1 - t) / (m : ℝ) := by
    intro m hm t
    have hvar := congrArg (Polynomial.eval t) (bernsteinPolynomial.variance ℝ m)
    simp [bernsteinPolynomial, w, Polynomial.eval_finset_sum, nsmul_eq_mul] at hvar
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    calc
      ∑ k ∈ Finset.range (m + 1), w m k t * ((k : ℝ) / (m : ℝ) - t) ^ 2 =
          ∑ k ∈ Finset.range (m + 1),
            (1 / (m : ℝ)) ^ 2 * (((m : ℝ) * t - (k : ℝ)) ^ 2 * w m k t) := by
        apply Finset.sum_congr rfl
        intro k hk
        field_simp [hmpos.ne']
        ring
      _ = (1 / (m : ℝ)) ^ 2 *
          ∑ k ∈ Finset.range (m + 1),
            (((m : ℝ) * t - (k : ℝ)) ^ 2 * w m k t) := by
        rw [Finset.mul_sum]
      _ = (1 / (m : ℝ)) ^ 2 * ((m : ℝ) * t * (1 - t)) := by
        rw [hvar]
      _ = t * (1 - t) / (m : ℝ) := by
        field_simp [hmpos.ne']
  have hcoeff_avg_converges : ∀ i : Fin n, ∀ θ : ℝ, 0 < θ →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ m : ℕ, N ≤ m →
        ∀ x : ↥Box, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |(∑ k ∈ Finset.range (m + 1),
              hcoeff i (x, (k : ℝ) / (m : ℝ)) * w m k t) - hcoeff i (x, t)| ≤ θ := by
    intro i θ hθ
    let S : Set (↥Box × ℝ) := Set.univ ×ˢ Set.Icc (0 : ℝ) 1
    have hScompact : IsCompact S := by
      dsimp [S]
      exact isCompact_univ.prod isCompact_Icc
    haveI : CompactSpace ↥S := isCompact_iff_compactSpace.mp hScompact
    have hcontS : Continuous (fun p : ↥S => hcoeff i (p.1 : ↥Box × ℝ)) := by
      simpa only [Function.comp_def] using (hcoeff_cont i).comp continuous_subtype_val
    obtain ⟨C, hC⟩ := hScompact.exists_bound_of_continuousOn (hcoeff_cont i).continuousOn
    have hCnn : 0 ≤ C := by
      let x0 : ↥Box := ⟨hne.some, hne.some_mem⟩
      have hp0 : (x0, (0 : ℝ)) ∈ S := by simp [S]
      have h0 := hC (x0, (0 : ℝ)) hp0
      rw [Real.norm_eq_abs] at h0
      exact le_trans (abs_nonneg _) h0
    have huc := CompactSpace.uniformContinuous_of_continuous hcontS
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨δ, hδpos, hδ⟩ := huc (θ / 2) (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * C / (δ ^ 2 * θ))
    refine ⟨max 1 n, by omega, ?_⟩
    intro m hm x t ht
    have hm0 : 0 < m := lt_of_lt_of_le (by omega : 0 < max 1 n) hm
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm0
    have hδne : δ ≠ 0 := ne_of_gt hδpos
    have hδ2pos : 0 < δ ^ 2 := sq_pos_of_pos hδpos
    have hthpos : 0 < θ / 2 := by linarith
    have hCtwo_nn : 0 ≤ 2 * C := by linarith
    have hRm : 4 * C / (δ ^ 2 * θ) < (m : ℝ) := by
      exact lt_of_lt_of_le hn (Nat.cast_le.mpr (le_trans (le_max_right 1 n) hm))
    have hfarWeight : 2 * C / (δ ^ 2 * (m : ℝ)) ≤ θ / 2 := by
      have hprodpos : 0 < δ ^ 2 * θ := mul_pos hδ2pos hθ
      have hδθpos : 0 < δ ^ 2 * (m : ℝ) := mul_pos hδ2pos hmpos
      rw [div_le_iff₀ hδθpos]
      have hmul : 4 * C < (m : ℝ) * (δ ^ 2 * θ) := by
        have := (div_lt_iff₀ hprodpos).mp hRm
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      nlinarith
    let sk : ℕ → ℝ := fun k => (k : ℝ) / (m : ℝ)
    have hsum_diff : (∑ k ∈ Finset.range (m + 1),
          hcoeff i (x, sk k) * w m k t) - hcoeff i (x, t) =
        ∑ k ∈ Finset.range (m + 1),
          (hcoeff i (x, sk k) - hcoeff i (x, t)) * w m k t := by
      calc
        (∑ k ∈ Finset.range (m + 1), hcoeff i (x, sk k) * w m k t) -
            hcoeff i (x, t) =
            (∑ k ∈ Finset.range (m + 1), hcoeff i (x, sk k) * w m k t) -
              hcoeff i (x, t) * (∑ k ∈ Finset.range (m + 1), w m k t) := by
              rw [hw_sum m t, mul_one]
        _ = (∑ k ∈ Finset.range (m + 1), hcoeff i (x, sk k) * w m k t) -
              (∑ k ∈ Finset.range (m + 1), hcoeff i (x, t) * w m k t) := by
              rw [Finset.mul_sum]
        _ = ∑ k ∈ Finset.range (m + 1),
              (hcoeff i (x, sk k) * w m k t - hcoeff i (x, t) * w m k t) := by
              rw [Finset.sum_sub_distrib]
        _ = ∑ k ∈ Finset.range (m + 1),
              (hcoeff i (x, sk k) - hcoeff i (x, t)) * w m k t := by
              apply Finset.sum_congr rfl
              intro k hk
              ring
    have hc_nn : 0 ≤ 2 * C / δ ^ 2 :=
      div_nonneg hCtwo_nn (le_of_lt hδ2pos)
    have hpoint : ∀ k ∈ Finset.range (m + 1),
        |hcoeff i (x, sk k) - hcoeff i (x, t)| ≤
          θ / 2 + (2 * C / δ ^ 2) * (sk k - t) ^ 2 := by
      intro k hk
      have hk_le_m : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hknonneg : 0 ≤ sk k := by
        dsimp [sk]
        exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hmpos)
      have hk_le_one : sk k ≤ 1 := by
        dsimp [sk]
        rw [div_le_one hmpos]
        exact_mod_cast hk_le_m
      have hmemk : (x, sk k) ∈ S := by simp [S, hknonneg, hk_le_one]
      have hmemt : (x, t) ∈ S := by simp [S, ht]
      let pk : ↥S := ⟨(x, sk k), hmemk⟩
      let pt : ↥S := ⟨(x, t), hmemt⟩
      have hdist_eq : dist pk pt = |sk k - t| := by
        simp [pk, pt, Subtype.dist_eq, Real.dist_eq]
      by_cases hsmall : |sk k - t| < δ
      · have hclose := hδ (a := pk) (b := pt) (by rw [hdist_eq]; exact hsmall)
        have hclose_abs : |hcoeff i (x, sk k) - hcoeff i (x, t)| < θ / 2 := by
          simpa [pk, pt, Real.dist_eq] using hclose
        have hnonneg : 0 ≤ (2 * C / δ ^ 2) * (sk k - t) ^ 2 :=
          mul_nonneg hc_nn (sq_nonneg _)
        linarith [le_of_lt hclose_abs, hnonneg]
      · have hge : δ ≤ |sk k - t| := le_of_not_gt hsmall
        have hCk : |hcoeff i (x, sk k)| ≤ C := by
          have := hC (x, sk k) hmemk
          simpa [Real.norm_eq_abs] using this
        have hCt : |hcoeff i (x, t)| ≤ C := by
          have := hC (x, t) hmemt
          simpa [Real.norm_eq_abs] using this
        have hdiffle : |hcoeff i (x, sk k) - hcoeff i (x, t)| ≤ 2 * C := by
          calc |hcoeff i (x, sk k) - hcoeff i (x, t)|
              ≤ |hcoeff i (x, sk k)| + |hcoeff i (x, t)| := abs_sub _ _
            _ ≤ C + C := add_le_add hCk hCt
            _ = 2 * C := by ring
        have hsq_ge : δ ^ 2 ≤ (sk k - t) ^ 2 := by
          have hmm := mul_self_le_mul_self (le_of_lt hδpos) hge
          simpa [pow_two, sq_abs] using hmm
        have hcoefge : 2 * C ≤ (2 * C / δ ^ 2) * (sk k - t) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hsq_ge hc_nn
          have hleft : (2 * C / δ ^ 2) * δ ^ 2 = 2 * C := by
            field_simp [hδne]
          simpa [hleft] using hmul
        have htheta_nn : 0 ≤ θ / 2 := le_of_lt hthpos
        linarith [hdiffle, hcoefge, htheta_nn]
    have hsum_abs_le : |∑ k ∈ Finset.range (m + 1),
          (hcoeff i (x, sk k) - hcoeff i (x, t)) * w m k t| ≤
        ∑ k ∈ Finset.range (m + 1),
          |hcoeff i (x, sk k) - hcoeff i (x, t)| * w m k t := by
      calc
        |∑ k ∈ Finset.range (m + 1),
            (hcoeff i (x, sk k) - hcoeff i (x, t)) * w m k t|
            ≤ ∑ k ∈ Finset.range (m + 1),
                |(hcoeff i (x, sk k) - hcoeff i (x, t)) * w m k t| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (m + 1),
              |hcoeff i (x, sk k) - hcoeff i (x, t)| * w m k t := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [abs_mul, abs_of_nonneg (hw_nonneg m k t ht.1 ht.2)]
    have hsum_le2 : (∑ k ∈ Finset.range (m + 1),
          |hcoeff i (x, sk k) - hcoeff i (x, t)| * w m k t) ≤
        ∑ k ∈ Finset.range (m + 1),
          (θ / 2 + (2 * C / δ ^ 2) * (sk k - t) ^ 2) * w m k t := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (hpoint k hk) (hw_nonneg m k t ht.1 ht.2)
    have hsum_expand : (∑ k ∈ Finset.range (m + 1),
          (θ / 2 + (2 * C / δ ^ 2) * (sk k - t) ^ 2) * w m k t) =
        θ / 2 * (∑ k ∈ Finset.range (m + 1), w m k t) +
          (2 * C / δ ^ 2) *
            ∑ k ∈ Finset.range (m + 1), (sk k - t) ^ 2 * w m k t := by
      calc
        ∑ k ∈ Finset.range (m + 1),
            (θ / 2 + (2 * C / δ ^ 2) * (sk k - t) ^ 2) * w m k t =
          ∑ k ∈ Finset.range (m + 1),
            ((θ / 2) * w m k t +
              (2 * C / δ ^ 2) * ((sk k - t) ^ 2 * w m k t)) := by
              apply Finset.sum_congr rfl
              intro k hk
              ring
        _ = (∑ k ∈ Finset.range (m + 1), (θ / 2) * w m k t) +
              (∑ k ∈ Finset.range (m + 1),
                (2 * C / δ ^ 2) * ((sk k - t) ^ 2 * w m k t)) := by
              rw [Finset.sum_add_distrib]
        _ = θ / 2 * (∑ k ∈ Finset.range (m + 1), w m k t) +
              (2 * C / δ ^ 2) *
                ∑ k ∈ Finset.range (m + 1), (sk k - t) ^ 2 * w m k t := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hsecond : ∑ k ∈ Finset.range (m + 1),
        (sk k - t) ^ 2 * w m k t = t * (1 - t) / (m : ℝ) := by
      calc
        ∑ k ∈ Finset.range (m + 1), (sk k - t) ^ 2 * w m k t =
            ∑ k ∈ Finset.range (m + 1),
              w m k t * ((k : ℝ) / (m : ℝ) - t) ^ 2 := by
              apply Finset.sum_congr rfl
              intro k hk
              dsimp [sk]
              ring
        _ = t * (1 - t) / (m : ℝ) := hw_second m hm0 t
    have htprod_le : t * (1 - t) ≤ 1 := by
      nlinarith [ht.1, ht.2, sq_nonneg t]
    have hdivle : t * (1 - t) / (m : ℝ) ≤ 1 / (m : ℝ) := by
      gcongr
    rw [hsum_diff]
    calc
      |∑ k ∈ Finset.range (m + 1),
          (hcoeff i (x, sk k) - hcoeff i (x, t)) * w m k t|
          ≤ ∑ k ∈ Finset.range (m + 1),
              |hcoeff i (x, sk k) - hcoeff i (x, t)| * w m k t := hsum_abs_le
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            (θ / 2 + (2 * C / δ ^ 2) * (sk k - t) ^ 2) * w m k t := hsum_le2
      _ = θ / 2 * (∑ k ∈ Finset.range (m + 1), w m k t) +
            (2 * C / δ ^ 2) *
              ∑ k ∈ Finset.range (m + 1), (sk k - t) ^ 2 * w m k t :=
            hsum_expand
      _ = θ / 2 * 1 + (2 * C / δ ^ 2) * (t * (1 - t) / (m : ℝ)) := by
            rw [hw_sum m t, hsecond]
      _ ≤ θ / 2 * 1 + (2 * C / δ ^ 2) * (1 / (m : ℝ)) := by
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdivle hc_nn)
      _ = θ / 2 + 2 * C / (δ ^ 2 * (m : ℝ)) := by
            field_simp [hmpos.ne', hδne]
      _ ≤ θ / 2 + θ / 2 := add_le_add le_rfl hfarWeight
      _ = θ := by ring
  have hright_deriv_zero : ∀ (F : ℝ → ℝ) (a d : ℝ),
      0 < d → HasDerivAt F a 0 → (∀ s : ℝ, 0 ≤ s → s < d → F s = F 0) → a = 0 := by
    intro F a d hd hF hEq
    let S : Set ℝ := Set.Ioi 0
    have huniq : UniqueDiffWithinAt ℝ S 0 := by
      dsimp [S]
      exact uniqueDiffWithinAt_Ioi 0
    have hFw : HasDerivWithinAt F a S 0 := hF.hasDerivWithinAt
    have hconst0 : HasDerivAt (fun _ : ℝ => F 0) (0 : ℝ) 0 := by
      simpa using hasDerivAt_const (x := (0 : ℝ)) (c := F 0)
    have hconstw : HasDerivWithinAt (fun _ : ℝ => F 0) 0 S 0 := hconst0.hasDerivWithinAt
    have hev : F =ᶠ[nhdsWithin (0 : ℝ) S] (fun _ : ℝ => F 0) := by
      have hlt : ∀ᶠ s in nhdsWithin (0 : ℝ) S, s < d :=
        Filter.mem_of_superset (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hd))
          (fun s hs => hs)
      have hpos : ∀ᶠ s in nhdsWithin (0 : ℝ) S, 0 < s := self_mem_nhdsWithin
      filter_upwards [hlt, hpos] with s hsd hs0
      exact hEq s (le_of_lt hs0) hsd
    have hFw0 : HasDerivWithinAt F 0 S 0 := hconstw.congr_of_eventuallyEq hev rfl
    calc
      a = derivWithin F S 0 := (hFw.derivWithin huniq).symm
      _ = 0 := by rw [hFw0.derivWithin huniq]
  have hg0_x_hasDeriv : ∀ (x : DataSpace n) (y : ℝ) (i : Fin n),
      HasDerivAt (fun s : ℝ => g0 (x + s • (Pi.single i (1 : ℝ) : DataSpace n), y))
        (D (Fin.castSucc i) (extend x (a + L * y))) 0 := by
    intro x y i
    let z : DataSpace (n + 1) := extend x (a + L * y)
    have h0 := hfD (Fin.castSucc i) z
    have hfun : (fun s : ℝ => g0 (x + s • (Pi.single i (1 : ℝ) : DataSpace n), y)) =
        (fun s : ℝ => f (z + s • (Pi.single (Fin.castSucc i) (1 : ℝ) : DataSpace (n + 1)))) := by
      funext s
      dsimp [g0, z]
      rw [extend_add_first]
    rw [hfun]
    exact h0
  let Cfull : ℕ → DataSpace n → ℝ → ℝ := fun m x y =>
    ∑ k ∈ Finset.range (m + 1), g0 (x, (k : ℝ) / (m : ℝ)) * w m k y
  have hCfull_x : ∀ (m : ℕ), 0 < m → ∀ (x : DataSpace n) (y : ℝ) (i : Fin n),
      HasDerivAt (fun s : ℝ => Cfull m
          (x + s • (Pi.single i (1 : ℝ) : DataSpace n)) y)
        (∑ k ∈ Finset.range (m + 1),
          D (Fin.castSucc i) (extend x (a + L * ((k : ℝ) / (m : ℝ)))) * w m k y) 0 := by
    intro m hm x y i
    dsimp [Cfull]
    apply HasDerivAt.fun_sum
    intro k hk
    exact (hg0_x_hasDeriv x ((k : ℝ) / (m : ℝ)) i).mul_const (w m k y)
  have hExact_avg : ∀ (m : ℕ), 0 < m →
      (∀ xBox : ↥Box, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Cfull m xBox.val t = g0 (xBox.val, t)) →
      ∀ i : Fin n, ∀ xBox : ↥Box, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(∑ k ∈ Finset.range (m + 1),
            hcoeff i (xBox, (k : ℝ) / (m : ℝ)) * w m k t) - hcoeff i (xBox, t)| ≤ η / 3 := by
    intro m hm hEq i xBox t ht
    let x := xBox.val
    have hsum_eq : (∑ k ∈ Finset.range (m + 1),
          hcoeff i (xBox, (k : ℝ) / (m : ℝ)) * w m k t) =
        ∑ k ∈ Finset.range (m + 1),
          D (Fin.castSucc i) (extend x (a + L * ((k : ℝ) / (m : ℝ)))) * w m k t := by
      rfl
    let σ : ℝ := if x i < B' i then 1 else -1
    let dx : ℝ := if x i < B' i then B' i - x i else x i - A' i
    have hdxpos : 0 < dx := by
      dsimp [dx]
      split_ifs with hlt
      · exact sub_pos.mpr hlt
      · have hle := (xBox.property i).2
        have heq : x i = B' i := le_antisymm hle (le_of_not_gt hlt)
        rw [heq]
        linarith [hAB' i]
    have hσne : σ ≠ 0 := by
      dsimp [σ]
      split_ifs <;> norm_num
    let xs : ℝ → DataSpace n := fun s =>
      x + (σ * s) • (Pi.single i (1 : ℝ) : DataSpace n)
    have hstay : ∀ s : ℝ, 0 ≤ s → s < dx →
        ∀ j : Fin n, A' j ≤ xs s j ∧ xs s j ≤ B' j := by
      intro s hs0 hsdx j
      by_cases hji : j = i
      · subst j
        have hxs_val : xs s i = x i + σ * s := by
          dsimp [xs]
          simp
        rw [hxs_val]
        have hbase := xBox.property i
        by_cases hlt : x i < B' i
        · have hσ : σ = 1 := by dsimp [σ]; rw [if_pos hlt]
          have hdx : dx = B' i - x i := by dsimp [dx]; rw [if_pos hlt]
          rw [hσ]
          constructor <;> linarith [hbase.1, hbase.2, hs0, hsdx]
        · have hle := hbase.2
          have heq : x i = B' i := le_antisymm hle (le_of_not_gt hlt)
          have hσ : σ = -1 := by dsimp [σ]; rw [if_neg hlt]
          have hdx : dx = x i - A' i := by dsimp [dx]; rw [if_neg hlt]
          rw [hσ]
          constructor <;> linarith [hbase.1, hbase.2, heq, hAB' i, hs0, hsdx]
      · have hxsj : xs s j = x j := by
          dsimp [xs]
          simp [Pi.single_apply, hji, Ne.symm hji]
        rw [hxsj]
        exact xBox.property j
    let F : ℝ → ℝ := fun s => Cfull m (xs s) t - g0 (xs s, t)
    have hlin : HasDerivAt (fun s : ℝ => σ * s) σ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul σ
    have hC0 : HasDerivAt (fun q : ℝ => Cfull m
        (x + q • (Pi.single i (1 : ℝ) : DataSpace n)) t)
        (∑ k ∈ Finset.range (m + 1),
          D (Fin.castSucc i) (extend x (a + L * ((k : ℝ) / (m : ℝ)))) * w m k t) 0 :=
      hCfull_x m hm x t i
    have hCq : HasDerivAt (fun q : ℝ => Cfull m
        (x + q • (Pi.single i (1 : ℝ) : DataSpace n)) t)
        (∑ k ∈ Finset.range (m + 1),
          D (Fin.castSucc i) (extend x (a + L * ((k : ℝ) / (m : ℝ)))) * w m k t) (σ * 0) := by
      simpa using hC0
    have hCcomp := hCq.comp 0 hlin
    have hG0 : HasDerivAt (fun q : ℝ => g0
        (x + q • (Pi.single i (1 : ℝ) : DataSpace n), t))
        (D (Fin.castSucc i) (extend x (a + L * t))) 0 := hg0_x_hasDeriv x t i
    have hGq : HasDerivAt (fun q : ℝ => g0
        (x + q • (Pi.single i (1 : ℝ) : DataSpace n), t))
        (D (Fin.castSucc i) (extend x (a + L * t))) (σ * 0) := by
      simpa using hG0
    have hGcomp := hGq.comp 0 hlin
    have hFderiv_raw := hCcomp.sub hGcomp
    have hFderiv : HasDerivAt F
        ((∑ k ∈ Finset.range (m + 1),
            D (Fin.castSucc i) (extend x (a + L * ((k : ℝ) / (m : ℝ)))) * w m k t) * σ -
          D (Fin.castSucc i) (extend x (a + L * t)) * σ) 0 := by
      simpa [F, xs, Function.comp_def] using hFderiv_raw
    have hF0 : F 0 = 0 := by
      have hxs0 : xs 0 = x := by dsimp [xs]; simp
      dsimp [F]
      rw [hxs0, hEq xBox t ht]
      ring
    have hEq_s : ∀ s : ℝ, 0 ≤ s → s < dx → F s = F 0 := by
      intro s hs0 hsdx
      have hmem := hstay s hs0 hsdx
      have hFs : F s = 0 := by
        dsimp [F]
        exact sub_eq_zero.mpr (hEq ⟨xs s, hmem⟩ t ht)
      rw [hFs, hF0]
    have hzero := hright_deriv_zero F _ dx hdxpos hFderiv hEq_s
    have hdiffmul : ((∑ k ∈ Finset.range (m + 1),
          D (Fin.castSucc i) (extend x (a + L * ((k : ℝ) / (m : ℝ)))) * w m k t) -
        D (Fin.castSucc i) (extend x (a + L * t))) * σ = 0 := by
      simpa [sub_mul] using hzero
    have hdiff0 : (∑ k ∈ Finset.range (m + 1),
          D (Fin.castSucc i) (extend x (a + L * ((k : ℝ) / (m : ℝ)))) * w m k t) -
        D (Fin.castSucc i) (extend x (a + L * t)) = 0 :=
      (mul_eq_zero.mp hdiffmul).resolve_right hσne
    rw [hsum_eq]
    have hcoeff_t : hcoeff i (xBox, t) =
        D (Fin.castSucc i) (extend x (a + L * t)) := rfl
    rw [hcoeff_t]
    rw [hdiff0, abs_zero]
    exact le_of_lt (div_pos hη (by norm_num))
  have hsel : ∃ M : ℕ, 1 ≤ M ∧
      (∀ x : ↥Box, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(∑ k ∈ Finset.range (M + 1), g (x, (k : ℝ) / (M : ℝ)) * w M k t) -
          g (x, t)| ≤ τ ∧
        |deriv (fun s : ℝ => ∑ k ∈ Finset.range (M + 1),
            g (x, (k : ℝ) / (M : ℝ)) * w M k s) t -
          deriv (fun s : ℝ => g (x, s)) t| ≤ τ) ∧
      (∀ i : Fin n, ∀ x : ↥Box, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(∑ k ∈ Finset.range (M + 1),
            hcoeff i (x, (k : ℝ) / (M : ℝ)) * w M k t) - hcoeff i (x, t)| ≤ η / 3) := by
    let Good : ℕ → ℝ → Prop := fun m ε =>
      ∀ x : ↥Box, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(∑ k ∈ Finset.range (m + 1), g (x, (k : ℝ) / (m : ℝ)) * w m k t) -
          g (x, t)| ≤ ε ∧
        |deriv (fun s : ℝ => ∑ k ∈ Finset.range (m + 1),
            g (x, (k : ℝ) / (m : ℝ)) * w m k s) t -
          deriv (fun s : ℝ => g (x, s)) t| ≤ ε
    let Exact : ℕ → Prop := fun m =>
      (∀ x : ↥Box, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Cfull m x.val t = g0 (x.val, t)) ∧
      (∀ x : ↥Box, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        deriv (fun s : ℝ => Cfull m x.val s) t =
          deriv (fun s : ℝ => g0 (x.val, s)) t)
    have hbern_all : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 1 ≤ m ∧ Good m ε := by
      intro ε hε
      obtain ⟨m, hm1, hm⟩ :=
        uniform_bernstein_c1_on_unit_interval_74274c9e g hg_cont.continuousOn
          (fun x t ht => hg_diff x t) hderiv_cont.continuousOn ε hε
      refine ⟨m, hm1, ?_⟩
      intro x t ht
      have hx := hm x t ht
      simpa [Good, w, mul_assoc, mul_comm, mul_left_comm] using hx
    have hExact_good : ∀ m : ℕ, Exact m → Good m τ := by
      intro m hm
      intro x t ht
      have hv : |(∑ k ∈ Finset.range (m + 1),
            g (x, (k : ℝ) / (m : ℝ)) * w m k t) - g (x, t)| ≤ τ := by
        have h0 : (∑ k ∈ Finset.range (m + 1),
              g (x, (k : ℝ) / (m : ℝ)) * w m k t) - g (x, t) = 0 := by
          dsimp [g, Cfull]
          have h1 := hm.1 x t ht
          rw [← h1]
          ring
        rw [h0, abs_zero]
        exact le_of_lt hτpos
      have hd : |deriv (fun s : ℝ => ∑ k ∈ Finset.range (m + 1),
            g (x, (k : ℝ) / (m : ℝ)) * w m k s) t -
          deriv (fun s : ℝ => g (x, s)) t| ≤ τ := by
        have h0 : deriv (fun s : ℝ => ∑ k ∈ Finset.range (m + 1),
              g (x, (k : ℝ) / (m : ℝ)) * w m k s) t -
            deriv (fun s : ℝ => g (x, s)) t = 0 := by
          dsimp [g, Cfull]
          have h1 := hm.2 x t ht
          rw [← h1]
          ring
        rw [h0, abs_zero]
        exact le_of_lt hτpos
      exact ⟨hv, hd⟩
    let Nis : Fin n → ℕ := fun i =>
      Classical.choose (hcoeff_avg_converges i (η / 3) (by linarith))
    have hNi : ∀ i : Fin n, 1 ≤ Nis i ∧ ∀ m : ℕ, Nis i ≤ m →
        ∀ x : ↥Box, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |(∑ k ∈ Finset.range (m + 1),
              hcoeff i (x, (k : ℝ) / (m : ℝ)) * w m k t) - hcoeff i (x, t)| ≤ η / 3 :=
      fun i => Classical.choose_spec (hcoeff_avg_converges i (η / 3) (by linarith))
    let Navg : ℕ := 1 + ∑ i : Fin n, Nis i
    have hNavg1 : 1 ≤ Navg := by dsimp [Navg]; omega
    have hNi_le_Navg : ∀ i : Fin n, Nis i ≤ Navg := by
      intro i
      have hsum := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (Nis j))
        (Finset.mem_univ i)
      dsimp [Navg]
      omega
    have hAvg_large : ∀ m : ℕ, Navg ≤ m → ∀ i : Fin n, ∀ x : ↥Box,
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |(∑ k ∈ Finset.range (m + 1),
              hcoeff i (x, (k : ℝ) / (m : ℝ)) * w m k t) - hcoeff i (x, t)| ≤ η / 3 := by
      intro m hm i x t ht
      exact (hNi i).2 m (le_trans (hNi_le_Navg i) hm) x t ht
    by_cases hNavg_eq : Navg = 1
    · obtain ⟨m, hm1, hGood⟩ := hbern_all τ hτpos
      refine ⟨m, hm1, ?_, ?_⟩
      · simpa [Good] using hGood
      · exact hAvg_large m (by omega)
    · have hNavg_ge2 : 2 ≤ Navg := by omega
      by_cases hsucc : ∃ m : ℕ, 1 ≤ m ∧ Good m τ ∧ (Navg ≤ m ∨ Exact m)
      · rcases hsucc with ⟨m, hm1, hGood, hbig | hExact⟩
        · refine ⟨m, hm1, ?_, ?_⟩
          · simpa [Good] using hGood
          · exact hAvg_large m hbig
        · refine ⟨m, hm1, ?_, ?_⟩
          · simpa [Good] using hGood
          · intro i x t ht
            exact hExact_avg m (by omega) hExact.1 i x t ht
      · exfalso
        let Sfin : Finset ℕ := Finset.Icc 1 (Navg - 1)
        have hSne : Sfin.Nonempty := by
          refine ⟨1, ?_⟩
          dsimp [Sfin]
          rw [Finset.mem_Icc]
          omega
        have hWit : ∀ m ∈ Sfin, ∃ δ : ℝ, 0 < δ ∧
            ((∃ x : ↥Box, ∃ t ∈ Set.Icc (0 : ℝ) 1,
                δ = |Cfull m x.val t - g0 (x.val, t)|) ∨
              (∃ x : ↥Box, ∃ t ∈ Set.Icc (0 : ℝ) 1,
                δ = |deriv (fun s : ℝ => Cfull m x.val s) t -
                  deriv (fun s : ℝ => g0 (x.val, s)) t|)) := by
          intro m hmS
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmS).1
          have hnotExact : ¬Exact m := by
            intro hEx
            exact hsucc ⟨m, hm1, hExact_good m hEx, Or.inr hEx⟩
          rcases not_and_or.mp hnotExact with hval | hder
          · push_neg at hval
            obtain ⟨x, t, ht, hne⟩ := hval
            refine ⟨|Cfull m x.val t - g0 (x.val, t)|,
              abs_pos.mpr (sub_ne_zero.mpr hne), Or.inl ?_⟩
            exact ⟨x, t, ht, rfl⟩
          · push_neg at hder
            obtain ⟨x, t, ht, hne⟩ := hder
            refine ⟨|deriv (fun s : ℝ => Cfull m x.val s) t -
                deriv (fun s : ℝ => g0 (x.val, s)) t|,
              abs_pos.mpr (sub_ne_zero.mpr hne), Or.inr ?_⟩
            exact ⟨x, t, ht, rfl⟩
        let δf : ℕ → ℝ := fun m =>
          if hm : m ∈ Sfin then Classical.choose (hWit m hm) else 1
        have hδf_pos : ∀ m (hm : m ∈ Sfin), 0 < δf m := by
          intro m hm
          dsimp [δf]
          rw [dif_pos hm]
          exact (Classical.choose_spec (hWit m hm)).1
        obtain ⟨m0, hm0S, hmin⟩ := Finset.exists_min_image Sfin δf hSne
        have hδ0pos : 0 < δf m0 := hδf_pos m0 hm0S
        let ε : ℝ := min τ (δf m0 / 2)
        have hεpos : 0 < ε := lt_min hτpos (by linarith)
        obtain ⟨m, hm1, hGoodε⟩ := hbern_all ε hεpos
        have hGoodτ : Good m τ := by
          intro x t ht
          exact ⟨le_trans (hGoodε x t ht).1 (min_le_left _ _),
            le_trans (hGoodε x t ht).2 (min_le_left _ _)⟩
        by_cases hbig : Navg ≤ m
        · exact hsucc ⟨m, hm1, hGoodτ, Or.inl hbig⟩
        · have hmS : m ∈ Sfin := by
            dsimp [Sfin]
            rw [Finset.mem_Icc]
            omega
          have hεlt : ε < δf m := by
            have h1 : ε ≤ δf m0 / 2 := min_le_right _ _
            have h2 : δf m0 / 2 < δf m0 := by linarith
            exact lt_of_lt_of_le (lt_of_le_of_lt h1 h2) (hmin m hmS)
          have hwitness := Classical.choose_spec (hWit m hmS)
          have hδf_eq : δf m = Classical.choose (hWit m hmS) := by
            dsimp [δf]
            rw [dif_pos hmS]
          rcases hwitness.2 with ⟨x, t, ht, hδeq⟩ | ⟨x, t, ht, hδeq⟩
          · have herr : |Cfull m x.val t - g0 (x.val, t)| ≤ ε := by
              simpa [g, Cfull] using (hGoodε x t ht).1
            rw [← hδeq, ← hδf_eq] at herr
            linarith
          · have herr : |deriv (fun s : ℝ => Cfull m x.val s) t -
                deriv (fun s : ℝ => g0 (x.val, s)) t| ≤ ε := by
              simpa [g, Cfull] using (hGoodε x t ht).2
            rw [← hδeq, ← hδf_eq] at herr
            linarith
  obtain ⟨M, hM1, hMbern, hMavg⟩ := hsel
  let δ : ℝ := min (η / 3) (L * η / (6 * ((M : ℝ) + 1)))
  have hδpos : 0 < δ := by
    dsimp [δ]
    apply lt_min
    · exact div_pos hη (by norm_num)
    · exact div_pos (mul_pos hL hη) (by positivity)
  have hδ_left : δ ≤ η / 3 := min_le_left _ _
  have hδ_right : δ ≤ L * η / (6 * ((M : ℝ) + 1)) := min_le_right _ _
  have hδ_last : 2 * (M : ℝ) * δ / L ≤ η / 3 := by
    have hdenpos : 0 < 6 * ((M : ℝ) + 1) := by positivity
    have hδ_bound : δ * (6 * ((M : ℝ) + 1)) ≤ L * η := by
      have := (le_div_iff₀ hdenpos).mp hδ_right
      simpa [mul_comm, mul_left_comm, mul_assoc] using this
    have hsixM : 6 * (M : ℝ) * δ ≤ L * η := by
      have hMle : (M : ℝ) ≤ (M : ℝ) + 1 := by linarith
      have hδnn : 0 ≤ δ := le_of_lt hδpos
      calc 6 * (M : ℝ) * δ ≤ 6 * ((M : ℝ) + 1) * δ := by nlinarith
        _ = δ * (6 * ((M : ℝ) + 1)) := by ring
        _ ≤ L * η := hδ_bound
    rw [div_le_iff₀ hL]
    nlinarith
  have hExtFixed : ∀ y : ℝ, Continuous (fun x : DataSpace n => extend x y) := by
    intro y
    apply continuous_pi
    intro i
    dsimp [extend]
    split_ifs
    · fun_prop
    · fun_prop
  let ak : ℕ → DataSpace n → ℝ := fun k x => g0 (x, (k : ℝ) / (M : ℝ))
  let Dk : ℕ → Fin n → DataSpace n → ℝ := fun k i x =>
    D (Fin.castSucc i) (extend x (a + L * ((k : ℝ) / (M : ℝ))))
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast hM1
  have hak_hasDeriv : ∀ k i x,
      HasDerivAt (fun t : ℝ => ak k (x + t • (Pi.single i (1 : ℝ) : DataSpace n)))
        (Dk k i x) 0 := by
    intro k i x
    let yk : ℝ := a + L * ((k : ℝ) / (M : ℝ))
    let z : DataSpace (n + 1) := extend x yk
    have h0 := hfD (Fin.castSucc i) z
    have hfun : (fun t : ℝ => ak k (x + t • (Pi.single i (1 : ℝ) : DataSpace n))) =
        (fun t : ℝ => f (z + t • (Pi.single (Fin.castSucc i) (1 : ℝ) : DataSpace (n + 1)))) := by
      funext t
      dsimp [ak, g0, z, yk]
      rw [extend_add_first]
    rw [hfun]
    exact h0
  have hDk_cont : ∀ k i, Continuous (Dk k i) := by
    intro k i
    dsimp [Dk]
    have hcont := (hDcont (Fin.castSucc i)).comp
      (hExtFixed (a + L * ((k : ℝ) / (M : ℝ))))
    simpa only [Function.comp_def] using hcont
  have hHk : ∀ k : ℕ, ∃ P : MvPolynomial (Fin n) ℝ,
      ∀ x : DataSpace n,
        (∀ i : Fin n, A' i ≤ x i ∧ x i ≤ B' i) →
          |MvPolynomial.eval x P - ak k x| ≤ δ ∧
            ∀ i : Fin n,
              |pderiv (fun z : DataSpace n => MvPolynomial.eval z P) x i - Dk k i x| ≤ δ := by
    intro k
    exact hH A' B' hAB' (ak k) (Dk k) (fun i x => hak_hasDeriv k i x)
      (fun i => hDk_cont k i) δ hδpos
  let Q : ℕ → MvPolynomial (Fin n) ℝ := fun k => Classical.choose (hHk k)
  have hQspec : ∀ k : ℕ, ∀ x : DataSpace n,
      (∀ i : Fin n, A' i ≤ x i ∧ x i ≤ B' i) →
        |MvPolynomial.eval x (Q k) - ak k x| ≤ δ ∧
          ∀ i : Fin n,
            |pderiv (fun z : DataSpace n => MvPolynomial.eval z (Q k)) x i - Dk k i x| ≤ δ := by
    intro k
    exact Classical.choose_spec (hHk k)
  let zVar : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.X (Fin.last n)
  let tPoly : MvPolynomial (Fin (n + 1)) ℝ :=
    MvPolynomial.C (1 / L) * (zVar - MvPolynomial.C a)
  let wPoly : ℕ → MvPolynomial (Fin (n + 1)) ℝ := fun k =>
    MvPolynomial.C (Nat.choose M k : ℝ) * tPoly ^ k * (1 - tPoly) ^ (M - k)
  let P : MvPolynomial (Fin (n + 1)) ℝ :=
    ∑ k ∈ Finset.range (M + 1), MvPolynomial.rename Fin.castSucc (Q k) * wPoly k
  have hExtend_split : ∀ u : DataSpace (n + 1),
      extend (fun i : Fin n => u (Fin.castSucc i)) (u (Fin.last n)) = u := by
    intro u
    funext k
    refine Fin.lastCases ?_ ?_ k
    · simp [extend_last]
    · intro i
      simp [extend_castSucc]
  have htPoly_eval : ∀ u : DataSpace (n + 1),
      MvPolynomial.eval u tPoly = (u (Fin.last n) - a) / L := by
    intro u
    dsimp [tPoly, zVar]
    simp [MvPolynomial.eval_C, MvPolynomial.eval_X, div_eq_mul_inv]
    ring
  have hEvalP_extend : ∀ (x : DataSpace n) (y : ℝ),
      MvPolynomial.eval (extend x y) P =
        ∑ k ∈ Finset.range (M + 1),
          MvPolynomial.eval x (Q k) * w M k ((y - a) / L) := by
    intro x y
    dsimp [P]
    simp [MvPolynomial.eval_rename, Function.comp_def, extend_castSucc, extend_last,
      htPoly_eval, wPoly, w]
  have hw_error_bound : ∀ (m : ℕ) (e : ℕ → ℝ) (c t : ℝ),
      0 ≤ c → 0 ≤ t → t ≤ 1 →
      (∀ k ∈ Finset.range (m + 1), |e k| ≤ c) →
      |∑ k ∈ Finset.range (m + 1), e k * w m k t| ≤ c := by
    intro m e c t hc ht0 ht1 he
    calc
      |∑ k ∈ Finset.range (m + 1), e k * w m k t|
          ≤ ∑ k ∈ Finset.range (m + 1), |e k * w m k t| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (m + 1), |e k| * w m k t := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [abs_mul, abs_of_nonneg (hw_nonneg m k t ht0 ht1)]
      _ ≤ ∑ k ∈ Finset.range (m + 1), c * w m k t := by
            apply Finset.sum_le_sum
            intro k hk
            exact mul_le_mul_of_nonneg_right (he k hk) (hw_nonneg m k t ht0 ht1)
      _ = c * ∑ k ∈ Finset.range (m + 1), w m k t := by
            rw [Finset.mul_sum]
      _ = c := by
            rw [hw_sum m t, mul_one]
  have hbern_eval : ∀ (m k : ℕ) (t : ℝ),
      Polynomial.eval t (bernsteinPolynomial ℝ m k) = w m k t := by
    intro m k t
    simp [bernsteinPolynomial, w]
  have hbern_deriv_succ : ∀ (N : ℕ) (e : ℕ → ℝ) (t : ℝ),
      deriv (fun s : ℝ => ∑ k ∈ Finset.range (N + 2),
          e k * w (N + 1) k s) t =
        ((N + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (N + 1),
          (e (j + 1) - e j) * w N j t := by
    intro N e t
    let Q : Polynomial ℝ :=
      ∑ k ∈ Finset.range (N + 2), Polynomial.C (e k) *
        bernsteinPolynomial ℝ (N + 1) k
    have hQeval : ∀ s : ℝ, Polynomial.eval s Q =
        ∑ k ∈ Finset.range (N + 2), e k * w (N + 1) k s := by
      intro s
      dsimp [Q]
      rw [Polynomial.eval_finset_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Polynomial.eval_mul, Polynomial.eval_C, hbern_eval]
    rw [show (fun s : ℝ => ∑ k ∈ Finset.range (N + 2),
          e k * w (N + 1) k s) = (fun s : ℝ => Polynomial.eval s Q) by
        funext s
        exact (hQeval s).symm]
    rw [Polynomial.deriv]
    dsimp [Q]
    rw [Polynomial.derivative_sum, Polynomial.eval_finset_sum]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_range_succ']
    simp only [bernsteinPolynomial.derivative_zero, bernsteinPolynomial.derivative_succ,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_natCast,
      hbern_eval]
    have hBtop : w N (N + 1) t = 0 := by
      dsimp [w]
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N)]
      norm_num
    set c : ℝ := ((N + 1 : ℕ) : ℝ)
    let S0 : ℝ := ∑ k ∈ Finset.range (N + 1), e k * w N k t
    let S1 : ℝ := ∑ j ∈ Finset.range (N + 1), e (j + 1) * w N j t
    let T : ℝ := ∑ j ∈ Finset.range (N + 1), e (j + 1) * w N (j + 1) t
    have hS0 : S0 = (∑ j ∈ Finset.range N,
        e (j + 1) * w N (j + 1) t) + e 0 * w N 0 t := by
      dsimp [S0]
      rw [Finset.sum_range_succ']
    have hT : T = ∑ j ∈ Finset.range N, e (j + 1) * w N (j + 1) t +
        e (N + 1) * w N (N + 1) t := by
      dsimp [T]
      rw [Finset.sum_range_succ]
    have hT_eq : T = S0 - e 0 * w N 0 t := by
      rw [hT, hBtop, mul_zero, add_zero, hS0]
      ring
    have hS1_sub_T : S1 - T =
        ∑ j ∈ Finset.range (N + 1),
          e (j + 1) * (w N j t - w N (j + 1) t) := by
      dsimp [S1, T]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hS1_sub_S0 : S1 - S0 =
        ∑ j ∈ Finset.range (N + 1), (e (j + 1) - e j) * w N j t := by
      dsimp [S1, S0]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hleft : e 0 * (-(c * w N 0 t)) +
        ∑ j ∈ Finset.range (N + 1),
          e (j + 1) * (c * (w N j t - w N (j + 1) t)) =
        c * (-(e 0 * w N 0 t) + (S1 - T)) := by
      rw [hS1_sub_T, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro j hj
        ring
    have hcalc : e 0 * (-(c * w N 0 t)) +
          ∑ j ∈ Finset.range (N + 1),
            e (j + 1) * (c * (w N j t - w N (j + 1) t)) =
          c * ∑ j ∈ Finset.range (N + 1),
            (e (j + 1) - e j) * w N j t := by
      calc
        e 0 * (-(c * w N 0 t)) +
            ∑ j ∈ Finset.range (N + 1),
              e (j + 1) * (c * (w N j t - w N (j + 1) t)) =
            c * (-(e 0 * w N 0 t) + (S1 - T)) := hleft
        _ = c * (S1 - S0) := by
          rw [hT_eq]
          ring
        _ = c * ∑ j ∈ Finset.range (N + 1),
              (e (j + 1) - e j) * w N j t := by
          rw [hS1_sub_S0]
    simpa [Nat.add_sub_cancel, add_comm, mul_comm, mul_left_comm, mul_assoc] using hcalc
  have hPderiv_first : ∀ (x : DataSpace n) (y : ℝ) (i : Fin n),
      pderiv (fun z : DataSpace (n + 1) => MvPolynomial.eval z P)
          (extend x y) (Fin.castSucc i) =
        ∑ k ∈ Finset.range (M + 1),
          pderiv (fun z : DataSpace n => MvPolynomial.eval z (Q k)) x i *
            w M k ((y - a) / L) := by
    intro x y i
    rw [poly_pderiv_eq_line]
    have hslice : (fun s : ℝ => MvPolynomial.eval
        (extend x y + s • (Pi.single (Fin.castSucc i) (1 : ℝ) : DataSpace (n + 1))) P) =
        (fun s : ℝ => ∑ k ∈ Finset.range (M + 1),
          MvPolynomial.eval (x + s • (Pi.single i (1 : ℝ) : DataSpace n)) (Q k) *
            w M k ((y - a) / L)) := by
      funext s
      rw [← extend_add_first x y s i]
      rw [hEvalP_extend]
    rw [hslice]
    have hterm : ∀ k ∈ Finset.range (M + 1),
        HasDerivAt (fun s : ℝ =>
            MvPolynomial.eval (x + s • (Pi.single i (1 : ℝ) : DataSpace n)) (Q k) *
              w M k ((y - a) / L))
          (pderiv (fun z : DataSpace n => MvPolynomial.eval z (Q k)) x i *
              w M k ((y - a) / L)) 0 := by
      intro k hk
      have hF := (poly_differentiable (Q k) x).hasFDerivAt
      have hB : HasDerivAt (fun s : ℝ =>
            MvPolynomial.eval (x + s • (Pi.single i (1 : ℝ) : DataSpace n)) (Q k))
          (pderiv (fun z : DataSpace n => MvPolynomial.eval z (Q k)) x i) 0 := by
        have hl := hF.hasLineDerivAt (Pi.single i (1 : ℝ) : DataSpace n)
        simpa [pderiv] using hl
      exact hB.mul_const _
    have hsum := HasDerivAt.fun_sum hterm
    exact hsum.deriv
  have hbern_deriv_comp : ∀ (N : ℕ) (e : ℕ → ℝ) (t l : ℝ),
      deriv (fun s : ℝ => ∑ k ∈ Finset.range (N + 2),
          e k * w (N + 1) k (t + l * s)) 0 =
        l * (((N + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (N + 1),
          (e (j + 1) - e j) * w N j t) := by
    intro N e t l
    let Q : Polynomial ℝ :=
      ∑ k ∈ Finset.range (N + 2), Polynomial.C (e k) *
        bernsteinPolynomial ℝ (N + 1) k
    have hQeval : ∀ u : ℝ, Polynomial.eval u Q =
        ∑ k ∈ Finset.range (N + 2), e k * w (N + 1) k u := by
      intro u
      dsimp [Q]
      rw [Polynomial.eval_finset_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Polynomial.eval_mul, Polynomial.eval_C, hbern_eval]
    have hg_has : HasDerivAt (fun u : ℝ => Polynomial.eval u Q)
        (deriv (fun u : ℝ => Polynomial.eval u Q) t) t :=
      (Polynomial.differentiableAt Q).hasDerivAt
    have hg_deriv : deriv (fun u : ℝ => Polynomial.eval u Q) t =
        ((N + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (N + 1),
          (e (j + 1) - e j) * w N j t := by
      rw [show (fun u : ℝ => Polynomial.eval u Q) =
          (fun u : ℝ => ∑ k ∈ Finset.range (N + 2),
            e k * w (N + 1) k u) by
        funext u
        exact hQeval u]
      exact hbern_deriv_succ N e t
    let c : ℝ := ((N + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.range (N + 1), (e (j + 1) - e j) * w N j t
    have hg_has' : HasDerivAt (fun u : ℝ => Polynomial.eval u Q) c t := by
      simpa [c, hg_deriv] using hg_has
    have hlin : HasDerivAt (fun s : ℝ => t + l * s) l 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul l).const_add t
    have hg_has'' : HasDerivAt (fun u : ℝ => Polynomial.eval u Q) c (t + l * 0) := by
      simpa using hg_has'
    have hcomp := hg_has''.comp 0 hlin
    have hfun : (fun s : ℝ => ∑ k ∈ Finset.range (N + 2),
          e k * w (N + 1) k (t + l * s)) =
        ((fun u : ℝ => Polynomial.eval u Q) ∘ fun s : ℝ => t + l * s) := by
      funext s
      exact (hQeval (t + l * s)).symm
    rw [hfun]
    have hcomp' : deriv
        (((fun u : ℝ => Polynomial.eval u Q) ∘ fun s : ℝ => t + l * s)) 0 =
          c * l := hcomp.deriv
    rw [hcomp']
    dsimp [c]
    ring
  let N : ℕ := M - 1
  have hMs : M = N + 1 := by
    dsimp [N]
    omega
  have hPderiv_last : ∀ (x : DataSpace n) (y : ℝ),
      pderiv (fun z : DataSpace (n + 1) => MvPolynomial.eval z P)
          (extend x y) (Fin.last n) =
        (1 / L) * (((N + 1 : ℕ) : ℝ) *
          ∑ j ∈ Finset.range (N + 1),
            (MvPolynomial.eval x (Q (j + 1)) - MvPolynomial.eval x (Q j)) *
              w N j ((y - a) / L)) := by
    intro x y
    rw [poly_pderiv_eq_line]
    have hslice : (fun s : ℝ => MvPolynomial.eval
        (extend x y + s • (Pi.single (Fin.last n) (1 : ℝ) : DataSpace (n + 1))) P) =
        (fun s : ℝ => ∑ k ∈ Finset.range (N + 2),
          MvPolynomial.eval x (Q k) * w (N + 1) k ((y - a) / L + (1 / L) * s)) := by
      funext s
      rw [← extend_add_last x y s]
      rw [hEvalP_extend]
      simp only [hMs]
      apply Finset.sum_congr rfl
      intro k hk
      congr 2
      field_simp [hL.ne']
      ring
    rw [hslice]
    exact hbern_deriv_comp N (fun k => MvPolynomial.eval x (Q k)) ((y - a) / L) (1 / L)
  refine ⟨P, ?_⟩
  intro u hu
  let x : DataSpace n := fun i => u (Fin.castSucc i)
  let y : ℝ := u (Fin.last n)
  let t : ℝ := (y - a) / L
  have hxbox : ∀ i : Fin n, A' i ≤ x i ∧ x i ≤ B' i := by
    intro i
    exact hu (Fin.castSucc i)
  let xBox : ↥Box := ⟨x, hxbox⟩
  have huy : extend x y = u := hExtend_split u
  have hy_a : a ≤ y := by
    dsimp [a, y, j]
    exact (hu (Fin.last n)).1
  have hy_b : y ≤ b := by
    dsimp [b, y, j]
    exact (hu (Fin.last n)).2
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [t]
      exact div_nonneg (by linarith) (le_of_lt hL)
    · dsimp [t]
      rw [div_le_iff₀ hL]
      dsimp [L]
      linarith
  have haLt : a + L * t = y := by
    dsimp [t]
    field_simp [hL.ne']
    ring
  rw [← huy]
  constructor
  · have hqbound : |∑ k ∈ Finset.range (M + 1),
        (MvPolynomial.eval x (Q k) - g (xBox, (k : ℝ) / (M : ℝ))) *
          w M k t| ≤ δ := by
      apply hw_error_bound M
        (fun k => MvPolynomial.eval x (Q k) - g (xBox, (k : ℝ) / (M : ℝ)))
        δ t (le_of_lt hδpos) ht.1 ht.2
      intro k hk
      have h1 := (hQspec k x hxbox).1
      have hg_ak : g (xBox, (k : ℝ) / (M : ℝ)) = ak k x := by
        dsimp [g, g0, ak, xBox]
      rwa [hg_ak]
    have hCbound : |(∑ k ∈ Finset.range (M + 1),
          g (xBox, (k : ℝ) / (M : ℝ)) * w M k t) - g (xBox, t)| ≤ τ :=
      (hMbern xBox t ht).1
    have hgt : g (xBox, t) = f (extend x y) := by
      dsimp [g, g0, xBox]
      rw [haLt]
    have hsum_sub : (∑ k ∈ Finset.range (M + 1),
          MvPolynomial.eval x (Q k) * w M k t) -
        (∑ k ∈ Finset.range (M + 1),
          g (xBox, (k : ℝ) / (M : ℝ)) * w M k t) =
        ∑ k ∈ Finset.range (M + 1),
          (MvPolynomial.eval x (Q k) - g (xBox, (k : ℝ) / (M : ℝ))) *
            w M k t := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [hEvalP_extend x y]
    have hEq : (∑ k ∈ Finset.range (M + 1),
          MvPolynomial.eval x (Q k) * w M k ((y - a) / L)) -
          f (extend x y) =
        ((∑ k ∈ Finset.range (M + 1),
          MvPolynomial.eval x (Q k) * w M k ((y - a) / L)) -
          (∑ k ∈ Finset.range (M + 1),
            g (xBox, (k : ℝ) / (M : ℝ)) * w M k t)) +
        ((∑ k ∈ Finset.range (M + 1),
            g (xBox, (k : ℝ) / (M : ℝ)) * w M k t) - g (xBox, t)) := by
      rw [hgt]
      ring
    rw [hEq]
    calc
      |((∑ k ∈ Finset.range (M + 1),
            MvPolynomial.eval x (Q k) * w M k ((y - a) / L)) -
          (∑ k ∈ Finset.range (M + 1),
            g (xBox, (k : ℝ) / (M : ℝ)) * w M k t)) +
        ((∑ k ∈ Finset.range (M + 1),
            g (xBox, (k : ℝ) / (M : ℝ)) * w M k t) - g (xBox, t))|
          ≤ |(∑ k ∈ Finset.range (M + 1),
                MvPolynomial.eval x (Q k) * w M k ((y - a) / L)) -
              (∑ k ∈ Finset.range (M + 1),
                g (xBox, (k : ℝ) / (M : ℝ)) * w M k t)| +
            |(∑ k ∈ Finset.range (M + 1),
                g (xBox, (k : ℝ) / (M : ℝ)) * w M k t) - g (xBox, t)| :=
            abs_add_le _ _
      _ = |∑ k ∈ Finset.range (M + 1),
            (MvPolynomial.eval x (Q k) - g (xBox, (k : ℝ) / (M : ℝ))) *
              w M k t| +
            |(∑ k ∈ Finset.range (M + 1),
                g (xBox, (k : ℝ) / (M : ℝ)) * w M k t) - g (xBox, t)| := by
            rw [hsum_sub]
      _ ≤ δ + τ := add_le_add hqbound hCbound
      _ ≤ η := by nlinarith [hδ_left, hτ_left, hη]
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · let q : ℕ → ℝ := fun k => MvPolynomial.eval x (Q k)
      let gc : ℕ → ℝ := fun k => g (xBox, (k : ℝ) / (M : ℝ))
      let err : ℕ → ℝ := fun k => q k - gc k
      let Cder : ℝ := deriv (fun s : ℝ => ∑ k ∈ Finset.range (M + 1),
        g (xBox, (k : ℝ) / (M : ℝ)) * w M k s) t
      have herr_bound : ∀ k ∈ Finset.range (M + 1), |err k| ≤ δ := by
        intro k hk
        dsimp [err, q, gc]
        have h1 := (hQspec k x hxbox).1
        have hg_ak : g (xBox, (k : ℝ) / (M : ℝ)) = ak k x := by
          dsimp [g, g0, ak, xBox]
        rwa [hg_ak]
      let SErr : ℝ := ∑ j ∈ Finset.range (N + 1),
        (err (j + 1) - err j) * w N j t
      have herr_diff_bound : |SErr| ≤ 2 * δ := by
        apply hw_error_bound N (fun j => err (j + 1) - err j) (2 * δ) t
          (by linarith [hδpos]) ht.1 ht.2
        intro j hj
        have hjlt : j < N + 1 := Finset.mem_range.mp hj
        have hjmem : j ∈ Finset.range (M + 1) := by
          rw [hMs]
          exact Finset.mem_range.mpr (by omega)
        have hj1mem : j + 1 ∈ Finset.range (M + 1) := by
          rw [hMs]
          exact Finset.mem_range.mpr (by omega)
        have h1 := herr_bound (j + 1) hj1mem
        have h0 := herr_bound j hjmem
        calc |err (j + 1) - err j| ≤ |err (j + 1)| + |err j| := abs_sub _ _
          _ ≤ δ + δ := add_le_add h1 h0
          _ = 2 * δ := by ring
      have hCder_eq : Cder =
          ((N + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (N + 1),
            (gc (j + 1) - gc j) * w N j t := by
        dsimp [Cder]
        simpa [gc, hMs] using hbern_deriv_succ N gc t
      have hsum_qc : (∑ j ∈ Finset.range (N + 1),
            (q (j + 1) - q j) * w N j t) -
          (∑ j ∈ Finset.range (N + 1),
            (gc (j + 1) - gc j) * w N j t) = SErr := by
        dsimp [SErr, err]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      have hDiff_last :
          |pderiv (fun z : DataSpace (n + 1) => MvPolynomial.eval z P)
              (extend x y) (Fin.last n) - (1 / L) * Cder| ≤
            2 * (M : ℝ) * δ / L := by
        rw [hPderiv_last x y, hCder_eq]
        have hEq : (1 / L) * (((N + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range (N + 1),
              (q (j + 1) - q j) * w N j t) -
            (1 / L) * (((N + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range (N + 1),
              (gc (j + 1) - gc j) * w N j t) =
            (1 / L) * (((N + 1 : ℕ) : ℝ) * SErr) := by
          rw [← hsum_qc]
          ring
        rw [hEq]
        have h1Lpos : 0 < 1 / L := one_div_pos.mpr hL
        have hMcast_nn : 0 ≤ ((N + 1 : ℕ) : ℝ) := by positivity
        rw [abs_mul, abs_mul, abs_of_pos h1Lpos, abs_of_nonneg hMcast_nn]
        calc
          (1 / L) * (((N + 1 : ℕ) : ℝ) * |SErr|)
              ≤ (1 / L) * (((N + 1 : ℕ) : ℝ) * (2 * δ)) := by
                apply mul_le_mul_of_nonneg_left
                · exact mul_le_mul_of_nonneg_left herr_diff_bound hMcast_nn
                · exact le_of_lt h1Lpos
          _ = 2 * (M : ℝ) * δ / L := by
                rw [hMs]
                ring
      have hCder_to_D : |(1 / L) * Cder - D (Fin.last n) (extend x y)| ≤ η / 3 := by
        have hgder : deriv (fun s : ℝ => g (xBox, s)) t =
            L * D (Fin.last n) (extend x y) := by
          have hg_slice := (hg_slice_hasDeriv xBox t).deriv
          rw [hg_slice]
          congr 1
          congr 1
          rw [haLt]
        have hbern2 : |Cder - L * D (Fin.last n) (extend x y)| ≤ τ := by
          simpa [Cder, hgder] using (hMbern xBox t ht).2
        have hfactor : (1 / L) * Cder - D (Fin.last n) (extend x y) =
            (1 / L) * (Cder - L * D (Fin.last n) (extend x y)) := by
          field_simp [hL.ne']
        rw [hfactor, abs_mul, abs_of_pos (one_div_pos.mpr hL)]
        calc
          (1 / L) * |Cder - L * D (Fin.last n) (extend x y)|
              ≤ (1 / L) * τ := by
                exact mul_le_mul_of_nonneg_left hbern2 (le_of_lt (one_div_pos.mpr hL))
          _ = τ / L := by ring
          _ ≤ η / 3 := by
                rw [div_le_iff₀ hL]
                nlinarith [hτ_right]
      have hEq_last : pderiv (fun z : DataSpace (n + 1) => MvPolynomial.eval z P)
            (extend x y) (Fin.last n) - D (Fin.last n) (extend x y) =
          (pderiv (fun z : DataSpace (n + 1) => MvPolynomial.eval z P)
              (extend x y) (Fin.last n) - (1 / L) * Cder) +
            ((1 / L) * Cder - D (Fin.last n) (extend x y)) := by
        ring
      rw [hEq_last]
      calc
        |(pderiv (fun z : DataSpace (n + 1) => MvPolynomial.eval z P)
              (extend x y) (Fin.last n) - (1 / L) * Cder) +
            ((1 / L) * Cder - D (Fin.last n) (extend x y))|
            ≤ |pderiv (fun z : DataSpace (n + 1) => MvPolynomial.eval z P)
                (extend x y) (Fin.last n) - (1 / L) * Cder| +
              |(1 / L) * Cder - D (Fin.last n) (extend x y)| := abs_add_le _ _
        _ ≤ 2 * (M : ℝ) * δ / L + η / 3 := add_le_add hDiff_last hCder_to_D
        _ ≤ η := by nlinarith [hδ_last, hη]
    · intro i
      have hD_t : D (Fin.castSucc i) (extend x y) = hcoeff i (xBox, t) := by
        dsimp [hcoeff, xBox]
        rw [haLt]
      have hqbound : |∑ k ∈ Finset.range (M + 1),
          (pderiv (fun z : DataSpace n => MvPolynomial.eval z (Q k)) x i -
            hcoeff i (xBox, (k : ℝ) / (M : ℝ))) * w M k t| ≤ δ := by
        apply hw_error_bound M
          (fun k => pderiv (fun z : DataSpace n => MvPolynomial.eval z (Q k)) x i -
            hcoeff i (xBox, (k : ℝ) / (M : ℝ)))
          δ t (le_of_lt hδpos) ht.1 ht.2
        intro k hk
        have h1 := (hQspec k x hxbox).2 i
        have hDk_eq : Dk k i x = hcoeff i (xBox, (k : ℝ) / (M : ℝ)) := by
          dsimp [Dk, hcoeff, xBox]
        rwa [hDk_eq] at h1
      have hCbound := hMavg i xBox t ht
      have hsum_sub : (∑ k ∈ Finset.range (M + 1),
            pderiv (fun z : DataSpace n => MvPolynomial.eval z (Q k)) x i *
              w M k t) -
          (∑ k ∈ Finset.range (M + 1),
            hcoeff i (xBox, (k : ℝ) / (M : ℝ)) * w M k t) =
          ∑ k ∈ Finset.range (M + 1),
            (pderiv (fun z : DataSpace n => MvPolynomial.eval z (Q k)) x i -
              hcoeff i (xBox, (k : ℝ) / (M : ℝ))) * w M k t := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      rw [hPderiv_first x y i, hD_t]
      have hEq : (∑ k ∈ Finset.range (M + 1),
            pderiv (fun z : DataSpace n => MvPolynomial.eval z (Q k)) x i *
              w M k ((y - a) / L)) - hcoeff i (xBox, t) =
          ((∑ k ∈ Finset.range (M + 1),
              pderiv (fun z : DataSpace n => MvPolynomial.eval z (Q k)) x i *
                w M k ((y - a) / L)) -
            (∑ k ∈ Finset.range (M + 1),
              hcoeff i (xBox, (k : ℝ) / (M : ℝ)) * w M k t)) +
          ((∑ k ∈ Finset.range (M + 1),
              hcoeff i (xBox, (k : ℝ) / (M : ℝ)) * w M k t) -
            hcoeff i (xBox, t)) := by
        ring
      rw [hEq]
      calc
        |((∑ k ∈ Finset.range (M + 1),
              pderiv (fun z : DataSpace n => MvPolynomial.eval z (Q k)) x i *
                w M k ((y - a) / L)) -
            (∑ k ∈ Finset.range (M + 1),
              hcoeff i (xBox, (k : ℝ) / (M : ℝ)) * w M k t)) +
          ((∑ k ∈ Finset.range (M + 1),
              hcoeff i (xBox, (k : ℝ) / (M : ℝ)) * w M k t) -
            hcoeff i (xBox, t))|
            ≤ |(∑ k ∈ Finset.range (M + 1),
                  pderiv (fun z : DataSpace n => MvPolynomial.eval z (Q k)) x i *
                    w M k ((y - a) / L)) -
                (∑ k ∈ Finset.range (M + 1),
                  hcoeff i (xBox, (k : ℝ) / (M : ℝ)) * w M k t)| +
              |(∑ k ∈ Finset.range (M + 1),
                  hcoeff i (xBox, (k : ℝ) / (M : ℝ)) * w M k t) -
                hcoeff i (xBox, t)| := abs_add_le _ _
        _ = |∑ k ∈ Finset.range (M + 1),
              (pderiv (fun z : DataSpace n => MvPolynomial.eval z (Q k)) x i -
                hcoeff i (xBox, (k : ℝ) / (M : ℝ))) * w M k t| +
              |(∑ k ∈ Finset.range (M + 1),
                  hcoeff i (xBox, (k : ℝ) / (M : ℝ)) * w M k t) -
                hcoeff i (xBox, t)| := by
              rw [hsum_sub]
        _ ≤ δ + η / 3 := add_le_add hqbound hCbound
        _ ≤ η := by nlinarith [hδ_left, hη]
  /- @proof-region region.target-node.session.821eefb24a74766a end -/

end Statlib.Imported

