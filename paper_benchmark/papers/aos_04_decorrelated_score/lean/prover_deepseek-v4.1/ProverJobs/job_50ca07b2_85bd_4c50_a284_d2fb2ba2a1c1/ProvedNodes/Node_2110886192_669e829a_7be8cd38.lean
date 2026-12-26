import Lean
import ProverJobs.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1.Vocabulary
import ProverJobs.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1.Base

namespace PaperProofTasks.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_50ca07b2_85bd_4c50_a284_d2fb2ba2a1c1.Statlib.Imported
open MeasureTheory Filter Topology
open scoped Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped Topology

set_option autoImplicit false in
theorem uniform_partial_information_bound_669e829a : ∀ {Ω : Type*}
    (p : ℕ → ℕ) (s : ℕ → ℕ)
    (ell : (n : ℕ) → Ω → ℝ → (Fin (p n) → ℝ) → ℝ)
    (hatTheta : (n : ℕ) → Ω → ℝ)
    (hatGamma : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (hatW : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (info : (n : ℕ) → (Fin (p n) → ℝ) → InfoMatrix (p n))
    (eta2 eta5 : ℕ → ℝ)
    (C2 C5 : ℝ)
    (hC2 : 0 < C2) (hC5 : 0 < C5)
    (hEta2 : Tendsto eta2 atTop (𝓝 0))
    (hEta5 : Tendsto eta5 atTop (𝓝 0))
    (hRateW : ∀ ε > 0, ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ,
      γ ∈ Theta0 p s n →
      |Statlib.HighDim.Vocabulary.l1Norm (wStar (info n γ)) * eta5 n| < ε)
    (hRateTG : ∀ ε > 0, ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ,
      γ ∈ Theta0 p s n →
      |eta2 n * ‖(info n γ).tg‖| < ε),
    ∃ e : ℕ → ℝ,
      (∀ n : ℕ, 0 ≤ e n) ∧
      Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
        ∀ ω : Ω,
          evF2 (C2 * eta2 n) (hatW n ω) (info n γ) →
          evF5 (C5 * eta5 n) (ell n ω) (hatTheta n ω) (hatGamma n ω) (info n γ) →
          |hatI (ell n ω) (hatTheta n ω) (hatGamma n ω) (hatW n ω)
            - Ipartial (info n γ)| ≤ e n := by
  /- @proof-region region.target-node.session.51d7a9f99e5a9a75 begin -/
  classical
  intro Ω p s ell hatTheta hatGamma hatW info eta2 eta5 C2 C5 hC2 hC5 hEta2 hEta5 hRateW hRateTG
  let B : (n : ℕ) → (Fin (p n) → ℝ) → ℝ := fun n γ =>
    C5 * |eta5 n|
      + C5 * (Statlib.HighDim.Vocabulary.l1Norm (wStar (info n γ)) * |eta5 n|)
      + C2 * (|eta2 n| * ‖(info n γ).tg‖)
      + C2 * C5 * (|eta2 n| * |eta5 n|)
  let e : ℕ → ℝ := fun n =>
    if BddAbove (Set.range (fun γ : Fin (p n) → ℝ =>
      if γ ∈ Theta0 p s n then B n γ else 0))
    then sSup (Set.range (fun γ : Fin (p n) → ℝ =>
      if γ ∈ Theta0 p s n then B n γ else 0))
    else 0
  have abs_small : ∀ (f : ℕ → ℝ), Tendsto f atTop (𝓝 0) → ∀ δ > 0,
      ∀ᶠ n in atTop, |f n| < δ := by
    intro f hf δ hδ
    have hup := (tendsto_order.mp hf).2 δ hδ
    have hlo := (tendsto_order.mp hf).1 (-δ) (by linarith)
    filter_upwards [hup, hlo] with n hnup hnlo
    exact abs_lt.mpr ⟨hnlo, hnup⟩
  have hB_uniform : ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n → B n γ < δ := by
    intro δ hδ
    have h1 : ∀ᶠ n in atTop, |eta5 n| < δ / (4 * C5) :=
      abs_small eta5 hEta5 _ (by positivity)
    have h2 : ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
        |Statlib.HighDim.Vocabulary.l1Norm (wStar (info n γ)) * eta5 n| <
          δ / (4 * C5) :=
      hRateW _ (by positivity)
    have h3 : ∀ᶠ n in atTop, ∀ γ : Fin (p n) → ℝ, γ ∈ Theta0 p s n →
        |eta2 n * ‖(info n γ).tg‖| < δ / (4 * C2) :=
      hRateTG _ (by positivity)
    have h4 : ∀ᶠ n in atTop, |eta2 n| < 1 :=
      abs_small eta2 hEta2 1 zero_lt_one
    have h5 : ∀ᶠ n in atTop, |eta5 n| < δ / (4 * C2 * C5) :=
      abs_small eta5 hEta5 _ (by positivity)
    filter_upwards [h1, h2, h3, h4, h5] with n h1n h2n h3n h4n h5n γ hγ
    have ht1 : C5 * |eta5 n| < δ / 4 := by
      calc C5 * |eta5 n| < C5 * (δ / (4 * C5)) :=
            mul_lt_mul_of_pos_left h1n hC5
        _ = δ / 4 := by field_simp [hC5.ne']
    have ht2 : C5 * (Statlib.HighDim.Vocabulary.l1Norm (wStar (info n γ)) * |eta5 n|) < δ / 4 := by
      have h := h2n γ hγ
      rw [abs_mul,
        abs_of_nonneg (Statlib.HighDim.Geometry.l1Norm_nonneg (wStar (info n γ)))] at h
      calc C5 * (Statlib.HighDim.Vocabulary.l1Norm (wStar (info n γ)) * |eta5 n|)
          < C5 * (δ / (4 * C5)) := mul_lt_mul_of_pos_left h hC5
        _ = δ / 4 := by field_simp [hC5.ne']
    have ht3 : C2 * (|eta2 n| * ‖(info n γ).tg‖) < δ / 4 := by
      have h := h3n γ hγ
      rw [abs_mul, abs_of_nonneg (norm_nonneg (info n γ).tg)] at h
      calc C2 * (|eta2 n| * ‖(info n γ).tg‖)
          < C2 * (δ / (4 * C2)) := mul_lt_mul_of_pos_left h hC2
        _ = δ / 4 := by field_simp [hC2.ne']
    have hprod : |eta2 n| * |eta5 n| < δ / (4 * C2 * C5) := by
      calc |eta2 n| * |eta5 n| ≤ |eta5 n| :=
            by simpa using mul_le_mul_of_nonneg_right (le_of_lt h4n) (abs_nonneg (eta5 n))
        _ < δ / (4 * C2 * C5) := h5n
    have ht4 : C2 * C5 * (|eta2 n| * |eta5 n|) < δ / 4 := by
      calc C2 * C5 * (|eta2 n| * |eta5 n|)
          < (C2 * C5) * (δ / (4 * C2 * C5)) :=
            mul_lt_mul_of_pos_left hprod (mul_pos hC2 hC5)
        _ = δ / 4 := by field_simp [hC2.ne', hC5.ne']
    dsimp only [B]
    linarith
  have hB_nonneg : ∀ n γ, 0 ≤ B n γ := by
    intro n γ
    have hl1 : 0 ≤ Statlib.HighDim.Vocabulary.l1Norm (wStar (info n γ)) :=
      Statlib.HighDim.Geometry.l1Norm_nonneg _
    have hnorm : 0 ≤ ‖(info n γ).tg‖ := norm_nonneg _
    have ha2 : 0 ≤ |eta2 n| := abs_nonneg _
    have ha5 : 0 ≤ |eta5 n| := abs_nonneg _
    have hc2 : 0 ≤ C2 := le_of_lt hC2
    have hc5 : 0 ≤ C5 := le_of_lt hC5
    dsimp only [B]
    have h1 : 0 ≤ C5 * |eta5 n| := mul_nonneg hc5 ha5
    have h2 : 0 ≤ C5 * (Statlib.HighDim.Vocabulary.l1Norm (wStar (info n γ)) * |eta5 n|) :=
      mul_nonneg hc5 (mul_nonneg hl1 ha5)
    have h3 : 0 ≤ C2 * (|eta2 n| * ‖(info n γ).tg‖) :=
      mul_nonneg hc2 (mul_nonneg ha2 hnorm)
    have h4 : 0 ≤ C2 * C5 * (|eta2 n| * |eta5 n|) :=
      mul_nonneg (mul_nonneg hc2 hc5) (mul_nonneg ha2 ha5)
    linarith
  have he_nonneg : ∀ n : ℕ, 0 ≤ e n := by
    intro n
    by_cases hS : BddAbove (Set.range (fun γ : Fin (p n) → ℝ =>
        if γ ∈ Theta0 p s n then B n γ else 0))
    · have he_eq : e n = sSup (Set.range (fun γ : Fin (p n) → ℝ =>
          if γ ∈ Theta0 p s n then B n γ else 0)) := by
        dsimp only [e]
        rw [if_pos hS]
      rw [he_eq]
      let γ0 : Fin (p n) → ℝ := fun _ => 0
      have hmem : (if γ0 ∈ Theta0 p s n then B n γ0 else 0) ∈
          Set.range (fun γ : Fin (p n) → ℝ =>
            if γ ∈ Theta0 p s n then B n γ else 0) :=
        Set.mem_range_self γ0
      have hval : 0 ≤ (if γ0 ∈ Theta0 p s n then B n γ0 else 0) := by
        by_cases hγ0 : γ0 ∈ Theta0 p s n
        · simp [hγ0, hB_nonneg n γ0]
        · simp [hγ0]
      have hle := le_csSup hS hmem
      linarith
    · have he_eq : e n = 0 := by
        dsimp only [e]
        rw [if_neg hS]
      rw [he_eq]
  have he_tendsto : Tendsto e atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hB_uniform (ε / 2) hε2)
    refine ⟨N, fun n hn => ?_⟩
    let S : Set ℝ := Set.range (fun γ : Fin (p n) → ℝ =>
      if γ ∈ Theta0 p s n then B n γ else 0)
    have hSbd : BddAbove S := by
      refine ⟨ε / 2, ?_⟩
      rintro y ⟨γ, rfl⟩
      by_cases hγ : γ ∈ Theta0 p s n
      · simpa [hγ] using le_of_lt (hN n hn γ hγ)
      · simp [hγ]
        linarith
    have hsup_le : sSup S ≤ ε / 2 := by
      apply csSup_le
      · exact ⟨_, Set.mem_range_self (fun _ : Fin (p n) => (0 : ℝ))⟩
      · intro b hb
        rcases hb with ⟨γ, rfl⟩
        by_cases hγ : γ ∈ Theta0 p s n
        · simpa [hγ] using le_of_lt (hN n hn γ hγ)
        · simp [hγ]
          linarith
    have he_eq : e n = sSup S := by
      dsimp only [e, S]
      rw [if_pos hSbd]
    have he_le : e n ≤ ε / 2 := by
      rw [he_eq]
      exact hsup_le
    have he0 := he_nonneg n
    rw [Real.dist_eq]
    have habs : |e n - 0| = e n := by
      rw [sub_zero, abs_of_nonneg he0]
    rw [habs]
    linarith
  refine ⟨e, he_nonneg, he_tendsto, ?_⟩
  filter_upwards [hB_uniform 1 zero_lt_one] with n hB1
  intro γ hγ ω hF2 hF5
  let I : InfoMatrix (p n) := info n γ
  let f : ℝ → (Fin (p n) → ℝ) → ℝ := ell n ω
  let theta : ℝ := hatTheta n ω
  let ghat : Fin (p n) → ℝ := hatGamma n ω
  let w : Fin (p n) → ℝ := hatW n ω
  let ws : Fin (p n) → ℝ := wStar I
  let r2 : ℝ := C2 * eta2 n
  let r5 : ℝ := C5 * eta5 n
  let S : Set ℝ := Set.range (fun γ' : Fin (p n) → ℝ =>
    if γ' ∈ Theta0 p s n then B n γ' else 0)
  have hSbd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro y ⟨γ', rfl⟩
    by_cases hγ' : γ' ∈ Theta0 p s n
    · simpa [hγ'] using le_of_lt (hB1 γ' hγ')
    · simp [hγ']
  have he_eq : e n = sSup S := by
    dsimp only [e, S]
    rw [if_pos hSbd]
  have hB_le_e : B n γ ≤ e n := by
    rw [he_eq]
    have hmem : (if γ ∈ Theta0 p s n then B n γ else 0) ∈ S :=
      Set.mem_range_self γ
    have hle := le_csSup hSbd hmem
    simpa [hγ] using hle
  have hF2' : Statlib.HighDim.Vocabulary.l1Norm (w - ws) ≤ r2 := by
    simpa [evF2, r2, w, ws, I] using hF2
  have hF5' : hessianMaxDiff f theta ghat I ≤ r5 := by
    simpa [evF5, r5, f, theta, ghat, I] using hF5
  have hr2 : 0 ≤ r2 :=
    le_trans (Statlib.HighDim.Geometry.l1Norm_nonneg (w - ws)) hF2'
  have hH0 : 0 ≤ hessianMaxDiff f theta ghat I := by
    dsimp only [hessianMaxDiff]
    have h1 : 0 ≤ |dThetaTheta f theta ghat - I.tt| := abs_nonneg _
    exact le_trans h1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hr5 : 0 ≤ r5 := le_trans hH0 hF5'
  have h_tt : |dThetaTheta f theta ghat - I.tt| ≤ r5 := by
    have hle : |dThetaTheta f theta ghat - I.tt| ≤ hessianMaxDiff f theta ghat I := by
      dsimp only [hessianMaxDiff]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    exact le_trans hle hF5'
  have h_vec : ‖(fun j : Fin (p n) => dGammaTheta f theta ghat j - I.tg j)‖ ≤ r5 := by
    have hle : ‖(fun j : Fin (p n) => dGammaTheta f theta ghat j - I.tg j)‖ ≤
        hessianMaxDiff f theta ghat I := by
      dsimp only [hessianMaxDiff]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans hle hF5'
  have hD_diff : ∀ j : Fin (p n),
      |I.tg j - dGammaTheta f theta ghat j| ≤ r5 := by
    intro j
    have hcoord : |dGammaTheta f theta ghat j - I.tg j| ≤
        ‖(fun k : Fin (p n) => dGammaTheta f theta ghat k - I.tg k)‖ := by
      simpa using norm_le_pi_norm
        (fun k : Fin (p n) => dGammaTheta f theta ghat k - I.tg k) j
    rw [abs_sub_comm]
    exact le_trans hcoord h_vec
  have hItg_coord : ∀ j : Fin (p n), |I.tg j| ≤ ‖I.tg‖ := by
    intro j
    simpa using norm_le_pi_norm I.tg j
  have hD_bound : ∀ j : Fin (p n),
      |dGammaTheta f theta ghat j| ≤ ‖I.tg‖ + r5 := by
    intro j
    have hrew : dGammaTheta f theta ghat j =
        I.tg j - (I.tg j - dGammaTheta f theta ghat j) := by ring
    rw [hrew]
    have htri : |I.tg j - (I.tg j - dGammaTheta f theta ghat j)| ≤
        |I.tg j| + |I.tg j - dGammaTheta f theta ghat j| := by
      rw [sub_eq_add_neg]
      calc
        |I.tg j + -(I.tg j - dGammaTheta f theta ghat j)|
            ≤ |I.tg j| + |-(I.tg j - dGammaTheta f theta ghat j)| := abs_add_le _ _
        _ = |I.tg j| + |I.tg j - dGammaTheta f theta ghat j| := by rw [abs_neg]
    exact le_trans htri (add_le_add (hItg_coord j) (hD_diff j))
  let S1 : ℝ := ∑ j : Fin (p n),
    ws j * (I.tg j - dGammaTheta f theta ghat j)
  let S2 : ℝ := ∑ j : Fin (p n),
    (w j - ws j) * (-(dGammaTheta f theta ghat j))
  have hS1 : |S1| ≤ Statlib.HighDim.Vocabulary.l1Norm ws * r5 := by
    dsimp only [S1]
    exact Statlib.HighDim.Vocabulary.abs_sum_mul_le_l1Norm_mul_coord_bound
      ws (fun j => I.tg j - dGammaTheta f theta ghat j) r5 hr5 hD_diff
  have hBg : 0 ≤ ‖I.tg‖ + r5 := add_nonneg (norm_nonneg _) hr5
  have hS2 : |S2| ≤ r2 * (‖I.tg‖ + r5) := by
    have hcoord : ∀ j : Fin (p n),
        |-(dGammaTheta f theta ghat j)| ≤ ‖I.tg‖ + r5 := by
      intro j
      rw [abs_neg]
      exact hD_bound j
    have hbase := Statlib.HighDim.Vocabulary.abs_sum_mul_le_l1Norm_mul_coord_bound
      (fun j => w j - ws j) (fun j => -(dGammaTheta f theta ghat j))
      (‖I.tg‖ + r5) hBg hcoord
    have hmul := mul_le_mul_of_nonneg_right hF2' hBg
    exact le_trans hbase hmul
  have hdiff : hatI f theta ghat w - Ipartial I =
      (dThetaTheta f theta ghat - I.tt) + (S1 + S2) := by
    have hsum : S1 + S2 =
        (∑ j : Fin (p n), ws j * I.tg j) -
          (∑ j : Fin (p n), w j * dGammaTheta f theta ghat j) := by
      dsimp only [S1, S2]
      rw [← Finset.sum_add_distrib]
      calc
        (∑ j : Fin (p n), (ws j * (I.tg j - dGammaTheta f theta ghat j) +
            (w j - ws j) * (-(dGammaTheta f theta ghat j))))
            = ∑ j : Fin (p n),
                (ws j * I.tg j - w j * dGammaTheta f theta ghat j) := by
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = (∑ j : Fin (p n), ws j * I.tg j) -
              (∑ j : Fin (p n), w j * dGammaTheta f theta ghat j) := by
              rw [Finset.sum_sub_distrib]
    dsimp only [hatI, Ipartial, ws]
    rw [hsum]
    ring
  have hpoint : |hatI f theta ghat w - Ipartial I| ≤
      r5 + Statlib.HighDim.Vocabulary.l1Norm ws * r5 +
        r2 * (‖I.tg‖ + r5) := by
    rw [hdiff]
    have houter := abs_add_le (dThetaTheta f theta ghat - I.tt) (S1 + S2)
    have hinner := abs_add_le S1 S2
    have hcomb : |dThetaTheta f theta ghat - I.tt| + |S1 + S2| ≤
        r5 + (Statlib.HighDim.Vocabulary.l1Norm ws * r5 +
          r2 * (‖I.tg‖ + r5)) := by
      have hS12 : |S1 + S2| ≤
          Statlib.HighDim.Vocabulary.l1Norm ws * r5 +
            r2 * (‖I.tg‖ + r5) := le_trans hinner (add_le_add hS1 hS2)
      exact add_le_add h_tt hS12
    have htotal : |(dThetaTheta f theta ghat - I.tt) + (S1 + S2)| ≤
        |dThetaTheta f theta ghat - I.tt| + |S1 + S2| := houter
    linarith
  have heta2_nonneg : 0 ≤ eta2 n := by
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hC2 hneg
    linarith
  have heta5_nonneg : 0 ≤ eta5 n := by
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hC5 hneg
    linarith
  have hr2_eq : r2 = C2 * |eta2 n| := by
    dsimp only [r2]
    rw [abs_of_nonneg heta2_nonneg]
  have hr5_eq : r5 = C5 * |eta5 n| := by
    dsimp only [r5]
    rw [abs_of_nonneg heta5_nonneg]
  have hpointB : |hatI f theta ghat w - Ipartial I| ≤ B n γ := by
    calc |hatI f theta ghat w - Ipartial I|
        ≤ r5 + Statlib.HighDim.Vocabulary.l1Norm ws * r5 +
            r2 * (‖I.tg‖ + r5) := hpoint
      _ = B n γ := by
        rw [hr5_eq, hr2_eq]
        dsimp only [B, ws, I]
        ring
  exact le_trans (by simpa only [f, theta, ghat, w, I] using hpointB) hB_le_e
  /- @proof-region region.target-node.session.51d7a9f99e5a9a75 end -/

end Statlib.Imported

