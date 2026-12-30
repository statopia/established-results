import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_2_1
    {OmegaData OmegaB OmegaCopy : Type*}
    [MeasurableSpace OmegaData] [MeasurableSpace OmegaB] [MeasurableSpace OmegaCopy]
    (P : ProbabilityMeasure OmegaData) (Q : ProbabilityMeasure OmegaB)
    (R : ProbabilityMeasure OmegaCopy)
    (nu : Measure ℝ) (hnu : nu ≠ 0)
    (hOpen : IsOpen (t21NaturalSpace nu))
    (hInterval : Convex ℝ (t21NaturalSpace nu))
    (hMinimal : StrictConvexOn ℝ (t21NaturalSpace nu) (t21Cumulant nu))
    (K : ℕ) (signal : T21Signal (t21NaturalSpace nu) K)
    (Y : (n : ℕ) → Fin n → OmegaData → ℝ)
    (hYMeas : ∀ (n : ℕ) (i : Fin n), Measurable (Y n i))
    (hYIndep : ∀ n : ℕ, 0 < n → iIndepFun (Y n) (P : Measure OmegaData))
    (hYLaw : ∀ (n : ℕ) (i : Fin n),
      Measure.map (Y n i) (P : Measure OmegaData) =
        t21Law nu (signal.value (t21Time i)))
    (c : ℕ → ℝ) (hcPos : ∀ n : ℕ, 0 < n → 0 < c n)
    (hcZero : Tendsto c atTop (𝓝 0))
    (hcRate : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (3 : ℕ) / c n)
      atTop (𝓝 0))
    (B : ℝ≥0 → OmegaB → ℝ) (hB : T21StandardBrownian (Q : Measure OmegaB) B) :
    let M : OmegaB → ℝ := t21BrownianScan B 0 1
    let limit : OmegaB → ℝ := fun w : OmegaB =>
      ⨆ k : Fin (K + 1), t21BrownianScan B (signal.tau k.castSucc) (signal.tau k.succ) w
    T21ConvergesInLaw P Q (fun (n : ℕ) (w : OmegaData) =>
      t21Statistic nu signal (c n) (fun i : Fin n => Y n i w)) limit ∧
    T21StochLE (Q : Measure OmegaB) (Q : Measure OmegaB) limit M ∧
    (∀ copies : Fin (K + 1) → OmegaCopy → ℝ,
      iIndepFun copies (R : Measure OmegaCopy) →
      (∀ k : Fin (K + 1), IdentDistrib (copies k) M (R : Measure OmegaCopy) (Q : Measure OmegaB)) →
      T21StochLE (R : Measure OmegaCopy) (Q : Measure OmegaB)
        (fun w : OmegaCopy => ⨆ k : Fin (K + 1),
          copies k w - Real.sqrt (2 * Real.log (1 / (signal.tau k.succ - signal.tau k.castSucc))))
        limit)
:= by
  /- @proof-region region.root.f33cc7327f98 begin -/
  classical
  dsimp only
  have htau_lo (i : Fin (K + 2)) : 0 ≤ signal.tau i := by
    rw [← signal.tau_zero]
    exact signal.tau_strict.monotone (Fin.zero_le i)
  have htau_hi (i : Fin (K + 2)) : signal.tau i ≤ 1 := by
    rw [← signal.tau_last]
    exact signal.tau_strict.monotone (Fin.le_last i)
  have htau_lt (k : Fin (K + 1)) : signal.tau k.castSucc < signal.tau k.succ := by
    apply signal.tau_strict
    change k.val < k.val + 1
    omega
  have htime_mono (n : ℕ) : Monotone (t21Time : Fin n → ℝ) := by
    intro i j hij
    unfold t21Time
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  have htime_hi (n : ℕ) (i : Fin n) : t21Time i ≤ 1 := by
    have hi := i.isLt
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [t21Time, div_le_iff₀ hn, one_mul]
    exact_mod_cast (show i.val + 1 ≤ n by omega)
  have hContig (n : ℕ) (k : Fin (K + 1)) (i l j : Fin n)
      (hil : i ≤ l) (hlj : l ≤ j) (hi : signal.inSegment k (t21Time i))
      (hj : signal.inSegment k (t21Time j)) : signal.inSegment k (t21Time l) := by
    refine ⟨hi.1.trans (htime_mono n hil), ?_⟩
    rcases hj.2 with hj | ⟨_, hk⟩
    · exact Or.inl ((htime_mono n hlj).trans_lt hj)
    · have hh : signal.tau k.succ = 1 := by subst k; exact signal.tau_last
      rcases lt_or_eq_of_le (htime_hi n l) with h | h
      · exact Or.inl (hh ▸ h)
      · exact Or.inr ⟨h, hk⟩
  have hDisjoint (n : ℕ) (i : Fin n) (k m : Fin (K + 1))
      (hk : signal.inSegment k (t21Time i)) (hm : signal.inSegment m (t21Time i)) :
      k = m := by
    have hnot (u v : Fin (K + 1)) (huv : u < v)
        (hu : signal.inSegment u (t21Time i)) (hv : signal.inSegment v (t21Time i)) : False := by
      rcases hu.2 with hu | ⟨_, hu⟩
      · have hs : u.succ ≤ v.castSucc := huv
        exact (not_lt_of_ge ((signal.tau_strict.monotone hs).trans hv.1)) hu
      · exact (not_lt_of_ge (Fin.le_last v)) (hu ▸ huv)
    rcases lt_trichotomy k m with h | h | h
    · exact (hnot k m h hk hm).elim
    · exact h
    · exact (hnot m k h hm hk).elim
  have hLevel (n : ℕ) (k : Fin (K + 1)) (i : Fin n)
      (hk : signal.inSegment k (t21Time i)) : signal.value (t21Time i) = signal.level k := by
    unfold T21Signal.value
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro m _ hmk
      exact if_neg (fun hm => hmk (hDisjoint n i m k hm hk))
    · simp
  have hCover (n : ℕ) (i : Fin n) : ∃ k : Fin (K + 1), signal.inSegment k (t21Time i) := by
    rcases lt_or_eq_of_le (htime_hi n i) with hlt | heq
    · let s : Finset (Fin (K + 2)) := Finset.univ.filter (fun j => t21Time i < signal.tau j)
      have hs : s.Nonempty := ⟨Fin.last (K + 1), by simp [s, signal.tau_last, hlt]⟩
      let j := s.min' hs
      have hj : t21Time i < signal.tau j := (Finset.mem_filter.mp (s.min'_mem hs)).2
      have hzero : 0 ≤ t21Time i := by unfold t21Time; positivity
      have hj0 : j ≠ 0 := by
        intro hh
        rw [hh, signal.tau_zero] at hj
        exact (not_lt_of_ge hzero) hj
      let k := j.pred hj0
      have hks : k.succ = j := Fin.succ_pred j hj0
      refine ⟨k, ?_, Or.inl (hks.symm ▸ hj)⟩
      by_contra! hn
      have hm : k.castSucc ∈ s := by simp [s, hn]
      have hh : j ≤ k.castSucc := s.min'_le _ hm
      rw [← hks] at hh
      change k.val + 1 ≤ k.val at hh
      omega
    · refine ⟨Fin.last K, ?_, Or.inr ⟨heq, rfl⟩⟩
      rw [heq]
      exact htau_hi _
  have hApprox := uniform_likelihood_approximation_b1a95bb7 P nu hnu hOpen hInterval
    hMinimal K signal Y hYMeas hYIndep hYLaw hCover hDisjoint hContig hLevel c hcPos hcRate
  let mu (theta : ℝ) : ℝ := ∫ x : ℝ, x ∂(t21Law nu theta)
  let sigma (theta : ℝ) : ℝ := Real.sqrt (variance (id : ℝ → ℝ) (t21Law nu theta))
  let standard (theta x : ℝ) : ℝ := (x - mu theta) / sigma theta
  let X (n : ℕ) (i : Fin n) (w : OmegaData) : ℝ :=
    standard (signal.value (t21Time i)) (Y n i w)
  have hStandardMeas (theta : ℝ) : Measurable (standard theta) :=
    (measurable_id.sub measurable_const).div_const _
  have hXMeas (n : ℕ) (i : Fin n) : Measurable (X n i) :=
    (hStandardMeas _).comp (hYMeas n i)
  have hXIndep (n : ℕ) (hn : 0 < n) : iIndepFun (X n) (P : Measure OmegaData) :=
    (hYIndep n hn).comp (fun i : Fin n => standard (signal.value (t21Time i)))
      (fun i => hStandardMeas _)
  have hXMap (n : ℕ) (k : Fin (K + 1)) (i : Fin n)
      (hi : signal.inSegment k (t21Time i)) :
      Measure.map (X n i) (P : Measure OmegaData) =
        Measure.map (standard (signal.level k)) (t21Law nu (signal.level k)) := by
    change Measure.map (standard (signal.value (t21Time i)) ∘ Y n i) (P : Measure OmegaData) = _
    rw [← Measure.map_map (hStandardMeas _) (hYMeas n i), hYLaw, hLevel n k i hi]
  let block (n : ℕ) (k : Fin (K + 1)) : Finset (Fin n) :=
    Finset.univ.filter (fun i => signal.inSegment k (t21Time i))
  let m (n : ℕ) (k : Fin (K + 1)) := (block n k).card
  let e (n : ℕ) (k : Fin (K + 1)) : Fin (m n k) ≃o (block n k : Set (Fin n)) :=
    (block n k).orderIsoOfFin rfl
  let idx (n : ℕ) (k : Fin (K + 1)) (i : Fin (m n k)) : Fin n := (e n k i).val
  have hBlockMem (n : ℕ) (k : Fin (K + 1)) (i : Fin n) :
      i ∈ block n k ↔ signal.inSegment k (t21Time i) := by simp [block]
  have hIdxMem (n : ℕ) (k : Fin (K + 1)) (i : Fin (m n k)) :
      signal.inSegment k (t21Time (idx n k i)) :=
    (hBlockMem n k _).mp (e n k i).property
  let rowIdx (n : ℕ) (p : Sigma (fun k : Fin (K + 1) => Fin (m n k))) : Fin n :=
    idx n p.1 p.2
  have hRowIdx (n : ℕ) : Function.Bijective (rowIdx n) := by
    constructor
    · rintro ⟨k, i⟩ ⟨l, j⟩ h
      change idx n k i = idx n l j at h
      have hkl := hDisjoint n (idx n k i) k l (hIdxMem n k i) (h ▸ hIdxMem n l j)
      subst l
      have hij : i = j := (e n k).injective (Subtype.ext h)
      subst j
      rfl
    · intro i
      obtain ⟨k, hk⟩ := hCover n i
      let h : (block n k : Set (Fin n)) := ⟨i, (hBlockMem n k i).mpr hk⟩
      exact ⟨⟨k, (e n k).symm h⟩, congrArg Subtype.val ((e n k).apply_symm_apply h)⟩
  have hSize (n : ℕ) (_ : 0 < n) : (∑ k : Fin (K + 1), m n k) = n := by
    have hh := Fintype.card_congr (Equiv.ofBijective (rowIdx n) (hRowIdx n))
    simpa [Fintype.card_sigma] using hh
  let Xb (n : ℕ) (k : Fin (K + 1)) (i : Fin (m n k)) := X n (idx n k i)
  have hXbMeas (n : ℕ) (_ : 0 < n) (k : Fin (K + 1)) (i : Fin (m n k)) :
      Measurable (Xb n k i) := hXMeas _ _
  have hXbIndep (n : ℕ) (hn : 0 < n) :
      iIndepFun (fun p : Sigma (fun k : Fin (K + 1) => Fin (m n k)) => Xb n p.1 p.2)
        (P : Measure OmegaData) :=
    iIndepFun.precomp (hRowIdx n).1 (hXIndep n hn)
  have hIdxLe (n : ℕ) (k : Fin (K + 1)) (i j : Fin (m n k)) :
      idx n k i ≤ idx n k j ↔ i ≤ j := (e n k).le_iff_le
  let emb (n : ℕ) (k : Fin (K + 1)) : Fin (m n k) ↪ Fin n :=
    ⟨idx n k, fun _ _ h => (e n k).injective (Subtype.ext h)⟩
  have hMapIcc (n : ℕ) (k : Fin (K + 1)) (i j : Fin (m n k)) :
      (Finset.Icc i j).map (emb n k) = Finset.Icc (idx n k i) (idx n k j) := by
    ext l
    simp only [Finset.mem_map, Finset.mem_Icc]
    constructor
    · rintro ⟨u, ⟨hi, hj⟩, rfl⟩
      exact ⟨(hIdxLe n k i u).mpr hi, (hIdxLe n k u j).mpr hj⟩
    · rintro ⟨hi, hj⟩
      have hm := hContig n k _ _ _ hi hj (hIdxMem n k i) (hIdxMem n k j)
      let v : (block n k : Set (Fin n)) := ⟨l, (hBlockMem n k l).mpr hm⟩
      let u := (e n k).symm v
      have huv : idx n k u = l := congrArg Subtype.val ((e n k).apply_symm_apply v)
      exact ⟨u, ⟨(hIdxLe n k i u).mp (huv.symm ▸ hi),
        (hIdxLe n k u j).mp (huv.symm ▸ hj)⟩, huv⟩
  have hCardIcc {n : ℕ} (i j : Fin n) : (Finset.Icc i j).card = j.val + 1 - i.val := by
    have hh : (Finset.Icc i j).map Fin.valEmbedding = Finset.Icc i.val j.val := by
      ext a
      simp only [Finset.mem_map, Finset.mem_Icc]
      constructor
      · rintro ⟨l, ⟨hi, hj⟩, rfl⟩
        exact ⟨hi, hj⟩
      · rintro ⟨hi, hj⟩
        exact ⟨⟨a, lt_of_le_of_lt hj j.isLt⟩, ⟨hi, hj⟩, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, hh, Nat.card_Icc]
  have hLen (n : ℕ) (k : Fin (K + 1)) (i j : Fin (m n k)) (hij : i ≤ j) :
      (idx n k j).val - (idx n k i).val + 1 = j.val - i.val + 1 := by
    have h := congrArg Finset.card (hMapIcc n k i j)
    rw [Finset.card_map, hCardIcc, hCardIcc] at h
    have hle : (idx n k i).val ≤ (idx n k j).val := (hIdxLe n k i j).mpr hij
    change i.val ≤ j.val at hij
    omega
  have hSum (n : ℕ) (k : Fin (K + 1)) (i j : Fin (m n k)) (w : OmegaData) :
      (Finset.Icc (idx n k i) (idx n k j)).sum (fun l => X n l w) =
        (Finset.Icc i j).sum (fun l => Xb n k l w) := by
    rw [← hMapIcc, Finset.sum_map]
    rfl
  let L (k : Fin (K + 1)) : ℝ := signal.tau k.succ - signal.tau k.castSucc
  have hLpos (k : Fin (K + 1)) : 0 < L k := sub_pos.mpr (htau_lt k)
  have hLle (k : Fin (K + 1)) : L k ≤ 1 := by
    dsimp [L]
    linarith [htau_lo k.castSucc, htau_hi k.succ]
  have hRatio (k : Fin (K + 1)) : Tendsto (fun n : ℕ => (m n k : ℝ) / n)
      atTop (𝓝 (L k)) := by
    let a := signal.tau k.castSucc
    let b := signal.tau k.succ
    have ha : 0 ≤ a := htau_lo _
    have hab : a < b := htau_lt _
    have hb : b ≤ 1 := htau_hi _
    have hbpos : 0 < b := ha.trans_lt hab
    have hlast : k = Fin.last K → b = 1 := by
      intro hk
      subst k
      exact signal.tau_last
    have hbd (n : ℕ) (hn : 0 < n) : |(m n k : ℝ) / n - L k| ≤ 1 / n := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      let lo : ℕ := max 1 ⌈a * (n : ℝ)⌉₊
      let hi : ℕ := if k = Fin.last K then n + 1 else ⌈b * (n : ℝ)⌉₊
      have hlo : a * (n : ℝ) ≤ (lo : ℝ) ∧ (lo : ℝ) ≤ a * (n : ℝ) + 1 := by
        have h1 : (1 : ℝ) ≤ a * (n : ℝ) + 1 := by
          linarith [mul_nonneg ha hnR.le]
        have h2 : (⌈a * (n : ℝ)⌉₊ : ℝ) ≤ a * (n : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (mul_nonneg ha hnR.le)).le
        refine ⟨(Nat.le_ceil _).trans ?_, ?_⟩
        · exact_mod_cast (show ⌈a * (n : ℝ)⌉₊ ≤ lo from le_max_right _ _)
        · rcases le_total 1 ⌈a * (n : ℝ)⌉₊ with hh | hh
          · simpa [lo, max_eq_right hh] using h2
          · simpa [lo, max_eq_left hh] using h1
      have hhi : b * (n : ℝ) ≤ (hi : ℝ) ∧ (hi : ℝ) ≤ b * (n : ℝ) + 1 := by
        by_cases hk : k = Fin.last K
        · simp [hi, hk, hlast hk]
        · simp only [hi, if_neg hk]
          exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (mul_nonneg hbpos.le hnR.le)).le⟩
      have hlo1 : 1 ≤ lo := le_max_left _ _
      have hhin : hi ≤ n + 1 := by
        by_cases hk : k = Fin.last K
        · simp [hi, hk]
        · have hn' : ⌈b * (n : ℝ)⌉₊ ≤ n :=
            Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right hb hnR.le)
          simp only [hi, if_neg hk]
          omega
      have hle : lo ≤ hi := by
        have hhi1 : 1 ≤ hi := by
          have hp : (0 : ℝ) < hi := (mul_pos hbpos hnR).trans_le hhi.1
          exact_mod_cast hp
        exact max_le hhi1 (Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_right hab.le hnR.le).trans hhi.1))
      let f : Fin n ↪ ℕ := ⟨fun i => i.val + 1, by
        intro i j hh
        apply Fin.ext
        change i.val + 1 = j.val + 1 at hh
        omega⟩
      have hm : (block n k).map f = Finset.Ico lo hi := by
        ext r
        simp only [Finset.mem_map, Finset.mem_Ico, hBlockMem]
        have hseg (i : Fin n) : signal.inSegment k (t21Time i) ↔ lo ≤ i.val + 1 ∧ i.val + 1 < hi := by
          have hlow : a ≤ t21Time i ↔ lo ≤ i.val + 1 := by
            rw [t21Time, le_div_iff₀ hnR]
            exact Nat.ceil_le.symm.trans ⟨fun h => max_le (by omega) h, fun h => (le_max_right _ _).trans h⟩
          by_cases hk : k = Fin.last K
          · have he : signal.inSegment k (t21Time i) ↔ a ≤ t21Time i := by
              refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
              change t21Time i < b ∨ t21Time i = 1 ∧ k = Fin.last K
              rw [hlast hk]
              rcases lt_or_eq_of_le (htime_hi n i) with hh | hh
              · exact Or.inl hh
              · exact Or.inr ⟨hh, hk⟩
            rw [he, hlow]
            have hl : i.val < n := i.isLt
            simp [hi, hk, hl]
          · change (a ≤ t21Time i ∧ (t21Time i < b ∨ t21Time i = 1 ∧ k = Fin.last K)) ↔ _
            rw [hlow]
            simp only [hk, and_false, or_false, hi, if_false]
            rw [Nat.lt_ceil, t21Time, div_lt_iff₀ hnR]
        constructor
        · rintro ⟨i, h, rfl⟩
          exact (hseg i).mp h
        · rintro ⟨hrlo, hrhi⟩
          have h1 : 0 < r := by omega
          have h2 : r - 1 < n := by omega
          let i : Fin n := ⟨r - 1, h2⟩
          have hir : i.val + 1 = r := by change r - 1 + 1 = r; omega
          exact ⟨i, (hseg i).mpr (hir.symm ▸ ⟨hrlo, hrhi⟩), hir⟩
      have hc : (m n k : ℝ) = (hi : ℝ) - (lo : ℝ) := by
        change ((block n k).card : ℝ) = _
        rw [← Finset.card_map f, hm, Nat.card_Ico, Nat.cast_sub hle]
      rw [abs_le, hc]
      change -(1 / (n : ℝ)) ≤ ((hi : ℝ) - (lo : ℝ)) / n - (b - a) ∧ _
      constructor
      · have hh : (b - a) - 1 / (n : ℝ) ≤ ((hi : ℝ) - (lo : ℝ)) / n := by
          apply (le_div_iff₀ hnR).2
          have hn0 := ne_of_gt hnR
          field_simp
          nlinarith [hlo.2, hhi.1]
        linarith
      · have hh : ((hi : ℝ) - (lo : ℝ)) / n ≤ (b - a) + 1 / (n : ℝ) := by
          apply (div_le_iff₀ hnR).2
          have hn0 := ne_of_gt hnR
          field_simp
          nlinarith [hlo.1, hhi.2]
        linarith
    have hh : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    rw [Metric.tendsto_atTop]
    intro eps heps
    have he : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) < eps := hh.eventually (gt_mem_nhds heps)
    have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
    apply eventually_atTop.mp
    filter_upwards [he, hn] with n hen hnn
    exact lt_of_le_of_lt (by rw [Real.dist_eq]; exact hbd n hnn) hen
  let E (a b : ℝ) (w : OmegaB) : EReal :=
    sSup {z : EReal | ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧
      z = ((|B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) -
        Real.sqrt (2 * Real.log (Real.exp 1 / (t - s))) : ℝ) : EReal)}
  let S (w : OmegaB) : ℝ :=
    ⨆ k : Fin (K + 1), t21BrownianScan B (signal.tau k.castSucc) (signal.tau k.succ) w
  have hRep (k : Fin (K + 1)) := brownian_scan_representation_f2b47043 Q B hB
    (signal.tau k.castSucc) (signal.tau k.succ) (htau_lo _) (htau_lt k) (htau_hi _)
  have hFull := brownian_scan_representation_f2b47043 Q B hB 0 1
    (by norm_num) (by norm_num) (by norm_num)
  have hSM : AEMeasurable S (Q : Measure OmegaB) :=
    AEMeasurable.iSup (fun k => (hRep k).2.1.2.1)
  have hfinite (k : Fin (K + 1)) : ∀ᵐ w ∂(Q : Measure OmegaB),
      ⊥ < E (signal.tau k.castSucc) (signal.tau k.succ) w ∧
      E (signal.tau k.castSucc) (signal.tau k.succ) w < ⊤ :=
    (hRep k).2.1.1
  have hFullFinite : ∀ᵐ w ∂(Q : Measure OmegaB), ⊥ < E 0 1 w ∧ E 0 1 w < ⊤ :=
    hFull.2.1.1
  have hUpper : T21StochLE (Q : Measure OmegaB) (Q : Measure OmegaB) S
      (t21BrownianScan B 0 1) := by
    have hall : ∀ᵐ w ∂(Q : Measure OmegaB), ∀ k : Fin (K + 1),
        ⊥ < E (signal.tau k.castSucc) (signal.tau k.succ) w ∧
        E (signal.tau k.castSucc) (signal.tau k.succ) w < ⊤ := by
      exact ae_all_iff.mpr hfinite
    have hpt : ∀ᵐ w ∂(Q : Measure OmegaB), S w ≤ t21BrownianScan B 0 1 w := by
      filter_upwards [hall, hFullFinite] with w hw hfull
      apply ciSup_le
      intro k
      change (E (signal.tau k.castSucc) (signal.tau k.succ) w).toReal ≤ (E 0 1 w).toReal
      refine EReal.toReal_le_toReal ?_ (ne_of_gt (hw k).1) (ne_of_lt hfull.2)
      apply sSup_le_sSup
      rintro z ⟨s, t, hs, hst, ht, rfl⟩
      exact ⟨s, t, (htau_lo _).trans hs, hst, ht.trans (htau_hi _), rfl⟩
    intro x
    apply measure_mono_ae
    filter_upwards [hpt] with w hw hx
    exact lt_of_lt_of_le hx hw
  let p (u : ℝ) : ℝ := Real.sqrt (2 * Real.log (Real.exp 1 / u))
  let scoreB (w : OmegaB) (s t : ℝ) : ℝ :=
    |B t.toNNReal w - B s.toNNReal w| / Real.sqrt (t - s) - p (t - s)
  let Ed (d : ℝ) (k : Fin (K + 1)) (w : OmegaB) : EReal :=
    sSup {z : EReal | ∃ s t : ℝ, signal.tau k.castSucc ≤ s ∧ s < t ∧
      t ≤ signal.tau k.succ ∧ d * L k ≤ t - s ∧ z = (scoreB w s t : EReal)}
  let Sd (d : ℝ) (w : OmegaB) : ℝ := ⨆ k, (Ed d k w).toReal
  have hEdFinite (d : ℝ) (hd : d ≤ 1) (k : Fin (K + 1)) (w : OmegaB)
      (hw : E (signal.tau k.castSucc) (signal.tau k.succ) w < ⊤) :
      ⊥ < Ed d k w ∧ Ed d k w ≤ E (signal.tau k.castSucc) (signal.tau k.succ) w := by
    constructor
    · have hmem : (scoreB w (signal.tau k.castSucc) (signal.tau k.succ) : EReal) ∈
          {z : EReal | ∃ s t : ℝ, signal.tau k.castSucc ≤ s ∧ s < t ∧
            t ≤ signal.tau k.succ ∧ d * L k ≤ t - s ∧ z = (scoreB w s t : EReal)} :=
        ⟨_, _, le_rfl, htau_lt k, le_rfl, by simpa using mul_le_mul_of_nonneg_right hd (hLpos k).le, rfl⟩
      exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)) (le_sSup hmem)
    · apply sSup_le_sSup
      rintro z ⟨s, t, hs, hst, ht, _, rfl⟩
      exact ⟨s, t, hs, hst, ht, rfl⟩
  have hSNonneg : ∀ᵐ w ∂(Q : Measure OmegaB), 0 ≤ S w := by
    let k : Fin (K + 1) := 0
    filter_upwards [(hRep k).2.1.2.2] with w hw
    exact hw.trans (le_ciSup (Set.finite_range (fun k : Fin (K + 1) =>
      t21BrownianScan B (signal.tau k.castSucc) (signal.tau k.succ) w)).bddAbove k)
  have hSdTendsto (d : ℕ → ℝ) (hdle : ∀ j, d j ≤ 1)
      (hdmono : Antitone d) (hdt : Tendsto d atTop (𝓝 0)) :
      ∀ᵐ w ∂(Q : Measure OmegaB), Tendsto (fun j => Sd (d j) w) atTop (𝓝 (S w)) := by
    have hall := ae_all_iff.mpr hfinite
    filter_upwards [hall] with w hw
    have hf (j : ℕ) (k : Fin (K + 1)) :=
      hEdFinite (d j) (hdle j) k w (hw k).2
    have htop (j : ℕ) (k : Fin (K + 1)) : Ed (d j) k w ≠ ⊤ :=
      ne_of_lt ((hf j k).2.trans_lt (hw k).2)
    have hbot (j : ℕ) (k : Fin (K + 1)) : Ed (d j) k w ≠ ⊥ := ne_of_gt (hf j k).1
    have hup (j : ℕ) : Sd (d j) w ≤ S w := by
      apply ciSup_le
      intro k
      have h := EReal.toReal_le_toReal (hf j k).2 (hbot j k) (ne_of_lt (hw k).2)
      exact h.trans (le_ciSup (Set.finite_range (fun k : Fin (K + 1) =>
        t21BrownianScan B (signal.tau k.castSucc) (signal.tau k.succ) w)).bddAbove k)
    have hm : Monotone (fun j => Sd (d j) w) := by
      intro i j hij
      apply ciSup_le
      intro k
      have h : Ed (d i) k w ≤ Ed (d j) k w := by
        apply sSup_le_sSup
        rintro z ⟨s, t, hs, hst, ht, hlen, hz⟩
        exact ⟨s, t, hs, hst, ht,
          (mul_le_mul_of_nonneg_right (hdmono hij) (hLpos k).le).trans hlen, hz⟩
      exact (EReal.toReal_le_toReal h (hbot i k) (htop j k)).trans
        (le_ciSup (Set.finite_range (fun k => (Ed (d j) k w).toReal)).bddAbove k)
    have hbd : BddAbove (Set.range (fun j => Sd (d j) w)) := ⟨S w, by
      rintro _ ⟨j, rfl⟩
      exact hup j⟩
    have heq : (⨆ j, Sd (d j) w) = S w := by
      refine le_antisymm (ciSup_le hup) ?_
      apply ciSup_le
      intro k
      have hE : E (signal.tau k.castSucc) (signal.tau k.succ) w ≤
          ((⨆ j, Sd (d j) w : ℝ) : EReal) := by
        apply sSup_le
        rintro z ⟨s, t, hs, hst, ht, rfl⟩
        have hpos : 0 < (t - s) / L k := div_pos (sub_pos.mpr hst) (hLpos k)
        obtain ⟨j, hj⟩ := (hdt.eventually (gt_mem_nhds hpos)).exists
        have hlen : d j * L k ≤ t - s := (lt_div_iff₀ (hLpos k)).mp hj |>.le
        have hsc : (scoreB w s t : EReal) ≤ Ed (d j) k w :=
          le_sSup ⟨s, t, hs, hst, ht, hlen, rfl⟩
        rw [← EReal.coe_toReal (htop j k) (hbot j k)] at hsc
        refine hsc.trans (EReal.coe_le_coe_iff.mpr ?_)
        exact (le_ciSup (Set.finite_range (fun k => (Ed (d j) k w).toReal)).bddAbove k).trans
          (le_ciSup hbd j)
      have hh := EReal.toReal_le_toReal hE (ne_of_gt (hw k).1) (EReal.coe_ne_top _)
      simpa using hh
    rw [← heq]
    exact tendsto_atTop_ciSup hm hbd
  let shift (k : Fin (K + 1)) := Real.sqrt (2 * Real.log (1 / L k))
  have hTransfer (U : Fin (K + 1) → OmegaB → ℝ)
      (hUIndep : iIndepFun U (Q : Measure OmegaB))
      (hULaw : ∀ k, IdentDistrib (U k) (t21BrownianScan B 0 1)
        (Q : Measure OmegaB) (Q : Measure OmegaB))
      (hUle : ∀ᵐ w ∂(Q : Measure OmegaB), (⨆ k, U k w - shift k) ≤ S w)
      (copies : Fin (K + 1) → OmegaCopy → ℝ)
      (hCopies : iIndepFun copies (R : Measure OmegaCopy))
      (hCopiesLaw : ∀ k, IdentDistrib (copies k) (t21BrownianScan B 0 1)
        (R : Measure OmegaCopy) (Q : Measure OmegaB)) :
      T21StochLE (R : Measure OmegaCopy) (Q : Measure OmegaB)
        (fun w => ⨆ k, copies k w - shift k) S := by
    have hcm : ∀ k, AEMeasurable (copies k) (R : Measure OmegaCopy) :=
      fun k => (hCopiesLaw k).aemeasurable_fst
    have hum : ∀ k, AEMeasurable (U k) (Q : Measure OmegaB) :=
      fun k => (hULaw k).aemeasurable_fst
    have hjoint : IdentDistrib (fun w k => copies k w) (fun w k => U k w)
        (R : Measure OmegaCopy) (Q : Measure OmegaB) := by
      refine ⟨aemeasurable_pi_iff.mpr hcm, aemeasurable_pi_iff.mpr hum, ?_⟩
      rw [(iIndepFun_iff_map_fun_eq_pi_map hcm).mp hCopies,
        (iIndepFun_iff_map_fun_eq_pi_map hum).mp hUIndep]
      congr 1
      funext k
      exact (hCopiesLaw k).map_eq.trans (hULaw k).map_eq.symm
    let F (v : Fin (K + 1) → ℝ) : ℝ := ⨆ k, v k - shift k
    have hF : Measurable F := Measurable.iSup (fun k => (measurable_pi_apply k).sub_const _)
    intro x
    have heq := (hjoint.comp hF).measure_mem_eq (s := Set.Ioi x) measurableSet_Ioi
    change (R : Measure OmegaCopy) {w | x < ⨆ k, copies k w - shift k} =
      (Q : Measure OmegaB) {w | x < ⨆ k, U k w - shift k} at heq
    rw [heq]
    apply measure_mono_ae
    filter_upwards [hUle] with w hw hx
    exact lt_of_lt_of_le hx hw
  refine ⟨?_, hUpper, ?_⟩
  · let A (n : ℕ) (w : OmegaData) := t21Statistic nu signal (c n) (fun i => Y n i w)
    let r {n : ℕ} (i j : Fin n) : ℝ := ((j.val - i.val + 1 : ℕ) : ℝ)
    let score (n : ℕ) (i j : Fin n) (w : OmegaData) : ℝ :=
      |(Finset.Icc i j).sum (fun l => X n l w)| / Real.sqrt (r i j) - p (r i j / n)
    let T (n : ℕ) := {q : Fin (K + 1) × Fin n × Fin n //
      q.2.1 ≤ q.2.2 ∧ signal.inSegment q.1 (t21Time q.2.1) ∧
        signal.inSegment q.1 (t21Time q.2.2) ∧ c n ≤ r q.2.1 q.2.2 / n}
    let D (n : ℕ) (w : OmegaData) : ℝ := ⨆ q : T n, score n q.1.2.1 q.1.2.2 w
    let Db (d : ℝ) (n : ℕ) (w : OmegaData) : ℝ :=
      if 0 < n then
        sSup {z : ℝ | ∃ (k : Fin (K + 1)) (i j : Fin (m n k)),
          i ≤ j ∧ d ≤ r i j / (m n k : ℝ) ∧
          z = |(Finset.Icc i j).sum (fun l => Xb n k l w)| / Real.sqrt (r i j) - p (r i j / n)}
      else 0
    let Bad (eps delta : ℝ) (n : ℕ) : Set OmegaData := {w | ∃ i j : Fin n,
      i ≤ j ∧ c n ≤ r i j / n ∧ r i j / n ≤ delta ∧ eps < score n i j w}
    have hScoreEq (n : ℕ) (i j : Fin n) (w : OmegaData) :
        score n i j w = |(Finset.Icc i j).sum (fun l => X n l w)| / Real.sqrt (r i j) -
          Real.sqrt (2 * Real.log ((n : ℝ) * Real.exp 1 / r i j)) := by
      dsimp only [score, p]
      rw [div_div_eq_mul_div, mul_comm (Real.exp 1)]
    let D₀ (n : ℕ) (w : OmegaData) : ℝ :=
      sSup {z : ℝ | ∃ (k : Fin (K + 1)) (i j : Fin n),
        i ≤ j ∧ signal.inSegment k (t21Time i) ∧ signal.inSegment k (t21Time j) ∧
        r i j / n ≥ c n ∧ z = |(Finset.Icc i j).sum (fun l => X n l w)| / Real.sqrt (r i j) -
          Real.sqrt (2 * Real.log ((n : ℝ) * Real.exp 1 / r i j))}
    have hDD : D₀ = D := by
      funext n w
      apply congrArg (sSup : Set ℝ → ℝ)
      ext z
      constructor
      · rintro ⟨k, i, j, hij, hi, hj, hc, hz⟩
        exact ⟨⟨(k, i, j), hij, hi, hj, hc⟩, (hScoreEq n i j w).trans hz.symm⟩
      · rintro ⟨⟨⟨k, i, j⟩, hij, hi, hj, hc⟩, hz⟩
        exact ⟨k, i, j, hij, hi, hj, hc, hz.symm.trans (hScoreEq n i j w)⟩
    have hADmeas : ∀ n, Measurable (A n) ∧ Measurable (D n) := by
      rw [← hDD]
      exact hApprox.1
    have hAD : TendstoInMeasure (P : Measure OmegaData) (fun n w => A n w - D n w)
        atTop (fun _ => (0 : ℝ)) := by
      rw [← hDD]
      exact hApprox.2
    have hDbCompare (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
        ∀ᶠ n in (atTop : Filter ℕ), ∀ (w : OmegaData),
          Db d n w ≤ D n w ∧ ∀ eps delta, d ≤ delta → w ∉ Bad eps delta n →
            D n w ≤ max (Db d n w) eps := by
      have he (k : Fin (K + 1)) : ∀ᶠ n : ℕ in atTop, c n < d * ((m n k : ℝ) / n) := by
        have hh := (hRatio k).const_mul d
        have hh' := (hh.sub hcZero).eventually (lt_mem_nhds (sub_pos.mpr (mul_pos hd (hLpos k))))
        filter_upwards [hh'] with n hn
        exact sub_pos.mp hn
      have hall : ∀ᶠ n in (atTop : Filter ℕ), ∀ k, c n < d * ((m n k : ℝ) / n) :=
        Filter.eventually_all.mpr he
      filter_upwards [hall, eventually_gt_atTop (0 : ℕ)] with n hn hnp w
      have hnR : (0 : ℝ) < n := by exact_mod_cast hnp
      have hmpos (k : Fin (K + 1)) : 0 < m n k := by
        by_contra! hh
        have hh' : m n k = 0 := by omega
        simpa [hh', not_lt_of_ge (hcPos n hnp).le] using hn k
      have hmn (k : Fin (K + 1)) : m n k ≤ n := by
        exact (Finset.single_le_sum (fun i _ => Nat.zero_le (m n i)) (Finset.mem_univ k)).trans
          (hSize n hnp).le
      let J := {q : Sigma (fun k : Fin (K + 1) => Fin (m n k) × Fin (m n k)) //
        q.2.1 ≤ q.2.2 ∧ d ≤ r q.2.1 q.2.2 / (m n q.1 : ℝ)}
      let g (q : J) : ℝ := |(Finset.Icc q.1.2.1 q.1.2.2).sum (fun l => Xb n q.1.1 l w)| /
        Real.sqrt (r q.1.2.1 q.1.2.2) - p (r q.1.2.1 q.1.2.2 / n)
      have hDB : Db d n w = ⨆ q, g q := by
        dsimp only [Db]
        rw [if_pos hnp]
        apply congrArg (sSup : Set ℝ → ℝ)
        ext z
        constructor
        · rintro ⟨k, i, j, hij, hcut, rfl⟩
          exact ⟨⟨⟨k, i, j⟩, hij, hcut⟩, rfl⟩
        · rintro ⟨⟨⟨k, i, j⟩, hij, hcut⟩, rfl⟩
          exact ⟨k, i, j, hij, hcut, rfl⟩
      have hnJ : Nonempty J := by
        let k : Fin (K + 1) := 0
        let i : Fin (m n k) := ⟨0, hmpos k⟩
        let j : Fin (m n k) := ⟨m n k - 1, by have := hmpos k; omega⟩
        have hr : r i j = (m n k : ℝ) := by
          have h : j.val - i.val + 1 = m n k := by
            change m n k - 1 - 0 + 1 = m n k
            have := hmpos k
            omega
          exact congrArg (fun a : ℕ => (a : ℝ)) h
        refine ⟨⟨⟨k, i, j⟩, Nat.zero_le _, ?_⟩⟩
        have hm : (0 : ℝ) < m n k := by exact_mod_cast hmpos k
        rw [hr, div_self hm.ne']
        exact hd1.le
      have hscore (k : Fin (K + 1)) (i j : Fin (m n k)) (hij : i ≤ j) :
          score n (idx n k i) (idx n k j) w =
            |(Finset.Icc i j).sum (fun l => Xb n k l w)| / Real.sqrt (r i j) - p (r i j / n) := by
        have h : r (idx n k i) (idx n k j) = r i j :=
          congrArg (fun a : ℕ => (a : ℝ)) (hLen n k i j hij)
        dsimp only [score]
        rw [hSum, h]
      have hcut (k : Fin (K + 1)) (i j : Fin (m n k)) (hij : i ≤ j)
          (hrel : d ≤ r i j / (m n k : ℝ)) : c n ≤ r (idx n k i) (idx n k j) / n := by
        have h : r (idx n k i) (idx n k j) = r i j :=
          congrArg (fun a : ℕ => (a : ℝ)) (hLen n k i j hij)
        have hm : (0 : ℝ) < m n k := by exact_mod_cast hmpos k
        rw [h]
        apply (hn k).le.trans
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right ((le_div_iff₀ hm).mp hrel) hnR.le
      have hnT : Nonempty (T n) := by
        obtain ⟨⟨⟨k, i, j⟩, hij, hr⟩⟩ := hnJ
        exact ⟨⟨(k, idx n k i, idx n k j), (hIdxLe n k i j).mpr hij,
          hIdxMem n k i, hIdxMem n k j, hcut k i j hij hr⟩⟩
      rw [hDB]
      constructor
      · apply ciSup_le
        rintro ⟨⟨k, i, j⟩, hij, hr⟩
        change |(Finset.Icc i j).sum (fun l => Xb n k l w)| / Real.sqrt (r i j) - p (r i j / n) ≤ D n w
        rw [← hscore k i j hij]
        exact le_ciSup (Set.finite_range (fun q : T n => score n q.1.2.1 q.1.2.2 w)).bddAbove
          ⟨(k, idx n k i, idx n k j), (hIdxLe n k i j).mpr hij,
            hIdxMem n k i, hIdxMem n k j, hcut k i j hij hr⟩
      · intro eps delta hdd hbad
        apply ciSup_le
        rintro ⟨⟨k, i, j⟩, hij, hi, hj, hc⟩
        let u := (e n k).symm ⟨i, (hBlockMem n k i).mpr hi⟩
        let v := (e n k).symm ⟨j, (hBlockMem n k j).mpr hj⟩
        have hui : idx n k u = i := congrArg Subtype.val ((e n k).apply_symm_apply _)
        have hvj : idx n k v = j := congrArg Subtype.val ((e n k).apply_symm_apply _)
        have huv : u ≤ v := (hIdxLe n k u v).mp (by rwa [hui, hvj])
        have hr : r i j = r u v := by
          have hh : r (idx n k u) (idx n k v) = r u v :=
            congrArg (fun a : ℕ => (a : ℝ)) (hLen n k u v huv)
          rwa [hui, hvj] at hh
        by_cases hh : d ≤ r u v / (m n k : ℝ)
        · have hs := hscore k u v huv
          rw [hui, hvj] at hs
          have hle : score n i j w ≤ ⨆ q, g q := by
            rw [hs]
            exact le_ciSup (Set.finite_range g).bddAbove (⟨⟨k, u, v⟩, huv, hh⟩ : J)
          exact hle.trans (le_max_left _ _)
        · have hm : (0 : ℝ) < m n k := by exact_mod_cast hmpos k
          have hmnR : (m n k : ℝ) ≤ n := by exact_mod_cast hmn k
          have hrd : r i j / (n : ℝ) ≤ delta := by
            rw [hr]
            apply (div_le_iff₀ hnR).mpr
            exact ((div_lt_iff₀ hm).mp (lt_of_not_ge hh)).le.trans
              ((mul_le_mul_of_nonneg_left hmnR hd.le).trans (mul_le_mul_of_nonneg_right hdd hnR.le))
          have hle : score n i j w ≤ eps := le_of_not_gt (fun h => hbad ⟨i, j, hij, hc, hrd, h⟩)
          exact hle.trans (le_max_right _ _)
    have hSmall (eps eta : ℝ) (heps : 0 < eps) (heta : 0 < eta)
        (hM : ∃ t0 C : ℝ, 0 < t0 ∧ 0 ≤ C ∧
          ∀ n (i : Fin n) (t : ℝ), |t| ≤ t0 →
            Integrable (fun w => Real.exp (t * X n i w)) (P : Measure OmegaData) ∧
            (∫ w, Real.exp (t * X n i w) ∂(P : Measure OmegaData)) ≤
              Real.exp (t ^ 2 / 2 + C * |t| ^ 3)) :
        ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
          ∀ᶠ n in (atTop : Filter ℕ), (P : Measure OmegaData) (Bad eps delta n) ≤ ENNReal.ofReal eta := by
      obtain ⟨t0, C, ht0, hC, hMgf⟩ := hM
      exact short_scale_band_bound_6837f5a9 P X hXMeas hXIndep t0 C ht0 hC hMgf
        c hcPos hcRate eps eta heps heta
    have hFixed (F : Fin (K + 1) → ProbabilityMeasure ℝ)
        (hFL : ∀ k, (F k : Measure ℝ) = Measure.map (standard (signal.level k)) (t21Law nu (signal.level k)))
        (hMean : ∀ k, (∫ x : ℝ, x ∂(F k : Measure ℝ)) = 0)
        (hSecond : ∀ k, (∫ x : ℝ, x ^ (2 : ℕ) ∂(F k : Measure ℝ)) = 1)
        (hFourth : ∀ k, Integrable (fun x : ℝ => |x| ^ (4 : ℕ)) (F k : Measure ℝ))
        (d : ℝ) (hd : 0 < d) (hd1 : d < 1) : T21ConvergesInLaw P Q (Db d) (Sd d) := by
      have hXL (n : ℕ) (_ : 0 < n) (k : Fin (K + 1)) (i : Fin (m n k)) :
          Measure.map (Xb n k i) (P : Measure OmegaData) = (F k : Measure ℝ) :=
        (hXMap n k (idx n k i) (hIdxMem n k i)).trans (hFL k).symm
      have hFixed := fixed_relative_scale_limit_2c48aa12 P Q B hB (K + 1) (by omega)
        signal.tau signal.tau_zero signal.tau_last signal.tau_strict m hSize Xb hXbMeas hXbIndep
        F hXL hMean hSecond hFourth hRatio d hd hd1
      have heq (k : Fin (K + 1)) (w : OmegaB) :
          ((fun z : ℝ => (z : EReal)) '' {z : ℝ | ∃ s t : ℝ,
            signal.tau k.castSucc ≤ s ∧ s < t ∧ t ≤ signal.tau k.succ ∧ d * L k ≤ t - s ∧
              z = scoreB w s t}) =
          {z : EReal | ∃ s t : ℝ, signal.tau k.castSucc ≤ s ∧ s < t ∧
            t ≤ signal.tau k.succ ∧ d * L k ≤ t - s ∧ z = (scoreB w s t : EReal)} := by
        ext z
        constructor
        · rintro ⟨_, ⟨s, t, hs, hst, ht, hlen, rfl⟩, rfl⟩
          exact ⟨s, t, hs, hst, ht, hlen, rfl⟩
        · rintro ⟨s, t, hs, hst, ht, hlen, rfl⟩
          exact ⟨_, ⟨s, t, hs, hst, ht, hlen, rfl⟩, rfl⟩
      convert hFixed using 2
      rename_i w
      apply congrArg iSup
      funext k
      change (Ed d k w).toReal = _
      dsimp only [Ed]
      rw [← heq k w]
    have hTestClose (f : ℝ → ℝ) (C : ℝ) (hC : ∀ x y, dist (f x) (f y) ≤ C)
        (Lf : ℝ≥0) (hLf : LipschitzWith Lf f)
        (U V : OmegaData → ℝ) (hU : Measurable U) (hV : Measurable V)
        (eps : ℝ) (heps : 0 ≤ eps) :
        dist (∫ w, f (U w) ∂(P : Measure OmegaData))
          (∫ w, f (V w) ∂(P : Measure OmegaData)) ≤
          (Lf : ℝ) * eps + C * (P : Measure OmegaData).real {w | eps < dist (U w) (V w)} := by
      let Tbad : Set OmegaData := {w | eps < dist (U w) (V w)}
      have hbad : MeasurableSet Tbad := (hU.dist hV) measurableSet_Ioi
      have hC0 : 0 ≤ C := (dist_nonneg : 0 ≤ dist (f 0) (f 0)).trans (hC 0 0)
      have hi (Z : OmegaData → ℝ) (hZ : Measurable Z) :
          Integrable (fun w => f (Z w)) (P : Measure OmegaData) := by
        apply (integrable_const (C + |f 0|)).mono' (hLf.continuous.measurable.comp hZ).aestronglyMeasurable
        exact Filter.Eventually.of_forall (fun w => by
          have hh := hC (Z w) 0
          rw [Real.dist_eq] at hh
          rw [Real.norm_eq_abs]
          calc
            |f (Z w)| = |(f (Z w) - f 0) + f 0| := by ring_nf
            _ ≤ |f (Z w) - f 0| + |f 0| := abs_add_le _ _
            _ ≤ C + |f 0| := by linarith only [hh])
      let g (w : OmegaData) : ℝ := (Lf : ℝ) * eps + Tbad.indicator (fun _ => C) w
      have hg : Integrable g (P : Measure OmegaData) :=
        (integrable_const _).add ((integrable_const C).indicator hbad)
      rw [dist_eq_norm, ← integral_sub (hi U hU) (hi V hV)]
      refine (norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall ?_)).trans ?_
      · intro w
        rw [← dist_eq_norm]
        by_cases hw : w ∈ Tbad
        · change dist (f (U w)) (f (V w)) ≤ (Lf : ℝ) * eps + Tbad.indicator (fun _ => C) w
          rw [Set.indicator_of_mem hw]
          linarith only [hC (U w) (V w), mul_nonneg Lf.coe_nonneg heps]
        · change dist (f (U w)) (f (V w)) ≤ (Lf : ℝ) * eps + Tbad.indicator (fun _ => C) w
          rw [Set.indicator_of_notMem hw, add_zero]
          exact (hLf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (le_of_not_gt hw) Lf.coe_nonneg)
      · change (∫ w, (Lf : ℝ) * eps + Tbad.indicator (fun _ => C) w ∂(P : Measure OmegaData)) ≤ _
        rw [integral_add (integrable_const _) ((integrable_const C).indicator hbad),
          integral_indicator hbad, setIntegral_const, integral_const]
        have hOne : (P : Measure OmegaData).real Set.univ = 1 := by simp [measureReal_def]
        rw [hOne]
        simp [smul_eq_mul, mul_comm, Tbad]
    let dseq (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1 + 1)
    have hdpos (j : ℕ) : 0 < dseq j := by dsimp [dseq]; positivity
    have hdlt (j : ℕ) : dseq j < 1 := by
      dsimp only [dseq]
      rw [div_lt_iff₀ (by positivity), one_mul]
      linarith only [show (0 : ℝ) ≤ j by positivity]
    have hdmono : Antitone dseq := by
      intro i j hij
      dsimp only [dseq]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith only [h]
    have hdt : Tendsto dseq atTop (𝓝 0) := by
      have h : Tendsto (fun j : ℕ => ((j : ℝ) + 1) + 1) atTop atTop :=
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
      simpa only [dseq, one_div] using tendsto_inv_atTop_zero.comp h
    have hBridge (hfixed : ∀ j : ℕ, T21ConvergesInLaw P Q (Db (dseq j)) (Sd (dseq j)))
        (hsmall : ∀ eps eta : ℝ, 0 < eps → 0 < eta → ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
          ∀ᶠ n in (atTop : Filter ℕ), (P : Measure OmegaData) (Bad eps delta n) ≤ ENNReal.ofReal eta) :
        T21ConvergesInLaw P Q A S := by
      choose hdm hsd hconv using hfixed
      have hst := hSdTendsto dseq (fun j => (hdlt j).le) hdmono hdt
      have hstm : TendstoInMeasure (Q : Measure OmegaB) (fun j => Sd (dseq j)) atTop S :=
        tendstoInMeasure_of_tendsto_ae (fun j => (hsd j).aestronglyMeasurable) hst
      have hDbMeas (d : ℝ) (n : ℕ) : Measurable (Db d n) := by
        by_cases hn : 0 < n
        · let J := {q : Sigma (fun k : Fin (K + 1) => Fin (m n k) × Fin (m n k)) //
              q.2.1 ≤ q.2.2 ∧ d ≤ r q.2.1 q.2.2 / (m n q.1 : ℝ)}
          let g (q : J) (w : OmegaData) : ℝ :=
            |(Finset.Icc q.1.2.1 q.1.2.2).sum (fun l => Xb n q.1.1 l w)| /
              Real.sqrt (r q.1.2.1 q.1.2.2) - p (r q.1.2.1 q.1.2.2 / n)
          have hg : Db d n = fun w => ⨆ q, g q w := by
            funext w
            dsimp only [Db]
            rw [if_pos hn]
            apply congrArg (sSup : Set ℝ → ℝ)
            ext z
            constructor
            · rintro ⟨k, i, j, hij, hr, rfl⟩
              exact ⟨⟨⟨k, i, j⟩, hij, hr⟩, rfl⟩
            · rintro ⟨⟨⟨k, i, j⟩, hij, hr⟩, rfl⟩
              exact ⟨k, i, j, hij, hr, rfl⟩
          rw [hg]
          apply Measurable.iSup
          intro q
          exact ((Finset.measurable_sum _ (fun l _ => hXbMeas n hn q.1.1 l)).abs.div_const _).sub_const _
        · simpa only [Db, if_neg hn] using (measurable_const : Measurable (fun _ : OmegaData => (0 : ℝ)))
      have hneg (eps eta : ℝ) (heps : 0 < eps) (heta : 0 < eta) :
          ∀ᶠ j in (atTop : Filter ℕ), ∀ᶠ n in (atTop : Filter ℕ),
            (P : Measure OmegaData).real {w | Db (dseq j) n w ≤ -eps} ≤ eta := by
        have ht := (tendstoInMeasure_iff_measureReal_dist.mp hstm) eps heps
        have ht' := ht.eventually (gt_mem_nhds heta)
        filter_upwards [ht'] with j hj
        have hq : (Q : Measure OmegaB) {w | Sd (dseq j) w ≤ -eps} < ENNReal.ofReal eta := by
          have hsub : (Q : Measure OmegaB) {w | Sd (dseq j) w ≤ -eps} ≤
              (Q : Measure OmegaB) {w | eps ≤ dist (Sd (dseq j) w) (S w)} := by
            apply measure_mono_ae
            filter_upwards [hSNonneg] with w hw hws
            change Sd (dseq j) w ≤ -eps at hws
            change eps ≤ dist (Sd (dseq j) w) (S w)
            rw [Real.dist_eq, abs_of_nonpos (by linarith only [hw, hws, heps])]
            linarith only [hw, hws]
          refine hsub.trans_lt ?_
          apply (ENNReal.toReal_lt_toReal (measure_lt_top _ _).ne ENNReal.ofReal_ne_top).mp
          rw [ENNReal.toReal_ofReal heta.le]
          exact hj
        have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hconv j)
          (F := Set.Iic (-eps)) isClosed_Iic
        have hlim' : limsup (fun n => (P : Measure OmegaData) {w | Db (dseq j) n w ≤ -eps}) atTop ≤
            (Q : Measure OmegaB) {w | Sd (dseq j) w ≤ -eps} := by
          simpa only [ProbabilityMeasure.toMeasure_map,
            Measure.map_apply_of_aemeasurable (hdm j _) measurableSet_Iic,
            Measure.map_apply_of_aemeasurable (hsd j) measurableSet_Iic, Set.preimage, Set.mem_Iic] using hlim
        filter_upwards [eventually_lt_of_limsup_lt (hlim'.trans_lt hq)] with n hn
        apply le_of_lt
        have hh := (ENNReal.toReal_lt_toReal (measure_lt_top _ _).ne ENNReal.ofReal_ne_top).mpr hn
        rwa [ENNReal.toReal_ofReal heta.le] at hh
      let clip (x : ℝ) : ℝ := max 0 x
      have hclip : Continuous clip := continuous_const.max continuous_id
      have hclipm (j n : ℕ) : Measurable (fun w => clip (Db (dseq j) n w)) :=
        hclip.measurable.comp (hDbMeas _ _)
      have hErr (eps eta : ℝ) (heps : 0 < eps) (heta : 0 < eta) :
          ∀ᶠ j in (atTop : Filter ℕ), ∀ᶠ n in (atTop : Filter ℕ),
            (P : Measure OmegaData).real {w | eps < dist (D n w) (clip (Db (dseq j) n w))} ≤ eta + eta := by
        obtain ⟨delta, hdelta, _, hbad⟩ := hsmall eps eta heps heta
        filter_upwards [hdt.eventually (gt_mem_nhds hdelta), hneg eps eta heps heta] with j hd hj
        filter_upwards [hDbCompare (dseq j) (hdpos j) (hdlt j), hbad, hj] with n hn hbn hnn
        have hsub : {w | eps < dist (D n w) (clip (Db (dseq j) n w))} ⊆
            Bad eps delta n ∪ {w | Db (dseq j) n w ≤ -eps} := by
          intro w hw
          by_contra! hh
          have hnotB : w ∉ Bad eps delta n := fun hb => hh (Or.inl hb)
          have hlow : -eps < Db (dseq j) n w := lt_of_not_ge (fun hb => hh (Or.inr hb))
          have hlo := (hn w).1
          have hup := (hn w).2 eps delta hd.le hnotB
          change eps < dist (D n w) (clip (Db (dseq j) n w)) at hw
          rw [Real.dist_eq] at hw
          apply (not_lt_of_ge _ : ¬ eps < |D n w - clip (Db (dseq j) n w)|) hw
          rw [abs_le]
          rcases le_total 0 (Db (dseq j) n w) with hh' | hh'
          · rw [show clip (Db (dseq j) n w) = Db (dseq j) n w from max_eq_right hh']
            constructor
            · linarith only [hlo, heps]
            · rcases le_total eps (Db (dseq j) n w) with h | h
              · rw [max_eq_left h] at hup
                linarith only [hup, heps]
              · rw [max_eq_right h] at hup
                linarith only [hup, hh']
          · rw [show clip (Db (dseq j) n w) = 0 from max_eq_left hh', sub_zero]
            rw [max_eq_right (hh'.trans heps.le)] at hup
            exact ⟨(hlow.le.trans hlo), hup⟩
        have hbad' : (P : Measure OmegaData).real (Bad eps delta n) ≤ eta := by
          rw [measureReal_def, ← ENNReal.toReal_ofReal heta.le]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbn
        exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hbad' hnn))
      have hADerr (eps eta : ℝ) (heps : 0 < eps) (heta : 0 < eta) :
          ∀ᶠ n in (atTop : Filter ℕ),
            (P : Measure OmegaData).real {w | eps < dist (A n w) (D n w)} ≤ eta := by
        have hh := (tendstoInMeasure_iff_measureReal_norm.mp hAD) eps heps
        filter_upwards [hh.eventually (gt_mem_nhds heta)] with n hn
        apply le_trans (measureReal_mono ?_) hn.le
        intro w hw
        change eps ≤ ‖A n w - D n w - 0‖
        change eps < dist (A n w) (D n w) at hw
        simpa only [Real.dist_eq, sub_zero, Real.norm_eq_abs] using hw.le
      refine ⟨fun n => (hADmeas n).1.aemeasurable, hSM, ?_⟩
      apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
      rintro f ⟨C, hC⟩ ⟨Lf, hLf⟩
      have hC0 : 0 ≤ C := (dist_nonneg : 0 ≤ dist (f 0) (f 0)).trans (hC 0 0)
      have hfm := hLf.continuous.measurable
      have hbound (x : ℝ) : ‖f x‖ ≤ C + |f 0| := by
        have h := hC x 0
        rw [Real.dist_eq] at h
        rw [Real.norm_eq_abs, show f x = f x - f 0 + f 0 by ring]
        exact (abs_add_le _ _).trans (by linarith only [h])
      let IA (n : ℕ) := ∫ w, f (A n w) ∂(P : Measure OmegaData)
      let ID (n : ℕ) := ∫ w, f (D n w) ∂(P : Measure OmegaData)
      let IB (j n : ℕ) := ∫ w, f (clip (Db (dseq j) n w)) ∂(P : Measure OmegaData)
      let IS (j : ℕ) := ∫ w, f (clip (Sd (dseq j) w)) ∂(Q : Measure OmegaB)
      let I := ∫ w, f (S w) ∂(Q : Measure OmegaB)
      have hIB (j : ℕ) : Tendsto (IB j) atTop (𝓝 (IS j)) := by
        have hc : LipschitzWith 1 clip := by
          intro x y
          simp only [clip]
          by_cases hxy : x ≤ y
          · have h1 : max 0 x ≤ max 0 y := max_le_max le_rfl hxy
            have h2 : max 0 y - max 0 x ≤ y - x := by
              rcases le_total y 0 with hy | hy
              · rw [max_eq_left (hxy.trans hy), max_eq_left hy]; linarith only [hxy]
              · rw [max_eq_right hy]; linarith only [le_max_right (0 : ℝ) x]
            have hh : dist (max 0 x) (max 0 y) ≤ 1 * dist x y := by
              rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h1),
                abs_of_nonpos (sub_nonpos.mpr hxy), one_mul]
              linarith only [h2]
            simpa only [edist_dist, ENNReal.coe_one, one_mul] using ENNReal.ofReal_le_ofReal hh
          · have hyx : y ≤ x := le_of_not_ge hxy
            have h1 : max 0 y ≤ max 0 x := max_le_max le_rfl hyx
            have h2 : max 0 x - max 0 y ≤ x - y := by
              rcases le_total x 0 with hx | hx
              · rw [max_eq_left (hyx.trans hx), max_eq_left hx]; linarith only [hyx]
              · rw [max_eq_right hx]; linarith only [le_max_right (0 : ℝ) y]
            have hh : dist (max 0 x) (max 0 y) ≤ 1 * dist x y := by
              rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1),
                abs_of_nonneg (sub_nonneg.mpr hyx), one_mul]
              exact h2
            simpa only [edist_dist, ENNReal.coe_one, one_mul] using ENNReal.ofReal_le_ofReal hh
        have hh := (tendsto_iff_forall_lipschitz_integral_tendsto.mp (hconv j)) (f ∘ clip)
          ⟨C, fun x y => hC (clip x) (clip y)⟩ ⟨Lf * 1, hLf.comp hc⟩
        have hmapD (n : ℕ) : (∫ x, (f ∘ clip) x ∂(P.map (hdm j n) : Measure ℝ)) = IB j n := by
          rw [ProbabilityMeasure.toMeasure_map]
          exact integral_map (hdm j n) ((hfm.comp hclip.measurable).aestronglyMeasurable)
        have hmapS : (∫ x, (f ∘ clip) x ∂(Q.map (hsd j) : Measure ℝ)) = IS j := by
          rw [ProbabilityMeasure.toMeasure_map]
          exact integral_map (hsd j) ((hfm.comp hclip.measurable).aestronglyMeasurable)
        simpa only [hmapD, hmapS] using hh
      have hIS : Tendsto IS atTop (𝓝 I) := by
        apply tendsto_integral_of_dominated_convergence (fun _ : OmegaB => C + |f 0|)
        · intro j
          exact ((hfm.comp hclip.measurable).comp_aemeasurable (hsd j)).aestronglyMeasurable
        · exact integrable_const _
        · intro j
          exact Filter.Eventually.of_forall (fun w => hbound _)
        · filter_upwards [hst, hSNonneg] with w hw hsw
          have ht := (hLf.continuous.tendsto (clip (S w))).comp ((hclip.tendsto (S w)).comp hw)
          simpa only [Function.comp_apply, show clip (S w) = S w from max_eq_right hsw] using ht
      have ht : Tendsto IA atTop (𝓝 I) := by
        rw [Metric.tendsto_nhds]
        intro z hz
        let ep := z / (16 * ((Lf : ℝ) + 1))
        let et := z / (16 * (C + 1))
        have hLp : 0 ≤ (Lf : ℝ) := Lf.coe_nonneg
        have hep : 0 < ep := by dsimp [ep]; positivity
        have het : 0 < et := by dsimp [et]; positivity
        have hep' : (Lf : ℝ) * ep ≤ z / 16 := by
          have hh : (Lf : ℝ) * ep ≤ ((Lf : ℝ) + 1) * ep := by gcongr; linarith
          refine hh.trans (le_of_eq ?_)
          dsimp [ep]
          field_simp
        have het' : C * et ≤ z / 16 := by
          have hh : C * et ≤ (C + 1) * et := by gcongr; linarith
          refine hh.trans (le_of_eq ?_)
          dsimp [et]
          field_simp
        obtain ⟨j, hj, hIj⟩ := ((hErr ep et hep het).and
          ((Metric.tendsto_nhds.mp hIS) (z / 4) (by positivity))).exists
        filter_upwards [hj, hADerr ep et hep het,
          (Metric.tendsto_nhds.mp (hIB j)) (z / 4) (by positivity)] with n hn han hb
        have h1 := hTestClose f C hC Lf hLf (A n) (D n) (hADmeas n).1 (hADmeas n).2 ep hep.le
        have h2 := hTestClose f C hC Lf hLf (D n) (fun w => clip (Db (dseq j) n w))
          (hADmeas n).2 (hclipm j n) ep hep.le
        have h1' : dist (IA n) (ID n) ≤ z / 16 + z / 16 := by
          have hmul := mul_le_mul_of_nonneg_left han hC0
          change dist (IA n) (ID n) ≤ _ at h1
          linarith only [h1, hmul, hep', het']
        have h2' : dist (ID n) (IB j n) ≤ z / 16 + (z / 16 + z / 16) := by
          have hmul := mul_le_mul_of_nonneg_left hn hC0
          rw [mul_add] at hmul
          change dist (ID n) (IB j n) ≤ _ at h2
          linarith only [h2, hmul, hep', het']
        have htri1 := dist_triangle (IA n) (ID n) I
        have htri2 := dist_triangle (ID n) (IB j n) I
        have htri3 := dist_triangle (IB j n) (IS j) I
        change dist (IB j n) (IS j) < z / 4 at hb
        change dist (IS j) I < z / 4 at hIj
        change dist (IA n) I < z
        linarith only [htri1, htri2, htri3, h1', h2', hb, hIj, hz]
      have hmapA (n : ℕ) : (∫ x, f x ∂(P.map (hADmeas n).1.aemeasurable : Measure ℝ)) = IA n := by
        rw [ProbabilityMeasure.toMeasure_map]
        exact integral_map (hADmeas n).1.aemeasurable hfm.aestronglyMeasurable
      have hmapS : (∫ x, f x ∂(Q.map hSM : Measure ℝ)) = I := by
        rw [ProbabilityMeasure.toMeasure_map]
        exact integral_map hSM hfm.aestronglyMeasurable
      simpa only [hmapA, hmapS] using ht
    let tilted (k : Fin (K + 1)) : Measure ℝ := t21Law nu (signal.level k)
    let Z (k : Fin (K + 1)) : ℝ → ℝ := standard (signal.level k)
    have hRowMgf (a C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
        (hLawMgf : ∀ k (t : ℝ), |t| ≤ a →
          Integrable (fun x => Real.exp (t * Z k x)) (tilted k) ∧
          (∫ x, Real.exp (t * Z k x) ∂tilted k) ≤ Real.exp (t ^ 2 / 2 + C * |t| ^ 3)) :
        ∀ eps eta : ℝ, 0 < eps → 0 < eta → ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
          ∀ᶠ n in (atTop : Filter ℕ), (P : Measure OmegaData) (Bad eps delta n) ≤ ENNReal.ofReal eta := by
      intro eps eta heps heta
      apply hSmall eps eta heps heta
      refine ⟨a, C, ha, hC, ?_⟩
      intro n i t ht
      obtain ⟨k, hk⟩ := hCover n i
      have hmk : Measure.map (X n i) (P : Measure OmegaData) = Measure.map (Z k) (tilted k) :=
        hXMap n k i hk
      have hm : Measurable (fun x : ℝ => Real.exp (t * x)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
      have hmap : Integrable (fun x : ℝ => Real.exp (t * x)) (Measure.map (Z k) (tilted k)) :=
        (integrable_map_measure hm.aestronglyMeasurable (hStandardMeas _).aemeasurable).mpr (hLawMgf k t ht).1
      refine ⟨(integrable_map_measure hm.aestronglyMeasurable (hXMeas n i).aemeasurable).mp (hmk ▸ hmap), ?_⟩
      have h1 := integral_map (μ := (P : Measure OmegaData))
        (hXMeas n i).aemeasurable hm.aestronglyMeasurable
      have h2 := integral_map (hStandardMeas (signal.level k)).aemeasurable
        (μ := tilted k) hm.aestronglyMeasurable
      rw [← h1, hmk, h2]
      exact (hLawMgf k t ht).2
    have hLawInputs : (∀ k : Fin (K + 1), IsProbabilityMeasure (tilted k) ∧
        (∫ x, Z k x ∂tilted k) = 0 ∧ (∫ x, (Z k x) ^ (2 : ℕ) ∂tilted k) = 1 ∧
        Integrable (fun x => |Z k x| ^ (4 : ℕ)) (tilted k)) ∧
        ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ k (t : ℝ), |t| ≤ a →
          Integrable (fun x => Real.exp (t * Z k x)) (tilted k) ∧
          (∫ x, Real.exp (t * Z k x) ∂tilted k) ≤ Real.exp (t ^ 2 / 2 + C * |t| ^ 3) := by
      have hpart (theta : ℝ) : t21Partition nu theta ≠ 0 := by
        intro hz
        have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (theta * x))) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
        have hh := (lintegral_eq_zero_iff hm).mp hz
        have hfalse : ∀ᵐ x ∂nu, False := by
          filter_upwards [hh] with x hx
          have hp : 0 < ENNReal.ofReal (Real.exp (theta * x)) := by positivity
          exact hp.ne' hx
        have hzero := ae_iff.mp hfalse
        apply hnu
        apply Measure.measure_univ_eq_zero.mp
        simpa using hzero
      have hprob (k : Fin (K + 1)) : IsProbabilityMeasure (tilted k) := by
        let theta := signal.level k
        have hfin : t21Partition nu theta ≠ ⊤ := (signal.level_mem k : t21Partition nu theta < ⊤).ne
        have hz := hpart theta
        have hp : 0 < (t21Partition nu theta).toReal := ENNReal.toReal_pos hz hfin
        have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (theta * x))) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
        constructor
        change (t21Law nu theta) Set.univ = 1
        rw [t21Law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        have he (x : ℝ) : ENNReal.ofReal (Real.exp (theta * x - t21Cumulant nu theta)) =
            ENNReal.ofReal ((t21Partition nu theta).toReal)⁻¹ * ENNReal.ofReal (Real.exp (theta * x)) := by
          rw [Real.exp_sub, t21Cumulant, Real.exp_log hp, div_eq_mul_inv, mul_comm,
            ENNReal.ofReal_mul (by positivity)]
        simp_rw [he]
        rw [lintegral_const_mul _ hm]
        change ENNReal.ofReal ((t21Partition nu theta).toReal)⁻¹ * t21Partition nu theta = 1
        conv_lhs => rhs; rw [← ENNReal.ofReal_toReal hfin]
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hp.ne']
        norm_num
      have hExpAt (k : Fin (K + 1)) (u : ℝ)
          (hu : signal.level k + u ∈ t21NaturalSpace nu) :
          Integrable (fun x : ℝ => Real.exp (u * x)) (tilted k) := by
        let theta := signal.level k
        let den (x : ℝ) := ENNReal.ofReal (Real.exp (theta * x - t21Cumulant nu theta))
        let g (x : ℝ) := Real.exp (u * x)
        have hd : Measurable den :=
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const)).measurable.ennreal_ofReal
        have hg : Measurable g :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
        refine ⟨hg.aestronglyMeasurable, ?_⟩
        apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x => (Real.exp_pos (u * x)).le))).mpr
        change (∫⁻ x, ENNReal.ofReal (g x) ∂nu.withDensity den) < ⊤
        rw [lintegral_withDensity_eq_lintegral_mul nu hd hg.ennreal_ofReal]
        have he (x : ℝ) : den x * ENNReal.ofReal (g x) =
            ENNReal.ofReal (Real.exp (-t21Cumulant nu theta)) *
              ENNReal.ofReal (Real.exp ((theta + u) * x)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          dsimp only [den, g]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
        simp_rw [Pi.mul_apply, he]
        have hme : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp ((theta + u) * x))) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
        rw [lintegral_const_mul _ hme]
        change ENNReal.ofReal (Real.exp (-t21Cumulant nu theta)) * t21Partition nu (theta + u) < ⊤
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (show t21Partition nu (theta + u) < ⊤ from hu)
      have hrad (k : Fin (K + 1)) : ∃ a : ℝ, 0 < a ∧
          ∀ u : ℝ, |u| < a → Integrable (fun x : ℝ => Real.exp (u * x)) (tilted k) := by
        obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds (signal.level_mem k))
        refine ⟨a, ha, fun u hu => hExpAt k u (hball ?_)⟩
        simpa only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left] using hu
      have hInterior (k : Fin (K + 1)) :
          (0 : ℝ) ∈ interior (integrableExpSet (id : ℝ → ℝ) (tilted k)) := by
        obtain ⟨a, ha, h⟩ := hrad k
        apply mem_interior_iff_mem_nhds.mpr
        refine Metric.mem_nhds_iff.mpr ⟨a, ha, ?_⟩
        intro u hu
        exact h u (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hu)
      have hσpos (k : Fin (K + 1)) : 0 < sigma (signal.level k) := by
        let theta := signal.level k
        let mu0 := mu theta
        have hI1 : Integrable (id : ℝ → ℝ) (tilted k) := by
          simpa only [pow_one] using integrable_pow_of_mem_interior_integrableExpSet (hInterior k) 1
        have hI2 : Integrable (fun x : ℝ => x ^ (2 : ℕ)) (tilted k) :=
          integrable_pow_of_mem_interior_integrableExpSet (hInterior k) 2
        letI := hprob k
        have hpoly : Integrable (fun x : ℝ => (x - mu0) ^ (2 : ℕ)) (tilted k) := by
          have he : (fun x : ℝ => (x - mu0) ^ (2 : ℕ)) = fun x => x ^ 2 - (2 * mu0) * x + mu0 ^ 2 := by
            funext x
            ring
          rw [he]
          exact (hI2.sub (hI1.const_mul _)).add (integrable_const _)
        apply Real.sqrt_pos.2
        by_contra! hn
        have hzero : variance (id : ℝ → ℝ) (tilted k) = 0 :=
          le_antisymm hn (variance_nonneg _ _)
        rw [variance_eq_integral measurable_id.aemeasurable] at hzero
        change (∫ x : ℝ, (x - mu0) ^ (2 : ℕ) ∂tilted k) = 0 at hzero
        have hae := (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall (fun x => sq_nonneg (x - mu0))) hpoly).mp hzero
        have hsame : ∀ᵐ x : ℝ ∂tilted k, x = mu0 := by
          filter_upwards [hae] with x hx
          change (x - mu0) ^ (2 : ℕ) = 0 at hx
          exact sub_eq_zero.mp (pow_eq_zero hx)
        have hden : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (theta * x - t21Cumulant nu theta))) :=
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const)).measurable.ennreal_ofReal
        have ht := (ae_withDensity_iff hden).mp hsame
        have hsameν : ∀ᵐ x : ℝ ∂nu, x = mu0 := by
          filter_upwards [ht] with x hx
          exact hx (by positivity)
        have hpartition (u : ℝ) : t21Partition nu u = ENNReal.ofReal (Real.exp (u * mu0)) * nu Set.univ := by
          unfold t21Partition
          rw [← lintegral_const (μ := nu) (ENNReal.ofReal (Real.exp (u * mu0)))]
          apply lintegral_congr_ae
          filter_upwards [hsameν] with x hx
          rw [hx]
        have hfin : nu Set.univ ≠ ⊤ := by
          intro htop
          have hh : t21Partition nu theta < ⊤ := signal.level_mem k
          rw [hpartition, htop, ENNReal.mul_top (by positivity)] at hh
          exact (lt_irrefl _) hh
        have h0 : nu Set.univ ≠ 0 := fun h => hnu (Measure.measure_univ_eq_zero.mp h)
        have hcumulant (u : ℝ) : t21Cumulant nu u = u * mu0 + Real.log (nu Set.univ).toReal := by
          rw [t21Cumulant, hpartition, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
            Real.log_mul (Real.exp_ne_zero _) (ENNReal.toReal_pos h0 hfin).ne', Real.log_exp]
        obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds (signal.level_mem k))
        have hu : theta + a / 2 ∈ t21NaturalSpace nu := hball (by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
          linarith)
        have hh := hMinimal.2 (signal.level_mem k) hu (show theta ≠ theta + a / 2 by
          intro he; linarith) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
          (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
        simp only [smul_eq_mul, hcumulant] at hh
        nlinarith only [hh]
      have hZm (k : Fin (K + 1)) : (∫ x, Z k x ∂tilted k) = 0 ∧
          (∫ x, (Z k x) ^ (2 : ℕ) ∂tilted k) = 1 := by
        let theta := signal.level k
        letI := hprob k
        have hI1 : Integrable (id : ℝ → ℝ) (tilted k) := by
          simpa only [pow_one] using integrable_pow_of_mem_interior_integrableExpSet (hInterior k) 1
        have hconst : (∫ _ : ℝ, mu theta ∂tilted k) = mu theta := by
          have hOne : (tilted k).real Set.univ = 1 := by simp [measureReal_def]
          rw [integral_const, hOne, one_smul]
        constructor
        · change (∫ x : ℝ, (x - mu theta) / sigma theta ∂tilted k) = 0
          have hsub : (∫ x : ℝ, x - mu theta ∂tilted k) =
              (∫ x : ℝ, x ∂tilted k) - (∫ _ : ℝ, mu theta ∂tilted k) :=
            integral_sub hI1 (integrable_const (mu theta))
          rw [integral_div, hsub, hconst]
          change (mu theta - mu theta) / sigma theta = 0
          rw [sub_self, zero_div]
        · change (∫ x : ℝ, ((x - mu theta) / sigma theta) ^ (2 : ℕ) ∂tilted k) = 1
          have hvar : (∫ x : ℝ, (x - mu theta) ^ (2 : ℕ) ∂tilted k) = variance (id : ℝ → ℝ) (tilted k) :=
            (variance_eq_integral measurable_id.aemeasurable).symm
          have hs : (sigma theta) ^ 2 = variance (id : ℝ → ℝ) (tilted k) :=
            Real.sq_sqrt (variance_nonneg _ _)
          simp_rw [div_pow]
          rw [integral_div, hvar, ← hs, div_self (pow_ne_zero _ (hσpos k).ne')]
      have hZrad (k : Fin (K + 1)) : ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| < a →
          Integrable (fun x => Real.exp (t * Z k x)) (tilted k) := by
        let theta := signal.level k
        obtain ⟨b, hb, h⟩ := hrad k
        refine ⟨b * sigma theta, mul_pos hb (hσpos k), ?_⟩
        intro t ht
        have ht' : |t / sigma theta| < b := by
          rw [abs_div, abs_of_pos (hσpos k), div_lt_iff₀ (hσpos k)]
          exact ht
        have hh := (h _ ht').const_mul (Real.exp (-(t / sigma theta) * mu theta))
        convert hh using 1
        funext x
        change Real.exp (t * ((x - mu theta) / sigma theta)) = _
        rw [← Real.exp_add]
        congr 1
        ring
      have hZI (k : Fin (K + 1)) : (0 : ℝ) ∈ interior (integrableExpSet (Z k) (tilted k)) := by
        obtain ⟨a, ha, h⟩ := hZrad k
        apply mem_interior_iff_mem_nhds.mpr
        refine Metric.mem_nhds_iff.mpr ⟨a, ha, ?_⟩
        intro t ht
        exact h t (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht)
      refine ⟨fun k => ⟨hprob k, (hZm k).1, (hZm k).2, ?_⟩, ?_⟩
      · have hh := integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet (hZI k) 4
        simpa only [zero_mul, Real.exp_zero, mul_one] using hh
      · have hlocal (k : Fin (K + 1)) : ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ a →
            Integrable (fun x => Real.exp (t * Z k x)) (tilted k) ∧
            mgf (Z k) (tilted k) t ≤ Real.exp (t ^ 2 / 2 + C * |t| ^ 3) := by
          letI := hprob k
          let G := mgf (Z k) (tilted k)
          let J := interior (integrableExpSet (Z k) (tilted k))
          have hJ : (0 : ℝ) ∈ J := hZI k
          have hAn : AnalyticOnNhd ℝ G J := analyticOnNhd_mgf
          have h0 : G 0 = 1 := mgf_zero
          have h1 : iteratedDeriv 1 G 0 = 0 := by
            rw [iteratedDeriv_mgf (hZI k)]
            simpa only [zero_mul, Real.exp_zero, mul_one, pow_one] using (hZm k).1
          have h2 : iteratedDeriv 2 G 0 = 1 := by
            rw [iteratedDeriv_mgf (hZI k)]
            simpa only [zero_mul, Real.exp_zero, mul_one] using (hZm k).2
          obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hJ)
          let U := Metric.ball (0 : ℝ) b
          have hU : (0 : ℝ) ∈ U := by simpa [U] using hb
          have hdiff : UniqueDiffOn ℝ U := Metric.isOpen_ball.uniqueDiffOn
          have hAnU : AnalyticOnNhd ℝ G U := fun x hx => hAn x (hball hx)
          have hCont : ContDiffOn ℝ (3 : ℕ) G U := AnalyticOnNhd.contDiffOn hAnU hdiff
          have hW (n : ℕ) : iteratedDerivWithin n G U 0 = iteratedDeriv n G 0 :=
            iteratedDerivWithin_eq_iteratedDeriv hdiff (hAn 0 hJ).contDiffAt hU
          have hT := taylor_isLittleO (n := 3) (convex_ball (0 : ℝ) b) hU hCont
          rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hb)] at hT
          have hTaylor (t : ℝ) : taylorWithinEval G 3 U 0 t =
              1 + t ^ 2 / 2 + (iteratedDeriv 3 G 0 / 6) * t ^ 3 := by
            have hz : taylorWithinEval G 0 U 0 t = G 0 := by
              rw [← taylorWithinEval_self G 0 U (0 : ℝ)]
              simp [taylorWithinEval, taylorWithin]
            rw [taylorWithinEval_succ G 2 U 0 t, taylorWithinEval_succ G 1 U 0 t,
              taylorWithinEval_succ G 0 U 0 t]
            norm_num [hz, hW, h0, h1, h2, smul_eq_mul] <;> ring
          have hevent : ∀ᶠ t : ℝ in 𝓝 0, |G t - taylorWithinEval G 3 U 0 t| ≤ |t| ^ 3 := by
            simpa only [Real.norm_eq_abs, sub_zero, one_mul, abs_pow] using hT.bound (show (0 : ℝ) < 1 by norm_num)
          obtain ⟨a, ha, haball⟩ := Metric.mem_nhds_iff.mp hevent
          let C := 1 + |iteratedDeriv 3 G 0 / 6|
          refine ⟨min a b / 2, C, by positivity, by dsimp [C]; positivity, ?_⟩
          intro t ht
          have hAt : |t| < a := lt_of_le_of_lt ht (by linarith only [min_le_left a b, ha])
          have hBt : |t| < b := lt_of_le_of_lt ht (by linarith only [min_le_right a b, hb])
          have htu : t ∈ U := by simpa only [U, Metric.mem_ball, Real.dist_eq, sub_zero] using hBt
          have htj : t ∈ J := hball htu
          have hint : Integrable (fun x => Real.exp (t * Z k x)) (tilted k) :=
            interior_subset (s := integrableExpSet (Z k) (tilted k)) htj
          refine ⟨hint, ?_⟩
          have htaylor := haball (show t ∈ Metric.ball (0 : ℝ) a by
            simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hAt)
          change |G t - taylorWithinEval G 3 U 0 t| ≤ |t| ^ 3 at htaylor
          rw [hTaylor] at htaylor
          have hterm : (iteratedDeriv 3 G 0 / 6) * t ^ 3 ≤ |iteratedDeriv 3 G 0 / 6| * |t| ^ 3 := by
            rw [← abs_pow, ← abs_mul]
            exact le_abs_self _
          have hr := (abs_le.mp htaylor).2
          have hg : G t ≤ (t ^ 2 / 2 + C * |t| ^ 3) + 1 := by
            dsimp only [C]
            rw [add_mul, one_mul]
            linarith only [hr, hterm]
          exact hg.trans (Real.add_one_le_exp _)
        choose a C ha hC he using hlocal
        let ra := (Finset.univ : Finset (Fin (K + 1))).image a
        let rc := (Finset.univ : Finset (Fin (K + 1))).image C
        have hma (k : Fin (K + 1)) : a k ∈ ra := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
        have hmc (k : Fin (K + 1)) : C k ∈ rc := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
        have hra : ra.Nonempty := ⟨a 0, hma 0⟩
        have hrc : rc.Nonempty := ⟨C 0, hmc 0⟩
        let a0 := ra.min' hra
        let C0 := rc.max' hrc
        have ha0 : 0 < a0 := by
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (ra.min'_mem hra)
          change 0 < ra.min' hra
          rw [← hk]
          exact ha k
        have hC0 : 0 ≤ C0 := (hC 0).trans (rc.le_max' _ (hmc 0))
        refine ⟨a0, C0, ha0, hC0, ?_⟩
        intro k t ht
        obtain ⟨hint, hg⟩ := he k t (ht.trans (ra.min'_le _ (hma k)))
        refine ⟨hint, hg.trans (Real.exp_le_exp.mpr ?_)⟩
        have hmul : C k * |t| ^ 3 ≤ C0 * |t| ^ 3 :=
          mul_le_mul_of_nonneg_right (rc.le_max' _ (hmc k)) (by positivity)
        linarith only [hmul]
    obtain ⟨hMom, a, C, ha, hC, hMgf⟩ := hLawInputs
    let F (k : Fin (K + 1)) : ProbabilityMeasure ℝ := by
      let T : ProbabilityMeasure ℝ := ⟨tilted k, (hMom k).1⟩
      exact T.map (hStandardMeas (signal.level k)).aemeasurable
    have hFL (k : Fin (K + 1)) : (F k : Measure ℝ) = Measure.map (Z k) (tilted k) := rfl
    apply hBridge _ (hRowMgf a C ha hC hMgf)
    intro j
    refine hFixed F hFL ?_ ?_ ?_ (dseq j) (hdpos j) (hdlt j)
    · intro k
      rw [hFL k]
      have hm : Measurable (fun x : ℝ => x) := measurable_id
      exact (integral_map (μ := tilted k) (f := fun x : ℝ => x)
        (hStandardMeas (signal.level k)).aemeasurable hm.aestronglyMeasurable).trans (hMom k).2.1
    · intro k
      have hm : Measurable (fun x : ℝ => x ^ (2 : ℕ)) := measurable_id.pow_const _
      rw [hFL k]
      exact (integral_map (μ := tilted k) (f := fun x : ℝ => x ^ (2 : ℕ))
        (hStandardMeas (signal.level k)).aemeasurable hm.aestronglyMeasurable).trans (hMom k).2.2.1
    · intro k
      have hm : Measurable (fun x : ℝ => |x| ^ (4 : ℕ)) := measurable_id.abs.pow_const _
      rw [hFL k]
      exact (integrable_map_measure hm.aestronglyMeasurable (hStandardMeas (signal.level k)).aemeasurable).mpr
        (hMom k).2.2.2
  · let W (k : Fin (K + 1)) (u : ℝ≥0) (w : OmegaB) :=
      (B ((signal.tau k.castSucc).toNNReal + (L k).toNNReal * u) w -
        B (signal.tau k.castSucc).toNNReal w) / Real.sqrt ((L k).toNNReal : ℝ)
    let tr (q : ℚ) : ℝ≥0 := ((min (1 : ℚ) (max 0 q) : ℚ) : ℝ).toNNReal
    let V (k : Fin (K + 1)) (w : OmegaB) (q : ℚ) := W k (tr q) w
    let Vref (w : OmegaB) (q : ℚ) := B (tr q) w
    obtain ⟨hW, hVref, hV, hVI, hVL⟩ := brownian_rational_blocks_42a6dfc4 Q B hB
      (K + 1) (by omega) signal.tau signal.tau_zero signal.tau_last signal.tau_strict
    change (∀ k, T21StandardBrownian (Q : Measure OmegaB) (W k)) at hW
    change Measurable Vref at hVref
    change (∀ k, Measurable (V k)) at hV
    change iIndepFun V (Q : Measure OmegaB) at hVI
    change (∀ k, Measure.map (V k) (Q : Measure OmegaB) =
      Measure.map Vref (Q : Measure OmegaB)) at hVL
    let F (x : ℚ → ℝ) : ℝ :=
      (sSup {z : EReal | ∃ s t : ℚ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
        z = ((|x t - x s| / Real.sqrt ((t : ℝ) - (s : ℝ)) - p ((t : ℝ) - (s : ℝ))) : EReal)}).toReal
    have hF : Measurable F := hFull.1
    have hFclip (x : ℚ → ℝ) : F (fun q => x (min 1 (max 0 q))) = F x := by
      apply congrArg (fun z : Set EReal => (sSup z).toReal)
      ext z
      constructor <;> rintro ⟨s, t, hs, hst, ht, hz⟩ <;>
        refine ⟨s, t, hs, hst, ht, ?_⟩ <;>
        simpa only [max_eq_right hs, max_eq_right (hs.trans hst.le),
          min_eq_right ht, min_eq_right (hst.le.trans ht)] using hz
    let U (k : Fin (K + 1)) (w : OmegaB) := F (V k w)
    have hUI : iIndepFun U (Q : Measure OmegaB) := hVI.comp (fun _ => F) (fun _ => hF)
    have hRefEq : (fun w => F (Vref w)) =ᵐ[(Q : Measure OmegaB)] t21BrownianScan B 0 1 := by
      filter_upwards [hFull.2.2.2] with w hw
      change t21BrownianScan B 0 1 w = F (fun q : ℚ => B (q : ℝ).toNNReal w) at hw
      change F (Vref w) = t21BrownianScan B 0 1 w
      exact (hFclip (fun q : ℚ => B (q : ℝ).toNNReal w)).trans hw.symm
    have hULaw (k : Fin (K + 1)) : IdentDistrib (U k) (t21BrownianScan B 0 1)
        (Q : Measure OmegaB) (Q : Measure OmegaB) := by
      have hbase : IdentDistrib (V k) Vref (Q : Measure OmegaB) (Q : Measure OmegaB) :=
        ⟨(hV k).aemeasurable, hVref.aemeasurable, hVL k⟩
      exact ⟨(hbase.comp hF).aemeasurable_fst, hFull.2.1.2.1,
        (hbase.comp hF).map_eq.trans (Measure.map_congr hRefEq)⟩
    have hWRep (k : Fin (K + 1)) := brownian_scan_representation_f2b47043 Q (W k) (hW k) 0 1
      (by norm_num) (by norm_num) (by norm_num)
    have hUEq (k : Fin (K + 1)) : U k =ᵐ[(Q : Measure OmegaB)] t21BrownianScan (W k) 0 1 := by
      filter_upwards [(hWRep k).2.2.2] with w hw
      change t21BrownianScan (W k) 0 1 w = F (fun q : ℚ => W k (q : ℝ).toNNReal w) at hw
      change F (V k w) = t21BrownianScan (W k) 0 1 w
      exact (hFclip (fun q : ℚ => W k (q : ℝ).toNNReal w)).trans hw.symm
    apply hTransfer U hUI hULaw
    have hWfinite (k : Fin (K + 1)) := (hWRep k).2.1.1
    filter_upwards [ae_all_iff.mpr hUEq, ae_all_iff.mpr hfinite,
      ae_all_iff.mpr hWfinite] with w hu hf hw
    apply ciSup_le
    intro k
    rw [hu k]
    let a := signal.tau k.castSucc
    let b := signal.tau k.succ
    let cW (s t : ℝ) : ℝ :=
      |W k t.toNNReal w - W k s.toNNReal w| / Real.sqrt (t - s) - p (t - s)
    let EW : EReal := sSup {z : EReal | ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ z = (cW s t : EReal)}
    have hEW : ⊥ < EW ∧ EW < ⊤ := hw k
    have hE := hf k
    suffices h : EW.toReal - shift k ≤ (E a b w).toReal by
      exact h.trans (le_ciSup (Set.finite_range (fun k : Fin (K + 1) =>
        t21BrownianScan B (signal.tau k.castSucc) (signal.tau k.succ) w)).bddAbove k)
    have hub : EW ≤ (((E a b w).toReal + shift k : ℝ) : EReal) := by
      apply sSup_le
      rintro z ⟨s, t, hs, hst, ht, rfl⟩
      let x := a + L k * s
      let y := a + L k * t
      have hax : a ≤ x := by dsimp [x]; linarith [mul_nonneg (hLpos k).le hs]
      have hxy : x < y := by
        dsimp [x, y]
        linarith [mul_lt_mul_of_pos_left hst (hLpos k)]
      have hyb : y ≤ b := by
        dsimp [y]
        have hh : L k * t ≤ L k * 1 := mul_le_mul_of_nonneg_left ht (hLpos k).le
        have he : L k = b - a := rfl
        linarith
      have hxNN : a.toNNReal + (L k).toNNReal * s.toNNReal = x.toNNReal := by
        apply NNReal.eq
        rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (htau_lo k.castSucc),
          Real.coe_toNNReal _ (hLpos k).le, Real.coe_toNNReal _ hs,
          Real.coe_toNNReal _ ((htau_lo k.castSucc).trans hax)]
      have hyNN : a.toNNReal + (L k).toNNReal * t.toNNReal = y.toNNReal := by
        apply NNReal.eq
        rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (htau_lo k.castSucc),
          Real.coe_toNNReal _ (hLpos k).le, Real.coe_toNNReal _ (hs.trans hst.le),
          Real.coe_toNNReal _ ((htau_lo k.castSucc).trans (hax.trans hxy.le))]
      have hlen : y - x = L k * (t - s) := by dsimp [x, y]; ring
      have hnum : |W k t.toNNReal w - W k s.toNNReal w| / Real.sqrt (t - s) =
          |B y.toNNReal w - B x.toNNReal w| / Real.sqrt (y - x) := by
        change |(B (a.toNNReal + (L k).toNNReal * t.toNNReal) w - B a.toNNReal w) /
            Real.sqrt ((L k).toNNReal : ℝ) -
          (B (a.toNNReal + (L k).toNNReal * s.toNNReal) w - B a.toNNReal w) /
            Real.sqrt ((L k).toNNReal : ℝ)| / Real.sqrt (t - s) = _
        rw [hxNN, hyNN, Real.coe_toNNReal _ (hLpos k).le, ← sub_div]
        rw [show (B y.toNNReal w - B a.toNNReal w) - (B x.toNNReal w - B a.toNNReal w) =
          B y.toNNReal w - B x.toNNReal w by ring]
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_div, hlen, Real.sqrt_mul (hLpos k).le]
      have hlog : Real.log (Real.exp 1 / (y - x)) =
          Real.log (Real.exp 1 / (t - s)) + Real.log (1 / L k) := by
        rw [hlen, show Real.exp 1 / (L k * (t - s)) = (Real.exp 1 / (t - s)) * (1 / L k) by
          field_simp]
        exact Real.log_mul (ne_of_gt (div_pos (Real.exp_pos _) (sub_pos.mpr hst)))
          (ne_of_gt (div_pos (by norm_num) (hLpos k)))
      have hp : p (y - x) ≤ p (t - s) + shift k := by
        let A := 2 * Real.log (Real.exp 1 / (t - s))
        let D := 2 * Real.log (1 / L k)
        have hA : 0 ≤ A := by
          apply mul_nonneg (by norm_num) (Real.log_nonneg _)
          apply (le_div_iff₀ (sub_pos.mpr hst)).mpr
          linarith [Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)]
        have hD : 0 ≤ D := by
          apply mul_nonneg (by norm_num) (Real.log_nonneg _)
          rw [le_div_iff₀ (hLpos k), one_mul]
          exact hLle k
        have hsum : 2 * Real.log (Real.exp 1 / (y - x)) = A + D := by rw [hlog]; dsimp [A, D]; ring
        change Real.sqrt (2 * Real.log (Real.exp 1 / (y - x))) ≤ Real.sqrt A + Real.sqrt D
        rw [hsum]
        have h1 := Real.sq_sqrt hA
        have h2 := Real.sq_sqrt hD
        have h3 := Real.sq_sqrt (add_nonneg hA hD)
        have h4 := mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg D)
        nlinarith [Real.sqrt_nonneg (A + D), Real.sqrt_nonneg A, Real.sqrt_nonneg D]
      have hval : (scoreB w x y : EReal) ≤ E a b w := le_sSup ⟨x, y, hax, hxy, hyb, rfl⟩
      have hvalR : scoreB w x y ≤ (E a b w).toReal := by
        rw [← EReal.coe_toReal (ne_of_lt hE.2) (ne_of_gt hE.1)] at hval
        exact EReal.coe_le_coe_iff.mp hval
      apply EReal.coe_le_coe_iff.mpr
      dsimp only [cW]
      rw [hnum]
      change |B y.toNNReal w - B x.toNNReal w| / Real.sqrt (y - x) - p (y - x) ≤ _ at hvalR
      linarith
    have hh := EReal.toReal_le_toReal hub (ne_of_gt hEW.1) (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at hh
    linarith
  /- @proof-region region.root.f33cc7327f98 end -/

end Statlib.Imported

