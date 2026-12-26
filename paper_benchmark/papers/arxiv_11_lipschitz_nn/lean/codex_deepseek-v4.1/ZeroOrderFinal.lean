import ZeroOrderSerial
import ZeroAssembly
import ZeroEnvelope
import SharedParallel
import PadNet
import Tight
import HighOrderNet

set_option maxHeartbeats 16000000
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open BigOperators

namespace LipschitzNN

/-! ## Final zero-order serial network -/

noncomputable def coarseSSNPConst (d : ℕ) : ℝ :=
  (d : ℝ) * Real.sqrt ((coarseBoolCount d * d : ℕ) : ℝ) *
    (3 * Real.sqrt (2 * Real.exp 1)) ^ Nat.clog 2 d *
    (coarseBoolCount d : ℝ)

lemma coarseSSNPConst_nonneg (d : ℕ) : 0 ≤ coarseSSNPConst d := by
  unfold coarseSSNPConst
  positivity

lemma coarseFeatureLayer_hasNonzero (d : ℕ) (hd : 2 ≤ d) :
    (coarseFeatureLayer d).HasNonzeroEntry := by
  classical
  have hcount : 0 < coarseBoolCount d := by
    simp [coarseBoolCount]
  have hd0 : 0 < d := by omega
  let g : Fin (coarseBoolCount d) := ⟨0, hcount⟩
  let i : Fin d := ⟨0, hd0⟩
  refine ⟨finProdFinEquiv (g, i), i, ?_⟩
  have hval := finProdFinEquiv.symm_apply_apply (g, i)
  simp only [coarseFeatureLayer, Matrix.of_apply]
  have h1 : (finProdFinEquiv.symm (finProdFinEquiv (g, i))).1 = g := by
    rw [hval]
  have h2 : (finProdFinEquiv.symm (finProdFinEquiv (g, i))).2 = i := by
    rw [hval]
  simp [h1, h2]
  cases (coarseBoolEquiv d).symm g i <;> norm_num

lemma coarseFeatureLayer_range' (d : ℕ) (x : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∀ r, 0 ≤ (coarseFeatureLayer d).apply x r ∧
      (coarseFeatureLayer d).apply x r ≤ 1 :=
  coarseFeatureLayer_range d x hx

lemma coarseAct_allLayersNonzero (d B : ℕ) (hd : 2 ≤ d) :
    (coarseAct d B hd).AllLayersNonzero := by
  have hinit : (ActNet.start (coarseFeatureLayer d)).AllLayersNonzero :=
    ActNet.allLayersNonzero_start _ (coarseFeatureLayer_hasNonzero d hd)
  have hprod : (prodNet d B hd).AllLayersNonzero := Scan.prodNet_hasNonzero d B hd
  have hpar : (ActNet.par (coarseBoolCount d) (prodNet d B hd)).AllLayersNonzero :=
    ActNet.allLayersNonzero_par _ (by
      rw [coarseBoolCount_eq]
      positivity) hprod
  exact ActNet.allLayersNonzero_comp _ _ hinit hpar

lemma coarseNet_width_le (d B : ℕ) (hd : 2 ≤ d) (f : E d → ℝ) :
    (coarseNet d B hd f).width ≤ Scan.zeroLiftedWidthBound d := by
  classical
  unfold coarseNet coarseAct
  rw [ActNet.width_finish]
  have hcomp := ActNet.width_comp (ActNet.start (coarseFeatureLayer d))
    (ActNet.par (coarseBoolCount d) (prodNet d B hd))
  have hstart : (ActNet.start (coarseFeatureLayer d)).width =
      max d (coarseBoolCount d * d) := by
    simp [ActNet.start, ActNet.width]
  have hcountpos : 0 < coarseBoolCount d := by
    rw [coarseBoolCount_eq]
    positivity
  have hd_le : d ≤ coarseBoolCount d * d := by
    calc
      d = 1 * d := (one_mul d).symm
      _ ≤ coarseBoolCount d * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hcountpos)
  have hpar : (ActNet.par (coarseBoolCount d) (prodNet d B hd)).width ≤
      coarseBoolCount d * (prodNet d B hd).width :=
    ActNet.width_par_le (n := coarseBoolCount d) _
  have hprod := width_prodNet_le_ten_mul d B hd
  have hmul : coarseBoolCount d * (prodNet d B hd).width ≤
      coarseBoolCount d * (10 * d) :=
    Nat.mul_le_mul_left _ hprod
  have hcomp' : ActNet.width (ActNet.comp (ActNet.start (coarseFeatureLayer d))
      (ActNet.par (coarseBoolCount d) (prodNet d B hd))) ≤
      max (coarseBoolCount d * d) (coarseBoolCount d * (10 * d)) := by
    refine hcomp.trans ?_
    apply max_le
    · rw [hstart]
      exact (max_le hd_le le_rfl).trans (le_max_left _ _)
    · exact (hpar.trans hmul).trans (le_max_right _ _)
  have hcount := coarseBoolCount_eq d
  have hbound : max (coarseBoolCount d * d) (coarseBoolCount d * (10 * d)) ≤
      Scan.zeroLiftedWidthBound d := by
    rw [hcount]
    unfold Scan.zeroLiftedWidthBound
    apply max_le
    · have h1 : 2 ^ d * d ≤ 12 * (2 ^ d * d) := by
        have hpos : 0 < 2 ^ d * d := by positivity
        nlinarith
      have h2 : 12 * (2 ^ d * d) ≤ 12 * (2 ^ d * d) + 4 * 2 ^ d + 14 * d + 24 := by
        omega
      exact h1.trans h2
    · have h1 : 2 ^ d * (10 * d) = 10 * (2 ^ d * d) := by ring
      rw [h1]
      have h2 : 10 * (2 ^ d * d) ≤ 12 * (2 ^ d * d) := by
        have hpos : 0 < 2 ^ d * d := by positivity
        nlinarith
      have h3 : 12 * (2 ^ d * d) ≤ 12 * (2 ^ d * d) + 4 * 2 ^ d + 14 * d + 24 := by
        omega
      exact h2.trans h3
  exact max_le (hcomp'.trans hbound) (by unfold Scan.zeroLiftedWidthBound; omega)

lemma coarseNet_depth_eq (d B : ℕ) (hd : 2 ≤ d) (f : E d → ℝ) (hB : 1 ≤ B) :
    (coarseNet d B hd f).depth = Nat.clog 2 d * (B + 2) + 2 := by
  unfold coarseNet coarseAct
  rw [ActNet.depth_finish, ActNet.depth_comp, ActNet.depth_par, depth_prodNet d B hd hB]
  simp only [ActNet.start, ActNet.depth]
  omega

lemma coarseNet_ssnpp_le (d B : ℕ) (hd : 2 ≤ d) (f : E d → ℝ)
    (hB : 1 ≤ B) (hf : ∀ x ∈ cube d, |f x| ≤ 1) :
    Net.ssnpp (coarseNet d B hd f) ≤ coarseSSNPConst d := by
  classical
  let g1 : ℝ := (d : ℝ) * Real.sqrt ((coarseBoolCount d * d : ℕ) : ℝ)
  let g2 : ℝ := binFactor B ^ Nat.clog 2 d
  have hg1 : ActNet.FineBound (ActNet.start (coarseFeatureLayer d))
      ({Finset.univ} : Finset (Finset (Fin d))) g1 :=
    coarseFeature_start_fineBound d
  have hprodFB : ActNet.FineBound (prodNet d B hd)
      ({Finset.univ} : Finset (Finset (Fin d))) g2 :=
    fineBound_prodNet d B hd hB
  have hg2 : ActNet.FineBound (ActNet.par (coarseBoolCount d) (prodNet d B hd))
      ({Finset.univ} : Finset (Finset (Fin (coarseBoolCount d * d)))) g2 := by
    have hp := ActNet.fineBound_par (coarseBoolCount d) (prodNet d B hd) hprodFB
      (singleton_univ_nonempty d)
    rwa [parPrevFamily_univ] at hp
  have hcomp : ActNet.FineBound (coarseAct d B hd)
      ({Finset.univ} : Finset (Finset (Fin d))) (g1 * g2) := by
    have h := ActNet.comp_fineBound (ActNet.start (coarseFeatureLayer d))
      (ActNet.par (coarseBoolCount d) (prodNet d B hd)) hg1 hg2
    simpa [coarseAct] using h
  have hread := coarseReadoutLayer_boundOn d (f := f) hf
    (ActNet.tailPrev (coarseAct d B hd) {Finset.univ})
  have hss := ActNet.ssnppAux_finish_le_fineBound (coarseAct d B hd)
    (coarseReadoutLayer d f) ({Finset.univ} : Finset (Finset (Fin d)))
    (singleton_univ_nonempty d) hcomp hread
  have hss' : Net.ssnpp (coarseNet d B hd f) ≤
      g1 * g2 * (coarseBoolCount d : ℝ) := by
    simpa [coarseNet, Net.ssnpp, g1, g2] using hss
  have hbin : binFactor B ≤ 3 * Real.sqrt (2 * Real.exp 1) := binFactor_le hB
  have hbin0 : 0 ≤ binFactor B := binFactor_nonneg B
  have hg2le : g2 ≤ (3 * Real.sqrt (2 * Real.exp 1)) ^ Nat.clog 2 d := by
    dsimp [g2]
    exact pow_le_pow_left₀ hbin0 hbin _
  have hpos1 : 0 ≤ g1 := by dsimp [g1]; positivity
  have hpos2 : 0 ≤ (3 * Real.sqrt (2 * Real.exp 1)) ^ Nat.clog 2 d := by positivity
  have hcard0 : 0 ≤ (coarseBoolCount d : ℝ) := by positivity
  have hbound : g1 * g2 * (coarseBoolCount d : ℝ) ≤ coarseSSNPConst d := by
    dsimp [coarseSSNPConst, g1, g2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hg2le hpos1) le_rfl hcard0
      (mul_nonneg hpos1 hpos2)
  exact hss'.trans hbound

/-! ## Pointwise control of the zero-order scanner -/

lemma crossDetailValue_abs_le {m : ℕ} (lev : Fin (m + 1) → ℕ)
    (e : Scan.OuterCell lev → Scan.InnerCell lev → ℝ) {A : ℝ} (hA : 0 < A)
    (he : ∀ a a0, |e a a0| ≤ A) {x : Fin (m + 1) → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hx0le : x 0 ≤ 1) (a : Scan.OuterCell lev) (ha : Scan.inOuterCell lev a x) :
    |Scan.crossDetailValue lev e A x| ≤ A := by
  classical
  let N : ℕ := 2 ^ lev 0
  let h : ℝ := Scan.coordH lev 0
  have hNpos : 0 < N := by
    dsimp [N]
    positivity
  have hh : h = (N : ℝ)⁻¹ := by
    dsimp [h, N, Scan.coordH]
    push_cast
    ring
  have hhpos : 0 < h := Scan.coordH_pos lev 0
  have hx0_nonneg : 0 ≤ x 0 := hx 0
  let k : ℕ := if x 0 = 1 then N - 1 else Nat.floor (x 0 * (N : ℝ))
  have hklt : k < N := by
    dsimp [k]
    split_ifs with hx1
    · omega
    · have hx0lt : x 0 < 1 := lt_of_le_of_ne hx0le hx1
      have hmul : x 0 * (N : ℝ) < (N : ℝ) := by
        calc
          x 0 * (N : ℝ) < 1 * (N : ℝ) := by
            exact mul_lt_mul_of_pos_right hx0lt (by exact_mod_cast hNpos)
          _ = (N : ℝ) := by ring
      exact (Nat.floor_lt (by positivity)).mpr hmul
  have hklo : (k : ℝ) * h ≤ x 0 := by
    dsimp [k]
    split_ifs with hx1
    · rw [hx1, hh]
      have hNcast : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hNpos)]
        norm_num
      rw [hsub]
      apply (div_le_one hNcast).mpr
      linarith
    · have hfloor := Nat.floor_le (a := x 0 * (N : ℝ)) (by positivity)
      rw [hh]
      calc
        (Nat.floor (x 0 * (N : ℝ)) : ℝ) * (N : ℝ)⁻¹
            = (Nat.floor (x 0 * (N : ℝ)) : ℝ) / (N : ℝ) := by
              rw [div_eq_mul_inv]
        _ ≤ x 0 := by
          rw [div_le_iff₀ (by exact_mod_cast hNpos : (0 : ℝ) < (N : ℝ))]
          simpa using hfloor
  have hkhi : x 0 ≤ ((k : ℝ) + 1) * h := by
    dsimp [k]
    split_ifs with hx1
    · rw [hx1, hh]
      have hNcast : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hNpos)]
        norm_num
      rw [hsub]
      field_simp [ne_of_gt hNcast]
      linarith
    · have hlt := Nat.lt_floor_add_one (x 0 * (N : ℝ))
      have hNcast : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      rw [hh]
      have hltdiv : x 0 < ((Nat.floor (x 0 * (N : ℝ)) : ℝ) + 1) / (N : ℝ) := by
        rw [lt_div_iff₀ hNcast]
        simpa [mul_comm] using hlt
      exact le_of_lt hltdiv
  let kf : Scan.InnerCell lev := ⟨k, hklt⟩
  have hsum : (∑ a0 : Scan.InnerCell lev,
      e a a0 * Scan.tentV h a0.val (x 0)) =
      e a kf * Scan.tentV h k (x 0) := by
    refine Finset.sum_eq_single kf ?_ ?_
    · intro b _ hb
      by_cases hlt : b.val < k
      · have hle : ((b.val : ℝ) + 1) * h ≤ (k : ℝ) * h := by
          have hnat : b.val + 1 ≤ k := Nat.succ_le_of_lt hlt
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) hhpos.le
        have hzero := Scan.tentV_eq_zero_of_ge' hhpos.le b.val
          (hle.trans hklo)
        rw [hzero, mul_zero]
      · have hkgt : k < b.val := by
          have hle : k ≤ b.val := le_of_not_gt hlt
          apply lt_of_le_of_ne hle
          intro hEq
          apply hb
          apply Fin.ext
          simpa [kf] using hEq.symm
        have hle : ((k : ℝ) + 1) * h ≤ (b.val : ℝ) * h := by
          have hnat : k + 1 ≤ b.val := Nat.succ_le_of_lt hkgt
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) hhpos.le
        have hzero := Scan.tentV_eq_zero_of_le' hhpos.le b.val
          (hkhi.trans hle)
        rw [hzero, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ kf))
  have hinner_abs : |∑ a0 : Scan.InnerCell lev,
      e a a0 * Scan.tentV h a0.val (x 0)| ≤ A * (h / 2) := by
    rw [hsum, abs_mul]
    have ht0 : 0 ≤ Scan.tentV h k (x 0) := Scan.tentV_nonneg h k (x 0)
    rw [abs_of_nonneg ht0]
    have htle : Scan.tentV h k (x 0) ≤ h / 2 := Scan.tentV_le_half hhpos.le k (x 0)
    have hek := he a kf
    nlinarith [abs_nonneg (e a kf), ht0, htle]
  have hprod_nonneg : 0 ≤ ∏ q : Fin m,
      (2 / Scan.coordH lev q.succ) *
        Scan.tentV (Scan.coordH lev q.succ) (a q).val (x q.succ) := by
    refine Finset.prod_nonneg ?_
    intro q _
    exact mul_nonneg (div_nonneg (by norm_num) (Scan.coordH_pos _ _).le)
      (Scan.tentV_nonneg _ _ _)
  have hprod_le_one : (∏ q : Fin m,
      (2 / Scan.coordH lev q.succ) *
        Scan.tentV (Scan.coordH lev q.succ) (a q).val (x q.succ)) ≤ 1 := by
    refine Finset.prod_le_one (fun q _ => ?_) (fun q _ => ?_)
    · exact mul_nonneg (div_nonneg (by norm_num) (Scan.coordH_pos _ _).le)
        (Scan.tentV_nonneg _ _ _)
    · have hHpos := Scan.coordH_pos lev q.succ
      have htle := Scan.tentV_le_half hHpos.le (a q).val (x q.succ)
      calc
        (2 / Scan.coordH lev q.succ) *
            Scan.tentV (Scan.coordH lev q.succ) (a q).val (x q.succ)
            ≤ (2 / Scan.coordH lev q.succ) * (Scan.coordH lev q.succ / 2) := by
              exact mul_le_mul_of_nonneg_left htle (div_nonneg (by norm_num) hHpos.le)
        _ = 1 := by field_simp [ne_of_gt hHpos]
  have hstrict := Scan.crossDetailValue_strict lev e he hA.le hA hx a ha
  rw [hstrict, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (by norm_num) hhpos.le),
    abs_of_nonneg hprod_nonneg]
  have hc : (2 / h) * |∑ a0 : Scan.InnerCell lev,
      e a a0 * Scan.tentV h a0.val (x 0)| ≤ A := by
    calc
      (2 / h) * |∑ a0 : Scan.InnerCell lev,
          e a a0 * Scan.tentV h a0.val (x 0)|
          ≤ (2 / h) * (A * (h / 2)) :=
            mul_le_mul_of_nonneg_left hinner_abs (div_nonneg (by norm_num) hhpos.le)
      _ = A := by field_simp [ne_of_gt hhpos]
  calc
    (2 / h) * |∑ a0 : Scan.InnerCell lev,
        e a a0 * Scan.tentV h a0.val (x 0)| *
        (∏ q : Fin m, (2 / Scan.coordH lev q.succ) *
          Scan.tentV (Scan.coordH lev q.succ) (a q).val (x q.succ))
        ≤ A * 1 := by
          exact mul_le_mul hc hprod_le_one hprod_nonneg hA.le
    _ = A := mul_one A

/-! ## Summable weights over the pinned zero-order indices -/

lemma zeroScale_mul_zeroEnvelope_le {d J : ℕ} (s : ℝ)
    (σ : Fin d → Option (Fin J)) (hr : 1 ≤ (activeList σ).length) :
    zeroScale s σ * zeroEnvelope s σ hr ≤
      (2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + zeroZeta d s) := by
  have hfac : zeroScale s σ * zeroEnvelopeFactor s σ =
      zeroWeightProduct σ (1 / 2 + zeroZeta d s) := by
    simp only [zeroScale, zeroEnvelopeFactor, zeroWeightProduct]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    have hHpos := activeH_pos σ (activeEquiv σ j).1
    rw [← Real.rpow_add hHpos]
    congr 1
    unfold zeroEta zeroKappa
    ring
  have hw0 : 0 ≤ zeroWeightProduct σ (1 / 2 + zeroZeta d s) :=
    zeroWeightProduct_nonneg σ _
  have hpow0 : 0 ≤ (2 : ℝ) ^ d := by positivity
  calc
    zeroScale s σ * zeroEnvelope s σ hr
        = ((2 : ℝ) ^ d * zeroMinH σ hr) *
            (zeroScale s σ * zeroEnvelopeFactor s σ) := by
          unfold zeroEnvelope
          ring
    _ = ((2 : ℝ) ^ d * zeroMinH σ hr) *
          zeroWeightProduct σ (1 / 2 + zeroZeta d s) := by rw [hfac]
    _ ≤ ((2 : ℝ) ^ d * 1) * zeroWeightProduct σ (1 / 2 + zeroZeta d s) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (zeroMinH_le_one σ hr) hpow0) hw0
    _ = (2 : ℝ) ^ d * zeroWeightProduct σ (1 / 2 + zeroZeta d s) := by ring

noncomputable def zeroPinnedCoordWeight (J : ℕ) (β : ℝ) : Option (Fin J) → ℝ
  | none => 2
  | some l => zeroCoordWeight (J := J) β (some l)

lemma prod_zeroPinnedCoordWeight {d J : ℕ} (σ : Fin d → Option (Fin J)) (β : ℝ) :
    (∏ i : Fin d, zeroPinnedCoordWeight J β (σ i)) =
      (2 : ℝ) ^ (inactiveList σ).length * zeroWeightProduct σ β := by
  classical
  have hnat := two_pow_inactive_eq_prod (d := d) (J := J) σ
  have hpow : (2 : ℝ) ^ (inactiveList σ).length =
      ∏ i : Fin d, (if σ i = none then (2 : ℝ) else 1) := by
    calc
      (2 : ℝ) ^ (inactiveList σ).length
          = (((2 : ℕ) ^ (inactiveList σ).length : ℕ) : ℝ) := by norm_num
      _ = ((∏ i : Fin d, (if σ i = none then (2 : ℕ) else 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
      _ = ∏ i : Fin d, ((if σ i = none then (2 : ℕ) else 1) : ℝ) := by
            rw [Nat.cast_prod]
            simp only [Nat.cast_ite, Nat.cast_ofNat, Nat.cast_one]
      _ = ∏ i : Fin d, (if σ i = none then (2 : ℝ) else 1) := by
            refine Finset.prod_congr rfl ?_
            intro i _
            by_cases h : σ i = none <;> simp [h]
  rw [hpow, zeroWeightProduct_eq_coord, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  cases h : σ i <;> simp [zeroPinnedCoordWeight, zeroCoordWeight, h]

lemma sum_coord_prod_real {d J : ℕ} (w : Option (Fin J) → ℝ) :
    (∑ σ : Fin d → Option (Fin J), ∏ i : Fin d, w (σ i)) =
      (∑ o : Option (Fin J), w o) ^ d := by
  classical
  calc
    (∑ σ : Fin d → Option (Fin J), ∏ i : Fin d, w (σ i))
        = ∏ i : Fin d, ∑ o : Option (Fin J), w o :=
          (Fintype.prod_sum (fun (_ : Fin d) (o : Option (Fin J)) => w o)).symm
    _ = (∑ o : Option (Fin J), w o) ^ d := by simp

lemma sum_all_inactive_mul_weightProduct {d J : ℕ} (β : ℝ) :
    (∑ σ : Fin d → Option (Fin J),
      (2 : ℝ) ^ (inactiveList σ).length * zeroWeightProduct σ β) =
      (∑ o : Option (Fin J), zeroPinnedCoordWeight J β o) ^ d := by
  calc
    (∑ σ : Fin d → Option (Fin J),
      (2 : ℝ) ^ (inactiveList σ).length * zeroWeightProduct σ β)
        = ∑ σ : Fin d → Option (Fin J),
            ∏ i : Fin d, zeroPinnedCoordWeight J β (σ i) := by
          refine Finset.sum_congr rfl ?_
          intro σ _
          exact (prod_zeroPinnedCoordWeight σ β).symm
    _ = (∑ o : Option (Fin J), zeroPinnedCoordWeight J β o) ^ d :=
          sum_coord_prod_real (zeroPinnedCoordWeight J β)

lemma zeroPinnedCoordWeight_sum_le {J : ℕ} {β : ℝ} (hβ : 0 < β) :
    (∑ o : Option (Fin J), zeroPinnedCoordWeight J β o) ≤
      2 + 1 / (1 - (1 / 2 : ℝ) ^ β) := by
  have hgeom := coordWeightSum_le_geom (J := J) hβ
  have hcoord : (∑ o : Option (Fin J), zeroCoordWeight (J := J) β o) =
      1 + ∑ l : Fin J, zeroCoordWeight (J := J) β (some l) := by
    rw [Fintype.sum_option]
    simp [zeroCoordWeight]
  have hpin : (∑ o : Option (Fin J), zeroPinnedCoordWeight J β o) =
      2 + ∑ l : Fin J, zeroCoordWeight (J := J) β (some l) := by
    rw [Fintype.sum_option]
    simp [zeroPinnedCoordWeight]
  rw [hpin]
  linarith

noncomputable def zeroPinnedWeightSumConst (d : ℕ) (β : ℝ) : ℝ :=
  (2 + 1 / (1 - (1 / 2 : ℝ) ^ β)) ^ d

noncomputable def zeroScaleSumConst (d : ℕ) (s : ℝ) : ℝ :=
  zeroPinnedWeightSumConst d (zeroKappa d s)

noncomputable def zeroEnvelopeSumConst (d : ℕ) (s : ℝ) : ℝ :=
  zeroPinnedWeightSumConst d (1 / 2 + zeroZeta d s)

lemma zeroPinnedWeightSumConst_nonneg {d : ℕ} {β : ℝ} (hβ : 0 < β) :
    0 ≤ zeroPinnedWeightSumConst d β := by
  unfold zeroPinnedWeightSumConst
  have hr0 : 0 ≤ (1 / 2 : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
  have hr1 : (1 / 2 : ℝ) ^ β < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hden : 0 < 1 - (1 / 2 : ℝ) ^ β := by linarith
  positivity

lemma sum_over_bool_subtype_const {d : ℕ} (σ : Fin d → Option (Fin J)) (c : ℝ) :
    (∑ _ε : ({i : Fin d // i ∈ inactiveList σ} → Bool), c) =
      (2 : ℝ) ^ (inactiveList σ).length * c := by
  classical
  let e := nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ)
  have hcard : Fintype.card {i : Fin d // i ∈ inactiveList σ} =
      (inactiveList σ).length := by
    simpa using (Fintype.card_congr e).symm
  rw [Finset.sum_const, nsmul_eq_mul]
  change ((Fintype.card ({i : Fin d // i ∈ inactiveList σ} → Bool) : ℕ) : ℝ) * c = _
  rw [Fintype.card_fun, Fintype.card_bool, hcard]
  norm_num

lemma sum_pinned_weightProduct_le {d J : ℕ} {β : ℝ} (hβ : 0 < β) :
    (∑ p : ZeroPinnedIndex d J, zeroWeightProduct p.1.1 β) ≤
      (2 + 1 / (1 - (1 / 2 : ℝ) ^ β)) ^ d := by
  classical
  let σ0 : Fin d → Option (Fin J) := fun _ => none
  let f : (Fin d → Option (Fin J)) → ℝ := fun σ =>
    ∑ _ε : ({i : Fin d // i ∈ inactiveList σ} → Bool), zeroWeightProduct σ β
  have hf : ∀ σ, f σ =
      (2 : ℝ) ^ (inactiveList σ).length * zeroWeightProduct σ β := fun σ =>
    sum_over_bool_subtype_const σ (zeroWeightProduct σ β)
  have hpinned : (∑ p : ZeroPinnedIndex d J, zeroWeightProduct p.1.1 β) =
      ∑ σ : {σ : Fin d → Option (Fin J) // σ ≠ σ0}, f σ.1 := by
    rw [Fintype.sum_sigma]
  have htotal := Fintype.sum_eq_add_sum_subtype_ne f σ0
  have hfnonneg : ∀ σ, 0 ≤ f σ := by
    intro σ
    rw [hf σ]
    exact mul_nonneg (by positivity) (zeroWeightProduct_nonneg σ β)
  have hpinned_le : (∑ σ : {σ : Fin d → Option (Fin J) // σ ≠ σ0}, f σ.1) ≤
      ∑ σ : Fin d → Option (Fin J), f σ := by
    rw [htotal]
    linarith [hfnonneg σ0]
  have hsumall : (∑ σ : Fin d → Option (Fin J), f σ) =
      (∑ o : Option (Fin J), zeroPinnedCoordWeight J β o) ^ d := by
    calc
      (∑ σ, f σ) = ∑ σ, (2 : ℝ) ^ (inactiveList σ).length *
          zeroWeightProduct σ β := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            exact hf σ
      _ = _ := sum_all_inactive_mul_weightProduct (d := d) (J := J) β
  have hcoord := zeroPinnedCoordWeight_sum_le (J := J) hβ
  have hbase0 : 0 ≤ ∑ o : Option (Fin J), zeroPinnedCoordWeight J β o := by
    refine Finset.sum_nonneg ?_
    intro o _
    cases o with
    | none => simp [zeroPinnedCoordWeight]
    | some l =>
        simpa [zeroPinnedCoordWeight] using zeroCoordWeight_nonneg (J := J) (β := β) (some l)
  have hpow := pow_le_pow_left₀ hbase0 hcoord d
  have hle1 : (∑ p : ZeroPinnedIndex d J, zeroWeightProduct p.1.1 β) ≤
      ∑ σ : Fin d → Option (Fin J), f σ := by
    rw [hpinned]
    exact hpinned_le
  have hle2 : (∑ σ : Fin d → Option (Fin J), f σ) ≤
      (2 + 1 / (1 - (1 / 2 : ℝ) ^ β)) ^ d := by
    rw [hsumall]
    exact hpow
  exact hle1.trans hle2

lemma sum_pinned_zeroScale_le {d J : ℕ} {s : ℝ} (hd : 2 ≤ d)
    (hs : (d : ℝ) / 2 + 1 < s) :
    (∑ p : ZeroPinnedIndex d J, zeroScale s p.1.1) ≤
      (2 + 1 / (1 - (1 / 2 : ℝ) ^ zeroKappa d s)) ^ d := by
  classical
  let σ0 : Fin d → Option (Fin J) := fun _ => none
  let f : (Fin d → Option (Fin J)) → ℝ := fun σ =>
    ∑ _ε : ({i : Fin d // i ∈ inactiveList σ} → Bool), zeroScale s σ
  have hf : ∀ σ, f σ = (2 : ℝ) ^ (inactiveList σ).length * zeroScale s σ :=
    fun σ => sum_over_bool_subtype_const σ (zeroScale s σ)
  have hpinned : (∑ p : ZeroPinnedIndex d J, zeroScale s p.1.1) =
      ∑ σ : {σ : Fin d → Option (Fin J) // σ ≠ σ0}, f σ.1 := by
    rw [Fintype.sum_sigma]
  have htotal := Fintype.sum_eq_add_sum_subtype_ne f σ0
  have hfnonneg : ∀ σ, 0 ≤ f σ := by
    intro σ
    rw [hf σ]
    exact mul_nonneg (by positivity) (zeroScale_nonneg s σ)
  have hpinned_le : (∑ σ : {σ : Fin d → Option (Fin J) // σ ≠ σ0}, f σ.1) ≤
      ∑ σ : Fin d → Option (Fin J), f σ := by
    rw [htotal]
    linarith [hfnonneg σ0]
  have hsumall : (∑ σ : Fin d → Option (Fin J), f σ) =
      (∑ o : Option (Fin J), zeroPinnedCoordWeight J (zeroKappa d s) o) ^ d := by
    calc
      (∑ σ, f σ) = ∑ σ, (2 : ℝ) ^ (inactiveList σ).length * zeroScale s σ := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            exact hf σ
      _ = ∑ σ, (2 : ℝ) ^ (inactiveList σ).length *
            zeroWeightProduct σ (zeroKappa d s) := rfl
      _ = _ := sum_all_inactive_mul_weightProduct (d := d) (J := J) (zeroKappa d s)
  have hκpos : 0 < zeroKappa d s := zeroKappa_pos (by omega) hs
  have hcoord := zeroPinnedCoordWeight_sum_le (J := J) hκpos
  have hbase0 : 0 ≤ ∑ o : Option (Fin J), zeroPinnedCoordWeight J (zeroKappa d s) o := by
    refine Finset.sum_nonneg ?_
    intro o _
    cases o with
    | none => simp [zeroPinnedCoordWeight]
    | some l =>
        simpa [zeroPinnedCoordWeight] using
          zeroCoordWeight_nonneg (J := J) (β := zeroKappa d s) (some l)
  have hpow := pow_le_pow_left₀ hbase0 hcoord d
  have hle1 : (∑ p : ZeroPinnedIndex d J, zeroScale s p.1.1) ≤
      ∑ σ : Fin d → Option (Fin J), f σ := by
    rw [hpinned]
    exact hpinned_le
  have hle2 : (∑ σ : Fin d → Option (Fin J), f σ) ≤
      (2 + 1 / (1 - (1 / 2 : ℝ) ^ zeroKappa d s)) ^ d := by
    rw [hsumall]
    exact hpow
  exact hle1.trans hle2

lemma sum_pinned_zeroWeightProduct_le {d J : ℕ} {s : ℝ} (hd : 2 ≤ d)
    (hs : (d : ℝ) / 2 + 1 < s) :
    (∑ p : ZeroPinnedIndex d J,
      zeroWeightProduct p.1.1 (1 / 2 + zeroZeta d s)) ≤
      (2 + 1 / (1 - (1 / 2 : ℝ) ^ (1 / 2 + zeroZeta d s))) ^ d :=
  sum_pinned_weightProduct_le (d := d) (J := J)
    (one_half_add_zeta_pos (by omega) hs)

lemma zeroScaleSumConst_nonneg {d : ℕ} {s : ℝ} (hd : 2 ≤ d)
    (hs : (d : ℝ) / 2 + 1 < s) :
    0 ≤ zeroScaleSumConst d s := by
  unfold zeroScaleSumConst
  exact zeroPinnedWeightSumConst_nonneg (zeroKappa_pos (by omega) hs)

lemma zeroEnvelopeSumConst_nonneg {d : ℕ} {s : ℝ} (hd : 2 ≤ d)
    (hs : (d : ℝ) / 2 + 1 < s) :
    0 ≤ zeroEnvelopeSumConst d s := by
  unfold zeroEnvelopeSumConst
  exact zeroPinnedWeightSumConst_nonneg (one_half_add_zeta_pos (by omega) hs)

lemma sum_pinned_scale_mul_envelope_le {d J : ℕ} {s : ℝ} (hd : 2 ≤ d)
    (hs : (d : ℝ) / 2 + 1 < s) :
    (∑ p : ZeroPinnedIndex d J,
      zeroScale s p.1.1 * zeroEnvelope s p.1.1
        (Nat.succ_le_of_lt (activeList_nonempty_of_ne_none p.1.2))) ≤
      (2 : ℝ) ^ d * zeroEnvelopeSumConst d s := by
  classical
  calc
    (∑ p : ZeroPinnedIndex d J,
        zeroScale s p.1.1 * zeroEnvelope s p.1.1
          (Nat.succ_le_of_lt (activeList_nonempty_of_ne_none p.1.2)))
        ≤ ∑ p : ZeroPinnedIndex d J,
            (2 : ℝ) ^ d * zeroWeightProduct p.1.1 (1 / 2 + zeroZeta d s) := by
          refine Finset.sum_le_sum ?_
          intro p _
          exact zeroScale_mul_zeroEnvelope_le s p.1.1 _
    _ = (2 : ℝ) ^ d * ∑ p : ZeroPinnedIndex d J,
          zeroWeightProduct p.1.1 (1 / 2 + zeroZeta d s) := by
          rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ d * zeroEnvelopeSumConst d s := by
          apply mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_pinned_zeroWeightProduct_le hd hs

lemma zeroLev_irrel {d J : ℕ} (σ : Fin d → Option (Fin J))
    (h1 h2 : 1 ≤ (activeList σ).length) : zeroLev σ h1 = zeroLev σ h2 := by
  unfold zeroLev
  rfl

lemma sum_pinned_active_pow_le (d J : ℕ) :
    (∑ p : ZeroPinnedIndex d J,
      ∏ i : Fin ((activeList p.1.1).length - 1 + 1),
        (2 : ℕ) ^ zeroLev p.1.1
          (Nat.succ_le_of_lt (activeList_nonempty_of_ne_none p.1.2)) i) ≤
      (2 ^ J + 1) ^ d := by
  classical
  let σ0 : Fin d → Option (Fin J) := fun _ => none
  let w : (Fin d → Option (Fin J)) → ℕ := fun σ =>
    ∏ j : Fin d, zeroScanCoordWeight J (σ j)
  have hpinned :
      (∑ p : ZeroPinnedIndex d J,
        ∏ i : Fin ((activeList p.1.1).length - 1 + 1),
          (2 : ℕ) ^ zeroLev p.1.1
            (Nat.succ_le_of_lt (activeList_nonempty_of_ne_none p.1.2)) i) =
      ∑ σ : {σ : Fin d → Option (Fin J) // σ ≠ σ0}, w σ.1 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl ?_
    intro σ _
    dsimp only
    let hr : 1 ≤ (activeList σ.1).length :=
      Nat.succ_le_of_lt (activeList_nonempty_of_ne_none σ.2)
    let c : ℕ := ∏ i : Fin ((activeList σ.1).length - 1 + 1),
      (2 : ℕ) ^ zeroLev σ.1 hr i
    have hinner : (∑ y : ({i : Fin d // i ∈ inactiveList σ.1} → Bool),
        let p : ZeroPinnedIndex d J := ⟨σ, y⟩
        ∏ i : Fin ((activeList p.1.1).length - 1 + 1),
          (2 : ℕ) ^ zeroLev p.1.1
            (Nat.succ_le_of_lt (activeList_nonempty_of_ne_none p.1.2)) i) =
        ∑ _y : ({i : Fin d // i ∈ inactiveList σ.1} → Bool), c := by
      refine Finset.sum_congr rfl ?_
      intro y _
      let p : ZeroPinnedIndex d J := ⟨σ, y⟩
      have hy : 1 ≤ (activeList σ.1).length :=
        Nat.succ_le_of_lt (activeList_nonempty_of_ne_none σ.2)
      change (∏ i : Fin ((activeList p.1.1).length - 1 + 1),
          (2 : ℕ) ^ zeroLev p.1.1
            (Nat.succ_le_of_lt (activeList_nonempty_of_ne_none p.1.2)) i) = c
      dsimp [p]
    have hcard : Fintype.card
        ({i : Fin d // i ∈ inactiveList σ.1} → Bool) =
        (2 : ℕ) ^ (inactiveList σ.1).length := by
      rw [Fintype.card_fun, Fintype.card_bool]
      congr 1
      have hc := Fintype.card_congr
        (nodupFinListEquiv (inactiveList σ.1) (inactiveList_nodup σ.1))
      simpa using hc.symm
    rw [hinner, Finset.sum_const, nsmul_eq_mul]
    change Fintype.card ({i : Fin d // i ∈ inactiveList σ.1} → Bool) * c = w σ.1
    rw [hcard]
    simpa [c] using prod_active_pow_eq_scan_weight σ.1 hr
  have htotal := Fintype.sum_eq_add_sum_subtype_ne w σ0
  have hsub_le : (∑ σ : {σ : Fin d → Option (Fin J) // σ ≠ σ0}, w σ.1) ≤
      ∑ σ : Fin d → Option (Fin J), w σ := by
    rw [htotal]
    have hw0 : 0 ≤ w σ0 := by
      dsimp [w]
      exact Finset.prod_nonneg (fun j _ => Nat.zero_le _)
    omega
  have hall : (∑ σ : Fin d → Option (Fin J), w σ) = (2 ^ J + 1) ^ d := by
    calc
      (∑ σ : Fin d → Option (Fin J), w σ)
          = (∑ o : Option (Fin J), zeroScanCoordWeight J o) ^ d :=
            sum_coord_weight_prod (d := d) (J := J) (zeroScanCoordWeight J)
      _ = (2 ^ J + 1) ^ d := by rw [sum_scan_coord_weight]
  rw [hpinned]
  exact hsub_le.trans (le_of_eq hall)

lemma card_zeroPinnedIndex_le (d J : ℕ) :
    Fintype.card (ZeroPinnedIndex d J) ≤ (J + 2) ^ d := by
  classical
  let σ0 : Fin d → Option (Fin J) := fun _ => none
  let n : (Fin d → Option (Fin J)) → ℕ := fun σ =>
    (2 : ℕ) ^ (inactiveList σ).length
  have hpinned : Fintype.card (ZeroPinnedIndex d J) =
      ∑ σ : {σ : Fin d → Option (Fin J) // σ ≠ σ0}, n σ.1 := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [Fintype.card_fun, Fintype.card_bool]
    congr 1
    have hc := Fintype.card_congr
      (nodupFinListEquiv (inactiveList σ.1) (inactiveList_nodup σ.1))
    simpa using hc.symm
  have htotal := Fintype.sum_eq_add_sum_subtype_ne n σ0
  have hsub_le : (∑ σ : {σ : Fin d → Option (Fin J) // σ ≠ σ0}, n σ.1) ≤
      ∑ σ : Fin d → Option (Fin J), n σ := by
    rw [htotal]
    have hn0 : 0 ≤ n σ0 := Nat.zero_le _
    omega
  have hall : (∑ σ : Fin d → Option (Fin J), n σ) = (J + 2) ^ d :=
    sum_two_pow_inactive_eq d J
  rw [hpinned]
  exact hsub_le.trans (le_of_eq hall)

/-! ## The coarse term and the detail terms -/

def coarseHasEndpointValue (d : ℕ) (f : E d → ℝ) : Prop :=
  ∃ ε : Fin d → Bool, f (endpointPoint d ε) ≠ 0

noncomputable def coarseTermNet (d B : ℕ) (hd : 2 ≤ d) (f : E d → ℝ) : Net d 1 :=
  by
    classical
    exact if coarseHasEndpointValue d f then coarseNet d B hd f else Net.zeroNet d

lemma coarseReadoutLayer_hasNonzero_of_hasEndpoint {d : ℕ} {f : E d → ℝ}
    (h : coarseHasEndpointValue d f) :
    (coarseReadoutLayer d f).HasNonzeroEntry := by
  classical
  rcases h with ⟨ε, hε⟩
  let g : Fin (coarseBoolCount d) := coarseBoolEquiv d ε
  let c : Fin (coarseBoolCount d * 1) := finProdFinEquiv (g, (0 : Fin 1))
  refine ⟨(0 : Fin 1), c, ?_⟩
  simp only [coarseReadoutLayer, Matrix.of_apply]
  have hc : (finProdFinEquiv.symm c).1 = g := by
    simp [c]
  have hg : (coarseBoolEquiv d).symm g = ε := by
    simp [g]
  rw [hc, hg]
  exact hε

lemma coarseNet_allLayersNonzero_of_hasEndpoint (d B : ℕ) (hd : 2 ≤ d)
    (f : E d → ℝ) (h : coarseHasEndpointValue d f) :
    (coarseNet d B hd f).AllLayersNonzero := by
  have hact := coarseAct_allLayersNonzero d B hd
  have hread := coarseReadoutLayer_hasNonzero_of_hasEndpoint (d := d) h
  simpa [coarseNet] using
    (ActNet.allLayersNonzero_finish (coarseAct d B hd) (coarseReadoutLayer d f) hact hread)

lemma coarseNet_pos_of_hasEndpoint (d B : ℕ) (hd : 2 ≤ d) (f : E d → ℝ)
    (h : coarseHasEndpointValue d f) : 0 < Net.ssnpp (coarseNet d B hd f) :=
  Net.ssnpp_pos_of_allLayersNonzero (coarseNet d B hd f) (by omega)
    (coarseNet_allLayersNonzero_of_hasEndpoint d B hd f h)

lemma coarseTermNet_pos (d B : ℕ) (hd : 2 ≤ d) (f : E d → ℝ) :
    match coarseTermNet d B hd f with
    | Net.affine _ => True
    | Net.relu _ _ => 0 < Net.ssnpp (coarseTermNet d B hd f) := by
  classical
  unfold coarseTermNet
  by_cases h : coarseHasEndpointValue d f
  · simp only [if_pos h]
    cases hnet : coarseNet d B hd f with
    | affine L => trivial
    | relu L rest =>
        rw [← hnet]
        exact coarseNet_pos_of_hasEndpoint d B hd f h
  · simp only [if_neg h]
    simp [Net.zeroNet]

lemma coarseTermNet_width_le (d B : ℕ) (hd : 2 ≤ d) (f : E d → ℝ) :
    (coarseTermNet d B hd f).width ≤ Scan.zeroLiftedWidthBound d := by
  classical
  unfold coarseTermNet
  split_ifs
  · exact coarseNet_width_le d B hd f
  · simp only [Net.width_zeroNet]
    have hdpos : 0 < d := by omega
    have hpowpos : 0 < 2 ^ d := by positivity
    have hsub : d ≤ 12 * (2 ^ d * d) := by
      calc
        d = 1 * d := (one_mul d).symm
        _ ≤ (2 ^ d) * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hpowpos)
        _ ≤ 12 * (2 ^ d * d) := by
          have := Nat.le_mul_of_pos_left (2 ^ d * d) (by norm_num : 0 < 12)
          simpa [mul_assoc] using this
    unfold Scan.zeroLiftedWidthBound
    omega

lemma coarseTermNet_depth_le (d B : ℕ) (hd : 2 ≤ d) (f : E d → ℝ) (hB : 1 ≤ B) :
    (coarseTermNet d B hd f).depth ≤ Nat.clog 2 d * (B + 2) + 2 := by
  classical
  unfold coarseTermNet
  split_ifs
  · rw [coarseNet_depth_eq d B hd f hB]
  · rw [Net.depth_zeroNet]
    omega

lemma coarseTermNet_eval_error (d B : ℕ) (hd : 2 ≤ d) (f : E d → ℝ)
    (hB : 1 ≤ B) (hf : ∀ x ∈ cube d, |f x| ≤ 1)
    (x : E d) (hx : x ∈ cube d) :
    |Net.eval (coarseTermNet d B hd f) x - zeroInterp d 1 f x| ≤
      (2 : ℝ) ^ d * coarseErrFactor d B := by
  classical
  unfold coarseTermNet
  split_ifs with h
  · have hcoarse := coarseNet_error d B hd hB f hf x hx
    have hcount : coarseBoolCount d = 2 ^ d := coarseBoolCount_eq d
    simpa [hcount] using hcoarse
  · have hzero : ∀ ε : Fin d → Bool, f (endpointPoint d ε) = 0 := by
      intro ε
      by_contra hne
      exact h ⟨ε, hne⟩
    have hzi : zeroInterp d 1 f x = 0 := by
      rw [zeroInterp_one_eq_endpoint d f hx]
      exact Finset.sum_eq_zero (fun ε _ => by simp [hzero ε])
    rw [hzi, Net.eval_zeroNet, sub_zero, abs_zero]
    have hβ : (0 : ℝ) ≤ coarseErrFactor d B := by
      unfold coarseErrFactor
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 d := by
        exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
      have : 0 ≤ (2 : ℝ) ^ Nat.clog 2 d - 1 := by linarith
      positivity
    positivity

lemma coarseTermNet_ssnpp_le (d B : ℕ) (hd : 2 ≤ d) (f : E d → ℝ)
    (hB : 1 ≤ B) (hf : ∀ x ∈ cube d, |f x| ≤ 1) :
    Net.ssnpp (coarseTermNet d B hd f) ≤ coarseSSNPConst d := by
  classical
  unfold coarseTermNet
  split_ifs
  · exact coarseNet_ssnpp_le d B hd f hB hf
  · rw [Net.ssnpp_zeroNet]
    exact coarseSSNPConst_nonneg d

lemma coarseTermNet_eval_abs_le (d B : ℕ) (hd : 2 ≤ d) (f : E d → ℝ)
    (hB : 1 ≤ B) (hf : ∀ x ∈ cube d, |f x| ≤ 1)
    (x : E d) (hx : x ∈ cube d) :
    |Net.eval (coarseTermNet d B hd f) x| ≤
      1 + (2 : ℝ) ^ d * coarseErrFactor d B := by
  have herr := coarseTermNet_eval_error d B hd f hB hf x hx
  have hzi := zeroInterp_one_abs_le d hf hx
  calc
    |Net.eval (coarseTermNet d B hd f) x|
        = |(Net.eval (coarseTermNet d B hd f) x - zeroInterp d 1 f x) +
            zeroInterp d 1 f x| := by ring
    _ ≤ |Net.eval (coarseTermNet d B hd f) x - zeroInterp d 1 f x| +
          |zeroInterp d 1 f x| := abs_add_le _ _
    _ ≤ (2 : ℝ) ^ d * coarseErrFactor d B + 1 := add_le_add herr hzi
    _ = 1 + (2 : ℝ) ^ d * coarseErrFactor d B := by ring

lemma boundaryProduct_abs_le {d J : ℕ} (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) {x : E d} (hx : x ∈ cube d) :
    |boundaryProduct σ ε x| ≤ 1 := by
  unfold boundaryProduct
  have hprod0 : 0 ≤ ∏ i : {i : Fin d // i ∈ inactiveList σ}, rhoBool (ε i) (x.ofLp i.1) := by
    exact Finset.prod_nonneg (fun i _ =>
      rhoBool_nonneg (hx i.1).1 (hx i.1).2)
  rw [abs_of_nonneg hprod0]
  exact Finset.prod_le_one (fun i _ =>
      rhoBool_nonneg (hx i.1).1 (hx i.1).2)
    (fun i _ => rhoBool_le_one (hx i.1).1 (hx i.1).2)

lemma zeroOuterCellOf_inOuterCell {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) (x : E d) (hx : x ∈ cube d) :
    Scan.inOuterCell (zeroLev σ hr) (zeroOuterCellOf σ hr x hx)
      (zeroActiveVec σ hr x) := by
  intro q
  let i : Fin ((activeList σ).length - 1 + 1) := q.succ
  let j := (zeroCoordEquiv σ hr).symm (Sum.inr i)
  have hspec := activeCell_spec_mul σ x j hx
  have hH : Scan.coordH (zeroLev σ hr) i = activeH σ j := by
    simpa [j] using coordH_zeroLev σ hr i
  have hval : (zeroOuterCellOf σ hr x hx q).val = (activeCell σ x j hx).val := by
    simp [zeroOuterCellOf, i, j, Fin.val_cast]
  have hxa : zeroActiveVec σ hr x i = x.ofLp j := rfl
  constructor
  · rw [hval, hH, hxa]
    exact hspec.1
  · rw [hval, hH, hxa]
    exact hspec.2

lemma zeroDetailTarget_abs_le {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (σ : Fin d → Option (Fin J)) (hne : σ ≠ fun _ => none)
    (hr : 1 ≤ (activeList σ).length)
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) (x : E d) (hx : x ∈ cube d) :
    |(zeroScale s σ)⁻¹ *
        optOpList (activeList σ) σ (boundaryTerm σ ε f) x *
        boundaryProduct σ ε x| ≤
      zeroEnvelope s σ hr := by
  classical
  let lev := zeroLev σ hr
  let e := zeroScannerCoeff (s := s) (f := f) σ hr ε
  let A := zeroEnvelope s σ hr
  let xa := zeroActiveVec σ hr x
  let a := zeroOuterCellOf σ hr x hx
  have hApos : 0 < A := zeroEnvelope_pos σ hr
  have he : ∀ a a0, |e a a0| ≤ A := fun a a0 =>
    zeroScannerCoeff_bound hf hd hs σ hne hr ε a a0
  have hxa_nonneg : ∀ i, 0 ≤ xa i := fun i => (hx _).1
  have hxa0le : xa 0 ≤ 1 := by
    have := (hx ((zeroCoordEquiv σ hr).symm (Sum.inr 0))).2
    simpa [xa, zeroActiveVec] using this
  have ha := zeroOuterCellOf_inOuterCell σ hr x hx
  have hcross_abs := crossDetailValue_abs_le lev e hApos he hxa_nonneg hxa0le a ha
  have hcross_eq := crossDetailValue_zeroScannerCoeff hf hd hs σ hne hr ε x hx
  have hopt : |(zeroScale s σ)⁻¹ *
      optOpList (activeList σ) σ (boundaryTerm σ ε f) x| ≤ A := by
    rw [← hcross_eq]
    exact hcross_abs
  have hbp := boundaryProduct_abs_le σ ε hx
  calc
    |(zeroScale s σ)⁻¹ *
        optOpList (activeList σ) σ (boundaryTerm σ ε f) x *
        boundaryProduct σ ε x|
        = |(zeroScale s σ)⁻¹ *
            optOpList (activeList σ) σ (boundaryTerm σ ε f) x| *
            |boundaryProduct σ ε x| := abs_mul _ _
    _ ≤ A * 1 := mul_le_mul hopt hbp (abs_nonneg _) hApos.le
    _ = A := mul_one A

noncomputable def zeroPinnedHR {d J : ℕ} (p : ZeroPinnedIndex d J) :
    1 ≤ (activeList p.1.1).length :=
  Nat.succ_le_of_lt (activeList_nonempty_of_ne_none p.1.2)

noncomputable def zeroDetailNet (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) (p : ZeroPinnedIndex d J) : Net d 1 :=
  Scan.liftedPinnedDetailNet
    (zeroCoordEquiv p.1.1 (zeroPinnedHR p))
    (zeroLev p.1.1 (zeroPinnedHR p))
    (zeroScannerCoeff (s := s) (f := f) p.1.1 (zeroPinnedHR p) p.2)
    (zeroEnvelope s p.1.1 (zeroPinnedHR p))
    B hd (Scan.parityOfInactive p.1.1 p.2)

lemma zeroDetailNet_width_le (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) (p : ZeroPinnedIndex d J) :
    (zeroDetailNet d J B s hd f p).width ≤ Scan.zeroLiftedWidthBound d := by
  have h := Scan.liftedPinnedDetailNet_width_le (B := B)
    (zeroCoordEquiv p.1.1 (zeroPinnedHR p))
    (zeroLev p.1.1 (zeroPinnedHR p))
    (zeroScannerCoeff (s := s) (f := f) p.1.1 (zeroPinnedHR p) p.2)
    (zeroEnvelope s p.1.1 (zeroPinnedHR p)) hd
    (Scan.parityOfInactive p.1.1 p.2)
  exact h.trans (Scan.liftedWidthBound_zero_le p.1.1 (zeroPinnedHR p))

lemma zeroDetailNet_depth_eq (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) (p : ZeroPinnedIndex d J) (hB : 1 ≤ B) :
    (zeroDetailNet d J B s hd f p).depth =
      (Scan.fullScan (zeroLev p.1.1 (zeroPinnedHR p))
        (zeroScannerCoeff (s := s) (f := f) p.1.1 (zeroPinnedHR p) p.2)
        (zeroEnvelope s p.1.1 (zeroPinnedHR p))).depth +
        Nat.clog 2 d * (B + 2) + 5 := by
  exact Scan.liftedPinnedDetailNet_depth
    (zeroCoordEquiv p.1.1 (zeroPinnedHR p))
    (zeroLev p.1.1 (zeroPinnedHR p))
    (zeroScannerCoeff (s := s) (f := f) p.1.1 (zeroPinnedHR p) p.2)
    (zeroEnvelope s p.1.1 (zeroPinnedHR p)) B hd hB
    (Scan.parityOfInactive p.1.1 p.2)

lemma zeroDetailNet_pos (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) (p : ZeroPinnedIndex d J) :
    match zeroDetailNet d J B s hd f p with
    | Net.affine _ => True
    | Net.relu _ _ => 0 < Net.ssnpp (zeroDetailNet d J B s hd f p) := by
  have hpos := Scan.liftedPinnedDetailNet_ssnpp_pos
    (B := B) (zeroCoordEquiv p.1.1 (zeroPinnedHR p))
    (zeroLev p.1.1 (zeroPinnedHR p))
    (zeroScannerCoeff (s := s) (f := f) p.1.1 (zeroPinnedHR p) p.2)
    (A := zeroEnvelope s p.1.1 (zeroPinnedHR p))
    (zeroEnvelope_pos (s := s) p.1.1 (zeroPinnedHR p)).ne' hd
    (Scan.parityOfInactive p.1.1 p.2)
  unfold zeroDetailNet
  cases hnet : Scan.liftedPinnedDetailNet
      (zeroCoordEquiv p.1.1 (zeroPinnedHR p))
      (zeroLev p.1.1 (zeroPinnedHR p))
      (zeroScannerCoeff (s := s) (f := f) p.1.1 (zeroPinnedHR p) p.2)
      (zeroEnvelope s p.1.1 (zeroPinnedHR p))
      B hd (Scan.parityOfInactive p.1.1 p.2) with
  | affine L => trivial
  | relu L rest =>
      simpa [hnet] using hpos

lemma zeroDetailNet_ssnpp_le {d J B : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (p : ZeroPinnedIndex d J) (hB : 1 ≤ B) :
    Net.ssnpp (zeroDetailNet d J B s hd f p) ≤
      Scan.zeroLiftedDetailSSNPConst d := by
  exact Scan.liftedPinnedDetailNet_zero_ssnpp_le hf hd hs p.1.1 p.1.2
    (zeroPinnedHR p) p.2 hB

lemma zeroDetailNet_eval_error {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (p : ZeroPinnedIndex d J) (B : ℕ) (hB : 1 ≤ B)
    (x : E d) (hx : x ∈ cube d) :
    |Net.eval (zeroDetailNet d J B s hd f p) x -
        (zeroScale s p.1.1)⁻¹ *
          optOpList (activeList p.1.1) p.1.1
            (boundaryTerm p.1.1 p.2 f) x *
          boundaryProduct p.1.1 p.2 x| ≤
      (2 : ℝ) ^ d * zeroEnvelope s p.1.1 (zeroPinnedHR p) *
        coarseErrFactor d B := by
  have h := Scan.liftedPinnedDetailNet_zero_eval_error hf hd hs p.1.1 p.1.2
    (zeroPinnedHR p) p.2 B hB x hx
  simpa [zeroDetailNet, coarseErrFactor] using h

lemma zeroDetailNet_eval_abs_le {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (p : ZeroPinnedIndex d J) (B : ℕ) (hB : 1 ≤ B)
    (x : E d) (hx : x ∈ cube d) :
    |Net.eval (zeroDetailNet d J B s hd f p) x| ≤
      zeroEnvelope s p.1.1 (zeroPinnedHR p) *
        (1 + (2 : ℝ) ^ d * coarseErrFactor d B) := by
  have herr := zeroDetailNet_eval_error hf hd hs p B hB x hx
  have htgt := zeroDetailTarget_abs_le hf hd hs p.1.1 p.1.2 (zeroPinnedHR p) p.2 x hx
  let eval := Net.eval (zeroDetailNet d J B s hd f p) x
  let target := (zeroScale s p.1.1)⁻¹ *
    optOpList (activeList p.1.1) p.1.1 (boundaryTerm p.1.1 p.2 f) x *
    boundaryProduct p.1.1 p.2 x
  have h1 : |eval| ≤ |eval - target| + |target| := by
    calc
      |eval| = |(eval - target) + target| := by ring_nf
      _ ≤ |eval - target| + |target| := abs_add_le _ _
  have h2 : |eval - target| + |target| ≤
      (2 : ℝ) ^ d * zeroEnvelope s p.1.1 (zeroPinnedHR p) * coarseErrFactor d B +
        zeroEnvelope s p.1.1 (zeroPinnedHR p) := add_le_add herr htgt
  have h3 : (2 : ℝ) ^ d * zeroEnvelope s p.1.1 (zeroPinnedHR p) * coarseErrFactor d B +
        zeroEnvelope s p.1.1 (zeroPinnedHR p) =
      zeroEnvelope s p.1.1 (zeroPinnedHR p) *
        (1 + (2 : ℝ) ^ d * coarseErrFactor d B) := by ring
  exact h1.trans (h2.trans (le_of_eq h3))

lemma zeroDetailNet_weighted_eval_abs_le {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (p : ZeroPinnedIndex d J) (B : ℕ) (hB : 1 ≤ B)
    (x : E d) (hx : x ∈ cube d) :
    |zeroScale s p.1.1 * Net.eval (zeroDetailNet d J B s hd f p) x| ≤
      (2 : ℝ) ^ d * (1 + (2 : ℝ) ^ d * coarseErrFactor d B) := by
  have heval := zeroDetailNet_eval_abs_le hf hd hs p B hB x hx
  have hscale_pos : 0 < zeroScale s p.1.1 := zeroScale_pos _
  have hscale_le : zeroScale s p.1.1 ≤ 1 := zeroScale_le_one hd hs _
  have henv_le : zeroEnvelope s p.1.1 (zeroPinnedHR p) ≤ (2 : ℝ) ^ d :=
    zeroEnvelope_le_two_pow s p.1.1 (zeroPinnedHR p) hd hs
  have hfac_nonneg : 0 ≤ 1 + (2 : ℝ) ^ d * coarseErrFactor d B := by
    have hβ : 0 ≤ coarseErrFactor d B := by
      unfold coarseErrFactor
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 d := by
        exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
      have : 0 ≤ (2 : ℝ) ^ Nat.clog 2 d - 1 := by linarith
      positivity
    positivity
  rw [abs_mul, abs_of_pos hscale_pos]
  calc
    zeroScale s p.1.1 * |Net.eval (zeroDetailNet d J B s hd f p) x|
        ≤ 1 * (zeroEnvelope s p.1.1 (zeroPinnedHR p) *
            (1 + (2 : ℝ) ^ d * coarseErrFactor d B)) :=
          mul_le_mul hscale_le heval (abs_nonneg _) (by norm_num)
    _ ≤ 1 * ((2 : ℝ) ^ d * (1 + (2 : ℝ) ^ d * coarseErrFactor d B)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right henv_le hfac_nonneg) (by norm_num)
    _ = (2 : ℝ) ^ d * (1 + (2 : ℝ) ^ d * coarseErrFactor d B) := by ring

noncomputable def zeroDetailList (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) : List (Net d 1 × ℝ) :=
  ((Finset.univ : Finset (ZeroPinnedIndex d J)).toList).map
    (fun p => (zeroDetailNet d J B s hd f p, zeroScale s p.1.1))

lemma sum_map_zeroDetailList {d J B : ℕ} {s : ℝ} {hd : 2 ≤ d} {f : E d → ℝ}
    {α : Type*} [AddCommMonoid α] (g : Net d 1 × ℝ → α) :
    ((zeroDetailList d J B s hd f).map g).sum =
      ∑ p : ZeroPinnedIndex d J,
        g (zeroDetailNet d J B s hd f p, zeroScale s p.1.1) := by
  classical
  unfold zeroDetailList
  rw [List.map_map]
  change ((Finset.univ : Finset (ZeroPinnedIndex d J)).toList.map
    (fun p : ZeroPinnedIndex d J =>
      g (zeroDetailNet d J B s hd f p, zeroScale s p.1.1))).sum = _
  rw [← List.sum_toFinset (fun p : ZeroPinnedIndex d J =>
    g (zeroDetailNet d J B s hd f p, zeroScale s p.1.1))
    (Finset.nodup_toList _)]
  simp

lemma prod_map_zeroDetailList {d J B : ℕ} {s : ℝ} {hd : 2 ≤ d} {f : E d → ℝ}
    (g : Net d 1 × ℝ → ℝ) :
    ((zeroDetailList d J B s hd f).map g).prod =
      ∏ p : ZeroPinnedIndex d J,
        g (zeroDetailNet d J B s hd f p, zeroScale s p.1.1) := by
  classical
  unfold zeroDetailList
  rw [List.map_map]
  change ((Finset.univ : Finset (ZeroPinnedIndex d J)).toList.map
    (fun p : ZeroPinnedIndex d J =>
      g (zeroDetailNet d J B s hd f p, zeroScale s p.1.1))).prod = _
  rw [← List.prod_toFinset (fun p : ZeroPinnedIndex d J =>
    g (zeroDetailNet d J B s hd f p, zeroScale s p.1.1))
    (Finset.nodup_toList _)]
  simp

noncomputable def zeroSerialTerms (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) : List (Net d 1 × ℝ) :=
  (coarseTermNet d B hd f, (1 : ℝ)) :: zeroDetailList d J B s hd f

lemma sum_map_zeroSerialTerms {d J B : ℕ} {s : ℝ} {hd : 2 ≤ d} {f : E d → ℝ}
    {α : Type*} [AddCommMonoid α] (g : Net d 1 × ℝ → α) :
    ((zeroSerialTerms d J B s hd f).map g).sum =
      g (coarseTermNet d B hd f, (1 : ℝ)) +
        ∑ p : ZeroPinnedIndex d J,
          g (zeroDetailNet d J B s hd f p, zeroScale s p.1.1) := by
  simp [zeroSerialTerms, sum_map_zeroDetailList]

lemma prod_map_zeroSerialTerms {d J B : ℕ} {s : ℝ} {hd : 2 ≤ d} {f : E d → ℝ}
    (g : Net d 1 × ℝ → ℝ) :
    ((zeroSerialTerms d J B s hd f).map g).prod =
      g (coarseTermNet d B hd f, (1 : ℝ)) *
        ∏ p : ZeroPinnedIndex d J,
          g (zeroDetailNet d J B s hd f p, zeroScale s p.1.1) := by
  simp [zeroSerialTerms, prod_map_zeroDetailList]

lemma sum_zeroDetailNet_depth_le (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) (hB : 1 ≤ B) :
    (∑ p : ZeroPinnedIndex d J, (zeroDetailNet d J B s hd f p).depth) ≤
      (2 * d + 6) * (2 ^ J + 1) ^ d +
        (J + 2) ^ d * (Nat.clog 2 d * (B + 2) + 5) := by
  classical
  let full : ZeroPinnedIndex d J → ℕ := fun p =>
    (Scan.fullScan (zeroLev p.1.1 (zeroPinnedHR p))
      (zeroScannerCoeff (s := s) (f := f) p.1.1 (zeroPinnedHR p) p.2)
      (zeroEnvelope s p.1.1 (zeroPinnedHR p))).depth
  have hdepth : (∑ p : ZeroPinnedIndex d J,
        (zeroDetailNet d J B s hd f p).depth) =
      (∑ p : ZeroPinnedIndex d J, full p) +
        Fintype.card (ZeroPinnedIndex d J) *
          (Nat.clog 2 d * (B + 2) + 5) := by
    calc
      (∑ p : ZeroPinnedIndex d J, (zeroDetailNet d J B s hd f p).depth)
          = ∑ p : ZeroPinnedIndex d J,
              (full p + (Nat.clog 2 d * (B + 2) + 5)) := by
            refine Finset.sum_congr rfl ?_
            intro p _
            exact zeroDetailNet_depth_eq d J B s hd f p hB
      _ = (∑ p : ZeroPinnedIndex d J, full p) +
            ∑ _p : ZeroPinnedIndex d J,
              (Nat.clog 2 d * (B + 2) + 5) := Finset.sum_add_distrib
      _ = (∑ p : ZeroPinnedIndex d J, full p) +
            Fintype.card (ZeroPinnedIndex d J) *
              (Nat.clog 2 d * (B + 2) + 5) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp
  have hscan : (∑ p : ZeroPinnedIndex d J, full p) ≤
      (2 * d + 6) * (2 ^ J + 1) ^ d := by
    calc
      (∑ p : ZeroPinnedIndex d J, full p)
          ≤ ∑ p : ZeroPinnedIndex d J,
              (2 * d + 6) *
                (∏ i : Fin ((activeList p.1.1).length - 1 + 1),
                  (2 : ℕ) ^ zeroLev p.1.1 (zeroPinnedHR p) i) := by
            refine Finset.sum_le_sum ?_
            intro p _
            simpa [full, zeroPinnedHR] using
              (Scan.fullScan_depth_zero_le p.1.1 (zeroPinnedHR p)
                (zeroScannerCoeff (s := s) (f := f) p.1.1 (zeroPinnedHR p) p.2)
                (zeroEnvelope s p.1.1 (zeroPinnedHR p)))
      _ = (2 * d + 6) *
            ∑ p : ZeroPinnedIndex d J,
              (∏ i : Fin ((activeList p.1.1).length - 1 + 1),
                (2 : ℕ) ^ zeroLev p.1.1 (zeroPinnedHR p) i) := by
            rw [Finset.mul_sum]
      _ ≤ (2 * d + 6) * (2 ^ J + 1) ^ d := by
            exact Nat.mul_le_mul_left _ (sum_pinned_active_pow_le d J)
  have hcard : Fintype.card (ZeroPinnedIndex d J) *
        (Nat.clog 2 d * (B + 2) + 5) ≤
        (J + 2) ^ d * (Nat.clog 2 d * (B + 2) + 5) :=
    Nat.mul_le_mul_right _ (card_zeroPinnedIndex_le d J)
  rw [hdepth]
  exact add_le_add hscan hcard

lemma sum_zeroDetailNet_depth_succ_le (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) (hB : 1 ≤ B) :
    (∑ p : ZeroPinnedIndex d J, ((zeroDetailNet d J B s hd f p).depth + 1)) ≤
      (2 * d + 6) * (2 ^ J + 1) ^ d +
        (J + 2) ^ d * (Nat.clog 2 d * (B + 2) + 6) := by
  classical
  have hbase := sum_zeroDetailNet_depth_le d J B s hd f hB
  have hsum : (∑ p : ZeroPinnedIndex d J,
        ((zeroDetailNet d J B s hd f p).depth + 1)) =
      (∑ p : ZeroPinnedIndex d J, (zeroDetailNet d J B s hd f p).depth) +
        Fintype.card (ZeroPinnedIndex d J) := by
    calc
      (∑ p : ZeroPinnedIndex d J,
          ((zeroDetailNet d J B s hd f p).depth + 1))
          = (∑ p : ZeroPinnedIndex d J,
              (zeroDetailNet d J B s hd f p).depth) +
              ∑ _p : ZeroPinnedIndex d J, (1 : ℕ) := by
            exact Finset.sum_add_distrib
              (s := Finset.univ)
              (f := fun p => (zeroDetailNet d J B s hd f p).depth)
              (g := fun _ => (1 : ℕ))
      _ = (∑ p : ZeroPinnedIndex d J,
              (zeroDetailNet d J B s hd f p).depth) +
              Fintype.card (ZeroPinnedIndex d J) := by
            simp
  have hcard := card_zeroPinnedIndex_le d J
  rw [hsum]
  calc
    (∑ p : ZeroPinnedIndex d J, (zeroDetailNet d J B s hd f p).depth) +
        Fintype.card (ZeroPinnedIndex d J)
        ≤ ((2 * d + 6) * (2 ^ J + 1) ^ d +
            (J + 2) ^ d * (Nat.clog 2 d * (B + 2) + 5)) + (J + 2) ^ d :=
          add_le_add hbase hcard
    _ = (2 * d + 6) * (2 ^ J + 1) ^ d +
          (J + 2) ^ d * (Nat.clog 2 d * (B + 2) + 6) := by
          conv_rhs =>
            rw [show Nat.clog 2 d * (B + 2) + 6 =
                (Nat.clog 2 d * (B + 2) + 5) + 1 by omega,
              Nat.mul_add, Nat.mul_one]
          omega

def zeroSerialDepthBound (d J B : ℕ) : ℕ :=
  1 + (Nat.clog 2 d * (B + 2) + 3) +
    ((2 * d + 6) * (2 ^ J + 1) ^ d +
      (J + 2) ^ d * (Nat.clog 2 d * (B + 2) + 6))

lemma zeroSerialTerms_depth_succ_sum_le (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) (hB : 1 ≤ B) :
    1 + ((zeroSerialTerms d J B s hd f).map (fun p => p.1.depth + 1)).sum ≤
      zeroSerialDepthBound d J B := by
  classical
  have hsum := sum_map_zeroSerialTerms (d := d) (J := J) (B := B) (s := s)
    (hd := hd) (f := f) (fun p : Net d 1 × ℝ => p.1.depth + 1)
  have hcoarse : (coarseTermNet d B hd f).depth + 1 ≤
      Nat.clog 2 d * (B + 2) + 3 := by
    have h := coarseTermNet_depth_le d B hd f hB
    omega
  have hdetail := sum_zeroDetailNet_depth_succ_le d J B s hd f hB
  rw [hsum]
  simp only [Prod.fst]
  unfold zeroSerialDepthBound
  omega

def zeroSerialWidthBound (d : ℕ) : ℕ :=
  1 + d + Scan.zeroLiftedWidthBound d

lemma zeroSerialTerms_width_le (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) :
    ∀ net a, (net, a) ∈ zeroSerialTerms d J B s hd f →
      1 + d + net.width ≤ zeroSerialWidthBound d := by
  classical
  intro net a hmem
  unfold zeroSerialTerms zeroDetailList at hmem
  simp only [List.mem_cons, List.mem_map] at hmem
  rcases hmem with hcoarse | hdetail
  · simp only [Prod.mk.injEq] at hcoarse
    rcases hcoarse with ⟨rfl, rfl⟩
    have hw := coarseTermNet_width_le d B hd f
    unfold zeroSerialWidthBound
    omega
  · rcases hdetail with ⟨p, _, hp⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    have hw := zeroDetailNet_width_le d J B s hd f p
    unfold zeroSerialWidthBound
    omega

noncomputable def zeroGammaConst (d : ℕ) : ℝ :=
  max 1 (max (coarseSSNPConst d) (Scan.zeroLiftedDetailSSNPConst d))

lemma zeroGammaConst_pos (d : ℕ) : 0 < zeroGammaConst d := by
  unfold zeroGammaConst
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)

lemma zeroSerialTerms_ssnpp_le (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) (hf : InHolder d s 1 f) (hs : (d : ℝ) / 2 + 1 < s)
    (hB : 1 ≤ B) :
    ∀ net a, (net, a) ∈ zeroSerialTerms d J B s hd f →
      Net.ssnpp net ≤ zeroGammaConst d := by
  classical
  have hf1 : ∀ x ∈ cube d, |f x| ≤ 1 := fun x hx => inHolder_abs_le hf hx
  intro net a hmem
  unfold zeroSerialTerms zeroDetailList at hmem
  simp only [List.mem_cons, List.mem_map] at hmem
  rcases hmem with hcoarse | hdetail
  · simp only [Prod.mk.injEq] at hcoarse
    rcases hcoarse with ⟨rfl, rfl⟩
    have hc := coarseTermNet_ssnpp_le d B hd f hB hf1
    unfold zeroGammaConst
    exact hc.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · rcases hdetail with ⟨p, _, hp⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    have hdss := zeroDetailNet_ssnpp_le hf hd hs p hB
    unfold zeroGammaConst
    exact hdss.trans (le_trans (le_max_right _ _) (le_max_right _ _))

lemma zeroSerialTerms_hpos (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) :
    ∀ net a, (net, a) ∈ zeroSerialTerms d J B s hd f →
      match net with
      | Net.affine _ => True
      | Net.relu _ _ => 0 < Net.ssnpp net := by
  classical
  intro net a hmem
  unfold zeroSerialTerms zeroDetailList at hmem
  simp only [List.mem_cons, List.mem_map] at hmem
  rcases hmem with hcoarse | hdetail
  · simp only [Prod.mk.injEq] at hcoarse
    rcases hcoarse with ⟨rfl, rfl⟩
    exact coarseTermNet_pos d B hd f
  · rcases hdetail with ⟨p, _, hp⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact zeroDetailNet_pos d J B s hd f p

lemma zeroSerialTerms_weights_nonneg (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) :
    ∀ net a, (net, a) ∈ zeroSerialTerms d J B s hd f → 0 ≤ a := by
  classical
  intro net a hmem
  unfold zeroSerialTerms zeroDetailList at hmem
  simp only [List.mem_cons, List.mem_map] at hmem
  rcases hmem with hcoarse | hdetail
  · simp only [Prod.mk.injEq] at hcoarse
    rcases hcoarse with ⟨rfl, rfl⟩
    norm_num
  · rcases hdetail with ⟨p, _, hp⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact zeroScale_nonneg s p.1.1

/-! ## Zero-order target decomposition and serial assembly -/

lemma coarseErrFactor_nonneg (d B : ℕ) : 0 ≤ coarseErrFactor d B := by
  unfold coarseErrFactor
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 d := by
    exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
  have hdiff : 0 ≤ (2 : ℝ) ^ Nat.clog 2 d - 1 := by linarith
  positivity

lemma zero_list_abs_sum_le_sum_abs (l : List ℝ) :
    |l.sum| ≤ (l.map (fun z => |z|)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.sum_cons, List.map_cons]
      calc
        |a + rest.sum| ≤ |a| + |rest.sum| := abs_add_le _ _
        _ ≤ |a| + (rest.map (fun z => |z|)).sum := by linarith

noncomputable def zeroSerialEvalFactor (d B : ℕ) : ℝ :=
  1 + (2 : ℝ) ^ d * coarseErrFactor d B

lemma zeroSerialEvalFactor_ge_one (d B : ℕ) : 1 ≤ zeroSerialEvalFactor d B := by
  unfold zeroSerialEvalFactor
  have h : 0 ≤ (2 : ℝ) ^ d * coarseErrFactor d B :=
    mul_nonneg (by positivity) (coarseErrFactor_nonneg d B)
  linarith

noncomputable def zeroSerialPrefixConst (d B : ℕ) (s : ℝ) : ℝ :=
  1 + zeroSerialEvalFactor d B +
    ((2 : ℝ) ^ d * zeroEnvelopeSumConst d s) * zeroSerialEvalFactor d B

lemma zeroSerialPrefixConst_nonneg {d : ℕ} {s : ℝ} (B : ℕ)
    (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s) :
    0 ≤ zeroSerialPrefixConst d B s := by
  unfold zeroSerialPrefixConst
  have hM : 0 ≤ zeroSerialEvalFactor d B := by
    linarith [zeroSerialEvalFactor_ge_one d B]
  have hES := zeroEnvelopeSumConst_nonneg hd hs
  have hE0 : 0 ≤ (2 : ℝ) ^ d * zeroEnvelopeSumConst d s :=
    mul_nonneg (by positivity) hES
  have hprod : 0 ≤ ((2 : ℝ) ^ d * zeroEnvelopeSumConst d s) *
      zeroSerialEvalFactor d B := mul_nonneg hE0 hM
  linarith

lemma zeroInterp_two_pow_eq_pinned {d J : ℕ} (f : E d → ℝ)
    {x : E d} (hx : x ∈ cube d) :
    zeroInterp d (2 ^ J) f x =
      zeroInterp d 1 f x +
        ∑ p : ZeroPinnedIndex d J,
          optOpList (activeList p.1.1) p.1.1
              (boundaryTerm p.1.1 p.2 f) x *
            boundaryProduct p.1.1 p.2 x := by
  classical
  let σ0 : Fin d → Option (Fin J) := fun _ => none
  let G : (Fin d → Option (Fin J)) → ℝ := fun σ =>
    ∑ ε : ({i : Fin d // i ∈ inactiveList σ} → Bool),
      optOpList (activeList σ) σ (boundaryTerm σ ε f) x *
        boundaryProduct σ ε x
  have hG : ∀ σ : Fin d → Option (Fin J),
      optOpList (List.finRange d) σ f x = G σ := fun σ =>
    optOpList_inactive_expand σ f hx
  have hmax := sum_option_by_max_level (d := d) (J := J) G
  have hsub := Fintype.sum_eq_add_sum_subtype_ne G σ0
  have hparts : G σ0 + (∑ j : Fin J, ∑ σ : LambdaAt d J j, G σ.1) =
      G σ0 + ∑ σ : {σ : Fin d → Option (Fin J) // σ ≠ σ0}, G σ.1 := by
    rw [← hmax, hsub]
  have hjunc : (∑ j : Fin J, ∑ σ : LambdaAt d J j, G σ.1) =
      ∑ σ : {σ : Fin d → Option (Fin J) // σ ≠ σ0}, G σ.1 :=
    add_left_cancel hparts
  have hsigma : (∑ p : ZeroPinnedIndex d J,
        optOpList (activeList p.1.1) p.1.1
            (boundaryTerm p.1.1 p.2 f) x *
          boundaryProduct p.1.1 p.2 x) =
      ∑ σ : {σ : Fin d → Option (Fin J) // σ ≠ σ0}, G σ.1 := by
    rw [Fintype.sum_sigma]
  have hsumG : (∑ j : Fin J, ∑ σ : LambdaAt d J j,
        optOpList (List.finRange d) σ.1 f x) =
      ∑ j : Fin J, ∑ σ : LambdaAt d J j, G σ.1 := by
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro σ _
    exact hG σ.1
  rw [zeroInterp_multiscale (d := d) (J := J) f]
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [hsumG, hjunc, ← hsigma]

lemma zeroDetailNet_scaled_eval_abs_le {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (p : ZeroPinnedIndex d J) (B : ℕ) (hB : 1 ≤ B)
    (x : E d) (hx : x ∈ cube d) :
    |zeroScale s p.1.1 * Net.eval (zeroDetailNet d J B s hd f p) x| ≤
      zeroScale s p.1.1 * (zeroEnvelope s p.1.1 (zeroPinnedHR p) *
        zeroSerialEvalFactor d B) := by
  have heval := zeroDetailNet_eval_abs_le hf hd hs p B hB x hx
  have hscale0 : 0 ≤ zeroScale s p.1.1 := zeroScale_nonneg s p.1.1
  rw [abs_mul, abs_of_nonneg hscale0]
  have hM : zeroSerialEvalFactor d B =
      1 + (2 : ℝ) ^ d * coarseErrFactor d B := rfl
  rw [hM]
  exact mul_le_mul_of_nonneg_left heval hscale0

lemma zeroDetailNet_scaled_eval_error {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (p : ZeroPinnedIndex d J) (B : ℕ) (hB : 1 ≤ B)
    (x : E d) (hx : x ∈ cube d) :
    |zeroScale s p.1.1 * Net.eval (zeroDetailNet d J B s hd f p) x -
        optOpList (activeList p.1.1) p.1.1
            (boundaryTerm p.1.1 p.2 f) x *
          boundaryProduct p.1.1 p.2 x| ≤
      zeroScale s p.1.1 *
        ((2 : ℝ) ^ d * zeroEnvelope s p.1.1 (zeroPinnedHR p) *
          coarseErrFactor d B) := by
  let a := zeroScale s p.1.1
  let D := Net.eval (zeroDetailNet d J B s hd f p) x
  let T := optOpList (activeList p.1.1) p.1.1
    (boundaryTerm p.1.1 p.2 f) x * boundaryProduct p.1.1 p.2 x
  have hapos : 0 < a := zeroScale_pos (s := s) p.1.1
  have hrewrite : a * D - T = a * (D - a⁻¹ * T) := by
    field_simp [ne_of_gt hapos]
  have herr : |D - a⁻¹ * T| ≤
      (2 : ℝ) ^ d * zeroEnvelope s p.1.1 (zeroPinnedHR p) *
        coarseErrFactor d B := by
    have h := zeroDetailNet_eval_error hf hd hs p B hB x hx
    rw [mul_assoc] at h
    simpa [D, T, a] using h
  rw [hrewrite, abs_mul, abs_of_pos hapos]
  exact mul_le_mul_of_nonneg_left herr hapos.le

lemma zeroSerialTerms_abs_sum_le {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (B : ℕ) (hB : 1 ≤ B) (x : E d) (hx : x ∈ cube d) :
    ((zeroSerialTerms d J B s hd f).map
        (fun p => |p.2 * Net.eval p.1 x|)).sum ≤
      (1 + (2 : ℝ) ^ d * zeroEnvelopeSumConst d s) *
        zeroSerialEvalFactor d B := by
  classical
  have hsum := sum_map_zeroSerialTerms (d := d) (J := J) (B := B) (s := s)
    (hd := hd) (f := f) (fun p : Net d 1 × ℝ => |p.2 * Net.eval p.1 x|)
  rw [hsum]
  simp only [Prod.fst, Prod.snd, one_mul]
  have hf1 : ∀ y ∈ cube d, |f y| ≤ 1 := fun y hy => inHolder_abs_le hf hy
  have hcoarse : |Net.eval (coarseTermNet d B hd f) x| ≤
      zeroSerialEvalFactor d B := by
    simpa [zeroSerialEvalFactor] using
      coarseTermNet_eval_abs_le d B hd f hB hf1 x hx
  have hdetail : (∑ p : ZeroPinnedIndex d J,
        |zeroScale s p.1.1 *
          Net.eval (zeroDetailNet d J B s hd f p) x|) ≤
      (2 : ℝ) ^ d * zeroEnvelopeSumConst d s * zeroSerialEvalFactor d B := by
    calc
      (∑ p : ZeroPinnedIndex d J,
          |zeroScale s p.1.1 *
            Net.eval (zeroDetailNet d J B s hd f p) x|)
          ≤ ∑ p : ZeroPinnedIndex d J,
              zeroScale s p.1.1 *
                (zeroEnvelope s p.1.1 (zeroPinnedHR p) *
                  zeroSerialEvalFactor d B) := by
            refine Finset.sum_le_sum ?_
            intro p _
            exact zeroDetailNet_scaled_eval_abs_le hf hd hs p B hB x hx
      _ = (∑ p : ZeroPinnedIndex d J,
            zeroScale s p.1.1 *
              zeroEnvelope s p.1.1 (zeroPinnedHR p)) *
            zeroSerialEvalFactor d B := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro p _
            ring
      _ ≤ ((2 : ℝ) ^ d * zeroEnvelopeSumConst d s) *
            zeroSerialEvalFactor d B := by
            exact mul_le_mul_of_nonneg_right
              (sum_pinned_scale_mul_envelope_le (J := J) hd hs)
              (by linarith [zeroSerialEvalFactor_ge_one d B])
  calc
    |Net.eval (coarseTermNet d B hd f) x| +
        (∑ p : ZeroPinnedIndex d J,
          |zeroScale s p.1.1 *
            Net.eval (zeroDetailNet d J B s hd f p) x|)
        ≤ zeroSerialEvalFactor d B +
            (2 : ℝ) ^ d * zeroEnvelopeSumConst d s * zeroSerialEvalFactor d B :=
          add_le_add hcoarse hdetail
    _ = (1 + (2 : ℝ) ^ d * zeroEnvelopeSumConst d s) *
          zeroSerialEvalFactor d B := by ring

lemma zeroSerial_prefix_nonneg {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (B : ℕ) (hB : 1 ≤ B) (x : E d) (hx : x ∈ cube d)
    (pref rest : List (Net d 1 × ℝ))
    (hpref : pref ++ rest = zeroSerialTerms d J B s hd f) :
    0 ≤ zeroSerialPrefixConst d B s +
      (pref.map (fun p => p.2 * Net.eval p.1 x)).sum := by
  classical
  let g : Net d 1 × ℝ → ℝ := fun p => |p.2 * Net.eval p.1 x|
  have htotal := zeroSerialTerms_abs_sum_le (J := J) hf hd hs B hB x hx
  have hprefix_le_total : (pref.map g).sum ≤
      ((zeroSerialTerms d J B s hd f).map g).sum := by
    rw [← hpref, List.map_append, List.sum_append]
    have hrest0 : 0 ≤ (rest.map g).sum := by
      have hnonneg : ∀ l : List (Net d 1 × ℝ), 0 ≤ (l.map g).sum := by
        intro l
        induction l with
        | nil => simp
        | cons p rest ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_nonneg (abs_nonneg _) ih
      exact hnonneg rest
    linarith
  have habs_prefix : |(pref.map (fun p => p.2 * Net.eval p.1 x)).sum| ≤
      (pref.map g).sum :=
    by
      have h := zero_list_abs_sum_le_sum_abs
        (pref.map (fun p : Net d 1 × ℝ => p.2 * Net.eval p.1 x))
      simpa [g, List.map_map, Function.comp_def] using h
  have hbound : (pref.map g).sum ≤
      (1 + (2 : ℝ) ^ d * zeroEnvelopeSumConst d s) *
        zeroSerialEvalFactor d B :=
    hprefix_le_total.trans htotal
  have hsum_ge : -((pref.map g).sum) ≤
      (pref.map (fun p => p.2 * Net.eval p.1 x)).sum := by
    have := (abs_le.mp habs_prefix).1
    linarith
  unfold zeroSerialPrefixConst
  have hM0 : 0 ≤ zeroSerialEvalFactor d B := by
    linarith [zeroSerialEvalFactor_ge_one d B]
  have hE0 : 0 ≤ (2 : ℝ) ^ d * zeroEnvelopeSumConst d s :=
    mul_nonneg (by positivity) (zeroEnvelopeSumConst_nonneg hd hs)
  have hprod0 : 0 ≤ ((2 : ℝ) ^ d * zeroEnvelopeSumConst d s) *
      zeroSerialEvalFactor d B := mul_nonneg hE0 hM0
  nlinarith

noncomputable def zeroSerialNet (d J B : ℕ) (s : ℝ) (hd : 2 ≤ d)
    (f : E d → ℝ) : Net d 1 :=
  SerialShift.net (zeroSerialPrefixConst d B s) (zeroGammaConst d)
    (zeroSerialTerms d J B s hd f)

lemma zeroSerialNet_eval_error {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (B : ℕ) (hB : 1 ≤ B) (x : E d) (hx : x ∈ cube d) :
    |Net.eval (zeroSerialNet d J B s hd f) x - zeroInterp d (2 ^ J) f x| ≤
      (2 : ℝ) ^ d * (1 + (2 : ℝ) ^ d * zeroEnvelopeSumConst d s) *
        coarseErrFactor d B := by
  classical
  let terms := zeroSerialTerms d J B s hd f
  let Γ := zeroGammaConst d
  let S₀ := zeroSerialPrefixConst d B s
  have hx0 : ∀ i, 0 ≤ x.ofLp i := fun i => (hx i).1
  have hΓ : 0 < Γ := zeroGammaConst_pos d
  have hpos : ∀ net a, (net, a) ∈ terms →
      match net with | .affine _ => True | .relu _ _ => 0 < Net.ssnpp net :=
    zeroSerialTerms_hpos d J B s hd f
  have ha : ∀ net a, (net, a) ∈ terms → 0 ≤ a :=
    zeroSerialTerms_weights_nonneg d J B s hd f
  have hpart : ∀ (pref rest : List (Net d 1 × ℝ)), pref ++ rest = terms →
      0 ≤ S₀ + (pref.map (fun p =>
        p.2 * Net.evalVec p.1 (fun i => x.ofLp i) 0)).sum := by
    intro pref rest hp
    have h := zeroSerial_prefix_nonneg (J := J) hf hd hs B hB x hx pref rest hp
    simpa [S₀, Net.eval, terms] using h
  have hserial := SerialShift.net_eval_of_prefix S₀ Γ terms x hx0 hΓ hpos ha hpart
  rw [show zeroSerialNet d J B s hd f = SerialShift.net S₀ Γ terms by rfl,
    hserial]
  change |((zeroSerialTerms d J B s hd f).map
      (fun p : Net d 1 × ℝ => p.2 * Net.eval p.1 x)).sum -
      zeroInterp d (2 ^ J) f x| ≤ _
  rw [sum_map_zeroSerialTerms (d := d) (J := J) (B := B) (s := s)
    (hd := hd) (f := f) (fun p : Net d 1 × ℝ =>
      p.2 * Net.eval p.1 x)]
  simp only [Prod.fst, Prod.snd, one_mul]
  rw [zeroInterp_two_pow_eq_pinned (J := J) f hx]
  let E0 := Net.eval (coarseTermNet d B hd f) x
  let E1 := zeroInterp d 1 f x
  let D : ZeroPinnedIndex d J → ℝ := fun p =>
    Net.eval (zeroDetailNet d J B s hd f p) x
  let T : ZeroPinnedIndex d J → ℝ := fun p =>
    optOpList (activeList p.1.1) p.1.1
      (boundaryTerm p.1.1 p.2 f) x * boundaryProduct p.1.1 p.2 x
  change |(E0 + ∑ p : ZeroPinnedIndex d J,
      zeroScale s p.1.1 * D p) -
      (E1 + ∑ p : ZeroPinnedIndex d J, T p)| ≤ _
  have hsplit : (E0 + ∑ p : ZeroPinnedIndex d J,
        zeroScale s p.1.1 * D p) -
        (E1 + ∑ p : ZeroPinnedIndex d J, T p) =
      (E0 - E1) + ∑ p : ZeroPinnedIndex d J,
        (zeroScale s p.1.1 * D p - T p) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have hf1 : ∀ y ∈ cube d, |f y| ≤ 1 := fun y hy => inHolder_abs_le hf hy
  have hcoarse : |E0 - E1| ≤
      (2 : ℝ) ^ d * coarseErrFactor d B := by
    simpa [E0, E1] using coarseTermNet_eval_error d B hd f hB hf1 x hx
  have hsum_abs : |∑ p : ZeroPinnedIndex d J,
        (zeroScale s p.1.1 * D p - T p)| ≤
      ∑ p : ZeroPinnedIndex d J,
        |zeroScale s p.1.1 * D p - T p| :=
    Finset.abs_sum_le_sum_abs _ _
  have hdetail : (∑ p : ZeroPinnedIndex d J,
        |zeroScale s p.1.1 * D p - T p|) ≤
      (2 : ℝ) ^ d * coarseErrFactor d B *
        ((2 : ℝ) ^ d * zeroEnvelopeSumConst d s) := by
    calc
      (∑ p : ZeroPinnedIndex d J,
          |zeroScale s p.1.1 * D p - T p|)
          ≤ ∑ p : ZeroPinnedIndex d J,
              zeroScale s p.1.1 *
                ((2 : ℝ) ^ d * zeroEnvelope s p.1.1 (zeroPinnedHR p) *
                  coarseErrFactor d B) := by
            refine Finset.sum_le_sum ?_
            intro p _
            simpa [D, T] using
              zeroDetailNet_scaled_eval_error hf hd hs p B hB x hx
      _ = ((∑ p : ZeroPinnedIndex d J,
              zeroScale s p.1.1 * zeroEnvelope s p.1.1 (zeroPinnedHR p)) *
              ((2 : ℝ) ^ d * coarseErrFactor d B)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro p _
            ring
      _ ≤ ((2 : ℝ) ^ d * zeroEnvelopeSumConst d s) *
            ((2 : ℝ) ^ d * coarseErrFactor d B) := by
            apply mul_le_mul_of_nonneg_right
              (sum_pinned_scale_mul_envelope_le (J := J) hd hs)
            exact mul_nonneg (by positivity) (coarseErrFactor_nonneg d B)
      _ = (2 : ℝ) ^ d * coarseErrFactor d B *
            ((2 : ℝ) ^ d * zeroEnvelopeSumConst d s) := by ring
  have hβ0 : 0 ≤ coarseErrFactor d B := coarseErrFactor_nonneg d B
  calc
    |(E0 - E1) + ∑ p : ZeroPinnedIndex d J,
        (zeroScale s p.1.1 * D p - T p)|
        ≤ |E0 - E1| + |∑ p : ZeroPinnedIndex d J,
            (zeroScale s p.1.1 * D p - T p)| := abs_add_le _ _
    _ ≤ (2 : ℝ) ^ d * coarseErrFactor d B +
          (2 : ℝ) ^ d * coarseErrFactor d B *
            ((2 : ℝ) ^ d * zeroEnvelopeSumConst d s) :=
          add_le_add hcoarse (hsum_abs.trans hdetail)
    _ = (2 : ℝ) ^ d *
          (1 + (2 : ℝ) ^ d * zeroEnvelopeSumConst d s) *
          coarseErrFactor d B := by ring

noncomputable def zeroSSNPBound (d : ℕ) (s : ℝ) : ℝ :=
  Real.exp (zeroGammaConst d * (1 + zeroScaleSumConst d s))

lemma zeroSSNPBound_ge_one {d : ℕ} {s : ℝ} (hd : 2 ≤ d)
    (hs : (d : ℝ) / 2 + 1 < s) : 1 ≤ zeroSSNPBound d s := by
  unfold zeroSSNPBound
  calc
    (1 : ℝ) = Real.exp 0 := by rw [Real.exp_zero]
    _ ≤ Real.exp (zeroGammaConst d * (1 + zeroScaleSumConst d s)) := by
          apply Real.exp_le_exp.mpr
          have hΓ : 0 ≤ zeroGammaConst d := (zeroGammaConst_pos d).le
          have hS : 0 ≤ 1 + zeroScaleSumConst d s := by
            linarith [zeroScaleSumConst_nonneg hd hs]
          exact mul_nonneg hΓ hS

lemma zeroSerialNet_ssnpp_le {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (B : ℕ) (hB : 1 ≤ B) :
    Net.ssnpp (zeroSerialNet d J B s hd f) ≤ zeroSSNPBound d s := by
  classical
  let terms := zeroSerialTerms d J B s hd f
  let Γ := zeroGammaConst d
  change Net.ssnpp
    (SerialShift.net (zeroSerialPrefixConst d B s) Γ terms) ≤ zeroSSNPBound d s
  have hf1 : ∀ x ∈ cube d, |f x| ≤ 1 := fun x hx => inHolder_abs_le hf hx
  have hΓ : 0 < Γ := zeroGammaConst_pos d
  have hpos : ∀ net a, (net, a) ∈ terms →
      match net with | .affine _ => True | .relu _ _ => 0 < Net.ssnpp net :=
    zeroSerialTerms_hpos d J B s hd f
  have hss := zeroSerialTerms_ssnpp_le d J B s hd f hf hs hB
  have ha : ∀ net a, (net, a) ∈ terms →
      0 ≤ a ∧ Net.ssnpp net ≤ Γ := by
    intro net a hmem
    exact ⟨zeroSerialTerms_weights_nonneg d J B s hd f net a hmem,
      hss net a hmem⟩
  have hprod := SerialShift.net_ssnpp_le (d := d)
    (zeroSerialPrefixConst d B s) Γ terms hΓ hpos ha
  rw [prod_map_zeroSerialTerms (d := d) (J := J) (B := B) (s := s)
    (hd := hd) (f := f) (fun p : Net d 1 × ℝ => 1 + p.2 * Γ)] at hprod
  simp only [Prod.fst, Prod.snd, one_mul] at hprod
  have hcoarse : 1 + Γ ≤ Real.exp Γ := by
    simpa [add_comm] using Real.add_one_le_exp Γ
  have hdet_each : ∀ p : ZeroPinnedIndex d J,
      0 ≤ 1 + zeroScale s p.1.1 * Γ ∧
        1 + zeroScale s p.1.1 * Γ ≤ Real.exp (zeroScale s p.1.1 * Γ) := by
    intro p
    have harg0 : 0 ≤ zeroScale s p.1.1 * Γ :=
      mul_nonneg (zeroScale_nonneg s p.1.1) hΓ.le
    refine ⟨by linarith, ?_⟩
    simpa [add_comm] using Real.add_one_le_exp (zeroScale s p.1.1 * Γ)
  have hdet : (∏ p : ZeroPinnedIndex d J,
        (1 + zeroScale s p.1.1 * Γ)) ≤
      Real.exp (Γ * zeroScaleSumConst d s) := by
    calc
      (∏ p : ZeroPinnedIndex d J, (1 + zeroScale s p.1.1 * Γ))
          ≤ ∏ p : ZeroPinnedIndex d J,
              Real.exp (zeroScale s p.1.1 * Γ) := by
            refine Finset.prod_le_prod ?_ ?_
            · intro p _
              exact (hdet_each p).1
            · intro p _
              exact (hdet_each p).2
      _ = Real.exp (∑ p : ZeroPinnedIndex d J,
            zeroScale s p.1.1 * Γ) := by rw [Real.exp_sum]
      _ = Real.exp (Γ * ∑ p : ZeroPinnedIndex d J,
            zeroScale s p.1.1) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro p _
            ring
      _ ≤ Real.exp (Γ * zeroScaleSumConst d s) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_left
              (sum_pinned_zeroScale_le (J := J) hd hs) hΓ.le
  have hprod_le : (1 + Γ) *
        (∏ p : ZeroPinnedIndex d J, (1 + zeroScale s p.1.1 * Γ)) ≤
      zeroSSNPBound d s := by
    calc
      (1 + Γ) *
          (∏ p : ZeroPinnedIndex d J, (1 + zeroScale s p.1.1 * Γ))
          ≤ Real.exp Γ * Real.exp (Γ * zeroScaleSumConst d s) :=
            mul_le_mul hcoarse hdet
              (Finset.prod_nonneg (fun p _ => (hdet_each p).1))
              (Real.exp_pos Γ).le
      _ = Real.exp (Γ * (1 + zeroScaleSumConst d s)) := by
            rw [← Real.exp_add]
            congr 1
            ring
      _ = zeroSSNPBound d s := rfl
  exact hprod.trans hprod_le

theorem exists_zeroSerialNet {d J : ℕ} {s : ℝ} {f : E d → ℝ}
    (hf : InHolder d s 1 f) (hd : 2 ≤ d) (hs : (d : ℝ) / 2 + 1 < s)
    (B : ℕ) (hB : 1 ≤ B) :
    ∃ net : Net d 1,
      net.depth ≤ zeroSerialDepthBound d J B ∧
      net.width ≤ zeroSerialWidthBound d ∧
      Net.ssnpp net ≤ zeroSSNPBound d s ∧
      ∀ x ∈ cube d,
        |Net.eval net x - zeroInterp d (2 ^ J) f x| ≤
          (2 : ℝ) ^ d *
            (1 + (2 : ℝ) ^ d * zeroEnvelopeSumConst d s) *
            coarseErrFactor d B := by
  classical
  let net := zeroSerialNet d J B s hd f
  refine ⟨net, ?_, ?_, ?_, ?_⟩
  · have hdepth := SerialShift.net_depth_le d (zeroSerialPrefixConst d B s)
      (zeroGammaConst d) (zeroSerialTerms d J B s hd f)
    have hsum := zeroSerialTerms_depth_succ_sum_le d J B s hd f hB
    exact hdepth.trans hsum
  · exact SerialShift.net_width_le d (zeroSerialPrefixConst d B s)
      (zeroGammaConst d) (zeroSerialTerms d J B s hd f)
      (zeroSerialWidthBound d) (by unfold zeroSerialWidthBound; omega)
      (zeroSerialTerms_width_le d J B s hd f)
  · exact zeroSerialNet_ssnpp_le hf hd hs B hB
  · intro x hx
    exact zeroSerialNet_eval_error hf hd hs B hB x hx

end LipschitzNN
