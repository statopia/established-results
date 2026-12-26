import IntermediateAnalytic

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Active grid cells and parity interpolation -/

lemma tent_sub_one_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tent (t - 1) = t := by
  unfold tent
  have hle : t - 1 ≤ 0 := by linarith
  rw [abs_of_nonpos hle]
  have h : 1 - -(t - 1) = t := by ring
  rw [h]
  exact max_eq_left ht0

lemma interpNodeHat_eq_cell {K : ℕ} {k : Fin K} {t x : ℝ}
    (hxK : (K : ℝ) * x = (k : ℝ) + t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    interpNodeHat K m x =
      if m = k.val then tent t
      else if m = k.val + 1 then tent (t - 1) else 0 := by
  by_cases hmk : m = k.val
  · subst m
    simp [interpNodeHat, hxK]
  · by_cases hmk1 : m = k.val + 1
    · subst m
      have harg : (K : ℝ) * x - ((k.val + 1 : ℕ) : ℝ) = t - 1 := by
        rw [hxK]
        push_cast
        ring
      rw [interpNodeHat, harg]
      simp [hmk]
    · have hne : (K : ℝ) * x - (m : ℝ) ≠ 0 := by
        intro hzero
        have hreal : (m : ℝ) = (k.val : ℝ) + t := by linarith
        have hge_nat : k.val ≤ m := by
          have hge_real : (k.val : ℝ) ≤ (m : ℝ) := by linarith
          exact_mod_cast hge_real
        have hle_nat : m ≤ k.val + 1 := by
          have hle_real : (m : ℝ) ≤ (k.val : ℝ) + 1 := by linarith
          exact_mod_cast hle_real
        omega
      have hge1 : (1 : ℝ) ≤ |(K : ℝ) * x - (m : ℝ)| := by
        have hsplit : m ≤ k.val ∨ k.val + 1 < m := by
          rcases lt_or_ge m (k.val + 1) with hlt | hge
          · omega
          · rcases eq_or_lt_of_le hge with heq | hgt
            · exact False.elim (hmk1 heq.symm)
            · exact Or.inr hgt
        rcases hsplit with hle | hlt
        · have hle' : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
          have harg : (K : ℝ) * x - (m : ℝ) = (k : ℝ) - (m : ℝ) + t := by
            rw [hxK]; ring
          have hnonneg : 0 ≤ (k : ℝ) - (m : ℝ) + t := by linarith
          have hdiff1 : (1 : ℝ) ≤ (k : ℝ) - (m : ℝ) := by
            have hnat : m + 1 ≤ k.val := by omega
            have hnat' : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
            linarith
          have hge : 1 ≤ (k : ℝ) - (m : ℝ) + t := by linarith
          rw [harg, abs_of_nonneg hnonneg]
          exact hge
        · have hle' : (k.val : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : k.val + 2 ≤ m)
          have hle1 : (K : ℝ) * x ≤ (k : ℝ) + 1 := by rw [hxK]; linarith
          have hnonpos : (K : ℝ) * x - (m : ℝ) ≤ -1 := by linarith
          have hargabs : |(K : ℝ) * x - (m : ℝ)| = (m : ℝ) - (K : ℝ) * x := by
            rw [abs_of_nonpos (by linarith)]
            ring
          rw [hargabs]
          linarith
      have hnotpos : tent ((K : ℝ) * x - (m : ℝ)) = 0 := by
        unfold tent
        rw [max_eq_right]
        linarith [abs_nonneg ((K : ℝ) * x - (m : ℝ))]
      simp [interpNodeHat, hmk, hmk1, hnotpos]

lemma interpHat_eq_cell {K : ℕ} (hK : 0 < K) {k : Fin K} {t x : ℝ}
    (hxK : (K : ℝ) * x = (k : ℝ) + t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (γ : Bool) :
    interpHat K γ x =
      if decide (k.val % 2 = 1) = γ then 1 - t else t := by
  classical
  unfold interpHat
  rw [Finset.sum_congr rfl (fun m _ => by
    rw [interpNodeHat_eq_cell (K := K) (k := k) (t := t) (x := x) hxK ht0 ht1 m])]
  have hk_mem : k.val ∈ Finset.range (K + 1) := by
    simp [Nat.lt_succ_of_lt k.isLt]
  have hk1_mem : k.val + 1 ∈ Finset.range (K + 1) := by
    simp [Nat.succ_le_of_lt k.isLt]
  have hsucc : decide ((k.val + 1) % 2 = 1) = !(decide (k.val % 2 = 1)) := by
    by_cases h : k.val % 2 = 1
    · have h0 : (k.val + 1) % 2 = 0 := by omega
      simp [h, h0]
    · have hlt : k.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have h0 : k.val % 2 = 0 := by omega
      have h1 : (k.val + 1) % 2 = 1 := by omega
      simp [h, h0, h1]
  by_cases hp : decide (k.val % 2 = 1) = γ
  · have hp1 : decide ((k.val + 1) % 2 = 1) ≠ γ := by
      rw [hsucc, hp]
      cases γ <;> simp
    rw [if_pos hp]
    calc
      (∑ m ∈ Finset.range (K + 1),
          if decide (m % 2 = 1) = γ then
            (if m = k.val then tent t else if m = k.val + 1 then tent (t - 1) else 0)
          else 0)
          = (if decide (k.val % 2 = 1) = γ then
              (if k.val = k.val then tent t else if k.val = k.val + 1 then
                tent (t - 1) else 0) else 0) := by
            apply Finset.sum_eq_single k.val
            · intro m _ hmk
              by_cases hm1 : m = k.val + 1
              · subst m
                simp [hp1]
              · simp [hmk, hm1]
            · intro hnot
              exact False.elim (hnot hk_mem)
      _ = 1 - t := by
        rw [if_pos hp]
        rw [if_pos rfl]
        exact tent_eq_one_sub ht0 ht1
  · have hp1 : decide ((k.val + 1) % 2 = 1) = γ := by
      rw [hsucc]
      cases hd : decide (k.val % 2 = 1) <;> cases γ <;> simp_all
    rw [if_neg hp]
    calc
      (∑ m ∈ Finset.range (K + 1),
          if decide (m % 2 = 1) = γ then
            (if m = k.val then tent t else if m = k.val + 1 then tent (t - 1) else 0)
          else 0)
          = (if decide ((k.val + 1) % 2 = 1) = γ then
              (if k.val + 1 = k.val then tent t else if k.val + 1 = k.val + 1 then
                tent (t - 1) else 0) else 0) := by
            apply Finset.sum_eq_single (k.val + 1)
            · intro m _ hm1
              by_cases hmk : m = k.val
              · subst m
                simp [hp]
              · simp [hmk, hm1]
            · intro hnot
              exact False.elim (hnot hk1_mem)
      _ = t := by
        rw [if_pos hp1]
        simp [tent_sub_one_eq ht0 ht1]

lemma tent_two_t_mul_min (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tent (2 * t - 1) = 2 * min t (1 - t) := by
  by_cases hhalf : t ≤ 1 / 2
  · have hmin : min t (1 - t) = t := min_eq_left (by linarith)
    have harg : 2 * t - 1 ≤ 0 := by linarith
    rw [hmin]
    unfold tent
    rw [abs_of_nonpos harg]
    have h : 1 - -(2 * t - 1) = 2 * t := by ring
    rw [h]
    exact max_eq_left (by linarith)
  · have hhalf' : 1 / 2 ≤ t := le_of_not_ge hhalf
    have hmin : min t (1 - t) = 1 - t := min_eq_right (by linarith)
    have harg : 0 ≤ 2 * t - 1 := by linarith
    rw [hmin]
    unfold tent
    rw [abs_of_nonneg harg]
    have h : 1 - (2 * t - 1) = 2 * (1 - t) := by ring
    rw [h]
    exact max_eq_left (by linarith)

lemma activeCellFactor_eq {K : ℕ} (hK : 0 < K) (k : Fin K) {t x : ℝ}
    (hxK : (K : ℝ) * x = (k : ℝ) + t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    activeCellFactor K k x = (K : ℝ)⁻¹ * min t (1 - t) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hh : (0 : ℝ) < (K : ℝ)⁻¹ := inv_pos.mpr hKpos
  unfold activeCellFactor
  rw [tentV_eq_half_mul_tent hh]
  have harg : 2 * x / (K : ℝ)⁻¹ - (2 * (k : ℝ) + 1) = 2 * t - 1 := by
    have hx : x = ((k : ℝ) + t) / (K : ℝ) := by
      apply (eq_div_iff hKpos.ne').mpr
      linarith
    rw [hx]
    field_simp [hKpos.ne']
    ring
  rw [harg, tent_two_t_mul_min t ht0 ht1]
  ring

lemma activeCellFactor_eq_zero_of_ne {K : ℕ} (hK : 0 < K)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {a c : Fin K}
    (hac : a ≠ c)
    (hcx : ((c : ℕ) : ℝ) / (K : ℝ) ≤ x ∧
      x ≤ (((c : ℕ) : ℝ) + 1) / (K : ℝ)) :
    activeCellFactor K a x = 0 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hh : 0 ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr hKpos.le
  have hne : (a : ℕ) ≠ c := fun h => hac (Fin.ext h)
  have hlt_or : a.val < c.val ∨ c.val < a.val := by omega
  rcases hlt_or with hlt | hgt
  · have hsucc : (a : ℕ) + 1 ≤ c := Nat.succ_le_of_lt hlt
    have hle : (((a : ℕ) : ℝ) + 1) / (K : ℝ) ≤ x := by
      have hcast : (((a : ℕ) : ℝ) + 1) ≤ (c : ℝ) := by exact_mod_cast hsucc
      have hdiv : (((a : ℕ) : ℝ) + 1) / (K : ℝ) ≤ ((c : ℕ) : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_right hcast hKpos.le
      exact hdiv.trans hcx.1
    have hge : (((a : ℕ) : ℝ) + 1) * (K : ℝ)⁻¹ ≤ x := by
      calc
        (((a : ℕ) : ℝ) + 1) * (K : ℝ)⁻¹ =
            ((((a : ℕ) : ℝ) + 1) / (K : ℝ)) := by
              rw [div_eq_mul_inv]
        _ ≤ x := hle
    exact Scan.tentV_eq_zero_of_ge hh a.val hge
  · have hle : x ≤ ((a : ℕ) : ℝ) / (K : ℝ) := by
      have hcast : (((c : ℕ) : ℝ) + 1) ≤ (a : ℕ) := by exact_mod_cast (by omega : c.val + 1 ≤ a.val)
      have hdiv : (((c : ℕ) : ℝ) + 1) / (K : ℝ) ≤ ((a : ℕ) : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_right hcast hKpos.le
      exact hcx.2.trans hdiv
    have hle' : x ≤ (a : ℕ) * (K : ℝ)⁻¹ := by
      calc
        x ≤ ((a : ℕ) : ℝ) / (K : ℝ) := hle
        _ = (a : ℕ) * (K : ℝ)⁻¹ := by rw [div_eq_mul_inv]
    exact Scan.tentV_eq_zero_of_le hh a.val hle'

/-! ## Endpoint pairing in one active coordinate -/

noncomputable def localBracket (a η : ℕ) (t : ℝ) : ℝ :=
  (t ^ (a - 1) + (-1 : ℝ) ^ (a + η) * (1 - t) ^ (a - 1)) / 2

lemma neg_one_pow_mul_two_mul (r m : ℕ) :
    (-1 : ℝ) ^ (r * (2 * m)) = 1 := by
  have h : r * (2 * m) = 2 * (r * m) := by ring
  rw [h, pow_mul]
  norm_num

lemma neg_one_pow_mul_two_mul_add (r m : ℕ) :
    (-1 : ℝ) ^ (r * (2 * m + 1)) = (-1 : ℝ) ^ r := by
  have h : r * (2 * m + 1) = 2 * (r * m) + r := by ring
  rw [h, pow_add, pow_mul]
  norm_num

lemma interpHat_cell_even {K : ℕ} (hK : 0 < K) {k : Fin K} {t x : ℝ}
    (hxK : (K : ℝ) * x = (k : ℝ) + t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hk : k.val % 2 = 0) :
    interpHat K false x = 1 - t ∧ interpHat K true x = t := by
  constructor
  · rw [interpHat_eq_cell hK hxK ht0 ht1 false]
    simp [hk]
  · rw [interpHat_eq_cell hK hxK ht0 ht1 true]
    simp [hk]

lemma interpHat_cell_odd {K : ℕ} (hK : 0 < K) {k : Fin K} {t x : ℝ}
    (hxK : (K : ℝ) * x = (k : ℝ) + t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hk : k.val % 2 = 1) :
    interpHat K false x = t ∧ interpHat K true x = 1 - t := by
  constructor
  · rw [interpHat_eq_cell hK hxK ht0 ht1 false]
    simp [hk]
  · rw [interpHat_eq_cell hK hxK ht0 ht1 true]
    simp [hk]

lemma sign_mul_interpBracket_cell {K : ℕ} (hK : 0 < K) {k : Fin K} {t x : ℝ}
    (hxK : (K : ℝ) * x = (k : ℝ) + t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (a : ℕ) (η : Bool) :
    (-1 : ℝ) ^ ((a + (if η then 1 else 0)) * k.val) *
        interpBracket a (if η then 1 else 0)
          (interpHat K false x) (interpHat K true x) =
      localBracket a (if η then 1 else 0) t := by
  have hlt : k.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases hk0 : k.val % 2 = 0
  · have hk_even : k.val = 2 * (k.val / 2) := by omega
    have hsign : (-1 : ℝ) ^ ((a + (if η then 1 else 0)) * k.val) = 1 := by
      rw [hk_even]
      exact neg_one_pow_mul_two_mul (a + (if η then 1 else 0)) (k.val / 2)
    obtain ⟨h0, h1⟩ := interpHat_cell_even hK hxK ht0 ht1 hk0
    rw [hsign, one_mul, h0, h1]
    unfold interpBracket localBracket
    ring
  · have hk1 : k.val % 2 = 1 := by omega
    have hk_odd : k.val = 2 * (k.val / 2) + 1 := by omega
    have hsign : (-1 : ℝ) ^ ((a + (if η then 1 else 0)) * k.val) =
        (-1 : ℝ) ^ (a + (if η then 1 else 0)) := by
      rw [hk_odd]
      exact neg_one_pow_mul_two_mul_add (a + (if η then 1 else 0)) (k.val / 2)
    obtain ⟨h0, h1⟩ := interpHat_cell_odd hK hxK ht0 ht1 hk1
    rw [hsign, h0, h1]
    unfold interpBracket localBracket
    let s : ℝ := (-1) ^ (a + (if η then 1 else 0))
    have hs2 : s * s = 1 := by
      dsimp [s]
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    change s * (((1 - t) ^ (a - 1) + s * t ^ (a - 1)) / 2) =
      (t ^ (a - 1) + s * (1 - t) ^ (a - 1)) / 2
    calc
      s * (((1 - t) ^ (a - 1) + s * t ^ (a - 1)) / 2)
          = (s * (1 - t) ^ (a - 1) + (s * s) * t ^ (a - 1)) / 2 := by ring
      _ = (s * (1 - t) ^ (a - 1) + t ^ (a - 1)) / 2 := by
            rw [hs2]
            ring
      _ = (t ^ (a - 1) + s * (1 - t) ^ (a - 1)) / 2 := by ring

lemma localBracket_zero_add_one (a : ℕ) (t : ℝ) :
    localBracket a 0 t + localBracket a 1 t = t ^ (a - 1) := by
  unfold localBracket
  have hsign : (-1 : ℝ) ^ (a + 1) = -((-1 : ℝ) ^ a) := by
    rw [pow_succ]
    ring
  simp only [Nat.add_zero]
  rw [hsign]
  ring

lemma localBracket_zero_sub_one (a : ℕ) (t : ℝ) :
    localBracket a 0 t - localBracket a 1 t =
      (-1 : ℝ) ^ a * (1 - t) ^ (a - 1) := by
  unfold localBracket
  have hsign : (-1 : ℝ) ^ (a + 1) = -((-1 : ℝ) ^ a) := by
    rw [pow_succ]
    ring
  simp only [Nat.add_zero]
  rw [hsign]
  ring

lemma sum_bool_sign_localBracket (a : ℕ) (t : ℝ) (ν : Bool) :
    (∑ η : Bool,
        (-1 : ℝ) ^ ((if η then 1 else 0) * (if ν then 1 else 0)) *
          localBracket a (if η then 1 else 0) t) =
      if ν then localBracket a 0 t - localBracket a 1 t
      else localBracket a 0 t + localBracket a 1 t := by
  cases ν <;> simp [Fintype.sum_bool, sub_eq_add_neg] <;> ring

lemma active_coord_reduction {K : ℕ} (hK : 0 < K) (k : Fin K) {t x : ℝ}
    (hxK : (K : ℝ) * x = (k : ℝ) + t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (a : ℕ) (ha : 1 ≤ a) (ν : Bool) :
    activeCellFactor K k x *
        ∑ η : Bool,
          (-1 : ℝ) ^ ((a + (if η then 1 else 0)) * k.val) *
            (-1 : ℝ) ^ ((if η then 1 else 0) * (if ν then 1 else 0)) *
            (interpR K x * interpBracket a (if η then 1 else 0)
              (interpHat K false x) (interpHat K true x)) =
      (K : ℝ)⁻¹ * endpointRho ν t * (t - (if ν then 1 else 0)) ^ a := by
  have hV := activeCellFactor_eq hK k hxK ht0 ht1
  have hR : interpR K x = max t (1 - t) := by
    unfold interpR
    have hlt : k.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases hk0 : k.val % 2 = 0
    · obtain ⟨h0, h1⟩ := interpHat_cell_even hK hxK ht0 ht1 hk0
      rw [h0, h1, max_comm]
    · have hk1 : k.val % 2 = 1 := by omega
      obtain ⟨h0, h1⟩ := interpHat_cell_odd hK hxK ht0 ht1 hk1
      rw [h0, h1]
  have hVR : activeCellFactor K k x * interpR K x =
      (K : ℝ)⁻¹ * (t * (1 - t)) := by
    rw [hV, hR]
    calc
      (K : ℝ)⁻¹ * min t (1 - t) * max t (1 - t)
          = (K : ℝ)⁻¹ * (min t (1 - t) * max t (1 - t)) := by ring
      _ = (K : ℝ)⁻¹ * (t * (1 - t)) := by
            rw [min_mul_max]
  have hsb : ∀ η : Bool,
      (-1 : ℝ) ^ ((a + (if η then 1 else 0)) * k.val) *
        interpBracket a (if η then 1 else 0)
          (interpHat K false x) (interpHat K true x) =
      localBracket a (if η then 1 else 0) t := fun η =>
    sign_mul_interpBracket_cell hK hxK ht0 ht1 a η
  have hsum1 :
      (∑ η : Bool,
          (-1 : ℝ) ^ ((a + (if η then 1 else 0)) * k.val) *
            (-1 : ℝ) ^ ((if η then 1 else 0) * (if ν then 1 else 0)) *
            (interpR K x * interpBracket a (if η then 1 else 0)
              (interpHat K false x) (interpHat K true x))) =
        interpR K x *
          ∑ η : Bool,
            (-1 : ℝ) ^ ((if η then 1 else 0) * (if ν then 1 else 0)) *
              localBracket a (if η then 1 else 0) t := by
    calc
      (∑ η : Bool,
          (-1 : ℝ) ^ ((a + (if η then 1 else 0)) * k.val) *
            (-1 : ℝ) ^ ((if η then 1 else 0) * (if ν then 1 else 0)) *
            (interpR K x * interpBracket a (if η then 1 else 0)
              (interpHat K false x) (interpHat K true x)))
          = ∑ η : Bool,
              interpR K x *
                ((-1 : ℝ) ^ ((if η then 1 else 0) * (if ν then 1 else 0)) *
                  ((-1 : ℝ) ^ ((a + (if η then 1 else 0)) * k.val) *
                    interpBracket a (if η then 1 else 0)
                      (interpHat K false x) (interpHat K true x))) := by
            refine Finset.sum_congr rfl ?_
            intro η _
            calc
              (-1 : ℝ) ^ ((a + (if η then 1 else 0)) * k.val) *
                    (-1 : ℝ) ^ ((if η then 1 else 0) * (if ν then 1 else 0)) *
                  (interpR K x * interpBracket a (if η then 1 else 0)
                    (interpHat K false x) (interpHat K true x))
                  = interpR K x *
                      ((-1 : ℝ) ^ ((if η then 1 else 0) * (if ν then 1 else 0)) *
                        ((-1 : ℝ) ^ ((a + (if η then 1 else 0)) * k.val) *
                          interpBracket a (if η then 1 else 0)
                            (interpHat K false x) (interpHat K true x))) := by ring
              _ = _ := by rw [hsb η]
      _ = interpR K x *
          ∑ η : Bool,
            (-1 : ℝ) ^ ((if η then 1 else 0) * (if ν then 1 else 0)) *
              localBracket a (if η then 1 else 0) t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro η _
            rw [hsb η]
  rw [hsum1, ← mul_assoc, hVR, sum_bool_sign_localBracket]
  cases ν
  · simp only [Bool.false_eq_true, if_false, endpointRho, sub_zero]
    have hsum : localBracket a 0 t + localBracket a 1 t = t ^ (a - 1) :=
      localBracket_zero_add_one a t
    have hpow : t ^ (a - 1) * t = t ^ a := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hsum]
    calc
      (K : ℝ)⁻¹ * (t * (1 - t)) * t ^ (a - 1)
          = (K : ℝ)⁻¹ * (1 - t) * (t ^ (a - 1) * t) := by ring
      _ = (K : ℝ)⁻¹ * (1 - t) * t ^ a := by rw [hpow]
  · simp only [if_true, endpointRho]
    have hsub : localBracket a 0 t - localBracket a 1 t =
        (-1 : ℝ) ^ a * (1 - t) ^ (a - 1) := localBracket_zero_sub_one a t
    have hpow1 : (1 - t) ^ (a - 1) * (1 - t) = (1 - t) ^ a := by
      rw [← pow_succ]
      congr 1
      omega
    have hpowneg : (t - 1) ^ a = (-1 : ℝ) ^ a * (1 - t) ^ a := by
      rw [show t - 1 = (-1 : ℝ) * (1 - t) by ring, mul_pow]
    rw [hsub]
    calc
      (K : ℝ)⁻¹ * (t * (1 - t)) * ((-1 : ℝ) ^ a * (1 - t) ^ (a - 1))
          = (K : ℝ)⁻¹ * t * (t - 1) ^ a := by
            rw [hpowneg, ← hpow1]
            ring

end LipschitzNN
