import RefinementBands
import Serial

open scoped BigOperators

namespace LipschitzApproximation

private abbrev EndpointShape (d : ℕ) :=
  Σ r : Fin (d+1), Σ n : Fin (d+1), (Fin r.val ⊕ Fin n.val ≃ Fin d) × (Fin n.val → Fin 2)

private theorem endpointDetail_dimensions {d r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) :
    r ≤ d ∧ n ≤ d := by
  constructor
  · simpa using Fintype.card_le_of_injective (fun i => e (Sum.inl i))
      (e.injective.comp Sum.inl_injective)
  · simpa using Fintype.card_le_of_injective (fun i => e (Sum.inr i))
      (e.injective.comp Sum.inr_injective)

private theorem uniformEndpointDetails (d : ℕ) :
    ∃ (C W : ℕ) (G : ℝ), 0 ≤ G ∧
      ∀ {r n : ℕ} (e : Fin r ⊕ Fin n ≃ Fin d) (ν : Fin n → Fin 2)
        (K : Fin r → ℕ), (∀ i, 0 < K i) →
        ∀ {s ζ κ : ℝ} {f : Point d → ℝ}, 0 < s → 0 ≤ κ → κ ≤ ζ → ζ ≤ 1/2 →
        (r:ℝ)*(1/2+ζ)+1 < s → HolderOnCube s 1 f → ∀ m : ℕ,
        let a₀ := crossDetailScale (fun i => 1/(K i : ℝ)) κ
        ∃ N : Network d 1, 0 < N.depth ∧ N.depth ≤ C * ((∏ i, K i)+(m+1)) ∧
          N.width ≤ W ∧ (N.ssnp : ℝ) ≤ a₀ * G ∧
          ∀ x ∈ cube d, |N.scalar x.ofLp - endpointDetailFunction e ν K f x| ≤
            a₀ * G * mesh (m+1)^2 ∧ |N.scalar x.ofLp| ≤ a₀ * G := by
  classical
  choose C W G h using fun P : EndpointShape d => everyEndpointDetail_ssnn P.2.2.1 P.2.2.2
  let C₀ := ∑ i, C i
  let W₀ := ∑ i, W i
  let G₀ := ∑ i, |G i|
  have hG₀ : 0 ≤ G₀ := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨C₀, W₀, G₀, hG₀, ?_⟩
  intro r n e ν K hK s ζ κ f hs hκ hκζ hζ' hmargin hf m
  have hd := endpointDetail_dimensions e
  let P : EndpointShape d := ⟨⟨r, Nat.lt_succ_of_le hd.1⟩, ⟨⟨n, Nat.lt_succ_of_le hd.2⟩, e, ν⟩⟩
  obtain ⟨N, hNd, hC, hW, hG, hN⟩ := h P K hK hs hκ hκζ hζ' hmargin hf m
  have hC' : C P ≤ C₀ := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ P)
  have hW' : W P ≤ W₀ := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ P)
  have hG' : G P ≤ G₀ := (le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (G i)) (Finset.mem_univ P))
  have ha : 0 ≤ crossDetailScale (fun i => 1/(K i : ℝ)) κ :=
    (crossDetailScale_pos (fun i => one_div_pos.mpr (by exact_mod_cast hK i)) κ).le
  have hG'' := mul_le_mul_of_nonneg_left hG' ha
  refine ⟨N, hNd, hC.trans (Nat.mul_le_mul_right _ hC'), hW.trans hW', hG.trans hG'', ?_⟩
  intro x hx
  exact ⟨((hN x hx).1).trans (mul_le_mul_of_nonneg_right hG'' (sq_nonneg _)), (hN x hx).2.trans hG''⟩

abbrev RefinementTerm (d J : ℕ) :=
  Σ σ : Fin d → Fin (J+1), Fin (refinementSplit σ).n → Fin 2

private theorem refinementTerm_sum_le {d J : ℕ} {a : (Fin d → Fin (J+1)) → ℝ}
    (ha : ∀ σ, 0 ≤ a σ) :
    ∑ p : RefinementTerm d J, a p.1 ≤ (2:ℝ)^d * ∑ σ, a σ := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (refinementSplit σ).n_le) (ha σ)

theorem refinementTerm_cost_le {d J m : ℕ} :
    ∑ p : RefinementTerm d J, ((∏ i, bandGrid (p.1 i)) + (m+1)) ≤
      2^d * (2^J)^d * (m+2) := by
  rw [Fintype.sum_sigma, Nat.mul_assoc]
  have hc : ∀ σ : Fin d → Fin (J+1), Fintype.card (Fin (refinementSplit σ).n → Fin 2) ≤ 2^d := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    exact fun σ => Nat.pow_le_pow_right (by decide) (refinementSplit σ).n_le
  calc
    _ ≤ ∑ σ : Fin d → Fin (J+1), 2^d * ((∏ i, bandGrid (σ i)) + (m+1)) := by
      apply Finset.sum_le_sum
      intro σ _
      simpa [nsmul_eq_mul] using Nat.mul_le_mul_right ((∏ i, bandGrid (σ i)) + (m+1)) (hc σ)
    _ = 2^d * ((2^J)^d + (J+1)^d*(m+1)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Fintype.prod_sum (fun _ : Fin d => @bandGrid J)]
      simp only [bandGrid_sum, Finset.prod_const, Finset.card_univ, Fintype.card_pi,
        Fintype.card_fin, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ 2^d*((2^J)^d*(m+2)) := by
      apply Nat.mul_le_mul_left
      have h := Nat.pow_le_pow_left (dyadic_linear_bound J) d
      calc
        _ ≤ (2^J)^d + (2^J)^d*(m+1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
        _ = _ := by ring

theorem refinementTerm_scale_le {d J : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    ∑ p : RefinementTerm d J, (∏ i, bandScale κ (p.1 i)) ≤
      (2:ℝ)^d * (1 + (1-(2:ℝ)^(-κ))⁻¹)^d := by
  refine (refinementTerm_sum_le (a := fun σ : Fin d → Fin (J+1) => ∏ i, bandScale κ (σ i))
    (fun _ => Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _)).trans ?_
  rw [← Fintype.prod_sum (fun _ : Fin d => bandScale κ)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)
      (bandScale_sum_bound hκ J) _) (by positivity)

private theorem zerothOrder_at_internal_depth {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : (d:ℝ)/2+1 < s) :
    ∃ (C W : ℕ) (G E : ℝ), ∀ {f : Point d → ℝ}, HolderOnCube s 1 f →
      ∀ J m : ℕ, ∃ N : Network d 1,
        N.depth ≤ C*(2^J)^d*(m+2) ∧ N.width ≤ W ∧ (N.ssnp : ℝ) ≤ G ∧
        ∀ x ∈ cube d, |N.scalar x.ofLp - taylorDegree (2^J) 0 f x| ≤ E*mesh (m+1)^2 := by
  classical
  let ζ := (1/2:ℝ) * min (1/2) ((s - (d:ℝ)/2 - 1)/d)
  let κ := ζ/2
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hs' : 0 < s := by linarith
  have hζ : 0 < ζ := mul_pos (by norm_num) (lt_min (by norm_num) (div_pos (by linarith) hd'))
  have hζ₁ : ζ ≤ 1/4 := by
    have h := mul_le_mul_of_nonneg_left (min_le_left (1/2:ℝ) ((s - (d:ℝ)/2 - 1)/d))
      (by norm_num : (0:ℝ) ≤ 1/2)
    change ζ ≤ _ at h
    linarith
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hκζ : κ ≤ ζ := by dsimp [κ]; linarith
  have hmargin (r : ℕ) (hr : r ≤ d) : (r:ℝ)*(1/2+ζ)+1 < s := by
    have hratio : ζ ≤ (1/2:ℝ) * ((s - (d:ℝ)/2 - 1)/d) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have he := mul_le_mul_of_nonneg_right hratio hd'.le
    change ζ * (d:ℝ) ≤ _ at he
    rw [show (1/2:ℝ) * ((s - (d:ℝ)/2 - 1)/d) * d = (1/2) * (s - (d:ℝ)/2 - 1) by
      rw [mul_assoc, div_mul_cancel₀ _ hd'.ne']] at he
    have hrd : (r:ℝ) ≤ d := by exact_mod_cast hr
    nlinarith [mul_le_mul_of_nonneg_right hrd (show 0 ≤ (1/2:ℝ)+ζ by linarith)]
  obtain ⟨C, W, G, hG, hbase⟩ := uniformEndpointDetails d
  let E := (2:ℝ)^d * (1 + (1-(2:ℝ)^(-κ))⁻¹)^d * G
  refine ⟨(C+1)*2^d, (1+d)+W, Real.exp E, E, ?_⟩
  intro f hf J m
  let S (σ : Fin d → Fin (J+1)) := refinementSplit σ
  let meshGrid (p : RefinementTerm d J) (i : Fin (S p.1).r) :=
    bandGrid (p.1 ((S p.1).axes (Sum.inl i)))
  let termScale (p : RefinementTerm d J) := ∏ i, bandScale κ (p.1 i)
  let termFun (p : RefinementTerm d J) := endpointDetailFunction (S p.1).axes p.2 (meshGrid p) f
  have haux (p : RefinementTerm d J) :
      ∃ N : Network d 1, 0 < N.depth ∧ N.depth ≤ C * ((∏ i, bandGrid (p.1 i))+(m+1)) ∧
        N.width ≤ W ∧ (N.ssnp : ℝ) ≤ termScale p * G ∧
        ∀ x ∈ cube d, |N.scalar x.ofLp - termFun p x| ≤
          termScale p * G * mesh (m+1)^2 ∧ |N.scalar x.ofLp| ≤ termScale p * G := by
    have h := hbase (S p.1).axes p.2 (meshGrid p) (fun i => bandGrid_pos _)
      hs' hκ.le hκζ (by linarith) (hmargin _ (S p.1).r_le) hf m
    simpa only [meshGrid, (S p.1).grid_product, (S p.1).scale_product,
      termScale, termFun] using h
  choose A hA using haux
  let budget (p : RefinementTerm d J) := termScale p * G
  have hbudget (p : RefinementTerm d J) : 0 ≤ budget p :=
    mul_nonneg (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)) hG
  have hsum : ∑ p, budget p ≤ E := by
    change (∑ p : RefinementTerm d J, termScale p * G) ≤ _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (refinementTerm_scale_le hκ) hG
  obtain ⟨N, hNd, hNw, hNg, hNe⟩ := serialSumIndexed (Finset.univ : Finset (RefinementTerm d J))
    A budget (fun p _ => ⟨(hA p).1, (hA p).2.2.1, hbudget p⟩)
    (fun p _ x hx => ((hA p).2.2.2.2 (WithLp.toLp 2 x) hx).2)
  refine ⟨N, ?_, hNw, ?_, ?_⟩
  · rw [hNd]
    calc
      _ ≤ ∑ p : RefinementTerm d J, (C+1)*((∏ i, bandGrid (p.1 i))+(m+1)) := by
        apply Finset.sum_le_sum
        intro p _
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add (hA p).2.1 (by omega)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        convert Nat.mul_le_mul_left _ (refinementTerm_cost_le (d := d) (J := J) (m := m)) using 1
        ring
  · exact hNg.trans (Real.exp_le_exp.mpr
      ((Finset.sum_le_sum fun p _ => (hA p).2.2.2.1).trans hsum))
  · intro x hx
    have hsumTerms : taylorDegree (2^J) 0 f x = ∑ p : RefinementTerm d J, termFun p x := by
      rw [zerothTaylor_tensor_refinement, Fintype.sum_sigma]
      exact Finset.sum_congr rfl (fun σ _ => refinementBand_as_endpoints f σ (S σ) hx)
    rw [hNe x.ofLp (fun i => hx i), hsumTerms, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ p : RefinementTerm d J, |(A p).scalar x.ofLp - termFun p x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : RefinementTerm d J, budget p * mesh (m+1)^2 :=
        Finset.sum_le_sum fun p _ => ((hA p).2.2.2.2 x hx).1
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

theorem zerothOrder_grid_rate {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : (d:ℝ)/2+1 < s) :
    ∃ (C W : ℕ) (G E : ℝ), ∀ {f : Point d → ℝ}, HolderOnCube s 1 f →
      ∀ J : ℕ, ∃ N : Network d 1,
        N.depth ≤ C*(2^J)^d*(J+1) ∧ N.width ≤ W ∧ (N.ssnp : ℝ) ≤ G ∧
        ∀ x ∈ cube d, |N.scalar x.ofLp - taylorDegree (2^J) 0 f x| ≤ E*((2:ℝ)^J)^(-s) := by
  obtain ⟨C, W, G, E, hbase⟩ := zerothOrder_at_internal_depth hd hs
  refine ⟨C*(⌈s⌉₊+2), W, G, max E 0, ?_⟩
  intro f hf J
  let m := ⌈s*(J:ℝ)⌉₊
  have hm : m ≤ ⌈s⌉₊*J := by
    apply (Nat.ceil_le).mpr
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil s) (Nat.cast_nonneg J)
  have hml : m+2 ≤ (⌈s⌉₊+2)*(J+1) := by
    rw [Nat.add_mul, Nat.mul_succ (⌈s⌉₊), Nat.mul_succ 2]
    omega
  obtain ⟨N, hNd, hNw, hNg, hNe⟩ := hbase hf J m
  refine ⟨N, hNd.trans ((Nat.mul_le_mul_left _ hml).trans_eq (by ring)), hNw, hNg, ?_⟩
  intro x hx
  have hl : s*(J:ℝ) ≤ (m:ℝ) := Nat.le_ceil _
  have he : mesh (m+1)^2 ≤ ((2:ℝ)^J)^(-s) := by
    unfold mesh
    rw [← pow_mul, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
      ← Real.rpow_natCast (2:ℝ) J, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  exact (hNe x hx).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left he (le_max_right _ _)))

end LipschitzApproximation
