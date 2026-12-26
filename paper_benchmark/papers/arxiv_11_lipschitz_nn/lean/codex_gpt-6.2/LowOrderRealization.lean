import WeightedCrossDetail
import LowOrderSignals

open Set
open scoped BigOperators NNReal Matrix

namespace LipschitzApproximation

noncomputable def selectedCellDetail {d n K₁ : ℕ} (first : Fin d) (other : Fin n → Fin d)
    (K : Fin n → ℕ) (coeff : (Fin n → ℕ) → Fin K₁ → ℝ) (x : Vec d) : ℝ :=
  arrayCellDetail K coeff (x first) (fun i => x (other i))

theorem lowOrderRealization {d n p : ℕ} {F : ℝ} (hF : 0 < F) :
    ∃ (C W : ℕ) (G : ℝ), 0 ≤ G ∧
      ∀ {K₁ : ℕ} (K : Fin n → ℕ) (hK₁ : 0 < K₁)
        (hK : ∀ i, 0 < K i) (hKmin : ∀ i, K i ≤ K₁)
        (first : Fin d) (other : Fin n → Fin d) (v : Fin p → LowOrderSignal d)
        (coeff : (Fin n → ℕ) → Fin K₁ → ℝ)
        (hcoeff : ∀ a j, |coeff a j| ≤ weightedEnvelope K₁ K F) (m : ℕ),
      ∃ N : Network d 1, 0 < N.depth ∧
        N.depth ≤ C * (K₁ * (∏ j, K j) + (m+1)) ∧ N.width ≤ W ∧ (N.ssnp : ℝ) ≤ G ∧
        ∀ x : Vec d, (∀ i, x i ∈ Icc 0 1) →
          |N.scalar x - selectedCellDetail first other K coeff x * ∏ i, (v i).value K₁ x| ≤
            G * mesh (m+1)^2 ∧ |N.scalar x| ≤ G := by
  obtain ⟨C₀,W₀,G₀,E,hG₀,hE,hbase⟩ := weightedCrossDetail (n := n) hF.le
  let W' := max (max W₀ (max d (1+n))) (max 10 d)
  let k₁ := Nat.clog 2 (1+p)
  let k₀ := Nat.clog 2 p
  let W₁ := max (max W' 1 + (d+p*W')) (9*leafCount k₁)
  let W₂ := max (d+p*W') (9*leafCount k₀)
  let Q := F * Real.sqrt 2 * Real.exp 1
  let A₀ := G₀ * Real.sqrt (1+n)
  let R := max (A₀/4) ((Real.sqrt 2)^p*Q)
  let G' := 2 * (4*R * productBudget k₁ * (Real.sqrt (1+p) * Real.sqrt 2) +
        2*R * productBudget k₀ * Real.sqrt p)
  let E' := 4*(2^k₁-1 : ℝ)+2*(2^k₀-1 : ℝ)
  let G := max G' (max ((E'+E)*F) (6*F))
  have hQ : 0 ≤ Q := by positivity
  have hA₀ : 0 ≤ A₀ := by positivity
  have hG : 0 ≤ G := (by positivity : 0 ≤ 6*F).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hE' : 0 ≤ E' := by
    have h₁ : (1:ℝ) ≤ 2^k₁ := one_le_pow₀ (by norm_num)
    have h₀ : (1:ℝ) ≤ 2^k₀ := one_le_pow₀ (by norm_num)
    dsimp [E']
    linarith
  refine ⟨C₀+5+k₁+k₀, max 2 (W₁+W₂), G, hG, ?_⟩
  intro K₁ K hK₁ hK hKmin first other v coeff hcoeff m
  let B := weightedEnvelope K₁ K F
  let S := K₁ * ∏ j, K j
  obtain ⟨hB,hBF,hEnergy,hGeometry⟩ := weightedEnvelope_bounds hK₁ hK hKmin hF
  obtain ⟨A,hAd,hAC,hAw,hAg,hAe⟩ := hbase K hK₁ hK hB hBF hEnergy
    (fun i => hGeometry i.succ) coeff hcoeff m
  let select : Fin (1+n) → Fin d := Fin.append ![first] other
  let P := Network.output (selectAndPad select 0)
  let A' := A.comp P
  have hPd : P.depth = 0 := rfl
  have hPw : P.width = max d (1+n) := rfl
  have hPg : (P.ssnp : ℝ) ≤ Real.sqrt (1+n) :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans (by
      simpa only [Nat.cast_add, Nat.cast_one] using selectAndPad_norm select 0)
  have hPe (x : Vec d) : P.eval x = Fin.append ![x first] (fun i => x (other i)) := by
    change (selectAndPad select 0).eval x = _
    rw [selectAndPad_eval]
    have hdrop : Fin.append (fun i => x (select i)) (fun _ : Fin 0 => (1:ℝ)) =
        fun i => x (select i) := funext fun i => Fin.append_left _ _ i
    rw [hdrop]
    funext j
    refine Fin.addCases (m := 1) (n := n) ?_ ?_ j
    · intro k
      fin_cases k
      simp [select, Fin.append_left]
    · intro k
      simp [select, Fin.append_right]
  have hAd' : A'.depth = A.depth := by simp [A', Network.depth, hPd]
  have hAw' : A'.width ≤ W' := (Network.width_comp_le _ _).trans (max_le
    (hAw.trans ((le_max_left _ _).trans (le_max_left _ _)))
    (hPw.le.trans ((le_max_right _ _).trans (le_max_left _ _))))
  have hAg' : (A'.ssnp : ℝ) ≤ A₀ :=
    (Network.ssnp_comp_le_real _ _).trans (mul_le_mul hAg hPg (NNReal.coe_nonneg _) hG₀)
  have hAe' (x : Vec d) (hx : ∀ i, x i ∈ Icc 0 1) :
      |A'.scalar x - selectedCellDetail first other K coeff x| ≤ E*B*mesh (m+1)^2 ∧
      |A'.scalar x| ≤ 2*B := by
    unfold A' Network.scalar
    rw [Network.eval_comp, hPe]
    exact hAe (x first) _ (hx first) (fun i => hx (other i))
  have hfirst : B ≤ F*(Real.sqrt (1/(K₁:ℝ))*(1/K₁)) := hGeometry 0
  choose V hV using fun i : Fin p => (v i).network hK₁ hB hBF hfirst
  let L := max A'.depth (2*(K₁+1)+1)
  obtain ⟨N,hNd,hNw,hNg,hNe⟩ := signedProductOfSignals hB hA₀ hQ A' V
    (le_max_left _ _) hAw' hAg' (fun i => (hV i).1.trans (le_max_right _ _))
    (fun i => (hV i).2.1.trans (le_max_right _ _))
    (fun i => (hV i).2.2.1) (fun x hx => (hAe' x hx).2)
    (fun x hx i => by rw [(hV i).2.2.2 x hx]; exact (v i).value_range hK₁ hx) (m+1)
  let W := max 2 (W₁+W₂)
  let R₀ := 6*F
  have hroom : 1 ≤ W := (by decide : 1 ≤ 2).trans (le_max_left _ _)
  have hS : K₁ ≤ S := Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => hK i)
  have hL : L ≤ (C₀+5)*(S+(m+1)) := by
    apply max_le
    · rw [hAd']
      exact hAC.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · have he : 2*(K₁+1)+1 ≤ 5*K₁ := by omega
      exact he.trans (Nat.mul_le_mul (Nat.le_add_left _ _) (hS.trans (Nat.le_add_right _ _)))
  have hNd' : N.depth ≤ (C₀+5+k₁+k₀)*(S+(m+1)) := by
    have hm : (m+1)+1 ≤ S+(m+1) := by omega
    calc
      _ ≤ L + (k₁+k₀)*((m+1)+1) := hNd
      _ ≤ (C₀+5)*(S+(m+1)) + (k₁+k₀)*(S+(m+1)) :=
        Nat.add_le_add hL (Nat.mul_le_mul_left _ hm)
      _ = _ := by ring
  have hM : mesh (m+1+1)^2 ≤ mesh (m+1)^2 := by
    unfold mesh
    rw [pow_succ (1/2:ℝ) (m+1)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) (by norm_num)) 2
  have hR₀ (x : Point d) (hx : x ∈ cube d) : -R₀ ≤ N.scalar x.ofLp := by
    have h := (hNe x.ofLp (fun i => hx i)).2.trans (mul_le_mul_of_nonneg_left hBF (by norm_num))
    exact (abs_le.mp h).1
  let L₀ := (C₀+5+k₁+k₀)*(S+(m+1))
  obtain ⟨N',hN',hN'e⟩ := N.pad_to_depth (show N.depth ≤ L₀ from hNd') (show N.width ≤ W from hNw)
    (hNg.trans (le_max_left _ _)) hR₀
  refine ⟨N', ?_, hN'.1.le, hN'.2.1, hN'.2.2, ?_⟩
  · rw [hN'.1]
    dsimp only [L₀]
    positivity
  · intro x hx
    rw [hN'e (WithLp.toLp 2 x) hx]
    obtain ⟨he,hb⟩ := hNe x hx
    have hP₀ (i : Fin p) := (v i).value_range hK₁ hx
    have hprod : |∏ i, (v i).value K₁ x| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (hP₀ i).1)]
      exact Finset.prod_le_one (fun i _ => (hP₀ i).1) (fun i _ => (hP₀ i).2)
    have hT (i : Fin p) : (V i).scalar x = (v i).value K₁ x := (hV i).2.2.2 x hx
    simp_rw [hT] at he
    constructor
    · let u := ∏ i, (v i).value K₁ x
      change |N.scalar x - selectedCellDetail first other K coeff x*u| ≤ _
      have he₀ := (mul_le_mul_of_nonneg_left hM (mul_nonneg hE' hB.le))
      have he₁ := (hAe' x hx).1
      have hterm : |A'.scalar x*u - selectedCellDetail first other K coeff x*u| ≤
          E*B*mesh (m+1)^2 := by
        rw [← sub_mul, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) hprod).trans he₁
      refine (abs_sub_le _ (A'.scalar x*u) _).trans ((add_le_add (he.trans he₀) hterm).trans ?_)
      have hf := mul_le_mul_of_nonneg_left hBF (add_nonneg hE' hE)
      have hg : (E'+E)*B ≤ G :=
        hf.trans ((le_max_left _ _).trans (le_max_right _ _))
      calc
        _ = ((E'+E)*B)*mesh (m+1)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hg (sq_nonneg _)
    · exact hb.trans ((mul_le_mul_of_nonneg_left hBF (by norm_num)).trans
        ((le_max_right _ _).trans (le_max_right _ _)))

end LipschitzApproximation
