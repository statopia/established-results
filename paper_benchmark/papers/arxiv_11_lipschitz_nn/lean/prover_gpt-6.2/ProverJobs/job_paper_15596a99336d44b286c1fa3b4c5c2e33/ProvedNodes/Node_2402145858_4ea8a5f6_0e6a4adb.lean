import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_1455910016_242a906e_2d08ea81
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_2585676536_91b1ecb8_f2ed983a


open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem one_dimensional_four_tent_scanner_4ea8a5f6 : ∀ (K : ℕ) (hK : 2 ≤ K) (delta : Fin K → ℝ)
    (hdelta : ∀ k : Fin K, |delta k| ≤ Real.sqrt ((K : ℝ)⁻¹)),
    let h : ℝ := (K : ℝ)⁻¹
    let Y (g : Fin 2) (t : ℝ) : ℝ :=
      ∑ j ∈ (Finset.range (K + 1)).filter (fun j => j % 2 = g.val),
        max (Real.sqrt h * (h - |t - (j : ℝ) * h|)) 0
    let P (t : ℝ) : ℝ :=
      ∑ k : Fin K, max (delta k) 0 * TaylorDyadic.tent h k.val t
    let N (t : ℝ) : ℝ :=
      ∑ k : Fin K, max (-delta k) 0 * TaylorDyadic.tent h k.val t
    ∃ S : VectorReLUNet 1 4 (2 * (K + 1)),
      S.width ≤ 20 ∧
      S.ssnp ≤ 2 * Real.exp (3 / 4) ∧
      ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        S.eval (fun _ : Fin 1 => t) = ![Y 0 t, Y 1 t, P t, N t] := by
  /- @proof-region region.target-node.session.cc5c439851a3fcb3 begin -/
  intro K hK delta hdelta h Y P N
  classical
  have hpos : 0 < h := by dsimp [h]; positivity
  have hnon : 0 ≤ h := hpos.le
  have gate (c b a : ℝ) (hc : 0 ≤ c) (ha : 0 < a) :
      ∃ G : VectorReLUNet 2 2 2,
        G.width ≤ 5 ∧ G.layerSSNP 0 ≤ Real.sqrt (1 + c ^ 2) ∧
        G.layerSSNP 1 ≤ 1 ∧ G.layerSSNP 2 ≤ 1 ∧
        ∀ (H : ℝ) (x : Set.Icc (0 : ℝ) 1), 0 ≤ H →
          G.eval ![H, (x : ℝ)] = ![max H (c * (a / 2 - |(x : ℝ) - b|)), (x : ℝ)] := by
    obtain ⟨G, hw, h0, h1, h2, he⟩ := split_tent_gates_242a906e.2.1 1 0 (by decide)
      c b a (fun _ => 0) (fun _ => 0) hc (fun _ => le_rfl) ha
    refine ⟨G, hw, by simpa using h0, h1, h2, ?_⟩
    intro H x HH
    have app (v : Fin 2 → ℝ) (w : Fin 0 → ℝ) : Fin.append v w = v := by
      funext i
      exact Fin.append_left v w i
    have ee := he H x (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) HH
      (fun i => Fin.elim0 i)
    have aux (r : ℝ) :
        Fin.cons r (Fin.cons (x : ℝ) (fun j : Fin 0 => ((Fin.elim0 j : Set.Icc (0 : ℝ) 1) : ℝ))) =
          ![r, (x : ℝ)] := by
      funext i
      fin_cases i <;> rfl
    simpa [app, aux] using ee
  have layer_nonneg {d e L : ℕ} (A : VectorReLUNet d e L) (k : Fin (L + 1)) :
      0 ≤ A.layerSSNP k := by
    apply Real.sSup_nonneg
    rintro r ⟨I, J, _, _, rfl⟩
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  let slot (g : Fin 4) (i : Fin 2) : Fin 8 :=
    finSigmaFinEquiv (n := fun _ : Fin 4 => 2) ⟨g, i⟩
  let state (H : Fin 4 → ℝ) (t : ℝ) (i : Fin 8) : ℝ :=
    let z := (finSigmaFinEquiv (n := fun _ : Fin 4 => 2)).symm i
    ![H z.1, t] z.2
  have state_slot (H : Fin 4 → ℝ) (t : ℝ) (g : Fin 4) (i : Fin 2) :
      state H t (slot g i) = ![H g, t] i := by
    simp [state, slot]
  have state_ext (x y : Fin 8 → ℝ)
      (he : ∀ (g : Fin 4) (i : Fin 2), x (slot g i) = y (slot g i)) : x = y := by
    funext k
    obtain ⟨⟨g, i⟩, rfl⟩ := (finSigmaFinEquiv (n := fun _ : Fin 4 => 2)).surjective k
    exact he g i
  have round (c b a : Fin 4 → ℝ) (hc : ∀ g, 0 ≤ c g) (hc' : ∀ g, c g ≤ Real.sqrt h)
      (ha : ∀ g, 0 < a g) :
      ∃ R : VectorReLUNet 8 8 2, R.width ≤ 20 ∧ R.ssnp ≤ Real.sqrt (1 + h) ∧
        ∀ (H : Fin 4 → ℝ) (t : Set.Icc (0 : ℝ) 1), (∀ g, 0 ≤ H g) →
          R.eval (state H t) = state (fun g => max (H g) (c g * (a g / 2 - |(t : ℝ) - b g|))) t := by
    choose G hw h0 h1 h2 he using fun g => gate (c g) (b g) (a g) (hc g) (ha g)
    obtain ⟨R, hRe, hRw, hRl⟩ := split_network_calculus_91b1ecb8.2.1 3 2
      (fun _ => 2) (fun _ => 2) G
    have hR0 : R.layerSSNP 0 ≤ Real.sqrt (1 + h) := by
      apply (hRl 0).trans
      apply Finset.sup'_le
      intro g _
      apply (h0 g).trans (Real.sqrt_le_sqrt ?_)
      have hs := Real.sq_sqrt hnon
      nlinarith [mul_nonneg (sub_nonneg.mpr (hc' g)) (add_nonneg (Real.sqrt_nonneg h) (hc g))]
    have hR1 : R.layerSSNP 1 ≤ 1 := (hRl 1).trans (Finset.sup'_le _ _ (fun g _ => h1 g))
    have hR2 : R.layerSSNP 2 ≤ 1 := (hRl 2).trans (Finset.sup'_le _ _ (fun g _ => h2 g))
    refine ⟨R, hRw.trans ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_four]
      linarith [hw 0, hw 1, hw 2, hw 3]
    · unfold VectorReLUNet.ssnp
      simp only [Fin.prod_univ_succ]
      simp
      nlinarith [mul_le_mul hR1 hR2 (layer_nonneg R 2) (by norm_num : (0 : ℝ) ≤ 1),
        mul_le_mul hR0 (show R.layerSSNP 1 * R.layerSSNP 2 ≤ 1 by
          simpa using mul_le_mul hR1 hR2 (layer_nonneg R 2) (by norm_num : (0 : ℝ) ≤ 1))
          (mul_nonneg (layer_nonneg R 1) (layer_nonneg R 2)) (Real.sqrt_nonneg (1 + h))]
    · intro H t HH
      apply state_ext
      intro g i
      calc
        R.eval (state H t) (slot g i) = (G g).eval (fun a => state H t (slot g a)) i :=
          hRe (state H t) g i
        _ = _ := by simp only [state_slot, he g (H g) t (HH g)]
  let D (j : ℕ) : ℝ := if hj : j < K then delta ⟨j, hj⟩ else 0
  let c (j : ℕ) (g : Fin 4) : ℝ :=
    if g.val < 2 then (if j % 2 = g.val then Real.sqrt h else 0)
    else if g.val = 2 then max (D j) 0 else max (-D j) 0
  let b (j : ℕ) (g : Fin 4) : ℝ :=
    if g.val < 2 then (j : ℝ) * h else ((j : ℝ) + 1 / 2) * h
  let a (g : Fin 4) : ℝ := if g.val < 2 then 2 * h else h
  let raw (j : ℕ) (g : Fin 4) (t : ℝ) : ℝ := c j g * (a g / 2 - |t - b j g|)
  let term (j : ℕ) (g : Fin 4) (t : ℝ) : ℝ := max (raw j g t) 0
  have hc (j : ℕ) (g : Fin 4) : 0 ≤ c j g := by
    unfold c
    split <;> split <;> positivity
  have hc' (j : ℕ) (g : Fin 4) : c j g ≤ Real.sqrt h := by
    have hd : |D j| ≤ Real.sqrt h := by
      unfold D
      split
      · exact hdelta _
      · simp
    unfold c
    split <;> split
    · exact le_rfl
    · positivity
    · exact max_le ((le_abs_self _).trans hd) (Real.sqrt_nonneg h)
    · exact max_le ((neg_le_abs _).trans hd) (Real.sqrt_nonneg h)
  have ha (g : Fin 4) : 0 < a g := by
    unfold a
    split <;> positivity
  have term_nonneg (j : ℕ) (g : Fin 4) (t : ℝ) : 0 ≤ term j g t := le_max_right _ _
  have raw_support {j : ℕ} {g : Fin 4} {t : ℝ} (hp : 0 < term j g t) :
      0 < c j g ∧ |t - b j g| < a g / 2 := by
    have hp' : 0 < raw j g t := by
      by_contra! hn
      simpa [term, max_eq_right hn] using hp
    have hcp : 0 < c j g := by
      by_contra! hn
      have hz := le_antisymm hn (hc j g)
      simpa [raw, hz] using hp'
    exact ⟨hcp, by
      have hh : 0 < a g / 2 - |t - b j g| := by
        by_contra! hn
        exact (not_le_of_gt hp') (mul_nonpos_of_nonneg_of_nonpos (hc j g) hn)
      linarith⟩
  have disj_ordered {i j : ℕ} {g : Fin 4} {t : ℝ} (hij : i < j)
      (hi : 0 < term i g t) (hj : 0 < term j g t) : False := by
    obtain ⟨hci, hsi⟩ := raw_support hi
    obtain ⟨hcj, hsj⟩ := raw_support hj
    have hai := abs_lt.mp hsi
    have haj := abs_lt.mp hsj
    by_cases hg : g.val < 2
    · have hpi : i % 2 = g.val := by
        by_contra hn
        simpa [c, hg, hn] using hci
      have hpj : j % 2 = g.val := by
        by_contra hn
        simpa [c, hg, hn] using hcj
      have hsep : i + 2 ≤ j := by omega
      have hsep' : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hsep
      have hs := mul_le_mul_of_nonneg_right hsep' hnon
      simp only [a, b, if_pos hg] at hai haj
      linarith [hai.2, haj.1]
    · have hsep : i + 1 ≤ j := by omega
      have hsep' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hsep
      have hs := mul_le_mul_of_nonneg_right hsep' hnon
      simp only [a, b, if_neg hg] at hai haj
      linarith [hai.2, haj.1]
  have disj {i j : ℕ} {g : Fin 4} {t : ℝ} (hne : i ≠ j)
      (hi : 0 < term i g t) (hj : 0 < term j g t) : False := by
    rcases lt_or_gt_of_ne hne with hs | hs
    · exact disj_ordered hs hi hj
    · exact disj_ordered hs hj hi
  let acc (n : ℕ) (t : ℝ) (g : Fin 4) : ℝ := ∑ j ∈ Finset.range n, term j g t
  have acc_nonneg (n : ℕ) (t : ℝ) (g : Fin 4) : 0 ≤ acc n t g :=
    Finset.sum_nonneg (fun j _ => term_nonneg j g t)
  have acc_step (n : ℕ) (t : ℝ) (g : Fin 4) :
      max (acc n t g) (raw n g t) = acc (n + 1) t g := by
    have hs : acc (n + 1) t g = acc n t g + term n g t := Finset.sum_range_succ _ _
    rw [hs]
    by_cases hp : 0 < raw n g t
    · have ht : 0 < term n g t := lt_of_lt_of_le hp (le_max_left _ _)
      have hzero : acc n t g = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        apply le_antisymm _ (term_nonneg i g t)
        by_contra! hlt
        have hin := Finset.mem_range.mp hi
        exact disj (by omega) hlt ht
      simp [hzero, term, max_eq_left hp.le, max_eq_right hp.le]
    · have hn := le_of_not_gt hp
      rw [max_eq_left (hn.trans (acc_nonneg n t g))]
      simp [term, max_eq_right hn]
  have affine_net (d e : ℕ) (hd : 0 < d) (he : 0 < e)
      (W : Matrix (Fin e) (Fin d) ℝ) (C : ℝ) (hC : 0 ≤ C)
      (hW : ∀ y : Fin d → ℝ, (∑ i, (∑ j, W i j * y j) ^ 2) ≤ C ^ 2 * ∑ j, (y j) ^ 2) :
      ∃ A : VectorReLUNet d e 0, A.width ≤ max d e ∧ A.ssnp ≤ C ∧
        ∀ x i, A.eval x i = ∑ j, W i j * x j := by
    let A : VectorReLUNet d e 0 := {
      p := fun k => if k = 0 then d else e
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := fun k => by dsimp; split <;> assumption
      weight := fun ⟨k, hk⟩ => by
        cases k with
        | zero => exact W
        | succ k => omega
      bias := fun _ _ => 0 }
    refine ⟨A, ?_, ?_, ?_⟩
    · apply Finset.sup_le
      intro k _
      change (if k.val = 0 then d else e) ≤ max d e
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    · unfold VectorReLUNet.ssnp
      rw [Fin.prod_univ_succ]
      simp
      apply csSup_le
      · exact ⟨_, Finset.univ, Finset.univ, rfl, rfl, rfl⟩
      · rintro r ⟨I, J, hI, hJ, rfl⟩
        change I = Finset.univ at hI
        change J = Finset.univ at hJ
        subst I
        subst J
        unfold VectorReLUNet.submatrixNorm
        split
        · exact hC
        · let B := W.submatrix
                (fun i : {i : Fin e // i ∈ (Finset.univ : Finset (Fin e))} => i.val)
                (fun j : {j : Fin d // j ∈ (Finset.univ : Finset (Fin d))} => j.val)
          change ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ ≤ C
          apply ContinuousLinearMap.opNorm_le_bound _ hC
          intro x
          apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
          rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          let ei : {i : Fin e // i ∈ (Finset.univ : Finset (Fin e))} ≃ Fin e :=
            Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
          let ej : {j : Fin d // j ∈ (Finset.univ : Finset (Fin d))} ≃ Fin d :=
            Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
          let y (j : Fin d) := x.ofLp (ej.symm j)
          have hy (j : {j : Fin d // j ∈ (Finset.univ : Finset (Fin d))}) : y j.val = x.ofLp j := by
            change x.ofLp (ej.symm (ej j)) = _
            rw [ej.symm_apply_apply]
          have hrow (i : {i : Fin e // i ∈ (Finset.univ : Finset (Fin e))}) :
              ((Matrix.toEuclideanLin B).toContinuousLinearMap x).ofLp i = ∑ j, W i.val j * y j := by
            change ((Matrix.toEuclideanLin B) x).ofLp i = _
            rw [Matrix.toEuclideanLin_apply]
            change (∑ j, W i.val j.val * x.ofLp j) = _
            simp only [← hy]
            exact ej.sum_comp (fun j => W i.val j * y j)
          simp only [hrow, Real.norm_eq_abs, sq_abs, ← hy]
          rw [show (∑ i : {i : Fin e // i ∈ (Finset.univ : Finset (Fin e))},
                (∑ j, W i.val j * y j) ^ 2) = ∑ i, (∑ j, W i j * y j) ^ 2 from
                ei.sum_comp (fun i => (∑ j, W i j * y j) ^ 2),
              show (∑ j : {j : Fin d // j ∈ (Finset.univ : Finset (Fin d))}, (y j.val) ^ 2) =
                ∑ j, (y j) ^ 2 from ej.sum_comp (fun j => (y j) ^ 2)]
          exact hW y
    · intro x i
      change (∑ j, W i j * x j) + 0 = _
      exact add_zero _
  let Wi : Matrix (Fin 8) (Fin 1) ℝ := fun i _ => state (fun _ => 0) 1 i
  have init_vec (u : ℝ) (i : Fin 8) : Wi i 0 * u = state (fun _ => 0) u i := by
    obtain ⟨⟨g, j⟩, rfl⟩ := (finSigmaFinEquiv (n := fun _ : Fin 4 => 2)).surjective i
    change state (fun _ => 0) 1 (slot g j) * u = state (fun _ => 0) u (slot g j)
    simp only [state_slot]
    fin_cases j <;> simp
  obtain ⟨Init, hiw, his, hie⟩ := affine_net 1 8 (by decide) (by decide) Wi 2 (by norm_num) (by
    intro y
    simp only [Fin.sum_univ_one, init_vec]
    have hrow (g : Fin 4) :
        (∑ j : Fin 2, (state (fun _ => 0) (y 0) (slot g j)) ^ 2) = (y 0) ^ 2 := by
      simp [state_slot, Fin.sum_univ_succ]
    calc
      (∑ i : Fin 8, (state (fun _ => 0) (y 0) i) ^ 2) =
          ∑ z : Sigma (fun _ : Fin 4 => Fin 2), (state (fun _ => 0) (y 0) (slot z.1 z.2)) ^ 2 :=
        ((finSigmaFinEquiv (n := fun _ : Fin 4 => 2)).sum_comp
          (fun i => (state (fun _ => 0) (y 0) i) ^ 2)).symm
      _ = ∑ g : Fin 4, ∑ j : Fin 2, (state (fun _ => 0) (y 0) (slot g j)) ^ 2 :=
        Fintype.sum_sigma _
      _ ≤ _ := by
        simp only [hrow, Fin.sum_univ_four]
        linarith)
  have init_eval (t : ℝ) : Init.eval (fun _ => t) = state (fun _ => 0) t := by
    funext i
    rw [hie, Fin.sum_univ_one, init_vec]
  let pick (g : Fin 4) := slot g 0
  have pick_inj : Function.Injective pick := by
    intro g g' hh
    have hh' := (finSigmaFinEquiv (n := fun _ : Fin 4 => 2)).injective hh
    exact congrArg Sigma.fst hh'
  let Wo : Matrix (Fin 4) (Fin 8) ℝ := fun g i => if i = pick g then 1 else 0
  have out_vec (y : Fin 8 → ℝ) (g : Fin 4) : (∑ j, Wo g j * y j) = y (pick g) := by
    rw [Finset.sum_eq_single_of_mem (pick g) (Finset.mem_univ _)]
    · simp [Wo]
    · intro j _ hj
      simp [Wo, hj]
  obtain ⟨Out, how, hos, hoe⟩ := affine_net 8 4 (by decide) (by decide) Wo 1 (by norm_num) (by
    intro y
    simp only [out_vec, one_pow, one_mul]
    rw [← Finset.sum_image (f := fun j => (y j) ^ 2) (g := pick) (s := Finset.univ)
      (fun _ _ _ _ hh => pick_inj hh)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by simp) (fun _ _ _ => sq_nonneg _))
  have out_eval (H : Fin 4 → ℝ) (t : ℝ) : Out.eval (state H t) = H := by
    funext g
    rw [hoe, out_vec]
    change state H t (slot g 0) = H g
    rw [state_slot]
    rfl
  let r := Real.sqrt (1 + h)
  have scan (n : ℕ) : ∃ A : VectorReLUNet 1 8 (2 * n), A.width ≤ 20 ∧
      A.ssnp ≤ 2 * r ^ n ∧ ∀ t : Set.Icc (0 : ℝ) 1,
        A.eval (fun _ => (t : ℝ)) = state (acc n t) t := by
    induction n with
    | zero =>
      refine ⟨Init, hiw.trans (by decide), by simpa using his, ?_⟩
      intro t
      rw [init_eval]
      have hz : acc 0 t = fun _ => 0 := by
        funext g
        exact Finset.sum_range_zero _
      rw [hz]
    | succ n ih =>
      obtain ⟨A, hAw, hAs, hAe⟩ := ih
      obtain ⟨R, hRw, hRs, hRe⟩ := round (c n) (b n) a (hc n) (hc' n) ha
      obtain ⟨B, hBe, hBw, hBs⟩ := split_network_calculus_91b1ecb8.1 1 8 8 (2 * n) 2 A R
      rw [show 2 * (n + 1) = 2 * n + 2 by omega]
      refine ⟨B, hBw.trans (max_le hAw hRw), ?_, ?_⟩
      · have hnA : 0 ≤ A.ssnp := Finset.prod_nonneg (fun k _ => layer_nonneg A k)
        calc
          B.ssnp ≤ R.ssnp * A.ssnp := hBs
          _ ≤ r * (2 * r ^ n) := mul_le_mul hRs hAs hnA (Real.sqrt_nonneg _)
          _ = 2 * r ^ (n + 1) := by rw [pow_succ]; ring
      · intro t
        rw [hBe, Function.comp_apply, hAe, hRe _ _ (acc_nonneg n t)]
        exact congrArg (fun H => state H t) (funext (acc_step n t))
  have budget : 2 * r ^ (K + 1) ≤ 2 * Real.exp (3 / 4) := by
    have hr : r ≤ Real.exp (h / 2) := by
      rw [Real.exp_half]
      apply Real.sqrt_le_sqrt
      simpa [add_comm] using Real.add_one_le_exp h
    have hK' : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hnK : (K : ℝ) ≠ 0 := by positivity
    have hKh : h * (K : ℝ) = 1 := inv_mul_cancel₀ hnK
    have hh : ((K + 1 : ℕ) : ℝ) * (h / 2) ≤ 3 / 4 := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hK') hnon]
    calc
      2 * r ^ (K + 1) ≤ 2 * Real.exp (h / 2) ^ (K + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr _) (by norm_num)
      _ = 2 * Real.exp (((K + 1 : ℕ) : ℝ) * (h / 2)) := by rw [Real.exp_nat_mul]
      _ ≤ 2 * Real.exp (3 / 4) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (by norm_num)
  have parity_eval (g : Fin 2) (t : ℝ) : acc (K + 1) t ⟨g.val, by omega⟩ = Y g t := by
    have hg : g.val < 2 := g.isLt
    change (∑ j ∈ Finset.range (K + 1), term j ⟨g.val, by omega⟩ t) = _
    dsimp only [Y]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    have hh : 2 * h / 2 = h := by ring
    by_cases hj : j % 2 = g.val <;> simp [term, raw, c, a, b, hg, hj, hh]
  have max_scale (v u : ℝ) (hv : 0 ≤ v) : max (v * u) 0 = v * max u 0 := by
    by_cases hu : 0 ≤ u
    · rw [max_eq_left hu, max_eq_left (mul_nonneg hv hu)]
    · have hu' := le_of_not_ge hu
      rw [max_eq_right hu', max_eq_right (mul_nonpos_of_nonneg_of_nonpos hv hu'), mul_zero]
  have term_two (j : ℕ) (t : ℝ) : term j 2 t = max (D j) 0 * TaylorDyadic.tent h j t := by
    simp [term, raw, c, a, b, TaylorDyadic.tent, max_scale]
  have term_three (j : ℕ) (t : ℝ) : term j 3 t = max (-D j) 0 * TaylorDyadic.tent h j t := by
    simp [term, raw, c, a, b, TaylorDyadic.tent, max_scale]
  have pos_eval (t : ℝ) : acc (K + 1) t 2 = P t := by
    change (∑ j ∈ Finset.range (K + 1), term j 2 t) = _
    rw [Finset.sum_range_succ]
    simp only [term_two]
    have hd : D K = 0 := by simp [D]
    rw [hd, max_self, zero_mul, add_zero]
    rw [← Fin.sum_univ_eq_sum_range (fun j => max (D j) 0 * TaylorDyadic.tent h j t) K]
    exact Finset.sum_congr rfl (fun j _ => by simp [D, j.isLt])
  have neg_eval (t : ℝ) : acc (K + 1) t 3 = N t := by
    change (∑ j ∈ Finset.range (K + 1), term j 3 t) = _
    rw [Finset.sum_range_succ]
    simp only [term_three]
    have hd : D K = 0 := by simp [D]
    rw [hd, neg_zero, max_self, zero_mul, add_zero]
    rw [← Fin.sum_univ_eq_sum_range (fun j => max (-D j) 0 * TaylorDyadic.tent h j t) K]
    exact Finset.sum_congr rfl (fun j _ => by simp [D, j.isLt])
  obtain ⟨A, hAw, hAs, hAe⟩ := scan (K + 1)
  obtain ⟨S, hSe, hSw, hSs⟩ := split_network_calculus_91b1ecb8.1 1 8 4 (2 * (K + 1)) 0 A Out
  refine ⟨S, hSw.trans (max_le hAw (how.trans (by decide))), ?_, ?_⟩
  · have hnA : 0 ≤ A.ssnp := Finset.prod_nonneg (fun k _ => layer_nonneg A k)
    calc
      S.ssnp ≤ Out.ssnp * A.ssnp := hSs
      _ ≤ A.ssnp := by simpa using mul_le_mul_of_nonneg_right hos hnA
      _ ≤ 2 * r ^ (K + 1) := hAs
      _ ≤ _ := budget
  · intro t ht
    have hev := hAe ⟨t, ht⟩
    change A.eval (fun _ => t) = state (acc (K + 1) t) t at hev
    rw [hSe, Function.comp_apply, hev, out_eval]
    funext g
    fin_cases g
    · exact parity_eval 0 t
    · exact parity_eval 1 t
    · exact pos_eval t
    · exact neg_eval t
  /- @proof-region region.target-node.session.cc5c439851a3fcb3 end -/

end

end Statlib.Imported
