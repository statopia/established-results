import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base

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
theorem statopia_math_node_2463605949_f0e1bfb6 : ∀ (d L : ℕ) (hL : 1 ≤ L)
    (N : LNN.FNNRep d L) (G : ℝ) (hG : 1 ≤ G) (hrho : N.rho ≤ G),
    ∃ N' : LNN.FNNRep d L,
      N'.toFun = N.toFun ∧ N'.width ≤ N.width ∧
        (∀ l : ℕ, l ≤ L → N'.ssnpLayer l ≤ G ^ (1 / ((L : ℝ) + 1))) := by
  /- @proof-region region.target-node.session.c888c63cd28d8255 begin -/
  classical
  intro d L hL N G hG hrho
  set B : ℝ := G ^ (1 / ((L : ℝ) + 1)) with hB
  have hBpos : 0 < B := Real.rpow_pos_of_pos (by linarith) _
  have key : ∀ (c s : ℕ → ℝ), s 0 = 1 → (∀ l : ℕ, s (l + 1) = s l * c l) →
      (∀ l : ℕ, l ≤ L + 1 → 0 < s l) → (∀ l : ℕ, l ≤ L → 0 < c l) → s (L + 1) = 1 →
      ∃ N' : FNNRep d L, N'.toFun = N.toFun ∧ N'.width ≤ N.width ∧
        ∀ l : ℕ, l ≤ L → N'.ssnpLayer l ≤ c l * N.ssnpLayer l := by
    intro c s hs0 hss hs_pos hc_pos hsL
    let N' : FNNRep d L :=
      { p := N.p, hp_pos := N.hp_pos, hp_zero := N.hp_zero, hp_last := N.hp_last,
        W := fun l => c l • N.W l, b := fun l i => s (l + 1) * N.b l i }
    have hWp : ∀ k : ℕ, ∀ (i : Fin (N.p (k + 1))) (j : Fin (N.p k)),
        N'.W k i j = c k * N.W k i j := by
      intro k i j
      show (c k • N.W k) i j = c k * N.W k i j
      simp
    have heval : ∀ (x : Fin (N.p 0) → ℝ) (l : ℕ), l ≤ L + 1 → ∀ i : Fin (N.p l),
        N'.evalAux x l i = s l * N.evalAux x l i := by
      intro x l
      induction l with
      | zero =>
          intro _ i
          show x i = s 0 * x i
          rw [hs0, one_mul]
      | succ k ih =>
          intro hk i
          have ihk : ∀ j : Fin (N.p k), N'.evalAux x k j = s k * N.evalAux x k j := ih (by omega)
          have hsk : 0 ≤ s k := le_of_lt (hs_pos k (by omega))
          have hterm : ∀ j : Fin (N.p k), N'.W k i j * max (N'.evalAux x k j) 0
              = s (k + 1) * (N.W k i j * max (N.evalAux x k j) 0) := by
            intro j
            have hm : max (N'.evalAux x k j) 0 = s k * max (N.evalAux x k j) 0 := by
              rw [ihk j]
              rcases le_total 0 (N.evalAux x k j) with h | h
              · rw [max_eq_left h, max_eq_left (mul_nonneg hsk h)]
              · rw [max_eq_right h, max_eq_right (by nlinarith : s k * N.evalAux x k j ≤ 0), mul_zero]
            rw [hWp k i j, hm, hss k]
            ring
          show (N'.W k).mulVec (fun j => max (N'.evalAux x k j) 0) i + N'.b k i
              = s (k + 1) * ((N.W k).mulVec (fun j => max (N.evalAux x k j) 0) i + N.b k i)
          rw [show N'.b k i = s (k + 1) * N.b k i from rfl]
          rw [show (N'.W k).mulVec (fun j => max (N'.evalAux x k j) 0) i
              = ∑ j, N'.W k i j * max (N'.evalAux x k j) 0 from rfl]
          rw [show (N.W k).mulVec (fun j => max (N.evalAux x k j) 0) i
              = ∑ j, N.W k i j * max (N.evalAux x k j) 0 from rfl]
          rw [Finset.sum_congr rfl (fun j _ => hterm j), mul_add, Finset.mul_sum]
    have htoFun : N'.toFun = N.toFun := by
      funext x
      show N'.evalAux (fun i => x (Fin.cast N'.hp_zero i)) (L + 1) (Fin.cast N'.hp_last.symm 0)
        = N.evalAux (fun i => x (Fin.cast N.hp_zero i)) (L + 1) (Fin.cast N.hp_last.symm 0)
      rw [show (fun i => x (Fin.cast N'.hp_zero i)) = (fun i => x (Fin.cast N.hp_zero i)) from rfl]
      rw [show N'.evalAux (fun i => x (Fin.cast N.hp_zero i)) (L + 1)
          = fun j => s (L + 1) * N.evalAux (fun i => x (Fin.cast N.hp_zero i)) (L + 1) j from
        funext (fun j => heval (fun i => x (Fin.cast N.hp_zero i)) (L + 1) le_rfl j)]
      simp [hsL]
    have hwidth : N'.width ≤ N.width := le_of_eq (show N'.width = N.width from rfl)
    have hbp : ∀ (l : ℕ) (i : Fin (N.p (l + 1))), N'.b l i = s (l + 1) * N.b l i :=
      fun l i => rfl
    have hidx : ∀ k : ℕ, k ≤ L → idxFamily (N'.W k) (N'.b k) = idxFamily (N.W k) (N.b k) := by
      intro k hk
      have hc : 0 < c k := hc_pos k hk
      have hs : 0 < s (k + 1) := hs_pos (k + 1) (by omega)
      apply Finset.ext
      intro I
      simp only [idxFamily, Finset.mem_filter, Finset.mem_univ, true_and, hWp, hbp]
      constructor
      · rintro h i hi j hj hij ⟨h1, h2⟩
        exact h i hi j hj hij ⟨fun k' => by rw [h1 k', mul_neg], by rw [h2, mul_neg]⟩
      · rintro h i hi j hj hij ⟨h1, h2⟩
        refine h i hi j hj hij ⟨fun k' => ?_, ?_⟩
        · exact mul_left_cancel₀ (ne_of_gt hc) (by rw [mul_neg]; exact h1 k')
        · exact mul_left_cancel₀ (ne_of_gt hs) (by rw [mul_neg]; exact h2)
    have hVFaux : ∀ l : ℕ, l ≤ L → N'.vertexFamAux l = N.vertexFamAux l := by
      intro l hl
      rcases Nat.eq_zero_or_pos l with h0 | hpos
      · subst h0
        rfl
      · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
        show idxFamily (N'.W k) (N'.b k) = idxFamily (N.W k) (N.b k)
        exact hidx k (by omega)
    have hVF : ∀ l : ℕ, l ≤ L + 1 → N'.vertexFam l = N.vertexFam l := by
      intro l hl
      by_cases h : l = L + 1
      · rw [show N'.vertexFam l = {Finset.univ} from by simp [vertexFam, h],
            show N.vertexFam l = {Finset.univ} from by simp [vertexFam, h]]
      · have hl' : l ≤ L := by omega
        rw [show N'.vertexFam l = N'.vertexFamAux l from by simp [vertexFam, h],
            show N.vertexFam l = N.vertexFamAux l from by simp [vertexFam, h]]
        exact hVFaux l hl'
    have hsubeq : ∀ k : ℕ, k ≤ L → ∀ (I : Finset (Fin (N.p (k + 1)))) (J : Finset (Fin (N.p k))),
        subOpNorm (N'.W k) I J = c k * subOpNorm (N.W k) I J := by
      intro k hk I J
      have hmat : (N'.W k).submatrix (fun i : ↥I => (i : Fin (N.p (k + 1))))
            (fun j : ↥J => (j : Fin (N.p k)))
          = c k • (N.W k).submatrix (fun i : ↥I => (i : Fin (N.p (k + 1))))
            (fun j : ↥J => (j : Fin (N.p k))) := by
        ext i j
        simp [Matrix.submatrix, hWp]
      rw [show subOpNorm (N'.W k) I J
            = ‖(Matrix.toEuclideanLin ((N'.W k).submatrix (fun i : ↥I => (i : Fin (N.p (k + 1))))
                (fun j : ↥J => (j : Fin (N.p k))))).toContinuousLinearMap‖ from rfl,
          show subOpNorm (N.W k) I J
            = ‖(Matrix.toEuclideanLin ((N.W k).submatrix (fun i : ↥I => (i : Fin (N.p (k + 1))))
                (fun j : ↥J => (j : Fin (N.p k))))).toContinuousLinearMap‖ from rfl]
      rw [hmat]
      have hclm : (Matrix.toEuclideanLin ((c k) • (N.W k).submatrix
              (fun i : ↥I => (i : Fin (N.p (k + 1)))) (fun j : ↥J => (j : Fin (N.p k))))).toContinuousLinearMap
          = c k • (Matrix.toEuclideanLin ((N.W k).submatrix
              (fun i : ↥I => (i : Fin (N.p (k + 1)))) (fun j : ↥J => (j : Fin (N.p k))))).toContinuousLinearMap := by
        simp only [map_smul]
      rw [hclm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_of_lt (hc_pos k hk))]
    have hssnp : ∀ l : ℕ, l ≤ L → N'.ssnpLayer l ≤ c l * N.ssnpLayer l := by
      intro l hl
      have hc : 0 ≤ c l := le_of_lt (hc_pos l hl)
      have hVF1 : N'.vertexFam (l + 1) = N.vertexFam (l + 1) := hVF (l + 1) (by omega)
      have hVF0 : N'.vertexFam l = N.vertexFam l := hVF l (by omega)
      have hSn : N.ssnpLayer l
          = sSup {r : ℝ | ∃ I ∈ N.vertexFam (l + 1), ∃ J ∈ N.vertexFam l,
              r = subOpNorm (N.W l) I J} := rfl
      have hSn' : N'.ssnpLayer l
          = sSup {r : ℝ | ∃ I ∈ N'.vertexFam (l + 1), ∃ J ∈ N'.vertexFam l,
              r = subOpNorm (N'.W l) I J} := rfl
      have h0 : 0 ≤ sSup {r : ℝ | ∃ I ∈ N.vertexFam (l + 1), ∃ J ∈ N.vertexFam l,
          r = subOpNorm (N.W l) I J} := by
        apply Real.sSup_nonneg
        rintro r ⟨I, -, J, -, rfl⟩
        exact norm_nonneg _
      by_cases hb : BddAbove {r : ℝ | ∃ I ∈ N.vertexFam (l + 1), ∃ J ∈ N.vertexFam l,
          r = subOpNorm (N.W l) I J}
      · rw [hSn', hSn]
        apply Real.sSup_le
        · rintro r ⟨I, hI, J, hJ, rfl⟩
          rw [hVF1] at hI
          rw [hVF0] at hJ
          rw [hsubeq l hl I J]
          exact mul_le_mul_of_nonneg_left
            (le_csSup hb ⟨I, hI, J, hJ, rfl⟩) hc
        · exact mul_nonneg hc h0
      · have hb' : ¬ BddAbove {r : ℝ | ∃ I ∈ N'.vertexFam (l + 1), ∃ J ∈ N'.vertexFam l,
            r = subOpNorm (N'.W l) I J} := by
          intro hb2
          obtain ⟨M, hM⟩ := hb2
          apply hb
          refine ⟨M / c l, ?_⟩
          rintro r ⟨I, hI, J, hJ, rfl⟩
          rw [← hVF1] at hI
          rw [← hVF0] at hJ
          have h2 : c l * subOpNorm (N.W l) I J ≤ M := by
            have hmem : subOpNorm (N'.W l) I J ≤ M := hM ⟨I, hI, J, hJ, rfl⟩
            rwa [← hsubeq l hl I J]
          have hcl : 0 < c l := hc_pos l hl
          by_contra hcon
          push_neg at hcon
          have h5 := mul_lt_mul_of_pos_right hcon hcl
          rw [div_mul_cancel₀ M (ne_of_gt hcl)] at h5
          linarith
        rw [hSn', hSn, Real.sSup_of_not_bddAbove hb', Real.sSup_of_not_bddAbove hb]
        simp
    exact ⟨N', htoFun, hwidth, hssnp⟩
  have hssnp_nn : ∀ (M : FNNRep d L) (l : ℕ), 0 ≤ M.ssnpLayer l := by
    intro M l
    apply Real.sSup_nonneg
    rintro r ⟨I, -, J, -, rfl⟩
    exact norm_nonneg _
  have hρnn : 0 ≤ N.rho := by
    show 0 ≤ ∏ l ∈ Finset.range (L + 1), N.ssnpLayer l
    exact Finset.prod_nonneg (fun l _ => hssnp_nn N l)
  by_cases hρ0 : N.rho = 0
  · obtain ⟨l₁, hl₁mem, hl₁⟩ : ∃ l₁ ∈ Finset.range (L + 1), N.ssnpLayer l₁ = 0 := by
      have hprod : (∏ l ∈ Finset.range (L + 1), N.ssnpLayer l) = 0 := by
        rw [← show N.rho = ∏ l ∈ Finset.range (L + 1), N.ssnpLayer l from rfl]
        exact hρ0
      simpa only [Finset.prod_eq_zero_iff] using hprod
    have hl₁lt : l₁ < L + 1 := Finset.mem_range.mp hl₁mem
    let c' : ℕ → ℝ := fun l =>
      if N.ssnpLayer l = 0 then 1 else if B ≤ N.ssnpLayer l then B / N.ssnpLayer l else 1
    have hc'pos : ∀ l, 0 < c' l := by
      intro l
      simp only [c']
      split_ifs with h1 h2
      · exact one_pos
      · exact div_pos hBpos (lt_of_le_of_ne (hssnp_nn N l) (Ne.symm h1))
      · exact one_pos
    have hc'le : ∀ l, c' l * N.ssnpLayer l ≤ B := by
      intro l
      simp only [c']
      split_ifs with h1 h2
      · simp only [h1, mul_zero]
        exact le_of_lt hBpos
      · rw [div_mul_cancel₀ B h1]
      · have hlt : N.ssnpLayer l < B := lt_of_not_ge h2
        rw [one_mul]
        exact le_of_lt hlt
    let A : ℝ := ∏ k ∈ Finset.range (L + 1), c' k
    have hApos : 0 < A := Finset.prod_pos (fun k _ => hc'pos k)
    let s : ℕ → ℝ := fun l => (∏ k ∈ Finset.range l, c' k) * (if l₁ < l then 1 / A else 1)
    let c : ℕ → ℝ := fun l => s (l + 1) / s l
    have hspos : ∀ l, 0 < s l := by
      intro l
      have h1 : 0 < ∏ k ∈ Finset.range l, c' k := Finset.prod_pos (fun k _ => hc'pos k)
      have h2 : 0 < (if l₁ < l then (1 : ℝ) / A else 1) := by
        split_ifs
        · exact div_pos one_pos hApos
        · exact one_pos
      exact mul_pos h1 h2
    have hs0 : s 0 = 1 := by
      simp only [s, Finset.range_zero, Finset.prod_empty, one_mul]
      rw [if_neg (by omega)]
    have hss : ∀ l, s (l + 1) = s l * c l := by
      intro l
      rw [show c l = s (l + 1) / s l from rfl, mul_comm (s l) (s (l + 1) / s l)]
      exact (div_mul_cancel₀ (s (l + 1)) (ne_of_gt (hspos l))).symm
    have hsL : s (L + 1) = 1 := by
      have h2 : (if l₁ < L + 1 then (1 : ℝ) / A else 1) = 1 / A := if_pos hl₁lt
      have h1 : (∏ k ∈ Finset.range (L + 1), c' k) = A := rfl
      show (∏ k ∈ Finset.range (L + 1), c' k) * (if l₁ < L + 1 then 1 / A else 1) = 1
      rw [h2, h1, mul_one_div, div_self (ne_of_gt hApos)]
    have hckey : ∀ l, l ≤ L → c l * N.ssnpLayer l ≤ B := by
      intro l hl
      by_cases hll : l = l₁
      · rw [hll, hl₁, mul_zero]
        exact le_of_lt hBpos
      · have hceq : c l = c' l := by
          have hif : (if l₁ < l + 1 then (1 : ℝ) / A else 1) = (if l₁ < l then (1 : ℝ) / A else 1) := by
            rcases lt_or_gt_of_ne (Ne.symm hll) with hlt | hlt
            · rw [if_pos (by omega), if_pos hlt]
            · rw [if_neg (by omega), if_neg (by omega)]
          have hP : (∏ k ∈ Finset.range l, c' k) ≠ 0 := ne_of_gt (Finset.prod_pos (fun k _ => hc'pos k))
          have hq : (if l₁ < l then (1 : ℝ) / A else 1) ≠ 0 := by
            split_ifs with h
            · exact ne_of_gt (div_pos one_pos hApos)
            · exact one_ne_zero
          show ((∏ k ∈ Finset.range (l + 1), c' k) * (if l₁ < l + 1 then (1 : ℝ) / A else 1)) /
              ((∏ k ∈ Finset.range l, c' k) * (if l₁ < l then (1 : ℝ) / A else 1)) = c' l
          rw [hif, Finset.prod_range_succ, div_eq_iff (mul_ne_zero hP hq)]
          ring
        rw [hceq]
        exact hc'le l
    obtain ⟨N', hN'fun, hN'w, hN'ssnp⟩ := key c s hs0 hss (fun l _ => hspos l)
      (fun l _ => div_pos (hspos (l + 1)) (hspos l)) hsL
    refine ⟨N', hN'fun, hN'w, fun l hl => ?_⟩
    calc N'.ssnpLayer l ≤ c l * N.ssnpLayer l := hN'ssnp l hl
      _ ≤ B := hckey l hl
      _ = G ^ (1 / ((L : ℝ) + 1)) := hB
  · have hρpos : 0 < N.rho := lt_of_le_of_ne hρnn (Ne.symm hρ0)
    have hκpos : ∀ l, l ≤ L → 0 < N.ssnpLayer l := by
      intro l hl
      rcases eq_or_lt_of_le (hssnp_nn N l) with h | h
      · exfalso
        have hz : N.rho = 0 := by
          show (∏ k ∈ Finset.range (L + 1), N.ssnpLayer k) = 0
          exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) h.symm
        exact hρ0 hz
      · exact h
    let K : ℝ := N.rho ^ (1 / ((L : ℝ) + 1))
    have hKpos : 0 < K := Real.rpow_pos_of_pos hρpos _
    have hKB : K ≤ B := by
      have h1 : K ≤ G ^ (1 / ((L : ℝ) + 1)) :=
        Real.rpow_le_rpow (le_of_lt hρpos) hrho (by positivity)
      rw [hB]
      exact h1
    let c : ℕ → ℝ := fun l => K / N.ssnpLayer l
    let s : ℕ → ℝ := fun l => ∏ k ∈ Finset.range l, c k
    have hs0 : s 0 = 1 := by
      simp only [s, Finset.range_zero, Finset.prod_empty]
    have hss : ∀ l, s (l + 1) = s l * c l := by
      intro l
      simp only [s, Finset.prod_range_succ]
    have hspos : ∀ l, l ≤ L + 1 → 0 < s l := by
      intro l hl
      exact Finset.prod_pos (fun k hk => div_pos hKpos (hκpos k (by
        have := Finset.mem_range.mp hk
        omega)))
    have hcpos : ∀ l, l ≤ L → 0 < c l := fun l hl => div_pos hKpos (hκpos l hl)
    have hsL : s (L + 1) = 1 := by
      have hKpow : K ^ (L + 1) = N.rho := by
        have h1 : K ^ ((L + 1 : ℕ) : ℝ) = N.rho := by
          show (N.rho ^ (1 / ((L : ℝ) + 1))) ^ ((L + 1 : ℕ) : ℝ) = N.rho
          rw [← Real.rpow_mul (le_of_lt hρpos)]
          rw [show 1 / ((L : ℝ) + 1) * ((L + 1 : ℕ) : ℝ) = 1 by
            push_cast
            field_simp, Real.rpow_one]
        rwa [Real.rpow_natCast] at h1
      have hprod : (∏ k ∈ Finset.range (L + 1), c k) = K ^ (L + 1) / N.rho := by
        simp only [c, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
        rw [show N.rho = ∏ x ∈ Finset.range (L + 1), N.ssnpLayer x from rfl]
      show (∏ k ∈ Finset.range (L + 1), c k) = 1
      rw [hprod, hKpow, div_self (ne_of_gt hρpos)]
    have hckey : ∀ l, l ≤ L → c l * N.ssnpLayer l ≤ B := by
      intro l hl
      have h1 : c l * N.ssnpLayer l = K := by
        simp only [c]
        exact div_mul_cancel₀ K (ne_of_gt (hκpos l hl))
      rw [h1]
      exact hKB
    obtain ⟨N', hN'fun, hN'w, hN'ssnp⟩ := key c s hs0 hss hspos hcpos hsL
    refine ⟨N', hN'fun, hN'w, fun l hl => ?_⟩
    calc N'.ssnpLayer l ≤ c l * N.ssnpLayer l := hN'ssnp l hl
      _ ≤ B := hckey l hl
      _ = G ^ (1 / ((L : ℝ) + 1)) := hB
  /- @proof-region region.target-node.session.c888c63cd28d8255 end -/

end Statlib.Imported

