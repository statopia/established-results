import Lean
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Vocabulary
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Base
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.ProvedNodes.Node_1545343046_065d0c35_59bf3619
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.ProvedNodes.Node_1681576105_271d3629_79f12496
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.ExternalNodes.Node_db4d645b77957b8d955d

namespace PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

set_option autoImplicit false in
theorem clique_full_moment_bound_e6e75340 : ∀ (m k : ℕ) (mu : ℝ)
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) (hmu : 0 < mu)
    (hAC : cliqueAlternative m k mu ≪ cliqueNull m),
    (∫⁻ y : CliqueObs m, ENNReal.ofReal (cliqueLikelihoodRatio m k mu y ^ (2 : ℕ))
      ∂(cliqueNull m)) ≤
      ENNReal.ofReal (Real.exp
        (((k : ℝ) ^ (3 : ℕ) / (2 * (m : ℝ) ^ (2 : ℕ))) *
          (Real.exp (mu ^ (2 : ℕ) * (k : ℝ)) - 1))) := by
  /- @proof-region region.target-node.session.daa02fd19fe6d165 begin -/
  classical
  intro m k mu hm hk hkm hmu hAC
  let S (p : Equiv.Perm (Fin m)) : Set (CliqueEdge m) :=
    {e | cliquePlantedEdge k p e}
  let V (p : Equiv.Perm (Fin m)) : Finset (Fin m) :=
    Finset.univ.filter (fun i => (p i).val < k)
  let nu := PMF.uniformOfFintype (Equiv.Perm (Fin m))
  have hfull := (statopia_math_node_1545343046_065d0c35 m S nu mu hmu hAC).1
  change (∫⁻ y : CliqueObs m, ENNReal.ofReal (cliqueLikelihoodRatio m k mu y ^ (2 : ℕ))
    ∂(cliqueNull m)) = ENNReal.ofReal (∑ p : Equiv.Perm (Fin m),
      ∑ q : Equiv.Perm (Fin m), (nu p).toReal * (nu q).toReal *
      Real.exp (mu ^ 2 * ((S p ∩ S q).ncard : ℝ))) at hfull
  rw [hfull]
  apply ENNReal.ofReal_le_ofReal
  have hcard (n : ℕ) (W : Finset (Fin n)) :
      ((Finset.univ.filter (fun e : CliqueEdge n => e.val.1 ∈ W ∧ e.val.2 ∈ W)).card : ℝ) =
        (W.card : ℝ) * ((W.card : ℝ) - 1) / 2 := by
    let A := W.offDiag.filter (fun x => x.1 < x.2)
    let B := W.offDiag.filter (fun x => ¬ x.1 < x.2)
    have hA (x : Fin n × Fin n) : x ∈ A ↔ x.1 ∈ W ∧ x.2 ∈ W ∧ x.1 < x.2 := by
      simp only [A, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hx, hy, _⟩, h⟩
        exact ⟨hx, hy, h⟩
      · rintro ⟨hx, hy, h⟩
        exact ⟨⟨hx, hy, ne_of_lt h⟩, h⟩
    have hB (x : Fin n × Fin n) : x ∈ B ↔ x.1 ∈ W ∧ x.2 ∈ W ∧ x.2 < x.1 := by
      simp only [B, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hx, hy, hn⟩, h⟩
        exact ⟨hx, hy, lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn)⟩
      · rintro ⟨hx, hy, h⟩
        exact ⟨⟨hx, hy, ne_of_gt h⟩, not_lt_of_gt h⟩
    have hab : A.card = B.card := by
      apply Finset.card_bij (fun x _ => x.swap)
      · intro x hx
        obtain ⟨h₁, h₂, hh⟩ := (hA x).mp hx
        exact (hB x.swap).mpr ⟨h₂, h₁, hh⟩
      · intro x hx y hy h
        simpa only [Prod.swap_swap] using congrArg Prod.swap h
      · intro x hx
        obtain ⟨h₁, h₂, hh⟩ := (hB x).mp hx
        exact ⟨x.swap, (hA x.swap).mpr ⟨h₂, h₁, hh⟩, Prod.swap_swap x⟩
    have hsum : A.card + A.card = W.card * W.card - W.card := by
      calc
        A.card + A.card = A.card + B.card := congrArg (A.card + ·) hab
        _ = W.offDiag.card := Finset.card_filter_add_card_filter_not
          (s := W.offDiag) (fun x : Fin n × Fin n => x.1 < x.2)
        _ = _ := Finset.offDiag_card W
    let F := Finset.univ.filter (fun e : CliqueEdge n => e.val.1 ∈ W ∧ e.val.2 ∈ W)
    have hmem (e : CliqueEdge n) : e ∈ F ↔ e.val.1 ∈ W ∧ e.val.2 ∈ W := by simp [F]
    have hc : F.card = A.card := by
      apply Finset.card_bij (fun e _ => e.val)
      · intro e he
        obtain ⟨h₁, h₂⟩ := (hmem e).mp he
        exact (hA e.val).mpr ⟨h₁, h₂, e.property⟩
      · intro e he e' he' h
        exact Subtype.ext h
      · intro x hx
        obtain ⟨h₁, h₂, hh⟩ := (hA x).mp hx
        exact ⟨⟨x, hh⟩, (hmem ⟨x, hh⟩).mpr ⟨h₁, h₂⟩, rfl⟩
    have hr := congrArg (fun n : ℕ => (n : ℝ)) hsum
    push_cast [Nat.cast_sub (Nat.le_mul_self W.card)] at hr
    change (F.card : ℝ) = _
    rw [hc]
    linarith only [hr]
  have hedge (p q : Equiv.Perm (Fin m)) : ((S p ∩ S q).ncard : ℝ) =
      (((V p ∩ V q).card : ℝ) * (((V p ∩ V q).card : ℝ) - 1)) / 2 := by
    let W := V p ∩ V q
    have he : S p ∩ S q = ↑(Finset.univ.filter
        (fun e : CliqueEdge m => e.val.1 ∈ W ∧ e.val.2 ∈ W)) := by
      ext e
      simp only [S, W, V, Set.mem_inter_iff, Set.mem_setOf_eq, cliquePlantedEdge,
        Finset.mem_coe, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [he, Set.ncard_coe_finset]
    exact hcard m W
  let f (x : ℝ) := Real.exp (mu ^ 2 * (x * (x - 1) / 2))
  have hf : ConvexOn ℝ (Set.Icc (0 : ℝ) (k : ℝ)) f := by
    let g (x : ℝ) := mu ^ 2 * (x * (x - 1) / 2)
    have hg : ConvexOn ℝ (Set.Icc (0 : ℝ) (k : ℝ)) g := by
      refine ⟨convex_Icc _ _, ?_⟩
      intro x hx y hy a b ha hb hab
      change g (a * x + b * y) ≤ a * g x + b * g y
      have hdiff : a * g x + b * g y - g (a * x + b * y) =
          mu ^ 2 * a * b * (x - y) ^ 2 / 2 := by
        dsimp [g]
        rw [show b = 1 - a by linarith]
        ring
      have hn : 0 ≤ mu ^ 2 * a * b * (x - y) ^ 2 / 2 := by positivity
      linarith only [hdiff, hn]
    refine ⟨hg.1, ?_⟩
    intro x hx y hy a b ha hb hab
    exact (Real.exp_le_exp.mpr (hg.2 hx hy ha hb hab)).trans
      (convexOn_exp.2 (Set.mem_univ (g x)) (Set.mem_univ (g y)) ha hb hab)
  simp_rw [hedge]
  have ho := clique_overlap_convex_order_271d3629 m k hk hkm f hf
  let p : NNReal := (k : NNReal) / (m : NNReal)
  let b := PMF.bernoulli p
    (div_le_one_of_le₀ (show (k : NNReal) ≤ (m : NNReal) by exact_mod_cast hkm) (zero_le _))
  refine le_trans ho ?_
  change (∑ bits : Fin k → Bool, (∏ i : Fin k, (b (bits i)).toReal) *
    f ((∑ i : Fin k, if bits i then 1 else 0 : ℕ) : ℝ)) ≤ _
  let M : Measure Bool := b.toMeasure
  have hint {I : Type} [DecidableEq I] [Fintype I] (G : (I → Bool) → ℝ) :
      (∫ x, G x ∂Measure.pi (fun _ : I => M)) =
        ∑ x : I → Bool, (∏ i : I, (b (x i)).toReal) * G x := by
    rw [integral_fintype G (MemLp.of_discrete (p := (1 : ENNReal)) |>.integrable le_rfl)]
    simp only [Measure.real, Measure.pi_singleton, M, PMF.toMeasure_apply_singleton,
      measurableSet_singleton, ENNReal.toReal_prod, smul_eq_mul]
  refine le_trans (le_of_eq (hint (fun bits : Fin k → Bool => f ((∑ i : Fin k,
    if bits i then 1 else 0 : ℕ) : ℝ))).symm) ?_
  have hrhs : 1 ≤ Real.exp (((k : ℝ)^3 / (2 * (m : ℝ)^2)) *
      (Real.exp (mu^2 * (k : ℝ)) - 1)) := by
    have he : 1 ≤ Real.exp (mu^2 * (k : ℝ)) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      positivity
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr he))
  by_cases hk1 : k = 1
  · subst k
    have hconst (bits : Fin 1 → Bool) : f ((∑ i : Fin 1,
        if bits i then 1 else 0 : ℕ) : ℝ) = 1 := by
      rw [Fin.sum_univ_one]
      cases hbit : bits 0 <;> simp [f, hbit]
    simpa only [hconst, integral_const, probReal_univ, one_smul] using hrhs
  have hk2 : 2 ≤ k := by omega
  let d : ℝ := (k : ℝ) - 1
  have hd : 1 ≤ d := by
    dsimp [d]
    have := (show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2)
    linarith
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
  let T (e : CliqueEdge k) : Finset (Fin k) := {e.val.1, e.val.2}
  have hT (e : CliqueEdge k) : (T e).Nonempty := ⟨e.val.1, by simp [T]⟩
  have hcover (i : Fin k) : (∑ e ∈ Finset.univ.filter (fun e : CliqueEdge k => i ∈ T e),
      (1 : ℝ) / d) = 1 := by
    let C := Finset.univ.filter (fun e : CliqueEdge k => i ∈ T e)
    have hC (e : CliqueEdge k) : e ∈ C ↔ i = e.val.1 ∨ i = e.val.2 := by simp [C, T]
    let other (e : CliqueEdge k) := if i = e.val.1 then e.val.2 else e.val.1
    have hc : C.card = (Finset.univ.erase i).card := by
      apply Finset.card_bij (fun e _ => other e)
      · intro e he
        have hne := ne_of_lt e.property
        rcases (hC e).mp he with h | h
        · simp [other, h, Ne.symm hne]
        · have hi : i ≠ e.val.1 := h ▸ Ne.symm hne
          rw [Finset.mem_erase]
          have hh : other e = e.val.1 := if_neg hi
          exact ⟨by rwa [hh, h], Finset.mem_univ _⟩
      · intro e he e' he' hh
        have h₁ := e.property
        have h₂ := e'.property
        have hor (a : CliqueEdge k) (ha : a ∈ C) :
            (i = a.val.1 ∧ other a = a.val.2) ∨
              (i = a.val.2 ∧ other a = a.val.1) := by
          rcases (hC a).mp ha with h | h
          · exact Or.inl ⟨h, if_pos h⟩
          · have hn : i ≠ a.val.1 := h ▸ ne_of_gt a.property
            exact Or.inr ⟨h, if_neg hn⟩
        apply Subtype.ext
        apply Prod.ext <;> change _ = _
        all_goals
          rcases hor e he with ⟨h, hj⟩ | ⟨h, hj⟩ <;>
            rcases hor e' he' with ⟨h', hj'⟩ | ⟨h', hj'⟩ <;> order
      · intro j hj
        have hn := (Finset.mem_erase.mp hj).1
        rcases lt_or_gt_of_ne hn with h | h
        · exact ⟨⟨(j, i), h⟩, (hC _).mpr (Or.inr rfl), by simp [other, Ne.symm hn]⟩
        · exact ⟨⟨(i, j), h⟩, (hC _).mpr (Or.inl rfl), by simp [other]⟩
    change (∑ e ∈ C, (1 : ℝ) / d) = 1
    rw [Finset.sum_const, nsmul_eq_mul, hc, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_sub hk, Nat.cast_one]
    change d * (1 / d) = 1
    field_simp
  let iL (e : CliqueEdge k) : {i : Fin k // i ∈ T e} := ⟨e.val.1, by simp [T]⟩
  let iR (e : CliqueEdge k) : {i : Fin k // i ∈ T e} := ⟨e.val.2, by simp [T]⟩
  let F (e : CliqueEdge k) (z : {i : Fin k // i ∈ T e} → Bool) : ℝ :=
    Real.exp (mu ^ 2 * (if z (iL e) = true ∧ z (iR e) = true then 1 else 0))
  have hpos (e : CliqueEdge k) (z : {i : Fin k // i ∈ T e} → Bool) : 0 < F e z :=
    Real.exp_pos _
  have hprod (x : Fin k → Bool) :
      (∏ e : CliqueEdge k, |F e (fun i => x i.val)|) =
        f ((∑ i : Fin k, if x i then 1 else 0 : ℕ) : ℝ) := by
    let W := Finset.univ.filter (fun i : Fin k => x i = true)
    have hW : W.card = ∑ i : Fin k, if x i then 1 else 0 := Finset.card_filter _ _
    simp only [abs_of_pos (hpos _ _)]
    change (∏ e : CliqueEdge k, Real.exp (mu ^ 2 *
      (if x e.val.1 = true ∧ x e.val.2 = true then 1 else 0))) = _
    rw [← Real.exp_sum, ← Finset.mul_sum, ← hW]
    have hcount := hcard k W
    rw [Finset.card_filter] at hcount
    push_cast at hcount
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hcount
    dsimp only [f]
    rw [hcount]
  have hfin := (ext_finner_s_inequality_finner_1992_theorem_2_1_db4d645b
    (fun _ : Fin k => M) T hT (fun _ => d) (fun _ => hd) hcover F
    (fun _ => MemLp.of_discrete)).2
  simp_rw [hprod] at hfin
  refine le_trans hfin ?_
  let r : ℝ := (p : ℝ)
  have hp : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hkm) (zero_le _)
  have hbT : (b true).toReal = r := by
    simp only [b, PMF.bernoulli_apply, ENNReal.coe_toReal]
    rfl
  have hbF : (b false).toReal = 1 - r := by
    simp only [b, PMF.bernoulli_apply, ENNReal.coe_toReal]
    exact NNReal.coe_sub hp
  let u : ℝ := r ^ 2 * (Real.exp (mu ^ 2 * d) - 1)
  have hu : 0 ≤ u := by
    have he : 1 ≤ Real.exp (mu ^ 2 * d) := by
      calc
        1 = Real.exp 0 := Real.exp_zero.symm
        _ ≤ _ := Real.exp_le_exp.mpr (mul_nonneg (sq_nonneg _) hd0.le)
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr he)
  have hpair (e : CliqueEdge k) :
      (∫ z, Real.rpow |F e z| d ∂Measure.pi (fun _ : {i : Fin k // i ∈ T e} => M)) =
        1 + u := by
    let I := {i : Fin k // i ∈ T e}
    have hne : iR e ≠ iL e := fun h => (ne_of_gt e.property) (congrArg Subtype.val h)
    have hi (i : I) : i = iL e ∨ i = iR e := by
      have hm' := i.property
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm'
      exact hm'.imp Subtype.ext Subtype.ext
    let E : Bool ≃ I := Equiv.ofBijective (fun bit => if bit then iL e else iR e) (by
      constructor
      · intro a c h
        cases a <;> cases c <;> simp_all only [Bool.false_eq_true, ↓reduceIte, hne, Ne.symm hne]
      · intro i
        rcases hi i with h | h
        · exact ⟨true, h.symm⟩
        · exact ⟨false, h.symm⟩)
    let D : (I → Bool) ≃ Bool × Bool :=
      { toFun := fun z => (z (iL e), z (iR e))
        invFun := fun w i => if i = iL e then w.1 else w.2
        left_inv := by
          intro z
          funext i
          rcases hi i with h | h
          · simp [h]
          · simp [h, hne]
        right_inv := by
          intro w
          simp [hne] }
    have hweight (z : I → Bool) : (∏ i : I, (b (z i)).toReal) =
        (b (z (iL e))).toReal * (b (z (iR e))).toReal := by
      calc
        _ = ∏ t : Bool, (b (z (E t))).toReal :=
          (Fintype.prod_equiv E _ _ (fun _ => rfl)).symm
        _ = _ := Fintype.prod_bool _
    rw [hint]
    simp only [abs_of_pos (hpos _ _)]
    let G (w : Bool × Bool) := (b w.1).toReal * (b w.2).toReal *
      Real.rpow (Real.exp (mu ^ 2 * (if w.1 = true ∧ w.2 = true then 1 else 0))) d
    calc
      _ = ∑ w : Bool × Bool, G w := by
        apply Fintype.sum_equiv D
        intro z
        change (∏ i : I, (b (z i)).toReal) * Real.rpow (F e z) d = G (D z)
        rw [hweight]
        rfl
      _ = 1 + u := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, G, hbT, hbF, and_self, Bool.false_eq_true, and_false,
          false_and, ↓reduceIte, mul_one, mul_zero, Real.exp_zero]
        change r * r * Real.exp (mu ^ 2) ^ d + r * (1 - r) * (1 : ℝ) ^ d +
          ((1 - r) * r * (1 : ℝ) ^ d + (1 - r) * (1 - r) * (1 : ℝ) ^ d) = _
        rw [← Real.exp_mul, Real.one_rpow]
        dsimp [u]
        ring
  simp_rw [hpair]
  have hbound : (1 + u) ^ (1 / d) ≤ Real.exp (u / d) := by
    calc
      (1 + u) ^ (1 / d) ≤ Real.exp u ^ (1 / d) :=
        Real.rpow_le_rpow (by linarith) (by linarith only [Real.add_one_le_exp u])
          (by positivity)
      _ = Real.exp (u / d) := by rw [← Real.exp_mul, mul_one_div]
  have hJ : ((Finset.univ : Finset (CliqueEdge k)).card : ℝ) = (k : ℝ) * d / 2 := by
    have h := hcard k Finset.univ
    rw [Finset.filter_true_of_mem (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)] at h
    simpa only [Finset.card_univ, Fintype.card_fin, d] using h
  calc
    _ ≤ ∏ _e : CliqueEdge k, Real.exp (u / d) :=
      Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg (by linarith) _) (fun _ _ => hbound)
    _ = Real.exp ((k : ℝ) / 2 * u) := by
      rw [← Real.exp_sum, Finset.sum_const, nsmul_eq_mul, hJ]
      congr 1
      field_simp
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have he : Real.exp (mu ^ 2 * d) ≤ Real.exp (mu ^ 2 * (k : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp [d]; linarith) (sq_nonneg _))
      have hr : r = (k : ℝ) / (m : ℝ) := by simp [r, p, NNReal.coe_div]
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      calc
        (k : ℝ) / 2 * u ≤ (k : ℝ) / 2 * (r ^ 2 * (Real.exp (mu ^ 2 * (k : ℝ)) - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_right he _) (sq_nonneg _))
            (by positivity)
        _ = _ := by
          rw [hr]
          field_simp
  /- @proof-region region.target-node.session.daa02fd19fe6d165 end -/

end

end Statlib.Imported

