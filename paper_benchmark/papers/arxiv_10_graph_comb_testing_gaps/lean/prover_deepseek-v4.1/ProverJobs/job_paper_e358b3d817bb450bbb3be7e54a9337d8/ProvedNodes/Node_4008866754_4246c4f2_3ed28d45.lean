import Lean
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Vocabulary
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Base
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.ExternalNodes.Node_db4d645b77957b8d955d

namespace PaperProofTasks.job_paper_e358b3d817bb450bbb3be7e54a9337d8

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem binomial_exp_pair_bound_4246c4f2 : ∀ (k m : ℕ) (μ : ℝ) (hk : 2 ≤ k) (hkm : k ≤ m),
    (∑ b ∈ Finset.range (k + 1),
      (Nat.choose k b : ℝ) * ((k : ℝ) / (m : ℝ)) ^ b *
        (1 - (k : ℝ) / (m : ℝ)) ^ (k - b) *
        Real.exp (μ ^ 2 * ((b : ℝ) * ((b : ℝ) - 1) / 2))) ≤
      Real.exp (((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
        (Real.exp ((k : ℝ) * μ ^ 2) - 1)) := by
  /- @proof-region region.target-node.session.2216ba58b4f71520 begin -/
  intro k m μ hk hkm
  let q : ℝ := (k : ℝ) / (m : ℝ)
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have hm0r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hq0 : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (by positivity) hm0r.le
  have hkmr : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
  have hq1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one hm0r]
    exact hkmr
  have h1q0 : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  let ν : Measure Bool :=
    ENNReal.ofReal q • Measure.dirac true +
      ENNReal.ofReal (1 - q) • Measure.dirac false
  have hν_true : ν {true} = ENNReal.ofReal q := by
    simp [ν, Measure.add_apply, Measure.dirac_apply, Set.indicator]
  have hν_false : ν {false} = ENNReal.ofReal (1 - q) := by
    simp [ν, Measure.add_apply, Measure.dirac_apply, Set.indicator]
  have hν_univ : ν Set.univ = 1 := by
    dsimp [ν]
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add hq0 h1q0]
    norm_num
  haveI : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hν_real : ∀ b : Bool, (ν {b}).toReal = if b then q else 1 - q := by
    intro b
    cases b
    · simp [hν_false, ENNReal.toReal_ofReal h1q0]
    · simp [hν_true, ENNReal.toReal_ofReal hq0]
  let T : (Fin k × Fin k) → Finset (Fin k) := fun j => {j.1, j.2}
  let P : (Fin k × Fin k) → ℝ := fun _ => ((2 * k - 1 : ℕ) : ℝ)
  have hT : ∀ j : Fin k × Fin k, (T j).Nonempty := by
    intro j
    exact ⟨j.1, by simp [T]⟩
  have hcard (i : Fin k) :
      (Finset.univ.filter (fun j : Fin k × Fin k =>
        i ∈ ({j.1, j.2} : Finset (Fin k)))).card = 2 * k - 1 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin k,
        (∑ b : Fin k,
          if i ∈ ({a, b} : Finset (Fin k)) then (1 : ℕ) else 0) =
          if a = i then k else 1 := by
      intro a
      by_cases ha : a = i
      · subst a
        simp
      · have hcond : ∀ b : Fin k,
            (if i ∈ ({a, b} : Finset (Fin k)) then (1 : ℕ) else 0) =
              if i = b then 1 else 0 := by
          intro b
          simp [ha, Ne.symm ha]
        simp_rw [hcond]
        rw [if_neg ha]
        have hsum := Finset.sum_ite_eq (Finset.univ : Finset (Fin k)) i
          (fun _ : Fin k => (1 : ℕ))
        simpa using hsum
    simp_rw [hinner]
    have hsplit :
        (∑ a : Fin k, (if a = i then (k : ℕ) else 1)) =
          (∑ _a : Fin k, (1 : ℕ)) +
            ∑ a : Fin k, (if a = i then (k : ℕ) - 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _ha
      by_cases h : a = i
      · simp only [h, if_true]
        omega
      · simp [h]
    rw [hsplit]
    have hdiag := Finset.sum_ite_eq (Finset.univ : Finset (Fin k)) i
      (fun _ : Fin k => (k : ℕ) - 1)
    have hsum1 : (∑ _a : Fin k, (1 : ℕ)) = k := by simp
    rw [hsum1]
    rw [show (∑ a : Fin k, if a = i then (k : ℕ) - 1 else 0) = k - 1 by
      simpa using hdiag]
    omega
  have hp : ∀ j : Fin k × Fin k, (1 : ℝ) ≤ P j := by
    intro j
    dsimp [P]
    exact_mod_cast (by omega : 1 ≤ 2 * k - 1)
  have hinc : ∀ i : Fin k,
      ∑ j ∈ Finset.univ.filter (fun j : Fin k × Fin k => i ∈ T j),
        (P j)⁻¹ = 1 := by
    intro i
    have hsumconst :
        (∑ j ∈ Finset.univ.filter (fun j : Fin k × Fin k => i ∈ T j),
          (P j)⁻¹) =
          ((Finset.univ.filter (fun j : Fin k × Fin k => i ∈ T j)).card : ℝ) *
            (((2 * k - 1 : ℕ) : ℝ)⁻¹) := by
      simp [P, Finset.sum_const, nsmul_eq_mul]
    rw [hsumconst]
    have hcardT :
        (Finset.univ.filter (fun j : Fin k × Fin k => i ∈ T j)).card =
          2 * k - 1 := by
      simpa [T] using hcard i
    rw [hcardT]
    have hN0 : (((2 * k - 1 : ℕ) : ℝ)) ≠ 0 := by
      exact_mod_cast (by omega : 2 * k - 1 ≠ 0)
    exact mul_inv_cancel₀ hN0
  let f : (j : Fin k × Fin k) →
      (∀ i : {i : Fin k // i ∈ T j}, Bool) → ℝ :=
    fun j y =>
      if j.1 = j.2 then 1
      else Real.exp ((μ ^ 2 / 2) *
        (if y ⟨j.1, by simp [T]⟩ then (1 : ℝ) else 0) *
        (if y ⟨j.2, by simp [T]⟩ then (1 : ℝ) else 0))
  let I : (Fin k × Fin k) → ENNReal := fun j =>
    ∫⁻ y, ENNReal.ofReal (|f j y| ^ P j)
      ∂(Measure.pi (fun i : {i : Fin k // i ∈ T j} => ν))
  have hmeas : ∀ j : Fin k × Fin k,
      AEMeasurable (f j)
        (Measure.pi (fun i : {i : Fin k // i ∈ T j} => ν)) := by
    intro j
    exact (measurable_of_finite (f j)).aemeasurable
  have hfinite : ∀ j : Fin k × Fin k, I j < ⊤ := by
    intro j
    dsimp [I]
    rw [MeasureTheory.lintegral_fintype]
    rw [ENNReal.sum_lt_top]
    intro y _hy
    apply ENNReal.mul_lt_top
    · exact ENNReal.ofReal_lt_top
    · rw [Measure.pi_singleton]
      apply ENNReal.prod_lt_top
      intro i _hi
      cases hb : y i
      · simpa [hb, hν_false] using (ENNReal.ofReal_lt_top (r := 1 - q))
      · simpa [hb, hν_true] using (ENNReal.ofReal_lt_top (r := q))
  have hI_toReal : ∀ j : Fin k × Fin k, (I j).toReal =
      if j.1 = j.2 then 1
      else 1 + q ^ 2 * (Real.exp ((P j) * (μ ^ 2 / 2)) - 1) := by
    intro j
    by_cases hj : j.1 = j.2
    · rw [if_pos hj]
      have hf1 : ∀ y : (∀ i : {i : Fin k // i ∈ T j}, Bool), f j y = 1 := by
        intro y
        simp [f, hj]
      have hI1 : I j = 1 := by
        have hfun : (fun y : (∀ i : {i : Fin k // i ∈ T j}, Bool) =>
            ENNReal.ofReal (|f j y| ^ P j)) = fun _ => 1 := by
          funext y
          simp [hf1 y]
        dsimp [I]
        rw [hfun]
        simp only [MeasureTheory.lintegral_const, one_mul]
        have hpi : (Measure.pi (fun _ : {i : Fin k // i ∈ T j} => ν)) Set.univ = 1 := by
          have h := MeasureTheory.Measure.pi_pi
            (fun _ : {i : Fin k // i ∈ T j} => ν) (fun _ => Set.univ)
          simpa [hν_univ] using h
        exact hpi
      rw [hI1]
      simp
    · rw [if_neg hj]
      let ea : {i : Fin k // i ∈ T j} := ⟨j.1, by simp [T]⟩
      let eb : {i : Fin k // i ∈ T j} := ⟨j.2, by simp [T]⟩
      have heab : ea ≠ eb := by
        intro h
        exact hj (congrArg Subtype.val h)
      let e : (∀ i : {i : Fin k // i ∈ T j}, Bool) ≃ Bool × Bool := {
        toFun := fun y => (y ea, y eb)
        invFun := fun z => fun i => if i.val = j.1 then z.1 else z.2
        left_inv := by
          intro y
          funext i
          by_cases h : i.val = j.1
          · have hieq : i = ea := Subtype.ext (by simpa [ea] using h)
            rw [hieq]
            simp [ea]
          · have hmem : i.val = j.1 ∨ i.val = j.2 := by
              have hp := i.property
              dsimp [T] at hp
              simpa only [Finset.mem_insert, Finset.mem_singleton] using hp
            have hib : i.val = j.2 := by
              rcases hmem with h1 | h2
              · exact False.elim (h h1)
              · exact h2
            have hieq : i = eb := Subtype.ext (by simpa [eb] using hib)
            rw [hieq]
            simp [eb, Ne.symm hj]
        right_inv := by
          intro z
          rcases z with ⟨u, v⟩
          simp [ea, eb, Ne.symm hj]
      }
      have hmass : ∀ y : (∀ i : {i : Fin k // i ∈ T j}, Bool),
          (Measure.pi (fun _ : {i : Fin k // i ∈ T j} => ν)) {y} =
            ν {y ea} * ν {y eb} := by
        intro y
        rw [Measure.pi_singleton]
        refine Fintype.prod_eq_mul ea eb heab ?_
        intro x hx
        exfalso
        have hmem : x.val = j.1 ∨ x.val = j.2 := by
          have hp := x.property
          dsimp [T] at hp
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hp
        rcases hmem with h | h
        · exact hx.1 (Subtype.ext (by simpa [ea] using h))
        · exact hx.2 (Subtype.ext (by simpa [eb] using h))
      have hea_val : ∀ z : Bool × Bool, (e.symm z) ea = z.1 := by
        intro z
        rcases z with ⟨u, v⟩
        simp [e, ea]
      have heb_val : ∀ z : Bool × Bool, (e.symm z) eb = z.2 := by
        intro z
        rcases z with ⟨u, v⟩
        simp [e, eb, Ne.symm hj]
      have hI_sum : I j =
          ∑ z : Bool × Bool,
            ENNReal.ofReal (|f j (e.symm z)| ^ P j) *
              (ν {z.1} * ν {z.2}) := by
        dsimp [I]
        rw [MeasureTheory.lintegral_fintype]
        calc
          ∑ y : (∀ i : {i : Fin k // i ∈ T j}, Bool),
              ENNReal.ofReal (|f j y| ^ P j) *
                (Measure.pi (fun _ : {i : Fin k // i ∈ T j} => ν)) {y}
              = ∑ z : Bool × Bool,
                  ENNReal.ofReal (|f j (e.symm z)| ^ P j) *
                    (Measure.pi (fun _ : {i : Fin k // i ∈ T j} => ν))
                      {e.symm z} := by
                refine Fintype.sum_equiv e
                  (fun y => ENNReal.ofReal (|f j y| ^ P j) *
                    (Measure.pi (fun _ : {i : Fin k // i ∈ T j} => ν)) {y})
                  (fun z => ENNReal.ofReal (|f j (e.symm z)| ^ P j) *
                    (Measure.pi (fun _ : {i : Fin k // i ∈ T j} => ν))
                      {e.symm z}) ?_
                intro y
                simp only [Equiv.symm_apply_apply]
          _ = ∑ z : Bool × Bool,
                ENNReal.ofReal (|f j (e.symm z)| ^ P j) *
                  (ν {z.1} * ν {z.2}) := by
                apply Finset.sum_congr rfl
                intro z _hz
                rw [hmass, hea_val z, heb_val z]
      have hν_real : ∀ b : Bool, (ν {b}).toReal = if b then q else 1 - q := by
        intro b
        cases b
        · simp [hν_false, ENNReal.toReal_ofReal h1q0]
        · simp [hν_true, ENNReal.toReal_ofReal hq0]
      have hν_single_lt : ∀ b : Bool, ν {b} < ⊤ := by
        intro b
        cases b
        · simpa [hν_false] using (ENNReal.ofReal_lt_top (r := 1 - q))
        · simpa [hν_true] using (ENNReal.ofReal_lt_top (r := q))
      have hA_nonneg :
          ∀ y : (∀ i : {i : Fin k // i ∈ T j}, Bool),
            0 ≤ |f j y| ^ P j := by
        intro y
        exact Real.rpow_nonneg (abs_nonneg _) _
      have hterm_lt : ∀ z : Bool × Bool,
          ENNReal.ofReal (|f j (e.symm z)| ^ P j) *
            (ν {z.1} * ν {z.2}) < ⊤ := by
        intro z
        apply ENNReal.mul_lt_top
        · exact ENNReal.ofReal_lt_top
        · exact ENNReal.mul_lt_top (hν_single_lt z.1) (hν_single_lt z.2)
      have hterm_real : ∀ z : Bool × Bool,
          (ENNReal.ofReal (|f j (e.symm z)| ^ P j) *
              (ν {z.1} * ν {z.2})).toReal =
            |f j (e.symm z)| ^ P j *
              ((if z.1 then q else 1 - q) * (if z.2 then q else 1 - q)) := by
        intro z
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (hA_nonneg (e.symm z)), hν_real z.1, hν_real z.2]
      rw [hI_sum]
      rw [ENNReal.toReal_sum (fun z _hz => (ne_of_lt (hterm_lt z)))]
      simp_rw [hterm_real]
      have h_exp_rpow : ∀ z r : ℝ, Real.exp z ^ r = Real.exp (z * r) := by
        intro z r
        rw [Real.rpow_def_of_pos (Real.exp_pos z), Real.log_exp]
      have hA_val : ∀ u v : Bool,
          |f j (e.symm (u, v))| ^ P j =
            if u = true ∧ v = true then
              Real.exp ((μ ^ 2 / 2) * P j)
            else 1 := by
        intro u v
        cases u <;> cases v <;>
          simp [f, hj, ea, eb, hea_val, heb_val, h_exp_rpow]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      simp only [hA_val]
      norm_num
      rw [mul_comm (μ ^ 2 / 2) (P j)]
      ring
  have hcard_off :
      (Finset.univ.filter (fun j : Fin k × Fin k => j.1 ≠ j.2)).card =
        k * (k - 1) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hsum_b (a : Fin k) :
        (∑ b : Fin k, if a = b then (1 : ℕ) else 0) = 1 := by
      have h := Finset.sum_ite_eq (Finset.univ : Finset (Fin k)) a
        (fun _ : Fin k => (1 : ℕ))
      simpa using h
    have hsum_all : (∑ _b : Fin k, (1 : ℕ)) = k := by simp
    have hinner (a : Fin k) :
        (∑ b : Fin k, if a ≠ b then (1 : ℕ) else 0) = k - 1 := by
      have hjoin : ∀ b : Fin k,
          (if a ≠ b then (1 : ℕ) else 0) +
            (if a = b then (1 : ℕ) else 0) = 1 := by
        intro b
        by_cases h : a = b <;> simp [h]
      have hadd :
          (∑ b : Fin k, if a ≠ b then (1 : ℕ) else 0) +
            (∑ b : Fin k, if a = b then (1 : ℕ) else 0) = k := by
        calc
          (∑ b : Fin k, if a ≠ b then (1 : ℕ) else 0) +
              (∑ b : Fin k, if a = b then (1 : ℕ) else 0)
              = ∑ b : Fin k,
                  ((if a ≠ b then (1 : ℕ) else 0) +
                    (if a = b then (1 : ℕ) else 0)) := by
                rw [Finset.sum_add_distrib]
          _ = ∑ _b : Fin k, (1 : ℕ) := by
                apply Finset.sum_congr rfl
                intro b _hb
                exact hjoin b
          _ = k := hsum_all
      have hb := hsum_b a
      omega
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [nsmul_eq_mul]
  have hFin := ext_finner_product_measure_inequality_finner_1992_db4d645b
    (I := Fin k) (J := Fin k × Fin k) T hT P hp hinc
    (fun _ : Fin k => Bool) (fun _ : Fin k => ν) f hmeas hfinite
  let L : ENNReal := ∫⁻ x : Fin k → Bool,
    ENNReal.ofReal (∏ j : Fin k × Fin k,
      |f j (fun i : {i : Fin k // i ∈ T j} => x i.1)|)
    ∂(Measure.pi (fun _ : Fin k => ν))
  have hL_le : L ≤
      ∏ j : Fin k × Fin k, (I j) ^ ((1 : ℝ) / P j) := hFin.2
  let bOf : (Fin k → Bool) → ℝ := fun x =>
    ((Finset.univ.filter (fun i : Fin k => x i)).card : ℝ)
  have hF : ∀ x : Fin k → Bool,
      (∏ j : Fin k × Fin k,
        |f j (fun i : {i : Fin k // i ∈ T j} => x i.1)|) =
      Real.exp (μ ^ 2 * (bOf x * (bOf x - 1) / 2)) := by
    intro x
    let xi : Fin k → ℝ := fun i => if x i then 1 else 0
    have hxi_sum : (∑ i : Fin k, xi i) = bOf x := by
      have h := Finset.sum_boole (R := ℝ) (fun i : Fin k => x i) Finset.univ
      simpa [bOf, xi] using h
    have hfactor : ∀ j : Fin k × Fin k,
        |f j (fun i : {i : Fin k // i ∈ T j} => x i.1)| =
          if j.1 = j.2 then 1
          else Real.exp ((μ ^ 2 / 2) * xi j.1 * xi j.2) := by
      intro j
      by_cases hj : j.1 = j.2
      · dsimp [f]
        rw [if_pos hj]
        simp
      · dsimp [f]
        rw [if_neg hj, abs_of_pos (Real.exp_pos _)]
    have hpair :
        (∑ j ∈ Finset.univ.filter (fun j : Fin k × Fin k => j.1 ≠ j.2),
          xi j.1 * xi j.2) =
        (∑ i : Fin k, xi i) * (∑ i : Fin k, xi i) -
          ∑ i : Fin k, xi i := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hterm : ∀ a b : Fin k,
          (if a ≠ b then xi a * xi b else (0 : ℝ)) =
            xi a * xi b - (if a = b then xi a * xi b else 0) := by
        intro a b
        by_cases h : a = b <;> simp [h]
      simp_rw [hterm]
      have hdiag : ∀ a : Fin k,
          (∑ b : Fin k, if a = b then xi a * xi b else (0 : ℝ)) = xi a := by
        intro a
        have h := Finset.sum_ite_eq (Finset.univ : Finset (Fin k)) a
          (fun b : Fin k => xi a * xi b)
        have hxa : xi a * xi a = xi a := by
          dsimp [xi]
          by_cases hh : x a <;> simp [hh]
        simpa [hxa] using h
      calc
        (∑ a : Fin k, ∑ b : Fin k,
            (xi a * xi b - (if a = b then xi a * xi b else (0 : ℝ))))
            = ∑ a : Fin k,
                ((∑ b : Fin k, xi a * xi b) -
                  ∑ b : Fin k, (if a = b then xi a * xi b else (0 : ℝ))) := by
                apply Finset.sum_congr rfl
                intro a _ha
                rw [Finset.sum_sub_distrib]
        _ = ∑ a : Fin k, (xi a * (∑ b : Fin k, xi b) - xi a) := by
                apply Finset.sum_congr rfl
                intro a _ha
                rw [hdiag a, ← Finset.mul_sum]
        _ = (∑ a : Fin k, xi a) * (∑ b : Fin k, xi b) -
              ∑ a : Fin k, xi a := by
                rw [Finset.sum_sub_distrib, Finset.sum_mul]
    have hprod :
        (∏ j : Fin k × Fin k,
          |f j (fun i : {i : Fin k // i ∈ T j} => x i.1)|) =
        ∏ j : Fin k × Fin k,
          if j.1 = j.2 then (1 : ℝ)
          else Real.exp ((μ ^ 2 / 2) * xi j.1 * xi j.2) := by
      apply Finset.prod_congr rfl
      intro j _hj
      exact hfactor j
    calc
      (∏ j : Fin k × Fin k,
        |f j (fun i : {i : Fin k // i ∈ T j} => x i.1)|)
          = ∏ j : Fin k × Fin k,
              if j.1 = j.2 then (1 : ℝ)
              else Real.exp ((μ ^ 2 / 2) * xi j.1 * xi j.2) := hprod
      _ = (∏ j ∈ Finset.univ.filter (fun j : Fin k × Fin k => j.1 = j.2),
              (1 : ℝ)) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin k × Fin k => ¬ j.1 = j.2),
              Real.exp ((μ ^ 2 / 2) * xi j.1 * xi j.2) := by
            rw [Finset.prod_ite]
      _ = ∏ j ∈ Finset.univ.filter (fun j : Fin k × Fin k => j.1 ≠ j.2),
            Real.exp ((μ ^ 2 / 2) * xi j.1 * xi j.2) := by
            rw [Finset.prod_const_one, one_mul]
      _ = Real.exp
            (∑ j ∈ Finset.univ.filter (fun j : Fin k × Fin k => j.1 ≠ j.2),
              (μ ^ 2 / 2) * xi j.1 * xi j.2) := by
            rw [Real.exp_sum]
      _ = Real.exp (μ ^ 2 * (bOf x * (bOf x - 1) / 2)) := by
            congr 1
            calc
              (∑ j ∈ Finset.univ.filter (fun j : Fin k × Fin k => j.1 ≠ j.2),
                  (μ ^ 2 / 2) * xi j.1 * xi j.2)
                  = ∑ j ∈ Finset.univ.filter (fun j : Fin k × Fin k => j.1 ≠ j.2),
                      (μ ^ 2 / 2) * (xi j.1 * xi j.2) := by
                    apply Finset.sum_congr rfl
                    intro j _hj
                    ring
              _ = (μ ^ 2 / 2) *
                    ∑ j ∈ Finset.univ.filter (fun j : Fin k × Fin k => j.1 ≠ j.2),
                      xi j.1 * xi j.2 := by
                    rw [Finset.mul_sum]
              _ = (μ ^ 2 / 2) *
                    ((∑ i : Fin k, xi i) * (∑ i : Fin k, xi i) -
                      ∑ i : Fin k, xi i) := by
                    rw [hpair]
              _ = μ ^ 2 * (bOf x * (bOf x - 1) / 2) := by
                    rw [hxi_sum]
                    ring
  have hL_toReal :
      L.toReal =
        ∑ x : Fin k → Bool,
          Real.exp (μ ^ 2 * (bOf x * (bOf x - 1) / 2)) *
            ∏ i : Fin k, (if x i then q else 1 - q) := by
    let Fx : (Fin k → Bool) → ℝ := fun x =>
      ∏ j : Fin k × Fin k,
        |f j (fun i : {i : Fin k // i ∈ T j} => x i.1)|
    have hFx_nonneg : ∀ x : Fin k → Bool, 0 ≤ Fx x := by
      intro x
      exact Finset.prod_nonneg (fun j _hj => abs_nonneg _)
    have hpi_single_lt : ∀ x : Fin k → Bool,
        (Measure.pi (fun _ : Fin k => ν)) {x} < ⊤ := by
      intro x
      rw [Measure.pi_singleton]
      apply ENNReal.prod_lt_top
      intro i _hi
      cases hb : x i
      · simpa [hb, hν_false] using (ENNReal.ofReal_lt_top (r := 1 - q))
      · simpa [hb, hν_true] using (ENNReal.ofReal_lt_top (r := q))
    have hterm_lt : ∀ x : Fin k → Bool,
        ENNReal.ofReal (Fx x) *
          (Measure.pi (fun _ : Fin k => ν)) {x} < ⊤ := by
      intro x
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hpi_single_lt x)
    have hmeasure_real : ∀ x : Fin k → Bool,
        ((Measure.pi (fun _ : Fin k => ν)) {x}).toReal =
          ∏ i : Fin k, (if x i then q else 1 - q) := by
      intro x
      rw [Measure.pi_singleton, ENNReal.toReal_prod]
      apply Finset.prod_congr rfl
      intro i _hi
      exact hν_real (x i)
    have hterm_real : ∀ x : Fin k → Bool,
        (ENNReal.ofReal (Fx x) *
            (Measure.pi (fun _ : Fin k => ν)) {x}).toReal =
          Fx x * ∏ i : Fin k, (if x i then q else 1 - q) := by
      intro x
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hFx_nonneg x),
        hmeasure_real x]
    dsimp [L]
    rw [MeasureTheory.lintegral_fintype]
    rw [ENNReal.toReal_sum (fun x _hx => (ne_of_lt (hterm_lt x)))]
    simp_rw [hterm_real]
    simp_rw [show Fx = (fun x : Fin k → Bool =>
        ∏ j : Fin k × Fin k,
          |f j (fun i : {i : Fin k // i ∈ T j} => x i.1)|) by rfl]
    simp_rw [hF]
  let eSub : (Fin k → Bool) ≃ Finset (Fin k) := {
    toFun := fun x => Finset.univ.filter (fun i : Fin k => x i)
    invFun := fun s => fun i : Fin k => decide (i ∈ s)
    left_inv := by
      intro x
      funext i
      simp
    right_inv := by
      intro s
      ext i
      simp
  }
  have hb_sub : ∀ s : Finset (Fin k), bOf (eSub.symm s) = (s.card : ℝ) := by
    intro s
    dsimp [bOf, eSub]
    simp
  have hweight : ∀ s : Finset (Fin k),
      (∏ i : Fin k, (if (eSub.symm s) i then q else 1 - q)) =
        q ^ s.card * (1 - q) ^ (k - s.card) := by
    intro s
    have hcond : ∀ i : Fin k,
        (if (eSub.symm s) i then q else 1 - q) =
          if i ∈ s then q else 1 - q := by
      intro i
      simp [eSub]
    simp_rw [hcond]
    rw [Finset.prod_ite]
    rw [Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun i : Fin k => i ∈ s)) = s := by
      ext i
      simp
    have hcardc :
        (Finset.univ.filter (fun i : Fin k => ¬ i ∈ s)).card =
          k - s.card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k))) (p := fun i : Fin k => i ∈ s)
      have h1c :
          (Finset.univ.filter (fun i : Fin k => i ∈ s)).card = s.card := by
        rw [h1]
      have h2 : (Finset.univ : Finset (Fin k)).card = k := by simp
      omega
    rw [h1, hcardc]
  have hsum_sub :
      (∑ x : Fin k → Bool,
        Real.exp (μ ^ 2 * (bOf x * (bOf x - 1) / 2)) *
          ∏ i : Fin k, (if x i then q else 1 - q)) =
      ∑ s : Finset (Fin k),
        Real.exp (μ ^ 2 *
            (((s.card : ℝ) * ((s.card : ℝ) - 1)) / 2)) *
          (q ^ s.card * (1 - q) ^ (k - s.card)) := by
    refine (Fintype.sum_equiv eSub.symm
      (fun s : Finset (Fin k) =>
        Real.exp (μ ^ 2 *
            (((s.card : ℝ) * ((s.card : ℝ) - 1)) / 2)) *
          (q ^ s.card * (1 - q) ^ (k - s.card)))
      (fun x : Fin k → Bool =>
        Real.exp (μ ^ 2 * (bOf x * (bOf x - 1) / 2)) *
          ∏ i : Fin k, (if x i then q else 1 - q)) ?_).symm
    intro s
    dsimp only
    rw [hb_sub s, hweight s]
  have hL_target : L.toReal =
      ∑ b ∈ Finset.range (k + 1),
        (Nat.choose k b : ℝ) * q ^ b * (1 - q) ^ (k - b) *
          Real.exp (μ ^ 2 * (((b : ℝ) * ((b : ℝ) - 1)) / 2)) := by
    rw [hL_toReal, hsum_sub]
    rw [← Finset.powerset_univ (α := Fin k), Finset.sum_powerset]
    simp only [Finset.card_univ, Fintype.card_fin]
    apply Finset.sum_congr rfl
    intro b _hb
    let g : ℕ → ℝ := fun n =>
      Real.exp (μ ^ 2 * (((n : ℝ) * ((n : ℝ) - 1)) / 2)) *
        (q ^ n * (1 - q) ^ (k - n))
    change (∑ t ∈ Finset.powersetCard b (Finset.univ : Finset (Fin k)),
        g t.card) =
      (Nat.choose k b : ℝ) * q ^ b * (1 - q) ^ (k - b) *
        Real.exp (μ ^ 2 * (((b : ℝ) * ((b : ℝ) - 1)) / 2))
    rw [Finset.sum_powersetCard]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [nsmul_eq_mul]
    dsimp [g]
    ring
  have hL_eq : L = ENNReal.ofReal L.toReal :=
    (ENNReal.ofReal_toReal (ne_of_lt hFin.1)).symm
  let r0 : ℝ := ((2 * k - 1 : ℕ) : ℝ)
  let t : ℝ := μ ^ 2
  let A0 : ℝ := 1 + q ^ 2 * (Real.exp (r0 * (t / 2)) - 1)
  let B : ℝ := A0 ^ ((1 : ℝ) / r0)
  let N : ℕ := k * (k - 1)
  let Et : ℝ := ((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
    (Real.exp ((k : ℝ) * t) - 1)
  have hNreal : (N : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    dsimp [N]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  have hr0_val : r0 = 2 * (k : ℝ) - 1 := by
    dsimp [r0]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    push_cast
    ring
  have hr0_pos : 0 < r0 := by
    rw [hr0_val]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have ht0 : 0 ≤ t := by
    dsimp [t]
    positivity
  have hx_nonneg : 0 ≤ q ^ 2 * (Real.exp (r0 * (t / 2)) - 1) := by
    have harg : 0 ≤ r0 * (t / 2) :=
      mul_nonneg hr0_pos.le (div_nonneg ht0 (by norm_num))
    have h1 := Real.one_le_exp harg
    exact mul_nonneg (sq_nonneg q) (by linarith)
  have hA0_pos : 0 < A0 := by
    dsimp [A0]
    linarith
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact Real.rpow_nonneg hA0_pos.le _
  have hlog_le : Real.log A0 ≤ q ^ 2 * (Real.exp (r0 * (t / 2)) - 1) := by
    have h := Real.log_le_sub_one_of_pos hA0_pos
    dsimp [A0] at h ⊢
    linarith
  have hB_le : B ≤
      Real.exp ((q ^ 2 * (Real.exp (r0 * (t / 2)) - 1)) / r0) := by
    have hinv_nonneg : 0 ≤ (1 : ℝ) / r0 := by positivity
    calc
      B = Real.exp (Real.log A0 * (1 / r0)) := by
            dsimp [B]
            rw [Real.rpow_def_of_pos hA0_pos]
      _ ≤ Real.exp
            ((q ^ 2 * (Real.exp (r0 * (t / 2)) - 1)) * (1 / r0)) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_right hlog_le hinv_nonneg
      _ = Real.exp ((q ^ 2 * (Real.exp (r0 * (t / 2)) - 1)) / r0) := by
            congr 1
            ring
  have hratio : (N : ℝ) / r0 ≤ (k : ℝ) / 2 := by
    rw [div_le_iff₀ hr0_pos, hNreal, hr0_val]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have harg_le : r0 * (t / 2) ≤ (k : ℝ) * t := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [hr0_pos, ht0, hr0_val]
  have hexp_diff_le :
      Real.exp (r0 * (t / 2)) - 1 ≤ Real.exp ((k : ℝ) * t) - 1 := by
    have h := Real.exp_le_exp.mpr harg_le
    linarith
  have hx_le :
      q ^ 2 * (Real.exp (r0 * (t / 2)) - 1) ≤
        q ^ 2 * (Real.exp ((k : ℝ) * t) - 1) :=
    mul_le_mul_of_nonneg_left hexp_diff_le (sq_nonneg q)
  have hExpBound :
      (N : ℝ) * ((q ^ 2 * (Real.exp (r0 * (t / 2)) - 1)) / r0) ≤ Et := by
    calc
      (N : ℝ) * ((q ^ 2 * (Real.exp (r0 * (t / 2)) - 1)) / r0)
          = ((N : ℝ) / r0) *
              (q ^ 2 * (Real.exp (r0 * (t / 2)) - 1)) := by ring
      _ ≤ ((k : ℝ) / 2) * (q ^ 2 * (Real.exp ((k : ℝ) * t) - 1)) := by
            exact mul_le_mul hratio hx_le hx_nonneg (by positivity)
      _ = Et := by
            dsimp [Et]
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hq_sq : ((k : ℝ) / 2) * q ^ 2 =
                (k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) := by
              dsimp [q]
              field_simp [hm0r.ne']
            calc
              ((k : ℝ) / 2) *
                    (q ^ 2 * (Real.exp ((k : ℝ) * t) - 1))
                  = (((k : ℝ) / 2) * q ^ 2) *
                      (Real.exp ((k : ℝ) * t) - 1) := by ring
              _ = ((k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) *
                    (Real.exp ((k : ℝ) * t) - 1) := by rw [hq_sq]
  have hBpow_bound : B ^ N ≤ Real.exp Et := by
    have h1 : B ^ N ≤
        (Real.exp ((q ^ 2 * (Real.exp (r0 * (t / 2)) - 1)) / r0)) ^ N :=
      pow_le_pow_left₀ hB_nonneg hB_le N
    have h2 :
        (Real.exp ((q ^ 2 * (Real.exp (r0 * (t / 2)) - 1)) / r0)) ^ N =
          Real.exp ((N : ℝ) *
            ((q ^ 2 * (Real.exp (r0 * (t / 2)) - 1)) / r0)) :=
      (Real.exp_nat_mul
        ((q ^ 2 * (Real.exp (r0 * (t / 2)) - 1)) / r0) N).symm
    calc
      B ^ N ≤ (Real.exp
          ((q ^ 2 * (Real.exp (r0 * (t / 2)) - 1)) / r0)) ^ N := h1
      _ = Real.exp ((N : ℝ) *
            ((q ^ 2 * (Real.exp (r0 * (t / 2)) - 1)) / r0)) := h2
      _ ≤ Real.exp Et := Real.exp_le_exp.mpr hExpBound
  have hIfac : ∀ j : Fin k × Fin k,
      (I j) ^ ((1 : ℝ) / P j) =
        if j.1 = j.2 then 1 else ENNReal.ofReal B := by
    intro j
    have hPj : P j = r0 := by rfl
    have hPpos : 0 < P j := by
      have h := hp j
      linarith
    have hinv_nonneg : 0 ≤ (1 : ℝ) / P j :=
      div_nonneg zero_le_one hPpos.le
    rw [← ENNReal.ofReal_toReal (ne_of_lt (hfinite j))]
    rw [hI_toReal j]
    by_cases hj : j.1 = j.2
    · simp only [if_pos hj]
      simp
    · simp only [if_neg hj]
      have harg : P j * (μ ^ 2 / 2) = r0 * (t / 2) := by
        dsimp [P, r0, t]
      rw [harg]
      change (ENNReal.ofReal A0) ^ ((1 : ℝ) / P j) = ENNReal.ofReal B
      rw [ENNReal.ofReal_rpow_of_nonneg hA0_pos.le hinv_nonneg]
  have hR_eq :
      (∏ j : Fin k × Fin k, (I j) ^ ((1 : ℝ) / P j)) =
        ENNReal.ofReal (B ^ N) := by
    simp_rw [hIfac]
    rw [Finset.prod_ite]
    rw [Finset.prod_const_one, one_mul]
    rw [Finset.prod_const]
    rw [hcard_off]
    dsimp [N]
    rw [← ENNReal.ofReal_pow hB_nonneg]
  have hR_bound :
      (∏ j : Fin k × Fin k, (I j) ^ ((1 : ℝ) / P j)) ≤
        ENNReal.ofReal (Real.exp Et) := by
    rw [hR_eq]
    rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos Et).le]
    exact hBpow_bound
  have hle_fin :
      ENNReal.ofReal L.toReal ≤ ENNReal.ofReal (Real.exp Et) := by
    calc
      ENNReal.ofReal L.toReal = L := hL_eq.symm
      _ ≤ ∏ j : Fin k × Fin k, (I j) ^ ((1 : ℝ) / P j) := hL_le
      _ ≤ ENNReal.ofReal (Real.exp Et) := hR_bound
  rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos Et).le] at hle_fin
  rw [hL_target] at hle_fin
  simpa [Et, t] using hle_fin
  /- @proof-region region.target-node.session.2216ba58b4f71520 end -/

end Statlib.Imported

