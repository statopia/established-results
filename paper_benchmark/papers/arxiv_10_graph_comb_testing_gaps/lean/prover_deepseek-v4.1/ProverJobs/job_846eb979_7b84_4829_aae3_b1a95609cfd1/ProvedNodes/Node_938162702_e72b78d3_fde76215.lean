import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_3801745194_c3fe33ea_a61e2458
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_8eb6bebf45e6453b9238

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem comp_upper_outlier_average_e72b78d3 : ∀ (k : ℕ → ℕ)
    (hk_poly : PositivePolynomialOrder k)
    (hk_le : ∀ᶠ m in atTop, k m ≤ m)
    (μ : ℕ → ℝ)
    (hmu_pos : ∀ m, 0 < μ m)
    (hmu_gg : PolyGG μ (muComp k)),
    ∃ Δ : ∀ m, (Edge m → ℝ) → ℝ,
      IsTestSeq Δ ∧ PolyTimeSequence Δ ∧ StrongDetection k μ Δ := by
  /- @proof-region region.target-node.session.3fcb204495f12758 begin -/
  classical
  intro k hk_poly hk_le μ hmu_pos hmu_gg
  let Δ : ∀ m : ℕ, (Edge m → ℝ) → ℝ := fun m y =>
    let n_m : ℕ := Nat.choose m 2
    let delta_m : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
    let K_m : ℕ := Nat.choose (k m) 2
    let q_m : ℝ := (m : ℝ) / ((k m : ℝ) ^ 2)
    if 2 ≤ m ∧ 2 ≤ k m ∧ (1 : ℝ) ≤ q_m then
      if sSup (Set.range (fun e : Edge m => y e)) >
          Real.sqrt (2 * Real.log (2 * (n_m : ℝ) / delta_m)) then
        (1 : ℝ)
      else 0
    else if 2 ≤ m ∧ 2 ≤ k m then
      if (∑ e : Edge m, y e) > (μ m) * (K_m : ℝ) / 2 then
        (1 : ℝ)
      else 0
    else 0
  have hpoly : PolyTimeSequence Δ :=
    polytime_outlier_average_piecewise_c3fe33ea k μ
  have hvc_card : ∀ (m : ℕ) (n : ℕ) (hn : n ≤ m) (π : Equiv.Perm (Fin m)),
      (Finset.univ.filter (fun i : Fin m => (π i).val < n)).card = n := by
    intro m n hn π
    have hsub : (Finset.univ.filter (fun i : Fin m => (π i).val < n)).card =
        Fintype.card {i : Fin m // (π i).val < n} := by
      simpa using (Fintype.card_subtype (p := fun i : Fin m => (π i).val < n)).symm
    rw [hsub]
    let e : {i : Fin m // (π i).val < n} ≃ Fin n :=
      { toFun := fun i => ⟨(π i.1).val, i.2⟩
        invFun := fun j => ⟨π.symm ⟨j.1, lt_of_lt_of_le j.2 hn⟩, by
          simp [j.2]⟩
        left_inv := by
          intro i
          ext j
          simp
        right_inv := by
          intro j
          ext
          simp }
    simpa using Fintype.card_congr e
  have hclique_card : ∀ (m n : ℕ) (hn : n ≤ m) (π : Equiv.Perm (Fin m)),
      (Finset.univ.filter (fun e : Edge m => e ∈ cliqueEdges m n π)).card =
        Nat.choose n 2 := by
    intro m n hn π
    let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (π i).val < n)
    let T : Finset (Sym2 (Fin m)) :=
      Finset.image (fun p : Fin m × Fin m => Sym2.mk p) S.offDiag
    have hScard : S.card = n := hvc_card m n hn π
    have hcard : (Finset.univ.filter (fun e : Edge m => e ∈ cliqueEdges m n π)).card = T.card := by
      refine Finset.card_bij
        (fun e _ => Sym2.mk (e.val.1, e.val.2)) ?_ ?_ ?_
      · intro e he
        have hecl : e ∈ cliqueEdges m n π := (Finset.mem_filter.mp he).2
        have hecl' : (π e.val.1).val < n ∧ (π e.val.2).val < n := by
          simpa [cliqueEdges, cliqueVertices] using hecl
        have h1S : e.val.1 ∈ S := by simp [S, hecl'.1]
        have h2S : e.val.2 ∈ S := by simp [S, hecl'.2]
        have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property
        exact Finset.mem_image.mpr
          ⟨(e.val.1, e.val.2), by simp [Finset.mem_offDiag, h1S, h2S, hne], rfl⟩
      · intro e1 _ e2 _ hEq
        have hEq' : Sym2.mk (e1.val.1, e1.val.2) = Sym2.mk (e2.val.1, e2.val.2) := hEq
        rcases Sym2.eq_iff.mp hEq' with h | h
        · apply Subtype.ext
          exact Prod.ext h.1 h.2
        · have hlt : e1.val.2 < e1.val.1 := by
            simpa [h.1, h.2] using e2.property
          exact (lt_asymm e1.property hlt).elim
      · intro b hb
        rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
        have hpS := Finset.mem_offDiag.mp hp
        have hp1S : p.1 ∈ S := hpS.1
        have hp2S : p.2 ∈ S := hpS.2.1
        have hpne : p.1 ≠ p.2 := hpS.2.2
        by_cases hord : p.1 < p.2
        · refine ⟨⟨p, hord⟩, ?_, rfl⟩
          simp [cliqueEdges, S] at hp1S hp2S ⊢
          exact ⟨hp1S, hp2S⟩
        · have hlt : p.2 < p.1 := lt_of_le_of_ne (le_of_not_gt hord) (Ne.symm hpne)
          refine ⟨⟨(p.2, p.1), hlt⟩, ?_, ?_⟩
          · simp [cliqueEdges, S] at hp1S hp2S ⊢
            exact ⟨hp2S, hp1S⟩
          · exact (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩))
    rw [hcard, show T.card = S.card.choose 2 by
      simpa [T] using Sym2.card_image_offDiag S, hScard]
  let cf : (m : ℕ) → (n : ℕ) → Equiv.Perm (Fin m) → Finset (Edge m) :=
    fun m n π => Finset.univ.filter (fun e : Edge m => e ∈ cliqueEdges m n π)
  let CC : (m : ℕ) → (n : ℕ) → Finset (Finset (Edge m)) :=
    fun m n => Finset.univ.filter (fun s : Finset (Edge m) => s.card = Nat.choose n 2)
  let fib : (m : ℕ) → (n : ℕ) → Finset (Edge m) → ℕ :=
    fun m n s => (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => cf m n π = s)).card
  let w : (m : ℕ) → (n : ℕ) → ↥(CC m n) → ℝ :=
    fun m n s => (fib m n s.1 : ℝ) / (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hw_sum : ∀ (m n : ℕ) (hn : n ≤ m), ∑ s : ↥(CC m n), w m n s = 1 := by
    intro m n hn
    let C := CC m n
    let N : ℕ := Fintype.card (Equiv.Perm (Fin m))
    have hmap : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), cf m n π ∈ C := by
      intro π _
      simp [C, CC, cf, hclique_card m n hn π]
    have hc := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (t := C) (f := cf m n) hmap
    have hc' : N = ∑ b ∈ C, fib m n b := by
      simpa [N, C, fib] using hc
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin m)⟩
      exact_mod_cast this
    have hreal : (N : ℝ) = ∑ b ∈ C, (fib m n b : ℝ) := by
      exact_mod_cast hc'
    have hsum_sub : (∑ s : ↥C, (fib m n s.1 : ℝ)) = ∑ b ∈ C, (fib m n b : ℝ) := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach C (fun b => (fib m n b : ℝ))
    have hcalc : ∑ s : ↥C, w m n s =
        (∑ s : ↥C, (fib m n s.1 : ℝ)) * (N : ℝ)⁻¹ := by
      simp [w, C, N, div_eq_mul_inv, Finset.sum_mul]
    rw [hcalc, hsum_sub, ← hreal]
    exact mul_inv_cancel₀ (ne_of_gt hNpos)
  have hcond_eq : ∀ (m n : ℕ) (a : ℝ) (π : Equiv.Perm (Fin m)),
      PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m a (cf m n π) =
        (conditionalMeasure m n a π : Measure (Edge m → ℝ)) := by
    intro m n a π
    simp only [cf, PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure,
      conditionalMeasure]
    congr 1
    funext e
    simp
  have hmixture_eq : ∀ (m n : ℕ) (hn : n ≤ m) (a : ℝ),
      PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.mixtureMeasure m a (CC m n) (w m n) =
        (mixtureMeasure m n a : Measure (Edge m → ℝ)) := by
    intro m n hn a
    let C := CC m n
    let N : ℕ := Fintype.card (Equiv.Perm (Fin m))
    have hNposN : 0 < N := Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin m)⟩
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNposN
    have hNposE : (0 : ENNReal) < (N : ENNReal) := by exact_mod_cast hNposN
    have hmap : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), cf m n π ∈ C := by
      intro π _
      simp [C, CC, cf, hclique_card m n hn π]
    have hgroup := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (t := C) (g := cf m n) hmap (fun π => (conditionalMeasure m n a π : Measure (Edge m → ℝ)))
    have hsum_sub_measure :
        (∑ s : ↥C, (fib m n s.1 : ENNReal) •
          PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m a s.1) =
        ∑ b ∈ C, (fib m n b : ENNReal) •
          PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m a b := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach C (fun b => (fib m n b : ENNReal) •
        PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m a b)
    have hfiber_sum : ∑ b ∈ C, (fib m n b : ENNReal) •
        PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m a b =
        ∑ π : Equiv.Perm (Fin m), (conditionalMeasure m n a π : Measure (Edge m → ℝ)) := by
      rw [← hgroup]
      refine Finset.sum_congr rfl ?_
      intro b hb
      have hrewrite : ∀ π ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => cf m n π = b)),
          (conditionalMeasure m n a π : Measure (Edge m → ℝ)) =
            PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m a b := by
        intro π hπ
        have hπeq : cf m n π = b := (Finset.mem_filter.mp hπ).2
        rw [← hπeq]
        exact (hcond_eq m n a π).symm
      exact (calc
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m) => cf m n π = b),
            (conditionalMeasure m n a π : Measure (Edge m → ℝ)) =
            ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m) => cf m n π = b),
              PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m a b := by
          exact Finset.sum_congr rfl hrewrite
        _ = (fib m n b) •
              PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m a b := by
          rw [Finset.sum_const]
        _ = (fib m n b : ENNReal) •
              PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m a b := by
          rw [Nat.cast_smul_eq_nsmul ENNReal]).symm
    unfold PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.mixtureMeasure mixtureMeasure
    change (∑ s : ↥C, ENNReal.ofReal ((fib m n s.1 : ℝ) / (N : ℝ)) •
        PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m a s.1) =
      (N : ENNReal)⁻¹ •
        ∑ π : Equiv.Perm (Fin m), (conditionalMeasure m n a π : Measure (Edge m → ℝ))
    calc
      (∑ s : ↥C, ENNReal.ofReal ((fib m n s.1 : ℝ) / (N : ℝ)) •
          PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m a s.1) =
          ∑ s : ↥C, (N : ENNReal)⁻¹ • ((fib m n s.1 : ENNReal) •
            PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m a s.1) := by
        refine Finset.sum_congr rfl ?_
        intro s hs
        rw [ENNReal.ofReal_div_of_pos hNposR]
        simp only [ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, smul_smul]
      _ = (N : ENNReal)⁻¹ •
          ∑ s : ↥C, (fib m n s.1 : ENNReal) •
            PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.conditionalMeasure m a s.1 := by
        rw [Finset.smul_sum]
      _ = (N : ENNReal)⁻¹ •
          ∑ π : Equiv.Perm (Fin m), (conditionalMeasure m n a π : Measure (Edge m → ℝ)) := by
        rw [hsum_sub_measure, hfiber_sum]
  have hdom : ∀ {a K : ℝ}, 0 < a → 0 < K →
      ∀ᶠ m : ℕ in atTop,
        K * Real.sqrt (Real.log ((m : ℝ) + 2)) ≤ (m : ℝ) ^ a := by
    intro a K ha hK
    let eps : ℝ := 1 / (K * Real.sqrt 2)
    have heps : 0 < eps := by positivity
    have hO := isLittleO_log_rpow_rpow_atTop (s := a / 2) (r := (1 / 2 : ℝ)) (by positivity)
    have hO_nat : (fun m : ℕ => Real.log (m : ℝ) ^ (1 / 2 : ℝ)) =o[atTop]
        fun m : ℕ => (m : ℝ) ^ (a / 2) :=
      hO.comp_tendsto tendsto_natCast_atTop_atTop
    have hbound := (Asymptotics.isLittleO_iff.mp hO_nat) heps
    filter_upwards [hbound, eventually_ge_atTop 2] with m hb hm
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
    have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    have hpow_nonneg : 0 ≤ Real.log (m : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg hlog_nonneg _
    have hmpow_nonneg : 0 ≤ (m : ℝ) ^ (a / 2) := Real.rpow_nonneg hmpos.le _
    simp only [Real.norm_eq_abs, abs_of_nonneg hpow_nonneg, abs_of_nonneg hmpow_nonneg] at hb
    have hsqrt_bound : Real.sqrt (Real.log (m : ℝ)) ≤ eps * (m : ℝ) ^ (a / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact hb
    have harg_le : (m : ℝ) + 2 ≤ (m : ℝ) ^ 2 := by nlinarith
    have hlog_le : Real.log ((m : ℝ) + 2) ≤ 2 * Real.log (m : ℝ) := by
      have h1 : Real.log ((m : ℝ) + 2) ≤ Real.log ((m : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) harg_le
      simpa [Real.log_pow] using h1
    have hsqrt_le : Real.sqrt (Real.log ((m : ℝ) + 2)) ≤
        Real.sqrt 2 * Real.sqrt (Real.log (m : ℝ)) := by
      calc
        Real.sqrt (Real.log ((m : ℝ) + 2)) ≤ Real.sqrt (2 * Real.log (m : ℝ)) :=
          Real.sqrt_le_sqrt hlog_le
        _ = Real.sqrt 2 * Real.sqrt (Real.log (m : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]
    have hsqrt2nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hKsqrt2pos : 0 < K * Real.sqrt 2 := by positivity
    have hcoeff : K * (Real.sqrt 2 * Real.sqrt (Real.log (m : ℝ))) ≤
        (m : ℝ) ^ (a / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_bound hKsqrt2pos.le
      have hepscancel : (K * Real.sqrt 2) * (eps * (m : ℝ) ^ (a / 2)) =
          (K * Real.sqrt 2) * ((1 / (K * Real.sqrt 2)) * (m : ℝ) ^ (a / 2)) := by
        rfl
      rw [hepscancel, ← mul_assoc, mul_one_div_cancel (ne_of_gt hKsqrt2pos), one_mul] at hmul
      simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
    have hexp : (m : ℝ) ^ (a / 2) ≤ (m : ℝ) ^ a :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    calc
      K * Real.sqrt (Real.log ((m : ℝ) + 2))
          ≤ K * (Real.sqrt 2 * Real.sqrt (Real.log (m : ℝ))) := by
            exact mul_le_mul_of_nonneg_left hsqrt_le hK.le
      _ ≤ (m : ℝ) ^ (a / 2) := hcoeff
      _ ≤ (m : ℝ) ^ a := hexp
  rcases hk_poly with ⟨α, hα, c₀, hc₀, hk_low⟩
  rcases hmu_gg with ⟨c, hc, Cpoly, hCpoly, hmu_low⟩
  have hkpow_tend : Tendsto (fun m : ℕ => (m : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hk_scaled_tend : Tendsto (fun m : ℕ => c₀ * (m : ℝ) ^ α) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc₀ hkpow_tend
  have hk_ge2_event : ∀ᶠ m : ℕ in atTop, 2 ≤ k m := by
    filter_upwards [hk_scaled_tend.eventually (eventually_ge_atTop (2 : ℝ)), hk_low] with m hscale hlow
    have hreal : (2 : ℝ) ≤ (k m : ℝ) := le_trans hscale hlow
    exact_mod_cast hreal
  have hbase : ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ 2 ≤ k m ∧ k m ≤ m := by
    filter_upwards [eventually_ge_atTop 2, hk_ge2_event, hk_le] with m hm hk hle
    exact ⟨hm, hk, hle⟩
  have hmu_lower : ∀ᶠ m : ℕ in atTop,
      (1 / Cpoly) * (m : ℝ) ^ c * muComp k m ≤ μ m := by
    filter_upwards [hmu_low, eventually_ge_atTop 1] with m hlow hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmcpos : 0 < (m : ℝ) ^ c := Real.rpow_pos_of_pos hmpos c
    have hfactorpos : 0 < Cpoly * (m : ℝ) ^ (-c) :=
      mul_pos hCpoly (Real.rpow_pos_of_pos hmpos (-c))
    have hmul := mul_le_mul_of_nonneg_right hlow (by positivity : 0 ≤ (m : ℝ) ^ c / Cpoly)
    have hrhs : (Cpoly * (m : ℝ) ^ (-c) * μ m) * ((m : ℝ) ^ c / Cpoly) = μ m := by
      have hmcne : (m : ℝ) ^ c ≠ 0 := ne_of_gt hmcpos
      rw [Real.rpow_neg hmpos.le c]
      field_simp [ne_of_gt hCpoly, hmcne]
    calc
      (1 / Cpoly) * (m : ℝ) ^ c * muComp k m =
          muComp k m * ((m : ℝ) ^ c / Cpoly) := by ring
      _ ≤ (Cpoly * (m : ℝ) ^ (-c) * μ m) * ((m : ℝ) ^ c / Cpoly) := hmul
      _ = μ m := hrhs
  have hnumEdges : ∀ m : ℕ,
      PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m =
        Nat.choose m 2 := by
    intro m
    unfold PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges
    change (Finset.univ : Finset (Edge m)).card = Nat.choose m 2
    have h := hclique_card m m le_rfl (Equiv.refl (Fin m))
    have hall : (Finset.univ.filter (fun e : Edge m => e ∈ cliqueEdges m m (Equiv.refl (Fin m)))) =
        (Finset.univ : Finset (Edge m)) := by
      ext e
      simp [cliqueEdges, cliqueVertices]
    rw [← hall]
    exact h
  have hout_bound : ∀ᶠ m : ℕ in atTop,
      Real.sqrt (2 * Real.log
          (2 * (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m : ℝ) /
            (1 / ((m : ℝ) + 1)))) +
        Real.sqrt (2 * Real.log (2 / (1 / ((m : ℝ) + 1)))) ≤
      (Real.sqrt 8 + 2) * Real.sqrt (Real.log ((m : ℝ) + 2)) := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    let M : ℝ := (m : ℝ)
    have hmR : (2 : ℝ) ≤ M := by
      dsimp [M]
      exact_mod_cast hm
    have hMpos : 0 < M := by linarith
    have hM1pos : 0 < M + 1 := by positivity
    have hM2pos : 0 < M + 2 := by positivity
    have hLnonneg : 0 ≤ Real.log (M + 2) := Real.log_nonneg (by linarith)
    have hchoose_nat : Nat.choose m 2 ≤ m ^ 2 := Nat.choose_le_pow m 2
    have hchooseR : (Nat.choose m 2 : ℝ) ≤ M ^ 2 := by
      dsimp [M]
      exact_mod_cast hchoose_nat
    let A1 : ℝ := 2 * (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m : ℝ) /
      (1 / (M + 1))
    let A2 : ℝ := 2 / (1 / (M + 1))
    have hA1eq : A1 = 2 * (Nat.choose m 2 : ℝ) * (M + 1) := by
      dsimp [A1]
      rw [hnumEdges]
      field_simp [ne_of_gt hM1pos]
    have hA1pos : 0 < A1 := by
      rw [hA1eq]
      have hcpos : (0 : ℝ) < (Nat.choose m 2 : ℝ) := by
        by_cases hchoose0 : Nat.choose m 2 = 0
        · have h2 : 2 ≤ m := hm
          have hle := Nat.choose_le_choose 2 (show 2 ≤ m from hm)
          have : Nat.choose 2 2 ≤ Nat.choose m 2 := hle
          simp at this
          omega
        · exact_mod_cast Nat.pos_of_ne_zero hchoose0
      positivity
    have hA1le_pow : A1 ≤ (M + 2) ^ 4 := by
      rw [hA1eq]
      have hMle : M ≤ M + 2 := by linarith
      have hM1le : M + 1 ≤ M + 2 := by linarith
      have hsq : M ^ 2 ≤ (M + 2) ^ 2 := pow_le_pow_left₀ hMpos.le hMle 2
      calc
        2 * (Nat.choose m 2 : ℝ) * (M + 1)
            ≤ 2 * M ^ 2 * (M + 1) := by nlinarith
        _ ≤ 2 * (M + 2) ^ 2 * (M + 2) := by gcongr
        _ = 2 * (M + 2) ^ 3 := by ring
        _ ≤ (M + 2) * (M + 2) ^ 3 := by
          have h2le : (2 : ℝ) ≤ M + 2 := by linarith
          exact mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = (M + 2) ^ 4 := by ring
    have hlogA1 : Real.log A1 ≤ 4 * Real.log (M + 2) := by
      have h1 := Real.log_le_log hA1pos hA1le_pow
      have hpowlog : Real.log ((M + 2) ^ 4) = 4 * Real.log (M + 2) := by
        rw [Real.log_pow]
        norm_num
      rwa [hpowlog] at h1
    have hA2eq : A2 = 2 * (M + 1) := by
      dsimp [A2]
      field_simp [ne_of_gt hM1pos]
    have hA2pos : 0 < A2 := by rw [hA2eq]; positivity
    have hA2le : A2 ≤ (M + 2) ^ 2 := by
      rw [hA2eq]
      nlinarith
    have hlogA2 : Real.log A2 ≤ 2 * Real.log (M + 2) := by
      have h1 := Real.log_le_log hA2pos hA2le
      have hpowlog : Real.log ((M + 2) ^ 2) = 2 * Real.log (M + 2) := by
        rw [Real.log_pow]
        norm_num
      rwa [hpowlog] at h1
    have hterm1 : Real.sqrt
        (2 * Real.log (2 * (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m : ℝ) /
          (1 / (M + 1)))) ≤ Real.sqrt 8 * Real.sqrt (Real.log (M + 2)) := by
      have harg : 2 * Real.log (2 * (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m : ℝ) /
          (1 / (M + 1))) ≤ 8 * Real.log (M + 2) := by
        change 2 * Real.log A1 ≤ 8 * Real.log (M + 2)
        linarith
      calc
        Real.sqrt (2 * Real.log (2 * (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m : ℝ) /
          (1 / (M + 1)))) ≤ Real.sqrt (8 * Real.log (M + 2)) := Real.sqrt_le_sqrt harg
        _ = Real.sqrt 8 * Real.sqrt (Real.log (M + 2)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have hterm2 : Real.sqrt (2 * Real.log (2 / (1 / (M + 1)))) ≤
        2 * Real.sqrt (Real.log (M + 2)) := by
      have harg : 2 * Real.log A2 ≤ 4 * Real.log (M + 2) := by linarith
      change Real.sqrt (2 * Real.log A2) ≤ 2 * Real.sqrt (Real.log (M + 2))
      calc
        Real.sqrt (2 * Real.log A2) ≤ Real.sqrt (4 * Real.log (M + 2)) := Real.sqrt_le_sqrt harg
        _ = Real.sqrt 4 * Real.sqrt (Real.log (M + 2)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        _ = 2 * Real.sqrt (Real.log (M + 2)) := by norm_num
    have hsum := add_le_add hterm1 hterm2
    dsimp [M] at hsum ⊢
    nlinarith
  have havg_bound : ∀ᶠ m : ℕ in atTop,
      Real.sqrt (8 * (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m : ℝ) /
          ((Nat.choose (k m) 2 : ℕ) : ℝ) ^ 2 *
        Real.log (2 / (1 / ((m : ℝ) + 1)))) ≤
      (Real.sqrt 128 * Real.sqrt 2) *
        (((m : ℝ) / ((k m : ℝ) ^ 2)) * Real.sqrt (Real.log ((m : ℝ) + 2))) := by
    filter_upwards [hbase] with m hm
    rcases hm with ⟨hm2, hk2, _hkle⟩
    let M : ℝ := (m : ℝ)
    let R : ℝ := (k m : ℝ)
    let K : ℕ := Nat.choose (k m) 2
    let q : ℝ := M / R ^ 2
    have hm2R : (2 : ℝ) ≤ M := by
      dsimp [M]
      exact_mod_cast hm2
    have hk2R : (2 : ℝ) ≤ R := by
      dsimp [R]
      exact_mod_cast hk2
    have hMpos : 0 < M := by linarith
    have hRpos : 0 < R := by linarith
    have hqpos : 0 < q := by dsimp [q]; positivity
    have hqnonneg : 0 ≤ q := hqpos.le
    have hM1pos : 0 < M + 1 := by positivity
    let A2 : ℝ := 2 / (1 / (M + 1))
    have hA2eq : A2 = 2 * (M + 1) := by
      dsimp [A2]
      field_simp [ne_of_gt hM1pos]
    have hA2pos : 0 < A2 := by rw [hA2eq]; positivity
    have hA2le : A2 ≤ (M + 2) ^ 2 := by
      rw [hA2eq]
      nlinarith
    have hlogA2 : Real.log A2 ≤ 2 * Real.log (M + 2) := by
      have h1 := Real.log_le_log hA2pos hA2le
      have hpowlog : Real.log ((M + 2) ^ 2) = 2 * Real.log (M + 2) := by
        rw [Real.log_pow]
        norm_num
      rwa [hpowlog] at h1
    have hKnat : 1 ≤ K := by
      dsimp [K]
      have hle := Nat.choose_le_choose 2 hk2
      simpa using hle
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : K ≠ 0))
    have hKreal : (K : ℝ) = R * (R - 1) / 2 := by
      dsimp [K, R]
      rw [Nat.cast_choose_two ℝ]
    have hKlow : R ^ 2 / 4 ≤ (K : ℝ) := by
      rw [hKreal]
      nlinarith
    have hK2ge : R ^ 4 / 16 ≤ (K : ℝ) ^ 2 := by
      have hleftnonneg : 0 ≤ R ^ 2 / 4 := by positivity
      have hsq := pow_le_pow_left₀ hleftnonneg hKlow 2
      calc
        R ^ 4 / 16 = (R ^ 2 / 4) ^ 2 := by ring
        _ ≤ (K : ℝ) ^ 2 := hsq
    have hchoose_nat : Nat.choose m 2 ≤ m ^ 2 := Nat.choose_le_pow m 2
    have hchooseR : (Nat.choose m 2 : ℝ) ≤ M ^ 2 := by
      dsimp [M]
      exact_mod_cast hchoose_nat
    have hcleared : 8 * (Nat.choose m 2 : ℝ) * R ^ 4 ≤ 128 * M ^ 2 * (K : ℝ) ^ 2 := by
      have hstep1 : 8 * (Nat.choose m 2 : ℝ) * R ^ 4 ≤ 8 * M ^ 2 * R ^ 4 := by
        have hnum : 8 * (Nat.choose m 2 : ℝ) ≤ 8 * M ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hnum (by positivity)
      have hstep2 : 8 * M ^ 2 * R ^ 4 ≤ 128 * M ^ 2 * (K : ℝ) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hK2ge (by positivity : 0 ≤ 128 * M ^ 2)
        calc
          8 * M ^ 2 * R ^ 4 = (128 * M ^ 2) * (R ^ 4 / 16) := by ring
          _ ≤ (128 * M ^ 2) * (K : ℝ) ^ 2 := hmul
      exact le_trans hstep1 hstep2
    have hratio : 8 * (Nat.choose m 2 : ℝ) / (K : ℝ) ^ 2 ≤ 128 * q ^ 2 := by
      have hKsqpos : 0 < (K : ℝ) ^ 2 := by positivity
      rw [div_le_iff₀ hKsqpos]
      have hqeq : q = M / R ^ 2 := rfl
      have hrewrite : 128 * q ^ 2 * (K : ℝ) ^ 2 = (128 * M ^ 2 * (K : ℝ) ^ 2) / R ^ 4 := by
        rw [hqeq]
        field_simp [ne_of_gt hRpos]
      rw [hrewrite, le_div_iff₀ (by positivity : 0 < R ^ 4)]
      exact hcleared
    have hsqrt_ratio : Real.sqrt (8 * (Nat.choose m 2 : ℝ) / (K : ℝ) ^ 2) ≤
        Real.sqrt 128 * q := by
      calc
        Real.sqrt (8 * (Nat.choose m 2 : ℝ) / (K : ℝ) ^ 2) ≤ Real.sqrt (128 * q ^ 2) :=
          Real.sqrt_le_sqrt hratio
        _ = Real.sqrt 128 * Real.sqrt (q ^ 2) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 128)]
        _ = Real.sqrt 128 * q := by rw [Real.sqrt_sq hqnonneg]
    have hsqrt_log : Real.sqrt (Real.log A2) ≤
        Real.sqrt 2 * Real.sqrt (Real.log (M + 2)) := by
      calc
        Real.sqrt (Real.log A2) ≤ Real.sqrt (2 * Real.log (M + 2)) :=
          Real.sqrt_le_sqrt hlogA2
        _ = Real.sqrt 2 * Real.sqrt (Real.log (M + 2)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hfirst_nonneg : 0 ≤ 8 * (Nat.choose m 2 : ℝ) / (K : ℝ) ^ 2 := by positivity
    have hsqrt_product :
        Real.sqrt (8 * (Nat.choose m 2 : ℝ) / (K : ℝ) ^ 2 * Real.log A2) =
          Real.sqrt (8 * (Nat.choose m 2 : ℝ) / (K : ℝ) ^ 2) *
            Real.sqrt (Real.log A2) := by
      rw [Real.sqrt_mul hfirst_nonneg]
    have hrewind :
        (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m : ℝ) =
          (Nat.choose m 2 : ℝ) := by
      exact_mod_cast hnumEdges m
    have hKcast : ((Nat.choose (k m) 2 : ℕ) : ℝ) = (K : ℝ) := rfl
    change Real.sqrt (8 * (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m : ℝ) /
        ((Nat.choose (k m) 2 : ℕ) : ℝ) ^ 2 * Real.log A2) ≤
      (Real.sqrt 128 * Real.sqrt 2) * (q * Real.sqrt (Real.log (M + 2)))
    rw [hrewind, hKcast, hsqrt_product]
    calc
      Real.sqrt (8 * (Nat.choose m 2 : ℝ) / (K : ℝ) ^ 2) * Real.sqrt (Real.log A2)
          ≤ (Real.sqrt 128 * q) * (Real.sqrt 2 * Real.sqrt (Real.log (M + 2))) := by
            exact mul_le_mul hsqrt_ratio hsqrt_log (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt 128 * Real.sqrt 2) * (q * Real.sqrt (Real.log (M + 2))) := by ring
  have hrisk_eq : ∀ (m : ℕ) (hm : k m ≤ m) (T : (Edge m → ℝ) → ℝ),
      PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.risk
          (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.nullMeasure m)
          (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.mixtureMeasure m (μ m)
            (CC m (k m)) (w m (k m))) T =
        risk m (k m) (μ m) T := by
    intro m hm T
    rw [hmixture_eq m (k m) hm (μ m)]
    rfl
  have hΔ_out : ∀ (m : ℕ) (hm2 : 2 ≤ m) (hk2 : 2 ≤ k m)
      (hq : (1 : ℝ) ≤ (m : ℝ) / ((k m : ℝ) ^ 2)),
      Δ m = PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.outlierTest m
        (1 / ((m : ℝ) + 1)) := by
    intro m hm2 hk2 hq
    funext y
    dsimp [Δ]
    have hcond : 2 ≤ m ∧ 2 ≤ k m ∧ (1 : ℝ) ≤ (m : ℝ) / ((k m : ℝ) ^ 2) :=
      ⟨hm2, hk2, hq⟩
    rw [if_pos hcond]
    simp only [PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.outlierTest,
      PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.T_out,
      PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.t_out, hnumEdges m]
    rfl
  have hΔ_avg : ∀ (m : ℕ) (hm2 : 2 ≤ m) (hk2 : 2 ≤ k m)
      (hq : ¬ (1 : ℝ) ≤ (m : ℝ) / ((k m : ℝ) ^ 2)),
      Δ m = PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.averageTest m
        (Nat.choose (k m) 2) (μ m) := by
    intro m hm2 hk2 hq
    funext y
    dsimp [Δ]
    have hcond : ¬ (2 ≤ m ∧ 2 ≤ k m ∧ (1 : ℝ) ≤ (m : ℝ) / ((k m : ℝ) ^ 2)) := by
      intro h; exact hq h.2.2
    have hcond2 : 2 ≤ m ∧ 2 ≤ k m := ⟨hm2, hk2⟩
    rw [if_neg hcond, if_pos hcond2]
    simp only [PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.averageTest,
      PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.T_avg,
      PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.t_avg]
  have htest : IsTestSeq Δ := by
    intro m
    constructor
    · dsimp [Δ]
      by_cases hA : 2 ≤ m ∧ 2 ≤ k m ∧ (1 : ℝ) ≤ (m : ℝ) / ((k m : ℝ) ^ 2)
      · simp only [if_pos hA]
        have hsup : Measurable (fun y : Edge m → ℝ =>
            sSup (Set.range (fun e : Edge m => y e))) := by
          have hEq : (fun y : Edge m → ℝ => sSup (Set.range (fun e : Edge m => y e))) =
              fun y : Edge m → ℝ => ⨆ e : Edge m, y e := by
            funext y
            rfl
          rw [hEq]
          exact Measurable.iSup (fun e => measurable_pi_apply e)
        exact Measurable.ite (hsup measurableSet_Ioi) measurable_const measurable_const
      · simp only [if_neg hA]
        by_cases hC : 2 ≤ m ∧ 2 ≤ k m
        · simp only [if_pos hC]
          have hsum : Measurable (fun y : Edge m → ℝ => ∑ e : Edge m, y e) := by
            simpa using Finset.measurable_sum (s := (Finset.univ : Finset (Edge m)))
              (f := fun (e : Edge m) (y : Edge m → ℝ) => y e)
              (fun e _ => measurable_pi_apply e)
          exact Measurable.ite (hsum measurableSet_Ioi) measurable_const measurable_const
        · simp only [if_neg hC]
          exact measurable_const
    · intro y
      dsimp [Δ]
      split_ifs <;> simp
  refine ⟨Δ, htest, hpoly, ?_⟩
  · unfold StrongDetection
    have hApos : 0 < (1 / Cpoly) := by positivity
    have hout_dom_all : ∀ᶠ m : ℕ in atTop,
        ((Real.sqrt 8 + 2) / (1 / Cpoly)) * Real.sqrt (Real.log ((m : ℝ) + 2)) ≤
          (m : ℝ) ^ c :=
      hdom (a := c) (K := (Real.sqrt 8 + 2) / (1 / Cpoly)) hc (by positivity)
    have havg_dom_all : ∀ᶠ m : ℕ in atTop,
        ((Real.sqrt 128 * Real.sqrt 2) / (1 / Cpoly)) *
            Real.sqrt (Real.log ((m : ℝ) + 2)) ≤ (m : ℝ) ^ c :=
      hdom (a := c) (K := (Real.sqrt 128 * Real.sqrt 2) / (1 / Cpoly)) hc (by positivity)
    have hind : ∀ᶠ m : ℕ in atTop,
        risk m (k m) (μ m) (Δ m) ≤ (1 : ℝ) / ((m : ℝ) + 1) := by
      filter_upwards [hbase, hout_bound, havg_bound, hmu_lower, hout_dom_all, havg_dom_all] with
        m hb hout havg hmulow houtdom havdom
      rcases hb with ⟨hm2, hk2, hkle⟩
      let δ : ℝ := 1 / ((m : ℝ) + 1)
      have hδpos : 0 < δ := by dsimp [δ]; positivity
      have hmpos_nat : 0 < m := by omega
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos_nat
      have hδlt1 : δ < 1 := by
        dsimp [δ]
        rw [div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        linarith
      have hK1 : 1 ≤ Nat.choose (k m) 2 := by
        have hle := Nat.choose_le_choose 2 hk2
        simpa using hle
      have hcard : ∀ s ∈ CC m (k m), s.card = Nat.choose (k m) 2 := by
        intro s hs
        exact (Finset.mem_filter.mp hs).2
      have hNpos : 0 < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
        have : 0 < Fintype.card (Equiv.Perm (Fin m)) :=
          Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin m)⟩
        exact_mod_cast this
      have hw_nonneg : ∀ s : ↥(CC m (k m)), 0 ≤ w m (k m) s := by
        intro s
        dsimp [w]
        exact div_nonneg (Nat.cast_nonneg _) hNpos.le
      have hmodel :=
        PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.paper_f6989976e9764dd89cc226ddc5c3c69c
          m hm2 (Nat.choose (k m) 2) hK1 (CC m (k m)) hcard
          (w m (k m)) hw_nonneg (hw_sum m (k m) hkle) δ (μ m) hδpos hδlt1 (hmu_pos m)
      by_cases hq : (1 : ℝ) ≤ (m : ℝ) / ((k m : ℝ) ^ 2)
      · have hmucomp : muComp k m = 1 := by
          simp [muComp, min_eq_left hq]
        have hmuA : (1 / Cpoly) * (m : ℝ) ^ c ≤ μ m := by
          have htmp := hmulow
          rw [hmucomp] at htmp
          simpa [mul_assoc, mul_comm, mul_left_comm] using htmp
        have hdom_scaled : (Real.sqrt 8 + 2) * Real.sqrt (Real.log ((m : ℝ) + 2)) ≤
            (1 / Cpoly) * (m : ℝ) ^ c := by
          have hmul := mul_le_mul_of_nonneg_left houtdom hApos.le
          have hleft : (1 / Cpoly) *
              (((Real.sqrt 8 + 2) / (1 / Cpoly)) * Real.sqrt (Real.log ((m : ℝ) + 2))) =
              (Real.sqrt 8 + 2) * Real.sqrt (Real.log ((m : ℝ) + 2)) := by
            field_simp [ne_of_gt hApos]
          rwa [hleft] at hmul
        have hcond_out :
            Real.sqrt (2 * Real.log
                (2 * (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m : ℝ) /
                  δ)) +
              Real.sqrt (2 * Real.log (2 / δ)) ≤ μ m := by
          calc
            Real.sqrt (2 * Real.log
                (2 * (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m : ℝ) /
                  δ)) +
              Real.sqrt (2 * Real.log (2 / δ))
                ≤ (Real.sqrt 8 + 2) * Real.sqrt (Real.log ((m : ℝ) + 2)) := hout
            _ ≤ (1 / Cpoly) * (m : ℝ) ^ c := hdom_scaled
            _ ≤ μ m := hmuA
        have hrisk_ext := hmodel.1 hcond_out
        rw [hΔ_out m hm2 hk2 hq]
        rw [← hrisk_eq m hkle
          (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.outlierTest m δ)]
        exact hrisk_ext
      · have hqlt : (m : ℝ) / ((k m : ℝ) ^ 2) < 1 := lt_of_not_ge hq
        have hmucomp : muComp k m = (m : ℝ) / ((k m : ℝ) ^ 2) := by
          simp [muComp, min_eq_right hqlt.le]
        have hmuAq : (1 / Cpoly) * (m : ℝ) ^ c *
            ((m : ℝ) / ((k m : ℝ) ^ 2)) ≤ μ m := by
          have htmp := hmulow
          rw [hmucomp] at htmp
          simpa [mul_assoc] using htmp
        have hqpos : 0 < (m : ℝ) / ((k m : ℝ) ^ 2) := by
          have hkRpos : 0 < (k m : ℝ) := by exact_mod_cast (show 0 < k m by omega)
          positivity
        have hdom_scaled_avg :
            (Real.sqrt 128 * Real.sqrt 2) *
              (((m : ℝ) / ((k m : ℝ) ^ 2)) * Real.sqrt (Real.log ((m : ℝ) + 2))) ≤
              (1 / Cpoly) * (m : ℝ) ^ c * ((m : ℝ) / ((k m : ℝ) ^ 2)) := by
          have hfacpos : 0 < (1 / Cpoly) * ((m : ℝ) / ((k m : ℝ) ^ 2)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left havdom hfacpos.le
          have hleft : (1 / Cpoly) * ((m : ℝ) / ((k m : ℝ) ^ 2)) *
              (((Real.sqrt 128 * Real.sqrt 2) / (1 / Cpoly)) *
                Real.sqrt (Real.log ((m : ℝ) + 2))) =
              (Real.sqrt 128 * Real.sqrt 2) *
                (((m : ℝ) / ((k m : ℝ) ^ 2)) * Real.sqrt (Real.log ((m : ℝ) + 2))) := by
            field_simp [ne_of_gt hApos]
          have hright : (1 / Cpoly) * ((m : ℝ) / ((k m : ℝ) ^ 2)) * (m : ℝ) ^ c =
              (1 / Cpoly) * (m : ℝ) ^ c * ((m : ℝ) / ((k m : ℝ) ^ 2)) := by ring
          calc
            (Real.sqrt 128 * Real.sqrt 2) *
                (((m : ℝ) / ((k m : ℝ) ^ 2)) * Real.sqrt (Real.log ((m : ℝ) + 2))) =
                (1 / Cpoly) * ((m : ℝ) / ((k m : ℝ) ^ 2)) *
                  (((Real.sqrt 128 * Real.sqrt 2) / (1 / Cpoly)) *
                    Real.sqrt (Real.log ((m : ℝ) + 2))) := hleft.symm
            _ ≤ (1 / Cpoly) * ((m : ℝ) / ((k m : ℝ) ^ 2)) * (m : ℝ) ^ c := hmul
            _ = (1 / Cpoly) * (m : ℝ) ^ c * ((m : ℝ) / ((k m : ℝ) ^ 2)) := hright
        have hcond_avg :
            Real.sqrt (8 * (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m : ℝ) /
                ((Nat.choose (k m) 2 : ℕ) : ℝ) ^ 2 *
              Real.log (2 / δ)) ≤ μ m := by
          calc
            Real.sqrt (8 * (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m : ℝ) /
                ((Nat.choose (k m) 2 : ℕ) : ℝ) ^ 2 *
              Real.log (2 / δ))
                ≤ (Real.sqrt 128 * Real.sqrt 2) *
                    (((m : ℝ) / ((k m : ℝ) ^ 2)) *
                      Real.sqrt (Real.log ((m : ℝ) + 2))) := by
                  simpa [δ] using havg
            _ ≤ (1 / Cpoly) * (m : ℝ) ^ c * ((m : ℝ) / ((k m : ℝ) ^ 2)) := hdom_scaled_avg
            _ ≤ μ m := hmuAq
        have hrisk_ext := hmodel.2.1 hcond_avg
        rw [hΔ_avg m hm2 hk2 hq]
        rw [← hrisk_eq m hkle
          (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.averageTest m
            (Nat.choose (k m) 2) (μ m))]
        exact hrisk_ext
    have hδ_tend : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hnonneg : ∀ᶠ m : ℕ in atTop, 0 ≤ risk m (k m) (μ m) (Δ m) := by
      filter_upwards with m
      unfold risk
      have h1 : 0 ≤ (nullMeasure m).real {y | Δ m y = 1} := MeasureTheory.measureReal_nonneg
      have h2 : 0 ≤ (mixtureMeasure m (k m) (μ m)).real {y | Δ m y = 0} :=
        MeasureTheory.measureReal_nonneg
      exact add_nonneg h1 h2
    exact squeeze_zero' hnonneg hind hδ_tend
  /- @proof-region region.target-node.session.3fcb204495f12758 end -/

end Statlib.Imported

