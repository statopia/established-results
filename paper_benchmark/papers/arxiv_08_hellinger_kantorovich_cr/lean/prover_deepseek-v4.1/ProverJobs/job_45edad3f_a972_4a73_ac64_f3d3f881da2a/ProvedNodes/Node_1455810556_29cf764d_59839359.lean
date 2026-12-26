import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2156683948_7dc13125_2bbc83f1
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2686899634_16d304ed_f1cd26c4

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem truncate_localize_lipschitz_approx_29cf764d : ∀ {d n : ℕ} (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ν : Measure (Fin n → DataSpace d)) (hnuFin : IsFiniteMeasure ν)
    (hnuac : ν ≪ (volume : Measure (Fin n → DataSpace d)))
    (G : (Fin n → DataSpace d) → ℝ) (hG : LocallyLipschitz G)
    (henergy : ∫⁻ x, ENNReal.ofReal
      (lam * (G x) ^ 2 +
        (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
          (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
            (x i) (Pi.single a (1 : ℝ))) ^ 2) ∂ν < ⊤)
    (η : ℝ) (hη : 0 < η),
    ∃ K : (Fin n → DataSpace d) → ℝ,
      LocallyLipschitz K ∧ HasCompactSupport K ∧
      ∫⁻ x, ENNReal.ofReal
        (lam * (G x - K x) ^ 2 +
          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
            (fderiv ℝ (fun y : DataSpace d => G (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ)) -
              fderiv ℝ (fun y : DataSpace d => K (Function.update x i y))
                (x i) (Pi.single a (1 : ℝ))) ^ 2) ∂ν < ENNReal.ofReal η := by
  /- @proof-region region.target-node.session.f6959ffce555d824 begin -/
  intro d n hn lam hlam0 hlam1 ν hnuFin hnuac G hG henergy η hη
  have hquarter : 0 < η / 4 := by linarith
  have henergy_p : ∫⁻ x, ENNReal.ofReal
      (lam * (G x) ^ 2 +
        (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
          (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a) ^ 2) ∂ν < ⊤ := by
    simpa [pderiv] using henergy
  obtain ⟨M, hMpos, hlipGM, hbddGM, htrunc⟩ :=
    clip_truncation_energy_tendsto_7dc13125 d n hn lam hlam0 hlam1 ν hnuFin hnuac
      G hG henergy_p (η / 4) hquarter
  let GM : (Fin n → DataSpace d) → ℝ := fun x => max (-M) (min (G x) M)
  have hlipGM' : LocallyLipschitz GM := by simpa [GM] using hlipGM
  have hbddGM' : ∀ x, |GM x| ≤ M := by simpa [GM] using hbddGM
  have htrunc' : ∫⁻ x, ENNReal.ofReal
      (lam * (G x - GM x) ^ 2 +
        (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
          (pderiv (fun y : DataSpace d => G (Function.update x i y)) (x i) a -
           pderiv (fun y : DataSpace d => GM (Function.update x i y)) (x i) a) ^ 2) ∂ν
      < ENNReal.ofReal (η / 4) := by
    simpa [GM] using htrunc
  let D : ((Fin n → DataSpace d) → ℝ) → (Fin n → DataSpace d) → Fin n → Fin d → ℝ :=
    fun f x i a => pderiv (fun y : DataSpace d => f (Function.update x i y)) (x i) a
  let Q : ((Fin n → DataSpace d) → ℝ) → (Fin n → DataSpace d) → ℝ :=
    fun f x => lam * (f x) ^ 2 + (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (D f x i a) ^ 2
  let QD : ((Fin n → DataSpace d) → ℝ) → ((Fin n → DataSpace d) → ℝ) →
      (Fin n → DataSpace d) → ℝ :=
    fun f g x =>
      lam * (f x - g x) ^ 2 +
        (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (D f x i a - D g x i a) ^ 2
  have measurable_slice_deriv (f : (Fin n → DataSpace d) → ℝ) (hf : Continuous f)
      (i : Fin n) (a : Fin d) :
      Measurable (fun x : Fin n → DataSpace d => D f x i a) := by
    have hupd : Continuous (fun p : (Fin n → DataSpace d) × DataSpace d =>
        Function.update p.1 i p.2) := by
      refine continuous_pi ?_
      intro j
      by_cases hji : j = i
      · subst hji
        simpa [Function.update_apply] using continuous_snd
      · simpa [Function.update_apply, hji] using
          (continuous_apply j).comp continuous_fst
    have hcont : Continuous (fun p : (Fin n → DataSpace d) × DataSpace d =>
        f (Function.update p.1 i p.2)) := hf.comp hupd
    have hmeas : Measurable (fun p : (Fin n → DataSpace d) × DataSpace d =>
        fderiv ℝ (fun y : DataSpace d => f (Function.update p.1 i y)) p.2) :=
      measurable_fderiv_with_param (𝕜 := ℝ)
        (f := fun (x : Fin n → DataSpace d) (y : DataSpace d) =>
          f (Function.update x i y)) hcont
    have hpair : Measurable (fun x : Fin n → DataSpace d => (x, x i)) :=
      (continuous_id.prodMk (continuous_apply i)).measurable
    have heval : Measurable (fun L : DataSpace d →L[ℝ] ℝ =>
        L (Pi.single a (1 : ℝ))) := by
      simpa only [id_eq] using
        (Continuous.eval_const (F := DataSpace d →L[ℝ] ℝ) continuous_id
          (Pi.single a (1 : ℝ))).measurable
    have hres : Measurable (fun x : Fin n → DataSpace d =>
        (fderiv ℝ (fun y : DataSpace d => f (Function.update x i y))
          (x i)) (Pi.single a (1 : ℝ))) :=
      heval.comp (hmeas.comp hpair)
    simpa only [D, pderiv] using hres
  have measurable_Q (f : (Fin n → DataSpace d) → ℝ) (hf : Continuous f) :
      Measurable (fun x : Fin n → DataSpace d => ENNReal.ofReal (Q f x)) := by
    have hD : ∀ (i : Fin n) (a : Fin d), Measurable (fun x : Fin n → DataSpace d => D f x i a) :=
      fun i a => measurable_slice_deriv f hf i a
    have hreal : Measurable (fun x : Fin n → DataSpace d => Q f x) := by
      dsimp only [Q]
      measurability
    exact Measurable.ennreal_ofReal hreal
  have measurable_QD (f g : (Fin n → DataSpace d) → ℝ) (hf : Continuous f)
      (hg : Continuous g) :
      Measurable (fun x : Fin n → DataSpace d => ENNReal.ofReal (QD f g x)) := by
    have hDf : ∀ (i : Fin n) (a : Fin d),
        Measurable (fun x : Fin n → DataSpace d => D f x i a) :=
      fun i a => measurable_slice_deriv f hf i a
    have hDg : ∀ (i : Fin n) (a : Fin d),
        Measurable (fun x : Fin n → DataSpace d => D g x i a) :=
      fun i a => measurable_slice_deriv g hg i a
    have hreal : Measurable (fun x : Fin n → DataSpace d => QD f g x) := by
      dsimp only [QD]
      measurability
    exact Measurable.ennreal_ofReal hreal
  have hOneMinus : 0 ≤ 1 - lam := by linarith
  have Q_nonneg (f : (Fin n → DataSpace d) → ℝ) (x : Fin n → DataSpace d) :
      0 ≤ Q f x := by
    dsimp only [Q]
    refine add_nonneg (mul_nonneg hlam0 (sq_nonneg (f x))) (mul_nonneg hOneMinus ?_)
    exact Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun a _ => sq_nonneg (D f x i a)))
  have QD_nonneg (f g : (Fin n → DataSpace d) → ℝ) (x : Fin n → DataSpace d) :
      0 ≤ QD f g x := by
    dsimp only [QD]
    refine add_nonneg (mul_nonneg hlam0 (sq_nonneg (f x - g x)))
      (mul_nonneg hOneMinus ?_)
    exact Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun a _ => sq_nonneg (D f x i a - D g x i a)))
  have sq_add_le : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
    intro u v
    nlinarith [sq_nonneg (u - v)]
  have sq_sub_le : ∀ u v : ℝ, (u - v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
    intro u v
    nlinarith [sq_nonneg (u + v)]
  have sum_sq_sub_le (f g : (Fin n → DataSpace d) → ℝ)
      (x : Fin n → DataSpace d) :
      (∑ i : Fin n, ∑ a : Fin d, (D g x i a) ^ 2) ≤
        2 * (∑ i : Fin n, ∑ a : Fin d, (D f x i a) ^ 2) +
        2 * (∑ i : Fin n, ∑ a : Fin d, (D f x i a - D g x i a) ^ 2) := by
    have hterm : ∀ (i : Fin n) (a : Fin d),
        (D g x i a) ^ 2 ≤
          2 * (D f x i a) ^ 2 + 2 * (D f x i a - D g x i a) ^ 2 := by
      intro i a
      have h := sq_sub_le (D f x i a) (D f x i a - D g x i a)
      have hs : D f x i a - (D f x i a - D g x i a) = D g x i a := by ring
      simpa only [hs] using h
    calc
      (∑ i : Fin n, ∑ a : Fin d, (D g x i a) ^ 2)
          ≤ ∑ i : Fin n, ∑ a : Fin d,
              (2 * (D f x i a) ^ 2 + 2 * (D f x i a - D g x i a) ^ 2) :=
            Finset.sum_le_sum (fun i _ =>
              Finset.sum_le_sum (fun a _ => hterm i a))
      _ = 2 * (∑ i : Fin n, ∑ a : Fin d, (D f x i a) ^ 2) +
          2 * (∑ i : Fin n, ∑ a : Fin d, (D f x i a - D g x i a) ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have sum_sq_add_le (u v : Fin n → Fin d → ℝ) :
      (∑ i : Fin n, ∑ a : Fin d, (u i a + v i a) ^ 2) ≤
        2 * (∑ i : Fin n, ∑ a : Fin d, (u i a) ^ 2) +
        2 * (∑ i : Fin n, ∑ a : Fin d, (v i a) ^ 2) := by
    calc
      (∑ i : Fin n, ∑ a : Fin d, (u i a + v i a) ^ 2)
          ≤ ∑ i : Fin n, ∑ a : Fin d, (2 * (u i a) ^ 2 + 2 * (v i a) ^ 2) :=
            Finset.sum_le_sum (fun i _ =>
              Finset.sum_le_sum (fun a _ => sq_add_le (u i a) (v i a)))
      _ = 2 * (∑ i : Fin n, ∑ a : Fin d, (u i a) ^ 2) +
          2 * (∑ i : Fin n, ∑ a : Fin d, (v i a) ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have Q_le (f g : (Fin n → DataSpace d) → ℝ) (x : Fin n → DataSpace d) :
      Q g x ≤ 2 * Q f x + 2 * QD f g x := by
    have hval : (g x) ^ 2 ≤ 2 * (f x) ^ 2 + 2 * (f x - g x) ^ 2 := by
      have h := sq_sub_le (f x) (f x - g x)
      have hs : f x - (f x - g x) = g x := by ring
      simpa only [hs] using h
    have hsum := sum_sq_sub_le f g x
    have hv := mul_le_mul_of_nonneg_left hval hlam0
    have hs := mul_le_mul_of_nonneg_left hsum hOneMinus
    dsimp only [Q, QD]
    calc
      lam * (g x) ^ 2 + (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (D g x i a) ^ 2
          ≤ lam * (2 * (f x) ^ 2 + 2 * (f x - g x) ^ 2) +
              (1 - lam) * (2 * (∑ i : Fin n, ∑ a : Fin d, (D f x i a) ^ 2) +
                2 * (∑ i : Fin n, ∑ a : Fin d, (D f x i a - D g x i a) ^ 2)) :=
            add_le_add hv hs
      _ = 2 * (lam * (f x) ^ 2 +
              (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (D f x i a) ^ 2) +
          2 * (lam * (f x - g x) ^ 2 +
              (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (D f x i a - D g x i a) ^ 2) := by
            ring
  have QD_triangle (f g h : (Fin n → DataSpace d) → ℝ)
      (x : Fin n → DataSpace d) :
      QD f h x ≤ 2 * QD f g x + 2 * QD g h x := by
    have hval : (f x - h x) ^ 2 ≤
        2 * (f x - g x) ^ 2 + 2 * (g x - h x) ^ 2 := by
      have hh := sq_add_le (f x - g x) (g x - h x)
      have hs : (f x - g x) + (g x - h x) = f x - h x := by ring
      simpa only [hs] using hh
    have hsum := sum_sq_add_le
      (fun i a => D f x i a - D g x i a)
      (fun i a => D g x i a - D h x i a)
    have hcancel : ∀ (r s t : ℝ), (r - s) + (s - t) = r - t := by
      intro r s t; ring
    simp only [hcancel] at hsum
    have hv := mul_le_mul_of_nonneg_left hval hlam0
    have hs := mul_le_mul_of_nonneg_left hsum hOneMinus
    dsimp only [QD]
    calc
      lam * (f x - h x) ^ 2 +
          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (D f x i a - D h x i a) ^ 2
          ≤ lam * (2 * (f x - g x) ^ 2 + 2 * (g x - h x) ^ 2) +
              (1 - lam) * (2 * (∑ i : Fin n, ∑ a : Fin d,
                    (D f x i a - D g x i a) ^ 2) +
                2 * (∑ i : Fin n, ∑ a : Fin d,
                    (D g x i a - D h x i a) ^ 2)) :=
            add_le_add hv hs
      _ = 2 * (lam * (f x - g x) ^ 2 +
              (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                (D f x i a - D g x i a) ^ 2) +
          2 * (lam * (g x - h x) ^ 2 +
              (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                (D g x i a - D h x i a) ^ 2) := by
            ring
  have lintegral_Q_le (f g : (Fin n → DataSpace d) → ℝ)
      (hf : Continuous f) (hg : Continuous g) :
      (∫⁻ x, ENNReal.ofReal (Q g x) ∂ν) ≤
        (2 : ENNReal) * (∫⁻ x, ENNReal.ofReal (Q f x) ∂ν) +
        (2 : ENNReal) * (∫⁻ x, ENNReal.ofReal (QD f g x) ∂ν) := by
    have hmeasQ : Measurable (fun x => ENNReal.ofReal (Q f x)) := measurable_Q f hf
    have hpoint : ∀ x, ENNReal.ofReal (Q g x) ≤
        (2 : ENNReal) * ENNReal.ofReal (Q f x) +
        (2 : ENNReal) * ENNReal.ofReal (QD f g x) := by
      intro x
      calc
        ENNReal.ofReal (Q g x)
            ≤ ENNReal.ofReal (2 * Q f x + 2 * QD f g x) :=
              ENNReal.ofReal_le_ofReal (Q_le f g x)
        _ = ENNReal.ofReal (2 * Q f x) + ENNReal.ofReal (2 * QD f g x) := by
              rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (Q_nonneg f x))
                (mul_nonneg (by norm_num) (QD_nonneg f g x))]
        _ = (2 : ENNReal) * ENNReal.ofReal (Q f x) +
              (2 : ENNReal) * ENNReal.ofReal (QD f g x) := by
              rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
    calc
      (∫⁻ x, ENNReal.ofReal (Q g x) ∂ν)
          ≤ ∫⁻ x, ((2 : ENNReal) * ENNReal.ofReal (Q f x) +
              (2 : ENNReal) * ENNReal.ofReal (QD f g x)) ∂ν :=
            MeasureTheory.lintegral_mono hpoint
      _ = (∫⁻ x, (2 : ENNReal) * ENNReal.ofReal (Q f x) ∂ν) +
            (∫⁻ x, (2 : ENNReal) * ENNReal.ofReal (QD f g x) ∂ν) :=
            MeasureTheory.lintegral_add_left' (μ := ν)
              (f := fun x => (2 : ENNReal) * ENNReal.ofReal (Q f x))
              (by exact (measurable_const.mul hmeasQ).aemeasurable)
              (fun x => (2 : ENNReal) * ENNReal.ofReal (QD f g x))
      _ = (2 : ENNReal) * (∫⁻ x, ENNReal.ofReal (Q f x) ∂ν) +
            (2 : ENNReal) * (∫⁻ x, ENNReal.ofReal (QD f g x) ∂ν) := by
            rw [MeasureTheory.lintegral_const_mul' (μ := ν) (2 : ENNReal) _ (by norm_num),
              MeasureTheory.lintegral_const_mul' (μ := ν) (2 : ENNReal) _ (by norm_num)]
  have lintegral_QD_triangle (f g h : (Fin n → DataSpace d) → ℝ)
      (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
      (∫⁻ x, ENNReal.ofReal (QD f h x) ∂ν) ≤
        (2 : ENNReal) * (∫⁻ x, ENNReal.ofReal (QD f g x) ∂ν) +
        (2 : ENNReal) * (∫⁻ x, ENNReal.ofReal (QD g h x) ∂ν) := by
    have hmeasQD : Measurable (fun x => ENNReal.ofReal (QD f g x)) :=
      measurable_QD f g hf hg
    have hpoint : ∀ x, ENNReal.ofReal (QD f h x) ≤
        (2 : ENNReal) * ENNReal.ofReal (QD f g x) +
        (2 : ENNReal) * ENNReal.ofReal (QD g h x) := by
      intro x
      calc
        ENNReal.ofReal (QD f h x)
            ≤ ENNReal.ofReal (2 * QD f g x + 2 * QD g h x) :=
              ENNReal.ofReal_le_ofReal (QD_triangle f g h x)
        _ = ENNReal.ofReal (2 * QD f g x) + ENNReal.ofReal (2 * QD g h x) := by
              rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (QD_nonneg f g x))
                (mul_nonneg (by norm_num) (QD_nonneg g h x))]
        _ = (2 : ENNReal) * ENNReal.ofReal (QD f g x) +
              (2 : ENNReal) * ENNReal.ofReal (QD g h x) := by
              rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
    calc
      (∫⁻ x, ENNReal.ofReal (QD f h x) ∂ν)
          ≤ ∫⁻ x, ((2 : ENNReal) * ENNReal.ofReal (QD f g x) +
              (2 : ENNReal) * ENNReal.ofReal (QD g h x)) ∂ν :=
            MeasureTheory.lintegral_mono hpoint
      _ = (∫⁻ x, (2 : ENNReal) * ENNReal.ofReal (QD f g x) ∂ν) +
            (∫⁻ x, (2 : ENNReal) * ENNReal.ofReal (QD g h x) ∂ν) :=
            MeasureTheory.lintegral_add_left' (μ := ν)
              (f := fun x => (2 : ENNReal) * ENNReal.ofReal (QD f g x))
              (by exact (measurable_const.mul hmeasQD).aemeasurable)
              (fun x => (2 : ENNReal) * ENNReal.ofReal (QD g h x))
      _ = (2 : ENNReal) * (∫⁻ x, ENNReal.ofReal (QD f g x) ∂ν) +
            (2 : ENNReal) * (∫⁻ x, ENNReal.ofReal (QD g h x) ∂ν) := by
            rw [MeasureTheory.lintegral_const_mul' (μ := ν) (2 : ENNReal) _ (by norm_num),
              MeasureTheory.lintegral_const_mul' (μ := ν) (2 : ENNReal) _ (by norm_num)]
  have henergyGQ : (∫⁻ x, ENNReal.ofReal (Q G x) ∂ν) < ⊤ := by
    simpa only [Q, D, pderiv] using henergy_p
  have htruncQ : (∫⁻ x, ENNReal.ofReal (QD G GM x) ∂ν) < ENNReal.ofReal (η / 4) := by
    simpa only [QD, D, pderiv] using htrunc'
  have hcontG : Continuous G := hG.continuous
  have hcontGM : Continuous GM := hlipGM'.continuous
  have henergyGM : (∫⁻ x, ENNReal.ofReal (Q GM x) ∂ν) < ⊤ := by
    have hle := lintegral_Q_le G GM hcontG hcontGM
    have hBlt : (∫⁻ x, ENNReal.ofReal (QD G GM x) ∂ν) < ⊤ := by
      exact lt_trans htruncQ (by simp)
    refine lt_of_le_of_lt hle ?_
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by simp) henergyGQ,
       ENNReal.mul_lt_top (by simp) hBlt⟩
  have henergyGM_p : (∫⁻ x, ENNReal.ofReal
      (lam * (GM x) ^ 2 +
        (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
          (pderiv (fun y : DataSpace d => GM (Function.update x i y)) (x i) a) ^ 2) ∂ν) < ⊤ := by
    simpa only [Q, D, pderiv] using henergyGM
  obtain ⟨K, hK_lip, hK_compact, hK_err_p⟩ :=
    bounded_radial_compact_localization_16d304ed d n hn lam hlam0 hlam1 ν hnuFin hnuac
      GM hlipGM' ⟨M, le_of_lt hMpos, hbddGM'⟩ henergyGM_p (η / 4) hquarter
  have hK_errQ : (∫⁻ x, ENNReal.ofReal (QD GM K x) ∂ν) < ENNReal.ofReal (η / 4) := by
    simpa only [QD, D, pderiv] using hK_err_p
  have htriangle := lintegral_QD_triangle G GM K hcontG hcontGM hK_lip.continuous
  have h2B : (2 : ENNReal) * (∫⁻ x, ENNReal.ofReal (QD G GM x) ∂ν) <
      (2 : ENNReal) * ENNReal.ofReal (η / 4) :=
    ENNReal.mul_lt_mul_right (by norm_num) (by simp) htruncQ
  have h2C : (2 : ENNReal) * (∫⁻ x, ENNReal.ofReal (QD GM K x) ∂ν) <
      (2 : ENNReal) * ENNReal.ofReal (η / 4) :=
    ENNReal.mul_lt_mul_right (by norm_num) (by simp) hK_errQ
  have hsumEq : (2 : ENNReal) * ENNReal.ofReal (η / 4) +
      (2 : ENNReal) * ENNReal.ofReal (η / 4) = ENNReal.ofReal η := by
    have hqnonneg : 0 ≤ η / 4 := by linarith
    have h2q : (2 : ENNReal) * ENNReal.ofReal (η / 4) = ENNReal.ofReal (η / 2) := by
      calc
        (2 : ENNReal) * ENNReal.ofReal (η / 4)
            = ENNReal.ofReal 2 * ENNReal.ofReal (η / 4) := by
                rw [ENNReal.ofReal_ofNat]
        _ = ENNReal.ofReal (2 * (η / 4)) := by
                rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        _ = ENNReal.ofReal (η / 2) := by ring_nf
    calc
      (2 : ENNReal) * ENNReal.ofReal (η / 4) +
          (2 : ENNReal) * ENNReal.ofReal (η / 4)
          = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by rw [h2q]
      _ = ENNReal.ofReal (η / 2 + η / 2) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      _ = ENNReal.ofReal η := by ring_nf
  have hRHSlt : (2 : ENNReal) * (∫⁻ x, ENNReal.ofReal (QD G GM x) ∂ν) +
      (2 : ENNReal) * (∫⁻ x, ENNReal.ofReal (QD GM K x) ∂ν) < ENNReal.ofReal η := by
    refine lt_of_lt_of_eq (ENNReal.add_lt_add h2B h2C) hsumEq
  have hfinal_lt : (∫⁻ x, ENNReal.ofReal (QD G K x) ∂ν) < ENNReal.ofReal η :=
    lt_of_le_of_lt htriangle hRHSlt
  refine ⟨K, hK_lip, hK_compact, ?_⟩
  simpa only [QD, D, pderiv] using hfinal_lt
  /- @proof-region region.target-node.session.f6959ffce555d824 end -/

end Statlib.Imported

